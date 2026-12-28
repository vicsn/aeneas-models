//! The model of `bytes` against `bytes` 1.12.1.

use std::panic::{catch_unwind, AssertUnwindSafe};

use proptest::prelude::*;

/// The result of `f`, or `None` if it panics.
fn run<T>(f: impl FnOnce() -> T) -> Option<T> {
    catch_unwind(AssertUnwindSafe(f)).ok()
}

/// A buffer whose chunks are the given pieces, to exercise the default methods of `Buf` on
/// buffers whose chunk is shorter than what remains. Empty pieces are skipped.
#[derive(Clone)]
struct Pieces {
    pieces: Vec<Vec<u8>>,
    // Position in the first piece.
    pos: usize,
}

impl Pieces {
    fn new(pieces: Vec<Vec<u8>>) -> Self {
        Pieces {
            pieces: pieces.into_iter().filter(|p| !p.is_empty()).collect(),
            pos: 0,
        }
    }
    fn remaining(&self) -> usize {
        self.pieces.iter().map(Vec::len).sum::<usize>() - self.pos
    }
    fn chunk(&self) -> &[u8] {
        self.pieces.first().map_or(&[], |p| &p[self.pos..])
    }
    fn advance(&mut self, mut cnt: usize) {
        assert!(cnt <= self.remaining(), "advance out of bounds");
        while cnt > 0 {
            let left = self.pieces[0].len() - self.pos;
            if cnt < left {
                self.pos += cnt;
                return;
            }
            cnt -= left;
            self.pieces.remove(0);
            self.pos = 0;
        }
    }
}

impl bytes::Buf for Pieces {
    fn remaining(&self) -> usize {
        Pieces::remaining(self)
    }
    fn chunk(&self) -> &[u8] {
        Pieces::chunk(self)
    }
    fn advance(&mut self, cnt: usize) {
        Pieces::advance(self, cnt)
    }
}

impl bytes_model::Buf for Pieces {
    fn remaining(&self) -> usize {
        Pieces::remaining(self)
    }
    fn chunk(&self) -> &[u8] {
        Pieces::chunk(self)
    }
    fn advance(&mut self, cnt: usize) {
        Pieces::advance(self, cnt)
    }
}

fn data() -> impl Strategy<Value = Vec<u8>> {
    proptest::collection::vec(any::<u8>(), 0..64)
}

fn pieces() -> impl Strategy<Value = Vec<Vec<u8>>> {
    proptest::collection::vec(data(), 0..6)
}

proptest! {
    #[test]
    fn bytes_contents(d in data()) {
        let real = bytes::Bytes::copy_from_slice(&d);
        let model = bytes_model::Bytes::copy_from_slice(&d);
        prop_assert_eq!(real.len(), model.len());
        prop_assert_eq!(real.is_empty(), model.is_empty());
        prop_assert_eq!(&real[..], &model[..]);
        prop_assert_eq!(AsRef::<[u8]>::as_ref(&real), AsRef::<[u8]>::as_ref(&model));
        let real = bytes::Bytes::from(d.clone());
        let model = bytes_model::Bytes::from(d.clone());
        prop_assert_eq!(&real[..], &model[..]);
    }

    #[test]
    fn bytes_mut_puts(cap in 0usize..128, parts in pieces(), byte in any::<u8>()) {
        use bytes::BufMut as _;
        use bytes_model::BufMut as _;
        let mut real = bytes::BytesMut::with_capacity(cap);
        let mut model = bytes_model::BytesMut::with_capacity(cap);
        prop_assert!(real.is_empty() && model.is_empty());
        for p in &parts {
            real.put_slice(p);
            model.put_slice(p);
            real.extend_from_slice(p);
            model.extend_from_slice(p);
            prop_assert_eq!(real.len(), model.len());
            prop_assert_eq!(&real[..], &model[..]);
        }
        real.put_u8(byte);
        model.put_u8(byte);
        real.put_bytes(byte, (byte as usize) % 32);
        model.put_bytes(byte, (byte as usize) % 32);
        prop_assert_eq!(real.remaining_mut(), model.remaining_mut());
        let (real, model) = (real.freeze(), model.freeze());
        prop_assert_eq!(&real[..], &model[..]);
    }

    #[test]
    fn copy_to_slice_matches(parts in pieces(), len in 0usize..80) {
        let real = Pieces::new(parts);
        let model = real.clone();
        let r = run(|| {
            let mut b = real.clone();
            let mut dst = vec![0u8; len];
            bytes::Buf::copy_to_slice(&mut b, &mut dst);
            (dst, b.remaining())
        });
        let m = run(|| {
            let mut b = model.clone();
            let mut dst = vec![0u8; len];
            bytes_model::Buf::copy_to_slice(&mut b, &mut dst);
            (dst, b.remaining())
        });
        prop_assert_eq!(r, m);
    }

    #[test]
    fn slice_buf(d in data(), steps in proptest::collection::vec(0usize..80, 0..8)) {
        let mut real: &[u8] = &d;
        let mut model: &[u8] = &d;
        for n in steps {
            prop_assert_eq!(bytes::Buf::remaining(&real), bytes_model::Buf::remaining(&model));
            prop_assert_eq!(bytes::Buf::chunk(&real), bytes_model::Buf::chunk(&model));
            prop_assert_eq!(bytes::Buf::has_remaining(&real), bytes_model::Buf::has_remaining(&model));
            match n % 3 {
                0 => {
                    let r = run(|| { bytes::Buf::advance(&mut real, n); real });
                    let m = run(|| { bytes_model::Buf::advance(&mut model, n); model });
                    prop_assert_eq!(r, m);
                    if let (Some(r), Some(m)) = (r, m) { real = r; model = m; }
                }
                1 => {
                    let r = run(|| { let b = bytes::Buf::get_u8(&mut real); (b, real) });
                    let m = run(|| { let b = bytes_model::Buf::get_u8(&mut model); (b, model) });
                    prop_assert_eq!(r, m);
                    if let (Some(r), Some(m)) = (r, m) { real = r.1; model = m.1; }
                }
                _ => {
                    let r = run(|| { let b = bytes::Buf::copy_to_bytes(&mut real, n / 3); (b.to_vec(), real) });
                    let m = run(|| { let b = bytes_model::Buf::copy_to_bytes(&mut model, n / 3); (b.to_vec(), model) });
                    prop_assert_eq!(&r, &m);
                    if let (Some(r), Some(m)) = (r, m) { real = r.1; model = m.1; }
                }
            }
        }
    }

    #[test]
    fn default_methods(parts in pieces(), steps in proptest::collection::vec(0usize..80, 0..8)) {
        let mut real = Pieces::new(parts);
        let mut model = real.clone();
        for n in steps {
            let (r, m) = match n % 3 {
                0 => (
                    run(|| { let mut b = real.clone(); bytes::Buf::get_u8(&mut b); (vec![], b.remaining()) }),
                    run(|| { let mut b = model.clone(); bytes_model::Buf::get_u8(&mut b); (vec![], b.remaining()) }),
                ),
                1 => (
                    run(|| { let mut b = real.clone(); let x = bytes::Buf::copy_to_bytes(&mut b, n / 3); (x.to_vec(), b.remaining()) }),
                    run(|| { let mut b = model.clone(); let x = bytes_model::Buf::copy_to_bytes(&mut b, n / 3); (x.to_vec(), b.remaining()) }),
                ),
                _ => (
                    // Through `&mut T`.
                    run(|| { let mut b = real.clone(); let x = bytes::Buf::copy_to_bytes(&mut &mut b, n / 3); (x.to_vec(), b.remaining()) }),
                    run(|| { let mut b = model.clone(); let x = bytes_model::Buf::copy_to_bytes(&mut &mut b, n / 3); (x.to_vec(), b.remaining()) }),
                ),
            };
            prop_assert_eq!(&r, &m);
            if r.is_some() {
                let k = if n % 3 == 0 { 1 } else { n / 3 };
                Pieces::advance(&mut real, k);
                Pieces::advance(&mut model, k);
            }
        }
    }

    #[test]
    fn bytes_buf(d in data(), steps in proptest::collection::vec(0usize..80, 0..8)) {
        let mut real = bytes::Bytes::copy_from_slice(&d);
        let mut model = bytes_model::Bytes::copy_from_slice(&d);
        for n in steps {
            prop_assert_eq!(bytes::Buf::remaining(&real), bytes_model::Buf::remaining(&model));
            prop_assert_eq!(bytes::Buf::chunk(&real), bytes_model::Buf::chunk(&model));
            let r = run(|| { let mut b = real.clone(); bytes::Buf::advance(&mut b, n); b });
            let m = run(|| { let mut b = model.clone(); bytes_model::Buf::advance(&mut b, n); b });
            prop_assert_eq!(r.is_some(), m.is_some());
            if let (Some(r), Some(m)) = (r, m) { real = r; model = m; }
        }
    }
}
