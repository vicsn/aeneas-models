# aeneas-models

Models of Rust crates for verification with [Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas), written in safe Rust.

Aeneas translates safe Rust only. Many crates that verified code depends on, such as `bytes`,
implement their API with `unsafe` code. A model of such a crate is a crate with the same name,
module paths and signatures, whose implementation is safe Rust with the same observable behavior.
Charon translates the model, and its option `--models` replaces the items of the real crate with
the items of the model when it translates the code under verification. Aeneas then translates the
model like any other code: a model needs no Lean, and works with every version of Aeneas and Lean
that translates its Rust.

A model is trusted: a proof about code that calls `bytes` holds of the real `bytes` only if the
model behaves like it. Each model states what it assumes, and differential tests check it against
the real crate on random inputs.

## Lean storage model

`lean/` is a Lake dependency for the Commonware storage laws. Its `Commonware/`
tree is the unmodified `verification/lean/Commonware/` from
[Commonware PR 6129](https://github.com/commonwarexyz/monorepo/tree/24a8aa7e81a4878b21e3f507303ea25c76524c10/verification/lean).
The Lake configuration builds the library with cargo lawful's Lean toolchain.
Audit the runtime and storage semantics and the fidelity of the PR's MIR extraction.

`proofs/CommonwareStorageCreation/` binds the extracted Rust laws to the model.
`Creation.lean` supplies observations from a fresh Metadata store. `Closure.lean`
supplies disk operations for crash closure. `Headlines.lean` checks the PR's
headline axioms and proves the Rust postconditions. Run
`cargo lawful check -p commonware-storage --part creation` in the sibling monorepo
with the matching checker and law bindings.

## Models

| Model | Versions | Features | Items |
|---|---|---|---|
| [`bytes`](models/bytes) | `>=1.12.1, <2` | `std` (default) | `Bytes`, `BytesMut`, `Buf`, `BufMut` (part) |
| [`fixedbitset`](models/fixedbitset) | `>=0.5.7, <0.6` | none | `FixedBitSet` (part) |
| [`num-traits`](models/num-traits) | `>=0.2.19, <0.3` | `std` (default) | `ToPrimitive` for `u32`, `u64` (part) |
| [`zeroize`](models/zeroize) | `>=1.9.0, <1.10` | `alloc` | `Zeroize` (part), `DefaultIsZeroes`, `Zeroizing` (part) |

> [!IMPORTANT]
> The model of `num-traits` assumes a 64-bit target: `usize` has 64 bits, so `to_usize` of a
> `u32` or `u64` always succeeds. On a 32-bit target, `num-traits` returns `None` for a `u64`
> above `u32::MAX`, and a proof that relies on this model does not hold there.

## What a model cannot capture

A model in safe Rust preserves what callers compute: return values, panics and non-termination.
Some behavior of `unsafe` code has no such equivalent, or no translation by Aeneas. Model the
crates whose `unsafe` code only makes pure data operations fast (buffers, codecs, small vectors,
most of a hash map whose iteration order is not used), and keep the following abstract instead,
with Aeneas's `-abstract-externals` or opaque items, stating what the proof assumes of them.

- **Sharing and identity.** Aeneas translates values as pure data, so two handles to one buffer
  look like two copies. A model cannot answer `Bytes::is_unique`, `Bytes::try_into_mut`,
  `Arc::get_mut`, `Rc::strong_count` or `Arc::ptr_eq` faithfully, nor anything that observes
  addresses (`as_ptr`, pointer comparison or hashing, alignment), nor mutation through a shared
  reference (`Cell`, `RefCell`, `Rc<RefCell<_>>` graphs).
- **Concurrency.** Atomics, locks, channels, lock-free structures and racing initialization
  (`OnceLock`): a model is sequential, and Aeneas has no threads. Models of `Arc<T>` and
  `OnceLock<T>` take `T` and the value held.
- **Uninitialized memory and layout.** `MaybeUninit`, `BufMut::chunk_mut` and `UninitSlice`,
  `set_len`, `transmute`, byte views of `#[repr(C)]` types, `size_of` of generic types and
  unions. Safe Rust has no indeterminate value, and some of these signatures name types a safe
  crate cannot produce: the model of `bytes` leaves `advance_mut` and `chunk_mut` out.
- **Self-referential and pinned structures.** Intrusive lists, arenas of pointers,
  `Pin<&mut Self>`, futures and `Waker`s with hand-built vtables.
- **The outside world.** FFI, system calls, inline assembly, CPU intrinsics, clocks and
  randomness: a model can only fix one behavior, where the proof should hold for every behavior.
- **Properties beyond the result.** Constant time (as in `blst` and `ed25519` assembly), memory
  use and allocation failure, when values are dropped, and performance. A proof against a model
  says nothing about them.
- **Targets.** A model fixes what it assumes of the target, such as the width of `usize`.

Functions whose contract is "undefined behavior unless P" (`get_unchecked`,
`unwrap_unchecked`, `from_utf8_unchecked`) are the easy case: the model checks P and panics
otherwise, so a proof that the code returns shows that it never breaks the contract.

## Layout

```
models/<crate>/          a model of <crate> with its default features
models/<crate>+<feat>/   a model of <crate> with another feature set, when the API differs
differential/            tests that run each model against the real crate
```

A model is a Cargo package named like the crate it models, whose `[package.metadata.model]`
states:

- `versions`: the versions of the crate that the model follows, as a Cargo version requirement.
  Tools refuse a model for a locked version outside this range.
- `features`: the feature set of the crate whose API the model has.
- `assumptions`: what the model does not capture, for example allocation failure or capacity.

## Writing a model

1. Mirror the module paths where the crate *defines* its items (not where it re-exports them),
   and copy the signatures exactly: Charon matches items by full name and rejects a model whose
   signature differs from the item it replaces.
2. Copy the safe code of the crate as is, such as the default methods of a trait. Replace each
   `unsafe` implementation with safe code that has the same observable behavior: `Bytes` holds a
   `Vec<u8>` instead of a shared, reference-counted pointer.
3. Keep the behavior on every input, including panics and non-termination: if the crate panics or
   loops, the model must too. A proof that code returns then shows it never reaches those inputs.
4. Model only what callers need. Charon keeps the items that a model lacks as the real crate has
   them: without a body, so that Aeneas reports a call to one.
5. Add differential tests in `differential/` for every item, with inputs that reach each panic.
6. State the assumptions in `[package.metadata.model]`.

`#![forbid(unsafe_code)]` is required in every model.

## Using models

Translate each model with Charon, then pass it to Charon when translating your crate:

```sh
(cd models/bytes && charon cargo --preset=aeneas --translate-all-methods --dest-file bytes.llbc)
charon cargo --preset=aeneas --models models/bytes/bytes.llbc ...
```

The `--models` option is on the `rust-models` branch of
[vicsn/charon](https://github.com/vicsn/charon/tree/rust-models).
[cargo lawful](https://github.com/vicsn/cargo-lawful) 0.3 does both steps from `lawful.toml`:

```toml
[models]
git = "https://github.com/vicsn/aeneas-models"
rev = "<commit>"
crates = ["bytes", "num-traits"]
```

## Testing

```sh
cd differential && cargo test
```

CI also translates every model with Charon, so that a model that Charon or Aeneas cannot translate
fails early.

## License

MIT or Apache-2.0, at your option. Each model follows the source of the crate it models, under that
crate's license (`bytes` and `num-traits` are MIT or MIT/Apache-2.0).

## Commonware proofs

`proofs/` holds the handwritten Lean libraries for Commonware's Rust laws. Keep this
checkout beside the monorepo, then run `cargo lawful check` from the monorepo. Its
`lawful.toml` selects the toolchain, dependency models and proof directory. The generated
`<Lib>.Gen` modules live only in the monorepo's build directory.
