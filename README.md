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

## Models

| Model | Versions | Features | Items |
|---|---|---|---|
| [`bytes`](models/bytes) | `>=1.12.1, <2` | `std` (default) | `Bytes`, `BytesMut`, `Buf`, `BufMut` (part) |
| [`num-traits`](models/num-traits) | `>=0.2.19, <0.3` | `std` (default) | `ToPrimitive` for `u32`, `u64` (part) |

> [!IMPORTANT]
> The model of `num-traits` assumes a 64-bit target: `usize` has 64 bits, so `to_usize` of a
> `u32` or `u64` always succeeds. On a 32-bit target, `num-traits` returns `None` for a `u64`
> above `u32::MAX`, and a proof that relies on this model does not hold there.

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
