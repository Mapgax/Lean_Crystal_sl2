# Proposal for TauCeti: partial morphisms of normal crystals

Module: `CrystalSL2/PartialHom.lean`, checked against TauCeti at commit `34fa879` (`main-2026-12-15`).
Suggested place upstream: `TauCeti/RepresentationTheory/Crystal/PartialHom.lean`. Nothing has been submitted.

## What the module provides

For any root datum `P` with base `b`, in the namespace `TauCeti.NormalCrystal`:

- `PartialHom c d`: a map `B → Option B'`, where `none` is Kashiwara's 0. Where it is defined it preserves `wt` and
  every `ε i`. It commutes with `e i` when the images of x and of `e i x` are both defined.
- Derived: it preserves `φ i` (`φ_of_eq_some`) and commutes with `f i` in the same sense (`f_of_eq_some`).
- `PartialHom.id`, `comp`, `id_comp`, `comp_id`, `comp_assoc`, `ext`, a coercion to functions, and the zero morphism with
  `comp_zero`, `zero_comp`.
- `StrictHom.toPartialHom`: injective, and compatible with identities and composition.

It imports only `TauCeti.RepresentationTheory.Crystal.Basic`.

## Why `StrictHom` is not enough

`StrictHom` is a total map `B → B'`. Its docstring says that Kashiwara's morphisms may also send elements to 0 and that it
covers only the case where none is. Evaluation L(1) ⊗ L(1) → L(0) for sl₂ is an example outside this case: no `StrictHom`
exists between these crystals, since weights would not match. `ev` in `Finite.lean` is this map as a `PartialHom`.

## Why these axioms

- The conditions on `φ i` and `f i` follow from the others, so they are theorems. `StrictHom` is set up the same way.
- The condition on `ε i` does not follow. Sending the middle of L(2) to the point of L(0), and the rest to 0, satisfies the
  conditions on `wt` and `e` but not the one on `ε`.

## Open questions for upstream

1. **Roadmap.** `AGENTS.md` accepts new mathematics only if it serves a target in the TauCetiRoadmap repository. That
   repository is not part of the local copy, so this has not been checked. Without a target the pull request would be out of scope.
2. **Which morphisms?** This is Kashiwara's weaker notion. It is not strict: keeping the highest element of L(1) and sending
   the other one to 0 is an endomorphism, so Schur's lemma fails. Strict partial morphisms, which commute with all `e i`, `f i` including
   the value 0, could be a second structure or a predicate.
3. **Name.** `PartialHom`, or `Hom` next to `StrictHom`?
4. **Category.** `NormalCrystalCat` uses `StrictHom`. A category with partial morphisms needs a type of its own.
5. **Generality.** The same definition makes sense for `KashiwaraCrystal`, where `ε` may be −∞ and `φ = ε + ⟨wt, h⟩` is an axiom.

## Checks

- Compiles without warnings under the linter options of TauCeti's lakefile.
- Passes the environment linters that Lean's Batteries library runs with `#lint`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Not run: `lake lint` in TauCeti. It downloads its checker from GitHub.
- Not done: the pull request template's search for duplicates in open pull requests.
