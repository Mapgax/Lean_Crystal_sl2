# sl₂-crystals in Lean 4

Kashiwara crystals for sl₂, and an action of the finite crystals L(n) on graded Harish-Chandra-type strings. The project builds on
[TauCeti](https://github.com/TauCetiProject/TauCeti) and Mathlib. No proof uses `sorry`.

## What is proved

| Result | Lean name |
|---|---|
| Clebsch–Gordan for crystals: L(n) ⊗ L(m) ≅ L(n+m) ⊕ L(n+m−2) ⊕ … ⊕ L(n−m) for m ≤ n, by an explicit "hook" bijection | `cgIso`, `clebschGordan` |
| L(1) is not self-dual as a crystal, for morphisms that may send elements to 0 | `not_dual`, `no_selfDuality` |
| Such partial morphisms, for any root datum, with identity and composition | `TauCeti.NormalCrystal.PartialHom` |
| The original shift rule for the action ⊙ is not associative: a counterexample | `HC.not_monoidalAt` |
| With corrected shifts, (L(n) ⊗ L(m)) ⊙ X and L(n) ⊙ (L(m) ⊙ X) have the same components and shifts | `Comp.monoidalAt` |
| The strings of ⊙ are Kashiwara crystals after re-weighting, and L(n) ⊗ string splits into the n + 1 strings of ⊙ | `Kashiwara.tensor_verma_eq`, `Kashiwara.tops_eq_odot` |
| Finite crystals embed into Kashiwara crystals compatibly with ⊗, and the chapter's +ρ step is translation, not a crystal operator | `Kashiwara.ofNormal_tensor`, `Kashiwara.hc_not_string`, `Kashiwara.verma_tensor_rho`, `Kashiwara.middle_wall` |
| An explicit associativity for ⊙ that satisfies the pentagon and the unit laws | `alpha_isCoherent` |
| Translation functors as sl_∞ operators: exact away from the wall, EF = 1 + q² at the wall, and no rescaling gives sl_∞ there | `Kashiwara.EF_away`, `Kashiwara.EF_wall`, `Kashiwara.wall_obstruction` (`SlInfty.lean`) |
| The corrected rule is the gl₂ action on V_∞ ⊗ V_∞ through the quantum coproduct, for all n, after two graded normalizations | `Kashiwara.toComp_glF`, `Kashiwara.gl_recursion` (`Gl2Reading.lean`) |
| Prototype for gl_n: the iterated quantum coproduct on V_∞^{⊗n}; for n = 2 it gives the gl₂ step above; [2] and [3]! on the deepest wall (checked for small a) | `GlN.glF_eq_coprodF`, `GlN.wall_two`, `GlN.wall_three` (`GlN.lean`) |
| The literal rule is the corrected one cut off at the wall, and no relabelling makes it associative | `Kashiwara.HC_component_shift`, `Kashiwara.HC_not_monoidalAt_relabel` |

All names are in the namespace `CrystalSL2`, except `PartialHom`.

The results about ⊙ concern components with a start and a shift. They are not statements about modules.

## Where to start

Read [LEAN_WALKTHROUGH.md](LEAN_WALKTHROUGH.md). It is written for readers who know crystals but not Lean.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake cache get --package=TauCeti
lake build
```

The first two commands download the prebuilt files of Mathlib and TauCeti (several GB). The versions are pinned:

- Lean: `leanprover/lean4:v4.37.0-rc2`
- TauCeti: snapshot `main-2026-12-15`, commit `34fa879`

Warnings count as errors, including the one for `sorry`.

## Status

- The definitions, proofs and documentation were written with AI assistance (Claude). Lean checks the proofs. It does not check that the definitions
  say what is intended.
- No independent expert has reviewed the statements.
- The action ⊙ and its shifts come from an unpublished chapter and the author's dissertation, in the author's own reading.
- Nothing here is claimed to be new. The literature has not been checked thoroughly.

## License

Apache 2.0, see [LICENSE](LICENSE).
