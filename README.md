# A counterexample to the absolute pro-p Grothendieck conjecture, found in constantterm/gln and independently checked

**Claim (proved in gln, checked here).**
- **Setting.** Let p be an odd prime. Let K/ℚ_p be a finite extension with p ∤ [K:ℚ_p] ≥ 3, and with K linearly disjoint from ℚ_p(μ_p).
- **Conclusion.** There is an uncountable set Z ⊆ K ∖ {0, 1} such that, for all distinct x, x′ ∈ Z:
  - the curves U_x = P¹_K ∖ {0, 1, x, ∞} and U_{x′} have isomorphic geometrically pro-p étale fundamental groups, as topological groups;
  - they are not isomorphic as schemes. There is no ring isomorphism K[t, 1/(t(t−1)(t−x))] ≅ K[t, 1/(t(t−1)(t−x′))].
- **Existence.** Such fields K exist for every odd p.

This gives a negative answer to the absolute (weak) form of the geometrically pro-p Grothendieck conjecture for hyperbolic curves over p-adic local fields. That conjecture is open in the literature (cf. S. Tsujimura, *On pro-p anabelian geometry for hyperbolic curves of genus 0 over p-adic fields*, RIMS-1983, 2024, revised 2026).

**Proof:** the anonymous repository [constantterm/gln](https://github.com/constantterm/gln) (MIT licence), commit `9924a353b78b2920c20fdf585ae0e302d6206451`. The theorem is `ProPGrothendieck.ForallProSigmaSurfaceQuotients.uncountableFourPuncturedLines_holds` in `AnabelianGeometry/ProPGrothendieckConjecture/AbsoluteProP/Main.lean`.

**This repository contributes:**
- the identification of this result as a counterexample to the absolute pro-p Grothendieck conjecture, which is open in the literature;
- an independent Lean restatement using only Mathlib definitions;
- non-degeneracy checks;
- a build record.

## Contents

| File | |
|---|---|
| `Verify.lean` | The restatement and the checks. Lean has to accept gln's proof terms against these Mathlib-only definitions. |
| `verify-output.txt` | Output of `lake env lean Verify.lean`. |
| `cone.txt` | The 12,428 gln files that the theorem imports, directly or indirectly. |
| `buildwatch.sh` | The build wrapper used for a build on limited disk. |

## Checked (`Verify.lean`)

| Theorem | Statement | Proof term |
|---|---|---|
| `check` | the claim above, for every p and K satisfying the hypotheses | `uncountableFourPuncturedLines_holds` |
| `counterexample_exists` | for every odd prime q, some K/ℚ_q carries such an uncountable family | `satisfiable` composed with `check` |
| `satisfiable` | for every odd prime q, some K/ℚ_q meets all the hypotheses | gln `ap_head` |
| `nondegenerate` | the geometric part of each group is non-abelian | gln `ap_head` |
| `free_rank_three` | the geometric part has the universal property of the free pro-p group on the cusps 0, 1, x | gln `j_fr` |
| `kernel_normal_closed` | the subgroup divided out is normal and closed, so the group is exactly the extension of G_K by the pro-p geometric quotient | gln `family_proPGroup_holds` |
| `core_le_geom` | the subgroup divided out lies in Gal(K(t)‾/K̄(t)), so all of G_K survives | Mathlib, from the definitions |
| `profinite` | each group is compact, Hausdorff and totally disconnected | gln `j_m1` |

Every one of these, and gln's `uncountableFourPuncturedLines_holds` and `ap_head`, prints exactly `[propext, Classical.choice, Quot.sound]`.

The main statement as checked:

```lean
theorem check : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 →
    (¬ p ∣ Module.finrank ℚ_[p] K ∧
      ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → (minpoly K ζ).natDegree = (minpoly ℚ_[p] ζ).natDegree) →
    3 ≤ Module.finrank ℚ_[p] K →
    ∃ Z : Set K, ¬ Z.Countable ∧ 0 ∉ Z ∧ 1 ∉ Z ∧ Z.Pairwise fun x x' =>
      IsoP p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x')) ∧
      IsEmpty (Localization.Away (X * (X - 1) * (X - C x)) ≃+*
        Localization.Away (X * (X - 1) * (X - C x')))
```

`IsoP`, `PiP`, `kerP`, `cusps`, `Geom` and `tc` are defined at the top of `Verify.lean` using Mathlib only.

## Build record

- **Toolchain:** Lean `v4.34.1` and Lake 5.0.0, with gln's own `lakefile.toml` and `lake-manifest.json`.
- **Mathlib:** commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, an upstream leanprover-community commit. Its `.olean` files came from `lake exe cache get`.
- **Build:** `lake build +AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Main` finished with `Build completed successfully (21351 jobs)` and 0 errors, on 2026-12-29.
- **Pre-build scan of the 12,428 files:** none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `run_cmd`, `elab`, `macro`, `#exit` or `debug.*` options.

## Reproduce

This needs disk space for the full gln repository. Lake compiles only the files the theorem imports, which takes about 3 hours with 8 jobs.

```bash
git clone https://github.com/constantterm/gln && cd gln && git checkout 9924a353b78b2920c20fdf585ae0e302d6206451
```

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=8 lake build +AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Main
```

```bash
lake env lean /path/to/Verify.lean
```

**Lower-disk variant.**
1. Extract only the files in `cone.txt` from the commit tarball:
   ```bash
   sed 's#^#gln-9924a353b78b2920c20fdf585ae0e302d6206451/#' cone.txt > list.txt
   curl -sL https://codeload.github.com/constantterm/gln/tar.gz/9924a353b78b2920c20fdf585ae0e302d6206451 | tar -xzf - --strip-components 1 -T list.txt
   ```
2. Add gln's `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`.
3. Build through `buildwatch.sh`. Lake writes a file of about 8 MB per module into `.lake/build/ir/*.setup.json`, and the script deletes these as it goes.

## Trust base and limits

- **Kernel.** The kernel of Lean `v4.34.1`.
- **Mathlib was not replayed.** Its `.olean` files are trusted, and `leanchecker` has not been run.
- **Modelling.** That `PiP` is the étale Π^(p) of U_x rests on the standard Galois-theoretic description through the function field. This is not formalized.
- **Review.** None of this has been peer reviewed, and there is no human-readable proof yet of the key step, gln's `SectionsWithEqualNorms`.
