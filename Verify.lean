import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Main

/-!
Independent restatement of gln's `UncountableFourPuncturedLines`, written from scratch
with Mathlib definitions only.  `check` below is proved by gln's theorem, so Lean confirms
that gln's statement unfolds to exactly this one.

`PiP p f` is the geometrically pro-`p` étale fundamental group `Π^{(p)}` of the curve
`Spec K[t, 1/f]` over `K` (for `f = t(t-1)(t-x)` the curve `P¹ \ {0, 1, x, ∞}`): the Galois group of `M / K(t)`, where `M` is the maximal
pro-`p` extension of `K̄(t)` unramified outside the cusps.
-/

set_option maxSynthPendingDepth 3
noncomputable section
namespace VerifyAbsoluteProP
open Polynomial IntermediateField

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

/-- the algebraic closure of `K(t)` -/
abbrev Om (K : Type) [Field K] : Type := AlgebraicClosure (RatFunc K)

/-- the coordinate `t` -/
noncomputable def tc (K : Type) [Field K] : Om K := algebraMap (RatFunc K) (Om K) RatFunc.X

/-- the geometric Galois group `Gal(K(t)^sep / K̄(t))` inside `Gal(K(t)^sep / K(t))` -/
def Geom : Subgroup (Om K ≃ₐ[K⟮tc K⟯] Om K) := fixingSubgroup _ {z : Om K | IsAlgebraic K z}

/-- places of `K(t)` at which `f(t)` is not a unit: the zeros of `f` and `∞` -/
def cusps (f : K[X]) : Set (ValuationSubring K⟮tc K⟯) :=
  {U | U.valuation (aeval (AdjoinSimple.gen K (tc K)) f) ≠ 1}

/-- kernel of the maximal pro-`p` quotient of the geometric group unramified outside the cusps:
the intersection of all normal open subgroups of `p`-power index containing every inertia
group at a place (trivial on constants) not lying over a cusp -/
noncomputable def kerP (f : K[X]) : Subgroup (Geom (K := K)) :=
  sInf {U | U.Normal ∧ IsOpen (U : Set (Geom (K := K))) ∧ (∃ e, U.index = p ^ e) ∧
    ∀ V : ValuationSubring (Om K), (V ≠ ⊤ ∧ ∀ z, IsAlgebraic K z → z ∈ V) →
      V.comap (algebraMap K⟮tc K⟯ (Om K)) ∉ cusps f →
      ∀ s : Geom (K := K), (∀ z ∈ V, V.valuation (s.1 z - z) < 1) → s ∈ U}

/-- `Π^{(p)}` of `Spec K[t, 1/f]`, with the quotient (profinite) topology -/
abbrev PiP (f : K[X]) : Type :=
  (Om K ≃ₐ[K⟮tc K⟯] Om K) ⧸ ((kerP p f).map (Geom (K := K)).subtype).normalCore

omit [Fact p.Prime] in
/-- the arithmetic part survives: everything `PiP` divides out lies inside the geometric subgroup
`Gal(K(t)^sep / K̄(t))`, so `PiP p f` still maps onto `Gal(K(t)^sep / K(t)) / Geom ≅ Gal(K̄/K)`;
it is not the bare geometric group, whose isomorphism type depends only on the number of cusps -/
theorem core_le_geom (f : K[X]) :
    ((kerP p f).map (Geom (K := K)).subtype).normalCore ≤ Geom (K := K) :=
  (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le _)

/-- `Π^{(p)}` of the two curves are isomorphic as topological groups -/
def IsoP (f g : K[X]) : Prop := Nonempty (PiP p f ≃ₜ* PiP p g)

/-- `PiP p f` is a profinite group: a compact, Hausdorff, totally disconnected topological group -/
def ProfiniteP (f : K[X]) : Prop :=
  IsTopologicalGroup (PiP p f) ∧ CompactSpace (PiP p f) ∧ T2Space (PiP p f) ∧ TotallyDisconnectedSpace (PiP p f)

theorem check : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 →
    (¬ p ∣ Module.finrank ℚ_[p] K ∧
      ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → (minpoly K ζ).natDegree = (minpoly ℚ_[p] ζ).natDegree) →
    3 ≤ Module.finrank ℚ_[p] K →
    ∃ Z : Set K, ¬ Z.Countable ∧ 0 ∉ Z ∧ 1 ∉ Z ∧ Z.Pairwise fun x x' =>
      IsoP p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x')) ∧
      IsEmpty (Localization.Away (X * (X - 1) * (X - C x)) ≃+*
        Localization.Away (X * (X - 1) * (X - C x'))) :=
  ProPGrothendieck.ForallProSigmaSurfaceQuotients.uncountableFourPuncturedLines_holds


/-- non-degeneracy: the geometric part of `Π^{(p)}` is non-abelian for every `x`, so the
kernel is not the whole geometric group and the groups do not collapse to `Gal(K̄/K)` -/
theorem nondegenerate : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 → ∀ x : K,
    ∃ s ∈ Geom (K := K), ∃ u ∈ Geom (K := K),
      (QuotientGroup.mk (s * u) : PiP p (X * (X - 1) * (X - C x))) ≠ QuotientGroup.mk (u * s) := by
  intro p _ K _ _ _ hp x
  have hf : (X * (X - 1) * (X - C x) : K[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero x)
    simpa using X_sub_C_ne_zero (1 : K)
  have h0 : (X * (X - 1) * (X - C x) : K[X]).IsRoot 0 := by simp
  have h1 : (X * (X - 1) * (X - C x) : K[X]).IsRoot 1 := by simp
  obtain ⟨_, hM⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.ap_head.2.2.2.2.1 p K hp
    (X * (X - 1) * (X - C x)) 0 1 hf zero_ne_one h0 h1
  obtain ⟨_, _, _, h⟩ := hM
  exact h


/-- the hypotheses of `check` are satisfiable: for every odd prime `q` there is a finite
extension `K / ℚ_q` with `q ∤ [K : ℚ_q] ≥ 3` and `K` linearly disjoint from `ℚ_q(μ_q)` -/
theorem satisfiable : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 →
    ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[q] K), FiniteDimensional ℚ_[q] K ∧
      ¬ q ∣ Module.finrank ℚ_[q] K ∧
      (∀ ζ : AlgebraicClosure K, ζ ^ q = 1 → (minpoly K ζ).natDegree = (minpoly ℚ_[q] ζ).natDegree) ∧
      3 ≤ Module.finrank ℚ_[q] K := by
  intro q _ hq2
  have h := ProPGrothendieck.ForallProSigmaSurfaceQuotients.ap_head.2.2.2.2.2 q Fact.out hq2
  by_contra H
  apply h
  rintro p _ K _ _ _ _ rfl ⟨hc1, hc2⟩ h3 S x _ _
  exact H ⟨K, inferInstance, inferInstance, inferInstance, hc1, hc2, h3⟩

/-- `Π^{(p)}_x` is a profinite group: a compact, Hausdorff, totally disconnected topological group -/
theorem profinite : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 → ∀ x : K,
    ProfiniteP p (X * (X - 1) * (X - C x)) := by
  intro p _ K _ _ _ hp x
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hf : (X * (X - 1) * (X - C x) : K[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero x)
    simpa using X_sub_C_ne_zero (1 : K)
  obtain ⟨hP, -⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.j_m1 p K (X * (X - 1) * (X - C x)) 0 1 hp
    ⟨(IsAlgClosed.lift : K →ₐ[ℚ_[p]] PadicAlgCl p).toRingHom⟩ hf zero_ne_one (by simp) (by simp)
  unfold ProfiniteP
  exact ⟨hP.toIsTopologicalGroup, hP.toCompactSpace, hP.toT2Space, hP.toTotallyDisconnectedSpace⟩

/-- the subgroup divided out is already normal and closed in `Gal(K(t)^sep / K(t))`, so taking the
normal core changes nothing: `PiP p f` is `Gal(K(t)^sep / K(t))` modulo exactly the pro-`p` kernel,
i.e. an extension of `Gal(K(t)^sep / K(t)) / Geom ≅ Gal(K̄/K)` by `Geom / kerP p f` -/
theorem kernel_normal_closed : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 → ∀ f : K[X], f ≠ 0 →
    ((kerP p f).map (Geom (K := K)).subtype).Normal ∧
      IsClosed (((kerP p f).map (Geom (K := K)).subtype : Subgroup (Om K ≃ₐ[K⟮tc K⟯] Om K)) :
        Set (Om K ≃ₐ[K⟮tc K⟯] Om K)) ∧
      ((kerP p f).map (Geom (K := K)).subtype).normalCore = (kerP p f).map (Geom (K := K)).subtype := by
  intro p _ K _ _ _ hp f hf
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨ht, ha⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.transcendental_coordinate_and_isAlgebraic K
  obtain ⟨hN, hC, -⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.family_proPGroup_holds p K (Om K) (tc K) ∅ hp
    ⟨(IsAlgClosed.lift : K →ₐ[ℚ_[p]] PadicAlgCl p).toRingHom⟩ ht ha f hf
  have hN' : ((kerP p f).map (Geom (K := K)).subtype).Normal := hN
  exact ⟨hN', hC, @Subgroup.normalCore_eq_self _ _ _ hN'⟩

open scoped Classical in
/-- the geometric part `Geom / kerP` is the free pro-`p` group on the three finite cusps `0, 1, x`:
it has the universal property for maps to finite `p`-groups.  In particular it is not nilpotent -/
theorem free_rank_three : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K], p ≠ 2 → ∀ x : K, x ≠ 0 → x ≠ 1 →
    ∃ a : ({(0 : K), 1, x} : Finset K) → Geom (K := K), ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      ∀ α : ({(0 : K), 1, x} : Finset K) → P, ∃! h : Geom (K := K) →* P,
        IsLocallyConstant h ∧ kerP p (X * (X - 1) * (X - C x)) ≤ h.ker ∧ h ∘ a = α := by
  intro p _ K _ _ _ hp x hx0 hx1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨ht, ha⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.transcendental_coordinate_and_isAlgebraic K
  have hpb : ProPGrothendieck.ForallProSigmaSurfaceQuotients.pb ({(0 : K), 1, x} : Finset K) =
      X * (X - 1) * (X - C x) := by
    rw [ProPGrothendieck.ForallProSigmaSurfaceQuotients.pb, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_singleton]
    · simp [mul_assoc]
    all_goals simp [zero_ne_one, Ne.symm hx0, Ne.symm hx1]
  obtain ⟨a, h⟩ := ProPGrothendieck.ForallProSigmaSurfaceQuotients.j_fr p K (Om K) (tc K) {(0 : K), 1, x} hp
    ⟨(IsAlgClosed.lift : K →ₐ[ℚ_[p]] PadicAlgCl p).toRingHom⟩ ht ha
  rw [hpb] at h
  have h' : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : ({(0 : K), 1, x} : Finset K) → P,
      ∃! g : Geom (K := K) →* P, IsLocallyConstant g ∧
        ((kerP p (X * (X - 1) * (X - C x))).map (Geom (K := K)).subtype).subgroupOf (Geom (K := K)) ≤ g.ker ∧
        g ∘ a = α := h
  rw [← Subgroup.comap_subtype, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)] at h'
  exact ⟨a, h'⟩

/-- the result unconditionally: for every odd prime `q` there is a finite extension `K / ℚ_q`
carrying an uncountable family of pairwise non-isomorphic four-punctured lines with pairwise
isomorphic `Π^{(p)}`.  This composes `satisfiable` with `check`, so Lean confirms the two use
exactly the same hypotheses on `K` -/
theorem counterexample_exists : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 →
    ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[q] K), FiniteDimensional ℚ_[q] K ∧
      ∃ Z : Set K, ¬ Z.Countable ∧ 0 ∉ Z ∧ 1 ∉ Z ∧ Z.Pairwise fun x x' =>
        IsoP q (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x')) ∧
        IsEmpty (Localization.Away (X * (X - 1) * (X - C x)) ≃+*
          Localization.Away (X * (X - 1) * (X - C x'))) := by
  intro q _ hq2
  obtain ⟨K, _, _, hfd, h1, h2, h3⟩ := satisfiable q hq2
  exact ⟨K, inferInstance, inferInstance, hfd, check q K hq2 ⟨h1, h2⟩ h3⟩

end VerifyAbsoluteProP
end

open ProPGrothendieck.ForallProSigmaSurfaceQuotients
#print axioms VerifyAbsoluteProP.check
#print axioms VerifyAbsoluteProP.nondegenerate
#print axioms VerifyAbsoluteProP.satisfiable
#print axioms VerifyAbsoluteProP.core_le_geom
#print axioms VerifyAbsoluteProP.profinite
#print axioms VerifyAbsoluteProP.kernel_normal_closed
#print axioms VerifyAbsoluteProP.free_rank_three
#print axioms VerifyAbsoluteProP.counterexample_exists
#print axioms uncountableFourPuncturedLines_holds
#print axioms groupDeterminesNeitherField_holds
#print axioms j_ad
#print axioms j_fr
#print axioms memberDegree_holds
#print axioms ap_head
