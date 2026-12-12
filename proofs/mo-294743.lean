import OMAStatements.S_mo_294743
import Mathlib

-- Problem: mo-294743
-- Upstream: https://mathoverflow.net/questions/294743
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_294743

open OMA.S_mo_294743 Finsupp

variable {K : Type*} [Field K] (D : Fibres K)
variable {P R : Type*} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

private theorem commutes_iff_natural (T : D.Entry → R) :
    D.Commutes T ↔ D.NaturalFamily T := by
  simp only [Fibres.Commutes, Fibres.NaturalFamily, Fibres.rel, map_sub, map_sum,
    linearCombination_single, Algebra.smul_def, sub_eq_zero]
  have h (X Y : D.Obj) (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)) :
      (∑ k, T ⟨Y, i, k⟩ * algebraMap K R (D.b f k j)) =
        ∑ k, algebraMap K R (D.b f k j) * T ⟨Y, i, k⟩ := by
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [h]

private def relations : Set (D.Entry →₀ K) :=
  {v | ∃ (X Y : D.Obj) (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)),
    v = D.rel f i j}

private theorem rel_mem (X Y : D.Obj) (f : D.Arrow X Y) (i j) :
    D.rel f i j ∈ relations D :=
  ⟨X, Y, f, i, j, rfl⟩

private theorem span_le_ker (T : D.Entry → R) (hT : D.NaturalFamily T) :
    Submodule.span K (relations D) ≤ LinearMap.ker (linearCombination K T) := by
  apply Submodule.span_le.mpr
  rintro v ⟨X, Y, f, i, j, rfl⟩
  exact LinearMap.mem_ker.mpr (hT f i j)

private theorem combination_after {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {c : D.Entry → V} {T : D.Entry → W}
    (l : V →ₗ[K] W) (hl : ∀ i, l (c i) = T i) (v : D.Entry →₀ K) :
    l (linearCombination K c v) = linearCombination K T v := by
  rw [apply_linearCombination, show l ∘ c = T from funext hl]

private theorem combination_ker {c : D.Entry → P} (hc : D.DualData c) :
    LinearMap.ker (linearCombination K c) = Submodule.span K (relations D) := by
  let S := Submodule.span K (relations D)
  refine le_antisymm ?_ ?_
  · intro v hv
    by_contra hvS
    have hq : S.mkQ v ≠ 0 := by
      simpa only [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hvS
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hq
    let L : (D.Entry →₀ K) →ₗ[K] K := l.comp S.mkQ
    let T : D.Entry → K := fun i => L (single i 1)
    have hL : ∀ w, L w = linearCombination K T w := by
      have he : L = linearCombination K T := by
        apply Finsupp.lhom_ext
        intro i a
        rw [linearCombination_single, ← Finsupp.smul_single_one i a, map_smul]
      intro w
      rw [← he]
    have hT : D.NaturalFamily T := by
      intro X Y f i j
      rw [← hL]
      have hmem : D.rel f i j ∈ S := Submodule.subset_span (rel_mem D X Y f i j)
      change l (S.mkQ (D.rel f i j)) = 0
      have hz : S.mkQ (D.rel f i j) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmem
      rw [hz, map_zero]
    exact hl (by
      change L v = 0
      rw [hL]
      exact (hc.equalOnFamilies v).mp (LinearMap.mem_ker.mp hv) T hT)
  · apply Submodule.span_le.mpr
    rintro v ⟨X, Y, f, i, j, rfl⟩
    exact LinearMap.mem_ker.mpr ((hc.equalOnFamilies _).mpr fun T hT => hT f i j)

private theorem linear_ext {c : D.Entry → P}
    (hc : Function.Surjective (linearCombination K c))
    {l m : P →ₗ[K] R} (h : ∀ i, l (c i) = m (c i)) : l = m := by
  ext p
  obtain ⟨v, rfl⟩ := hc p
  exact (combination_after D l h v).trans (combination_after D m (fun _ => rfl) v).symm

private theorem linear_iff {c : D.Entry → P} (hc : D.DualData c) (T : D.Entry → R) :
    D.Commutes T ↔ ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
  rw [commutes_iff_natural]
  constructor
  · intro hT
    have hker : LinearMap.ker (linearCombination K c) ≤
        LinearMap.ker (linearCombination K T) := by
      rw [combination_ker D hc]
      exact span_le_ker D T hT
    let e := (linearCombination K c).quotKerEquivOfSurjective hc.finiteExpansion
    let l := ((LinearMap.ker (linearCombination K c)).liftQ (linearCombination K T) hker).comp
      e.symm.toLinearMap
    have hl (i : D.Entry) : l (c i) = T i := by
      have he : e.symm (c i) = (LinearMap.ker (linearCombination K c)).mkQ (single i 1) := by
        apply e.injective
        simp [e, LinearMap.quotKerEquivOfSurjective_apply_mk]
      simp [l, he]
    exact ⟨l, hl, fun m hm => linear_ext D hc.finiteExpansion (fun i => (hm i).trans (hl i).symm)⟩
  · rintro ⟨l, hl, _⟩ X Y f i j
    have hz : linearCombination K c (D.rel f i j) = 0 := by
      apply (hc.equalOnFamilies _).mpr
      exact fun U hU => hU f i j
    rw [← combination_after D l hl, hz, map_zero]

private theorem map_mul_of_entries {c : D.Entry → P} (hc : D.DualData c)
    (l : P →ₗ[K] R) (h : ∀ i j, l (c i * c j) = l (c i) * l (c j)) (p q : P) :
    l (p * q) = l p * l q := by
  have extend (x : P) (hx : ∀ i, l (x * c i) = l x * l (c i)) (y : P) :
      l (x * y) = l x * l y := by
    have he := linear_ext D hc.finiteExpansion
      (l := l.comp (LinearMap.mulLeft K x)) (m := (LinearMap.mulLeft K (l x)).comp l) hx
    exact LinearMap.congr_fun he y
  apply extend p
  intro i
  rw [mul_comm p, mul_comm (l p), extend (c i) (h i) p]

private theorem result (c : D.Entry → P) (hc : D.DualData c) :
    (∀ T : D.Entry → R, D.Commutes T ↔
      ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i) ∧
    (∀ T : D.Entry → R, D.Commutes T ∧ D.TensorCompatible T ↔
      ∃! χ : P →ₐ[K] R, ∀ i, χ (c i) = T i) := by
  refine ⟨linear_iff D hc, fun T => ⟨?_, ?_⟩⟩
  · rintro ⟨hT, hu, ht⟩
    obtain ⟨l, hl, huniq⟩ := (linear_iff D hc T).mp hT
    have h₁ : l 1 = 1 := by rw [← hc.counit, hl, hu]
    have hm i j : l (c i * c j) = l (c i) * l (c j) := by
      rw [← hc.coproduct, hl, ht, hl, hl]
    let χ := AlgHom.ofLinearMap l h₁ (map_mul_of_entries D hc l hm)
    exact ⟨χ, hl, fun ψ hψ => AlgHom.toLinearMap_injective (huniq ψ.toLinearMap hψ)⟩
  · rintro ⟨χ, hχ, _⟩
    refine ⟨(linear_iff D hc T).mpr ⟨χ.toLinearMap, hχ, ?_⟩, ?_, ?_⟩
    · intro l hl
      exact linear_ext D hc.finiteExpansion (fun i => (hl i).trans (hχ i).symm)
    · rw [← hχ, hc.counit, map_one]
    · intro i j
      rw [← hχ, hc.coproduct, map_mul, hχ, hχ]

end OMA.Aux_mo_294743

theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c hc R _ _
  exact OMA.Aux_mo_294743.result D c hc
