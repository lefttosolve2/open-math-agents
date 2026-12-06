import OMAStatements.S_arxiv_1810_09509

namespace OMA.Sol_arxiv_1810_09509

open Polynomial OMA.S_arxiv_1810_09509

variable {k : Type*} [Field k]

lemma theta_word (lam : k) (L : List (Fin 2)) :
    theta lam (L.map (FreeAlgebra.ι k)).prod =
      lam ^ L.count 0 • (L.map (FreeAlgebra.ι k)).prod := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    fin_cases c
    · simp [theta, pow_succ, smul_smul, mul_comm]
    · simp [theta]

lemma theta_P (lam : k) (j i : ℕ) : theta lam (P k j i) = lam ^ i • P k j i := by
  unfold P
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_filter] at hw
  have : (List.ofFn fun l => FreeAlgebra.ι k (w l)) = (List.ofFn w).map (FreeAlgebra.ι k) := by
    rw [List.map_ofFn]
    rfl
  rw [this, theta_word, hw.2]

lemma natDegree_scale (g : k[X]) {lam : k} (hlam : lam ≠ 0) :
    (g.comp (C lam * X)).natDegree = g.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X lam hlam, mul_one]

lemma theta_sigma (g : k[X]) {lam : k} (hlam : lam ≠ 0) (j : ℕ) :
    theta lam (sigma g j) = (lam ^ j)⁻¹ • sigma (g.comp (C lam * X)) j := by
  unfold sigma
  rw [natDegree_scale g hlam]
  simp only [map_sub, map_sum, map_smul, theta_P, map_pow, smul_sub, Finset.smul_sum, smul_smul,
    comp_C_mul_X_coeff]
  have h1 : theta lam (FreeAlgebra.ι k 1) = FreeAlgebra.ι k 1 := by simp [theta]
  rw [h1]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_Icc.1 hi).1
    rw [pow_sub₀ _ hlam hji]
    congr 1
    ring
  · congr 1
    field_simp

lemma Ig_le (g : k[X]) {lam : k} (hlam : lam ≠ 0) :
    ∀ y ∈ Ig g, theta lam y ∈ Ig (g.comp (C lam * X)) := by
  intro y hy
  have : Ig g ≤ (Ig (g.comp (C lam * X))).comap (theta lam) := by
    rw [Ig, TwoSidedIdeal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap (theta lam), theta_sigma g hlam, Algebra.smul_def]
    refine TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ?_)
    exact ⟨j, by rwa [natDegree_scale g hlam], rfl⟩
  exact (TwoSidedIdeal.mem_comap (theta lam)).1 (this hy)

lemma theta_inv (lam : k) (hlam : lam ≠ 0) (y : FreeAlgebra k (Fin 2)) :
    theta lam (theta lam⁻¹ y) = y := by
  have : (theta lam).comp (theta lam⁻¹) = AlgHom.id k _ := by
    ext c
    fin_cases c <;> simp [theta, smul_smul, inv_mul_cancel₀ hlam]
  exact congr($this y)

lemma comp_scale_inv (g : k[X]) {lam : k} (hlam : lam ≠ 0) :
    (g.comp (C lam * X)).comp (C lam⁻¹ * X) = g := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlam, C_1,
    one_mul, comp_X]

/-- The map `A0 g → A0 g'` induced by `θ_λ`. -/
noncomputable def qmap (lam : k) (g g' : k[X]) (h : ∀ y ∈ Ig g, theta lam y ∈ Ig g') :
    A0 g →ₐ[k] A0 g' :=
  { (Ig g).ringCon.lift ((Ig g').ringCon.mk'.comp (theta lam).toRingHom) (fun x y hxy => by
      change ((theta lam x : FreeAlgebra k (Fin 2)) : A0 g') = (theta lam y : A0 g')
      rw [RingCon.eq, TwoSidedIdeal.rel_iff, ← map_sub]
      exact h _ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)) with
    commutes' := fun r => by
      change ((theta lam (algebraMap k _ r) : FreeAlgebra k (Fin 2)) : A0 g') = _
      rw [AlgHom.commutes]
      rfl }

lemma qmap_coe (lam : k) (g g' : k[X]) (h : ∀ y ∈ Ig g, theta lam y ∈ Ig g')
    (y : FreeAlgebra k (Fin 2)) : qmap lam g g' h (y : A0 g) = (theta lam y : A0 g') := rfl

end OMA.Sol_arxiv_1810_09509

open Polynomial OMA.S_arxiv_1810_09509 OMA.Sol_arxiv_1810_09509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509.main := by
  intro k _ g _ _ lam hlam
  have h1 := Ig_le g hlam
  have h2 : ∀ y ∈ Ig (g.comp (C lam * X)), theta lam⁻¹ y ∈ Ig g := by
    intro y hy
    have := Ig_le (g.comp (C lam * X)) (inv_ne_zero hlam) y hy
    rwa [comp_scale_inv g hlam] at this
  refine ⟨?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact h1 z hz
    · intro hy
      exact ⟨theta lam⁻¹ y, h2 y hy, theta_inv lam hlam y⟩
  · refine ⟨AlgEquiv.ofAlgHom (qmap lam _ _ h1) (qmap lam⁻¹ _ _ h2) ?_ ?_, fun y => rfl⟩
    · refine AlgHom.ext fun q => ?_
      obtain ⟨y, rfl⟩ := (Ig (g.comp (C lam * X))).ringCon.mk'_surjective q
      change ((theta lam (theta lam⁻¹ y) : FreeAlgebra k (Fin 2)) : A0 (g.comp (C lam * X))) = _
      rw [theta_inv lam hlam]
      rfl
    · refine AlgHom.ext fun q => ?_
      obtain ⟨y, rfl⟩ := (Ig g).ringCon.mk'_surjective q
      change ((theta lam⁻¹ (theta lam y) : FreeAlgebra k (Fin 2)) : A0 g) = _
      have := theta_inv lam⁻¹ (inv_ne_zero hlam) y
      rw [inv_inv] at this
      rw [this]
      rfl
