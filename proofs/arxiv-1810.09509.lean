import OMAStatements.S_arxiv_1810_09509
import Mathlib

open OMA.S_arxiv_1810_09509 Polynomial

namespace H1810

variable {k : Type*} [Field k]

lemma theta_x (lam : k) : theta lam (FreeAlgebra.ι k 0) = lam • FreeAlgebra.ι k 0 := by
  simp [theta]

lemma theta_a (lam : k) : theta lam (FreeAlgebra.ι k 1) = FreeAlgebra.ι k 1 := by
  simp [theta]

lemma theta_gen (lam : k) (L : List (Fin 2)) :
    theta lam ((L.map (FreeAlgebra.ι k)).prod) =
      lam ^ (L.count 0) • (L.map (FreeAlgebra.ι k)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    fin_cases a
    · simp [theta_x, List.count_cons, pow_succ, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
    · simp [theta_a, List.count_cons, smul_mul_assoc, mul_smul_comm]

lemma theta_P (lam : k) (j i : ℕ) : theta lam (P k j i) = lam ^ i • P k j i := by
  unfold P
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hc : (List.ofFn w).count 0 = i := (Finset.mem_filter.mp hw).2
  have e : (List.ofFn fun l => FreeAlgebra.ι k (w l)) = (List.ofFn w).map (FreeAlgebra.ι k) := by
    rw [List.map_ofFn]; rfl
  rw [e, theta_gen, hc]

lemma coeff_comp (g : k[X]) (lam : k) (n : ℕ) : (g.comp (C lam * X)).coeff n = g.coeff n * lam ^ n :=
  Polynomial.comp_C_mul_X_coeff

lemma deg_comp (g : k[X]) {lam : k} (h : lam ≠ 0) : (g.comp (C lam * X)).natDegree = g.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X lam h, mul_one]

lemma theta_sigma (g : k[X]) {lam : k} (h : lam ≠ 0) (j : ℕ) :
    lam ^ j • theta lam (sigma g j) = sigma (g.comp (C lam * X)) j := by
  unfold sigma
  rw [deg_comp g h, map_sub, map_sum, smul_sub, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
    rw [map_smul, theta_P, coeff_comp, smul_smul, smul_smul]
    congr 1
    have : lam ^ i = lam ^ j * lam ^ (i - j) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  · rw [map_smul, map_pow, theta_a, coeff_comp, smul_smul]
    congr 1; ring

lemma comp_comp (g : k[X]) {lam : k} (h : lam ≠ 0) :
    (g.comp (C lam * X)).comp (C lam⁻¹ * X) = g := by
  ext n
  rw [coeff_comp, coeff_comp, mul_assoc, ← mul_pow, mul_inv_cancel₀ h, one_pow, mul_one]

lemma theta_inv (lam : k) (h : lam ≠ 0) (z : FreeAlgebra k (Fin 2)) :
    theta lam (theta lam⁻¹ z) = z := by
  have : (theta lam).comp (theta lam⁻¹) = AlgHom.id k _ := by
    apply FreeAlgebra.hom_ext
    funext i
    fin_cases i
    · simp [theta_x, smul_smul, inv_mul_cancel₀ h]
    · simp [theta_a]
  exact AlgHom.congr_fun this z

lemma fwd (g : k[X]) {lam : k} (h : lam ≠ 0) (x : FreeAlgebra k (Fin 2)) (hx : x ∈ Ig g) :
    theta lam x ∈ Ig (g.comp (C lam * X)) := by
  have hle : Ig g ≤ TwoSidedIdeal.comap (theta lam : FreeAlgebra k (Fin 2) →+* FreeAlgebra k (Fin 2))
      (Ig (g.comp (C lam * X))) := by
    unfold Ig
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    have e : theta lam (sigma g j) = algebraMap k _ ((lam ^ j)⁻¹) * sigma (g.comp (C lam * X)) j := by
      rw [← theta_sigma g h j, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h), one_smul]
    show theta lam (sigma g j) ∈ _
    rw [e]
    apply TwoSidedIdeal.mul_mem_left
    apply TwoSidedIdeal.subset_span
    refine ⟨j, ?_, rfl⟩
    rw [deg_comp g h]; exact hj
  have := hle hx
  rwa [TwoSidedIdeal.mem_comap] at this

lemma fwd2 (g : k[X]) {lam : k} (h : lam ≠ 0) (x : FreeAlgebra k (Fin 2)) (hx : x ∈ Ig (g.comp (C lam * X))) :
    theta lam⁻¹ x ∈ Ig g := by
  have := fwd (g.comp (C lam * X)) (inv_ne_zero h) x hx
  rwa [comp_comp g h] at this

noncomputable def fmap (g : k[X]) {lam : k} (h : lam ≠ 0) :
    A0 g →ₐ[k] A0 (g.comp (C lam * X)) :=
  RingCon.liftₐ (Ig g).ringCon
    ((RingCon.mkₐ k (Ig (g.comp (C lam * X))).ringCon).comp (theta lam)) (by
      intro x y hxy
      rw [RingCon.ker_apply]
      show (RingCon.mk' (Ig (g.comp (C lam * X))).ringCon) (theta lam x) =
        (RingCon.mk' (Ig (g.comp (C lam * X))).ringCon) (theta lam y)
      refine (RingCon.eq _).2 ?_
      rw [TwoSidedIdeal.rel_iff, ← map_sub]
      apply fwd g h
      rw [← TwoSidedIdeal.rel_iff]; exact hxy)

noncomputable def bmap (g : k[X]) {lam : k} (h : lam ≠ 0) :
    A0 (g.comp (C lam * X)) →ₐ[k] A0 g :=
  RingCon.liftₐ (Ig (g.comp (C lam * X))).ringCon
    ((RingCon.mkₐ k (Ig g).ringCon).comp (theta lam⁻¹)) (by
      intro x y hxy
      rw [RingCon.ker_apply]
      show (RingCon.mk' (Ig g).ringCon) (theta lam⁻¹ x) = (RingCon.mk' (Ig g).ringCon) (theta lam⁻¹ y)
      refine (RingCon.eq _).2 ?_
      rw [TwoSidedIdeal.rel_iff, ← map_sub]
      apply fwd2 g h
      rw [← TwoSidedIdeal.rel_iff]; exact hxy)

lemma fmap_mk (g : k[X]) {lam : k} (h : lam ≠ 0) (y : FreeAlgebra k (Fin 2)) :
    fmap g h (y : A0 g) = (theta lam y : A0 (g.comp (C lam * X))) := by
  unfold fmap
  rw [RingCon.liftₐ_mk]; rfl

lemma bmap_mk (g : k[X]) {lam : k} (h : lam ≠ 0) (y : FreeAlgebra k (Fin 2)) :
    bmap g h (y : A0 (g.comp (C lam * X))) = (theta lam⁻¹ y : A0 g) := by
  unfold bmap
  rw [RingCon.liftₐ_mk]; rfl

end H1810

open H1810 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509.main := by
  intro k _ g _ _ lam hlam
  constructor
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fwd g hlam x hx
    · intro hz
      refine ⟨theta lam⁻¹ z, fwd2 g hlam z hz, theta_inv lam hlam z⟩
  · refine ⟨AlgEquiv.ofAlgHom (fmap g hlam) (bmap g hlam) ?_ ?_, ?_⟩
    · apply AlgHom.ext
      intro q
      obtain ⟨y, rfl⟩ := RingCon.mk'_surjective _ q
      show fmap g hlam (bmap g hlam (y : A0 (g.comp (C lam * X)))) = _
      rw [bmap_mk, fmap_mk, theta_inv lam hlam]
      rfl
    · apply AlgHom.ext
      intro q
      obtain ⟨y, rfl⟩ := RingCon.mk'_surjective _ q
      show bmap g hlam (fmap g hlam (y : A0 g)) = _
      rw [fmap_mk, bmap_mk]
      have : theta lam⁻¹ (theta lam y) = y := by
        have := theta_inv lam⁻¹ (inv_ne_zero hlam) y
        rwa [inv_inv] at this
      rw [this]
      rfl
    · intro y
      exact fmap_mk g hlam y
