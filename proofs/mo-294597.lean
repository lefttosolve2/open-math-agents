import OMAStatements.S_mo_294597
import Mathlib

open scoped CStarAlgebra ComplexOrder Matrix
open OMA.S_mo_294597

lemma oma294597_sqrt {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (x y : B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 0) :
    CFC.sqrt x * CFC.sqrt y = 0 := by
  have hs : star (CFC.sqrt x) = CFC.sqrt x := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have ht : star (CFC.sqrt y) = CFC.sqrt y := (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq
  have hss : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx
  have htt : CFC.sqrt y * CFC.sqrt y = y := CFC.sqrt_mul_sqrt_self y hy
  have hystar : star y = y := hy.isSelfAdjoint.star_eq
  have h1 : CFC.sqrt x * y = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff, star_mul, hs, hystar]
    calc y * CFC.sqrt x * (CFC.sqrt x * y) = y * (CFC.sqrt x * CFC.sqrt x * y) := by
          simp only [mul_assoc]
      _ = 0 := by rw [hss, hxy, mul_zero]
  rw [← CStarRing.mul_star_self_eq_zero_iff, star_mul, hs, ht]
  calc CFC.sqrt x * CFC.sqrt y * (CFC.sqrt y * CFC.sqrt x)
      = CFC.sqrt x * (CFC.sqrt y * CFC.sqrt y) * CFC.sqrt x := by simp only [mul_assoc]
    _ = 0 := by rw [htt, h1, zero_mul]

noncomputable def oma294597_L : ℂ × ℂ →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)

noncomputable def oma294597_phi : (ℂ × ℂ) →CP ℂ :=
  { toLinearMap := oma294597_L
    map_cstarMatrix_nonneg' := by
      intro k M hM
      have h1 : 0 ≤ M.map (NonUnitalStarAlgHom.fst ℂ ℂ ℂ) :=
        CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ k M hM
      have h2 : 0 ≤ M.map (NonUnitalStarAlgHom.snd ℂ ℂ ℂ) :=
        CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ k M hM
      have h3 : M.map oma294597_L = (1 / 2 : ℂ) • (M.map (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)
          + M.map (NonUnitalStarAlgHom.snd ℂ ℂ ℂ)) := by
        apply CStarMatrix.ext
        intro i j
        simp [oma294597_L, CStarMatrix.map_apply]
        ring
      rw [h3]
      have hhalf : (0 : ℂ) ≤ 1 / 2 := by
        rw [Complex.nonneg_iff]
        norm_num
      exact smul_nonneg hhalf (add_nonneg h1 h2) }

lemma oma294597_phi_apply (x : ℂ × ℂ) : oma294597_phi x = (1 / 2 : ℂ) * (x.1 + x.2) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ _ _ φ
    refine ⟨?_, ?_⟩
    · intro m n X Y
      simp [Matrix.fromBlocks_map]
    · intro hord a b ha hb hab
      have hφa : 0 ≤ φ a := map_nonneg φ ha
      have hφb : 0 ≤ φ b := map_nonneg φ hb
      have hst := oma294597_sqrt (φ a) (φ b) hφa hφb (hord a b ha hb hab)
      have hs : star (CFC.sqrt (φ a)) = CFC.sqrt (φ a) :=
        (CFC.sqrt_nonneg (φ a)).isSelfAdjoint.star_eq
      have ht : star (CFC.sqrt (φ b)) = CFC.sqrt (φ b) :=
        (CFC.sqrt_nonneg (φ b)).isSelfAdjoint.star_eq
      have hts : CFC.sqrt (φ b) * CFC.sqrt (φ a) = 0 := by
        have h5 := congrArg star hst
        rwa [star_mul, hs, ht, star_zero] at h5
      have hss : CFC.sqrt (φ a) * CFC.sqrt (φ a) = φ a := CFC.sqrt_mul_sqrt_self _ hφa
      have htt : CFC.sqrt (φ b) * CFC.sqrt (φ b) = φ b := CFC.sqrt_mul_sqrt_self _ hφb
      refine ⟨!![CFC.sqrt (φ a), CFC.sqrt (φ b)], ?_, ?_⟩
      · ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_two, hs, ht, hss, htt, map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, hs, ht, hss, htt, hst, hts]
  · refine ⟨oma294597_phi, ?_, ?_⟩
    · intro x
      rw [oma294597_phi_apply, norm_mul, Prod.norm_def]
      have h1 : ‖x.1 + x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := norm_add_le _ _
      have h2 : ‖x.1‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_left _ _
      have h3 : ‖x.2‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_right _ _
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h4]
      linarith
    · intro hord
      have h := hord (1, 0) (0, 1) (by
        rw [Prod.le_def]
        exact ⟨zero_le_one, le_refl _⟩) (by
        rw [Prod.le_def]
        exact ⟨le_refl _, zero_le_one⟩) (by simp)
      rw [oma294597_phi_apply, oma294597_phi_apply] at h
      norm_num at h
