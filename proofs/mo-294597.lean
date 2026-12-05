import OMAStatements.S_mo_294597
import Mathlib

namespace OMA.P294597

open OMA.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix NNReal

noncomputable def avg : (ℂ × ℂ) →CP ℂ where
  toLinearMap := (1/2 : ℂ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
  map_cstarMatrix_nonneg' k M hM := by
    have h1 := ((StarAlgHom.fst ℂ ℂ ℂ : (ℂ × ℂ) →CP ℂ)).map_cstarMatrix_nonneg' k M hM
    have h2 := ((StarAlgHom.snd ℂ ℂ ℂ : (ℂ × ℂ) →CP ℂ)).map_cstarMatrix_nonneg' k M hM
    have e : M.map ((1/2 : ℂ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)) =
        (2⁻¹ : ℝ≥0) • (M.map (StarAlgHom.fst ℂ ℂ ℂ) + M.map (StarAlgHom.snd ℂ ℂ ℂ)) := by
      ext i j
      simp [NNReal.smul_def]
    rw [e]
    exact smul_nonneg (by positivity) (add_nonneg h1 h2)

lemma sqrt_mul_sqrt_eq_zero {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (x y : B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 0) :
    CFC.sqrt x * CFC.sqrt y = 0 := by
  set s := CFC.sqrt x
  set t := CFC.sqrt y
  have hs : star s = s := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have ht : star t = t := (CFC.sqrt_nonneg y).isSelfAdjoint.star_eq
  have hss : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have htt : t * t = y := CFC.sqrt_mul_sqrt_self y hy
  have hu : star (t * x * t) * (t * x * t) = 0 := by
    have hxs : star x = x := hx.isSelfAdjoint.star_eq
    rw [star_mul, star_mul, ht, hxs]
    calc t * (x * t) * (t * x * t) = t * x * (t * t) * x * t := by noncomm_ring
      _ = 0 := by rw [htt, mul_assoc t x y, hxy]; simp
  have hu0 := (CStarRing.star_mul_self_eq_zero_iff _).mp hu
  have hz : star (s * t) * (s * t) = 0 := by
    rw [star_mul, ht, hs]
    calc t * s * (s * t) = t * (s * s) * t := by noncomm_ring
      _ = 0 := by rw [hss, hu0]
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp hz

theorem main' :
    (∀ (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
      [StarOrderedRing A] [StarOrderedRing B] (φ : A →CP B),
      (∀ (m n : ℕ) (X : Matrix (Fin m) (Fin m) A) (Y : Matrix (Fin n) (Fin n) A),
        (Matrix.fromBlocks X 0 0 Y).map φ = Matrix.fromBlocks (X.map φ) 0 0 (Y.map φ)) ∧
      (PreservesOrthogonality φ →
        ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 →
          ∃ R : Matrix (Fin 1) (Fin 2) B,
            R * Rᴴ = !![φ (a + b)] ∧
            Rᴴ * R = !![φ a, 0; 0, φ b])) ∧
    ∃ φ : (ℂ × ℂ) →CP ℂ, (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ ¬ PreservesOrthogonality φ := by
  refine ⟨fun A B _ _ _ _ _ _ φ => ⟨fun m n X Y => ?_, fun hφ a b ha hb hab => ?_⟩, avg, ?_, ?_⟩
  · rw [Matrix.fromBlocks_map]; simp
  · have hpa : 0 ≤ φ a := map_nonneg φ ha
    have hpb : 0 ≤ φ b := map_nonneg φ hb
    have h0 := hφ a b ha hb hab
    have h1 := sqrt_mul_sqrt_eq_zero _ _ hpa hpb h0
    have h0' : φ b * φ a = 0 := by
      have := congrArg star h0
      rwa [star_mul, hpa.isSelfAdjoint.star_eq, hpb.isSelfAdjoint.star_eq, star_zero] at this
    have h2 := sqrt_mul_sqrt_eq_zero _ _ hpb hpa h0'
    have sa : star (CFC.sqrt (φ a)) = CFC.sqrt (φ a) := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have sb : star (CFC.sqrt (φ b)) = CFC.sqrt (φ b) := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    refine ⟨!![CFC.sqrt (φ a), CFC.sqrt (φ b)], ?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, sa, sb, CFC.sqrt_mul_sqrt_self _ hpa,
        CFC.sqrt_mul_sqrt_self _ hpb, map_add]
    · ext i j
      fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, sa, sb, CFC.sqrt_mul_sqrt_self _ hpa,
        CFC.sqrt_mul_sqrt_self _ hpb, h1, h2]
  · intro x
    show ‖(1/2 : ℂ) * (x.1 + x.2)‖ ≤ ‖x‖
    rw [norm_mul, Prod.norm_def, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
    linarith [norm_add_le x.1 x.2, le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖]
  · intro h
    have := h (1, 0) (0, 1) (by simp [Prod.le_def]) (by simp [Prod.le_def]) (by simp)
    revert this
    show (1/2 : ℂ) * (1 + 0) * ((1/2 : ℂ) * (0 + 1)) ≠ 0
    norm_num

end OMA.P294597

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := OMA.P294597.main'
