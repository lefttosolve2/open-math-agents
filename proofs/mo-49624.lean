import OMAStatements.S_mo_49624
import Mathlib

open OMA.S_mo_49624
open scoped Matrix

namespace OMA.P_mo_49624

private lemma hermitian_combination {n k : ℕ} {A : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (w : Fin k → ℝ) :
    (combination A w).IsHermitian := by
  unfold Matrix.IsHermitian combination
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_smul, (hA i).eq]
  simp

private lemma energy_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy M x := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {x : Fin n → ℂ}
    (hx : M *ᵥ x ≠ 0) : 0 < energy M x := by
  have h : ∃ i, (M *ᵥ x) i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖(M *ᵥ x) j‖) (Finset.mem_univ i))

private lemma energy_cont {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (energy M) := by
  unfold energy
  apply continuous_finsetSum
  intro i _
  apply Continuous.pow
  apply Continuous.norm
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma energy_scale {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (s : ℝ) (x : Fin n → ℂ) : energy M (s • x) = ‖s‖^2 * energy M x := by
  unfold energy
  rw [Matrix.mulVec_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  simp [norm_smul, mul_pow]

end OMA.P_mo_49624

open OMA.P_mo_49624

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  constructor
  · intro n k A hA
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, zero_lt_one, ?_⟩
      have h := Matrix.mem_unitaryGroup_iff.mp hu
      rw [Matrix.star_eq_conjTranspose, (hermitian_combination hA w).eq] at h
      simpa using h
    · rintro ⟨w, t, hw, ht, hsq⟩
      let a := (Real.sqrt t)⁻¹
      have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos_of_pos ht)
      refine ⟨fun i => a * w i, fun i => mul_pos ha (hw i), ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        (hermitian_combination hA _).eq]
      have hc : combination A (fun i => a*w i) = (a:ℂ) • combination A w := by
        rw [combination, combination, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.ofReal_mul, mul_smul]
      rw [hc, smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul]
      have haa : a * (a*t) = 1 := by
        dsimp [a]
        have hs := Real.sq_sqrt ht.le
        field_simp [Real.sqrt_ne_zero'.mpr ht]
        nlinarith
      have hae : (a:ℂ) * ((a:ℂ) * (t:ℂ)) = 1 := by exact_mod_cast haa
      rw [mul_assoc, hae, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hpos (x : Fin n → ℂ) (hx : x ≠ 0) : 0 < energy P x :=
        lt_of_le_of_lt (energy_nonneg N x) (sub_pos.mp (h x hx))
      have hk (x : Fin n → ℂ) (hx : P *ᵥ x = 0) : x = 0 := by
        by_contra hn
        have hp := hpos x hn
        simp [energy, hx] at hp
      refine ⟨hk, ?_⟩
      let T := Metric.sphere (0 : Fin n → ℂ) 1
      by_cases hT : T.Nonempty
      · let ratio (x : Fin n → ℂ) := energy N x / energy P x
        have hne (x : Fin n → ℂ) (hx : x ∈ T) : x ≠ 0 := by
          intro heq
          simpa [T, heq] using hx
        have hcont : ContinuousOn ratio T := (energy_cont N).continuousOn.div
          (energy_cont P).continuousOn (fun x hx => (hpos x (hne x hx)).ne')
        obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hT hcont
        have hp₀ := hpos x₀ (hne x₀ hx₀)
        refine ⟨ratio x₀, div_nonneg (energy_nonneg N _) hp₀.le,
          (div_lt_one hp₀).mpr (sub_pos.mp (h x₀ (hne x₀ hx₀))), ?_⟩
        intro x
        by_cases hx : x = 0
        · simp [hx, energy]
        · let s := 1/‖x‖
          let y : Fin n → ℂ := s • x
          have hs : 0 < s := div_pos zero_lt_one (norm_pos_iff.mpr hx)
          have hy : y ∈ T := by
            rw [show T = Metric.sphere (0 : Fin n → ℂ) 1 from rfl, Metric.mem_sphere, dist_zero_right]
            simp [y, norm_smul, Real.norm_of_nonneg hs.le, s, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
          have hb : energy N y ≤ ratio x₀ * energy P y := (div_le_iff₀ (hpos y (hne y hy))).mp (hmax hy)
          rw [show y = s • x from rfl, energy_scale, energy_scale] at hb
          apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr hs.ne'))).mp
          simpa only [mul_left_comm] using hb
      · refine ⟨0, le_rfl, zero_lt_one, fun x => ?_⟩
        have hx : x = 0 := by
          by_contra hx
          let s := 1/‖x‖
          have hs : 0 < s := div_pos zero_lt_one (norm_pos_iff.mpr hx)
          apply hT
          refine ⟨s • x, ?_⟩
          simp [T, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le,
            s, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        simp [hx, energy]
    · rintro ⟨hk, ρ, _, hρ, hbound⟩ x hx
      have hp : 0 < energy P x := energy_pos P (fun h => hx (hk x h))
      have hs := mul_lt_mul_of_pos_right hρ hp
      linarith [hbound x]
