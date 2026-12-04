import OMAStatements.S_mo_344423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp _
  constructor
  · rintro ⟨lo, up, hlo, hlu, h⟩
    by_contra hne
    have he : p - 2 + γ ≠ 0 := by intro h'; apply hne; linarith
    set e := p - 2 + γ with he_def
    -- key: for all t > 0, t^e * (p-1) ≤ up
    have key : ∀ t : ℝ, 0 < t → t ^ e * (p - 1) ≤ up := by
      intro t ht
      set v : EuclideanSpace ℝ (Fin n) := t • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ) with hv
      have hvn : ‖v‖ = t := by
        rw [hv, norm_smul, EuclideanSpace.norm_single]; simp [abs_of_pos ht]
      have hv0 : v ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hvn; linarith
      have h2 := (h v hv0 v).2
      unfold OMA.S_mo_344423.weightedForm at h2
      rw [real_inner_self_eq_norm_sq, hvn] at h2
      have : t ^ 2 / t = t := by field_simp
      rw [this] at h2
      have ht2 : 0 < t ^ 2 := by positivity
      nlinarith
    set s : ℝ := (up + 1) ^ (1 / e) with hs
    have hup : 0 < up + 1 := by linarith
    have hs0 : 0 < s := Real.rpow_pos_of_pos hup _
    have hse : s ^ e = up + 1 := by
      rw [hs, ← Real.rpow_mul hup.le, one_div, inv_mul_cancel₀ he, Real.rpow_one]
    have := key s hs0
    rw [hse] at this
    nlinarith
  · intro hg
    have he : p - 2 + γ = 0 := by linarith
    refine ⟨1, p - 1, one_pos, by linarith, ?_⟩
    intro y hy z
    unfold OMA.S_mo_344423.weightedForm
    rw [he, Real.rpow_zero, one_mul]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hcs : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
    have hq : (inner ℝ y z / ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [div_pow]
      rw [div_le_iff₀ (by positivity)]
      have : (inner ℝ y z) ^ 2 ≤ (‖y‖ * ‖z‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      nlinarith
    have hp2 : 0 ≤ p - 2 := by linarith
    constructor
    · nlinarith [sq_nonneg (inner ℝ y z / ‖y‖)]
    · nlinarith
