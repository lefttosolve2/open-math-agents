import OMAStatements.S_mo_477476
import Mathlib
open OMA.S_mo_477476
private theorem expand {n} (A : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (c x u : V n) (t : ℝ) : sys A B c (x + t • u) = sys A B c x + t • (jac A B x u + t • quad A u u) := by
  ext i
  simp [sys, jac, quad, lin, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  <;> ring
private theorem root {n} (A : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (c x u : V n) (hx : sys A B c x = 0) (s : ℝ) (hs : jac A B x u = s • quad A u u) : sys A B c (x + (-s) • u) = 0 := by
  rw [expand, hx, hs]
  simp [neg_smul]
theorem OMA.solution : type_of% @OMA.S_mo_477476.main := by
  intro n hn A B c
  constructor
  · intro h x hx
    obtain ⟨r, hr, H⟩ := h x hx
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    intro u hu hs
    obtain ⟨s, hs0, hs⟩ := hs
    have far (t : ℝ) (ht : jac A B x u = t • quad A u u) (ht0 : t ≠ 0) : r ≤ |t| := by
      by_contra! hh
      have he := H _ (root A B c x u hx t ht) (by simpa [norm_smul, Real.norm_eq_abs, hu] using hh)
      have hz : (-t) • u = 0 := by simpa using he
      rcases smul_eq_zero.mp hz with h1|h2
      · exact ht0 (neg_eq_zero.mp h1)
      · simp [h2] at hu
    have hj : jac A B x u ≠ 0 := by
      intro hz
      by_cases hq : quad A u u = 0
      · have := far (r/2) (by simp [hz, hq]) (by positivity)
        rw [abs_of_pos (by positivity)] at this
        linarith
      · -- A vanishing linear term alone need not produce another root.
        exact hq ((smul_eq_zero.mp (hs.symm.trans hz)).resolve_left hs0)
    refine ⟨hj, ?_⟩

    have hh := far s hs hs0
    rw [hs, norm_smul, Real.norm_eq_abs]
    apply (le_inv_mul_iff₀ hr).2
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  · intro h x hx
    obtain ⟨M, hM, H⟩ := h x hx
    refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
    intro y hy hd
    by_contra he
    let t := ‖y-x‖
    have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let u := t⁻¹ • (y-x)
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← show t = ‖y-x‖ from rfl, ht.ne']
    have heq : x + t • u = y := by simp [u, smul_smul, ht.ne']
    rw [← heq, expand, hx, zero_add] at hy
    have hv := (smul_eq_zero.mp hy).resolve_left ht.ne'
    have hs : jac A B x u = (-t) • quad A u u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
    obtain ⟨hj, hb⟩ := H u hu ⟨_, neg_ne_zero.mpr ht.ne', hs⟩
    have hp : 0 < ‖quad A u u‖ := norm_pos_iff.mpr (by intro hz; simp [hs,hz] at hj)
    rw [hs, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at hb
    have hh : t * M < 1 := (lt_div_iff₀ hM).mp (by simpa [one_div, t] using hd)
    nlinarith [mul_pos (sub_pos.mpr hh) hp]
