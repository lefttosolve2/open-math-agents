import OMAStatements.S_mo_248921
import Mathlib

open scoped BigOperators
open OMA.S_mo_248921 in
theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hpos ht ⟨hsum, hopt⟩ x y η
  have hl2nn : ∀ w : Fin n → ℝ, 0 ≤ l2 w := fun w => Real.sqrt_nonneg _
  have hcs : ∀ w : Fin n → ℝ, l1 w ≤ Real.sqrt n * l2 w := by
    intro w
    have h1 : (∑ i, |w i|) ^ 2 ≤ (n : ℝ) * ∑ i, |w i| ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |w i|)
      simpa using this
    have h2 : ∑ i, |w i| ^ 2 = ∑ i, (w i) ^ 2 := by simp [sq_abs]
    rw [h2] at h1
    unfold l1 l2
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    apply Real.le_sqrt_of_sq_le h1
  have hl1zero : l1 (0 : Fin n → ℝ) = 0 := by simp [l1]
  have hl2zero : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
  have h0 : 0 ≤ η := by
    have := hopt 0
    rw [sub_zero, hl2zero, mul_zero, add_zero] at this
    show 0 ≤ l1 a - (l1 u + t * l2 v)
    linarith
  have hupper : η ≤ (Real.sqrt n - t) * y := by
    have htri : l1 a ≤ l1 u + l1 v := by
      rw [← hsum]; unfold l1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)
    have := hcs v
    show l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v
    nlinarith
  refine ⟨⟨h0, hupper⟩, fun δ hδ hδa => ?_, fun hlt => ?_⟩
  · have := hopt (fun _ => δ)
    have e1 : l1 (a - fun _ => δ) = l1 a - n * δ := by
      unfold l1
      have : ∀ i, |(a - (fun _ => δ : Fin n → ℝ)) i| = a i - δ := by
        intro i; simp only [Pi.sub_apply]; exact abs_of_nonneg (by linarith [hδa i])
      simp_rw [this, Finset.sum_sub_distrib]
      have ha : ∀ i, |a i| = a i := fun i => abs_of_pos (hpos i)
      simp [ha]
    have e2 : l2 (fun _ : Fin n => δ) = Real.sqrt n * δ := by
      unfold l2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [e1, e2] at this
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    show (Real.sqrt n - t) * (Real.sqrt n * δ) ≤ l1 a - (l1 u + t * l2 v)
    nlinarith
  · have hy0 : y = 0 := by
      have h1 : (Real.sqrt n - t) * y ≥ 0 := le_trans h0 hupper
      have hyn : 0 ≤ y := hl2nn v
      have : y ≤ 0 := by
        by_contra hc; push_neg at hc
        have : (Real.sqrt n - t) * y < 0 := mul_neg_of_neg_of_pos (by linarith) hc
        linarith
      linarith
    refine ⟨?_, hy0⟩
    have hv : v = 0 := by
      have h1 : ∑ i, (v i) ^ 2 = 0 := by
        have := hy0
        simp only [y, l2] at this
        rwa [Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at this
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp h1 i (Finset.mem_univ _)
      simpa using this
    have : u = a := by rw [← hsum, hv, add_zero]
    show l1 u = l1 a
    rw [this]
