import OMAStatements.S_mo_123502
import Mathlib

-- Problem: Largest number of k-arithmetic progressions without a (k+1)-arithmetic progression (MathOverflow 123502)

namespace OMA.P123502

theorem core (k B a e : ℕ) (hB : 2 * k ≤ B) (he : ¬ B ∣ e)
    (h : ∀ i ≤ k, (a + i * e) % B < k) : False := by
  have hk : 0 < k := by
    have := h 0 (Nat.zero_le _)
    omega
  have hB' : (2 * k : ℤ) ≤ B := by exact_mod_cast hB
  set y : ℕ → ℤ := fun i => (((a + i * e) % B : ℕ) : ℤ) with hydef
  set Q : ℕ → ℤ := fun i => (((a + i * e) / B : ℕ) : ℤ) with hQdef
  have hyQ : ∀ i : ℕ, y i = (a : ℤ) + (i : ℤ) * e - B * Q i := by
    intro i
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (a + i * e) B)
    simp only [hydef, hQdef]
    push_cast at this ⊢
    linarith
  have hyb : ∀ i ≤ k, 0 ≤ y i ∧ y i < k := by
    intro i hi
    refine ⟨by simp only [hydef]; positivity, ?_⟩
    simp only [hydef]
    exact_mod_cast h i hi
  have hD : ∀ i < k, y (i + 1) - y i = y 1 - y 0 := by
    intro i hi
    have hdvd : (B : ℤ) ∣ (y (i + 1) - y i) - (y 1 - y 0) := by
      refine ⟨(Q 1 - Q 0) - (Q (i + 1) - Q i), ?_⟩
      rw [hyQ (i + 1), hyQ i, hyQ 1, hyQ 0]
      push_cast
      ring
    have b1 := hyb (i + 1) (by omega)
    have b2 := hyb i (by omega)
    have b3 := hyb 1 (by omega)
    have b4 := hyb 0 (by omega)
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [abs_lt]
      constructor <;> linarith)
    linarith
  have ht : y 1 - y 0 ≠ 0 := by
    intro h0
    apply he
    have : (B : ℤ) ∣ (e : ℤ) := by
      refine ⟨Q 1 - Q 0, ?_⟩
      rw [hyQ 1, hyQ 0] at h0
      push_cast at h0
      linarith
    exact_mod_cast this
  have hsum : ∀ i ≤ k, y i - y 0 = (i : ℤ) * (y 1 - y 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := hD i (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  have hk' := hsum k le_rfl
  have b1 := hyb k le_rfl
  have b0 := hyb 0 (Nat.zero_le _)
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have : y 1 - y 0 ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ y 1 - y 0 := by omega
    nlinarith

end OMA.P123502

open OMA.P123502 in
theorem OMA.solution : type_of% @OMA.S_mo_123502.main := by
  intro k B hB a d hd h
  have hk : 0 < k := by
    have := h 0 (Nat.zero_le _) 0
    omega
  obtain ⟨j, e, he, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' B (by omega)
  have hpos : 0 < B ^ j := pow_pos (by omega) j
  refine core k B (a / B ^ j) e hB he fun i hi => ?_
  have := h i hi j
  have eq : a + i * (B ^ j * e) = a + (i * e) * B ^ j := by ring
  rw [eq, Nat.add_mul_div_right _ _ hpos] at this
  exact this
