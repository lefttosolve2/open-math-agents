import OMAReductions.R_oeis_a365368_R1_H1_R1_H3_R1

open OMA.S_oeis_a365368

/-!
A certificate at step k for one representative extends to its whole
class modulo 3^k. The verifier only iterates natural-number division.
-/

private def roundedVal (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => (5 * roundedVal n k + 1) / 3

private lemma roundedVal_eq (n k : ℕ) : round (orb n k) = (roundedVal n k : ℤ) := by
  induction k with
  | zero => simp [orb, roundedVal]
  | succ k ih =>
    rw [orb, ih, round_eq_iff, roundedVal]
    let a := roundedVal n k
    let b := (5 * a + 1) / 3
    have h : 3 * (b:ℚ) ≤ 5*a + 1 := by exact_mod_cast (show 3*b ≤ 5*a + 1 by omega)
    have h' : 5 * (a:ℚ) ≤ 3*b + 1 := by exact_mod_cast (show 5*a ≤ 3*b + 1 by omega)
    rw [Set.mem_Ico]
    simp only [Int.cast_natCast]
    change (b:ℚ) - 1/2 ≤ (5/3:ℚ) * a ∧ (5/3:ℚ) * a < (b:ℚ) + 1/2
    constructor <;> linarith

private lemma lift_orbit (r k t : ℕ) :
    orb (r + 3^k * t) k = orb r k + ((5^k * t : ℕ):ℚ) := by
  induction k generalizing t with
  | zero => simp [orb]
  | succ k ih =>
    rw [pow_succ, mul_assoc, orb, ih, round_add_natCast, orb]
    push_cast
    rw [pow_succ]
    ring

private lemma lift_checked (s : Finset ℕ)
    (ok : ∀ r ∈ s, ∃ j < 8, 3 ∣ roundedVal r j ∧ r < 5 * (roundedVal r j / 3))
    (n : ℕ) (hn : n % 6561 ∈ s) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m := by
  let r := n % 6561
  obtain ⟨j,hj,hd,hr⟩ := ok r hn
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 6561 = 3^(j+1) * t := pow_dvd_pow 3 (show j+1 ≤ 8 by omega)
  let a := t * (n/6561)
  let b := roundedVal r j / 3
  have hb : roundedVal r j = 3*b := (Nat.mul_div_cancel' hd).symm
  have h : n = r + 3^(j+1) * a := by
    unfold a r
    rw [← mul_assoc, ← ht, Nat.mod_add_div]
  refine ⟨j+1, by omega, ((5*b + 5^(j+1)*a : ℕ):ℤ), ?_, ?_⟩
  · conv_lhs => rw [h]
    rw [lift_orbit, orb, roundedVal_eq, hb]
    push_cast
    ring
  · have hle := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by decide : 3 ≤ 5) (j+1))
    exact_mod_cast (show n < 5*b + 5^(j+1)*a by omega)

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H3_R1.H1 := by
  intro n _ _ h
  refine lift_checked _ ?_ n h
  decide +kernel
