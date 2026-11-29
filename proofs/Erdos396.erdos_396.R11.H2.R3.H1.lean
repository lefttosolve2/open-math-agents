import OMAReductions.R_Erdos396_erdos_396_R11_H2_R3
import Mathlib

/-! Base-`p` carries when doubling `m`: with `q r = (2m) / p^r`, one has `q r / 2 = m / p^r`, and
`q (r+1)` is odd iff `p ≤ 2 * digit_r + (q r % 2)`. -/

namespace Carry396

/-- `q r / 2 = m / p ^ r`. -/
lemma half_eq (p m : ℕ) (hp : 2 ≤ p) : ∀ r, (2 * m) / p ^ r / 2 = m / p ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    set q := (2 * m) / p ^ r with hq
    set a := m / p ^ r with ha
    have hA : m / p ^ (r + 1) = a / p := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hQ : (2 * m) / p ^ (r + 1) = q / p := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hA, hQ]
    have hq2 : q = 2 * a + q % 2 := by have := Nat.div_add_mod q 2; rw [ih] at this; omega
    have ha2 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have hd : a % p < p := Nat.mod_lt _ (by omega)
    have hb : q % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hdiv : q / p = (2 * (a % p) + q % 2) / p + 2 * (a / p) := by
      have hsplit : q = (2 * (a % p) + q % 2) + p * (2 * (a / p)) := by
        rw [Nat.mul_left_comm]; omega
      conv_lhs => rw [hsplit]
      exact Nat.add_mul_div_left _ _ (by omega)
    have hsmall : (2 * (a % p) + q % 2) / p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    rw [hdiv, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hsmall, zero_add]

/-- The parity step. -/
lemma odd_step (p m : ℕ) (hp : 2 ≤ p) (r : ℕ) :
    (2 * m) / p ^ (r + 1) % 2 = 1 ↔ p ≤ 2 * ((m / p ^ r) % p) + (2 * m) / p ^ r % 2 := by
  set q := (2 * m) / p ^ r with hq
  set a := m / p ^ r with ha
  have hQ : (2 * m) / p ^ (r + 1) = q / p := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hQ]
  have ih := half_eq p m hp r
  have hq2 : q = 2 * a + q % 2 := by have := Nat.div_add_mod q 2; rw [ih] at this; omega
  have ha2 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hd : a % p < p := Nat.mod_lt _ (by omega)
  have hb : q % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hdiv : q / p = (2 * (a % p) + q % 2) / p + 2 * (a / p) := by
    have hsplit : q = (2 * (a % p) + q % 2) + p * (2 * (a / p)) := by
      rw [Nat.mul_left_comm]; omega
    conv_lhs => rw [hsplit]
    exact Nat.add_mul_div_left _ _ (by omega)
  rw [hdiv]
  set t := 2 * (a % p) + q % 2 with ht
  have ht2 : t < 2 * p := by omega
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    rw [Nat.div_eq_of_lt hlt] at h
    omega
  · intro h
    have h1 : t / p = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega

lemma odd_iff (n : ℕ) : Odd n ↔ n % 2 = 1 := Nat.odd_iff

theorem main_iff (p m e : ℕ) (hp : 2 ≤ p) (he : 0 < e) :
    (p ≤ 2 * (m % p) ∧ ∀ d, 1 ≤ d → d < e → p ≤ 2 * ((m / p ^ d) % p) + 1) ↔
      ∀ r, 1 ≤ r → r ≤ e → Odd ((2 * m) / p ^ r) := by
  have h0 : (2 * m) / p ^ 0 % 2 = 0 := by simp
  have hfirst : (2 * m) / p ^ 1 % 2 = 1 ↔ p ≤ 2 * (m % p) := by
    have := odd_step p m hp 0
    simpa [h0] using this
  constructor
  · rintro ⟨h1, hd⟩ r hr1 hre
    rw [odd_iff]
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact hfirst.mpr h1
      · have hc := ih hr (by omega)
        rw [odd_step p m hp r, hc]
        exact hd r hr (by omega)
  · intro h
    refine ⟨hfirst.mp ((odd_iff _).mp (h 1 le_rfl he)), fun d hd1 hde => ?_⟩
    have hc := (odd_iff _).mp (h d hd1 (by omega))
    have hn := (odd_iff _).mp (h (d + 1) (by omega) (by omega))
    rw [odd_step p m hp d, hc] at hn
    exact hn

end Carry396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R3.H1 :=
  fun p m e hp he => Carry396.main_iff p m e hp he
