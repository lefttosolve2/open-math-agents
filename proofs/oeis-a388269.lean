import OMAStatements.S_oeis_a388269
import Mathlib

namespace OMA.P388269

lemma sigma_le (k : ℕ) : ArithmeticFunction.sigma 1 k ≤ k * (Nat.divisors k).card := by
  rw [ArithmeticFunction.sigma_one_apply, mul_comm]
  have := Finset.sum_le_card_nsmul (Nat.divisors k) (fun d => d) k
    (fun d hd => Nat.divisor_le hd)
  simpa using this

lemma num_le_of_dvd (q : ℚ) (t : ℕ) (b : ℕ) (hb : 0 < b) (ht : 0 < t) (hq : q = t / b) :
    q.num ≤ (t : ℤ) := by
  have h1 : ((t : ℚ) / b) = Rat.divInt (t : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  have hd := Rat.num_dvd (t : ℤ) (b := (b : ℤ)) (by exact_mod_cast hb.ne')
  rw [← h1, ← hq] at hd
  exact Int.le_of_dvd (by exact_mod_cast ht) hd

end OMA.P388269

open OMA.P388269 in
theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  constructor
  · intro k hk hodd
    obtain ⟨hk0, H, hH⟩ := hk
    refine ⟨hodd, ?_⟩
    have hτ : 0 < (Nat.divisors k).card := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hk0.ne')
    have hprod : 0 < ArithmeticFunction.sigma 1 k * H := by rw [← hH]; positivity
    have hσ : 0 < ArithmeticFunction.sigma 1 k := Nat.pos_of_mul_pos_right hprod
    have hH0 : 0 < H := Nat.pos_of_mul_pos_left hprod
    show (((Nat.divisors k).card : ℤ)) ≥ _
    apply num_le_of_dvd _ _ H hH0 hτ
    have hHq : ((k : ℚ) * (Nat.divisors k).card) = (ArithmeticFunction.sigma 1 k : ℚ) * H := by
      exact_mod_cast hH
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
    have hHq0 : (H : ℚ) ≠ 0 := by exact_mod_cast hH0.ne'
    rw [div_eq_div_iff hkq hHq0]
    linarith
  · intro k hk hodd
    obtain ⟨hk0, m, hm⟩ := hk
    refine ⟨hodd, ?_⟩
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
    have e : ((ArithmeticFunction.sigma 1 k : ℚ) / k) = ((m : ℤ) : ℚ) := by
      rw [hm]; push_cast; field_simp
    show (((Nat.divisors k).card : ℤ)) ≥ _
    rw [e, Rat.num_intCast]
    have h2 := sigma_le k
    rw [hm] at h2
    have : m ≤ (Nat.divisors k).card := Nat.le_of_mul_le_mul_left h2 hk0
    exact_mod_cast this
