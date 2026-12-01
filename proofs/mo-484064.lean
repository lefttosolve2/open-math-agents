import OMAStatements.S_mo_484064

namespace OMA
lemma factor_lower (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ 2 ^ p - 1) : p ≤ q := by
  have hpow : 1 ≤ (2 : ℕ) ^ p := Nat.one_le_pow p 2 (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  have hz : ((2 : ZMod q) ^ p) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 hd
    rw [Nat.cast_sub hpow] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hz
    exact zero_ne_one hz
  have ho : orderOf (2 : ZMod q) = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz) with h | h
    · have heq := orderOf_eq_one_iff.mp h
      have : (1 : ZMod q) = 0 := by linear_combination heq
      exact False.elim (one_ne_zero this)
    · exact h
  have hd' := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hd'
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hd'
  omega

lemma list_bound (p : ℕ) (l : List ℕ) (h : ∀ q ∈ l, p ≤ q) :
    p ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul (ih (by intro q hq; exact h q (by simp [hq])))
      (h a (by simp))
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hm : 2 ^ p - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hp.ne_zero
    omega
  have hl : p ^ (2 ^ p - 1).primeFactorsList.length ≤ 2 ^ p - 1 := by
    calc
      _ ≤ (2 ^ p - 1).primeFactorsList.prod := by
        apply OMA.list_bound
        intro q hq
        obtain ⟨hqprime, hd⟩ := (Nat.mem_primeFactorsList hm).1 hq
        exact OMA.factor_lower p q hp hqprime hd
      _ = _ := Nat.prod_primeFactorsList hm
  have hr : (p : ℝ) ^ (2 ^ p - 1).primeFactorsList.length ≤ (2 : ℝ) ^ p := by
    exact_mod_cast (hl.trans (Nat.sub_le _ _))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (pow_pos hp0 _) hr
  rw [Real.log_pow, Real.log_pow] at hlog
  have htwo : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [ArithmeticFunction.cardFactors_apply]
  apply (le_div_iff₀ hlogp).2
  exact hlog.trans (by nlinarith)
