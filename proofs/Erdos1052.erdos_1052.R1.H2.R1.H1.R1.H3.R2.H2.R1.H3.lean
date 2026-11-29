import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H3
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr hr3 hdvd
  have := Fact.mk hr
  have : Fact (2 < r) := ⟨by omega⟩
  have h1 : (2 : ZMod r) ^ a = -1 := by
    have : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this; linear_combination this
  have h20 : (2 : ZMod r) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at h1
    exact (neg_ne_zero.2 one_ne_zero) h1.symm
  set o := orderOf (2 : ZMod r) with ho
  have ho2 : o ∣ 2 * a := orderOf_dvd_of_pow_eq_one (by rw [pow_mul', h1]; norm_num)
  have hno : ¬ o ∣ a := fun h => by
    have := orderOf_dvd_iff_pow_eq_one.1 h
    rw [h1] at this; exact ZMod.neg_one_ne_one this
  set s := a.factorization 2
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self a 2
  set m := ordCompl[2] a
  have hm : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hopos : o ≠ 0 := (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * a, by omega,
    by rw [pow_mul', h1]; norm_num⟩)).ne'
  have hosplit := Nat.ordProj_mul_ordCompl_eq_self o 2
  set t := o.factorization 2
  set o' := ordCompl[2] o
  have ho' : Nat.Coprime 2 o' := Nat.coprime_ordCompl Nat.prime_two hopos
  have h2a : 2 * a = 2 ^ (s + 1) * m := by rw [← hsplit, pow_succ]; ring
  have ho'm : o' ∣ m := by
    have : o' ∣ 2 ^ (s + 1) * m := h2a ▸ (Nat.ordCompl_dvd o 2).trans ho2
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ ho'.symm) this
  have ht : s + 1 ≤ t := by
    by_contra hlt
    apply hno
    rw [← hosplit, ← hsplit]
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) ho'm
  have hdo : 2 ^ (s + 1) ∣ o := (pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd o 2)
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h20
  refine ⟨hdo.trans hor, fun h7 => ?_⟩
  have hsq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr h7)
  have he := (ZMod.euler_criterion r h20).1 hsq
  have hoh : o ∣ r / 2 := orderOf_dvd_of_pow_eq_one he
  have h2o : 2 ∣ o := (dvd_pow_self 2 (by omega)).trans hdo
  have := h2o.trans hoh
  omega
