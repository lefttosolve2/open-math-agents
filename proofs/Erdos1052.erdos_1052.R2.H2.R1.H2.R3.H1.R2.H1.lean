import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H1

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H1
  intro D k a T hD ha hT heq
  intro M
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hodd1 : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hoddP : ¬ 2 ∣ ∏ p ∈ T, p := by
    intro h
    obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finset_prod_iff h2.prime _).mp h
    exact (hT p hp).2 ((Nat.prime_dvd_prime_iff_eq h2 (hT p hp).1).mp hdvd).symm
  have hoddD : ¬ 2 ∣ D := by
    intro h
    obtain ⟨r, hr⟩ := hD
    omega
  have hD0 : D ≠ 0 := by
    intro h0
    apply hoddD
    rw [h0]
    exact dvd_zero 2
  have hne1 : ∀ p ∈ T, (1 + p) ≠ 0 := fun _ _ => by omega
  have hP1 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne1
  have hP2 : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hT p hp).1.ne_zero)
  have hval : (Nat.factorization ((2 ^ a + 1) * ∏ p ∈ T, (1 + p))) 2 =
      (Nat.factorization (2 ^ (a + 1 - k) * D * ∏ p ∈ T, p)) 2 := by rw [heq]
  rw [Nat.factorization_mul (by omega) hP1,
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ two_ne_zero) hD0) hP2,
    Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hD0] at hval
  simp only [Finsupp.add_apply] at hval
  rw [Nat.factorization_eq_zero_of_not_dvd hodd1, Nat.factorization_eq_zero_of_not_dvd hoddP,
    Nat.factorization_eq_zero_of_not_dvd hoddD, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, h2.factorization_self, Nat.factorization_prod hne1] at hval
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply] at hval
  have hT' : ∑ t ∈ T, (1 + t).factorization 2 = a + 1 - k := by
    simp only [zero_add, add_zero, mul_one] at hval
    exact hval
  have hsumM : ∑ t ∈ M, (1 + t).factorization 2 ≤ a + 1 - k := by
    calc ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ T, (1 + t).factorization 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = a + 1 - k := hT'
  have key : ∀ S : Finset ℕ, (∀ x ∈ S, 2 ≤ x) → S.card * (S.card + 3) ≤ 2 * ∑ x ∈ S, x := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => intro _; simp
    | insert b S hlt ih =>
      intro h
      have hbS : b ∉ S := fun h' => lt_irrefl b (hlt b h')
      have hsub : S ⊆ Finset.Ico 2 b := fun x hx =>
        Finset.mem_Ico.mpr ⟨h x (Finset.mem_insert_of_mem hx), hlt x hx⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have hb2 := h b (Finset.mem_insert_self _ _)
      have ih' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      have hc' : S.card + 2 ≤ b := by omega
      rw [Finset.card_insert_of_notMem hbS, Finset.sum_insert hbS]
      nlinarith [hc', ih']
  have hpow : ∀ t ∈ M, 1 + t = 2 ^ ((1 + t).factorization 2) := by
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h, mul_one] at this
    exact this.symm
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro t ht t' ht' h
    have e1 := hpow t (Finset.mem_coe.mp ht)
    have e2 := hpow t' (Finset.mem_coe.mp ht')
    simp only at h
    rw [h] at e1
    omega
  have hj2 : ∀ x ∈ M.image (fun t => (1 + t).factorization 2), 2 ≤ x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htT := (Finset.mem_filter.mp ht).1
    have h3 : 3 ≤ t := by
      have := (hT t htT).1.two_le
      have := (hT t htT).2
      omega
    by_contra hlt
    push_neg at hlt
    have hle : 2 ^ ((1 + t).factorization 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hpow t ht
    omega
  have hk := key _ hj2
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hk
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H1.leaf
