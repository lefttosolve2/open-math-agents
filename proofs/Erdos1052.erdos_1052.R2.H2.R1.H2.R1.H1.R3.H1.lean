import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

/-! Distinct Mersenne primes t in M have distinct 2-adic exponents >= 2 summing to at most a + 1. -/

private lemma card_mul_add_three_le_two_sum {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (M : Finset α) (f : α → ℕ),
      M.card = m →
      (∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y) →
      (∀ x ∈ M, 2 ≤ f x) →
      m * (m + 3) ≤ 2 * ∑ x ∈ M, f x := by
  intro m
  induction m with
  | zero =>
    intro M f hcard _ _
    simp
  | succ m ih =>
    intro M f hcard hinj hge
    have hne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀M, hx₀max⟩ := Finset.exists_max_image M f hne
    have hfx₀ : m + 2 ≤ f x₀ := by
      have hsub : M.image f ⊆ Finset.Icc 2 (f x₀) := by
        intro v hv
        obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_Icc.mpr ⟨hge y hyM, hx₀max y hyM⟩
      have hcard_img : (M.image f).card = M.card :=
        Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x hx y hy hxy)
      have hle := Finset.card_le_card hsub
      rw [hcard_img, hcard, Nat.card_Icc] at hle
      have h2 := hge x₀ hx₀M
      omega
    have herase_card : (M.erase x₀).card = m := by
      rw [Finset.card_erase_of_mem hx₀M, hcard]
      omega
    have hih := ih (M.erase x₀) f herase_card
      (fun x hx y hy => hinj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (fun x hx => hge x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ M, f x = f x₀ + ∑ x ∈ M.erase x₀, f x :=
      (Finset.add_sum_erase M f hx₀M).symm
    rw [hsum]
    nlinarith


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e a S hq hq2 ha hS hbal
  dsimp only
  set M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
  have hpow : ∀ t ∈ M, 1 + t = 2 ^ ((1 + t).factorization 2) := by
    intro t ht
    have hord : ordCompl[2] (1 + t) = 1 := (Finset.mem_filter.mp ht).2
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [hord, mul_one] at hmul
    exact hmul.symm
  have hinj : ∀ x ∈ M, ∀ y ∈ M, (1 + x).factorization 2 = (1 + y).factorization 2 → x = y := by
    intro x hx y hy heq
    have hx1 := hpow x hx
    have hy1 := hpow y hy
    rw [heq] at hx1
    omega
  have hge2 : ∀ t ∈ M, 2 ≤ (1 + t).factorization 2 := by
    intro t ht
    have htS : t ∈ S := (Finset.mem_filter.mp ht).1
    have htp : t.Prime := (hS t htS).1
    have htne2 : t ≠ 2 := (hS t htS).2.1
    have ht3 : 3 ≤ t := by have := htp.two_le; omega
    have h1t : 1 + t = 2 ^ ((1 + t).factorization 2) := hpow t ht
    by_contra hlt
    have hle1 : (1 + t).factorization 2 ≤ 1 := by omega
    have hpowle : 2 ^ ((1 + t).factorization 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
    omega
  have htri := card_mul_add_three_le_two_sum M.card M (fun t => (1 + t).factorization 2) rfl hinj hge2
  have hdvd_M : (∏ t ∈ M, (1 + t)) ∣ 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := by
    rw [← hbal]
    have hsub : M ⊆ S := Finset.filter_subset _ _
    exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ hsub) _
  have hrhs_ne : 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero e hq.ne_zero)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hlhs_ne : (∏ t ∈ M, (1 + t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => by omega
  have hle_fac : (∏ t ∈ M, (1 + t)).factorization 2 ≤
      (2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)).factorization 2 :=
    (Nat.factorization_le_iff_dvd hlhs_ne hrhs_ne).mpr hdvd_M 2
  have hlhs_sum : (∏ t ∈ M, (1 + t)).factorization 2 = ∑ t ∈ M, (1 + t).factorization 2 := by
    rw [Nat.factorization_prod (fun t _ => by omega), Finsupp.finset_sum_apply]
  have hrhs_fac : (2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    have hprod_ne : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero e hq.ne_zero)) hprod_ne,
      Nat.factorization_mul (by positivity) (pow_ne_zero e hq.ne_zero)]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hq_fac : (q ^ e).factorization 2 = 0 := by
      rw [Nat.Prime.factorization_pow hq, Finsupp.single_apply, if_neg hq2]
    have hS_fac : (∏ p ∈ S, p).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finset_sum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      rw [(hS p hp).1.factorization, Finsupp.single_apply, if_neg (hS p hp).2.1]
    rw [hq_fac, hS_fac, add_zero, add_zero]
  rw [hlhs_sum, hrhs_fac] at hle_fac
  omega
