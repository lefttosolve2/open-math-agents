import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3
-- Credit: @tjbanks
-- H1 := ∀ q e a : ℕ, ∀ S : Finset ℕ,     q.Prime → q ≠ 2 → 1 ≤ a →     (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →     (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =       2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →     let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)     M.card * (M.card + 3) ≤ 2 * (a + 1)

open scoped BigOperators

lemma oma_card_mul_le_sum (T : Finset ℕ) (h : ∀ x ∈ T, 2 ≤ x) :
    T.card * (T.card + 3) ≤ 2 * ∑ x ∈ T, x := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun hm => lt_irrefl a (hlt a hm)
    have ih' := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have h2a : 2 ≤ a := h a (Finset.mem_insert_self a s)
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨h x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hc : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    have hc' : s.card + 2 ≤ a := by omega
    nlinarith

theorem oma_mersenne_count_bound : ∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 1 ≤ a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
    M.card * (M.card + 3) ≤ 2 * (a + 1) := by
  intro q e a S hq hq2 ha hS heq
  dsimp only
  set M := S.filter (fun t => ordCompl[2] (1 + t) = 1) with hMdef
  set k : ℕ → ℕ := fun t => (1 + t).factorization 2 with hkdef
  have hM : ∀ t ∈ M, 1 + t = 2 ^ k t := by
    intro t ht
    have hc := (Finset.mem_filter.mp ht).2
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [hc, mul_one] at this
    exact this.symm
  have hinj : Set.InjOn k M := by
    intro t ht t' ht' hkk
    have h1 := hM t ht
    have h2 := hM t' ht'
    rw [hkk] at h1
    omega
  have hk2 : ∀ t ∈ M, 2 ≤ k t := by
    intro t ht
    have hp := (hS t (Finset.mem_filter.mp ht).1)
    have h3 : 3 ≤ t := by
      have := hp.1.two_le
      have : t ≠ 2 := hp.2.1
      omega
    have h := hM t ht
    by_contra hlt
    rw [not_le] at hlt
    have : 2 ^ k t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hprod : ∏ t ∈ M, (1 + t) = 2 ^ (∑ t ∈ M, k t) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl hM
  have hodd : Odd (q ^ e * ∏ p ∈ S, p) := by
    refine Odd.mul (Odd.pow (hq.odd_of_ne_two hq2)) ?_
    apply Finset.prod_induction _ Odd (fun x y hx hy => hx.mul hy) odd_one
    intro p hp
    exact (hS p hp).1.odd_of_ne_two (hS p hp).2.1
  have hdvd : 2 ^ (∑ t ∈ M, k t) ∣ 2 ^ (a + 1) * (q ^ e * ∏ p ∈ S, p) := by
    rw [← hprod, ← mul_assoc, ← heq]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset M S _ (Finset.filter_subset _ _))
      (Dvd.intro_left _ rfl)
  have hcop : Nat.Coprime (2 ^ (∑ t ∈ M, k t)) (q ^ e * ∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  have hle : ∑ t ∈ M, k t ≤ a + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right hdvd)
  have hcard : (M.image k).card = M.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ x ∈ M.image k, x = ∑ t ∈ M, k t := Finset.sum_image hinj
  have key := oma_card_mul_le_sum (M.image k) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hk2 t ht)
  rw [hcard, hsum] at key
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H1 :=
  oma_mersenne_count_bound
