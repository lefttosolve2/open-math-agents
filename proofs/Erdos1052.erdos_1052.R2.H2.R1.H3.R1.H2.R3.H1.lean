import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

namespace OMA.S1052mers

open scoped BigOperators

/-- `m` distinct naturals, all at least 2, sum to at least `m (m + 3) / 2`. -/
theorem card_tri (F : Finset ℕ) :
    (∀ x ∈ F, 2 ≤ x) → F.card * (F.card + 3) ≤ 2 * ∑ x ∈ F, x := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro _
    simp
  | insert a s hlt ih =>
    intro h
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha : 2 ≤ a := h a (Finset.mem_insert_self a s)
    have hna : a ∉ s := fun hm => lt_irrefl a (hlt a hm)
    have hsub : s ⊆ Finset.Ico 2 a :=
      fun x hx => Finset.mem_Ico.mpr ⟨hs x hx, hlt x hx⟩
    have hc : s.card ≤ a - 2 := by
      have h1 := Finset.card_le_card hsub
      simpa using h1
    have hc2 : s.card + 2 ≤ a := by omega
    have h2 := ih hs
    rw [Finset.card_insert_of_notMem hna, Finset.sum_insert hna]
    nlinarith

/-- The 2-adic valuation of the balance equation. -/
theorem v2_sum (D k a : ℕ) (T : Finset ℕ) (hD : Odd D) (ha : 1 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p)) :
    ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k := by
  have hA0 : (2 ^ a + 1) ≠ 0 := by positivity
  have hB0 : (∏ p ∈ T, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x _ => by omega)
  have hC0 : (2 : ℕ) ^ (a + 1 - k) ≠ 0 := by positivity
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at hD
  have hE0 : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x hx => (hT x hx).1.ne_zero)
  have hA : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h3 := (Nat.dvd_add_right h2).mp h
    omega
  have hB : (∏ p ∈ T, (1 + p)).factorization 2 = ∑ p ∈ T, (1 + p).factorization 2 :=
    Nat.factorization_prod_apply (S := T) (g := fun p => 1 + p) (fun x _ => by omega)
  have hC : ((2 : ℕ) ^ (a + 1 - k)).factorization 2 = a + 1 - k := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hDf : D.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hD.not_two_dvd_nat
  have hE : (∏ p ∈ T, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (S := T) (g := fun p => p)
      (fun x hx => (hT x hx).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro x hx
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (hT x hx).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT x hx).1).mp h).symm
  have h := congrArg (fun n => n.factorization 2) hbal
  rw [Nat.factorization_mul hA0 hB0, Nat.factorization_mul (Nat.mul_ne_zero hC0 hD0) hE0,
    Nat.factorization_mul hC0 hD0] at h
  simp only [Finsupp.add_apply] at h
  omega

theorem main_bound (D k a : ℕ) (T : Finset ℕ) (hD : Odd D) (ha : 1 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p)) :
    (T.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
      ((T.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k) := by
  have hsum := v2_sum D k a T hD ha hT hbal
  set M := T.filter (fun t => ordCompl[2] (1 + t) = 1) with hM
  have hMT : M ⊆ T := Finset.filter_subset _ _
  have hpow : ∀ t ∈ M, 1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht
    rw [hM] at ht
    have h1 : ordCompl[2] (1 + t) = 1 := (Finset.mem_filter.mp ht).2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at h2
    exact h2.symm
  have hge : ∀ t ∈ M, 2 ≤ (1 + t).factorization 2 := by
    intro t ht
    have h1 := hpow t ht
    have h2 : 2 ≤ t := (hT t (hMT ht)).1.two_le
    by_contra hlt
    have h3 : (1 + t).factorization 2 ≤ 1 := by omega
    have h4 : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) h3
    omega
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hpow x (Finset.mem_coe.mp hx)
    have h2 := hpow y (Finset.mem_coe.mp hy)
    simp only at hxy
    rw [hxy] at h1
    omega
  have hcard : (M.image (fun t => (1 + t).factorization 2)).card = M.card :=
    Finset.card_image_of_injOn hinj
  have hsumimg : ∑ x ∈ M.image (fun t => (1 + t).factorization 2), x
      = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image hinj
  have hF := card_tri (M.image (fun t => (1 + t).factorization 2)) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hge t ht)
  rw [hcard, hsumimg] at hF
  have hle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ T, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset hMT
  omega

end OMA.S1052mers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H1 := by
  intro D k a T hD ha hT hbal
  exact OMA.S1052mers.main_bound D k a T hD ha hT hbal
