import OMAReductions.R_Erdos396_erdos_396_R39

open Finset

private def sm (k m : ℕ) : ℕ := ∏ p ∈ (range (k+1)).filter Nat.Prime, p ^ m.factorization p
private def rg (k m : ℕ) : ℕ := m / sm k m

private theorem sm_eq (k m : ℕ) :
    sm k m = (m.factorization.filter (· ≤ k)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index]
  symm
  apply Finset.prod_subset
  · intro p hp
    rw [Finsupp.support_filter, mem_filter] at hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp.1⟩
  · intro p hp hp'
    rw [Finsupp.support_filter, mem_filter] at hp'
    have hp_le : p ≤ k := by have := mem_range.mp (mem_filter.mp hp).1; omega
    rw [Finsupp.notMem_support_iff.mp (fun h => hp' ⟨h, hp_le⟩), pow_zero]

private theorem sm_filter_le (k m : ℕ) : m.factorization.filter (· ≤ k) ≤ m.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

private theorem sm_dvd (k m : ℕ) : sm k m ∣ m := by
  rw [sm_eq]
  exact Nat.prod_pow_dvd_of_le_factorization (sm_filter_le k m)

private theorem sm_factor (k m p : ℕ) :
    (sm k m).factorization p = if p ≤ k then m.factorization p else 0 := by
  rw [sm_eq, Nat.factorization_prod_pow_eq_self_of_le_factorization (sm_filter_le k m), Finsupp.filter_apply]

private theorem sm_rg (k m : ℕ) : sm k m * rg k m = m := Nat.mul_div_cancel' (sm_dvd k m)

private theorem rg_dvd (k m : ℕ) : rg k m ∣ m := by
  calc
    rg k m ∣ sm k m * rg k m := dvd_mul_left _ _
    _ = m := sm_rg k m

private theorem rg_factor {k m p : ℕ} (hm : m ≠ 0) :
    (rg k m).factorization p = if p ≤ k then 0 else m.factorization p := by
  have hn := (sm_rg k m).symm ▸ hm
  have h := congrArg (fun z : ℕ => z.factorization p) (sm_rg k m)
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  simp only [Finsupp.add_apply, sm_factor] at h
  by_cases hpk : p ≤ k <;> simp [hpk] at h ⊢ <;> omega

private theorem rg_not_dvd {k m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hle : p ≤ k) :
    ¬p ∣ rg k m := by
  have hn := (sm_rg k m).symm ▸ hm
  intro h
  have h := (hp.dvd_iff_one_le_factorization (right_ne_zero_of_mul hn)).mp h
  rw [rg_factor hm, if_pos hle] at h
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := by
  intro k n hk
  let s := range (k+1)
  let S := fun i => sm k (n-i)
  let R := fun i => rg k (n-i)
  have i_le (i : ℕ) (hi : i ∈ s) : i ≤ k := by have := mem_range.mp hi; omega
  have nz (i : ℕ) (hi : i ∈ s) : n-i ≠ 0 := by have := i_le i hi; omega
  have pair (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hne : i ≠ j) :
      Nat.Coprime (R i) (R j) := by
    apply Nat.coprime_of_dvd
    intro p hp hpi hpj
    have di := hpi.trans (rg_dvd k (n-i))
    have dj := hpj.trans (rg_dvd k (n-j))
    have hi := i_le i hi
    have hj := i_le j hj
    have hpk : p ≤ k := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have d : p ∣ j-i := by simpa [show (n-i)-(n-j)=j-i by omega] using Nat.dvd_sub di dj
        exact (Nat.le_of_dvd (by omega) d).trans (by omega)
      · have d : p ∣ i-j := by simpa [show (n-j)-(n-i)=i-j by omega] using Nat.dvd_sub dj di
        exact (Nat.le_of_dvd (by omega) d).trans (by omega)
    exact rg_not_dvd (by omega : n-i ≠ 0) hp hpk hpi
  have hc : Nat.Coprime (∏ i ∈ s, S i) (∏ i ∈ s, R i) := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    apply Nat.coprime_of_dvd
    intro p hp hd
    have hn := (sm_rg k (n-i)).symm ▸ nz i hi
    have hv := (hp.dvd_iff_one_le_factorization (left_ne_zero_of_mul hn)).mp hd
    have hpk : p ≤ k := by
      by_contra h
      rw [sm_factor, if_neg h] at hv
      omega
    exact rg_not_dvd (nz j hj) hp hpk
  have prod_eq : (∏ i ∈ s, S i) * (∏ i ∈ s, R i) = n.descFactorial (k+1) := by
    rw [← Finset.prod_mul_distrib, Nat.descFactorial_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => sm_rg k (n-i)
  change (∀ i ∈ s, S i ∣ n-i ∧ ∀ p : ℕ, p.Prime → p ≤ k → ¬p ∣ R i) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (R i) (R j)) ∧
    (n.descFactorial (k+1) ∣ n.centralBinom ↔
      (∏ i ∈ s, S i) ∣ n.centralBinom ∧ ∀ i ∈ s, R i ∣ n.centralBinom)
  refine ⟨fun i hi => ⟨sm_dvd k (n-i), fun p hp hle => rg_not_dvd (nz i hi) hp hle⟩, pair, ?_⟩
  rw [← prod_eq]
  constructor
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h, fun i hi =>
      ((Finset.dvd_prod_of_mem R hi).trans (dvd_mul_left _ _)).trans h⟩
  · rintro ⟨hs, hr⟩
    apply hc.mul_dvd_of_dvd_of_dvd hs
    have h (i : ℕ) (hi : i ∈ s) : (R i : ℤ) ∣ (n.centralBinom : ℤ) := by exact_mod_cast hr i hi
    have h2 := Finset.prod_dvd_of_coprime (s := fun i => (R i : ℤ)) (t := s)
      (fun i hi j hj hij => (pair i hi j hj hij).isCoprime) h
    exact_mod_cast h2
