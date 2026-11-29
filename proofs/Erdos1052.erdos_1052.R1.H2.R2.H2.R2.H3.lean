import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H3 := by
  intro n hn hnsq
  dsimp only
  intro hsum hge1
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set P := n.primeFactors.erase 2
  have hP_union : P = S ∪ R := by
    ext p
    simp only [P, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpm⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpm, hp2, h1⟩
      · exact Or.inr ⟨hpm, hp2, h1⟩
    · rintro (⟨hpm, hp2, _⟩ | ⟨hpm, hp2, _⟩) <;> exact ⟨hp2, hpm⟩
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    simp only [S, R, Finset.mem_filter] at hpS hpR
    exact hpR.2.2 hpS.2.2
  have hS_sub : S ⊆ P := by
    rw [hP_union]
    exact Finset.subset_union_left
  have hS3_le : ∀ p ∈ S.filter (fun p => p % 4 = 3),
      2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp
    have hfac1 : n.factorization p = 1 := hp.1.2.2
    rw [hfac1, pow_one]
    have h4dvd : 2 ^ 2 ∣ 1 + p := by omega
    have hne : 1 + p ≠ 0 := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4dvd
  have hwt : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 := by
    rw [hsum, hP_union, Finset.sum_union hdisj]
    have hR_le : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
      calc R.card = ∑ _p ∈ R, 1 := by simp
        _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
            refine Finset.sum_le_sum fun p hp => hge1 p ?_
            rw [hP_union]
            exact Finset.mem_union_right S hp
    have hS_split : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
        (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have hS3_sum : 2 * (S.filter (fun p => p % 4 = 3)).card ≤
        ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
      calc 2 * (S.filter (fun p => p % 4 = 3)).card
          = ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum hS3_le
    have hSnot3_sum : (S.filter (fun p => ¬ p % 4 = 3)).card ≤
        ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
      calc (S.filter (fun p => ¬ p % 4 = 3)).card
          = ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum fun p hp => hge1 p (hS_sub (Finset.mem_of_mem_filter p hp))
    have hcard_S : (S.filter (fun p => p % 4 = 3)).card + (S.filter (fun p => ¬ p % 4 = 3)).card = S.card := by
      simpa using Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) (fun _ => (1 : ℕ))
    omega
  refine ⟨hwt, ?_⟩
  by_contra hR0
  have hRempty : R = ∅ := Finset.card_eq_zero.mp (by omega)
  apply hnsq
  set m := n / 2 ^ padicValNat 2 n
  have hnpos : 0 < n := hn.2
  have hdvd2 : 2 ^ padicValNat 2 n ∣ n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le hnpos.ne').mpr le_rfl
  have hm_ne : m ≠ 0 := by
    intro h0
    have hmul : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hdvd2
    rw [h0, mul_zero] at hmul
    omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hp_dvd_m : p ∣ m := dvd_trans (dvd_mul_left p p) hp2
  have hm_dvd_n : m ∣ n := Nat.div_dvd_of_dvd hdvd2
  have hp2_dvd_n : p ^ 2 ∣ n := by
    have : p ^ 2 = p * p := sq p
    rw [this]
    exact dvd_trans hp2 hm_dvd_n
  have hp_ne2 : p ≠ 2 := by
    intro hp2eq
    subst hp2eq
    have h2_dvd_m : 2 ∣ m := hp_dvd_m
    have hmul : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hdvd2
    have hpow_succ : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rcases h2_dvd_m with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc n = 2 ^ padicValNat 2 n * m := hmul.symm
        _ = 2 ^ padicValNat 2 n * (2 * k) := by rw [hk]
        _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [pow_succ]; ring
    have hle : padicValNat 2 n + 1 ≤ padicValNat 2 n := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (padicValNat_dvd_iff_le (Nat.ne_of_gt hnpos)).mp hpow_succ
    omega
  have hp_mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hp_dvd_m hm_dvd_n, Nat.ne_of_gt hnpos⟩
  have hfac_ge2 : 2 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hnpos)).mp hp2_dvd_n
  have hpR : p ∈ R := by
    simp only [R, Finset.mem_filter]
    exact ⟨hp_mem, hp_ne2, by omega⟩
  rw [hRempty] at hpR
  exact Finset.notMem_empty p hpR
