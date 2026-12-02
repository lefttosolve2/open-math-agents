import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R4

/-!
# Proof of `Erdos1052.erdos_1052.R8.H2.R4.H1` (Wall's `v_2(n) ∈ {4, 5, 6}` Classification)

We prove directly from the unitary-divisor product equation, the 2-adic valuation budget
`∑_{p ∈ P_odd} v_2(1 + p ^ v_p(n)) = v_2(n) + 1`, and the rational Euler-product identity
`∏_{p ∈ P_odd} (1 + p^(-v_p(n))) = 2^(v_2(n) + 1) / (2^v_2(n) + 1)` that:
- no unitary perfect number satisfies `padicValNat 2 n = 4`,
- no unitary perfect number satisfies `padicValNat 2 n = 5`, and
- the unique unitary perfect number satisfying `padicValNat 2 n = 6` is `87360 = 2^6 * 3 * 5 * 7 * 13`.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R8_H2_R4

section WallClassification

private lemma odd_prime_v2_pos {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hp_pr.odd_of_ne_two hp_ne2
  have h2dvd : 2 ∣ 1 + p ^ n.factorization p :=
    even_iff_two_dvd.mp (by rw [add_comm]; exact (hp_odd.pow (n := n.factorization p)).add_one)
  exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd

private lemma card_le_sum_v2 {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors.erase 2) :
    A.card ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
  calc
    A.card = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum fun p hp => odd_prime_v2_pos (hA hp)

private lemma prod_one_add_inv_le_of_sdiff {A B : Finset ℕ} {M : ℕ}
    (hcard : A.card ≤ B.card)
    (hApos : ∀ p ∈ A, 0 < p) (hBpos : ∀ q ∈ B, 0 < q)
    (hMpos : 0 < M)
    (hB_le : ∀ q ∈ B, q ≤ M) (hA_ge : ∀ p ∈ A \ B, M ≤ p) :
    ∏ p ∈ A, (1 + (p : ℚ)⁻¹) ≤ ∏ q ∈ B, (1 + (q : ℚ)⁻¹) := by
  let f : ℕ → ℚ := fun x => 1 + (x : ℚ)⁻¹
  have hf_nonneg : ∀ x : ℕ, 0 ≤ f x := fun x => by
    dsimp [f]; positivity
  have hA_disj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right disjoint_sdiff_self_right
  have hB_disj : Disjoint (A ∩ B) (B \ A) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left disjoint_sdiff_self_right
  have hA_eq : A = (A ∩ B) ∪ (A \ B) := by ext x; simp; tauto
  have hB_eq : B = (A ∩ B) ∪ (B \ A) := by ext x; simp; tauto
  have hcard_diff : (A \ B).card ≤ (B \ A).card := by
    have h1 : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hA_eq]
      exact Finset.card_union_of_disjoint hA_disj
    have h2 : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hB_eq]
      exact Finset.card_union_of_disjoint hB_disj
    omega
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hMpos
  have hdiff_le : ∏ p ∈ A \ B, f p ≤ ∏ q ∈ B \ A, f q := by
    have h1 : ∏ p ∈ A \ B, f p ≤ (f M) ^ (A \ B).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun p _ => hf_nonneg p) fun p hp => ?_
      dsimp [f]
      have hpM : (M : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr (hA_ge p hp)
      have hinv : (p : ℚ)⁻¹ ≤ (M : ℚ)⁻¹ := inv_anti₀ hM_q hpM
      linarith
    have h2 : (f M) ^ (A \ B).card ≤ (f M) ^ (B \ A).card := by
      have hf1 : (1 : ℚ) ≤ f M := by dsimp [f]; linarith [inv_nonneg.mpr hM_q.le]
      exact pow_le_pow_right₀ hf1 hcard_diff
    have h3 : (f M) ^ (B \ A).card ≤ ∏ q ∈ B \ A, f q := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => hf_nonneg M) fun q hq => ?_
      dsimp [f]
      have hqB : q ∈ B := (Finset.mem_sdiff.mp hq).1
      have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (hBpos q hqB)
      have hqM : (q : ℚ) ≤ (M : ℚ) := Nat.cast_le.mpr (hB_le q hqB)
      have hinv : (M : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ := inv_anti₀ hq_pos hqM
      linarith
    exact le_trans h1 (le_trans h2 h3)
  have hprodA : ∏ p ∈ A, f p = (∏ p ∈ A ∩ B, f p) * (∏ p ∈ A \ B, f p) := by
    conv_lhs => rw [hA_eq]
    exact Finset.prod_union hA_disj
  have hprodB : ∏ q ∈ B, f q = (∏ q ∈ A ∩ B, f q) * (∏ q ∈ B \ A, f q) := by
    conv_lhs => rw [hB_eq]
    exact Finset.prod_union hB_disj
  rw [hprodA, hprodB]
  exact mul_le_mul_of_nonneg_left hdiff_le (Finset.prod_nonneg fun p _ => hf_nonneg p)

private lemma euler_term_le_one_add_inv {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 1 + (p : ℚ)⁻¹ := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hp_q : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pr.pos
  have hpow : (p : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_lt.le : (1 : ℚ) ≤ p) he
  linarith [inv_anti₀ hp_q hpow]

private lemma euler_term_le_sq {n p : ℕ} (hp : p ∈ n.primeFactors) (he : 2 ≤ n.factorization p) :
    1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 1 + ((p : ℚ) ^ 2)⁻¹ := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_q : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pr.pos
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
    pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_lt.le : (1 : ℚ) ≤ p) he
  linarith [inv_anti₀ hp2_pos hpow]

private lemma euler_prod_le_of_sdiff {n : ℕ} {A B : Finset ℕ} {M : ℕ}
    (hn : 0 < n) (hA : A ⊆ n.primeFactors.erase 2)
    (hcard : A.card ≤ B.card)
    (hBpos : ∀ q ∈ B, 0 < q) (hMpos : 0 < M)
    (hB_le : ∀ q ∈ B, q ≤ M) (hA_ge : ∀ p ∈ A \ B, M ≤ p) :
    ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ ∏ q ∈ B, (1 + (q : ℚ)⁻¹) := by
  calc
    ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
        ≤ ∏ p ∈ A, (1 + (p : ℚ)⁻¹) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp =>
            euler_term_le_one_add_inv hn (Finset.mem_of_mem_erase (hA hp))
    _ ≤ ∏ q ∈ B, (1 + (q : ℚ)⁻¹) :=
      prod_one_add_inv_le_of_sdiff hcard
        (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hA hp))).pos)
        hBpos hMpos hB_le hA_ge

private lemma mem_odd_of_dvd_odd_part {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ n / 2 ^ padicValNat 2 n) :
    p ∈ n.primeFactors.erase 2 := by
  have hdvd_n : p ∣ n := dvd_trans hdvd (Nat.div_dvd_of_dvd (by
    rw [padicValNat_two_eq_fac]; exact Nat.ordProj_dvd n 2))
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hdvd_n, hn.2.ne'⟩⟩

private lemma prod_pos_euler {n : ℕ} (A : Finset ℕ) :
    0 ≤ ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
  Finset.prod_nonneg fun _ _ => by positivity

private lemma odd_prime_ge_11 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma odd_prime_ge_13 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) : 13 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma odd_prime_ge_17 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) (h13 : p ≠ 13) :
    17 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma odd_prime_ge_19 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) : 19 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma odd_prime_ge_23 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) (h19 : p ≠ 19) : 23 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma odd_prime_ge_29 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) (h19 : p ≠ 19) (h23 : p ≠ 23) : 29 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first | exact absurd hp (by decide) | omega

private lemma no_unitary_v2_eq_4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 4) : False := by
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hsum := sum_v2_odd_primes hn ha1
  have heul := rat_euler_product hn ha1
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  rw [ha] at hsum heul hseed
  norm_num at heul hseed
  set P := n.primeFactors.erase 2
  have h17 : 17 ∈ P := mem_odd_of_dvd_odd_part hn (by decide) (by decide) (ha.symm ▸ hseed)
  have hv17 : 1 ≤ (1 + 17 ^ n.factorization 17).factorization 2 := odd_prime_v2_pos h17
  have hsum17 : ∑ p ∈ P.erase 17, (1 + p ^ n.factorization p).factorization 2 +
      (1 + 17 ^ n.factorization 17).factorization 2 = 5 := by
    have := Finset.add_sum_erase P (fun p => (1 + p ^ n.factorization p).factorization 2) h17
    omega
  have h3 : 3 ∈ P := by
    by_contra h3not
    have hcard : (P.erase 17).card ≤ 4 := by
      have := card_le_sum_v2 (Finset.erase_subset 17 P)
      omega
    have hprod_rest : ∏ p ∈ P.erase 17, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
        ∏ q ∈ ({5, 7, 11, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
      refine euler_prod_le_of_sdiff (M := 19) hn.2 (Finset.erase_subset 17 P)
        (by simpa using hcard) (by decide) (by decide) (by decide) ?_
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_erase] at hp
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp.1.2)
      have hp2 := (Finset.mem_erase.mp hp.1.2).1
      have hp3 : p ≠ 3 := fun h => h3not (h ▸ hp.1.2)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact odd_prime_ge_19 hp_pr hp2 hp3 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hp.1.1
    have h17_le : 1 + ((17 : ℚ) ^ n.factorization 17)⁻¹ ≤ 1 + (17 : ℚ)⁻¹ :=
      euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h17)
    have htot : (32 / 17 : ℚ) ≤ (1 + (17 : ℚ)⁻¹) *
        ∏ q ∈ ({5, 7, 11, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h17]
      exact mul_le_mul h17_le hprod_rest (prod_pos_euler _) (by positivity)
    norm_num at htot
  have h3_ne_17 : (3 : ℕ) ≠ 17 := by decide
  have h3_in_er : 3 ∈ P.erase 17 := Finset.mem_erase.mpr ⟨h3_ne_17, h17 |> fun _ => h3⟩
  have hv3 : 1 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := odd_prime_v2_pos h3
  set A := (P.erase 17).erase 3
  have hA_sub : A ⊆ P := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hsumA : ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 +
      (1 + 3 ^ n.factorization 3).factorization 2 +
      (1 + 17 ^ n.factorization 17).factorization 2 = 5 := by
    have := Finset.add_sum_erase (P.erase 17) (fun p => (1 + p ^ n.factorization p).factorization 2) h3_in_er
    dsimp only [A]; omega
  have hfac3_eq1 : n.factorization 3 = 1 := by
    have hfac3_pos : 1 ≤ n.factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h3))
    by_contra hne1
    have hfac3_ge2 : 2 ≤ n.factorization 3 := by omega
    have hcardA : A.card ≤ 3 := by
      have := card_le_sum_v2 hA_sub
      omega
    have hprodA : ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
        ∏ q ∈ ({5, 7, 11} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
      refine euler_prod_le_of_sdiff (M := 13) hn.2 hA_sub (by simpa using hcardA)
        (by decide) (by decide) (by decide) ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
      have hp17 : p ≠ 17 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp.1)).1
      have hpP : p ∈ P := hA_sub hp.1
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact odd_prime_ge_13 hp_pr hp2 hp3 hp.2.1 hp.2.2.1 hp.2.2.2
    have h3_le : 1 + ((3 : ℚ) ^ n.factorization 3)⁻¹ ≤ 1 + ((3 : ℚ) ^ 2)⁻¹ :=
      euler_term_le_sq (Finset.mem_of_mem_erase h3) hfac3_ge2
    have h17_le : 1 + ((17 : ℚ) ^ n.factorization 17)⁻¹ ≤ 1 + (17 : ℚ)⁻¹ :=
      euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h17)
    have htot : (32 / 17 : ℚ) ≤ (1 + (17 : ℚ)⁻¹) * ((1 + ((3 : ℚ) ^ 2)⁻¹) *
        ∏ q ∈ ({5, 7, 11} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h17, ← Finset.mul_prod_erase _ _ h3_in_er]
      refine mul_le_mul h17_le ?_ (by positivity) (by positivity)
      exact mul_le_mul h3_le hprodA (prod_pos_euler _) (by positivity)
    norm_num at htot
  have hfac17_ge2 : 2 ≤ n.factorization 17 := by
    have hfac17_pos : 1 ≤ n.factorization 17 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h17))
    by_contra hlt2
    have hfac17_eq1 : n.factorization 17 = 1 := by omega
    have h18dvd : 18 ∣ 2 * n := by
      rw [← prod_unitary_eq_two_mul hn]
      have h17m : 17 ∈ n.primeFactors := Finset.mem_of_mem_erase h17
      have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h17m
      simpa [hfac17_eq1] using this
    have h9dvd : 9 ∣ n := by
      have : 2 * 9 ∣ 2 * n := h18dvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
    have h3sq : 2 ≤ n.factorization 3 := by
      have h9eq : 3 ^ 2 ∣ n := h9dvd
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn.2.ne').mp h9eq
    omega
  have hv3_eq2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [hfac3_eq1]
    have : (4 : ℕ) = 2 ^ 2 := by decide
    simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 2))
  have hcardA : A.card ≤ 2 := by
    have := card_le_sum_v2 hA_sub
    omega
  have hprodA : ∏ p ∈ A, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
      ∏ q ∈ ({5, 7} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
    refine euler_prod_le_of_sdiff (M := 11) hn.2 hA_sub (by simpa using hcardA)
      (by decide) (by decide) (by decide) ?_
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
    have hpP : p ∈ P := hA_sub hp.1
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact odd_prime_ge_11 hp_pr hp2 hp3 hp.2.1 hp.2.2
  have h17_le : 1 + ((17 : ℚ) ^ n.factorization 17)⁻¹ ≤ 1 + ((17 : ℚ) ^ 2)⁻¹ :=
    euler_term_le_sq (Finset.mem_of_mem_erase h17) hfac17_ge2
  have htot : (32 / 17 : ℚ) ≤ (1 + ((17 : ℚ) ^ 2)⁻¹) * ((1 + ((3 : ℚ) ^ 1)⁻¹) *
      ∏ q ∈ ({5, 7} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
    rw [← heul, ← Finset.mul_prod_erase _ _ h17, ← Finset.mul_prod_erase _ _ h3_in_er, hfac3_eq1]
    refine mul_le_mul h17_le ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hprodA (by positivity)
  norm_num at htot

private lemma no_unitary_v2_eq_5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 5) : False := by
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hsum := sum_v2_odd_primes hn ha1
  have heul := rat_euler_product hn ha1
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  rw [ha] at hsum heul hseed
  norm_num at heul hseed
  set P := n.primeFactors.erase 2
  have h3 : 3 ∈ P := mem_odd_of_dvd_odd_part hn (by decide) (by decide)
    (dvd_trans (by decide : 3 ∣ 33) (ha.symm ▸ hseed))
  have h11 : 11 ∈ P := mem_odd_of_dvd_odd_part hn (by decide) (by decide)
    (dvd_trans (by decide : 11 ∣ 33) (ha.symm ▸ hseed))
  have h3_in_er : 3 ∈ P.erase 11 := Finset.mem_erase.mpr ⟨by decide, h3⟩
  set R := (P.erase 11).erase 3
  have hR_sub : R ⊆ P := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hv3 : 1 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := odd_prime_v2_pos h3
  have hv11 : 1 ≤ (1 + 11 ^ n.factorization 11).factorization 2 := odd_prime_v2_pos h11
  have hsumR : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 +
      (1 + 3 ^ n.factorization 3).factorization 2 +
      (1 + 11 ^ n.factorization 11).factorization 2 = 6 := by
    have h1 := Finset.add_sum_erase P (fun p => (1 + p ^ n.factorization p).factorization 2) h11
    have h2 := Finset.add_sum_erase (P.erase 11) (fun p => (1 + p ^ n.factorization p).factorization 2) h3_in_er
    dsimp only [R]; omega
  have hfac3_eq1 : n.factorization 3 = 1 := by
    have hfac3_pos : 1 ≤ n.factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h3))
    by_contra hne1
    have hfac3_ge2 : 2 ≤ n.factorization 3 := by omega
    have hcardR : R.card ≤ 4 := by
      have := card_le_sum_v2 hR_sub
      omega
    have hprodR : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
        ∏ q ∈ ({5, 7, 13, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
      refine euler_prod_le_of_sdiff (M := 19) hn.2 hR_sub (by simpa using hcardR)
        (by decide) (by decide) (by decide) ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
      have hp11 : p ≠ 11 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp.1)).1
      have hpP : p ∈ P := hR_sub hp.1
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact odd_prime_ge_19 hp_pr hp2 hp3 hp.2.1 hp.2.2.1 hp11 hp.2.2.2.1 hp.2.2.2.2
    have h3_le := euler_term_le_sq (Finset.mem_of_mem_erase h3) hfac3_ge2
    have h11_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h11)
    have htot : (64 / 33 : ℚ) ≤ (1 + (11 : ℚ)⁻¹) * ((1 + ((3 : ℚ) ^ 2)⁻¹) *
        ∏ q ∈ ({5, 7, 13, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er]
      refine mul_le_mul h11_le ?_ (by positivity) (by positivity)
      exact mul_le_mul h3_le hprodR (prod_pos_euler _) (by positivity)
    norm_num at htot
  have hv3_eq2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [hfac3_eq1]
    have : (4 : ℕ) = 2 ^ 2 := by decide
    simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 2))
  have hfac11_pos : 1 ≤ n.factorization 11 :=
    Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h11))
  by_cases h11_eq1 : n.factorization 11 = 1
  · have hv11_eq2 : (1 + 11 ^ n.factorization 11).factorization 2 = 2 := by
      rw [h11_eq1]
      have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
      rw [show 1 + 11 ^ 1 = 12 by decide, h12, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      simp
    have hsumR_le2 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 = 2 := by omega
    by_cases h7R : 7 ∈ R
    · have h7_pos : 1 ≤ n.factorization 7 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR_sub h7R)))
      have h7_ge2 : 2 ≤ n.factorization 7 := by
        by_contra hlt2
        have h7_eq1 : n.factorization 7 = 1 := by omega
        have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
          rw [h7_eq1]
          have : (8 : ℕ) = 2 ^ 3 := by decide
          simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 3))
        have hle := Finset.single_le_sum (f := fun p => (1 + p ^ n.factorization p).factorization 2)
          (fun _ _ => Nat.zero_le _) h7R
        omega
      have hv7 : 1 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := odd_prime_v2_pos (hR_sub h7R)
      have hcard_er : (R.erase 7).card ≤ 1 := by
        have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
        have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
        omega
      have hprod_er : ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
          ∏ q ∈ ({5} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
        refine euler_prod_le_of_sdiff (M := 13) hn.2 (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
          (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
        intro p hp
        rw [Finset.mem_sdiff] at hp
        have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
        have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
        have hp11 : p ≠ 11 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpR)).1
        have hpP : p ∈ P := hR_sub hpR
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
        simp only [Finset.mem_singleton] at hp
        exact odd_prime_ge_13 hp_pr hp2 hp3 hp.2 hp7 hp11
      have h7_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR_sub h7R)) h7_ge2
      have htot : (64 / 33 : ℚ) ≤ (1 + ((11 : ℚ) ^ 1)⁻¹) * ((1 + ((3 : ℚ) ^ 1)⁻¹) *
          ((1 + ((7 : ℚ) ^ 2)⁻¹) * ∏ q ∈ ({5} : Finset ℕ), (1 + (q : ℚ)⁻¹))) := by
        rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er,
          ← Finset.mul_prod_erase _ _ h7R, h11_eq1, hfac3_eq1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact mul_le_mul h7_le hprod_er (prod_pos_euler _) (by positivity)
      norm_num at htot
    · have hcardR : R.card ≤ 2 := by
        have := card_le_sum_v2 hR_sub
        omega
      have hprodR : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
          ∏ q ∈ ({5, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
        refine euler_prod_le_of_sdiff (M := 17) hn.2 hR_sub (by simpa using hcardR)
          (by decide) (by decide) (by decide) ?_
        intro p hp
        rw [Finset.mem_sdiff] at hp
        have hp7 : p ≠ 7 := fun h => h7R (h ▸ hp.1)
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
        have hp11 : p ≠ 11 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp.1)).1
        have hpP : p ∈ P := hR_sub hp.1
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact odd_prime_ge_17 hp_pr hp2 hp3 hp.2.1 hp7 hp11 hp.2.2
      have htot : (64 / 33 : ℚ) ≤ (1 + ((11 : ℚ) ^ 1)⁻¹) * ((1 + ((3 : ℚ) ^ 1)⁻¹) *
          ∏ q ∈ ({5, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
        rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er,
          h11_eq1, hfac3_eq1]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprodR (by positivity)) (by positivity)
      norm_num at htot
  · have h11_ge2 : 2 ≤ n.factorization 11 := by omega
    have h11_le := euler_term_le_sq (Finset.mem_of_mem_erase h11) h11_ge2
    have hsumR_le3 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 3 := by omega
    by_cases h7R : 7 ∈ R
    · have h7_pos : 1 ≤ n.factorization 7 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR_sub h7R)))
      by_cases h7_eq1 : n.factorization 7 = 1
      · have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
          rw [h7_eq1]
          have : (8 : ℕ) = 2 ^ 3 := by decide
          simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 3))
        have her_empty : R.erase 7 = ∅ := by
          have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
          have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
          exact Finset.card_eq_zero.mp (by omega)
        have htot : (64 / 33 : ℚ) ≤ (1 + ((11 : ℚ) ^ 2)⁻¹) *
            ((1 + ((3 : ℚ) ^ 1)⁻¹) * (1 + ((7 : ℚ) ^ 1)⁻¹)) := by
          rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er,
            ← Finset.mul_prod_erase _ _ h7R, her_empty, Finset.prod_empty, mul_one, hfac3_eq1, h7_eq1]
          exact mul_le_mul_of_nonneg_right h11_le (by positivity)
        norm_num at htot
      · have h7_ge2 : 2 ≤ n.factorization 7 := by omega
        have hv7 : 1 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := odd_prime_v2_pos (hR_sub h7R)
        have hcard_er : (R.erase 7).card ≤ 2 := by
          have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
          have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
          omega
        have hprod_er : ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
            ∏ q ∈ ({5, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
          refine euler_prod_le_of_sdiff (M := 17) hn.2 (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
            (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
          have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
          have hp11 : p ≠ 11 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpR)).1
          have hpP : p ∈ P := hR_sub hpR
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          exact odd_prime_ge_17 hp_pr hp2 hp3 hp.2.1 hp7 hp11 hp.2.2
        have h7_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR_sub h7R)) h7_ge2
        have htot : (64 / 33 : ℚ) ≤ (1 + ((11 : ℚ) ^ 2)⁻¹) * ((1 + ((3 : ℚ) ^ 1)⁻¹) *
            ((1 + ((7 : ℚ) ^ 2)⁻¹) * ∏ q ∈ ({5, 13} : Finset ℕ), (1 + (q : ℚ)⁻¹))) := by
          rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er,
            ← Finset.mul_prod_erase _ _ h7R, hfac3_eq1]
          refine mul_le_mul h11_le ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h7_le hprod_er (prod_pos_euler _) (by positivity)
        norm_num at htot
    · have hcardR : R.card ≤ 3 := by
        have := card_le_sum_v2 hR_sub
        omega
      have hprodR : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
          ∏ q ∈ ({5, 13, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
        refine euler_prod_le_of_sdiff (M := 19) hn.2 hR_sub (by simpa using hcardR)
          (by decide) (by decide) (by decide) ?_
        intro p hp
        rw [Finset.mem_sdiff] at hp
        have hp7 : p ≠ 7 := fun h => h7R (h ▸ hp.1)
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
        have hp11 : p ≠ 11 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp.1)).1
        have hpP : p ∈ P := hR_sub hp.1
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact odd_prime_ge_19 hp_pr hp2 hp3 hp.2.1 hp7 hp11 hp.2.2.1 hp.2.2.2
      have htot : (64 / 33 : ℚ) ≤ (1 + ((11 : ℚ) ^ 2)⁻¹) * ((1 + ((3 : ℚ) ^ 1)⁻¹) *
          ∏ q ∈ ({5, 13, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
        rw [← heul, ← Finset.mul_prod_erase _ _ h11, ← Finset.mul_prod_erase _ _ h3_in_er, hfac3_eq1]
        refine mul_le_mul h11_le ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hprodR (by positivity)
      norm_num at htot

private lemma unitary_v2_eq_6_eq_87360 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 6) : n = 87360 := by
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hsum := sum_v2_odd_primes hn ha1
  have heul := rat_euler_product hn ha1
  have hseed := two_pow_add_one_dvd_odd_part hn ha1
  rw [ha] at hsum heul hseed
  norm_num at heul hseed
  set P := n.primeFactors.erase 2
  have h5 : 5 ∈ P := mem_odd_of_dvd_odd_part hn (by decide) (by decide)
    (dvd_trans (by decide : 5 ∣ 65) (ha.symm ▸ hseed))
  have h13 : 13 ∈ P := mem_odd_of_dvd_odd_part hn (by decide) (by decide)
    (dvd_trans (by decide : 13 ∣ 65) (ha.symm ▸ hseed))
  have h5_er : 5 ∈ P.erase 13 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  set Q := (P.erase 13).erase 5
  have hQ_sub : Q ⊆ P := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hv5 : 1 ≤ (1 + 5 ^ n.factorization 5).factorization 2 := odd_prime_v2_pos h5
  have hv13 : 1 ≤ (1 + 13 ^ n.factorization 13).factorization 2 := odd_prime_v2_pos h13
  have hsumQ : ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 +
      (1 + 5 ^ n.factorization 5).factorization 2 +
      (1 + 13 ^ n.factorization 13).factorization 2 = 7 := by
    have h1 := Finset.add_sum_erase P (fun p => (1 + p ^ n.factorization p).factorization 2) h13
    have h2 := Finset.add_sum_erase (P.erase 13) (fun p => (1 + p ^ n.factorization p).factorization 2) h5_er
    dsimp only [Q]; omega
  have h3Q : 3 ∈ Q := by
    by_contra h3not
    have hcardQ : Q.card ≤ 5 := by
      have := card_le_sum_v2 hQ_sub
      omega
    have hprodQ : ∏ p ∈ Q, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
        ∏ q ∈ ({7, 11, 17, 19, 23} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
      refine euler_prod_le_of_sdiff (M := 29) hn.2 hQ_sub (by simpa using hcardQ)
        (by decide) (by decide) (by decide) ?_
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hp3 : p ≠ 3 := fun h => h3not (h ▸ hp.1)
      have hp5 : p ≠ 5 := (Finset.mem_erase.mp hp.1).1
      have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp.1)).1
      have hpP : p ∈ P := hQ_sub hp.1
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact odd_prime_ge_29 hp_pr hp2 hp3 hp5 hp.2.1 hp.2.2.1 hp13 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    have h5_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h5)
    have h13_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h13)
    have htot : (128 / 65 : ℚ) ≤ (1 + (13 : ℚ)⁻¹) * ((1 + (5 : ℚ)⁻¹) *
        ∏ q ∈ ({7, 11, 17, 19, 23} : Finset ℕ), (1 + (q : ℚ)⁻¹)) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h13, ← Finset.mul_prod_erase _ _ h5_er]
      refine mul_le_mul h13_le ?_ (by positivity) (by positivity)
      exact mul_le_mul h5_le hprodQ (prod_pos_euler _) (by positivity)
    norm_num at htot
  have h3 : 3 ∈ P := hQ_sub h3Q
  set R := Q.erase 3
  have hR_sub : R ⊆ P := fun x hx => hQ_sub (Finset.mem_of_mem_erase hx)
  have hv3 : 1 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := odd_prime_v2_pos h3
  have hsumR : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 +
      (1 + 3 ^ n.factorization 3).factorization 2 +
      (1 + 5 ^ n.factorization 5).factorization 2 +
      (1 + 13 ^ n.factorization 13).factorization 2 = 7 := by
    have h3s := Finset.add_sum_erase Q (fun p => (1 + p ^ n.factorization p).factorization 2) h3Q
    dsimp only [R]; omega
  have hfac3_eq1 : n.factorization 3 = 1 := by
    have hfac3_pos : 1 ≤ n.factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h3))
    by_contra hne1
    have hfac3_ge2 : 2 ≤ n.factorization 3 := by omega
    have h3_le := euler_term_le_sq (Finset.mem_of_mem_erase h3) hfac3_ge2
    have h5_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h5)
    have h13_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h13)
    have hsumR_le4 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 4 := by omega
    have hprodR_le : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ 4 / 3 := by
      by_cases h7R : 7 ∈ R
      · have h7_pos : 1 ≤ n.factorization 7 :=
          Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
            (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR_sub h7R)))
        by_cases h7_eq1 : n.factorization 7 = 1
        · have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
            rw [h7_eq1]
            have : (8 : ℕ) = 2 ^ 3 := by decide
            simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 3))
          have hcard_er : (R.erase 7).card ≤ 1 := by
            have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
            have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
            omega
          have hprod_er : ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
              ∏ q ∈ ({11} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
            refine euler_prod_le_of_sdiff (M := 17) hn.2 (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
              (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
            intro p hp
            rw [Finset.mem_sdiff] at hp
            have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
            have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
            have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
            have hpQ : p ∈ Q := Finset.mem_of_mem_erase hpR
            have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
            have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
            have hpP : p ∈ P := hR_sub hpR
            have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
            have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
            simp only [Finset.mem_singleton] at hp
            exact odd_prime_ge_17 hp_pr hp2 hp3 hp5 hp7 hp.2 hp13
          calc
            ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
                = (1 + ((7 : ℚ) ^ 1)⁻¹) * ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
                  rw [← Finset.mul_prod_erase _ _ h7R, h7_eq1]; push_cast; rfl
            _ ≤ (1 + ((7 : ℚ) ^ 1)⁻¹) * ∏ q ∈ ({11} : Finset ℕ), (1 + (q : ℚ)⁻¹) :=
                  mul_le_mul_of_nonneg_left hprod_er (by positivity)
            _ ≤ 4 / 3 := by norm_num
        · have h7_ge2 : 2 ≤ n.factorization 7 := by omega
          have hv7 : 1 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := odd_prime_v2_pos (hR_sub h7R)
          have hcard_er : (R.erase 7).card ≤ 3 := by
            have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
            have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
            omega
          have hprod_er : ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
              ∏ q ∈ ({11, 17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
            refine euler_prod_le_of_sdiff (M := 23) hn.2 (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
              (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
            intro p hp
            rw [Finset.mem_sdiff] at hp
            have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
            have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
            have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
            have hpQ : p ∈ Q := Finset.mem_of_mem_erase hpR
            have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
            have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
            have hpP : p ∈ P := hR_sub hpR
            have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
            have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            exact odd_prime_ge_23 hp_pr hp2 hp3 hp5 hp7 hp.2.1 hp13 hp.2.2.1 hp.2.2.2
          have h7_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR_sub h7R)) h7_ge2
          calc
            ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
                = (1 + ((7 : ℚ) ^ n.factorization 7)⁻¹) *
                    ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
                  rw [← Finset.mul_prod_erase _ _ h7R]; push_cast; rfl
            _ ≤ (1 + ((7 : ℚ) ^ 2)⁻¹) * ∏ q ∈ ({11, 17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) :=
                  mul_le_mul h7_le hprod_er (prod_pos_euler _) (by positivity)
            _ ≤ 4 / 3 := by norm_num
      · have hcardR : R.card ≤ 4 := by
          have := card_le_sum_v2 hR_sub
          omega
        have hprodR : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
            ∏ q ∈ ({11, 17, 19, 23} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
          refine euler_prod_le_of_sdiff (M := 29) hn.2 hR_sub (by simpa using hcardR)
            (by decide) (by decide) (by decide) ?_
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have hp7 : p ≠ 7 := fun h => h7R (h ▸ hp.1)
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
          have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp.1
          have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
          have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
          have hpP : p ∈ P := hR_sub hp.1
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          exact odd_prime_ge_29 hp_pr hp2 hp3 hp5 hp7 hp.2.1 hp13 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        calc
          ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
              ≤ ∏ q ∈ ({11, 17, 19, 23} : Finset ℕ), (1 + (q : ℚ)⁻¹) := hprodR
          _ ≤ 4 / 3 := by norm_num
    have htot : (128 / 65 : ℚ) ≤ (1 + (13 : ℚ)⁻¹) * ((1 + (5 : ℚ)⁻¹) *
        ((1 + ((3 : ℚ) ^ 2)⁻¹) * (4 / 3))) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h13, ← Finset.mul_prod_erase _ _ h5_er,
        ← Finset.mul_prod_erase _ _ h3Q]
      refine mul_le_mul h13_le ?_ (by positivity) (by positivity)
      refine mul_le_mul h5_le ?_ (by positivity) (by positivity)
      exact mul_le_mul h3_le hprodR_le (prod_pos_euler _) (by positivity)
    norm_num at htot
  have hv3_eq2 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [hfac3_eq1]
    have : (4 : ℕ) = 2 ^ 2 := by decide
    simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 2))
  have hsumR_le3 : ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 ≤ 3 := by omega
  -- Uniform bound on the residual product over R when its 2-adic budget is at most 3
  have hprodR_cap : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ 4320 / 3553 := by
    by_cases h7R : 7 ∈ R
    · have h7_pos : 1 ≤ n.factorization 7 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR_sub h7R)))
      by_cases h7_eq1 : n.factorization 7 = 1
      · have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
          rw [h7_eq1]
          have : (8 : ℕ) = 2 ^ 3 := by decide
          simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 3))
        have her_empty : R.erase 7 = ∅ := by
          have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
          have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
          exact Finset.card_eq_zero.mp (by omega)
        rw [← Finset.mul_prod_erase _ _ h7R, her_empty, Finset.prod_empty, mul_one, h7_eq1]
        norm_num
      · have h7_ge2 : 2 ≤ n.factorization 7 := by omega
        have hv7 : 1 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := odd_prime_v2_pos (hR_sub h7R)
        have hcard_er : (R.erase 7).card ≤ 2 := by
          have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
          have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
          omega
        have hprod_er : ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
            ∏ q ∈ ({11, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
          refine euler_prod_le_of_sdiff (M := 19) hn.2 (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
            (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
          have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
          have hpQ : p ∈ Q := Finset.mem_of_mem_erase hpR
          have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
          have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
          have hpP : p ∈ P := hR_sub hpR
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          exact odd_prime_ge_19 hp_pr hp2 hp3 hp5 hp7 hp.2.1 hp13 hp.2.2
        have h7_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR_sub h7R)) h7_ge2
        calc
          ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
              = (1 + ((7 : ℚ) ^ n.factorization 7)⁻¹) *
                  ∏ p ∈ R.erase 7, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
                rw [← Finset.mul_prod_erase _ _ h7R]; push_cast; rfl
          _ ≤ (1 + ((7 : ℚ) ^ 2)⁻¹) * ∏ q ∈ ({11, 17} : Finset ℕ), (1 + (q : ℚ)⁻¹) :=
                mul_le_mul h7_le hprod_er (prod_pos_euler _) (by positivity)
          _ ≤ 4320 / 3553 := by norm_num
    · have hcardR : R.card ≤ 3 := by
        have := card_le_sum_v2 hR_sub
        omega
      have hprodR : ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
          ∏ q ∈ ({11, 17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
        refine euler_prod_le_of_sdiff (M := 23) hn.2 hR_sub (by simpa using hcardR)
          (by decide) (by decide) (by decide) ?_
        intro p hp
        rw [Finset.mem_sdiff] at hp
        have hp7 : p ≠ 7 := fun h => h7R (h ▸ hp.1)
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp.1).1
        have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp.1
        have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
        have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
        have hpP : p ∈ P := hR_sub hp.1
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        exact odd_prime_ge_23 hp_pr hp2 hp3 hp5 hp7 hp.2.1 hp13 hp.2.2.1 hp.2.2.2
      calc
        ∏ p ∈ R, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
            ≤ ∏ q ∈ ({11, 17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) := hprodR
        _ = 4320 / 3553 := by norm_num
  have hfac5_eq1 : n.factorization 5 = 1 := by
    have hfac5_pos : 1 ≤ n.factorization 5 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h5))
    by_contra hne1
    have h5_le := euler_term_le_sq (Finset.mem_of_mem_erase h5) (by omega)
    have h13_le := euler_term_le_one_add_inv hn.2 (Finset.mem_of_mem_erase h13)
    have htot : (128 / 65 : ℚ) ≤ (1 + (13 : ℚ)⁻¹) * ((1 + ((5 : ℚ) ^ 2)⁻¹) *
        ((1 + ((3 : ℚ) ^ 1)⁻¹) * (4320 / 3553))) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h13, ← Finset.mul_prod_erase _ _ h5_er,
        ← Finset.mul_prod_erase _ _ h3Q, hfac3_eq1]
      refine mul_le_mul h13_le ?_ (by positivity) (by positivity)
      refine mul_le_mul h5_le ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hprodR_cap (by positivity)
    norm_num at htot
  have hfac13_eq1 : n.factorization 13 = 1 := by
    have hfac13_pos : 1 ≤ n.factorization 13 :=
      Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h13))
    by_contra hne1
    have h13_le := euler_term_le_sq (Finset.mem_of_mem_erase h13) (by omega)
    have htot : (128 / 65 : ℚ) ≤ (1 + ((13 : ℚ) ^ 2)⁻¹) * ((1 + ((5 : ℚ) ^ 1)⁻¹) *
        ((1 + ((3 : ℚ) ^ 1)⁻¹) * (4320 / 3553))) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h13, ← Finset.mul_prod_erase _ _ h5_er,
        ← Finset.mul_prod_erase _ _ h3Q, hfac3_eq1, hfac5_eq1]
      refine mul_le_mul h13_le ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprodR_cap (by positivity)) (by positivity)
    norm_num at htot
  -- Since n.factorization 13 = 1, 14 = 1 + 13 divides 2 * n, so 7 divides n and 7 ∈ R.
  have h7R : 7 ∈ R := by
    have h14dvd : 14 ∣ 2 * n := by
      rw [← prod_unitary_eq_two_mul hn]
      have h13m : 13 ∈ n.primeFactors := Finset.mem_of_mem_erase h13
      have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h13m
      simpa [hfac13_eq1] using this
    have h7dvd : 7 ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h14dvd
    have h7P : 7 ∈ P := Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, hn.2.ne'⟩⟩
    exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, h7P⟩⟩⟩
  have hfac7_pos : 1 ≤ n.factorization 7 :=
    Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR_sub h7R)))
  have hfac7_eq1 : n.factorization 7 = 1 := by
    by_contra hne1
    have h7_ge2 : 2 ≤ n.factorization 7 := by omega
    have h7_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR_sub h7R)) h7_ge2
    have hv7 : 1 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := odd_prime_v2_pos (hR_sub h7R)
    set R2 := R.erase 7
    have hR2_sub : R2 ⊆ P := fun x hx => hR_sub (Finset.mem_of_mem_erase hx)
    have hsumR2 : ∑ p ∈ R2, (1 + p ^ n.factorization p).factorization 2 ≤ 2 := by
      have h7s := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
      dsimp only [R2]; omega
    have hprodR2_le : ∏ p ∈ R2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ 360 / 323 := by
      by_cases h11R2 : 11 ∈ R2
      · have h11_pos : 1 ≤ n.factorization 11 :=
          Nat.Prime.factorization_pos_of_dvd (by decide) hn.2.ne'
            (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (hR2_sub h11R2)))
        by_cases h11_eq1 : n.factorization 11 = 1
        · have hv11 : (1 + 11 ^ n.factorization 11).factorization 2 = 2 := by
            rw [h11_eq1]
            have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
            rw [show 1 + 11 ^ 1 = 12 by decide, h12, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
            simp
          have her_empty : R2.erase 11 = ∅ := by
            have h1 := card_le_sum_v2 (A := R2.erase 11) (fun x hx => hR2_sub (Finset.mem_of_mem_erase hx))
            have h2 := Finset.add_sum_erase R2 (fun p => (1 + p ^ n.factorization p).factorization 2) h11R2
            exact Finset.card_eq_zero.mp (by omega)
          rw [← Finset.mul_prod_erase _ _ h11R2, her_empty, Finset.prod_empty, mul_one, h11_eq1]
          norm_num
        · have h11_ge2 : 2 ≤ n.factorization 11 := by omega
          have hv11 : 1 ≤ (1 + 11 ^ n.factorization 11).factorization 2 := odd_prime_v2_pos (hR2_sub h11R2)
          have hcard_er : (R2.erase 11).card ≤ 1 := by
            have h1 := card_le_sum_v2 (A := R2.erase 11) (fun x hx => hR2_sub (Finset.mem_of_mem_erase hx))
            have h2 := Finset.add_sum_erase R2 (fun p => (1 + p ^ n.factorization p).factorization 2) h11R2
            omega
          have hprod_er : ∏ p ∈ R2.erase 11, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
              ∏ q ∈ ({17} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
            refine euler_prod_le_of_sdiff (M := 19) hn.2 (fun x hx => hR2_sub (Finset.mem_of_mem_erase hx))
              (by simpa using hcard_er) (by decide) (by decide) (by decide) ?_
            intro p hp
            rw [Finset.mem_sdiff] at hp
            have hp11 : p ≠ 11 := (Finset.mem_erase.mp hp.1).1
            have hpR2 : p ∈ R2 := Finset.mem_of_mem_erase hp.1
            have hp7 : p ≠ 7 := (Finset.mem_erase.mp hpR2).1
            have hpR : p ∈ R := Finset.mem_of_mem_erase hpR2
            have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
            have hpQ : p ∈ Q := Finset.mem_of_mem_erase hpR
            have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
            have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
            have hpP : p ∈ P := hR2_sub hpR2
            have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
            have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
            simp only [Finset.mem_singleton] at hp
            exact odd_prime_ge_19 hp_pr hp2 hp3 hp5 hp7 hp11 hp13 hp.2
          have h11_le := euler_term_le_sq (Finset.mem_of_mem_erase (hR2_sub h11R2)) h11_ge2
          calc
            ∏ p ∈ R2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
                = (1 + ((11 : ℚ) ^ n.factorization 11)⁻¹) *
                    ∏ p ∈ R2.erase 11, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
                  rw [← Finset.mul_prod_erase _ _ h11R2]; push_cast; rfl
            _ ≤ (1 + ((11 : ℚ) ^ 2)⁻¹) * ∏ q ∈ ({17} : Finset ℕ), (1 + (q : ℚ)⁻¹) :=
                  mul_le_mul h11_le hprod_er (prod_pos_euler _) (by positivity)
            _ ≤ 360 / 323 := by norm_num
      · have hcardR2 : R2.card ≤ 2 := by
          have := card_le_sum_v2 hR2_sub
          omega
        have hprodR2 : ∏ p ∈ R2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤
            ∏ q ∈ ({17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) := by
          refine euler_prod_le_of_sdiff (M := 23) hn.2 hR2_sub (by simpa using hcardR2)
            (by decide) (by decide) (by decide) ?_
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have hp11 : p ≠ 11 := fun h => h11R2 (h ▸ hp.1)
          have hp7 : p ≠ 7 := (Finset.mem_erase.mp hp.1).1
          have hpR : p ∈ R := Finset.mem_of_mem_erase hp.1
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpR).1
          have hpQ : p ∈ Q := Finset.mem_of_mem_erase hpR
          have hp5 : p ≠ 5 := (Finset.mem_erase.mp hpQ).1
          have hp13 : p ≠ 13 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpQ)).1
          have hpP : p ∈ P := hR2_sub hp.1
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpP).1
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpP)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          exact odd_prime_ge_23 hp_pr hp2 hp3 hp5 hp7 hp11 hp13 hp.2.1 hp.2.2
        calc
          ∏ p ∈ R2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
              ≤ ∏ q ∈ ({17, 19} : Finset ℕ), (1 + (q : ℚ)⁻¹) := hprodR2
          _ = 360 / 323 := by norm_num
    have htot : (128 / 65 : ℚ) ≤ (1 + ((13 : ℚ) ^ 1)⁻¹) * ((1 + ((5 : ℚ) ^ 1)⁻¹) *
        ((1 + ((3 : ℚ) ^ 1)⁻¹) * ((1 + ((7 : ℚ) ^ 2)⁻¹) * (360 / 323)))) := by
      rw [← heul, ← Finset.mul_prod_erase _ _ h13, ← Finset.mul_prod_erase _ _ h5_er,
        ← Finset.mul_prod_erase _ _ h3Q, ← Finset.mul_prod_erase _ _ h7R,
        hfac13_eq1, hfac5_eq1, hfac3_eq1]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
      exact mul_le_mul h7_le hprodR2_le (prod_pos_euler _) (by positivity)
    norm_num at htot
  have hv7 : (1 + 7 ^ n.factorization 7).factorization 2 = 3 := by
    rw [hfac7_eq1]
    have : (8 : ℕ) = 2 ^ 3 := by decide
    simpa [this] using congrArg (fun f => f 2) (Nat.Prime.factorization_pow Nat.prime_two (k := 3))
  have hR_er_empty : R.erase 7 = ∅ := by
    have h1 := card_le_sum_v2 (A := R.erase 7) (fun x hx => hR_sub (Finset.mem_of_mem_erase hx))
    have h2 := Finset.add_sum_erase R (fun p => (1 + p ^ n.factorization p).factorization 2) h7R
    exact Finset.card_eq_zero.mp (by omega)
  have h2mem := two_mem_primeFactors hn ha1
  have hfac2_eq6 : n.factorization 2 = 6 := by rw [← padicValNat_two_eq_fac, ha]
  have hpf_eq : n.primeFactors = ({2, 13, 5, 3, 7} : Finset ℕ) := by
    have hR_eq : R = {7} := by
      rw [← Finset.insert_erase h7R, hR_er_empty]
      rfl
    have hQ_eq : Q = {3, 7} := by
      rw [← Finset.insert_erase h3Q]
      change insert 3 R = {3, 7}
      rw [hR_eq]
    have hP13_eq : P.erase 13 = {5, 3, 7} := by
      rw [← Finset.insert_erase h5_er]
      change insert 5 Q = {5, 3, 7}
      rw [hQ_eq]
    have hP_eq : P = {13, 5, 3, 7} := by
      rw [← Finset.insert_erase h13, hP13_eq]
    rw [← Finset.insert_erase h2mem]
    change insert 2 P = {2, 13, 5, 3, 7}
    rw [hP_eq]
  rw [← prod_primeFactors_eq_self hn.2, hpf_eq]
  simp [hfac2_eq6, hfac13_eq1, hfac5_eq1, hfac3_eq1, hfac7_eq1]

end WallClassification

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R4.H1 := by
  intro n hn hge4 hle6
  interval_cases ha : padicValNat 2 n
  · exact (no_unitary_v2_eq_4 hn ha).elim
  · exact (no_unitary_v2_eq_5 hn ha).elim
  · exact unitary_v2_eq_6_eq_87360 hn ha
