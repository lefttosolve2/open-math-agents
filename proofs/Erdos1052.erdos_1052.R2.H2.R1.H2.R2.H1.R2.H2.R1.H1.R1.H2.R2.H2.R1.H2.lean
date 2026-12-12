import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H2.R2.H2.R1
-- Credit: @NathanNT
-- H2 := ∀ e a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * 3 ^ e       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →       ∀ r ∈ S, ¬ 3 ∣ r + 1 →         (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ (S.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card + e

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  classical
  intro e a S b u ha _ _ sub hp bal r hr _
  -- Count the odd prime factors with multiplicity.
  let L (n : ℕ) := n.primeFactorsList.filter (fun p => p != 2)
  let c (n : ℕ) := (L n).length
  have cmul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : c (a * b) = c a + c b := by
    have h := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p != 2)).length_eq
    simpa only [List.filter_append, List.length_append] using h
  have cprod (U : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ U, f x ≠ 0) :
      c (∏ x ∈ U, f x) = ∑ x ∈ U, c (f x) := by
    induction U using Finset.induction_on with
    | empty => simp [c, L]
    | @insert x U hx ih =>
      have hU : ∀ y ∈ U, f y ≠ 0 := fun y hy => h y (Finset.mem_insert_of_mem hy)
      rw [Finset.prod_insert hx, Finset.sum_insert hx,
        cmul _ _ (h x (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hU), ih hU]
  have bpos : 0 < b := by unfold b; positivity
  have two : 2 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) _, bpos.ne'⟩
  have u0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  -- The factor contributed by two is odd and strictly greater than one.
  -- At least one odd prime on the right is therefore unavailable to S.
  have reserve : 1 ≤ c u := by
    have ha' := Nat.prime_two.factorization_pos_of_dvd bpos.ne' (Nat.dvd_of_mem_primeFactors two)
    have h2 : 2 ∣ 2 ^ b.factorization 2 := dvd_pow_self 2 ha'.ne'
    obtain ⟨p, pp, hd⟩ := Nat.exists_prime_and_dvd
      (show 1 + 2 ^ b.factorization 2 ≠ 1 by
        have : 0 < 2 ^ b.factorization 2 := by positivity
        omega)
    have hne : p ≠ 2 := by rintro rfl; omega
    have du : p ∣ u := hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) two)
    have hm : p ∈ L u := List.mem_filter.mpr
      ⟨(Nat.mem_primeFactorsList u0).mpr ⟨pp, du⟩, by simpa using hne⟩
    exact List.length_pos_of_mem hm
  have hne (p : ℕ) (h : p ∈ S) : p ≠ 0 := (hp p h).1.ne_zero
  have cb : c (2 * b) ≤ e := by
    rw [cmul _ _ (by decide) bpos.ne']
    unfold b
    rw [cmul _ _ (by positivity) (by positivity)]
    simp [c, L, Nat.prime_two.primeFactorsList_pow, Nat.prime_three.primeFactorsList_pow]
  have budget : 1 + (∑ p ∈ S, c (1 + p)) ≤ e + S.card := by
    have h := congrArg c bal
    rw [cmul _ _ u0 (by positivity), cprod S (fun p => 1 + p) (by intros; omega),
      cmul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hne), cprod S (fun p => p) hne] at h
    have total : (∑ p ∈ S, c p) ≤ S.card := by
      calc
        _ ≤ ∑ _p ∈ S, (1 : ℕ) := by
          refine Finset.sum_le_sum fun p h => ?_
          unfold c L
          exact (List.length_filter_le _ _).trans (by simp [Nat.primeFactorsList_prime (hp p h).1])
        _ = S.card := by simp
    omega
  -- Every successor that is not a power of two costs at least one.
  let term (p : ℕ) := p + 1 = 2 ^ (p + 1).factorization 2
  have cost (p : ℕ) : 1 ≤ c (1 + p) + (if term p then 1 else 0) := by
    by_cases h : term p
    · simp [h]
    have hn : c (1 + p) ≠ 0 := by
      intro hz
      have pow : ∃ k : ℕ, 1 + p = 2 ^ k := by
        refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
        intro d hd' hdv
        by_contra he
        have hm : d ∈ L (1 + p) := List.mem_filter.mpr
          ⟨(Nat.mem_primeFactorsList (by omega)).mpr ⟨hd', hdv⟩, by simpa using he⟩
        exact (List.length_pos_of_mem hm).ne' hz
      obtain ⟨k, hk⟩ := pow
      apply h
      unfold term
      rw [add_comm, hk, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    omega
  have rest : (S.erase r).card ≤ (∑ p ∈ S.erase r, c (1 + p)) + (S.filter term).card := by
    have z := Finset.sum_le_sum (s := S.erase r) (fun p _ => cost p)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at z
    have hsub := Finset.card_le_card (Finset.filter_subset_filter term (Finset.erase_subset r S))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at z
    exact z.trans (Nat.add_le_add_left hsub _)
  have hit : S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1) ⊆ (L (1+r)).toFinset := by
    intro p h
    obtain ⟨hm, _, _, hd⟩ := Finset.mem_filter.mp h
    have gt := (Finset.mem_Icc.mp (sub hm)).1
    rw [add_comm] at hd
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(Nat.mem_primeFactorsList (by omega)).mpr ⟨(hp p hm).1, hd⟩, by simp; omega⟩)
  have hc : (S.filter (fun p => ¬ 3 ∣ p + 1 ∧ p < r ∧ p ∣ r + 1)).card ≤ c (1 + r) :=
    (Finset.card_le_card hit).trans (List.toFinset_card_le _)
  rw [← Finset.sum_erase_add _ _ hr] at budget
  rw [Finset.card_erase_of_mem hr] at rest
  change _ ≤ (S.filter term).card + e
  omega
