import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ (S : Finset ℕ) (q e k : ℕ), q.Prime →     (∀ p ∈ S, p.Prime) →     (∏ p ∈ S, (1 + p)) ∣ 2 ^ k * q ^ e * ∏ p ∈ S, p →     ∀ r ∈ S, (r + 1).primeFactors.card ≤       (S.filter (fun p => ∃ m : ℕ, p + 1 = 2 ^ m)).card + e + 2  -- Bound the terminal primes whose successors are powers of two.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S q e k hq hp hd r hr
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
  have cq : c (q ^ e) ≤ e := by
    unfold c L
    rw [hq.primeFactorsList_pow]
    exact (List.length_filter_le _ _).trans (by simp)
  have ctwo : c (2 ^ k) = 0 := by
    simp [c, L, Nat.prime_two.primeFactorsList_pow]
  have hne (p : ℕ) (h : p ∈ S) : p ≠ 0 := (hp p h).ne_zero
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hq0 := pow_ne_zero e hq.ne_zero
  have h20 := pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)
  have budget : (∑ p ∈ S, c (1 + p)) ≤ e + S.card := by
    have h := ((Nat.primeFactorsList_sublist_of_dvd hd
      (mul_ne_zero (mul_ne_zero h20 hq0) hP)).filter (fun p => p != 2)).length_le
    change c (∏ p ∈ S, (1 + p)) ≤ c (2 ^ k * q ^ e * ∏ p ∈ S, p) at h
    rw [cprod S (fun p => 1 + p) (by intros; omega),
      cmul _ _ (mul_ne_zero h20 hq0) hP, cmul _ _ h20 hq0, ctwo, zero_add,
      cprod S (fun p => p) hne] at h
    refine h.trans (Nat.add_le_add cq ?_)
    calc
      _ ≤ ∑ _p ∈ S, (1 : ℕ) := by
        refine Finset.sum_le_sum fun p h => ?_
        unfold c L
        exact (List.length_filter_le _ _).trans (by simp [Nat.primeFactorsList_prime (hp p h)])
      _ = S.card := by simp
  -- Every successor that is not a power of two costs at least one.
  let term (p : ℕ) := ∃ m : ℕ, p + 1 = 2 ^ m
  have cost (p : ℕ) : 1 ≤ c (1 + p) + (if term p then 1 else 0) := by
    by_cases h : term p
    · simp [h]
    have hn : c (1 + p) ≠ 0 := by
      intro hz
      apply h
      unfold term
      rw [add_comm]
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro d hd' hdv
      by_contra he
      have hm : d ∈ L (1 + p) := List.mem_filter.mpr
        ⟨(Nat.mem_primeFactorsList (by omega)).mpr ⟨hd', hdv⟩, by simpa using he⟩
      have := List.length_pos_of_mem hm
      exact this.ne' hz
    omega
  have rest : (S.erase r).card ≤ (∑ p ∈ S.erase r, c (1 + p)) + (S.filter term).card := by
    have z := Finset.sum_le_sum (s := S.erase r) (fun p _ => cost p)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at z
    have hsub := Finset.card_le_card (Finset.filter_subset_filter term (Finset.erase_subset r S))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at z
    exact z.trans (Nat.add_le_add_left hsub _)
  have sup : (r + 1).primeFactors ⊆ insert 2 (L (1 + r)).toFinset := by
    intro p h
    rw [add_comm] at h
    by_cases he : p = 2
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h, by simpa using he⟩))
  have small : (r + 1).primeFactors.card ≤ c (1 + r) + 1 :=
    (Finset.card_le_card sup).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (List.toFinset_card_le _) _))
  rw [← Finset.sum_erase_add _ _ hr] at budget
  rw [Finset.card_erase_of_mem hr] at rest
  change _ ≤ (S.filter term).card + e + 2
  omega
