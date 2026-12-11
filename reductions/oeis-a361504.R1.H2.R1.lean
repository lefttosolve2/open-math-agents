import OMAReductions.R_oeis_a361504_R1

-- Reduction oeis-a361504.R1.H2.R1 of step oeis-a361504.R1.H2
-- Credit: @survexman

/-!
# EKG-style reduction of surjectivity of A359804

At step `n ≥ 3` the selected prime is `leastNonDivPrime (a(n-2) * a(n-1))` and `a(n)` is the least unused
positive multiple of it. Proved here: if a prime `q` is selected for infinitely many `n`, then every positive
multiple `m` of `q` occurs (while `m` is unused, each such step picks a new value `< m`; pigeonhole).
Hence surjectivity follows from: every prime is selected infinitely often, split by induction on primes into
`H1` (the base `q = 2`) and `H2` (the step for odd `q`).
-/

namespace OMA.R_oeis_a361504_R1_H2_R1

open OMA.S_oeis_a361504

private theorem terms_len (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem terms_rev_succ (k : ℕ) :
    (terms (k+1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

private theorem terms_stab (k d i : ℕ) (hi : i < k + 2) :
    (terms (k+d)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, terms_rev_succ, List.getD_append _ _ _ _ (by simp [terms_len]; omega), ih]

private theorem A_eq (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k + 2) :
    A359804 n = (terms k).reverse.getD (n - 1) 0 := by
  unfold A359804
  rw [if_neg (by omega)]
  rcases le_total n k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [terms_stab n d (n-1) (by omega)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [terms_stab k d (k + d - 1) (by omega)]

private theorem mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 2 ∧ A359804 j = m := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_reverse, terms_len] at hi
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [A_eq (i+1) k (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [terms_len]; omega : i < (terms k).reverse.length)]
  · rintro ⟨j, hj1, hj2, rfl⟩
    refine ⟨j-1, by simp [terms_len]; omega, ?_⟩
    rw [A_eq j k hj1 hj2]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [terms_len]; omega : j - 1 < (terms k).reverse.length)]

private theorem getD_terms (k i : ℕ) (hi : i < k + 2) : (terms k).getD i 0 = A359804 (k + 2 - i) := by
  rw [A_eq (k+2-i) k (by omega) (by omega)]
  have h1 : i < (terms k).length := by simp [terms_len]; omega
  have h2 : k + 2 - i - 1 < (terms k).reverse.length := by simp [terms_len]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, List.getElem_reverse]
  simp [terms_len]
  congr 1
  omega

/-- The recursion of A359804 for `n ≥ 3`. -/
private theorem A_rec (n : ℕ) (hn : 3 ≤ n) :
    A359804 n = sInf {m : ℕ | 0 < m ∧
      leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) ∣ m ∧
      ∀ j, 1 ≤ j → j < n → A359804 j ≠ m} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h0 := getD_terms (k+1) 0 (by omega)
  rw [show k + 1 + 2 - 0 = k + 3 by omega] at h0
  rw [← h0]
  simp only [terms, List.getD_cons_zero]
  unfold next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  rw [getD_terms k 1 (by omega), getD_terms k 0 (by omega), mem_terms]
  rw [show k + 2 - 1 = k + 3 - 2 by omega, show k + 2 - 0 = k + 3 - 1 by omega]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun j hj1 hj2 he => h3 ⟨j, hj1, by omega, he⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ⟨j, hj1, hj2, he⟩ => h3 j hj1 (by omega) he⟩

private theorem appears (q : ℕ)
    (hq : ∀ K, ∃ n, K ≤ n ∧ 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = q)
    (m : ℕ) (hm : 0 < m) (hqm : q ∣ m) : ∃ k, 1 ≤ k ∧ A359804 k = m := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  set S : Set ℕ := {n | 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = q} with hS
  have hinf : S.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, h3, hsel⟩ := hq (B+1)
    have := hB ⟨h3, hsel⟩
    omega
  have key : ∀ n ∈ S, A359804 n < m ∧ 0 < A359804 n ∧
      ∀ j, 1 ≤ j → j < n → A359804 j ≠ A359804 n := by
    rintro n ⟨h3, hsel⟩
    have hmem : m ∈ {x : ℕ | 0 < x ∧
        leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) ∣ x ∧
        ∀ j, 1 ≤ j → j < n → A359804 j ≠ x} :=
      ⟨hm, hsel ▸ hqm, fun j hj1 _ => hne j hj1⟩
    have hin := Nat.sInf_mem ⟨m, hmem⟩
    have hle := Nat.sInf_le hmem
    rw [← A_rec n h3] at hin hle
    refine ⟨lt_of_le_of_ne hle (hne n (by omega)), hin.1, hin.2.2⟩
  have hinj : Set.InjOn A359804 S := by
    intro n1 h1 n2 h2 he
    rcases lt_trichotomy n1 n2 with h | h | h
    · exact absurd he ((key n2 h2).2.2 n1 (by have := h1.1; omega) h)
    · exact h
    · exact absurd he.symm ((key n1 h1).2.2 n2 (by have := h2.1; omega) h)
  have hmaps : Set.MapsTo A359804 S (Set.Iio m) := fun n hn => (key n hn).1
  exact hinf (Set.Finite.of_injOn hmaps hinj (Set.finite_Iio m))

/-- The prime 2 is selected infinitely often: two consecutive odd terms occur infinitely often. -/
def H1 : Prop :=
  ∀ K, ∃ n, K ≤ n ∧ 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = 2

/-- Induction step: if every prime below an odd prime q is selected infinitely often, so is q
(i.e. infinitely often two consecutive terms have product divisible by all primes below q but not by q). -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 →
    (∀ r : ℕ, r.Prime → r < q →
      ∀ K, ∃ n, K ≤ n ∧ 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = r) →
    ∀ K, ∃ n, K ≤ n ∧ 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = q

theorem main : H1 → H2 → OMA.R_oeis_a361504_R1.H2 := by
  intro h1 h2
  have allp : ∀ q : ℕ, q.Prime →
      ∀ K, ∃ n, K ≤ n ∧ 3 ≤ n ∧ leastNonDivPrime (A359804 (n-2) * A359804 (n-1)) = q := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      by_cases h : q = 2
      · subst h; exact h1
      · exact h2 q hq h (fun r hr hrq => ih r hrq hr)
  intro m hm
  by_cases h1m : m = 1
  · subst h1m
    refine ⟨1, le_rfl, ?_⟩
    rw [A_eq 1 0 le_rfl (by omega)]
    rfl
  · have hmf : (Nat.minFac m).Prime := Nat.minFac_prime h1m
    exact appears _ (allp _ hmf) m (by omega) (Nat.minFac_dvd m)

end OMA.R_oeis_a361504_R1_H2_R1
