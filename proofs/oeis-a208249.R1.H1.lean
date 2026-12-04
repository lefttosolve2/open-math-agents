import OMAReductions.R_oeis_a208249_R1

/-!
# The finite range of OEIS A208249

Eleven prime witnesses cover all windows for 9 ≤ n ≤ 3000. For each neighbor of a witness,
its listed divisors extend a contiguous interval of subset sums until it reaches that neighbor.
The insertion argument uses Mathlib's finite subset-sum lemmas. The original numerical table
is due to Zhi-Wei Sun (https://oeis.org/A208249).
-/

namespace A208249.PracticalCertificate

private def checkFrom (n : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | _, total, [] => decide (n ≤ total)
  | seen, total, d :: rest =>
    decide (0 < d ∧ d ∉ seen ∧ d ∣ n ∧ d ≤ total + 1) &&
      checkFrom n (d :: seen) (total + d) rest

/-- Check the divisors in the order in which they extend the covered interval. -/
def valid (n : ℕ) (ds : List ℕ) : Bool :=
  decide (0 < n) && checkFrom n [] 0 ds

private def Covers (seen : Finset ℕ) (total : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ total → m ∈ seen.subsetSum

private theorem extend {seen : Finset ℕ} {total d : ℕ} (hcov : Covers seen total)
    (hfresh : d ∉ seen) (hgap : d ≤ total + 1) : Covers (insert d seen) (total + d) := by
  intro m hm
  by_cases hold : m ≤ total
  · exact Finset.subsetSum_mono (Finset.subset_insert d seen) (hcov m hold)
  · apply Finset.vadd_finset_subsetSum_subset_subsetSum_insert hfresh
    refine Finset.mem_vadd_finset.mpr ⟨m - d, hcov _ (by omega), ?_⟩
    change d + (m - d) = m
    omega

private theorem soundFrom {n : ℕ} (hn : 0 < n) (ds : List ℕ) {seen : List ℕ} {total : ℕ}
    (hcheck : checkFrom n seen total ds = true) (hsub : seen.toFinset ⊆ n.divisors)
    (hcov : Covers seen.toFinset total) : Covers n.divisors n := by
  induction ds generalizing seen total with
  | nil =>
    have htotal : n ≤ total := by simpa only [checkFrom, decide_eq_true_eq] using hcheck
    exact fun m hm => Finset.subsetSum_mono hsub (hcov m (hm.trans htotal))
  | cons d ds ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨_, hfresh, hdvd, hgap⟩, hrest⟩ := hcheck
    have hd : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
    apply ih hrest
    · simpa only [List.toFinset_cons] using Finset.insert_subset hd hsub
    · rw [List.toFinset_cons]
      exact extend hcov (by simpa using hfresh) hgap

/-- A verified table supplies distinct divisors for every target through `n`.
For example, `ofTable 6 [1, 2, 3] (by decide)` uses a table summing to exactly six. -/
theorem ofTable (n : ℕ) (ds : List ℕ) (h : valid n ds = true) :
    0 < n ∧ ∀ m : ℕ, m ≤ n → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = m := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hcheck⟩ := h
  have hzero : Covers ([] : List ℕ).toFinset 0 := by
    intro m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact Finset.zero_mem_subsetSum
  have hcov := soundFrom hn ds hcheck (by simp) hzero
  exact ⟨hn, fun m hm => Finset.mem_subsetSum_iff.mp (hcov m hm)⟩

end A208249.PracticalCertificate

namespace A208249Finite

/-- Each entry covers the integers below it, starting at the preceding lower endpoint. -/
def WindowCover : List ℕ → ℕ → ℕ → Prop
  | [], lo, hi => hi < lo
  | p :: tail, lo, hi => p < 2 * lo ∧ WindowCover tail p hi

lemma prime_window_of_cover (ps : List ℕ) (lo hi : ℕ) (hc : WindowCover ps lo hi) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi → ∃ p ∈ ps, n < p ∧ p < 2 * n := by
  induction ps generalizing lo with
  | nil =>
    intro n hl hu
    change hi < lo at hc
    omega
  | cons p tail ih =>
    intro n hl hu
    change p < 2 * lo ∧ WindowCover tail p hi at hc
    obtain ⟨hp, ht⟩ := hc
    by_cases hn : n < p
    · exact ⟨p, by simp, hn, by omega⟩
    · obtain ⟨q, hq, hlow, hhigh⟩ := ih p ht n (by omega) hu
      exact ⟨q, List.mem_cons_of_mem _ hq, hlow, hhigh⟩

open OMA.S_oeis_a208249

abbrev Good (p : ℕ) : Prop := Nat.Prime p ∧ IsPractical (p - 1) ∧ IsPractical (p + 1)

lemma certify_prime (p : ℕ) (lower upper : List ℕ) (prime : Nat.Prime p)
    (hm : A208249.PracticalCertificate.valid (p - 1) lower = true)
    (hp : A208249.PracticalCertificate.valid (p + 1) upper = true) : Good p :=
  ⟨prime, A208249.PracticalCertificate.ofTable (p - 1) lower hm,
    A208249.PracticalCertificate.ofTable (p + 1) upper hp⟩

def witnesses : List ℕ := [17, 31, 41, 79, 127, 199, 379, 727, 1409, 2753, 5237]

lemma window_certificate (n : ℕ) (hl : 8 < n) (hu : n ≤ 3000) :
    ∃ p ∈ witnesses, n < p ∧ p < 2 * n := by
  have hc : WindowCover witnesses 9 3000 := by norm_num [witnesses, WindowCover]
  exact prime_window_of_cover witnesses 9 3000 hc n (by omega) hu

lemma arithmetic_certificates (p : ℕ) (h : p ∈ witnesses) : Good p := by
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certify_prime 17
      [1, 2, 4, 8, 16]
      [1, 2, 3, 6, 9]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 31
      [1, 2, 3, 6, 10, 15]
      [1, 2, 4, 8, 16, 32]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 41
      [1, 2, 4, 8, 10, 20]
      [1, 2, 3, 7, 14, 21]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 79
      [1, 2, 3, 6, 13, 26, 39]
      [1, 2, 4, 8, 16, 20, 40]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 127
      [1, 2, 3, 7, 14, 21, 42, 63]
      [1, 2, 4, 8, 16, 32, 64, 128]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 199
      [1, 2, 3, 6, 11, 22, 33, 66, 99]
      [1, 2, 4, 8, 10, 25, 50, 100]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 379
      [1, 2, 3, 7, 14, 27, 54, 63, 126, 189]
      [1, 2, 4, 5, 10, 20, 38, 76, 95, 190]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 727
      [1, 2, 3, 6, 11, 22, 33, 66, 121, 242, 363]
      [1, 2, 4, 8, 14, 28, 56, 104, 182, 364]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 1409
      [1, 2, 4, 8, 16, 32, 64, 128, 176, 352, 704]
      [1, 2, 3, 6, 10, 15, 30, 47, 94, 141, 282, 470, 705]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 2753
      [1, 2, 4, 8, 16, 32, 64, 86, 172, 344, 688, 1376]
      [1, 2, 3, 6, 9, 18, 34, 54, 102, 162, 306, 459, 918, 1377]
      (by norm_num) (by decide) (by decide)
  · exact certify_prime 5237
      [1, 2, 4, 7, 14, 28, 44, 77, 154, 308, 476, 748, 1309, 2618]
      [1, 2, 3, 6, 9, 18, 27, 54, 97, 194, 291, 582, 873, 1746, 2619]
      (by norm_num) (by decide) (by decide)

end A208249Finite

theorem OMA.solution : OMA.R_oeis_a208249_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hlow, hhigh⟩ := A208249Finite.window_certificate n hl hu
  exact ⟨p, hlow, hhigh, A208249Finite.arithmetic_certificates p hp⟩
