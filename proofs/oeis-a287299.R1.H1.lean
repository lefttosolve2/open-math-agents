import OMAReductions.R_oeis_a287299_R1

-- Step oeis-a287299.R1.H1: hypothesis H1 of reduction oeis-a287299.R1
-- Credit: @Aafimalek
-- H1 := ∀ n : ℕ, 108 < n → n ≤ 1000 → 0 < a n
-- Certificate proof: every 109 ≤ n ≤ 1000 is u + v with u one of fourteen proper prime
-- powers and v a nonprime squarefree number; a Boolean check over the whole range is
-- evaluated by the kernel and turned into membership in the filter defining a n.

namespace OMA.A287299R1H1Cert

open OMA.S_oeis_a287299

/-- `noSq k v`: no `j * j` with `2 ≤ j ≤ k + 1` divides `v`. -/
def noSq : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, v => (v % ((k + 2) * (k + 2)) != 0) && noSq k v

theorem noSq_spec : ∀ (k v : ℕ), noSq k v = true →
    ∀ j, 2 ≤ j → j ≤ k + 1 → v % (j * j) ≠ 0
  | 0, v, _, j, h2, h1 => by omega
  | k + 1, v, h, j, h2, h1 => by
    simp only [noSq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_or_ge j (k + 2) with hj | hj
    · exact noSq_spec k v h.2 j h2 (by omega)
    · have : j = k + 2 := by omega
      subst this
      exact h.1

/-- `hasDiv k v`: some `d` with `2 ≤ d ≤ k + 1` and `d < v` divides `v`. -/
def hasDiv : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, v => (decide (k + 2 < v) && v % (k + 2) == 0) || hasDiv k v

theorem hasDiv_spec : ∀ (k v : ℕ), hasDiv k v = true →
    ∃ d, 2 ≤ d ∧ d < v ∧ v % d = 0
  | 0, v, h => by simp [hasDiv] at h
  | k + 1, v, h => by
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | h
    · exact ⟨k + 2, by omega, hlt, hmod⟩
    · exact hasDiv_spec k v h

/-- The fourteen proper prime powers used as first summands. -/
def L : List ℕ := [4, 8, 9, 16, 25, 27, 32, 49, 81, 121, 125, 169, 289, 343]

/-- The test for one `n`: some `u` in `L` leaves a nonprime squarefree `n - u`. -/
def good (n : ℕ) : Bool :=
  L.any fun u => decide (u ≤ n) && decide (0 < n - u) && noSq 30 (n - u) &&
    (n - u == 1 || hasDiv 30 (n - u))

set_option maxRecDepth 100000 in
theorem good_all : ∀ n, n ≤ 1000 → 108 < n → good n = true := by
  decide +kernel

theorem properPrimePow_pow (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    IsProperPrimePow (p ^ k) :=
  ⟨hp.isPrimePow.pow (by omega), Nat.Prime.not_prime_pow hk⟩

theorem properPrimePow_of_mem {u : ℕ} (h : u ∈ L) : IsProperPrimePow u := by
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using properPrimePow_pow 2 2 Nat.prime_two le_rfl
  · simpa using properPrimePow_pow 2 3 Nat.prime_two (by norm_num)
  · simpa using properPrimePow_pow 3 2 Nat.prime_three le_rfl
  · simpa using properPrimePow_pow 2 4 Nat.prime_two (by norm_num)
  · simpa using properPrimePow_pow 5 2 Nat.prime_five le_rfl
  · simpa using properPrimePow_pow 3 3 Nat.prime_three (by norm_num)
  · simpa using properPrimePow_pow 2 5 Nat.prime_two (by norm_num)
  · simpa using properPrimePow_pow 7 2 (by norm_num) le_rfl
  · simpa using properPrimePow_pow 3 4 Nat.prime_three (by norm_num)
  · simpa using properPrimePow_pow 11 2 (by norm_num) le_rfl
  · simpa using properPrimePow_pow 5 3 Nat.prime_five (by norm_num)
  · simpa using properPrimePow_pow 13 2 (by norm_num) le_rfl
  · simpa using properPrimePow_pow 17 2 (by norm_num) le_rfl
  · simpa using properPrimePow_pow 7 3 (by norm_num) (by norm_num)

theorem squarefree_of_noSq {v : ℕ} (hv : 0 < v) (hv' : v ≤ 1000) (h : noSq 30 v = true) :
    Squarefree v := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have h2 := hp.two_le
  have hle : p * p ≤ v := Nat.le_of_dvd hv hdvd
  have hp31 : p ≤ 31 := by
    by_contra hc
    have : 32 * 32 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact noSq_spec 30 v h p h2 (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

theorem not_prime_of_check {v : ℕ} (h : (v == 1 || hasDiv 30 v) = true) : ¬ v.Prime := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.not_prime_one
  · obtain ⟨d, hd2, hdv, hmod⟩ := hasDiv_spec 30 v h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd2 hdv

theorem pos_of_good {n : ℕ} (hn : n ≤ 1000) (h : good n = true) : 0 < a n := by
  unfold good at h
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, hcheck⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hun, hv0⟩, hsq⟩, hnp⟩ := hcheck
  unfold a
  rw [Finset.card_pos]
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), properPrimePow_of_mem hu,
    hv0, squarefree_of_noSq hv0 (by omega) hsq, not_prime_of_check hnp⟩⟩

end OMA.A287299R1H1Cert

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := by
  intro n hn hn'
  exact OMA.A287299R1H1Cert.pos_of_good hn' (OMA.A287299R1H1Cert.good_all n hn' hn)
