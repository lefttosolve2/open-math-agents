import OMAStatements.S_oeis_a282059

/-! The claims of the comment of OEIS A282059. Write p = 10k + 1 + j with j < 29. For k ≥ 1 every prime in the
interval exceeds 10, so it is odd and prime to 3 and 5; these candidates depend only on k mod 3 and there are
exactly 8 of them (checked by `decide` for each residue). Hence at most 8 primes; if there are 8, all 8
candidates are prime, so none is divisible by 7, and the candidates modulo 7 depend only on k mod 21: a check of
the 21 residues leaves r = 1 and r = 17. -/

namespace OMA.P_oeis_a282059

open OMA.S_oeis_a282059

/-- The candidates: odd and prime to 3 and 5. -/
def Q (p : ℕ) : Prop := p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0

instance : DecidablePred Q := fun p => by unfold Q; infer_instance

/-- The candidate condition on p = 10k + 1 + j, in terms of r = k mod 3. -/
def Qj (r j : ℕ) : Prop := (1 + j) % 2 = 1 ∧ (r + 1 + j) % 3 ≠ 0 ∧ (1 + j) % 5 ≠ 0

instance (r : ℕ) : DecidablePred (Qj r) := fun j => by unfold Qj; infer_instance

lemma emb_inj (k : ℕ) : Function.Injective (fun j : ℕ => 10 * k + 1 + j) := by
  intro x y h; simp only at h; omega

lemma cand_eq (k : ℕ) : (Finset.Ioo (10 * k) (10 * k + 30)).filter Q =
    ((Finset.range 29).filter (Qj (k % 3))).map ⟨fun j => 10 * k + 1 + j, emb_inj k⟩ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
    Function.Embedding.coeFn_mk, Q, Qj]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨p - (10 * k + 1), ⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨j, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩

lemma cand_card (k : ℕ) : ((Finset.Ioo (10 * k) (10 * k + 30)).filter Q).card = 8 := by
  rw [cand_eq, Finset.card_map]
  have h : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 3) <;> decide

lemma prime_sub (k : ℕ) (hk : 1 ≤ k) :
    (Finset.Ioo (10 * k) (10 * k + 30)).filter Nat.Prime ⊆ (Finset.Ioo (10 * k) (10 * k + 30)).filter Q := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioo, Q] at hp ⊢
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
  · by_contra h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hpr 2 (by omega) with h | h <;> omega
  · intro h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hpr 3 (by omega) with h | h <;> omega
  · intro h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hpr 5 (by omega) with h | h <;> omega

lemma le8 (k : ℕ) (hk : 1 ≤ k) : primesBetween k ≤ 8 := by
  unfold primesBetween
  rw [← cand_card k]
  exact Finset.card_le_card (prime_sub k hk)

/-- For r ∉ {1, 17} some candidate is divisible by 7 (10 ≡ 3 mod 7). -/
lemma seven : ∀ r < 21, r ≠ 1 → r ≠ 17 → ∃ j < 29, Qj (r % 3) j ∧ (3 * r + 1 + j) % 7 = 0 := by
  decide

lemma mod21 (k : ℕ) (hk : 1 ≤ k) (h8 : primesBetween k = 8) : k % 21 = 1 ∨ k % 21 = 17 := by
  unfold primesBetween at h8
  have heq : (Finset.Ioo (10 * k) (10 * k + 30)).filter Nat.Prime =
      (Finset.Ioo (10 * k) (10 * k + 30)).filter Q :=
    Finset.eq_of_subset_of_card_le (prime_sub k hk) (by rw [cand_card, h8])
  by_contra hne
  push_neg at hne
  obtain ⟨j, hj, hq, h7⟩ := seven (k % 21) (Nat.mod_lt _ (by norm_num)) hne.1 hne.2
  have hr : k % 21 % 3 = k % 3 := by omega
  rw [hr] at hq
  have hmem : 10 * k + 1 + j ∈ (Finset.Ioo (10 * k) (10 * k + 30)).filter Q := by
    rw [cand_eq]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hq⟩, rfl⟩
  rw [← heq, Finset.mem_filter] at hmem
  have hd : 7 ∣ 10 * k + 1 + j := by omega
  rcases Nat.Prime.eq_one_or_self_of_dvd hmem.2 7 hd with h | h <;> omega

theorem main_proof :
    (∀ k : ℕ, 1 ≤ k → primesBetween k ≤ 8) ∧
    (∀ k : ℕ, 1 ≤ k → primesBetween k = 8 → k % 21 = 1 ∨ k % 21 = 17) :=
  ⟨le8, mod21⟩

end OMA.P_oeis_a282059

theorem OMA.solution : type_of% @OMA.S_oeis_a282059.main :=
  OMA.P_oeis_a282059.main_proof
