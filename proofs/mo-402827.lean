import OMAStatements.S_mo_402827

namespace OMA.S_mo_402827

lemma cap_gt (s : ℕ) : s < cap s := by
  unfold cap; exact Nat.lt_pow_succ_log_self (by norm_num) s

lemma prime_of (B : ℕ) (p : P B) : Nat.Prime (p : ℕ) := by
  have := p.2; simp [primes] at this; exact this.2

lemma value_pos {B : ℕ} (a : P B → ℕ) : 0 < value a := by
  unfold value
  exact Finset.prod_pos (fun p _ => pow_pos (prime_of B p).pos _)

lemma search_gt (s B : ℕ) : ∀ x ∈ search s B, s < x := by
  intro x hx
  simp only [search, Finset.mem_insert, Finset.mem_filter] at hx
  rcases hx with h | h
  · subst h; exact cap_gt s
  · exact h.2

lemma cap_value (s B : ℕ) (hB : 2 ≤ B) : ∃ a : P B → ℕ, value a = cap s := by
  classical
  have h2 : (2 : ℕ) ∈ primes B := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩
  refine ⟨fun p => if (p : ℕ) = 2 then Nat.log 2 s + 1 else 0, ?_⟩
  unfold value cap
  rw [Finset.prod_eq_single (⟨2, h2⟩ : P B)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 2 := fun h => hb (Subtype.ext h)
    simp [this]
  · simp

theorem solve_all : ∀ s B, 2 ≤ B →
    s < next s B ∧
    (∃ a : P B → ℕ, value a = next s B) ∧
    (∀ a : P B → ℕ, s < value a → next s B ≤ value a) ∧
    Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) ∧
    (candidates s B).card ≤ ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
  intro s B hB
  have hmem : next s B ∈ search s B := Finset.min'_mem _ _
  have hcard : Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
    simp [Box, Fintype.card_pi]
  refine ⟨search_gt s B _ hmem, ?_, ?_, hcard, ?_⟩
  · simp only [search, Finset.mem_insert, Finset.mem_filter, candidates, Finset.mem_image] at hmem
    rcases hmem with h | ⟨⟨a, _, ha⟩, _⟩
    · rw [h]; exact cap_value s B hB
    · exact ⟨_, ha⟩
  · intro a ha
    by_cases hc : cap s ≤ value a
    · exact le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) hc
    · push Not at hc
      have hbound : ∀ p : P B, a p < Nat.log (p : ℕ) (cap s) + 1 := by
        intro p
        have hd : (p : ℕ) ^ a p ∣ value a :=
          Finset.dvd_prod_of_mem (fun q : P B => (q : ℕ) ^ a q) (Finset.mem_univ p)
        have hle := Nat.le_of_dvd (value_pos a) hd
        have := Nat.le_log_of_pow_le (prime_of B p).one_lt (le_trans hle hc.le)
        omega
      apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨?_, ha⟩
      simp only [candidates, Finset.mem_image]
      exact ⟨fun p => ⟨a p, hbound p⟩, Finset.mem_univ _, rfl⟩
  · rw [← hcard]
    exact le_trans Finset.card_image_le (by simp)

end OMA.S_mo_402827

theorem OMA.solution : type_of% @OMA.S_mo_402827.main := OMA.S_mo_402827.solve_all
