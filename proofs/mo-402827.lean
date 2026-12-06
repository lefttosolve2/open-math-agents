import OMAStatements.S_mo_402827
import Mathlib

open OMA.S_mo_402827

theorem OMA.solution : type_of% @OMA.S_mo_402827.main := by
  intro s B hB
  have hcap : s < cap s := Nat.lt_pow_succ_log_self (by norm_num) s
  have h2 : 2 ∈ primes B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hpr : ∀ p : P B, Nat.Prime (p : ℕ) := fun p => (Finset.mem_filter.mp p.2).2
  have hmem : next s B ∈ search s B := Finset.min'_mem _ _
  have hcard : Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
    simp [Box, Fintype.card_pi]
  refine ⟨?_, ?_, fun a ha => ?_, hcard, ?_⟩
  · rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; exact hcap
    · exact (Finset.mem_filter.mp h).2
  · rcases Finset.mem_insert.mp hmem with h | h
    · refine ⟨fun p => if (p : ℕ) = 2 then Nat.log 2 s + 1 else 0, ?_⟩
      rw [h, value, Finset.prod_eq_single (⟨2, h2⟩ : P B)]
      · simp [cap]
      · intro p _ hp
        have : (p : ℕ) ≠ 2 := fun e => hp (Subtype.ext e)
        simp [this]
      · simp
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact ⟨_, hb⟩
  · by_cases hc : cap s ≤ value a
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans hc
    · replace hc := not_le.mp hc
      have hpos : 0 < value a := Finset.prod_pos fun p _ => pow_pos (hpr p).pos _
      have hb : ∀ p : P B, a p < Nat.log (p : ℕ) (cap s) + 1 := fun p =>
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le (hpr p).one_lt
          ((Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ (Finset.mem_univ p))).trans hc.le))
      apply Finset.min'_le
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ha⟩)
      exact Finset.mem_image.mpr ⟨fun p => ⟨a p, hb p⟩, Finset.mem_univ _, rfl⟩
  · rw [← hcard, ← Finset.card_univ]
    exact Finset.card_image_le
