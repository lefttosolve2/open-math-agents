import OMAReductions.R_Erdos1146_erdos_1146_R1
import Mathlib

open scoped Classical Pointwise in
theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1.H1 := by
  intro h B b hb0 hb1
  have hpos : 0 < schnirelmannDensity B := hb0
  have hlt : schnirelmannDensity B < 1 := hb1
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
  have hB1 : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      p * n ≤ q * ((Finset.Ioc 0 n).filter fun x => x ∈ B).card := by
    refine ⟨1, q + 1, one_pos, Nat.succ_pos _, fun n hn => ?_⟩
    have h1 : schnirelmannDensity B ≤
        (((Finset.Ioc 0 n).filter fun x => x ∈ B).card : ℝ) / n :=
      schnirelmannDensity_le_div (by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (1 : ℝ) / ((q : ℝ) + 1) <
        (((Finset.Ioc 0 n).filter fun x => x ∈ B).card : ℝ) / n := lt_of_lt_of_le hq h1
    rw [div_lt_div_iff₀ (by positivity) hn'] at h2
    have h3 : ((1 * n : ℕ) : ℝ) ≤
        ((q + 1 : ℕ) : ℝ) * (((Finset.Ioc 0 n).filter fun x => x ∈ B).card : ℝ) := by
      push_cast; linarith
    exact_mod_cast h3
  have hB2 : ∃ m : ℕ, 1 ≤ m ∧ m ∉ B := by
    by_contra hcon
    push_neg at hcon
    have h1 : schnirelmannDensity B = 1 :=
      schnirelmannDensity_eq_one_iff.mpr
        (fun x hx => hcon x (Nat.one_le_iff_ne_zero.mpr hx))
    linarith
  obtain ⟨r, s, hs, ⟨N, hN, hlt2⟩, hall⟩ := h B hB1 hB2
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb_le : schnirelmannDensity B ≤
      (((Finset.Ioc 0 N).filter fun x => x ∈ B).card : ℝ) / N :=
    schnirelmannDensity_le_div (by omega)
  have hrs : (((Finset.Ioc 0 N).filter fun x => x ∈ B).card : ℝ) / N < (r : ℝ) / s := by
    rw [div_lt_div_iff₀ hN' hs']
    have h5 : ((s * ((Finset.Ioc 0 N).filter fun x => x ∈ B).card : ℕ) : ℝ) < ((r * N : ℕ) : ℝ) := by
      exact_mod_cast hlt2
    push_cast at h5
    linarith
  have hge : (r : ℝ) / s ≤ schnirelmannDensity
      (({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})) := by
    rw [le_schnirelmannDensity_iff]
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hs' hn']
    have h3 := hall n hn
    have h4 : ((Finset.Ioc 0 n).filter fun x =>
          x ∈ B ∨ ∃ a b : ℕ, 2 ^ a * 3 ^ b ≤ x ∧
            (x = 2 ^ a * 3 ^ b ∨ x - 2 ^ a * 3 ^ b ∈ B)).card ≤
        ((Finset.Ioc 0 n).filter fun x =>
          x ∈ ({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rcases hx.2 with hxB | ⟨a, c, hle, hxe | hxB⟩
      · exact Set.mem_add.mpr ⟨0, Or.inr rfl, x, Or.inl hxB, by simp⟩
      · exact Set.mem_add.mpr ⟨x, Or.inl ⟨a, c, hxe⟩, 0, Or.inr rfl, by simp⟩
      · exact Set.mem_add.mpr ⟨2 ^ a * 3 ^ c, Or.inl ⟨a, c, rfl⟩, x - 2 ^ a * 3 ^ c,
          Or.inl hxB, by omega⟩
    have h5 : r * n ≤ s * ((Finset.Ioc 0 n).filter fun x =>
          x ∈ ({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})).card :=
      h3.trans (Nat.mul_le_mul_left s h4)
    have h6 : ((r * n : ℕ) : ℝ) ≤ ((s * ((Finset.Ioc 0 n).filter fun x =>
          x ∈ ({ k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n } ∪ {0}) + (B ∪ {0})).card : ℕ) : ℝ) := by
      exact_mod_cast h5
    push_cast at h6
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_lt hb_le hrs) hge
