import OMAStatements.S_arxiv_2409_02338
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  have gen : ∀ (c : ℂ) (P : ℕ) (f : ℕ → ℂ), c ≠ 4 → 2 ≤ P → Even P → (∀ k, f (k + P) = f k) →
      (∀ s ρ ρ' : ℂ, s ^ 2 = c → ρ + ρ' = s → ρ * ρ' = 1 → ρ ^ P = 1 ∧ ρ' ^ P = 1) →
      (∀ k, 2 ≤ k → k ≤ P → Even k → ∀ s ρ ρ' : ℂ, s ^ 2 = c → ρ + ρ' = s → ρ * ρ' = 1 →
        ρ ^ (k - 1) - ρ' ^ (k - 1) = f k * (ρ - ρ')) →
      ∀ k, 2 ≤ k → Even k → ∀ s : ℂ, s ^ 2 = c → ∀ ρ ρ' : ℂ, ρ + ρ' = s → ρ * ρ' = 1 →
        (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') = f k := by
    intro c P f hc4 hP2 hPev hf hper base k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hev s hs ρ ρ' h1 h2
      have hne : ρ - ρ' ≠ 0 := by
        intro h
        apply hc4
        have e : (ρ - ρ') ^ 2 = s ^ 2 - 4 := by rw [← h1]; linear_combination (-4) * h2
        rw [h, hs] at e
        linear_combination -e
      rw [div_eq_iff hne]
      by_cases hkP : k ≤ P
      · exact base k hk hkP hev s ρ ρ' hs h1 h2
      · obtain ⟨hp1, hp2⟩ := hper s ρ ρ' hs h1 h2
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := hPev
        have ih' := ih (k - P) (by omega) (by omega) ⟨a - b, by omega⟩ s hs ρ ρ' h1 h2
        rw [div_eq_iff hne] at ih'
        rw [show k - 1 = (k - P - 1) + P by omega, pow_add, pow_add, hp1, hp2, mul_one, mul_one,
          ih', ← hf (k - P), show k - P + P = k by omega]
  have r2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have r3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hev s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    exact gen 1 6 (fun k => if k % 6 = 0 then -1 else if k % 6 = 2 then 1 else 0) (by norm_num) (by norm_num)
      ⟨3, rfl⟩ (fun k => by simp [Nat.add_mod_right])
      (fun s ρ ρ' hs h1 h2 => ⟨by grind, by grind⟩)
      (fun k hk hkP hev s ρ ρ' hs h1 h2 => by interval_cases k <;> first | (exfalso; revert hev; decide) | ((try norm_num) <;> grind))
      k hk hev s hs2 ρ ρ' h1 h2
  · intro k hk hev s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · exact r2
      · rw [neg_sq]; exact r2
    exact gen 2 8 (fun k => if k % 8 = 0 ∨ k % 8 = 6 then -1 else 1) (by norm_num) (by norm_num)
      ⟨4, rfl⟩ (fun k => by simp [Nat.add_mod_right])
      (fun s ρ ρ' hs h1 h2 => ⟨by grind, by grind⟩)
      (fun k hk hkP hev s ρ ρ' hs h1 h2 => by interval_cases k <;> first | (exfalso; revert hev; decide) | ((try norm_num) <;> grind))
      k hk hev s hs2 ρ ρ' h1 h2
  · intro k hk hev s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · exact r3
      · rw [neg_sq]; exact r3
    exact gen 3 12 (fun k => if k % 12 = 0 ∨ k % 12 = 8 then -1
          else if k % 12 = 2 ∨ k % 12 = 6 then 1
          else if k % 12 = 4 then 2 else -2) (by norm_num) (by norm_num)
      ⟨6, rfl⟩ (fun k => by simp [Nat.add_mod_right])
      (fun s ρ ρ' hs h1 h2 => ⟨by grind, by grind⟩)
      (fun k hk hkP hev s ρ ρ' hs h1 h2 => by interval_cases k <;> first | (exfalso; revert hev; decide) | ((try norm_num) <;> grind))
      k hk hev s hs2 ρ ρ' h1 h2
