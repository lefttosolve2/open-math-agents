import OMAStatements.S_mo_267503

namespace OMA.P_mo_267503

open OMA.S_mo_267503 Filter Topology

theorem solution :
    Summable (fun n : ℕ => (1 / ((n : ℝ)+1))^2) ∧
    ¬ Summable (fun n : ℕ => ((n : ℝ)/((n : ℝ)+1))^2) := by
  constructor
  · have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simpa using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      h.comp_injective Nat.succ_injective
    refine hshift.congr fun n => ?_
    push_cast
    rw [one_div_pow]
  · intro hsum
    have htend : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hge : ∀ n : ℕ, 1 ≤ n → (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      nlinarith
    have hlim : (1 / 4 : ℝ) ≤ 0 :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hge⟩)
    norm_num at hlim

end OMA.P_mo_267503

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := OMA.P_mo_267503.solution
