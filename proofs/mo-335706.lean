import OMAStatements.S_mo_335706

namespace OMA.P_mo_335706

open OMA.S_mo_335706
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hlin B
  let S : Finset (Finset (Fin k) → ℤ) :=
    (Finset.univ.pi fun _ : Finset (Fin k) => Finset.Icc (-(B : ℤ)) (B : ℤ)).map
      ⟨fun f s => f s (Finset.mem_univ s), fun f g h => by
        ext s hs; exact congrFun h s⟩
  let S0 : Finset (Finset (Fin k) → ℤ) := S.filter (fun c => c ≠ 0)
  have hmem_S0 : ∀ c : Finset (Fin k) → ℤ, c ≠ 0 → (∀ s, |c s| ≤ (B : ℤ)) → c ∈ S0 := by
    intro c hc hB
    refine Finset.mem_filter.mpr ⟨?_, hc⟩
    refine Finset.mem_map.mpr ⟨fun s _ => c s, ?_, rfl⟩
    rw [Finset.mem_pi]
    intro s _
    rw [Finset.mem_Icc]
    exact abs_le.mp (hB s)
  have hne0 : ∀ c ∈ S0, boundedCombination c root ≠ 0 := by
    intro c hc h0
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    have hlin_zero := Fintype.linearIndependent_iff.mp hlin (fun s => (c s : ℚ))
    have hsum0 : ∑ s : Finset (Fin k), (c s : ℚ) • radicalProduct root s = 0 := by
      have : ∀ s : Finset (Fin k), (c s : ℚ) • radicalProduct root s = (c s : ℝ) * radicalProduct root s :=
        fun s => by rw [Rat.smul_def]; simp
      simp_rw [this]
      exact h0
    have hall := hlin_zero hsum0
    apply hc0
    funext s
    exact Int.cast_injective (hall s)
  by_cases hS0_ne : S0.Nonempty
  · obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      Finset.exists_min_image S0 (fun c => |boundedCombination c root|) hS0_ne
    let m : ℝ := |boundedCombination c₀ root|
    have hm_pos : 0 < m := abs_pos.mpr (hne0 c₀ hc₀_mem)
    have hcont : ∀ c ∈ S0, ContinuousAt (fun x : Fin k → ℝ => boundedCombination c x) root := by
      intro c _
      have hfun : Continuous (fun x : Fin k → ℝ => boundedCombination c x) := by
        dsimp only [boundedCombination, radicalProduct]
        exact continuous_finsetSum _ fun s _ =>
          continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_apply i)
      exact hfun.continuousAt
    have hε_each : ∀ c ∈ S0, ∃ ε > 0, ∀ x : Fin k → ℝ, (∀ i, |x i - root i| < ε) →
        |boundedCombination c x - boundedCombination c root| ≤ m / 2 := by
      intro c hc
      obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp (hcont c hc) (m / 2) (by linarith)
      refine ⟨ε, hε_pos, fun x hx => ?_⟩
      have hdist : dist x root < ε := by
        rw [dist_pi_lt_iff hε_pos]
        intro i
        simpa [Real.dist_eq] using hx i
      have hd := hε hdist
      rw [Real.dist_eq] at hd
      exact hd.le
    choose ε_fun hε_spec using hε_each
    let ε : ℝ := S0.attach.inf' (Finset.attach_nonempty_iff.mpr hS0_ne) (fun c => ε_fun c.1 c.2)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro c _
      exact (hε_spec c.1 c.2).1
    refine ⟨ε, m / 2, hε_pos, by linarith, fun a ha c hc hB => ?_⟩
    have hcS0 : c ∈ S0 := hmem_S0 c hc hB
    have hε_le : ε ≤ ε_fun c hcS0 :=
      Finset.inf'_le (f := fun x : {x // x ∈ S0} => ε_fun x.1 x.2) (Finset.mem_attach S0 ⟨c, hcS0⟩)
    have hclose : |boundedCombination c (fun i => (a i : ℝ)) - boundedCombination c root| ≤ m / 2 :=
      (hε_spec c hcS0).2 (fun i => (a i : ℝ)) fun i => (ha i).trans_le hε_le
    have hmin : m ≤ |boundedCombination c root| := hc₀_min c hcS0
    have htri := abs_sub_abs_le_abs_sub (boundedCombination c root)
      (boundedCombination c (fun i => (a i : ℝ)))
    rw [abs_sub_comm] at htri
    linarith
  · -- S0 is empty (e.g. B = 0)
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ c hc hB => ?_⟩
    exact (hS0_ne ⟨c, hmem_S0 c hc hB⟩).elim

end OMA.P_mo_335706

theorem OMA.solution : type_of% @OMA.S_mo_335706.main :=
  OMA.P_mo_335706.solution
