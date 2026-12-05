import OMAStatements.S_mo_335706

/-!
# Proof of separation threshold for bounded integer combinations of approximate square roots

We prove `OMA.S_mo_335706.main` by finiteness of the set of nonzero integer coefficient vectors
bounded in absolute value by `B`, positivity of every nontrivial `ℚ`-linear combination at `root`,
and continuity of `boundedCombination c` on `Fin k → ℝ` at `root`.
-/

namespace OMA.P_mo_335706

open scoped BigOperators
open OMA.S_mo_335706

theorem main_impl :
    ∀ (k : ℕ) (p : Fin k → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      let root : Fin k → ℝ := fun i => Real.sqrt (p i)
      LinearIndependent ℚ (radicalProduct root) →
      ∀ B : ℕ, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
        ∀ a : Fin k → ℚ, (∀ i, |(a i : ℝ) - root i| < ε) →
          ∀ c : Finset (Fin k) → ℤ, c ≠ 0 →
            (∀ s, |c s| ≤ (B : ℤ)) →
            δ ≤ |boundedCombination c (fun i => a i)| := by
  classical
  intro k p _ _ root hli B
  let S : Finset (Finset (Fin k) → ℤ) :=
    (Fintype.piFinset fun _ : Finset (Fin k) => Finset.Icc (-(B : ℤ)) (B : ℤ)).erase 0
  have hmem_S : ∀ c : Finset (Fin k) → ℤ, c ∈ S ↔ c ≠ 0 ∧ ∀ s, |c s| ≤ (B : ℤ) := by
    intro c
    simp [S, Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  by_cases hS : S.Nonempty
  · have hpos : ∀ c ∈ S, 0 < |boundedCombination c root| := by
      intro c hc
      rw [abs_pos]
      intro hzero
      have hsum : ∑ s : Finset (Fin k), (c s : ℚ) • radicalProduct root s = 0 := by
        simpa [boundedCombination, Rat.smul_def] using hzero
      have hcz : ∀ s ∈ (Finset.univ : Finset (Finset (Fin k))), (c s : ℚ) = 0 :=
        (linearIndependent_iff'.mp hli) Finset.univ (fun s => (c s : ℚ)) hsum
      have hc0 : c = 0 := by
        funext s
        exact Int.cast_eq_zero.mp (hcz s (Finset.mem_univ s))
      exact ((hmem_S c).mp hc).1 hc0
    let m : ℝ := (S.image fun c => |boundedCombination c root|).min' (hS.image _)
    have hm_pos : 0 < m := by
      refine (Finset.lt_min'_iff _ (hS.image _)).2 ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      exact hpos c hc
    have hm_le : ∀ c ∈ S, m ≤ |boundedCombination c root| := by
      intro c hc
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)
    have hcont : ∀ c : Finset (Fin k) → ℤ,
        ∃ εc : ℝ, 0 < εc ∧ ∀ x : Fin k → ℝ, (∀ i, |x i - root i| < εc) →
          |boundedCombination c x - boundedCombination c root| < m / 2 := by
      intro c
      have hc_cont : Continuous (fun x : Fin k → ℝ => boundedCombination c x) := by
        unfold boundedCombination radicalProduct
        fun_prop
      obtain ⟨εc, hεc, hdist⟩ := Metric.continuousAt_iff.mp hc_cont.continuousAt (m / 2) (half_pos hm_pos)
      refine ⟨εc, hεc, fun x hx => ?_⟩
      have hx_dist : dist x root < εc := (dist_pi_lt_iff hεc).mpr fun i => by
        simpa [Real.dist_eq] using hx i
      simpa [Real.dist_eq] using hdist hx_dist
    choose eps heps_pos heps_bound using hcont
    let E : Finset ℝ := S.image eps
    let ε : ℝ := E.min' (hS.image eps)
    have hε_pos : 0 < ε := by
      refine (Finset.lt_min'_iff _ (hS.image eps)).2 ?_
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨c, _, rfl⟩
      exact heps_pos c
    have hε_le : ∀ c ∈ S, ε ≤ eps c := fun c hc =>
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)
    refine ⟨ε, m / 2, hε_pos, half_pos hm_pos, fun a ha c hc0 hcB => ?_⟩
    have hcS : c ∈ S := (hmem_S c).mpr ⟨hc0, hcB⟩
    have ha_c : ∀ i, |(a i : ℝ) - root i| < eps c :=
      fun i => lt_of_lt_of_le (ha i) (hε_le c hcS)
    have hdiff : |boundedCombination c (fun i => a i) - boundedCombination c root| < m / 2 :=
      heps_bound c (fun i => a i) ha_c
    have htri : |boundedCombination c root| - |boundedCombination c (fun i => a i)| ≤
        |boundedCombination c root - boundedCombination c (fun i => a i)| :=
      abs_sub_abs_le_abs_sub _ _
    have hsymm : |boundedCombination c root - boundedCombination c (fun i => a i)| =
        |boundedCombination c (fun i => a i) - boundedCombination c root| :=
      abs_sub_comm _ _
    linarith [hm_le c hcS]
  · refine ⟨1, 1, one_pos, one_pos, fun a _ c hc0 hcB => ?_⟩
    exfalso
    exact hS ⟨c, (hmem_S c).mpr ⟨hc0, hcB⟩⟩

end OMA.P_mo_335706

theorem OMA.solution : type_of% @OMA.S_mo_335706.main :=
  OMA.P_mo_335706.main_impl
