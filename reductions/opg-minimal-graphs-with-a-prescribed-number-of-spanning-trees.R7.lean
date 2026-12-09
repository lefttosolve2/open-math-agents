import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R7 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R7

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

private def pathPowerRel (N r : ℕ) (i j : Fin N) : Prop :=
  i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ r

private def pathPowerGraph (N r : ℕ) : SimpleGraph (Fin N) where
  Adj := pathPowerRel N r
  symm := ⟨fun i j h => by
    refine ⟨h.1.symm, ?_⟩
    have heq : (j.val : ℤ) - (i.val : ℤ) = -((i.val : ℤ) - (j.val : ℤ)) := by ring
    rw [heq, Int.natAbs_neg]
    exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidablePathPower (N r : ℕ) : DecidableRel (pathPowerGraph N r).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ r))

private lemma one_add_lapMatrix_pathPower (N r : ℕ) :
    (1 : Matrix (Fin N) (Fin N) ℚ) + (pathPowerGraph N r).lapMatrix ℚ =
      Matrix.of (fun i j =>
        if i = j then
          1 + ((Finset.univ.filter (fun k : Fin N =>
            k ≠ i ∧ Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) ≤ r)).card : ℚ)
        else if Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ r then -1
        else 0) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.one_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (pathPowerGraph N r).Adj i i := (pathPowerGraph N r).loopless.irrefl i
    rw [if_pos rfl, if_pos rfl, if_neg hnot, sub_zero, if_pos rfl]
    congr 1
    rw [SimpleGraph.degree_eq_sum_if_adj]
    have hcard :
        (∑ k : Fin N, if (pathPowerGraph N r).Adj i k then (1 : ℚ) else 0) =
        ((Finset.univ.filter (fun k : Fin N =>
          k ≠ i ∧ Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) ≤ r)).card : ℚ) := by
      rw [Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      refine Finset.filter_congr fun k _ => ?_
      change pathPowerRel N r i k ↔ k ≠ i ∧ Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) ≤ r
      exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    exact hcard
  · rw [if_neg hij, if_neg hij, if_neg hij, zero_add, zero_sub]
    by_cases hle : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ r
    · have hadj : (pathPowerGraph N r).Adj i j := ⟨hij, hle⟩
      rw [if_pos hadj, if_pos hle]
    · have hnot : ¬ (pathPowerGraph N r).Adj i j := fun h => hle h.2
      rw [if_neg hnot, if_neg hle, neg_zero]

/-- Cone multi-splitting Schur-complement formula: splitting the cone vertex of `K₁ ∨ M` (where
`M` is a simple graph on `Fin N`) into `s ≥ 1` independent hub vertices via a coloring
`f : Fin N → Fin s` yields a simple graph `G` on `N + s` vertices whose spanning tree count equals
`det(I + L_M) * det(D - Bᵀ (I + L_M)⁻¹ B)` over `ℚ`. -/
def H1 : Prop :=
  ∀ (N s : ℕ) (M : SimpleGraph (Fin N)) [DecidableRel M.Adj] (f : Fin N → Fin s),
    0 < s →
    let G : SimpleGraph (Fin (N + s)) :=
      SimpleGraph.fromRel (fun (a b : Fin (N + s)) =>
        if ha : a.val < N then
          if hb : b.val < N then M.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
          else b.val = N + (f ⟨a.val, ha⟩).val
        else if hb : b.val < N then a.val = N + (f ⟨b.val, hb⟩).val
        else False)
    let A : Matrix (Fin N) (Fin N) ℚ := 1 + M.lapMatrix ℚ
    let B : Matrix (Fin N) (Fin (s - 1)) ℚ :=
      Matrix.of (fun i j => if (f i).val = j.val then 1 else 0)
    let D : Matrix (Fin (s - 1)) (Fin (s - 1)) ℚ :=
      Matrix.diagonal (fun j =>
        ((Finset.univ.filter (fun i : Fin N => (f i).val = j.val)).card : ℚ))
    (numSpanningTrees G : ℚ) = A.det * (D - B.transpose * A⁻¹ * B).det

/-- Explicit path-power Schur-complement coverage: for every `δ > 0`, there exist fixed constants
`r ≥ 1`, `s ≥ 1`, and `N₀` such that every integer `n ≥ N₀` is realized as the rational Schur
determinant `det(A) * det(D - Bᵀ A⁻¹ B)` for the explicit banded matrix `A = I + L(P_N^r)` and
some coloring `f : Fin N → Fin s` with `N + s ≤ δ * log n`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (r s N₀ : ℕ), 0 < r ∧ 0 < s ∧
    ∀ n ≥ N₀, ∃ (N : ℕ) (f : Fin N → Fin s),
      ((N + s : ℕ) : ℝ) ≤ δ * Real.log (n : ℝ) ∧
      let A : Matrix (Fin N) (Fin N) ℚ :=
        Matrix.of (fun i j =>
          if i = j then
            1 + ((Finset.univ.filter (fun k : Fin N =>
              k ≠ i ∧ Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) ≤ r)).card : ℚ)
          else if Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ r then -1
          else 0)
      let B : Matrix (Fin N) (Fin (s - 1)) ℚ :=
        Matrix.of (fun i j => if (f i).val = j.val then 1 else 0)
      let D : Matrix (Fin (s - 1)) (Fin (s - 1)) ℚ :=
        Matrix.diagonal (fun j =>
          ((Finset.univ.filter (fun i : Fin N => (f i).val = j.val)).card : ℚ))
      A.det * (D - B.transpose * A⁻¹ * B).det = (n : ℚ)

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  intro hschur hcov
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, s, N₀, _, hs, hN₀⟩ := hcov ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨N, f, hNs_le, hdet⟩ := hN₀ n hnN0
  let M : SimpleGraph (Fin N) := pathPowerGraph N r
  let G : SimpleGraph (Fin (N + s)) :=
    SimpleGraph.fromRel (fun (a b : Fin (N + s)) =>
      if ha : a.val < N then
        if hb : b.val < N then M.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        else b.val = N + (f ⟨a.val, ha⟩).val
      else if hb : b.val < N then a.val = N + (f ⟨b.val, hb⟩).val
      else False)
  have hG_q : (numSpanningTrees G : ℚ) = (n : ℚ) := by
    have h1 := hschur N s M f hs
    rw [one_add_lapMatrix_pathPower N r] at h1
    exact h1.trans hdet
  have htau : numSpanningTrees G = n := by exact_mod_cast hG_q
  have hα_le : α n ≤ N + s := Nat.sInf_le ⟨G, htau⟩
  have hα_bound : (α n : ℝ) ≤ ε * Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hα_le) hNs_le
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  exact hα_bound

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R7
