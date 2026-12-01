import FormalConjectures.ErdosProblems.«133»

/-! Ball of radius two cardinality bound using a union of closed neighborhoods. -/
-- The original proof was submitted by Genbox (PR #28); this adapts the version in PR #87070.
open Filter SimpleGraph Erdos133 Finset

theorem OMA.solution : type_of% @Erdos133.erdos_133.variants.lower_bound := by
  classical
  intro ε he
  filter_upwards [eventually_ge_atTop 3, (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε)] with n hn hl
  let r : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  let S := starGraph r
  obtain ⟨ha, hb, hab⟩ : r ≠ a ∧ r ≠ b ∧ a ≠ b := by simp [Fin.ext_iff, r, a, b]
  have hd : S.diam = 2 := by
    have hu : S.ediam ≤ 2 := (ediam_le_two_mul_eccent r).trans
      (by simpa using mul_le_mul_right ((eccent_le_one_iff r).2 fun _ h => starGraph_center_adj h) 2)
    have hv : S.edist a b = 2 := edist_eq_two_iff.2
      ⟨hab, by simp [S, ha.symm, hb.symm], ⟨r, starGraph_center_adj' ha, starGraph_center_adj' hb⟩⟩
    exact congrArg ENat.toNat (le_antisymm hu (hv ▸ edist_le_ediam))
  obtain ⟨G, _, hG, hdeg⟩ := Nat.sInf_mem (s := {d : ℕ | ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d})
    ⟨n, S, (isAcyclic_starGraph r).cliqueFree (by decide), hd, fun v => by
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)⟩
  change ∀ v, G.degree v ≤ f n at hdeg
  have hed : G.ediam = 2 := (ENat.toNat_eq_iff (by decide)).mp hG
  have cover : (univ : Finset (Fin n)) ⊆ insert r ((G.neighborFinset r).biUnion
      fun u => insert u (G.neighborFinset u)) := by
    intro v _
    have hdist : ¬ 2 < G.edist r v := not_lt_of_ge (hed ▸ edist_le_ediam)
    rw [two_lt_edist_iff, ← Set.not_nonempty_iff_eq_empty] at hdist
    simp only [mem_insert, mem_biUnion, mem_neighborFinset, Set.Nonempty, mem_commonNeighbors] at *
    grind [Adj.symm]
  have h := (card_le_card cover).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ (f n + 1)
      fun u _ => (card_insert_le _ _).trans (Nat.succ_le_succ (hdeg u)))))
  simp only [card_univ, Fintype.card_fin] at h
  have hc : n ≤ (f n + 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (f n + 1) (show (G.neighborFinset r).card ≤ f n from hdeg r)]
  have hs : √(n : ℝ) ≤ f n + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hc⟩
  have hmul : 1 ≤ √(n : ℝ) * ε := (div_le_iff₀ he).mp hl
  linarith
