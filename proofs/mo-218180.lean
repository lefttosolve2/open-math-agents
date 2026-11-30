import OMAStatements.S_mo_218180

open OMA.S_mo_218180

private theorem run_of_miss {V : Type} [DecidableEq V] (v : V) (t : QueryTree V)
    (hv : v ∉ t.misses.1) : t.run v = t.misses.2 := by
  induction t with
  | answer w => rfl
  | query w hit miss _ ih =>
    have hn : w ≠ v := fun h => hv (by simp [QueryTree.misses, h])
    simpa [QueryTree.run, QueryTree.misses, hn] using
      ih (fun h => hv (by simp [QueryTree.misses, h]))

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  constructor
  · intro v
    constructor
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      unfold objective
      have hm : a • x + b • y - vertex v =
          a • (x - vertex v) + b • (y - vertex v) := by
        calc
          _ = a • x + b • y - (a + b) • vertex v := by rw [hab, one_smul]
          _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hm]
      exact (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    · intro w
      split_ifs with he
      · subst w
        simp [objective]
      · apply le_antisymm
        · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
          intro i
          cases hv : v i <;> cases hw : w i <;> norm_num [vertex, hv, hw]
        · have hne : ∃ i, w i ≠ v i := by
            by_contra! h
            exact he (funext h)
          obtain ⟨i, hi⟩ := hne
          have hcoord : ‖(vertex w - vertex v) i‖ = 2 := by
            simp only [Pi.sub_apply, vertex]
            cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at hi ⊢ <;> norm_num
          rw [← hcoord]
          exact norm_le_pi_norm _ i
  · intro t ht
    classical
    have hall : (Finset.univ : Finset (Fin n → Bool)) ⊆
        insert t.misses.2 t.misses.1.toFinset := by
      intro v _
      by_cases hx : v ∈ t.misses.1
      · simp [hx]
      · simp [(ht v).symm.trans (run_of_miss v t hx)]
    have hs := Finset.card_le_card hall
    have hcard : (t.misses.1.toFinset).card ≤ t.misses.1.length := List.toFinset_card_le _
    have hi : (insert t.misses.2 t.misses.1.toFinset).card ≤
        t.misses.1.toFinset.card + 1 := Finset.card_insert_le _ _
    simp at hs
    omega
