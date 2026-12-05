import OMAStatements.S_mo_291380

open OMA.S_mo_291380
open scoped BigOperators

private def height {m : ℕ} : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr i => i.val + 1

private def graph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj a b := a ≠ b ∧ height b ≤ height a + 1 ∧ height a ≤ height b + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walkHeight {m : ℕ} {u v : Fin m ⊕ Fin m} (w : (graph m).Walk u v) :
    height v ≤ height u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    have hb : height b ≤ height a + 1 := h.2.1
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  intro m hm
  let z : Fin m := ⟨0, hm⟩
  have reach : ∀ v, (graph m).Reachable (.inl z) v := by
    intro v
    cases v with
    | inl i =>
      by_cases h : z = i
      · subst i
        exact .rfl
      · exact SimpleGraph.Adj.reachable ⟨fun he => h (Sum.inl.inj he), by simp [height]⟩
    | inr i =>
      obtain ⟨k, hk⟩ := i
      induction k with
      | zero =>
        refine SimpleGraph.Adj.reachable ⟨by simp, ?_⟩
        simp [height]
      | succ k ih =>
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (by
          change Sum.inr (⟨k, by omega⟩ : Fin m) ≠ Sum.inr (⟨k+1, hk⟩ : Fin m) ∧ _
          constructor
          · intro he
            have := congrArg Fin.val (Sum.inr.inj he)
            simp at this
          · simp [height]))
  let : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl z⟩
  have con : (graph m).Connected :=
    ⟨fun u v => (reach u).symm.trans (reach v)⟩
  refine ⟨graph m, con, fun i j hij => ⟨fun he => hij (Sum.inl.inj he), by simp [height]⟩, ?_⟩
  have low (i j : Fin m) : j.val + 1 ≤ (graph m).dist (.inl i) (.inr j) := by
    obtain ⟨w, hw⟩ := con.exists_walk_length_eq_dist (.inl i) (.inr j)
    simpa [height, hw] using walkHeight w
  have lower : m * (∑ i : Fin m, (i.val + 1)) ≤
      ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, (graph m).dist u v := by
    rw [Fintype.sum_sum_type]
    apply le_trans _ (Nat.le_add_right _ _)
    have hconst : (∑ _ : Fin m, ∑ j : Fin m, (j.val + 1)) =
        m * (∑ j : Fin m, (j.val + 1)) := by simp
    rw [← hconst]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_sum_type]
    exact (Finset.sum_le_sum (fun j _ => low i j)).trans (Nat.le_add_left _ _)
  have arithmetic : (∑ i : Fin m, (i.val + 1)) * 2 = m * (m+1) := by
    have hadd : (∑ i : Fin m, (i.val + 1)) = (∑ i : Fin m, i.val) + m := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hadd]
    have h := Finset.sum_range_id_mul_two m
    rw [Finset.sum_range] at h
    have hsub : m = (m-1)+1 := by omega
    have hmul := congrArg (m * ·) hsub
    nlinarith
  have quadruple := Nat.mul_le_mul_left 8 lower
  have identity := congrArg (fun x : ℕ => 4 * m * x) arithmetic
  nlinarith
