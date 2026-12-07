import OMAStatements.S_arxiv_2106_10559
import Mathlib

open OMA.S_arxiv_2106_10559 Filter MeasureTheory
open scoped Topology unitInterval

private def g : Graph 4 3 where
  left e := Fin.castLE (by decide) e
  right e := e.succ
  loopless e := by fin_cases e <;> decide

private theorem pick_mem {v f : Fin 4} {w : Fin 3 → ℕ} {u : I} {e : Fin 3}
    (h : g.pick f v w u = some e) : v ≠ f ∧ g.incident v e := by
  classical
  unfold Graph.pick at h
  split at h
  · contradiction
  · rename_i hv
    refine ⟨hv, ?_⟩
    dsimp only at h
    split at h
    · rename_i hs
      cases h
      have hm := Finset.min'_mem _ hs
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    · split at h
      · rename_i hs
        cases h
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
      · contradiction

private theorem safe_step (v : Fin 4) (e : Fin 3) :
    v ≠ 3 → v ≠ 2 → g.incident v e → g.opposite v e ≠ 3 := by
  unfold Graph.incident Graph.opposite
  fin_cases v <;> fin_cases e <;> decide

private theorem avoid (w : Fin 3 → ℕ) (u : ℕ → I) (t : ℕ) :
    g.walk 0 2 w u t ≠ 3 := by
  induction t with
  | zero => change (0 : Fin 4) ≠ 3; decide
  | succ t ih =>
    rw [Graph.walk]
    split
    · exact ih
    · rename_i e he
      obtain ⟨hf, hi⟩ := pick_mem he
      exact safe_step _ _ ih hf hi

private theorem weight (u : ℕ × ℕ → I) (a : ℕ) : g.reinforced 0 2 u a 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Graph.reinforced]
    have hn : ¬ ∃ t, g.pick 2 (g.walk 0 2 (g.reinforced 0 2 u a) (fun t => u (a,t)) t)
        (g.reinforced 0 2 u a) (u (a,t)) = some 2 := by
      rintro ⟨t, ht⟩
      obtain ⟨hf, hi⟩ := pick_mem ht
      have ha := avoid (g.reinforced 0 2 u a) (fun t => u (a,t)) t
      change (2 : Fin 4) = _ ∨ (3 : Fin 4) = _ at hi
      exact hi.elim (fun h => hf h.symm) (fun h => ha h.symm)
    simp [hn, ih]

private theorem conn (v w : Fin 4) : Relation.ReflTransGen g.adjacent v w := by
  have h01 : g.adjacent 0 1 := ⟨0, Or.inl ⟨rfl,rfl⟩⟩
  have h12 : g.adjacent 1 2 := ⟨1, Or.inl ⟨rfl,rfl⟩⟩
  have h23 : g.adjacent 2 3 := ⟨2, Or.inl ⟨rfl,rfl⟩⟩
  have h10 : g.adjacent 1 0 := ⟨0, Or.inr ⟨rfl,rfl⟩⟩
  have h21 : g.adjacent 2 1 := ⟨1, Or.inr ⟨rfl,rfl⟩⟩
  have h32 : g.adjacent 3 2 := ⟨2, Or.inr ⟨rfl,rfl⟩⟩
  fin_cases v <;> fin_cases w <;> solve_by_elim (maxDepth := 8)
    [Relation.ReflTransGen.refl, Relation.ReflTransGen.single, Relation.ReflTransGen.tail]

private theorem simple : g.intoFoodSimple 2 := by
  have key (a b : Fin 3) : (∀ v : Fin 4,
      (v = g.left a ∨ v = g.right a) ↔ (v = g.left b ∨ v = g.right b)) → a = b := by
    fin_cases a <;> fin_cases b <;> decide
  intro e e' _ _ h
  apply key e e'
  intro v
  change v ∈ ({g.left e, g.right e} : Set (Fin 4)) ↔
    v ∈ ({g.left e', g.right e'} : Set (Fin 4))
  rw [h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_10559.main) := by
  intro H
  obtain ⟨χ, hae, hp⟩ := H 4 3 g 0 2 (by decide) conn simple
  have hn : ¬ g.adjacent 0 2 := by
    rintro ⟨e, he⟩
    have hh (j : Fin 3) : ¬ (g.left j = 0 ∧ g.right j = 2 ∨ g.right j = 0 ∧ g.left j = 2) := by
      fin_cases j <;> decide
    exact hh e he
  letI : IsProbabilityMeasure samples := by unfold samples; infer_instance
  obtain ⟨u, hu⟩ := hae.exists
  have hz : Tendsto (fun a : ℕ => (g.reinforced 0 2 u a 2 : ℝ) / a) atTop (𝓝 0) := by
    simpa only [weight, Nat.cast_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  exact (ne_of_gt (hp hn 2)) (tendsto_nhds_unique (hu 2) hz)
