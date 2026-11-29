import OMAStatements.S_arxiv_2106_10559

open OMA.S_arxiv_2106_10559
open Filter MeasureTheory Set Relation
open scoped Topology unitInterval

private def P : Graph 4 3 where
  left := ![0,1,2]
  right := ![1,2,3]
  loopless := by decide

private lemma left_vals : P.left 0 = 0 ∧ P.left 1 = 1 ∧ P.left 2 = 2 :=
  ⟨rfl, rfl, rfl⟩

private lemma right_vals : P.right 0 = 1 ∧ P.right 1 = 2 ∧ P.right 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

private lemma vertex_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 :=
  by decide +revert

private lemma edge_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 :=
  by decide +revert

private lemma link01 : P.adjacent 0 1 := ⟨0, Or.inl ⟨rfl,rfl⟩⟩
private lemma link12 : P.adjacent 1 2 := ⟨1, Or.inl ⟨rfl,rfl⟩⟩
private lemma link23 : P.adjacent 2 3 := ⟨2, Or.inl ⟨rfl,rfl⟩⟩

private lemma symmLink {v w : Fin 4} (h : P.adjacent v w) : P.adjacent w v := by
  rcases h with ⟨e, ⟨hv, hw⟩ | ⟨hv, hw⟩⟩
  · exact ⟨e, Or.inr ⟨hw,hv⟩⟩
  · exact ⟨e, Or.inl ⟨hw,hv⟩⟩

private lemma connected (v w : Fin 4) : ReflTransGen P.adjacent v w := by
  have fromNest (x : Fin 4) : ReflTransGen P.adjacent 0 x := by
    rcases vertex_cases x with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single link01
    · exact (ReflTransGen.single link01).tail link12
    · exact ((ReflTransGen.single link01).tail link12).tail link23
  have toNest (x : Fin 4) : ReflTransGen P.adjacent x 0 := by
    rcases vertex_cases x with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single (symmLink link01)
    · exact (ReflTransGen.single (symmLink link12)).tail (symmLink link01)
    · exact ((ReflTransGen.single (symmLink link23)).tail (symmLink link12)).tail
        (symmLink link01)
  exact (toNest v).trans (fromNest w)

private lemma foodSimple : P.intoFoodSimple 2 := by
  intro e e' he he' h
  have incident_index (i : Fin 3) (hi : P.incident 2 i) : i = 1 ∨ i = 2 := by
    rcases edge_cases i with rfl | rfl | rfl
    · change (0 : Fin 4) = 2 ∨ (1 : Fin 4) = 2 at hi
      exact ((by decide : ¬ ((0 : Fin 4) = 2 ∨ (1 : Fin 4) = 2)) hi).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have different : ({P.left 1, P.right 1} : Set (Fin 4)) ≠ {P.left 2, P.right 2} := by
    intro heq
    have hm : (1 : Fin 4) ∈ ({P.left 1, P.right 1} : Set (Fin 4)) := by
      change (1 : Fin 4) ∈ ({1,2} : Set (Fin 4))
      simp
    rw [heq] at hm
    change (1 : Fin 4) ∈ ({2,3} : Set (Fin 4)) at hm
    exact (by decide : ¬ ((1 : Fin 4) = 2 ∨ (1 : Fin 4) = 3)) (by simpa only [mem_insert_iff, mem_singleton_iff] using hm)
  rcases incident_index e he with rfl | rfl <;>
    rcases incident_index e' he' with rfl | rfl
  · rfl
  · exact (different h).elim
  · exact (different h.symm).elim
  · rfl

private lemma noNestFood : ¬ P.adjacent 0 2 := by
  rintro ⟨e, h⟩
  obtain ⟨l0,l1,l2⟩ := left_vals
  obtain ⟨r0,r1,r2⟩ := right_vals
  rcases edge_cases e with rfl | rfl | rfl <;> simp [l0,l1,l2,r0,r1,r2] at h

private lemma picked_incident {n k : ℕ} (G : Graph n k)
    (s v : Fin n) (w : Fin k → ℕ) (u : I) (e : Fin k)
    (h : G.pick s v w u = some e) : v ≠ s ∧ G.incident v e := by
  classical
  unfold Graph.pick at h
  split at h
  · simp at h
  · rename_i hvs
    refine ⟨hvs, ?_⟩
    dsimp only at h
    split at h
    · rename_i hn
      have hm := Finset.min'_mem _ hn
      injection h with he
      rw [he] at hm
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    · split at h
      · rename_i hn
        have hm := Finset.min'_mem _ hn
        injection h with he
        rw [he] at hm
        exact (Finset.mem_filter.mp hm).2
      · simp at h

private lemma not_pick_last (v : Fin 4) (w : Fin 3 → ℕ) (u : I)
    (hv : v ≠ 3) : P.pick 2 v w u ≠ some 2 := by
  intro h
  have ⟨h2, hi⟩ := picked_incident P 2 v w u 2 h
  rcases hi with hl | hr
  · exact h2 hl.symm
  · exact hv hr.symm

private lemma advance_not_last (v : Fin 4) (e : Fin 3) (he : e ≠ 2) :
    P.opposite v e ≠ 3 := by
  obtain ⟨l0,l1,l2⟩ := left_vals
  obtain ⟨r0,r1,r2⟩ := right_vals
  rcases edge_cases e with rfl | rfl | rfl
  · unfold Graph.opposite
    split <;> simp [l0,r0]
  · unfold Graph.opposite
    split <;> simp [l1,r1]
  · exact (he rfl).elim

private lemma walk_not_last (w : Fin 3 → ℕ) (u : ℕ → I) (t : ℕ) :
    P.walk 0 2 w u t ≠ 3 := by
  induction t with
  | zero => change (0 : Fin 4) ≠ 3; decide
  | succ t ih =>
    rw [Graph.walk]
    split
    · exact ih
    · rename_i e h
      apply advance_not_last
      rintro rfl
      exact not_pick_last _ _ _ ih h

private lemma last_weight (u : ℕ × ℕ → I) (a : ℕ) :
    P.reinforced 0 2 u a 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Graph.reinforced]
    have hn : ¬ ∃ t, P.pick 2
        (P.walk 0 2 (P.reinforced 0 2 u a) (fun t => u (a,t)) t)
        (P.reinforced 0 2 u a) (u (a,t)) = some 2 := by
      rintro ⟨t, ht⟩
      exact not_pick_last _ _ _ (walk_not_last _ _ t) ht
    simp [hn, ih]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_10559.main) := by
  intro h
  obtain ⟨χ, hlim, hpos⟩ := h 4 3 P 0 2 (by decide) connected foodSimple
  have : IsProbabilityMeasure samples := by unfold samples; infer_instance
  have hzero : ∀ᵐ u ∂samples, χ 2 = 0 := by
    filter_upwards [hlim] with u hu
    apply tendsto_nhds_unique (hu 2)
    simpa [last_weight, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : χ 2 = 0 := by simpa using hzero
  exact (hpos noNestFood 2).ne' hz
