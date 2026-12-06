import OMAStatements.S_arxiv_2606_17366

open OMA.S_arxiv_2606_17366

private def unknottedPerm : Polygon where
  toFun := ![0, 1, 4, 3, 6, 2, 5]
  invFun := ![0, 1, 5, 3, 2, 6, 4]
  left_inv := by decide
  right_inv := by decide

private def trefoilPerm : Polygon where
  toFun := ![0, 1, 4, 2, 5, 3, 6]
  invFun := ![0, 1, 3, 5, 2, 4, 6]
  left_inv := by decide
  right_inv := by decide

private lemma sum_cone_eq_edge {s : ℝ} (c : Cycle s) (f : ConeChain s)
    (hf : ∀ u v, f.coeff u v = if u = 0 ∨ v = 0 then 0 else c.coeff u v)
    {w : Vertex} (hw0 : w ≠ 0) :
    ∑ k : Vertex, f.coeff w k = c.coeff w 0 := by
  have hk : ∀ k : Vertex, f.coeff w k + (if k = 0 then c.coeff w 0 else 0) = c.coeff w k := by
    intro k
    by_cases hk0 : k = 0 <;> simp [hf, hw0, hk0]
  have hsum : (∑ k : Vertex, f.coeff w k) + c.coeff w 0 = 0 := by
    calc
      (∑ k : Vertex, f.coeff w k) + c.coeff w 0
          = ∑ k : Vertex, (f.coeff w k + if k = 0 then c.coeff w 0 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
      _ = ∑ k : Vertex, c.coeff w k := Finset.sum_congr rfl fun k _ => hk k
      _ = 0 := c.closed w
  have hz2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact hz2 _ _ hsum

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  have h_inj : Function.Injective cloud := by decide
  have h_proj : projectedGeneralPosition := by
    unfold projectedGeneralPosition
    decide
  have h_diag : diagram unknottedPerm = [] := rfl
  have h_tref_diag : diagram trefoilPerm =
      [⟨0, 4, 132, 31, 58, 192⟩, ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩] := rfl
  have h_visits : visits trefoilPerm =
      [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩, ⟨2, 65, 95, 2, true⟩,
       ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩] := by
    unfold visits
    rw [h_tref_diag]
    simp [List.mergeSort]
  have h_reg : regularDiagram trefoilPerm := by
    unfold regularDiagram
    rw [h_tref_diag, h_visits]
    decide
  have h_gw : gaussWord trefoilPerm =
      [(0, true), (1, false), (2, true), (0, false), (1, true), (2, false)] := by
    unfold gaussWord
    rw [h_visits]
    rfl
  have h_range : Set.range (cloud ∘ unknottedPerm) = Set.range (cloud ∘ trefoilPerm) := by
    rw [unknottedPerm.surjective.range_comp, trefoilPerm.surjective.range_comp]
  have h_cone : ∀ u v : Vertex, u ≠ 0 → v ≠ 0 → u ≠ v →
      squaredDistance 0 u ≤ squaredDistance u v ∧
        squaredDistance 0 v ≤ squaredDistance u v := by decide
  refine ⟨h_inj, h_proj, ⟨unknottedPerm, trefoilPerm, h_range, h_diag, h_reg, h_gw⟩, ?_⟩
  intro s c
  let f : ConeChain s :=
    { coeff := fun u v => if u = 0 ∨ v = 0 then 0 else c.coeff u v
      symm := fun u v => by
        by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, c.symm]
      diagonal := fun u => by simp [c.diagonal]
      apex := fun u => by simp
      supported := fun u v huv => by
        have hu0 : u ≠ 0 := fun h => huv (by simp [h])
        have hv0 : v ≠ 0 := fun h => huv (by simp [h])
        have huv_ne : u ≠ v := fun h => huv (by simp [h, c.diagonal])
        have hc_ne : c.coeff u v ≠ 0 := by simpa [hu0, hv0] using huv
        have hsuv : (squaredDistance u v : ℝ) ≤ s := by
          by_contra hlt
          exact hc_ne (c.supported u v (lt_of_not_ge hlt))
        obtain ⟨h0u, h0v⟩ := h_cone u v hu0 hv0 huv_ne
        exact ⟨hsuv, le_trans (Int.cast_le.mpr h0u) hsuv, le_trans (Int.cast_le.mpr h0v) hsuv⟩ }
  refine ⟨f, fun u v => ?_⟩
  dsimp [ConeChain.boundary]
  by_cases huv : u = v
  · simp [huv, c.diagonal]
  · simp only [huv, ↓reduceIte]
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by rintro rfl; exact huv hu0
      simp only [hu0, ↓reduceIte]
      rw [sum_cone_eq_edge c f (fun _ _ => rfl) hv0, c.symm v 0]
    · simp only [hu0, ↓reduceIte]
      by_cases hv0 : v = 0
      · simp only [hv0, ↓reduceIte]
        rw [sum_cone_eq_edge c f (fun _ _ => rfl) hu0]
      · simp [f, hu0, hv0]
