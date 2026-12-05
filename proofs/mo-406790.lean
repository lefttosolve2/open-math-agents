import OMAStatements.S_mo_406790

open OMA.S_mo_406790

lemma mo406790_selection {G : Type*} [MetricSpace G] (r : G → ℕ) (E : Finset G) :
    ∃ C : Finset G, C ⊆ E ∧
      (∀ x ∈ E, ∃ y ∈ C, dist x y ≤ (r y : ℝ)) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → max (r x : ℝ) (r y : ℝ) < dist x y) := by
  classical
  refine Finset.strongInductionOn E ?_
  intro S ih
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S r hs
    let T := S.filter (fun x => (r a : ℝ) < dist x a)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have haT : a ∉ T := by
      simp [T]
    have hlt : T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun h => haT (h.symm ▸ ha)⟩
    obtain ⟨C, hCT, hcover, hsep⟩ := ih T hlt
    refine ⟨insert a C, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hTS (hCT hx)
    · intro x hx
      by_cases hxT : x ∈ T
      · obtain ⟨y, hy, hxy⟩ := hcover x hxT
        exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
      · refine ⟨a, Finset.mem_insert_self _ _, le_of_not_gt ?_⟩
        intro h
        exact hxT (Finset.mem_filter.mpr ⟨hx, h⟩)
    · have hfar : ∀ z ∈ C, max (r a : ℝ) (r z : ℝ) < dist a z := by
        intro z hz
        have hza : (r z : ℝ) ≤ (r a : ℝ) := by
          exact_mod_cast hmax z (hTS (hCT hz))
        rw [max_eq_left hza, dist_comm a z]
        exact (Finset.mem_filter.mp (hCT hz)).2
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa | hxC <;>
        rcases Finset.mem_insert.mp hy with hya | hyC
      · exact (hxy (hxa.trans hya.symm)).elim
      · rw [hxa]
        exact hfar y hyC
      · rw [hya, max_comm, dist_comm x a]
        exact hfar x hxC
      · exact hsep x hxC y hyC hxy
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    exact ⟨∅, by simp, by simp, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_406790.main := by
  classical
  intro G _ _ hleft k color hcolor F E hF
  let r (x : G) : ℕ := if hx : x ∈ E then (hF x hx).choose else 0
  have hr (x : G) (hx : x ∈ E) : (x, r x) ∈ F := by
    simpa [r, hx] using (hF x hx).choose_spec
  obtain ⟨C, hCE, hcover, hsep⟩ := mo406790_selection r E
  refine ⟨C.image (fun x => (x, r x)), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨hr x (hCE hx), hCE hx⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    exact ⟨(y, r y), Finset.mem_image_of_mem _ hy, hxy⟩
  · intro p
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun b : G × ℕ => color (p⁻¹ * b.1))
      (fun b hb => Finset.mem_univ _) ?_
    intro b hb c hc heq
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb'.1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'.1
    by_contra hne
    have hxy : x ≠ y := by
      intro h
      subst y
      exact hne rfl
    have hd := hcolor heq
    have hdist : dist (p⁻¹ * x) (p⁻¹ * y) = dist x y := by
      simpa [mul_assoc] using (hleft p (p⁻¹ * x) (p⁻¹ * y)).symm
    have hone (z : G) : dist (1 : G) (p⁻¹ * z) = dist p z := by
      simpa [mul_assoc] using (hleft p 1 (p⁻¹ * z)).symm
    rw [hdist, hone x, hone y] at hd
    exact (not_lt_of_ge (hd.trans (max_le_max hb'.2 hc'.2))) (hsep x hx y hy hxy)
