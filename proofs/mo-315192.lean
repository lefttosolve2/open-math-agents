import OMAStatements.S_mo_315192

namespace OMA.X_mo_315192

open scoped Manifold ContDiff

abbrev Pt := EuclideanSpace ℝ (Fin 0)
abbrev Two := ({(0 : ℝ), 1} : Set ℝ)

lemma not_homotopyEquiv_two_pt : ¬ Nonempty (ContinuousMap.HomotopyEquiv Two Pt) := by
  rintro ⟨e⟩
  let x0 : Two := ⟨0, by simp⟩
  let x1 : Two := ⟨1, by simp⟩
  have h01 : x0 ≠ x1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hinv := e.left_inv
  obtain ⟨H⟩ := hinv
  have hconn : IsConnected (Set.univ : Set unitInterval) := isConnected_univ
  have himg : IsPreconnected ((fun t : unitInterval => (H (t, x0)).val) '' Set.univ) :=
    hconn.isPreconnected.image _ (continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
  have hconst : ∀ x : Two, H (0, x) = H (1, x) := by
    intro x
    let g : unitInterval → ℝ := fun t => (H (t, x)).val
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have hg_mem : ∀ t : unitInterval, g t = 0 ∨ g t = 1 := fun t => (H (t, x)).2
    have hpre : IsPreconnected (Set.range g) :=
      isPreconnected_univ.image g hg_cont.continuousOn |> fun h => by simpa using h
    have h0mem : g 0 ∈ Set.range g := ⟨0, rfl⟩
    have h1mem : g 1 ∈ Set.range g := ⟨1, rfl⟩
    have hval : g 0 = g 1 := by
      rcases hg_mem 0 with h0 | h0 <;> rcases hg_mem 1 with h1 | h1
      · rw [h0, h1]
      · exfalso
        have hopen0 : IsOpen (Set.Iio (1 / 2 : ℝ)) := isOpen_Iio
        have hopen1 : IsOpen (Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi
        have hcov : Set.range g ⊆ Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
          rintro _ ⟨t, rfl⟩
          rcases hg_mem t with ht | ht <;> [left; right] <;> simp [ht] <;> norm_num
        have hne0 : (Set.range g ∩ Set.Iio (1 / 2 : ℝ)).Nonempty :=
          ⟨g 0, h0mem, by simp [h0]⟩
        have hne1 : (Set.range g ∩ Set.Ioi (1 / 2 : ℝ)).Nonempty :=
          ⟨g 1, h1mem, by simp [h1]; norm_num⟩
        obtain ⟨y, _, hy0, hy1⟩ := hpre _ _ hopen0 hopen1 hcov hne0 hne1
        simp only [Set.mem_Iio, Set.mem_Ioi] at hy0 hy1
        linarith
      · exfalso
        have hopen0 : IsOpen (Set.Iio (1 / 2 : ℝ)) := isOpen_Iio
        have hopen1 : IsOpen (Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi
        have hcov : Set.range g ⊆ Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
          rintro _ ⟨t, rfl⟩
          rcases hg_mem t with ht | ht <;> [left; right] <;> simp [ht] <;> norm_num
        have hne0 : (Set.range g ∩ Set.Iio (1 / 2 : ℝ)).Nonempty :=
          ⟨g 1, h1mem, by simp [h1]⟩
        have hne1 : (Set.range g ∩ Set.Ioi (1 / 2 : ℝ)).Nonempty :=
          ⟨g 0, h0mem, by simp [h0]; norm_num⟩
        obtain ⟨y, _, hy0, hy1⟩ := hpre _ _ hopen0 hopen1 hcov hne0 hne1
        simp only [Set.mem_Iio, Set.mem_Ioi] at hy0 hy1
        linarith
      · rw [h0, h1]
    exact Subtype.ext hval
  have he0 : e.invFun (e.toFun x0) = x0 := by
    have h := hconst x0
    simpa [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] using h
  have he1 : e.invFun (e.toFun x1) = x1 := by
    have h := hconst x1
    simpa [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] using h
  have heq_to : e.toFun x0 = e.toFun x1 := Subsingleton.elim _ _
  have : x0 = x1 := by rw [← he0, ← he1, heq_to]
  exact h01 this

end OMA.X_mo_315192

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315192.main) := by
  intro h
  have hres := h 0 OMA.X_mo_315192.Pt OMA.X_mo_315192.Two
    (fun _ => ⟨0, by simp⟩)
    (fun x y => by
      have : x = y := Subsingleton.elim x y
      subst this
      simp)
    (fun P _ _ => ⟨ContinuousMap.const P 0, fun m => Subsingleton.elim 0 m⟩)
  exact OMA.X_mo_315192.not_homotopyEquiv_two_pt hres
