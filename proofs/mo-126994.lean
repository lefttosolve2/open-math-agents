import OMAStatements.S_mo_126994

open OMA.S_mo_126994
open MeasureTheory

namespace OMA.S_mo_126994

private lemma no_left_adjoint (L : Measure PUnit → Measure (Fin 2))
    (hL : GaloisConnection L (Measure.map (fun _ : Fin 2 => PUnit.unit))) : False := by
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  have hL0 : L μ ≤ (Measure.dirac (0 : Fin 2) : Measure (Fin 2)) := by
    exact (hL μ _).mpr (by simp [μ])
  have hL1 : L μ ≤ (Measure.dirac (1 : Fin 2) : Measure (Fin 2)) := by
    exact (hL μ _).mpr (by simp [μ])
  have hz0 : L μ ({(0 : Fin 2)} : Set (Fin 2)) = 0 := by
    have h := hL1 ({(0 : Fin 2)} : Set (Fin 2))
    simpa using h
  have hz1 : L μ ({(1 : Fin 2)} : Set (Fin 2)) = 0 := by
    have h := hL0 ({(1 : Fin 2)} : Set (Fin 2))
    simpa using h
  have huniv : L μ Set.univ = 0 := by
    rw [show Set.univ = ({(0 : Fin 2)} : Set (Fin 2)) ∪ {(1 : Fin 2)} by
      ext x
      fin_cases x <;> simp]
    rw [measure_union (by simp) (measurableSet_singleton (1 : Fin 2))]
    simp [hz0, hz1]
  have hLzero : L μ ≤ (0 : Measure (Fin 2)) := by
    rw [Measure.le_iff']
    intro s
    calc L μ s ≤ L μ Set.univ := measure_mono (Set.subset_univ s)
      _ = 0 := huniv
      _ = (0 : Measure (Fin 2)) s := by simp
  have hcontra : μ ≤ Measure.map (fun _ : Fin 2 => PUnit.unit) (0 : Measure (Fin 2)) :=
    (hL μ 0).mp hLzero
  have hzero : μ ≤ (0 : Measure PUnit) := by simpa using hcontra
  have : (Measure.dirac PUnit.unit : Measure PUnit) ≤ (0 : Measure PUnit) := by
    simpa [μ] using hzero
  have := this Set.univ
  simp at this

private lemma no_right_adjoint (R : Measure PUnit → Measure (Fin 2))
    (hR : GaloisConnection (Measure.map (fun _ : Fin 2 => PUnit.unit)) R) : False := by
  let ν : Measure PUnit := Measure.dirac PUnit.unit
  have hR0 : (Measure.dirac (0 : Fin 2) : Measure (Fin 2)) ≤ R ν := by
    exact (hR _ _).mp (by simp [ν])
  have hR1 : (Measure.dirac (1 : Fin 2) : Measure (Fin 2)) ≤ R ν := by
    exact (hR _ _).mp (by simp [ν])
  have hsum : (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2) : Measure (Fin 2)) ≤ R ν := by
    rw [Measure.le_iff']
    intro s
    rw [Measure.add_apply]
    by_cases h0 : (0 : Fin 2) ∈ s
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have h00 : (1 : ENNReal) ≤ R ν ({(0 : Fin 2)} : Set (Fin 2)) := by
          simpa using hR0 ({(0 : Fin 2)} : Set (Fin 2))
        have h11 : (1 : ENNReal) ≤ R ν ({(1 : Fin 2)} : Set (Fin 2)) := by
          simpa using hR1 ({(1 : Fin 2)} : Set (Fin 2))
        have hunion : R ν ({(0 : Fin 2)} : Set (Fin 2)) + R ν ({(1 : Fin 2)} : Set (Fin 2)) ≤ R ν s := by
          calc R ν ({(0 : Fin 2)} : Set (Fin 2)) + R ν ({(1 : Fin 2)} : Set (Fin 2))
              = R ν (({(0 : Fin 2)} : Set (Fin 2)) ∪ {(1 : Fin 2)}) := by
                rw [measure_union (by simp) (measurableSet_singleton (1 : Fin 2))]
          _ ≤ R ν s := measure_mono (by
            intro x hx
            simp only [Set.mem_union, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact h0
            · exact h1)
        simp [h0, h1]
        exact (add_le_add h00 h11).trans hunion
      · simp [h0, h1]
        have h00 : (1 : ENNReal) ≤ R ν ({(0 : Fin 2)} : Set (Fin 2)) := by
          simpa using hR0 ({(0 : Fin 2)} : Set (Fin 2))
        exact h00.trans (measure_mono (by
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          subst x
          exact h0))
    · by_cases h1 : (1 : Fin 2) ∈ s
      · simp [h0, h1]
        have h11 : (1 : ENNReal) ≤ R ν ({(1 : Fin 2)} : Set (Fin 2)) := by
          simpa using hR1 ({(1 : Fin 2)} : Set (Fin 2))
        exact h11.trans (measure_mono (by
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          subst x
          exact h1))
      · simp [h0, h1]
  have hmap : Measure.map (fun _ : Fin 2 => PUnit.unit)
      (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)) =
      (2 : ENNReal) • (Measure.dirac PUnit.unit : Measure PUnit) := by
    rw [Measure.map_const]
    norm_num
  have hnot : ¬ Measure.map (fun _ : Fin 2 => PUnit.unit)
      (Measure.dirac (0 : Fin 2) + Measure.dirac (1 : Fin 2)) ≤ ν := by
    intro h
    have := h Set.univ
    rw [hmap] at this
    simp [ν] at this
  exact hnot ((hR _ _).mpr hsum)

end OMA.S_mo_126994

theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  intro h
  rcases h (Fin 2) PUnit (fun _ => PUnit.unit) measurable_const with
    ⟨L, hL⟩ | ⟨R, hR⟩
  · exact no_left_adjoint L hL
  · exact no_right_adjoint R hR
