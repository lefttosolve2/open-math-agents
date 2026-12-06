import OMAStatements.S_mo_284119

-- Reduction mo-284119.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_284119_R1

open OMA.S_mo_284119

def H1 : Prop := (∀ a b c d : ℝ, TetraAreas.Realizes a b c d ↔
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c)

def H2 : Prop := (∀ r a b : ℝ, 0 ≤ r → r < 1 → 0 < a → 0 < b → a+b < π →
      (realizesCut r a b ↔ DiskCDF.F r a + DiskCDF.F r b < π/2))

def H3 : Prop := (Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw =
      Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1)))

def H4 : Prop := (∀ (shift : ℝ×ℝ → UnitAddCircle), Measurable shift →
      let U := (volume : Measure ℝ).restrict (Ioo 0 1)
      MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
        (DiskRadialLaw.radius z.1,shift z.1+(z.2.1 : UnitAddCircle),shift z.1+(z.2.2 : UnitAddCircle)))
        (DiskRadialLaw.areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume))) ∧ chance sqrt = integralValue sqrt ∧ chance id = integralValue id ∧ chance sqrt < chance id

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_284119.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_284119_R1
