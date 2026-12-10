import OMAStatements.S_mo_336924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336924.main := by
  intro X Y Z mX mY mZ
  have hx : ∀ y : Y, @Measurable _ _ mX (OMA.S_mo_336924.tensorSpace mX mY) (fun x => (x, y)) :=
    fun y => measurable_iff_le_map.mpr (inf_le_left.trans (iInf_le _ y))
  have hy : ∀ x : X, @Measurable _ _ mY (OMA.S_mo_336924.tensorSpace mX mY) (Prod.mk x) :=
    fun x => measurable_iff_le_map.mpr (inf_le_right.trans (iInf_le _ x))
  have hev : ∀ y : Y, @Measurable _ _ (OMA.S_mo_336924.homSpace mY mZ) mZ
      (fun f : OMA.S_mo_336924.Maps mY mZ => f.val y) := fun y =>
    measurable_iff_comap_le.mpr (le_iSup (fun y' => mZ.comap fun f : OMA.S_mo_336924.Maps mY mZ =>
      f.val y') y)
  refine ⟨⟨⟨hx, hy⟩, fun s hs => le_inf (le_iInf fun y => measurable_iff_le_map.mp (hs.1 y))
    (le_iInf fun x => measurable_iff_le_map.mp (hs.2 x))⟩, ?_⟩
  refine ⟨{
    toFun := fun f => ⟨fun x => ⟨fun y => f.val (x, y), f.2.comp (hy x)⟩, ?_⟩
    invFun := fun g => ⟨fun p => (g.val p.1).val p.2, ?_⟩
    left_inv := fun f => rfl
    right_inv := fun g => rfl }, fun f x y => rfl⟩
  · apply measurable_iff_comap_le.mpr
    simp only [OMA.S_mo_336924.homSpace, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup_le fun y => (f.2.comp (hx y)).comap_le
  · intro t ht
    refine MeasurableSpace.measurableSet_inf.mpr ⟨MeasurableSpace.measurableSet_iInf.mpr fun y => ?_,
      MeasurableSpace.measurableSet_iInf.mpr fun x => ?_⟩
    · exact ((hev y).comp g.2) ht
    · exact (g.val x).2 ht
