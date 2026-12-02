import OMAStatements.S_mo_471474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471474.main := by
  intro M hM I U x
  induction x using Filter.Germ.inductionOn with
  | _ f =>
    classical
    -- candidate representatives: functions `t` with `t i ∈ f i ∪ {f i}` for every `i`
    have hmem : ∀ (i : I) (z : ZFSet), z ∈ insert ((f i : M) : ZFSet) ((f i : M) : ZFSet) →
        z ∈ M := by
      intro i z hz
      rcases ZFSet.mem_insert_iff.1 hz with h | h
      · rw [h]; exact (f i).2
      · exact hM _ (f i).2 _ h
    let φ : (∀ i : I, {z : ZFSet // z ∈ insert ((f i : M) : ZFSet) ((f i : M) : ZFSet)}) →
        (U : Filter I).Germ M := fun t =>
      ((fun i => (⟨(t i).1, hmem i _ (t i).2⟩ : M)) : I → M)
    have hs : Small (Set.range φ) := small_range φ
    refine @small_subset _ (Set.range φ) _ ?_ hs
    intro y hy
    induction y using Filter.Germ.inductionOn with
    | _ g =>
      have hy' : ∀ᶠ i in (U : Filter I), ((g i : M) : ZFSet) ∈ ((f i : M) : ZFSet) :=
        Filter.Germ.liftRel_coe.1 hy
      refine ⟨fun i =>
        if h : ((g i : M) : ZFSet) ∈ ((f i : M) : ZFSet) then
          ⟨(g i : M), ZFSet.mem_insert_iff.2 (Or.inr h)⟩
        else ⟨(f i : M), ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩, ?_⟩
      refine Filter.Germ.coe_eq.2 ?_
      filter_upwards [hy'] with i hi
      apply Subtype.ext
      simp [hi]
