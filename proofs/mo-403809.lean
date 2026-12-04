import OMAStatements.S_mo_403809

open OMA.S_mo_403809 Tropical Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  classical
  intro A S _ _ _ _ _ _ _ _ f
  let ext (x : WithTop A) : S := x.recTopCoe 0 f
  have atTop' : ext ⊤ = 0 := rfl
  have atCoe (a : A) : ext (a : WithTop A) = f a := rfl
  have alg : Admissible f ↔ ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a := by
    constructor
    · rintro ⟨h0,hm,ha⟩
      have prod (x y : WithTop A) : ext (x+y) = ext x * ext y := by
        induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
          simp [atTop',atCoe,← WithTop.coe_add,hm]
      have plus (x y : WithTop A) : ext (min x y) = ext x + ext y := by
        induction x using WithTop.recTopCoe with
        | top => simp [atTop']
        | coe a =>
          induction y using WithTop.recTopCoe with
          | top => simp [atTop']
          | coe b =>
            rcases le_total a b with h|h
            · rw [min_eq_left (WithTop.coe_le_coe.mpr h),atCoe,atCoe]
              exact (ha a b h).symm
            · rw [min_eq_right (WithTop.coe_le_coe.mpr h),atCoe,atCoe,add_comm]
              exact (ha b a h).symm
      let F : Tropical (WithTop A) →+* S :=
        { toFun := fun x => ext (untrop x)
          map_zero' := rfl
          map_one' := h0
          map_mul' := fun x y => prod _ _
          map_add' := fun x y => plus _ _ }
      refine ⟨F,atCoe,?_⟩
      intro G hg
      apply RingHom.ext
      intro x
      rw [← trop_untrop x]
      generalize untrop x = z
      induction z using WithTop.recTopCoe with
      | top => simp
      | coe a => exact hg a
    · rintro ⟨F,hF,_⟩
      refine ⟨?_,?_,?_⟩
      · rw [← hF]; exact F.map_one
      · intro a b
        rw [← hF, ← hF, ← hF, WithTop.coe_add,trop_add,map_mul]
      · intro a b hab
        rw [← hF,← hF,← map_add,← trop_min,min_eq_left (WithTop.coe_le_coe.mpr hab)]
  refine ⟨alg, ?_⟩
  constructor
  · rintro ⟨had,hcont,hlim⟩
    obtain ⟨F,hF,hu⟩ := alg.mp had
    refine ⟨F,⟨hF,?_⟩,fun G hG => hu G hG.1⟩
    apply continuous_iff_continuousAt.mpr
    intro z
    induction z using WithTop.recTopCoe with
    | coe a =>
      change Tendsto _ (𝓝 (a : WithTop A)) _
      rw [WithTop.nhds_coe,tendsto_map'_iff]
      simpa only [Function.comp_def,hF] using (hcont.continuousAt (x:=a)).tendsto
    | top =>
      change Tendsto (fun z : WithTop A => F (trop z)) (𝓝 ⊤) (𝓝 (F (trop ⊤)))
      rw [trop_top,map_zero]
      intro s hs
      obtain ⟨a,ha⟩ := eventually_atTop.mp (hlim hs)
      change ∀ᶠ z : WithTop A in 𝓝 ⊤, F (trop z) ∈ s
      filter_upwards [Ioi_mem_nhds (WithTop.coe_lt_top a)] with z hz
      induction z using WithTop.recTopCoe with
      | top => simpa using mem_of_mem_nhds hs
      | coe b => exact (hF b) ▸ ha b (WithTop.coe_lt_coe.mp hz).le
  · rintro ⟨F,⟨hF,hc⟩,_⟩
    have had : Admissible f := by
      apply alg.mpr
      refine ⟨F,hF,?_⟩
      intro G hG
      apply RingHom.ext
      intro x
      rw [← trop_untrop x]
      generalize untrop x = z
      induction z using WithTop.recTopCoe with
      | top => simp
      | coe a => exact (hG a).trans (hF a).symm
    refine ⟨had,?_,?_⟩
    · simpa only [Function.comp_def,hF] using hc.comp WithTop.continuous_coe
    · simpa only [Function.comp_def,hF,trop_top,map_zero] using
        (hc.continuousAt (x:=⊤)).tendsto.comp WithTop.tendsto_coe_atTop
