import OMAStatements.S_mo_356603
import Mathlib

/-! Proof (of the negated claim), following Goodwillie's remark that every map out of a point is
monic in `hTop`. Take `X` a point, `Y = ℚ` (lifted to universe `u`) and `i` the inclusion of `0`.
The cancellation hypothesis holds since all maps into a point are equal. Suppose
`Y ≃ X ⊕ W` in `hTop` via `e`, `r` with `e ∘ i ≃ inl`.
* Homotopies into `ℚ` are constant (paths in a totally disconnected space are constant), so
  `r ∘ e = id` and `e` is injective.
* The path from `e 0` to `inl *` stays in one summand (the `isLeft` indicator is locally constant),
  so `e 0 ∈ range inl`.
* Hence `e⁻¹ (range inl) = {0}` (injectivity, `X` a point), an open set; but `{0}` is not open in
  `ℚ`. -/

universe u

theorem OMA.P356603.aux : type_of% @OMA.S_mo_356603.main.{u} := by
  intro h
  let X : TopCat.{u} := TopCat.of PUnit.{u+1}
  let Y : TopCat.{u} := TopCat.of (ULift.{u} ℚ)
  let y0 : Y := ULift.up (0 : ℚ)
  let i : ContinuousMap X Y := ContinuousMap.const X y0
  have hmono : ∀ (Z : TopCat.{u}) (f g : ContinuousMap Z X),
      ContinuousMap.Homotopic (i.comp f) (i.comp g) → ContinuousMap.Homotopic f g := by
    intro Z f g _
    have hfg : f = g := by
      ext z
    exact hfg ▸ ContinuousMap.Homotopic.refl f
  obtain ⟨W, e, r, hre, -, hei⟩ := h X Y i hmono
  have hre' : r.comp e = ContinuousMap.id Y := by
    obtain ⟨F⟩ := hre
    ext a
    have hc : Continuous (fun t : unitInterval => ULift.down (F (t, a))) :=
      continuous_uliftDown.comp (F.continuous.comp (continuous_id.prodMk continuous_const))
    have hs := (isPreconnected_range hc).subsingleton (Set.mem_range_self 0)
      (Set.mem_range_self 1)
    simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] at hs
    exact hs
  have hinj : Function.Injective e := by
    intro a b hab
    have ha : r (e a) = a := congrArg (fun φ => φ a) hre'
    have hb : r (e b) = b := congrArg (fun φ => φ b) hre'
    rw [← ha, ← hb, hab]
  have hleft : (e y0).isLeft = true := by
    obtain ⟨G⟩ := hei
    have hL : Continuous (fun s : X ⊕ W => s.isLeft) :=
      continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩
    have hc : Continuous (fun t : unitInterval => (G (t, PUnit.unit)).isLeft) :=
      hL.comp (G.continuous.comp (continuous_id.prodMk continuous_const))
    have hs := (isPreconnected_range hc).subsingleton (Set.mem_range_self 0)
      (Set.mem_range_self 1)
    simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] at hs
    simpa [i] using hs
  obtain ⟨x0, hx0⟩ : ∃ x0, e y0 = Sum.inl x0 := by
    cases h' : e y0 with
    | inl x' => exact ⟨x', rfl⟩
    | inr w => rw [h'] at hleft; simp at hleft
  have hopen : IsOpen (e ⁻¹' Set.range Sum.inl) := isOpen_range_inl.preimage e.continuous
  have hS : e ⁻¹' Set.range Sum.inl = {y0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx⟩
      apply hinj
      rw [← hx, hx0]
    · rintro rfl
      exact ⟨x0, hx0.symm⟩
  rw [hS] at hopen
  have h0 : IsOpen ({(0 : ℚ)} : Set ℚ) := by
    have := hopen.preimage continuous_uliftUp
    convert this using 1
    ext q
    simp [y0, ULift.ext_iff]
  exact not_isOpen_singleton (0 : ℚ) h0

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := OMA.P356603.aux
