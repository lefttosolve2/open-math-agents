import OMAStatements.S_mo_299087
open OMA.S_mo_299087
namespace OMAAux_S_mo_299087

theorem main_aux : IsOpen X ∧ X.Nonempty ∧
    ∃ ω : V → V [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ p v w, ω p ![v,w] = v.1*w.2 - v.2*w.1) ∧ Differentiable ℂ ω ∧
      (∀ p, extDeriv ω p = 0) ∧
      (∀ p v, (∀ w, ω p ![v,w] = 0) → v = 0) ∧
      (∀ a ∈ disk, {p ∈ X | p.1 = a} = (fun z : ℂ => (a,z)) '' disk) ∧
      (∀ a z : ℂ, HasFDerivAt (fun t : ℂ => (a,t)) (ContinuousLinearMap.inr ℂ ℂ ℂ) z) ∧
      (∀ p : V, HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) p) ∧
      (∀ p ∈ X, ∀ v : V, (∀ w : V, w.1 = 0 → ω p ![v,w] = 0) ↔ v.1 = 0) ∧
      (∀ f : ℂ → V, Differentiable ℂ f → Set.range f ⊆ X → ∀ z, f z = f 0)  := by
  let m : MultilinearMap ℂ (fun _ : Fin 2 => ℂ × ℂ) ℂ :=
    { toFun := fun u => (u 0).1 * (u 1).2 - (u 0).2 * (u 1).1
      map_update_add' := by
        intro _ u i x y
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> simp [Function.update_apply] <;> ring
      map_update_smul' := by
        intro _ u i c x
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> simp [Function.update_apply] <;> ring }
  have hmc : Continuous m := by
    show Continuous (fun u : Fin 2 → ℂ × ℂ => (u 0).1 * (u 1).2 - (u 0).2 * (u 1).1)
    fun_prop
  let am : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
    { toMultilinearMap := m
      cont := hmc
      map_eq_zero_of_eq' := by
        intro u i j h hij
        have h01 : u 0 = u 1 := by
          have hi : i = 0 ∨ i = 1 := by omega
          have hj : j = 0 ∨ j = 1 := by omega
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact absurd rfl hij
          · exact h
          · exact h.symm
          · exact absurd rfl hij
        show (u 0).1 * (u 1).2 - (u 0).2 * (u 1).1 = 0
        rw [h01]; ring }
  have ham : ∀ v w : ℂ × ℂ, am ![v, w] = v.1 * w.2 - v.2 * w.1 := fun v w => rfl
  have hX : IsOpen X := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ disk := by simp [disk]
  refine ⟨hX, ⟨(0, 0), h0, h0⟩, fun _ => am, fun _ v w => ham v w, differentiable_const _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · intro p v h
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    simp only [ham] at h1 h2
    simp at h1 h2
    exact Prod.ext h1 h2
  · intro a ha
    ext ⟨u, z⟩
    constructor
    · rintro ⟨⟨_, hz⟩, h⟩
      simp only at h
      exact ⟨z, hz, by rw [h]⟩
    · rintro ⟨w, hw, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      exact ⟨⟨ha, hw⟩, rfl⟩
  · intro a z
    exact hasFDerivAt_prodMk_right a z
  · intro p
    exact hasFDerivAt_fst
  · intro p _ v
    simp only [ham]
    constructor
    · intro h
      have := h (0, 1) rfl
      simpa using this
    · intro hv w hw
      rw [hv, hw]; ring
  · intro f hf hr z
    have hb : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ z, g z ∈ disk) → g z = g 0 := by
      intro g hg hgd
      apply hg.apply_eq_apply_of_bounded
      apply Bornology.IsBounded.subset (Metric.isBounded_ball (x := (0:ℂ)) (r := 1))
      rintro _ ⟨w, rfl⟩
      exact hgd w
    apply Prod.ext
    · exact hb (fun z => (f z).1) hf.fst (fun w => (hr ⟨w, rfl⟩).1)
    · exact hb (fun z => (f z).2) hf.snd (fun w => (hr ⟨w, rfl⟩).2)
end OMAAux_S_mo_299087

theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by exact @OMAAux_S_mo_299087.main_aux
