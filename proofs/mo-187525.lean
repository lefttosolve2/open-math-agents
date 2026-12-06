import OMAStatements.S_mo_187525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, _, H⟩ := h 1 one_pos
  have hP : ∀ b : Bool,
      OMA.S_mo_187525.HasMonochromaticPartition (fun _ _ : Fin 1 => b) 1 := by
    intro b
    refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
    · intro r
      exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
    · intro i j
      exact ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun y _ => Subsingleton.elim _ _⟩
    · intros
      rfl
  have hn : ⌊Real.rpow 2 (Real.rpow (Real.logb 2 ((1 : ℕ) : ℝ)) c)⌋₊ = 1 := by
    have e : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
    simp only [e, Nat.cast_one, Real.logb_one, Real.zero_rpow hc.ne', Real.rpow_zero,
      Nat.floor_one]
  have H1 := H 1 one_pos
  simp only [OMA.S_mo_187525.HasUniversalHost] at H1
  obtain ⟨A, k, _, _, hU⟩ := H1
  obtain ⟨r1, c1, _, _, e1⟩ := hU _ (hP true)
  obtain ⟨r2, c2, _, _, e2⟩ := hU _ (hP false)
  have hs : ∀ a b : Fin ⌊Real.rpow 2 (Real.rpow (Real.logb 2 ((1 : ℕ) : ℝ)) c)⌋₊, a = b := by
    intro a b
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  have a1 : A (r1 0) (c1 0) = true := e1 0 0
  have a2 : A (r2 0) (c2 0) = false := e2 0 0
  rw [hs (r1 0) (r2 0), hs (c1 0) (c2 0), a2] at a1
  exact Bool.noConfusion a1
