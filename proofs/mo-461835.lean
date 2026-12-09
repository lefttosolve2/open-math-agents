import OMAStatements.S_mo_461835

open OMA.S_mo_461835

/-!
Proof of `mo-461835`: joint smoothness, initial condition, and ODE derivative for
the explicit linear flow `flow a (t, y₀) = exp (a * t) * y₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461835.main := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_const.mul contDiff_fst).exp).mul contDiff_snd
  · intro y₀
    simp [flow]
  · intro t y₀
    have hd :
        HasDerivAt (fun s => flow a (s, y₀))
          (Real.exp (a * t) * (a * 1) * y₀) t :=
      (((hasDerivAt_id t).const_mul a).exp).mul_const y₀
    have heq :
        Real.exp (a * t) * (a * 1) * y₀ = a * flow a (t, y₀) := by
      simp only [flow]
      ring
    exact heq ▸ hd
