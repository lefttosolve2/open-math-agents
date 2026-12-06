import OMAReductions.R_Erdos697_erdos_697_parts_ii_R1

/-!
# Proof of `Erdos697.erdos_697.parts.ii.R1.H1`

Monotonicity of `Erdos697.δ m α` in `α`.
-/

theorem OMA.solution : OMA.R_Erdos697_erdos_697_parts_ii_R1.H1 := by
  intro m α β hαβ
  have hα := (Erdos697.density_exists m α).choose_spec
  have hβ := (Erdos697.density_exists m β).choose_spec
  apply Set.HasDensity.mono _ hα hβ
  intro n ⟨d, hmod, hIoo, hdvd⟩
  refine ⟨d, hmod, ⟨hIoo.1, lt_of_lt_of_le hIoo.2 ?_⟩, hdvd⟩
  apply Real.exp_le_exp.mpr
  by_cases hm0 : m = 0
  · subst hm0
    exfalso
    have h1 : d = 1 := Nat.modEq_zero_iff.mp hmod
    have h2 : 1 < d := by exact_mod_cast hIoo.1
    omega
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0) hαβ
