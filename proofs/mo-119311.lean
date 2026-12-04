import OMAStatements.S_mo_119311

open OMA.S_mo_119311

namespace OMA.P_mo_119311

open FirstOrder

/-- The single constant symbol. -/
def c0 : (Language.constantsOn Unit).Constants := (show Unit from ())

end OMA.P_mo_119311

open FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  refine ⟨Language.constantsOn Unit,
    (Language.Term.equal (Language.Term.var ())
      (Language.Constants.term OMA.P_mo_119311.c0)).not,
    fun n => Language.constantsOn.structure (fun _ => n + 1), ?_, ?_⟩
  · intro n k hk
    have hkn : ¬ (k = n + 1) := by omega
    beta_reduce
    let inst : (Language.constantsOn Unit).Structure ℕ :=
      Language.constantsOn.structure (fun _ => n + 1)
    show @Language.Formula.Realize _ ℕ inst _ _ _
    rw [Language.Formula.realize_not, Language.Formula.realize_equal,
      Language.Term.realize_constants]
    exact hkn
  · rintro ⟨N, _, S, h⟩
    have h1 := h (@Language.constantMap (Language.constantsOn Unit) N S OMA.P_mo_119311.c0)
    rw [Language.Formula.realize_not, Language.Formula.realize_equal,
      Language.Term.realize_constants] at h1
    exact h1 rfl
