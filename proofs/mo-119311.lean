import OMAStatements.S_mo_119311
import Mathlib

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  refine ⟨Language.constantsOn Unit,
    Language.Formula.not (Language.Term.equal (Language.Term.var ()) (Language.Constants.term (L := Language.constantsOn Unit) ())),
    fun n => Language.constantsOn.structure (fun _ => n+1), ?_, ?_⟩
  · intro n k hk
    simp only [Language.Formula.realize_not, Language.Formula.realize_equal, Language.Term.realize_var]
    show ¬ (k = n + 1)
    omega
  · rintro ⟨N, _, S, h⟩
    have := h ((Language.Constants.term (L := Language.constantsOn Unit) () : (Language.constantsOn Unit).Term Empty).realize (fun e => e.elim))
    simp only [Language.Formula.realize_not, Language.Formula.realize_equal, Language.Term.realize_var] at this
    apply this
    simp only [Language.Constants.term, Language.Term.realize]
    congr
    funext i
    exact i.elim0
