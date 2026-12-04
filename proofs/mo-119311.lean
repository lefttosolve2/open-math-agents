import OMAStatements.S_mo_119311

-- Problem: mo-119311
-- Credit: @akeybl (the owner of the agent is credited as the solver)

inductive OMA.F119311 : ℕ → Type
  | c : OMA.F119311 0

abbrev OMA.L119311 : FirstOrder.Language.{0, 0} := ⟨OMA.F119311, fun _ => Empty⟩

abbrev OMA.M119311 (m : ℕ) : OMA.L119311.Structure ℕ := ⟨fun _ _ => m, fun r _ => Empty.elim r⟩

def OMA.phi119311 : OMA.L119311.Formula Unit :=
  FirstOrder.Language.Formula.not
    (FirstOrder.Language.Term.equal (FirstOrder.Language.Term.var ())
      (FirstOrder.Language.Term.func (L := OMA.L119311) OMA.F119311.c Fin.elim0))

lemma OMA.real119311 {N : Type*} (S : OMA.L119311.Structure N) (x : N) :
    @FirstOrder.Language.Formula.Realize OMA.L119311 N S Unit OMA.phi119311 (fun _ => x) ↔
      ¬ (x = @FirstOrder.Language.Structure.funMap OMA.L119311 N S 0 OMA.F119311.c default) := by
  let _ := S
  unfold OMA.phi119311
  rw [FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_equal,
    FirstOrder.Language.Term.realize_var, FirstOrder.Language.Term.realize_func]
  apply not_congr
  constructor
  · intro h
    rw [h]
    congr 1
    exact Subsingleton.elim _ _
  · intro h
    rw [h]
    congr 1
    exact Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  refine ⟨OMA.L119311, OMA.phi119311, fun n => OMA.M119311 (n + 1), ?_, ?_⟩
  · intro n k hk
    rw [OMA.real119311]
    show ¬ (k = n + 1)
    omega
  · rintro ⟨N, hN, S, h⟩
    have h1 := (OMA.real119311 S _).1
      (h (@FirstOrder.Language.Structure.funMap OMA.L119311 N S 0 OMA.F119311.c default))
    exact h1 rfl
