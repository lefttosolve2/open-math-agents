import OMAStatements.S_mo_119311

open FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let L := constantsOn Unit
  let c : L.Constants := ()
  let φ : L.Formula Unit := ((Term.var ()).equal c.term).not
  let M (n : ℕ) : L.Structure ℕ := constantsOn.structure (fun _ : Unit => n+1)
  refine ⟨L, φ, M, ?_, ?_⟩
  · intro n k hk
    letI := M n
    change φ.Realize (fun _ => k)
    simp only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_constants, Term.realize_var]
    change k ≠ n+1
    omega
  · rintro ⟨N, hN, S, hall⟩
    letI : L.Structure N := S
    have h := hall (c : N)
    change φ.Realize (fun _ => (c : N)) at h
    simpa only [φ, Formula.realize_not, Formula.realize_equal, Term.realize_var, Term.realize_constants, not_true_eq_false] using h
