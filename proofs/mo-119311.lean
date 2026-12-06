import OMAStatements.S_mo_119311

open FirstOrder
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let L := Language.constantsOn Unit
  let c : L.Constants := ()
  let φ : L.Formula Unit := ((Language.Term.var (Sum.inl ())).bdEqual c.term).not
  let M (n : ℕ) := Language.constantsOn.structure (fun _ : Unit => n + 1)
  refine ⟨L, φ, M, ?_, ?_⟩
  · intro n k hk
    change k ≠ n + 1
    omega
  · rintro ⟨N, _, S, h⟩
    have hc := h (@Language.Structure.funMap L N S 0 c Fin.elim0)
    apply hc
    change @Language.Structure.funMap L N S 0 c Fin.elim0 =
      @Language.Structure.funMap L N S 0 c _
    congr
    funext i
    exact Fin.elim0 i
