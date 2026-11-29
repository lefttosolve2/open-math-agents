import OMAStatements.S_mo_104523

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104523.main) := by
  intro hmain
  let σ : (Fin 8 → ℤ) ≃+ (Fin 8 → ℤ) :=
    ⟨⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩, neg_add⟩
  have hiso : ∀ x y, OMA.S_mo_104523.B (σ x) (σ y) = OMA.S_mo_104523.B x y := fun x y => by
    change dotProduct (-x) (Matrix.mulVec CartanMatrix.E₈ (-y)) =
      dotProduct x (Matrix.mulVec CartanMatrix.E₈ y)
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  obtain ⟨e, _⟩ := hmain σ neg_neg hiso
  have hsub : ∀ a : OMA.S_mo_104523.Lplus σ, a = 0 := fun ⟨x, hx⟩ =>
    Subtype.ext (funext fun i => by
      change -x - x = 0 at hx
      have hxi : -x i - x i = 0 := congrFun hx i
      change x i = 0
      omega)
  let u : OMA.S_mo_104523.Lminus σ := ⟨0, by change -(0 : Fin 8 → ℤ) + 0 = 0; simp⟩
  let v : OMA.S_mo_104523.Lminus σ := ⟨fun _ => 1, by change -(fun _ : Fin 8 => (1 : ℤ)) + (fun _ => 1) = 0; exact neg_add_cancel _⟩
  have huv : u = v := e.symm.injective ((hsub (e.symm u)).trans (hsub (e.symm v)).symm)
  have h01 : (0 : ℤ) = 1 := congrFun (congrArg Subtype.val huv) 0
  omega
