import OMAStatements.S_mo_512051

theorem OMA.solution : type_of% @OMA.S_mo_512051.main := by
  intro n N _ r M hgen hrel hdet
  classical
  let ψ : (Fin N → ℤ) →+ Additive (ZMod n)ˣ :=
    { toFun := fun e => Additive.ofMul (∏ i, r i ^ e i)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; rfl }
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨e, he⟩ := hgen (Additive.toMul y)
    exact ⟨e, congrArg Additive.ofMul he⟩
  have hL : ψ.ker.index = n.totient := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
    change Nat.card (ZMod n)ˣ = _
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let Hsp : Submodule ℤ (Fin N → ℤ) := Submodule.span ℤ (Set.range M)
  have hidx := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin N)) Hsp (Module.Basis.span hli)
  have hcomp : ((↑) ∘ Module.Basis.span hli : Fin N → Fin N → ℤ) = fun i => M i :=
    funext (Module.Basis.coe_span_apply hli)
  have hdetM : (Pi.basisFun ℤ (Fin N)).det (fun i => M i) = M.det := by
    rw [Pi.basisFun_det]; rfl
  rw [hcomp, hdetM] at hidx
  have hle' : Hsp ≤ ψ.ker.toIntSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact congrArg Additive.ofMul (hrel j)
  have hle : Hsp.toAddSubgroup ≤ ψ.ker := hle'
  have hdvd := AddSubgroup.index_dvd_of_le hle
  have hH : Hsp.toAddSubgroup.index = M.det.natAbs := by rw [hidx]; rfl
  rw [hL, hH] at hdvd
  exact Int.natCast_dvd.mpr hdvd

