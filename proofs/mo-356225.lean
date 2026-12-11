import OMAStatements.S_mo_356225

namespace OMA.P_mo_356225

open OMA.S_mo_356225

private lemma augIdeal_unit_eq_zero (x : augIdeal Unit) : x = 0 := by
  apply Subtype.ext
  change x.1 = 0
  have hx : augHom Unit x.1 = 0 := x.2
  have hsingle : x.1 = MonoidAlgebra.single () (x.1.coeff ()) := by
    ext
    simp [MonoidAlgebra.coeff_single]
  have haug : augHom Unit x.1 = x.1.coeff () := by
    conv_lhs => rw [hsingle]
    unfold augHom
    simp [MonoidAlgebra.lift_single]
  rw [haug] at hx
  rw [hsingle, hx, MonoidAlgebra.single_zero]

end OMA.P_mo_356225

theorem OMA.solution : type_of% @OMA.S_mo_356225.main := by
  intro hall
  let R := MonoidAlgebra ℤ Unit
  let J : Submodule Rᵐᵒᵖ R := ⊤
  have haug_flat : OMA.S_mo_356225.IsFlatRightModule R (OMA.S_mo_356225.augIdeal Unit) := by
    intro k m r _
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => ?_, fun j => j.elim0⟩
    simp [OMA.P_mo_356225.augIdeal_unit_eq_zero (m i)]
  have haug_fg : (OMA.S_mo_356225.augIdeal Unit).FG := by
    refine ⟨∅, ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty]
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => hx ▸ (OMA.S_mo_356225.augIdeal Unit).zero_mem,
      fun hx => congrArg Subtype.val (OMA.P_mo_356225.augIdeal_unit_eq_zero ⟨x, hx⟩)⟩
  have hJ_flat : OMA.S_mo_356225.IsFlatRightModule R J := by
    intro k m r hsum
    refine ⟨1, fun _ => ⟨1, trivial⟩, fun _ i => (m i).1, fun i => ?_, fun _ => ?_⟩
    · apply Subtype.ext
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change (m i).1 = 1 * (m i).1
      rw [one_mul]
    · have hval : (∑ i : Fin k, MulOpposite.op (r i) • m i).1 = 0 := congrArg Subtype.val hsum
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      exact hval
  have hJ_fg : J.FG := by
    refine ⟨{1}, ?_⟩
    rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op x, by change 1 * x = x; exact one_mul x⟩
  rcases hall Unit J haug_flat haug_fg hJ_flat hJ_fg with ⟨L, _, _, ⟨e⟩⟩
  have h1 := OMA.P_mo_356225.augIdeal_unit_eq_zero (e (⟨1, trivial⟩, 0))
  have h0 := OMA.P_mo_356225.augIdeal_unit_eq_zero (e (⟨0, trivial⟩, 0))
  have heq : ((⟨1, trivial⟩ : J), (0 : L)) = ((⟨0, trivial⟩ : J), (0 : L)) :=
    e.injective (h1.trans h0.symm)
  have h10 : (1 : R) = 0 := congrArg (fun p => p.1.1) heq
  exact one_ne_zero h10
