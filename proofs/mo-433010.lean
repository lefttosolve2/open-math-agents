import OMAStatements.S_mo_433010

namespace OMA.P_mo_433010

open OMA.S_mo_433010

theorem solution :
    ∀ {A : Type*} [NonUnitalCommRing A],
      let chars : Set (A → ZMod 2) := Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))
      IsClosed chars ∧ IsCompact chars ∧
        Function.Injective (fun f : A →ₙ+* ZMod 2 => {a : A | f a = 0}) := by
  intro A _
  dsimp only
  have hchars_eq :
      Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2)) =
      {g : A → ZMod 2 | g 0 = 0} ∩
      (⋂ a : A, ⋂ b : A, {g : A → ZMod 2 | g (a + b) = g a + g b}) ∩
      (⋂ a : A, ⋂ b : A, {g : A → ZMod 2 | g (a * b) = g a * g b}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨⟨f.map_zero, fun a b => f.map_add a b⟩, fun a b => f.map_mul a b⟩
    · rintro ⟨⟨h0, hadd⟩, hmul⟩
      exact ⟨{ toFun := g, map_zero' := h0, map_add' := hadd, map_mul' := hmul }, rfl⟩
  have hclosed : IsClosed (Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))) := by
    rw [hchars_eq]
    refine ((isClosed_eq (continuous_apply 0) continuous_const).inter ?_).inter ?_
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hadd : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) := continuous_of_discreteTopology
      have hpair : Continuous (fun g : A → ZMod 2 => (g a, g b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      exact isClosed_eq (continuous_apply (a + b)) (hadd.comp hpair)
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hmul : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 * p.2) := continuous_of_discreteTopology
      have hpair : Continuous (fun g : A → ZMod 2 => (g a, g b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      exact isClosed_eq (continuous_apply (a * b)) (hmul.comp hpair)
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro f g hfg
  ext a
  have hiff : f a = 0 ↔ g a = 0 := by
    have := Set.ext_iff.mp hfg a
    simpa only [Set.mem_setOf_eq] using this
  have h2 : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  exact h2 (f a) (g a) hiff

end OMA.P_mo_433010

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := OMA.P_mo_433010.solution
