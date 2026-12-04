import OMAStatements.S_mo_222706

namespace OMA.X_mo_222706
open OMA.S_mo_222706

universe u

/-- Retract condition in terms of four ring elements. -/
def Cond (R : Type u) [Ring R] : Prop :=
  ∃ a b c d : R, a * c = 1 ∧ b * c = 0 ∧ a * d = 0 ∧ b * d = 1

theorem retract_iff (R : Type u) [Ring R] :
    (∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ↔ Cond R := by
  constructor
  · rintro ⟨p, s, hps⟩
    refine ⟨s (1, 0), s (0, 1), (p 1).1, (p 1).2, ?_, ?_, ?_, ?_⟩
    all_goals
      have h1 := LinearMap.congr_fun hps (1, 0)
      have h2 := LinearMap.congr_fun hps (0, 1)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    · have e : p (s (1, 0)) = s (1, 0) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1] at e
      have := congrArg Prod.fst e
      simpa using this.symm
    · have e : p (s (0, 1)) = s (0, 1) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [h2] at e
      have := congrArg Prod.fst e
      simpa using this.symm
    · have e : p (s (1, 0)) = s (1, 0) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1] at e
      have := congrArg Prod.snd e
      simpa using this.symm
    · have e : p (s (0, 1)) = s (0, 1) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [h2] at e
      have := congrArg Prod.snd e
      simpa using this.symm
  · rintro ⟨a, b, c, d, hac, hbc, had, hbd⟩
    refine ⟨LinearMap.toSpanSingleton R (R × R) (c, d),
      LinearMap.coprod (LinearMap.toSpanSingleton R R a) (LinearMap.toSpanSingleton R R b), ?_⟩
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.id_apply, smul_eq_mul, Prod.smul_mk]
    ext
    · simp only [add_mul, mul_assoc, hac, hbc, mul_one, mul_zero, add_zero]
    · simp only [add_mul, mul_assoc, had, hbd, mul_one, mul_zero, zero_add]

theorem cond_op (R : Type u) [Ring R] : Cond R → Cond Rᵐᵒᵖ := by
  rintro ⟨a, b, c, d, hac, hbc, had, hbd⟩
  refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b, ?_, ?_, ?_, ?_⟩
  · rw [← MulOpposite.op_mul, hac, MulOpposite.op_one]
  · rw [← MulOpposite.op_mul, had, MulOpposite.op_zero]
  · rw [← MulOpposite.op_mul, hbc, MulOpposite.op_zero]
  · rw [← MulOpposite.op_mul, hbd, MulOpposite.op_one]

theorem cond_unop (R : Type u) [Ring R] : Cond Rᵐᵒᵖ → Cond R := by
  rintro ⟨a, b, c, d, hac, hbc, had, hbd⟩
  refine ⟨c.unop, d.unop, a.unop, b.unop, ?_, ?_, ?_, ?_⟩
  · rw [← MulOpposite.unop_mul, hac, MulOpposite.unop_one]
  · rw [← MulOpposite.unop_mul, had, MulOpposite.unop_zero]
  · rw [← MulOpposite.unop_mul, hbc, MulOpposite.unop_zero]
  · rw [← MulOpposite.unop_mul, hbd, MulOpposite.unop_one]

theorem two_gen (R : Type u) [Ring R] (h : Cond R) (M : Type u) [AddCommGroup M] [Module R M]
    (x w : M) : ∃ z : M, Submodule.span R {z} = Submodule.span R {x} ⊔ Submodule.span R {w} := by
  obtain ⟨a, b, c, d, hac, hbc, had, hbd⟩ := h
  refine ⟨c • x + d • w, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
  · apply sup_le
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      rw [smul_add, smul_smul, smul_smul, hac, had, one_smul, zero_smul, add_zero]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨b, ?_⟩
      rw [smul_add, smul_smul, smul_smul, hbc, hbd, one_smul, zero_smul, zero_add]

theorem all_cyclic (R : Type u) [Ring R] (h : Cond R) : AllFiniteCyclic R := by
  intro M _ _ _
  have key : ∀ S : Finset M, ∃ z : M, Submodule.span R (S : Set M) = Submodule.span R {z} := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x S _ ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨z, hz⟩ := two_gen R h M x w
      refine ⟨z, ?_⟩
      rw [Finset.coe_insert, Submodule.span_insert, hw, hz]
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  obtain ⟨z, hz⟩ := key S
  exact ⟨z, hz ▸ hS⟩

theorem cyclic_cond (R : Type u) [Ring R] (h : AllFiniteCyclic R) : Cond R := by
  rw [← retract_iff]
  obtain ⟨m, hm⟩ := h (R × R)
  have h10 : ((1 : R), (0 : R)) ∈ Submodule.span R {m} := hm ▸ Submodule.mem_top
  have h01 : ((0 : R), (1 : R)) ∈ Submodule.span R {m} := hm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h10
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h01
  refine ⟨LinearMap.toSpanSingleton R (R × R) m,
    LinearMap.coprod (LinearMap.toSpanSingleton R R a) (LinearMap.toSpanSingleton R R b), ?_⟩
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.id_apply, smul_eq_mul, add_smul, mul_smul, ha, hb, Prod.smul_mk]
  ext <;> simp

end OMA.X_mo_222706

open OMA.X_mo_222706 in
theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  have e1 : OMA.S_mo_222706.AllFiniteCyclic R ↔ Cond R := ⟨cyclic_cond R, all_cyclic R⟩
  have e2 : OMA.S_mo_222706.AllFiniteCyclic Rᵐᵒᵖ ↔ Cond Rᵐᵒᵖ := ⟨cyclic_cond _, all_cyclic _⟩
  refine ⟨e1.trans (retract_iff R).symm, ?_⟩
  rw [e1, e2]
  exact ⟨cond_op R, cond_unop R⟩
