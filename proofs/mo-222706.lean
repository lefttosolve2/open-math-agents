import OMAStatements.S_mo_222706
import Mathlib

universe u

theorem OMA.cyc_of_C_222706 {R : Type u} [Ring R] {a b c d : R}
    (h1 : c * a = 1) (h2 : c * b = 0) (h3 : d * a = 0) (h4 : d * b = 1) :
    OMA.S_mo_222706.AllFiniteCyclic R := by
  intro M _ _ _
  classical
  have key : ∀ x y : M, ∃ z : M, x ∈ Submodule.span R {z} ∧ y ∈ Submodule.span R {z} := by
    intro x y
    refine ⟨a • x + b • y, ?_, ?_⟩
    · rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      rw [smul_add, smul_smul, smul_smul, h1, h2, one_smul, zero_smul, add_zero]
    · rw [Submodule.mem_span_singleton]
      refine ⟨d, ?_⟩
      rw [smul_add, smul_smul, smul_smul, h3, h4, one_smul, zero_smul, zero_add]
  have hS : ∀ S : Finset M, ∃ z : M, (S : Set M) ⊆ Submodule.span R {z} := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x S _ ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hxw, hzw⟩ := key x z
      refine ⟨w, ?_⟩
      have hle : Submodule.span R {z} ≤ Submodule.span R {w} := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hzw
      intro t ht
      rw [Finset.coe_insert, Set.mem_insert_iff] at ht
      rcases ht with rfl | ht
      · exact hxw
      · exact hle (hz ht)
  obtain ⟨S, hSspan⟩ := (Module.Finite.fg_top (R := R) (M := M))
  obtain ⟨z, hz⟩ := hS S
  refine ⟨z, ?_⟩
  rw [eq_top_iff, ← hSspan, Submodule.span_le]
  exact hz

theorem OMA.C_of_cyc_222706 {R : Type u} [Ring R] (h : OMA.S_mo_222706.AllFiniteCyclic R) :
    ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  obtain ⟨m, hm⟩ := h (R × R)
  have h10 : ((1 : R), (0 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
  have h01 : ((0 : R), (1 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
  rw [Submodule.mem_span_singleton] at h10 h01
  obtain ⟨c, hc⟩ := h10
  obtain ⟨d, hd⟩ := h01
  refine ⟨m.1, m.2, c, d, ?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.fst hc; simpa using this
  · have := congrArg Prod.snd hc; simpa using this
  · have := congrArg Prod.fst hd; simpa using this
  · have := congrArg Prod.snd hd; simpa using this

theorem OMA.ps_iff_C_222706 {R : Type u} [Ring R] :
    (∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ↔
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  constructor
  · rintro ⟨p, s, hps⟩
    have e1 := congrArg (fun φ : R × R →ₗ[R] R × R => φ ((1 : R), (0 : R))) hps
    have e2 := congrArg (fun φ : R × R →ₗ[R] R × R => φ ((0 : R), (1 : R))) hps
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e1 e2
    have hp : ∀ r : R, p r = (r * (p 1).1, r * (p 1).2) := by
      intro r
      have : p r = r • p 1 := by rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [this]; rfl
    rw [hp] at e1 e2
    refine ⟨(p 1).1, (p 1).2, s ((1 : R), (0 : R)), s ((0 : R), (1 : R)), ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst e1
    · exact congrArg Prod.snd e1
    · exact congrArg Prod.fst e2
    · exact congrArg Prod.snd e2
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨LinearMap.toSpanSingleton R (R × R) (a, b),
      LinearMap.coprod (LinearMap.toSpanSingleton R R c) (LinearMap.toSpanSingleton R R d), ?_⟩
    apply LinearMap.prod_ext
    · apply LinearMap.ext_ring
      simp [h1, h2]
    · apply LinearMap.ext_ring
      simp [h3, h4]

theorem OMA.hC_222706 (S : Type u) [Ring S] : OMA.S_mo_222706.AllFiniteCyclic S ↔
    ∃ a b c d : S, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  constructor
  · exact OMA.C_of_cyc_222706
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    exact OMA.cyc_of_C_222706 h1 h2 h3 h4

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  have hC := OMA.hC_222706
  refine ⟨(hC R).trans OMA.ps_iff_C_222706.symm, ?_⟩
  rw [hC R, hC Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, h1, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, h3, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, h2, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, h4, MulOpposite.op_one]
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨c.unop, d.unop, a.unop, b.unop, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.unop_mul, h1, MulOpposite.unop_one]
    · rw [← MulOpposite.unop_mul, h3, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, h2, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, h4, MulOpposite.unop_one]
