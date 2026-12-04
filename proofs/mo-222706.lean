import OMAStatements.S_mo_222706
import Mathlib

universe u

-- Element form of the condition: a rank-two free module is a summand of the regular module.
def OMA.mo222706E (R : Type u) [Ring R] : Prop :=
  ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1

theorem OMA.mo222706_lemA (R : Type u) [Ring R] :
    (∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ↔
      OMA.mo222706E R := by
  constructor
  · rintro ⟨p, s, h⟩
    have hp : ∀ r : R, p r = (r * (p 1).1, r * (p 1).2) := by
      intro r
      have h0 : p r = r • p 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h0]
      rfl
    have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [hp] at h1 h2
    refine ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), ?_, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h2
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨(LinearMap.toSpanSingleton R R a).prod (LinearMap.toSpanSingleton R R b),
      (LinearMap.toSpanSingleton R R c).coprod (LinearMap.toSpanSingleton R R d), ?_⟩
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Pi.prod,
      LinearMap.toSpanSingleton_apply, smul_eq_mul, LinearMap.id_apply]
    ext
    · simp [add_mul, mul_assoc, h1, h3]
    · simp [add_mul, mul_assoc, h2, h4]

theorem OMA.mo222706_lemB (R : Type u) [Ring R] :
    OMA.S_mo_222706.AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (R × R)
    have h1 : ((1 : R), (0 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
    have h2 : ((0 : R), (1 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h2
    refine ⟨LinearMap.toSpanSingleton R (R × R) m,
      (LinearMap.toSpanSingleton R R c).coprod (LinearMap.toSpanSingleton R R d), ?_⟩
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      smul_eq_mul, LinearMap.id_apply]
    rw [add_smul, mul_smul, mul_smul, hc, hd]
    ext <;> simp
  · rintro ⟨p, s, h⟩
    have hsurj : Function.Surjective p := fun z => ⟨s z, LinearMap.congr_fun h z⟩
    intro M _ _ _
    have key : ∀ N : Submodule R M, N.FG → ∃ m : M, Submodule.span R {m} = N := by
      intro N hN
      induction N, hN using Submodule.fg_induction with
      | singleton x => exact ⟨x, rfl⟩
      | sup N₁ N₂ hN₁ hN₂ ih₁ ih₂ =>
        obtain ⟨m₁, rfl⟩ := ih₁
        obtain ⟨m₂, rfl⟩ := ih₂
        have hq : ∀ z : R × R,
            ((LinearMap.toSpanSingleton R M m₁).coprod (LinearMap.toSpanSingleton R M m₂)) z
              = z.1 • m₁ + z.2 • m₂ := by
          intro z
          simp [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
        refine ⟨((LinearMap.toSpanSingleton R M m₁).coprod
          (LinearMap.toSpanSingleton R M m₂)) (p 1), ?_⟩
        have hr : ∀ r : R, r • ((LinearMap.toSpanSingleton R M m₁).coprod
            (LinearMap.toSpanSingleton R M m₂)) (p 1)
            = ((LinearMap.toSpanSingleton R M m₁).coprod
              (LinearMap.toSpanSingleton R M m₂)) (p r) := by
          intro r
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
        apply le_antisymm
        · rw [Submodule.span_le, Set.singleton_subset_iff, hq]
          exact Submodule.add_mem_sup
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        · apply sup_le
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            obtain ⟨r, hr1⟩ := hsurj (1, 0)
            refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
            rw [hr, hr1, hq]
            simp
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            obtain ⟨r, hr1⟩ := hsurj (0, 1)
            refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
            rw [hr, hr1, hq]
            simp
    exact key ⊤ Module.Finite.fg_top

theorem OMA.mo222706_lemC (R : Type u) [Ring R] :
    OMA.mo222706E R ↔ OMA.mo222706E Rᵐᵒᵖ := by
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b,
      ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, h1, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, h3, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, h2, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, h4, MulOpposite.op_one]
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    refine ⟨MulOpposite.unop c, MulOpposite.unop d, MulOpposite.unop a, MulOpposite.unop b,
      ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.unop_mul, h1, MulOpposite.unop_one]
    · rw [← MulOpposite.unop_mul, h3, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, h2, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, h4, MulOpposite.unop_one]

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  exact ⟨OMA.mo222706_lemB R,
    (OMA.mo222706_lemB R).trans ((OMA.mo222706_lemA R).trans ((OMA.mo222706_lemC R).trans
      ((OMA.mo222706_lemA Rᵐᵒᵖ).symm.trans (OMA.mo222706_lemB Rᵐᵒᵖ).symm)))⟩
