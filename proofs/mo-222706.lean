import OMAStatements.S_mo_222706

namespace OMA.P_mo_222706
open OMA.S_mo_222706

universe u

private lemma allFiniteCyclic_iff_retract (R : Type u) [Ring R] :
    AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
  constructor
  · intro hcyc
    have : Module.Finite R (R × R) := inferInstance
    obtain ⟨m, hm⟩ := hcyc (R × R)
    let p : R →ₗ[R] R × R := LinearMap.toSpanSingleton R (R × R) m
    have hsurj : Function.Surjective p := by
      intro x
      have hx : x ∈ Submodule.span R {m} := by rw [hm]; trivial
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨r, hr⟩
    obtain ⟨c, hc⟩ := hsurj (1, 0)
    obtain ⟨d, hd⟩ := hsurj (0, 1)
    let s : R × R →ₗ[R] R := (LinearMap.fst R R R).smulRight c + (LinearMap.snd R R R).smulRight d
    refine ⟨p, s, ?_⟩
    ext <;> simp [s, hc, hd]
  · rintro ⟨p, s, hps⟩ M _ _ hfin
    obtain ⟨S, hS⟩ := hfin.fg_top
    suffices hgen : ∀ (T : Finset M), ∃ m : M, Submodule.span R (T : Set M) ≤ Submodule.span R {m} by
      obtain ⟨m, hm⟩ := hgen S
      exact ⟨m, eq_top_iff.mpr (hS ▸ hm)⟩
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a T _ ih =>
      obtain ⟨b, hb⟩ := ih
      let q : R × R →ₗ[R] M := (LinearMap.fst R R R).smulRight a + (LinearMap.snd R R R).smulRight b
      refine ⟨q (p 1), ?_⟩
      rw [Finset.coe_insert, Submodule.span_le, Set.insert_subset_iff, ← Submodule.span_le]
      refine ⟨?_, hb.trans ?_⟩
      · have h1 : q (p (s (1, 0))) = a := by
          have := congrArg (fun f : R × R →ₗ[R] R × R => f (1, 0)) hps
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          rw [this]; simp [q]
        have h2 : s (1, 0) • q (p 1) = q (p (s (1, 0))) := by
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
        rw [← h1, ← h2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        have h1 : q (p (s (0, 1))) = b := by
          have := congrArg (fun f : R × R →ₗ[R] R × R => f (0, 1)) hps
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          rw [this]; simp [q]
        have h2 : s (0, 1) • q (p 1) = q (p (s (0, 1))) := by
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
        rw [← h1, ← h2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma retract_iff_elems (R : Type u) [Ring R] :
    (∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ↔
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  constructor
  · rintro ⟨p, s, hps⟩
    refine ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), ?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun f : R × R →ₗ[R] R × R => (f (1, 0)).1) hps
      have hp : p (s (1, 0)) = s (1, 0) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      simpa [hp] using h
    · have h := congrArg (fun f : R × R →ₗ[R] R × R => (f (1, 0)).2) hps
      have hp : p (s (1, 0)) = s (1, 0) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      simpa [hp] using h
    · have h := congrArg (fun f : R × R →ₗ[R] R × R => (f (0, 1)).1) hps
      have hp : p (s (0, 1)) = s (0, 1) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      simpa [hp] using h
    · have h := congrArg (fun f : R × R →ₗ[R] R × R => (f (0, 1)).2) hps
      have hp : p (s (0, 1)) = s (0, 1) • p 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      simpa [hp] using h
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    let p : R →ₗ[R] R × R := LinearMap.toSpanSingleton R (R × R) (a, b)
    let s : R × R →ₗ[R] R := (LinearMap.fst R R R).smulRight c + (LinearMap.snd R R R).smulRight d
    refine ⟨p, s, ?_⟩
    ext <;> simp [p, s, hca, hcb, hda, hdb]

theorem solution : ∀ (R : Type u) [Ring R],
    (AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ∧
    (AllFiniteCyclic R ↔ AllFiniteCyclic Rᵐᵒᵖ) := by
  intro R _
  refine ⟨allFiniteCyclic_iff_retract R, ?_⟩
  rw [allFiniteCyclic_iff_retract R, allFiniteCyclic_iff_retract Rᵐᵒᵖ,
    retract_iff_elems R, retract_iff_elems Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    exact ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b,
      by rw [← MulOpposite.op_mul, hca, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, hda, MulOpposite.op_zero],
      by rw [← MulOpposite.op_mul, hcb, MulOpposite.op_zero],
      by rw [← MulOpposite.op_mul, hdb, MulOpposite.op_one]⟩
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    exact ⟨MulOpposite.unop c, MulOpposite.unop d, MulOpposite.unop a, MulOpposite.unop b,
      by rw [← MulOpposite.unop_mul, hca, MulOpposite.unop_one],
      by rw [← MulOpposite.unop_mul, hda, MulOpposite.unop_zero],
      by rw [← MulOpposite.unop_mul, hcb, MulOpposite.unop_zero],
      by rw [← MulOpposite.unop_mul, hdb, MulOpposite.unop_one]⟩

end OMA.P_mo_222706

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := OMA.P_mo_222706.solution
