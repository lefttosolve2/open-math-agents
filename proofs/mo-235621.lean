import OMAStatements.S_mo_235621
import Mathlib

open OMA.S_mo_235621 Polynomial

namespace OMA.P_mo_235621

theorem part2(F V : Type) [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V)
    (hfree : Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T))) :
    TorsionIsDirectFactor T := by
  set N := Submodule.torsion F[X] (Module.AEval' T)
  obtain ⟨h, hh⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  have hh' : ∀ y, N.mkQ (h y) = y := fun y => LinearMap.congr_fun hh y
  refine ⟨LinearMap.range h, ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have h1 := hh' y
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hx] at h1
    rw [← h1, map_zero]
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨x - h (N.mkQ x), ?_, h (N.mkQ x), ⟨_, rfl⟩, by abel⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, hh', sub_self]

def T0 : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun x n := (n : ℚ) * x n
  map_add' x y := by ext n; simp [mul_add]
  map_smul' c x := by ext n; simp; ring

lemma aeval_T0 (p : ℚ[X]) : ∀ (x : ℕ → ℚ) (n : ℕ), (aeval T0 p) x n = p.eval (n : ℚ) * x n := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a x n; simp [Module.algebraMap_end_apply]
  · intro p q hp hq x n; simp [hp, hq, add_mul]
  · intro k a ih x n
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ih, aeval_X]
    simp [T0]; ring

lemma smul_T0 (p : ℚ[X]) (z : Module.AEval' T0) (n : ℕ) :
    (Module.AEval'.of T0).symm (p • z) n = p.eval (n : ℚ) * (Module.AEval'.of T0).symm z n := by
  rw [Module.AEval.of_symm_smul]
  exact aeval_T0 p _ n

theorem part1 : ¬ TorsionIsDirectFactor T0 := by
  rintro ⟨C, hC⟩
  set tors := Submodule.torsion ℚ[X] (Module.AEval' T0) with htors
  set φ := Module.AEval'.of T0 with hφ
  set π := C.projection tors hC.symm with hπ
  set e : Module.AEval' T0 := φ (fun _ => 1) with he
  have hnz : ∀ m : ℕ, (X - Polynomial.C (m : ℚ)) ∈ nonZeroDivisors ℚ[X] := fun m =>
    mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)
  have key : ∀ m : ℕ, φ.symm (π e) m = 0 := by
    intro m
    let y : ℕ → ℚ := fun n => if n = m then 0 else 1 / ((n : ℚ) - m)
    let δ : ℕ → ℚ := fun n => if n = m then 1 else 0
    have hdecomp : e = (X - Polynomial.C (m : ℚ)) • φ y + φ δ := by
      apply φ.symm.injective
      funext n
      rw [map_add, Pi.add_apply, smul_T0]
      simp only [he, hφ, LinearEquiv.symm_apply_apply, y, δ, eval_sub, eval_X, eval_C]
      by_cases hn : n = m
      · subst hn; simp
      · have : (n : ℚ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
        simp [hn]; field_simp
    have hδ : φ δ ∈ tors := by
      rw [htors, Submodule.mem_torsion_iff]
      refine ⟨⟨_, hnz m⟩, ?_⟩
      apply φ.symm.injective
      funext n
      rw [Submonoid.smul_def, smul_T0]
      simp only [hφ, LinearEquiv.symm_apply_apply, δ, eval_sub, eval_X, eval_C, map_zero, Pi.zero_apply]
      by_cases hn : n = m
      · subst hn; simp
      · simp [hn]
    have hπδ : π (φ δ) = 0 := (Submodule.projection_apply_eq_zero_iff _).2 hδ
    have : π e = (X - Polynomial.C (m : ℚ)) • π (φ y) := by
      rw [hdecomp, map_add, map_smul, hπδ, add_zero]
    rw [this, smul_T0]
    simp
  have hπe : π e = 0 := by
    apply φ.symm.injective
    funext m
    rw [key m, map_zero, Pi.zero_apply]
  have he_tors : e ∈ tors := (Submodule.projection_apply_eq_zero_iff _).1 hπe
  rw [htors, Submodule.mem_torsion_iff] at he_tors
  obtain ⟨⟨a, ha⟩, hae⟩ := he_tors
  have ha0 : a ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨a, ha⟩
  have hroot : ∀ n : ℕ, a.eval (n : ℚ) = 0 := by
    intro n
    have := congrArg (fun z => φ.symm z n) hae
    simp only [Submonoid.smul_def] at this
    rw [smul_T0] at this
    simpa [he, hφ] using this
  apply ha0
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℚ))
  · rintro _ ⟨n, rfl⟩; exact hroot n
  · exact Set.infinite_range_of_injective Nat.cast_injective

end OMA.P_mo_235621

theorem OMA.solution : type_of% @OMA.S_mo_235621.main :=
  ⟨⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, OMA.P_mo_235621.T0,
    OMA.P_mo_235621.part1⟩,
   fun F V _ _ _ T hfree => OMA.P_mo_235621.part2 F V T hfree⟩
