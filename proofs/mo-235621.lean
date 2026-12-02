import OMAStatements.S_mo_235621
import Mathlib

open OMA.S_mo_235621 Polynomial

/-- The diagonal operator with eigenvalues `0, 1, 2, ...` on rational sequences. -/
def OMA.T235621 : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun v := fun n => (n : ℚ) * v n
  map_add' v w := by
    funext n
    simp [mul_add]
  map_smul' c v := by
    funext n
    simp [mul_left_comm]

theorem OMA.pow235621 (k : ℕ) (v : ℕ → ℚ) (n : ℕ) :
    (OMA.T235621 ^ k) v n = (n : ℚ) ^ k * v n := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    show (n : ℚ) ^ k * ((n : ℚ) * v n) = (n : ℚ) ^ (k + 1) * v n
    ring

theorem OMA.aeval235621 (p : ℚ[X]) (v : ℕ → ℚ) (n : ℕ) :
    (Polynomial.aeval OMA.T235621 p) v n = p.eval (n : ℚ) * v n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, Polynomial.eval_add, add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Pi.smul_apply, OMA.pow235621, smul_eq_mul]
    ring

theorem OMA.co235621 (p : ℚ[X]) (x : Module.AEval' OMA.T235621) (n : ℕ) :
    (Module.AEval'.of OMA.T235621).symm (p • x) n
      = p.eval (n : ℚ) * (Module.AEval'.of OMA.T235621).symm x n := by
  rw [Module.AEval.of_symm_smul]
  exact OMA.aeval235621 p _ n

theorem OMA.solution : type_of% @OMA.S_mo_235621.main := by
  constructor
  · refine ⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, OMA.T235621, ?_⟩
    rintro ⟨K, hK⟩
    obtain ⟨e, he⟩ : ∃ e : (ℕ → ℚ) ≃ₗ[ℚ] Module.AEval' OMA.T235621,
        e = Module.AEval'.of OMA.T235621 := ⟨_, rfl⟩
    have hco : ∀ (p : ℚ[X]) (x : Module.AEval' OMA.T235621) (n : ℕ),
        e.symm (p • x) n = p.eval (n : ℚ) * e.symm x n := by
      intro p x n
      rw [he]
      exact OMA.co235621 p x n
    have hall : ∀ x : Module.AEval' OMA.T235621,
        ∃ t ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.T235621), ∃ c ∈ K, t + c = x := by
      intro x
      have hx : x ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.T235621) ⊔ K := by
        rw [hK.sup_eq_top]
        exact Submodule.mem_top
      exact Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, htc⟩ := hall (e fun _ => 1)
    have hcm : ∀ m : ℕ, e.symm c m = 0 := by
      intro m
      obtain ⟨t', ht', c', hc', htc'⟩ :=
        hall (e fun n => if n = m then 0 else ((n : ℚ) - m)⁻¹)
      have hind : e (fun n => if n = m then (1 : ℚ) else 0)
          ∈ Submodule.torsion ℚ[X] (Module.AEval' OMA.T235621) := by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨X - C (m : ℚ), mem_nonZeroDivisors_of_ne_zero (Polynomial.X_sub_C_ne_zero _)⟩, ?_⟩
        show (X - C (m : ℚ)) • e (fun n => if n = m then (1 : ℚ) else 0) = 0
        apply e.symm.injective
        funext n
        rw [hco, e.symm_apply_apply, map_zero]
        by_cases hn : n = m
        · simp [hn]
        · simp [hn]
      have hw : (X - C (m : ℚ)) • e (fun n => if n = m then 0 else ((n : ℚ) - m)⁻¹)
          = e (fun _ => 1) - e (fun n => if n = m then (1 : ℚ) else 0) := by
        apply e.symm.injective
        funext n
        rw [hco, map_sub, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Pi.sub_apply]
        by_cases hn : n = m
        · simp [hn]
        · have hnm : (n : ℚ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
          simp [hn, hnm]
      rw [← htc', smul_add, ← htc] at hw
      have hkey : c - (X - C (m : ℚ)) • c' = 0 := by
        apply Submodule.disjoint_def.1 hK.disjoint
        · have hid : c - (X - C (m : ℚ)) • c'
              = (X - C (m : ℚ)) • t' + (e (fun n => if n = m then (1 : ℚ) else 0) - t) := by
            have h1 : c = (X - C (m : ℚ)) • t' + (X - C (m : ℚ)) • c'
                + e (fun n => if n = m then (1 : ℚ) else 0) - t := by
              rw [hw]
              abel
            conv_lhs => rw [h1]
            abel
          rw [hid]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ ht') (Submodule.sub_mem _ hind ht)
        · exact Submodule.sub_mem _ hc (Submodule.smul_mem _ _ hc')
      have hc2 : c = (X - C (m : ℚ)) • c' := sub_eq_zero.1 hkey
      rw [hc2, hco]
      simp
    have hc0 : c = 0 := by
      apply e.symm.injective
      funext m
      rw [map_zero]
      exact hcm m
    rw [hc0, add_zero] at htc
    rw [htc] at ht
    obtain ⟨⟨p, hp⟩, hpu⟩ := (Submodule.mem_torsion_iff _).1 ht
    have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
    have hroots : ∀ n : ℕ, p.eval (n : ℚ) = 0 := by
      intro n
      have h1 : p • e (fun _ => (1 : ℚ)) = 0 := hpu
      have h2 := hco p (e fun _ => 1) n
      rw [h1, map_zero, e.symm_apply_apply] at h2
      simpa using h2.symm
    exact hp0 (Polynomial.eq_zero_of_infinite_isRoot p
      (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective hroots))
  · intro F V _ _ _ T hfree
    haveI := hfree
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Submodule.mkQ (Submodule.torsion F[X] (Module.AEval' T))) LinearMap.id
      (Submodule.mkQ_surjective _)
    have hs' : ∀ y, (Submodule.torsion F[X] (Module.AEval' T)).mkQ (s y) = y :=
      fun y => congrArg (fun f => f y) hs
    refine ⟨LinearMap.range s, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hx1 ⟨y, rfl⟩
      have h1 : (Submodule.torsion F[X] (Module.AEval' T)).mkQ (s y) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hx1
      rw [hs' y] at h1
      rw [h1, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - s ((Submodule.torsion F[X] (Module.AEval' T)).mkQ x), ?_,
        s ((Submodule.torsion F[X] (Module.AEval' T)).mkQ x), LinearMap.mem_range_self _ _,
        sub_add_cancel _ _⟩
      have h2 : (Submodule.torsion F[X] (Module.AEval' T)).mkQ
          (x - s ((Submodule.torsion F[X] (Module.AEval' T)).mkQ x)) = 0 := by
        rw [map_sub, hs', sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).1 h2
