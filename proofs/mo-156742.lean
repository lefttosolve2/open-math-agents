import OMAStatements.S_mo_156742

-- Problem: Kernel of the differential in de Rham complex in positive characteristic
-- Upstream: formal-conjectures statements/mo-156742.lean:0 (declaration OMA.S_mo_156742.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_156742.main := by
  classical
  let T : Subalgebra (ZMod 3) (ZMod 3)[X] :=
    { carrier := {f | f.coeff 1 = 0 ∧ f.coeff 2 = 0 ∧ f.coeff 5 = 0}
      mul_mem' := by
        rintro f g ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, hf1, hf2, hf5, hg1, hg2, hg5]
      add_mem' := by
        rintro f g ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
        exact ⟨by simp [hf1, hg1], by simp [hf2, hg2], by simp [hf5, hg5]⟩
      algebraMap_mem' := by
        intro r
        simp }
  let B : Subalgebra (ZMod 3) (ZMod 3)[X] :=
    Algebra.adjoin (ZMod 3) ({X ^ 3, X ^ 4} : Set (ZMod 3)[X])
  have hBT : B ≤ T := by
    apply Algebra.adjoin_le
    rintro f (rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
  refine ⟨3, Nat.prime_three, B, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.adjoin_of_finite (by simp), ?_⟩
  let x : B := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
  let y : B := ⟨X ^ 4, Algebra.subset_adjoin (by simp)⟩
  have hxy : x ^ 4 = y ^ 3 := Subtype.ext (by simp [x, y, ← pow_mul])
  refine ⟨x ^ 5, ?_, ?_⟩
  · have h3 : ∀ m : KaehlerDifferential (ZMod 3) B, (3 : ℕ) • m = 0 := by
      intro m
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
      have : ((3 : ℕ) : ZMod 3) = 0 := by decide
      rw [this, zero_smul]
    have h1 : x ^ 3 • KaehlerDifferential.D (ZMod 3) B x = 0 := by
      have h := congrArg (KaehlerDifferential.D (ZMod 3) B) hxy
      rw [Derivation.leibniz_pow, Derivation.leibniz_pow, h3] at h
      have e : (4 : ℕ) • (x ^ (4 - 1) • KaehlerDifferential.D (ZMod 3) B x) =
          (3 : ℕ) • (x ^ 3 • KaehlerDifferential.D (ZMod 3) B x) +
            x ^ 3 • KaehlerDifferential.D (ZMod 3) B x := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, add_smul, one_smul]
      rw [e, h3, zero_add] at h
      exact h
    rw [Derivation.leibniz_pow]
    have e : x ^ (5 - 1) • KaehlerDifferential.D (ZMod 3) B x =
        x • (x ^ 3 • KaehlerDifferential.D (ZMod 3) B x) := by
      rw [show x ^ (5 - 1) = x * x ^ 3 by ring]
      exact mul_smul (α := ↥B) (β := KaehlerDifferential (ZMod 3) B) x (x ^ 3) _
    rw [e, h1]
    first
      | simp only [smul_zero]
      | exact (congrArg _ (smul_zero x)).trans (smul_zero _)
      | rfl
  · intro g hg
    have hg' : (g : (ZMod 3)[X]) ^ 3 = X ^ 15 := by
      have := congrArg Subtype.val hg
      simpa [x, ← pow_mul] using this
    rw [← ZMod.expand_card] at hg'
    have hX : (g : (ZMod 3)[X]) = X ^ 5 := by
      apply Polynomial.expand_injective (by norm_num : 0 < 3)
      rw [hg']
      simp [← pow_mul]
    have hmem := hBT g.2
    rw [hX] at hmem
    simp [T, coeff_X_pow] at hmem
