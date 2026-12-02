import OMAStatements.S_arxiv_1904_13284

open Polynomial TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  let I : Ideal A[X] := Ideal.span {(X : A[X]) ^ 2}
  let Q := A[X] ⧸ I
  let D := TrivSqZeroExt A A
  let a : A[X] →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  let t := a X
  let ε : D := inr 1
  have hε : ε ^ 2 = 0 := by
    rw [pow_two]
    exact inr_mul_inr _ _ _
  let ev : A[X] →ₐ[A] D := aeval ε
  have hI : ∀ p ∈ I, ev p = 0 := by
    have h : I ≤ RingHom.ker ev.toRingHom := by
      apply Ideal.span_le.mpr
      rintro p (rfl : p = X ^ 2)
      change ev (X ^ 2) = 0
      simpa [ev] using hε
    exact fun p hp => h hp
  let F : Q →ₐ[A] D := Ideal.Quotient.liftₐ I ev hI
  have hFa : F.comp a = ev := Ideal.Quotient.liftₐ_comp I ev hI
  have hFt : F t = ε := (AlgHom.congr_fun hFa X).trans (aeval_X ε)
  have ht : t * t = 0 := by
    rw [← pow_two, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let m : A →ₗ[A] Q := LinearMap.toSpanSingleton A Q t
  have hm (r s : A) : m r * m s = 0 := by
    change (r • t) * (s • t) = 0
    rw [Algebra.smul_def r t, Algebra.smul_def s t,
      show (algebraMap A Q r * t) * (algebraMap A Q s * t) =
          (algebraMap A Q r * algebraMap A Q s) * (t * t) by ring,
      ht, mul_zero]
  let G : D →ₐ[A] Q := TrivSqZeroExt.liftEquivOfComm ⟨m, hm⟩
  have hG (z : D) : G z = algebraMap A Q z.fst + z.snd • t := rfl
  have hFG (z : D) : F (G z) = z := by
    rw [hG, map_add, AlgHom.commutes, map_smul, hFt]
    change inl z.fst + z.snd • inr (1 : A) = z
    rw [show z.snd • inr (1 : A) = inr z.snd by
      change z.snd • (inrHom A A) 1 = (inrHom A A) z.snd
      rw [← map_smul, smul_eq_mul, mul_one]]
    exact inl_fst_add_inr_snd_eq z
  have hGF : G.comp F = AlgHom.id A Q := by
    apply Ideal.Quotient.algHom_ext A
    apply Polynomial.algHom_ext
    change G (F t) = t
    rw [hFt, hG]
    change algebraMap A Q 0 + (1 : A) • t = t
    simp
  exact ⟨{ G.toRingHom with invFun := F, left_inv := hFG, right_inv := AlgHom.congr_fun hGF }⟩
