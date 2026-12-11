import OMAStatements.S_mo_157669

open Complex OMA.S_mo_157669 Filter
open scoped Topology ZMod

theorem OMA.solution : type_of% @OMA.S_mo_157669.main := by
  intro q _ a
  let Φ : ZMod q → ℂ := fun k => ZMod.stdAddChar ((a : ZMod q) * k)
  constructor
  · intro s hs
    have h := ZMod.LFunction_stdAddChar_eq_expZeta (a : ZMod q) s
      (Or.inr (fun e => by subst s; simp at hs))
    rw [ZMod.LFunction_eq_LSeries _ hs] at h
    rw [D, ← h]
    exact (ZMod.LSeriesSummable_of_one_lt_re Φ hs).hasSum
  · intro z
    have hset : (Set.range ((↑) : ℤ → ℂ))ᶜ ∈ codiscrete ℂ :=
      compl_mem_codiscrete_iff.mpr
        ⟨Complex.isClosed_range_intCast, Complex.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range⟩
    have hnear : ∀ᶠ s in 𝓝[≠] z, s ∈ (Set.range ((↑) : ℤ → ℂ))ᶜ := by
      change (Set.range ((↑) : ℤ → ℂ))ᶜ ∈ 𝓝[≠] z
      simpa only [disjoint_principal_right, compl_compl] using (mem_codiscrete.mp hset) z
    filter_upwards [hnear] with s hs
    have hi (n : ℤ) : s ≠ (n : ℂ) := fun e => hs ⟨n, e.symm⟩
    have hs1 : s ≠ 1 := by simpa using hi 1
    have hs0 : s ≠ 0 := by simpa using hi 0
    have hsneg (n : ℕ) : s ≠ -(n : ℂ) := by simpa using hi (-(n : ℤ))
    have hL := ZMod.LFunction_one_sub Φ hsneg (Or.inr hs1)
    have hΦ : (fun k => Φ (-k)) = (fun k => ZMod.stdAddChar (-(a : ZMod q) * k)) := by
      funext k
      simp [Φ, mul_neg, neg_mul]
    rw [ZMod.LFunction_stdAddChar_eq_expZeta _ _ (Or.inr (by intro e; apply hs0; linear_combination -e)),
      hΦ, ZMod.LFunction_dft _ (Or.inr hs1), ZMod.LFunction_dft _ (Or.inr hs1)] at hL
    exact hL
