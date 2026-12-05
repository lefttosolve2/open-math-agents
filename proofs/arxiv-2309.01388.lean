import OMAStatements.S_arxiv_2309_01388

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨∑ i, (r i).natAbs + 1, fun n hn => ?_⟩
  have key : ∀ i, ∃ p : Polynomial k, Polynomial.toLaurent p = orbit n (g i) ∧
      p.eval 0 = x₀ (g i) := by
    intro i
    have hri : (r i).natAbs ≤ ∑ j, (r j).natAbs :=
      Finset.single_le_sum (f := fun j => (r j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    by_cases hx : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [weights, hx]; simp
      · rw [limitValue]; split_ifs <;> simp [hx]
    · have hl := hasLimit i hx
      rw [weights]
      rcases eq_or_lt_of_le hl with h0 | hpos
      · have hx0 : x₀ (g i) = x (g i) := by rw [limitValue, if_pos h0.symm]
        have hr : r i = 0 := fixed i (by rw [hx0]; exact hx)
        refine ⟨Polynomial.C (x (g i)), ?_, ?_⟩
        · rw [← h0, hr]; simp [Polynomial.toLaurent_C]
        · simp [hx0]
      · have hx0 : x₀ (g i) = 0 := by rw [limitValue, if_neg (ne_of_gt hpos)]
        have he : (1:ℤ) ≤ (n:ℤ) * l i + r i := by
          have h1 : ((r i).natAbs : ℤ) + 1 ≤ n := by exact_mod_cast hri.trans_lt (by omega)
          have h2 : (n:ℤ) ≤ n * l i := le_mul_of_one_le_right (by positivity) hpos
          have h3 : -(((r i).natAbs : ℤ)) ≤ r i := by
            have := Int.natAbs_abs (r i); omega
          linarith
        refine ⟨Polynomial.C (x (g i)) * Polynomial.X ^ ((n:ℤ) * l i + r i).toNat, ?_, ?_⟩
        · rw [Polynomial.toLaurent_C_mul_X_pow, Int.toNat_of_nonneg (by omega)]
        · have : ((n:ℤ) * l i + r i).toNat ≠ 0 := by omega
          simp [hx0, zero_pow this]
  have hinj : Function.Injective (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]) := by
    rw [Polynomial.coe_toLaurentAlg]; exact Polynomial.toLaurent_injective
  set S := (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]).range
  have hmem : ∀ a, orbit n a ∈ S := by
    have : Algebra.adjoin k (Set.range g) ≤ S.comap (orbit n) := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp, -⟩ := key i
      exact ⟨p, by change Polynomial.toLaurentAlg p = _; rw [Polynomial.toLaurentAlg_apply, hp]; rfl⟩
    intro a
    exact this (generates ▸ Algebra.mem_top)
  let e := AlgEquiv.ofInjective _ hinj
  let ext : A →ₐ[k] Polynomial k := e.symm.toAlgHom.comp ((orbit n).codRestrict S hmem)
  have hext : ∀ a, Polynomial.toLaurentAlg (ext a) = orbit n a := by
    intro a
    calc Polynomial.toLaurentAlg (ext a)
        = ((e (e.symm ((orbit n).codRestrict S hmem a)) : k[T;T⁻¹])) :=
          (AlgEquiv.ofInjective_apply _ hinj _).symm
      _ = orbit n a := by rw [e.apply_symm_apply]; rfl
  refine ⟨ext, ?_, ?_⟩
  · exact AlgHom.ext fun a => hext a
  · apply AlgHom.ext_of_adjoin_eq_top generates
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hp0⟩ := key i
    have : ext (g i) = p := by
      apply Polynomial.toLaurent_injective
      rw [← Polynomial.toLaurentAlg_apply, hext, hp]
    simp [this, hp0]
