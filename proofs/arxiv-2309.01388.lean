import OMAStatements.S_arxiv_2309_01388

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨Finset.univ.sup (fun i : Fin m => (-r i).toNat + 1), ?_⟩
  intro n hn
  let toLaurent : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.toLaurentAlg
  have liftGen (i : Fin m) :
      ∃ p : Polynomial k, toLaurent p = orbit n (g i) ∧
        Polynomial.aeval (0 : k) p = x₀ (g i) := by
    by_cases hx : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [weights, hx]
      · by_cases hl : l i = 0 <;> simp [limitValue, hx, hl]
    by_cases hl : l i = 0
    · have hv : x₀ (g i) = x (g i) := by simp [limitValue, hl]
      have hr : r i = 0 := fixed i (hv.symm ▸ hx)
      refine ⟨Polynomial.C (x (g i)), ?_, ?_⟩
      · simp [toLaurent, Polynomial.toLaurentAlg_apply, weights, hl, hr]
      · simp [hv]
    have hl₁ : 1 ≤ l i := by
      have := hasLimit i hx
      omega
    have hnᵢ : (-r i).toNat + 1 ≤ n :=
      (Finset.le_sup (f := fun j : Fin m => (-r j).toNat + 1) (Finset.mem_univ i)).trans hn
    have hmul : (n : ℤ) ≤ (n : ℤ) * l i :=
      le_mul_of_one_le_right (Int.natCast_nonneg n) hl₁
    let e : ℤ := (n : ℤ) * l i + r i
    have he : 0 < e := by
      dsimp [e]
      omega
    have heCast : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he.le
    have heNat : e.toNat ≠ 0 := by omega
    refine ⟨Polynomial.C (x (g i)) * Polynomial.X ^ e.toNat, ?_, ?_⟩
    · simp [toLaurent, Polynomial.toLaurentAlg_apply, weights, heCast, e]
    · simp [heNat, limitValue, hl]
  have hAdjoin : Algebra.adjoin k (Set.range g) ≤ toLaurent.range.comap (orbit n) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, _⟩ := liftGen i
    exact toLaurent.mem_range.mpr ⟨p, hp⟩
  have hRange (a : A) : orbit n a ∈ toLaurent.range :=
    hAdjoin (by rw [generates]; trivial : a ∈ Algebra.adjoin k (Set.range g))
  let equiv : Polynomial k ≃ₐ[k] toLaurent.range :=
    AlgEquiv.ofLeftInverse LaurentPolynomial.leftInverse_trunc_toLaurent
  let lift : A →ₐ[k] toLaurent.range := (orbit n).codRestrict toLaurent.range hRange
  let extension := equiv.symm.toAlgHom.comp lift
  have hComp : toLaurent.comp extension = orbit n := by
    apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (equiv.apply_symm_apply (lift a))
  refine ⟨extension, hComp, AlgHom.ext_of_adjoin_eq_top generates ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, hp, hp₀⟩ := liftGen i
  have hPoly : extension (g i) = p := by
    apply Polynomial.toLaurent_injective
    change toLaurent (extension (g i)) = toLaurent p
    rw [← AlgHom.comp_apply, hComp, hp]
  change Polynomial.aeval (0 : k) (extension (g i)) = x₀ (g i)
  rw [hPoly, hp₀]
