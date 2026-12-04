import OMAStatements.S_arxiv_2309_01388

open LaurentPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r hgen x x0 orb hw hl hval hfix
  classical
  let N := ∑ i, ((-r i).toNat + 1)
  refine ⟨N, fun n hn => ?_⟩
  let deg (i : Fin m) : ℤ := (n : ℤ)*l i+r i
  have hp (i : Fin m) (hxi : x (g i) ≠ 0) (hli : l i ≠ 0) : 0 < deg i := by
    have hN : (-r i).toNat + 1 ≤ n :=
      (single_le_sum (fun j _ => Nat.zero_le ((-r j).toNat+1)) (mem_univ i)).trans hn
    have hN' : ((-r i).toNat : ℤ) + 1 ≤ n := by exact_mod_cast hN
    have hmul : (n : ℤ) * 1 ≤ (n : ℤ) * l i :=
      mul_le_mul_of_nonneg_left (by have hh := hl i hxi; omega) (by positivity)
    have hle : -r i ≤ ((-r i).toNat : ℤ) := by omega
    dsimp [deg]
    omega
  have hz (i : Fin m) (hli : l i = 0) (hxi : x (g i) ≠ 0) : deg i = 0 := by
    have hh : x0 (g i) ≠ 0 := by simpa [hval, hli] using hxi
    simp [deg, hli, hfix i hh]
  let P (i : Fin m) : Polynomial k :=
    if x (g i) = 0 then 0 else Polynomial.C (x (g i)) * Polynomial.X ^ (deg i).toNat
  have hP (i : Fin m) : Polynomial.toLaurentAlg (P i) = orb n (g i) := by
    rw [hw]
    by_cases hx : x (g i) = 0
    · simp [P,hx]
    · have hd : 0 ≤ deg i := by
        by_cases hh : l i = 0
        · rw [hz i hh hx]
        · exact (hp i hx hh).le
      simp [P, hx, Polynomial.toLaurent_C_mul_X_pow, Int.toNat_of_nonneg hd, deg]
  let t : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.toLaurentAlg
  have hmem : ∀ a, orb n a ∈ t.range := by
    have ht : Algebra.adjoin k (Set.range g) ≤ t.range.comap (orb n) :=
      Algebra.adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨P i,hP i⟩)
    rw [hgen] at ht
    intro a
    exact ht (show a ∈ (⊤ : Subalgebra k A) by trivial)
  let e := AlgEquiv.ofInjective t Polynomial.toLaurent_injective
  let o := (orb n).codRestrict t.range hmem
  let extn := e.symm.toAlgHom.comp o
  have he (a : A) : t (extn a) = orb n a := by
    exact congrArg Subtype.val (e.apply_symm_apply (o a))
  refine ⟨extn, AlgHom.ext he, ?_⟩
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨i,rfl⟩
  have hgi : extn (g i) = P i := Polynomial.toLaurent_injective ((he _).trans (hP i).symm)
  change Polynomial.aeval (0 : k) (extn (g i)) = x0 (g i)
  rw [hgi, hval]
  by_cases hx : x (g i) = 0
  · simp [P,hx]
  · by_cases hi : l i = 0
    · simp [P,hx,hi,hz i hi hx]
    · have hd : (deg i).toNat ≠ 0 := by have hh := hp i hx hi; omega
      simp [P,hx,hi,zero_pow hd]
