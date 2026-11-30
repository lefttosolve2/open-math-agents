import OMAStatements.S_oeis_a338023

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Matrix

namespace OMA.P_oeis_a338023

open OMA.S_oeis_a338023

private lemma int_cast_zmod2_eq_zero_iff_even (z : ℤ) :
    (z : ZMod 2) = 0 ↔ Even z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_cast

private lemma nat_cast_zmod2_sub (a b : ℕ) :
    (((a : ℤ) - (b : ℤ) : ℤ) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) := by
  have h : ∀ x : ZMod 2, -x = x := by decide
  push_cast
  rw [sub_eq_add_neg, h]

private lemma two_mul_eq_zero_zmod2 (x : ZMod 2) : 2 * x = 0 := by
  revert x; decide

private lemma rank_lt_iff_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.rank < n ↔ A.det = 0 := by
  have hle : A.rank ≤ n := by
    calc A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := rfl
      _ ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
      _ = n := by simp
  constructor
  · intro hlt
    by_contra hne
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hne
    have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hunit
    rcases hAunit with ⟨u, hu⟩
    have hsurj : Function.Surjective A.mulVecLin := by
      intro y
      refine ⟨(u⁻¹ : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ).1.mulVec y, ?_⟩
      change A.mulVec ((u⁻¹ : _).1.mulVec y) = y
      rw [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
    have hrange : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrank : A.rank = n := by
      change Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = n
      rw [hrange, finrank_top]
      simp
    omega
  · intro hdet
    by_contra hge
    have hrank : A.rank = n := by omega
    have hrange : LinearMap.range A.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact hrank
    have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp hrange
    have hinj : Function.Injective A.mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    have hbi : Function.Bijective A.mulVecLin := ⟨hinj, hsurj⟩
    let e := LinearEquiv.ofBijective A.mulVecLin hbi
    let B : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      apply Matrix.toLin'.injective
      ext v i
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact congrFun (e.apply_symm_apply (Pi.single v 1)) i
    have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, hdet, zero_mul] at h1
    exact zero_ne_one h1

private def lowerOp (h : ℕ) : Matrix (Fin h) (Fin h) (ZMod 2) :=
  Matrix.of fun i j =>
    if (i : ℕ) < 2 then (if i = j then 1 else 0)
    else (if j.1 = i.1 then 1 else 0) + (if j.1 + 1 = i.1 then 1 else 0) + (if j.1 = 1 then 1 else 0)

private lemma lowerOp_det (h : ℕ) : (lowerOp h).det = 1 := by
  have htri : (lowerOp h).IsLowerTriangular := by
    intro i j hij
    simp only [lowerOp, Matrix.of_apply]
    have hlt : i.1 < j.1 := hij
    split_ifs with h1 h2
    · exact absurd h2 (ne_of_lt hij)
    · rfl
    all_goals try omega
    all_goals simp
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp only [lowerOp, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> try omega
  · rfl
  · simp

private lemma det_signMatrix_eq (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) :
    (signMatrix q).det =
      ((Matrix.of fun i j : Fin ((q - 1) / 2 - 2) =>
          (((((i : ℕ) + 3) * ((j : ℕ) + 3) / q : ℕ) : ℤ) -
            ((((i : ℕ) + 2) * ((j : ℕ) + 3) / q : ℕ) : ℤ))).det : ZMod 2) := by
  set h := (q - 1) / 2 with hh_def
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h2h : 2 * h = q - 1 := by
    obtain ⟨k, rfl⟩ := hq_odd
    omega
  have hh2 : 2 ≤ h := by omega
  let S := signMatrix q
  let L := lowerOp h
  let M : Matrix (Fin (h - 2)) (Fin (h - 2)) ℤ :=
    Matrix.of fun i j =>
      (((((i : ℕ) + 3) * ((j : ℕ) + 3) / q : ℕ) : ℤ) -
        ((((i : ℕ) + 2) * ((j : ℕ) + 3) / q : ℕ) : ℤ))
  -- Compute entries of L * S
  have hS0 : ∀ j : Fin h, S ⟨0, by omega⟩ j = 1 := by
    intro j; simp [S, signMatrix]
  have hS1 : ∀ j : Fin h, S ⟨1, by omega⟩ j = ((j.1 + 1 : ℕ) : ZMod 2) := by
    intro j
    have hdiv : 2 * (j.1 + 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    simp only [S, signMatrix, Matrix.of_apply, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
      hdiv, zero_add]
    have h3 : (((j.1 + 1) * 3 : ℕ) : ZMod 2) = ((j.1 + 1 : ℕ) : ZMod 2) := by
      have : (j.1 + 1) * 3 = 2 * (j.1 + 1) + (j.1 + 1) := by ring
      rw [this]
      push_cast
      rw [two_mul_eq_zero_zmod2, zero_add]
    exact h3
  have hLS : ∀ (i j : Fin h),
      (L * S) i j =
        if (i : ℕ) = 0 then 1
        else if (i : ℕ) = 1 then ((j.1 + 1 : ℕ) : ZMod 2)
        else (((((i.1 + 1) * (j.1 + 1) / q : ℕ) : ℤ) - ((i.1 * (j.1 + 1) / q : ℕ) : ℤ) : ℤ) : ZMod 2) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin h)]
      · simp [L, lowerOp, hS0]
      · intro b _ hb; simp [L, lowerOp, hb.symm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin h)]
        · simp [L, lowerOp, hS1]
        · intro b _ hb; simp [L, lowerOp, hb.symm]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · have hi2 : 2 ≤ i.1 := by omega
        simp only [hi0, hi1, ↓reduceIte]
        have hsum : ∑ k : Fin h, L i k * S k j =
            S i j + S ⟨i.1 - 1, by omega⟩ j + S ⟨1, by omega⟩ j := by
          have hterm : ∀ k : Fin h, L i k * S k j =
              (if k = i then S k j else 0) +
              (if k = ⟨i.1 - 1, by omega⟩ then S k j else 0) +
              (if k = ⟨1, by omega⟩ then S k j else 0) := by
            intro k
            simp only [L, lowerOp, Matrix.of_apply, show ¬ (i.1 < 2) by omega, ↓reduceIte]
            have h1 : (k.1 = i.1) ↔ (k = i) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            have h2 : (k.1 + 1 = i.1) ↔ (k = ⟨i.1 - 1, by omega⟩) := by
              constructor
              · intro h; apply Fin.ext; dsimp; omega
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
            have h3 : (k.1 = 1) ↔ (k = ⟨1, by omega⟩) := by
              constructor
              · intro h; apply Fin.ext; exact h
              · intro h; exact congrArg Fin.val h
            simp only [h1, h2, h3, add_mul, ite_mul, one_mul, zero_mul]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum]
        rw [nat_cast_zmod2_sub]
        have hSi : S i j = (((i.1 + 1) * (j.1 + 1) / q : ℕ) : ZMod 2) +
            (((j.1 + 1) * (i.1 + 2) : ℕ) : ZMod 2) := by
          simp [S, signMatrix, hi0]
        have hSim1 : S ⟨i.1 - 1, by omega⟩ j =
            ((i.1 * (j.1 + 1) / q : ℕ) : ZMod 2) + (((j.1 + 1) * (i.1 + 1) : ℕ) : ZMod 2) := by
          have hne : i.1 - 1 ≠ 0 := by omega
          simp only [S, signMatrix, Matrix.of_apply, hne, ↓reduceIte,
            show i.1 - 1 + 1 = i.1 by omega, show i.1 - 1 + 2 = i.1 + 1 by omega]
          push_cast; rfl
        rw [hSi, hSim1, hS1]
        have hlin : (((j.1 + 1) * (i.1 + 2) : ℕ) : ZMod 2) +
            (((j.1 + 1) * (i.1 + 1) : ℕ) : ZMod 2) + ((j.1 + 1 : ℕ) : ZMod 2) = 0 := by
          have : (j.1 + 1) * (i.1 + 2) + (j.1 + 1) * (i.1 + 1) + (j.1 + 1) =
              2 * ((j.1 + 1) * (i.1 + 2)) := by ring
          rw [← Nat.cast_add, ← Nat.cast_add, this, Nat.cast_mul, Nat.cast_ofNat]
          exact two_mul_eq_zero_zmod2 _
        linear_combination hlin
  -- Reindex Fin h ≃ Fin 2 ⊕ Fin (h - 2)
  let e : Fin 2 ⊕ Fin (h - 2) ≃ Fin h :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (h - 2) = h))
  have hdet_eq : (L * S).det = ((L * S).submatrix e e).det :=
    (Matrix.det_reindex_self e.symm (L * S)).symm
  have hdet_S : S.det = (L * S).det := by
    rw [Matrix.det_mul, lowerOp_det, one_mul]
  rw [hdet_S, hdet_eq]
  -- Write (L * S).submatrix e e as fromBlocks A B C D
  let Bmat := (L * S).submatrix e e
  let Ablk : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun a b => Bmat (Sum.inl a) (Sum.inl b)
  let Bblk : Matrix (Fin 2) (Fin (h - 2)) (ZMod 2) := Matrix.of fun a b => Bmat (Sum.inl a) (Sum.inr b)
  let Cblk : Matrix (Fin (h - 2)) (Fin 2) (ZMod 2) := Matrix.of fun a b => Bmat (Sum.inr a) (Sum.inl b)
  let Dblk : Matrix (Fin (h - 2)) (Fin (h - 2)) (ZMod 2) := Matrix.of fun a b => Bmat (Sum.inr a) (Sum.inr b)
  have hdecomp : Bmat = Matrix.fromBlocks Ablk Bblk Cblk Dblk := by
    ext x y; cases x <;> cases y <;> rfl
  have hCzero : Cblk = 0 := by
    ext a b
    simp only [Cblk, Bmat, Matrix.of_apply, Matrix.submatrix_apply]
    have ha : (e (Sum.inr a)).1 = 2 + a.1 := by simp [e, finSumFinEquiv]
    have hb : (e (Sum.inl b)).1 = b.1 := by simp [e, finSumFinEquiv]
    rw [hLS]
    simp only [ha, hb, show 2 + a.1 ≠ 0 by omega, show 2 + a.1 ≠ 1 by omega, ↓reduceIte]
    have h1 : (2 + a.1 + 1) * (b.1 + 1) < q := by
      have ha1 : 2 + a.1 + 1 ≤ h := by have := a.2; omega
      have hb1 : b.1 + 1 ≤ 2 := by have := b.2; omega
      calc (2 + a.1 + 1) * (b.1 + 1) ≤ h * 2 := Nat.mul_le_mul ha1 hb1
        _ < q := by omega
    have h2 : (2 + a.1) * (b.1 + 1) < q := by
      have ha1 : 2 + a.1 ≤ h := by have := a.2; omega
      have hb1 : b.1 + 1 ≤ 2 := by have := b.2; omega
      calc (2 + a.1) * (b.1 + 1) ≤ h * 2 := Nat.mul_le_mul ha1 hb1
        _ < q := by omega
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
    simp
  have hAdet : Ablk.det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : Ablk 0 0 = 1 := by
      simp only [Ablk, Bmat, Matrix.of_apply, Matrix.submatrix_apply]
      have h0 : (e (Sum.inl 0)).1 = 0 := by simp [e, finSumFinEquiv]
      rw [hLS]; simp [h0]
    have h01 : Ablk 0 1 = 1 := by
      simp only [Ablk, Bmat, Matrix.of_apply, Matrix.submatrix_apply]
      have h0 : (e (Sum.inl 0)).1 = 0 := by simp [e, finSumFinEquiv]
      rw [hLS]; simp [h0]
    have h10 : Ablk 1 0 = 1 := by
      simp only [Ablk, Bmat, Matrix.of_apply, Matrix.submatrix_apply]
      have h1 : (e (Sum.inl 1)).1 = 1 := by simp [e, finSumFinEquiv]
      have h0 : (e (Sum.inl 0)).1 = 0 := by simp [e, finSumFinEquiv]
      rw [hLS]; simp [h1, h0]
    have h11 : Ablk 1 1 = 0 := by
      simp only [Ablk, Bmat, Matrix.of_apply, Matrix.submatrix_apply]
      have h1 : (e (Sum.inl 1)).1 = 1 := by simp [e, finSumFinEquiv]
      rw [hLS]; simp [h1]; decide
    rw [h00, h01, h10, h11]
    decide
  have hD_eq : Dblk = M.map (Int.castRingHom (ZMod 2)) := by
    ext a b
    simp only [Dblk, Bmat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom, M]
    have ha : (e (Sum.inr a)).1 = 2 + a.1 := by simp [e, finSumFinEquiv]
    have hb : (e (Sum.inr b)).1 = 2 + b.1 := by simp [e, finSumFinEquiv]
    rw [hLS]
    simp only [ha, hb, show 2 + a.1 ≠ 0 by omega, show 2 + a.1 ≠ 1 by omega, ↓reduceIte]
    rw [show 2 + a.1 + 1 = a.1 + 3 by omega, show 2 + a.1 = a.1 + 2 by omega,
      show 2 + b.1 + 1 = b.1 + 3 by omega]
  change Bmat.det = _
  rw [hdecomp, hCzero, hD_eq, Matrix.det_fromBlocks_zero₂₁, hAdet, one_mul]
  exact (RingHom.map_det (Int.castRingHom (ZMod 2)) M).symm

end OMA.P_oeis_a338023

theorem OMA.solution : type_of% @OMA.S_oeis_a338023.main := by
  intro q hq hq5
  unfold OMA.S_oeis_a338023.InSeq OMA.S_oeis_a338023.hMinus
  rw [OMA.P_oeis_a338023.rank_lt_iff_det_eq_zero,
    OMA.P_oeis_a338023.det_signMatrix_eq q hq hq5,
    OMA.P_oeis_a338023.int_cast_zmod2_eq_zero_iff_even]
  rcases abs_cases ((Matrix.of fun i j : Fin ((q - 1) / 2 - 2) =>
      (((((i : ℕ) + 3) * ((j : ℕ) + 3) / q : ℕ) : ℤ) -
        ((((i : ℕ) + 2) * ((j : ℕ) + 3) / q : ℕ) : ℤ))).det) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, even_neg]
