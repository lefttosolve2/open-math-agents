import OMAStatements.S_mo_289732

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Matrix Polynomial SimpleGraph

namespace MO289732Disproof

private def spiderAdj (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 3 || v == 5)) ||
  (v == 0 && (u == 1 || u == 3 || u == 5)) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 5 && v == 6) || (u == 6 && v == 5)

private def spider : SimpleGraph (Fin 7) where
  Adj u v := spiderAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel spider.Adj :=
  fun u v => inferInstanceAs (Decidable (spiderAdj u v = true))

private lemma spider_connected : spider.Connected := by
  have h0 : ∀ u : Fin 7, spider.Reachable 0 u := by
    intro u
    fin_cases u
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 7)) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := (3 : Fin 7)) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := (5 : Fin 7)) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma spider_isTree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨spider_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard : Fintype.card spider.edgeSet = spider.edgeFinset.card :=
    (Set.toFinset_card spider.edgeSet).symm
  rw [hcard]
  have h6 : spider.edgeFinset.card = 6 := by decide
  rw [h6]
  simp

private lemma spider_not_star :
    ¬ ∃ c : Fin 7, ∀ u v : Fin 7, spider.Adj u v ↔ ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) := by
  decide

private def L_int : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 3, -1,  0, -1,  0, -1,  0;
     -1,  2, -1,  0,  0,  0,  0;
      0, -1,  1,  0,  0,  0,  0;
     -1,  0,  0,  2, -1,  0,  0;
      0,  0,  0, -1,  1,  0,  0;
     -1,  0,  0,  0,  0,  2, -1;
      0,  0,  0,  0,  0, -1,  1]

private def P_int : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0,  0,  0,  0,  0;
     0, 1, 0,  1,  0,  1,  0;
     0, 0, 1,  0,  1,  0,  1;
     0, 1, 0, -1,  0,  0,  0;
     0, 0, 1,  0, -1,  0,  0;
     0, 1, 0,  0,  0, -1,  0;
     0, 0, 1,  0,  0,  0, -1]

private def Q3_int : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0,  0,  0,  0,  0;
     0, 1, 0,  1,  0,  1,  0;
     0, 0, 1,  0,  1,  0,  1;
     0, 1, 0, -2,  0,  1,  0;
     0, 0, 1,  0, -2,  0,  1;
     0, 1, 0,  1,  0, -2,  0;
     0, 0, 1,  0,  1,  0, -2]

private def B_int : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 3, -3,  0,  0,  0,  0,  0;
     -1,  2, -1,  0,  0,  0,  0;
      0, -1,  1,  0,  0,  0,  0;
      0,  0,  0,  2, -1,  0,  0;
      0,  0,  0, -1,  1,  0,  0;
      0,  0,  0,  0,  0,  2, -1;
      0,  0,  0,  0,  0, -1,  1]

private lemma PQ_int : P_int * Q3_int = (3 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide

private lemma QLP_int : Q3_int * L_int * P_int = (3 : ℤ) • B_int := by
  decide

private lemma spider_lapMatrix_eq : spider.lapMatrix ℝ = L_int.map (Int.cast : ℤ → ℝ) := by
  have hdeg : ∀ i : Fin 7, spider.degree i = ![3, 2, 1, 2, 1, 2, 1] i := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg, L_int] <;>
    simp [spider, spiderAdj]

private def B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 3, -3,  0;
     -1,  2, -1;
      0, -1,  1]

private def B2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 2, -1;
     -1,  1]

private def blockEquiv : Fin 7 ≃ Fin 3 ⊕ (Fin 2 ⊕ Fin 2) where
  toFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2,
             Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
             Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)]
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inr (Sum.inl 0) => 3
    | Sum.inr (Sum.inl 1) => 4
    | Sum.inr (Sum.inr 0) => 5
    | Sum.inr (Sum.inr 1) => 6
  left_inv := by decide
  right_inv := by
    rintro (i | (i | i)) <;> fin_cases i <;> rfl

private def B_block : Matrix (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks B3 0 0 (Matrix.fromBlocks B2 0 0 B2)

private lemma B_reindex :
    B_int.map (Int.cast : ℤ → ℝ) = Matrix.reindex blockEquiv.symm blockEquiv.symm B_block := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B_int, B_block, B3, B2, blockEquiv, Matrix.reindex_apply]

private lemma B3_charpoly : B3.charpoly = X * (X ^ 2 - C 6 * X + C 7) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, B3, Matrix.diagonal, map_ofNat]
  ring

private lemma B2_charpoly : B2.charpoly = X ^ 2 - C 3 * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, B2, Matrix.diagonal, map_ofNat]
  ring

private lemma spider_charpoly :
    (spider.lapMatrix ℝ).charpoly =
      X * (X ^ 2 - C 6 * X + C 7) * (X ^ 2 - C 3 * X + 1) * (X ^ 2 - C 3 * X + 1) := by
  rw [spider_lapMatrix_eq]
  set f := Int.castRingHom ℝ
  have hP : (P_int.map f) * ((1 / 3 : ℝ) • Q3_int.map f) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, PQ_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat,
      Matrix.one_apply]
    split_ifs <;> simp
  have hQLP : ((1 / 3 : ℝ) • Q3_int.map f) * (L_int.map f) * (P_int.map f) = B_int.map f := by
    rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, QLP_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
    ring
  have hsim : (L_int.map (Int.cast : ℤ → ℝ)).charpoly = (B_int.map (Int.cast : ℤ → ℝ)).charpoly := by
    change (L_int.map f).charpoly = (B_int.map f).charpoly
    calc (L_int.map f).charpoly
        = ((1 : Matrix (Fin 7) (Fin 7) ℝ) * L_int.map f).charpoly := by rw [one_mul]
      _ = ((P_int.map f * ((1 / 3 : ℝ) • Q3_int.map f)) * L_int.map f).charpoly := by rw [hP]
      _ = (P_int.map f * (((1 / 3 : ℝ) • Q3_int.map f) * L_int.map f)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((((1 / 3 : ℝ) • Q3_int.map f) * L_int.map f) * P_int.map f).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = (B_int.map f).charpoly := by rw [hQLP]
  rw [hsim, B_reindex, Matrix.charpoly_reindex, B_block,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    B3_charpoly, B2_charpoly]
  ring

private noncomputable def r1 : ℝ := (3 - Real.sqrt 5) / 2
private noncomputable def r2 : ℝ := (3 + Real.sqrt 5) / 2
private noncomputable def s1 : ℝ := 3 - Real.sqrt 2
private noncomputable def s2 : ℝ := 3 + Real.sqrt 2

private lemma factor_quad1 :
    (X ^ 2 - C 3 * X + 1 : ℝ[X]) = (X - C r1) * (X - C r2) := by
  have hsum : r1 + r2 = 3 := by simp [r1, r2]; ring
  have hmul : r1 * r2 = 1 := by
    simp only [r1, r2]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc (X ^ 2 - C 3 * X + 1 : ℝ[X])
      = X ^ 2 - C (r1 + r2) * X + C (r1 * r2) := by rw [hsum, hmul, map_one]
    _ = (X - C r1) * (X - C r2) := by rw [map_add, map_mul]; ring

private lemma factor_quad2 :
    (X ^ 2 - C 6 * X + C 7 : ℝ[X]) = (X - C s1) * (X - C s2) := by
  have hsum : s1 + s2 = 6 := by simp [s1, s2]; ring
  have hmul : s1 * s2 = 7 := by
    simp only [s1, s2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc (X ^ 2 - C 6 * X + C 7 : ℝ[X])
      = X ^ 2 - C (s1 + s2) * X + C (s1 * s2) := by rw [hsum, hmul]
    _ = (X - C s1) * (X - C s2) := by rw [map_add, map_mul]; ring

private lemma spider_roots :
    (spider.lapMatrix ℝ).charpoly.roots = {0, s1, s2, r1, r2, r1, r2} := by
  have hpoly : (spider.lapMatrix ℝ).charpoly =
      (X - C 0) * ((X - C s1) * ((X - C s2) *
        ((X - C r1) * ((X - C r2) * ((X - C r1) * (X - C r2)))))) := by
    rw [spider_charpoly, factor_quad1, factor_quad2, map_zero, sub_zero]
    ring
  rw [hpoly]
  have hm : ∀ a : ℝ, (X - C a).Monic := Polynomial.monic_X_sub_C
  have hne6 : ((X - C r1) * (X - C r2) : ℝ[X]) ≠ 0 := ((hm r1).mul (hm r2)).ne_zero
  have hne5 : ((X - C r2) * ((X - C r1) * (X - C r2)) : ℝ[X]) ≠ 0 :=
    ((hm r2).mul ((hm r1).mul (hm r2))).ne_zero
  have hne4 : ((X - C r1) * ((X - C r2) * ((X - C r1) * (X - C r2))) : ℝ[X]) ≠ 0 :=
    ((hm r1).mul ((hm r2).mul ((hm r1).mul (hm r2)))).ne_zero
  have hne3 : ((X - C s2) * ((X - C r1) * ((X - C r2) * ((X - C r1) * (X - C r2)))) : ℝ[X]) ≠ 0 :=
    ((hm s2).mul ((hm r1).mul ((hm r2).mul ((hm r1).mul (hm r2))))).ne_zero
  have hne2 : ((X - C s1) * ((X - C s2) * ((X - C r1) * ((X - C r2) * ((X - C r1) * (X - C r2))))) : ℝ[X]) ≠ 0 :=
    ((hm s1).mul ((hm s2).mul ((hm r1).mul ((hm r2).mul ((hm r1).mul (hm r2)))))).ne_zero
  have hne1 : ((X - C 0) * ((X - C s1) * ((X - C s2) * ((X - C r1) * ((X - C r2) * ((X - C r1) * (X - C r2)))))) : ℝ[X]) ≠ 0 :=
    ((hm 0).mul ((hm s1).mul ((hm s2).mul ((hm r1).mul ((hm r2).mul ((hm r1).mul (hm r2))))))).ne_zero
  rw [Polynomial.roots_mul hne1, Polynomial.roots_X_sub_C,
      Polynomial.roots_mul hne2, Polynomial.roots_X_sub_C,
      Polynomial.roots_mul hne3, Polynomial.roots_X_sub_C,
      Polynomial.roots_mul hne4, Polynomial.roots_X_sub_C,
      Polynomial.roots_mul hne5, Polynomial.roots_X_sub_C,
      Polynomial.roots_mul hne6, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma root_order : 0 < r1 ∧ r1 < s1 ∧ s1 < r2 ∧ r2 < s2 := by
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h5_lo : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have h5_hi : Real.sqrt 5 < 3 := by nlinarith
  have h2_lo : (1 : ℝ) < Real.sqrt 2 := by nlinarith
  have h2_hi : Real.sqrt 2 < 2 := by nlinarith
  simp only [r1, r2, s1, s2]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma spider_mu2 : OMA.S_mo_289732.mu2 spider = r1 := by
  unfold OMA.S_mo_289732.mu2
  rw [spider_roots]
  obtain ⟨h0, h1, h2, h3⟩ := root_order
  apply IsLeast.csInf_eq
  refine ⟨⟨by simp, h0⟩, ?_⟩
  rintro x ⟨hx, hxpos⟩
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

private lemma spider_count : (spider.lapMatrix ℝ).charpoly.roots.count (OMA.S_mo_289732.mu2 spider) = 2 := by
  rw [spider_mu2, spider_roots]
  obtain ⟨h0, h1, h2, h3⟩ := root_order
  have hne0 : r1 ≠ 0 := ne_of_gt h0
  have hnes1 : r1 ≠ s1 := ne_of_lt h1
  have hner2 : r1 ≠ r2 := ne_of_lt (lt_trans h1 h2)
  have hnes2 : r1 ≠ s2 := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  simp [Multiset.count_cons, Multiset.count_singleton, hne0, hnes1, hner2, hnes2]

end MO289732Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289732.main) := by
  intro h
  have hstar := h 7 (by omega) MO289732Disproof.spider MO289732Disproof.spider_isTree (by
    rw [MO289732Disproof.spider_count]
    omega)
  exact MO289732Disproof.spider_not_star hstar
