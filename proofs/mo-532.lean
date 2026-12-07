import OMAStatements.S_mo_532

open scoped BigOperators

namespace OMA.S_mo_532

universe u v w z

variable {N : Type u} {M : Type v} {A : Type w} {I : Type z}
  [Ring N] [StarRing N] [Algebra ℝ N]
  [Ring M] [StarRing M] [Algebra ℝ M]
  [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [Fintype I]
  (T : JonesTower N M A) (B : RightBasis T I)

private lemma gram_formula (i j k l : I) :
    gram T B (i, j) (k, l) =
      T.expect (star (B.b j) * T.incl (T.expect (star (B.b i) * B.b k)) * B.b l) := by
  let x : N := T.expect (star (B.b i) * B.b k)
  let Uj : A := T.up (star (B.b j))
  let Ui : A := T.up (star (B.b i))
  let Uk : A := T.up (B.b k)
  let Ul : A := T.up (B.b l)
  have hstar : star (induced T B (i, j)) = T.d • (Uj * T.e * Ui) := by
    show star (T.d • (T.up (B.b i) * T.e * T.up (B.b j))) =
      T.d • (T.up (star (B.b j)) * T.e * T.up (star (B.b i)))
    rw [star_smul, star_trivial]
    congr 1
    rw [star_mul, star_mul, map_star, map_star, T.e_selfAdjoint, mul_assoc]
  have hprod :
      (Uj * T.e * Ui) * (Uk * T.e * Ul) =
        T.up (star (B.b j) * T.incl x) * T.e * Ul := by
    calc
      (Uj * T.e * Ui) * (Uk * T.e * Ul)
          = Uj * T.e * (Ui * Uk) * T.e * Ul := by noncomm_ring
      _ = Uj * T.e * T.up (star (B.b i) * B.b k) * T.e * Ul := by
            dsimp [Ui, Uk]
            rw [← map_mul]
      _ = Uj * (T.e * T.up (star (B.b i) * B.b k) * T.e) * Ul := by noncomm_ring
      _ = Uj * (T.up (T.incl (T.expect (star (B.b i) * B.b k))) * T.e) * Ul := by
            rw [T.compress]
      _ = Uj * T.up (T.incl x) * T.e * Ul := by
            dsimp [x]
            noncomm_ring
      _ = T.up (star (B.b j) * T.incl x) * T.e * Ul := by
            dsimp [Uj]
            rw [← map_mul]
  calc
    gram T B (i, j) (k, l)
        = T.expect (T.dualExpect ((T.d • (Uj * T.e * Ui)) * (T.d • (Uk * T.e * Ul)))) := by
            rw [gram, hstar]
            rfl
    _ = T.expect (T.dualExpect ((T.d * T.d) • ((Uj * T.e * Ui) * (Uk * T.e * Ul)))) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = T.expect ((T.d * T.d) • T.dualExpect ((Uj * T.e * Ui) * (Uk * T.e * Ul))) := by
            rw [map_smul T.dualExpect]
    _ = T.expect ((T.d * T.d) •
          T.dualExpect (T.up (star (B.b j) * T.incl x) * T.e * Ul)) := by
            rw [hprod]
    _ = T.expect ((T.d * T.d) •
          ((T.d * T.d)⁻¹ • ((star (B.b j) * T.incl x) * B.b l))) := by
            rw [T.markov]
    _ = T.expect (star (B.b j) * T.incl x * B.b l) := by
            rw [smul_smul]
            have hd : T.d * T.d ≠ 0 :=
              mul_ne_zero (ne_of_gt T.d_pos) (ne_of_gt T.d_pos)
            rw [mul_inv_cancel₀ hd, one_smul]
    _ = T.expect (star (B.b j) *
          T.incl (T.expect (star (B.b i) * B.b k)) * B.b l) := by
            rfl

private lemma coeff_eq_gram (i k l : I) :
    T.expect (star (B.b k) * (T.incl (support T B i) * B.b l)) =
      gram T B (i, k) (i, l) := by
  rw [gram_formula T B i k i l]
  simp only [support, mul_assoc]

private lemma reconstruct_support (horth : InducedOrthogonal T B) (i j : I) :
    T.incl (support T B i) * B.b j =
      B.b j * T.incl (gram T B (i, j) (i, j)) := by
  classical
  let y : M := T.incl (support T B i) * B.b j
  change y = B.b j * T.incl (gram T B (i, j) (i, j))
  calc
    y = ∑ k : I, B.b k * T.incl (T.expect (star (B.b k) * y)) := B.reconstruct y
    _ = B.b j * T.incl (T.expect (star (B.b j) * y)) := by
          refine Finset.sum_eq_single j ?_ ?_
          · intro k _ hkj
            dsimp [y]
            have hg : T.expect (star (B.b k) * (T.incl (support T B i) * B.b j)) = 0 := by
              rw [coeff_eq_gram T B i k j]
              exact horth (i, k) (i, j) (by
                intro h
                exact hkj (congrArg Prod.snd h))
            rw [hg, map_zero, mul_zero]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
    _ = B.b j * T.incl (gram T B (i, j) (i, j)) := by
          have hcoef : T.expect (star (B.b j) * y) = gram T B (i, j) (i, j) := by
            dsimp [y]
            exact coeff_eq_gram T B i j j
          rw [hcoef]

private lemma preserves_of_inducedOrthogonal (h : InducedOrthogonal T B) :
    PreservesSummands T B := by
  intro i j
  exact ⟨gram T B (i, j) (i, j), reconstruct_support T B h i j⟩

private lemma inducedOrthogonal_of_preserves (h : PreservesSummands T B) :
    InducedOrthogonal T B := by
  classical
  intro a b hab
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := by
      intro hjl
      apply hab
      rw [hjl]
    rcases h i l with ⟨n, hn⟩
    rw [gram_formula T B i j i l]
    change T.expect (star (B.b j) * T.incl (support T B i) * B.b l) = 0
    have hrewrite :
        star (B.b j) * T.incl (support T B i) * B.b l =
          (star (B.b j) * B.b l) * T.incl n := by
      calc
        star (B.b j) * T.incl (support T B i) * B.b l
            = star (B.b j) * (T.incl (support T B i) * B.b l) := by rw [mul_assoc]
        _ = star (B.b j) * (B.b l * T.incl n) := by rw [hn]
        _ = (star (B.b j) * B.b l) * T.incl n := by rw [← mul_assoc]
    rw [hrewrite, T.expect_right (star (B.b j) * B.b l) n]
    rw [B.orthogonal j l hjl, zero_mul]
  · rw [gram_formula T B i j k l]
    have h0 : T.expect (star (B.b i) * B.b k) = 0 := B.orthogonal i k hik
    simp [h0]

private lemma inducedOrthogonal_iff_preserves :
    InducedOrthogonal T B ↔ PreservesSummands T B :=
  ⟨preserves_of_inducedOrthogonal T B, inducedOrthogonal_of_preserves T B⟩

private lemma diag_projection_of_preserves (h : PreservesSummands T B) (i j : I) :
    IsProjection (gram T B (i, j) (i, j)) := by
  let g : N := gram T B (i, j) (i, j)
  let p : N := support T B i
  let bj : M := B.b j
  change IsProjection g
  have horth : InducedOrthogonal T B := inducedOrthogonal_of_preserves T B h
  have hrel : T.incl p * bj = bj * T.incl g := by
    dsimp [p, bj, g]
    exact reconstruct_support T B horth i j
  have hp : star p = p := by
    dsimp [p]
    exact (B.projections i).1
  have hp2 : p * p = p := by
    dsimp [p]
    exact (B.projections i).2
  have hgformula : g = T.expect (star bj * T.incl p * bj) := by
    dsimp [g, p, bj, support]
    exact gram_formula T B i j i j
  have hz : star (star bj * T.incl p * bj) = star bj * T.incl p * bj := by
    rw [star_mul, star_mul, star_star]
    have hsincl : star (T.incl p) = T.incl p := by
      rw [← map_star, hp]
    rw [hsincl, mul_assoc]
  have hgs : star g = g := by
    calc
      star g = star (T.expect (star bj * T.incl p * bj)) := by rw [hgformula]
      _ = T.expect (star (star bj * T.incl p * bj)) := by rw [T.expect_star]
      _ = T.expect (star bj * T.incl p * bj) := by rw [hz]
      _ = g := hgformula.symm
  have hg_pj : g = support T B j * g := by
    calc
      g = T.expect (star bj * (T.incl p * bj)) := by
            rw [hgformula, mul_assoc]
      _ = T.expect (star bj * (bj * T.incl g)) := by rw [hrel]
      _ = T.expect ((star bj * bj) * T.incl g) := by rw [← mul_assoc]
      _ = T.expect (star bj * bj) * g := by rw [T.expect_right (star bj * bj) g]
      _ = support T B j * g := by
            dsimp [bj]
            rfl
  have hb_gg : bj * T.incl (g * g) = bj * T.incl g := by
    calc
      bj * T.incl (g * g) = bj * (T.incl g * T.incl g) := by rw [map_mul]
      _ = (bj * T.incl g) * T.incl g := by rw [← mul_assoc]
      _ = (T.incl p * bj) * T.incl g := by rw [← hrel]
      _ = T.incl p * (bj * T.incl g) := by rw [mul_assoc]
      _ = T.incl p * (T.incl p * bj) := by rw [← hrel]
      _ = (T.incl p * T.incl p) * bj := by rw [← mul_assoc]
      _ = T.incl (p * p) * bj := by rw [← map_mul]
      _ = T.incl p * bj := by rw [hp2]
      _ = bj * T.incl g := hrel
  have hmul : bj * T.incl (g * g - g) = 0 := by
    rw [map_sub, mul_sub, hb_gg, sub_self]
  have hE : support T B j * (g * g - g) = 0 := by
    calc
      support T B j * (g * g - g)
          = T.expect (star bj * bj) * (g * g - g) := by
              dsimp [bj]
              rfl
      _ = T.expect ((star bj * bj) * T.incl (g * g - g)) := by
              rw [T.expect_right (star bj * bj) (g * g - g)]
      _ = T.expect (star bj * (bj * T.incl (g * g - g))) := by rw [mul_assoc]
      _ = T.expect (star bj * 0) := by rw [hmul]
      _ = 0 := by simp
  have hsub : support T B j * (g * g) = support T B j * g := by
    have := hE
    rw [mul_sub] at this
    exact sub_eq_zero.mp this
  have hgg : g * g = g := by
    calc
      g * g = (support T B j * g) * g := by
        nth_rewrite 1 [hg_pj]
        rfl
      _ = support T B j * (g * g) := by rw [mul_assoc]
      _ = support T B j * g := hsub
      _ = g := hg_pj.symm
  exact ⟨hgs, hgg⟩

private lemma inducedProjectionOrthonormal_iff_preserves :
    InducedProjectionOrthonormal T B ↔ PreservesSummands T B := by
  constructor
  · intro h
    exact preserves_of_inducedOrthogonal T B h.1
  · intro h
    refine ⟨inducedOrthogonal_of_preserves T B h, ?_⟩
    intro a
    rcases a with ⟨i, j⟩
    exact diag_projection_of_preserves T B h i j

private lemma gram_diag_ne_zero_iff (h : InducedOrthogonal T B) (i j : I) :
    gram T B (i, j) (i, j) ≠ 0 ↔ T.incl (support T B i) * B.b j ≠ 0 := by
  constructor
  · intro hg hy
    apply hg
    rw [gram_formula T B i j i j]
    change T.expect (star (B.b j) * T.incl (support T B i) * B.b j) = 0
    rw [mul_assoc, hy, mul_zero, map_zero]
  · intro hy hg
    have hzero : T.incl (support T B i) * B.b j = 0 := by
      rw [reconstruct_support T B h i j, hg, map_zero, mul_zero]
    exact hy hzero

private lemma inducedUnitOrthonormal_iff_support_eq_one :
    InducedUnitOrthonormal T B ↔ ∀ i, support T B i = 1 := by
  classical
  constructor
  · intro h i
    have horth := h.1
    have hdiag := h.2
    have hrel := reconstruct_support T B horth i i
    have hg1 : gram T B (i, i) (i, i) = 1 := hdiag (i, i)
    have hb : T.incl (support T B i) * B.b i = B.b i := by
      rw [hrel, hg1, map_one, mul_one]
    calc
      support T B i = T.expect (star (B.b i) * B.b i) := rfl
      _ = T.expect (star (B.b i) * (T.incl (support T B i) * B.b i)) := by
            rw [hb]
      _ = gram T B (i, i) (i, i) := coeff_eq_gram T B i i i
      _ = 1 := hg1
  · intro hsupp
    constructor
    · intro a b hab
      rcases a with ⟨i, j⟩
      rcases b with ⟨k, l⟩
      by_cases hik : i = k
      · subst k
        have hjl : j ≠ l := by
          intro hjl
          apply hab
          rw [hjl]
        rw [gram_formula T B i j i l]
        change T.expect (star (B.b j) * T.incl (support T B i) * B.b l) = 0
        rw [hsupp i, map_one, mul_one]
        exact B.orthogonal j l hjl
      · rw [gram_formula T B i j k l]
        have h0 : T.expect (star (B.b i) * B.b k) = 0 := B.orthogonal i k hik
        simp [h0]
    · intro a
      rcases a with ⟨i, j⟩
      rw [gram_formula T B i j i j]
      change T.expect (star (B.b j) * T.incl (support T B i) * B.b j) = 1
      rw [hsupp i, map_one, mul_one]
      exact hsupp j

theorem proof_claim : Claim := by
  intro N M A I _ _ _ _ _ _ _ _ _ _ _ T B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l
    exact gram_formula T B i j k l
  · exact inducedOrthogonal_iff_preserves T B
  · exact inducedProjectionOrthonormal_iff_preserves T B
  · intro h i j
    exact gram_diag_ne_zero_iff T B h i j
  · exact inducedUnitOrthonormal_iff_support_eq_one T B

end OMA.S_mo_532

theorem OMA.solution : type_of% @OMA.S_mo_532.main := by
  exact OMA.S_mo_532.proof_claim
