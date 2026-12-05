import OMAStatements.S_mo_343255

/-!
# Refutation for MathOverflow 343255

We refute `OMA.S_mo_343255.main` at dimension `n = 3` (note that `n = 0, 1, 2` satisfy the
negated existence claim, while `n = 3` fails for non-surjectivity onto the boundary).

For `x ∈ stdSimplex ℝ (Fin 3)`, set `s x = (1 - ∑ k, x k ^ 2) / 2 ∈ [0, 1/2]` and define
`g(x)_k = (1 - s x) * x_k + s x * (1 / 3)`.
- Since `0 ≤ s x ≤ 1/2` and `x ∈ stdSimplex`, `g x ∈ stdSimplex ℝ (Fin 3)` and `g` is continuous.
- At every vertex `Pi.single i 1`, `s x = 0`, so `g x = x`.
- Because `s` is `S_3`-invariant, `g` is `S_3`-equivariant everywhere on `stdSimplex ℝ (Fin 3)`,
  in particular on all `F_i ∪ F_j`.
- The boundary midpoint `m = ![0, 1/2, 1/2]` is not in the image of `g`: if `g x = m`, then
  coordinate `0` yields `(1 - s x) * x_0 + s x / 3 = 0`, forcing `s x = 0` and hence `x = m`,
  contradicting `s m = 1/4 ≠ 0`.
-/

namespace OMA.S_mo_343255_Proof

private noncomputable def s (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  (1 - ∑ k : Fin 3, x.1 k ^ 2) / 2

private lemma s_nonneg (x : stdSimplex ℝ (Fin 3)) : 0 ≤ s x := by
  have hle : ∀ k : Fin 3, x.1 k ≤ 1 := fun k => by
    have := Finset.single_le_sum (fun i _ => x.2.1 i) (Finset.mem_univ k)
    linarith [x.2.2]
  have hsq : ∑ k : Fin 3, x.1 k ^ 2 ≤ ∑ k : Fin 3, x.1 k := by
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [x.2.1 k, hle k]
  have hsum : ∑ k : Fin 3, x.1 k ^ 2 ≤ 1 := hsq.trans_eq x.2.2
  dsimp [s]
  linarith

private lemma s_le_half (x : stdSimplex ℝ (Fin 3)) : s x ≤ 1 / 2 := by
  have h0 : 0 ≤ ∑ k : Fin 3, x.1 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  dsimp [s]
  linarith

private noncomputable def gMap (x : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => (1 - s x) * x.1 k + s x * (1 / 3), by
    refine ⟨fun k => ?_, ?_⟩
    · have h1 := s_nonneg x
      have h2 := s_le_half x
      have h3 := x.2.1 k
      nlinarith
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, x.2.2]
      norm_num⟩

private lemma continuous_s : Continuous s := by
  unfold s
  exact (continuous_const.sub
    (continuous_finsetSum Finset.univ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).pow 2)).div_const 2

private lemma continuous_gMap : Continuous gMap := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact ((continuous_const.sub continuous_s).mul
    ((continuous_apply k).comp continuous_subtype_val)).add (continuous_s.mul continuous_const)

end OMA.S_mo_343255_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro hmain
  refine hmain 3 ⟨OMA.S_mo_343255_Proof.gMap, OMA.S_mo_343255_Proof.continuous_gMap, ?_, ?_, ?_⟩
  · intro i x hx
    have hs0 : OMA.S_mo_343255_Proof.s x = 0 := by
      have hsq : ∑ k : Fin 3, x.1 k ^ 2 = 1 := by
        rw [hx]
        fin_cases i <;> simp [Fin.sum_univ_three]
      dsimp [OMA.S_mo_343255_Proof.s]
      linarith
    ext k
    simp [OMA.S_mo_343255_Proof.gMap, hs0]
  · intro hsurj
    let m : stdSimplex ℝ (Fin 3) := ⟨![0, 1 / 2, 1 / 2], by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k <;> norm_num
      · simp [Fin.sum_univ_three]; norm_num⟩
    rcases hsurj m with ⟨x, hx⟩
    have h0 := congrArg (fun p : stdSimplex ℝ (Fin 3) => p.1 0) hx
    change (1 - OMA.S_mo_343255_Proof.s x) * x.1 0 + OMA.S_mo_343255_Proof.s x * (1 / 3) = 0 at h0
    have hs_nn := OMA.S_mo_343255_Proof.s_nonneg x
    have hs_hl := OMA.S_mo_343255_Proof.s_le_half x
    have hx0 := x.2.1 0
    have hterm1 : 0 ≤ (1 - OMA.S_mo_343255_Proof.s x) * x.1 0 := by nlinarith
    have hterm2 : 0 ≤ OMA.S_mo_343255_Proof.s x * (1 / 3) := by positivity
    have hs0 : OMA.S_mo_343255_Proof.s x = 0 := by nlinarith
    have hxm : x = m := by
      apply Subtype.ext
      funext k
      have hk := congrArg (fun p : stdSimplex ℝ (Fin 3) => p.1 k) hx
      simpa [OMA.S_mo_343255_Proof.gMap, hs0] using hk
    subst x
    have hsm : OMA.S_mo_343255_Proof.s m = 1 / 4 := by
      dsimp [OMA.S_mo_343255_Proof.s, m]
      simp [Fin.sum_univ_three]
      norm_num
    linarith
  · intro i j x y _ hy
    have hsq : ∑ k : Fin 3, y.1 k ^ 2 = ∑ k : Fin 3, x.1 k ^ 2 := by
      have hfun : (fun k : Fin 3 => y.1 k ^ 2) = fun k => x.1 (Equiv.swap i j k) ^ 2 := by
        funext k
        rw [hy]
        rfl
      rw [hfun]
      exact Equiv.sum_comp (Equiv.swap i j) (fun k => x.1 k ^ 2)
    have hsy : OMA.S_mo_343255_Proof.s y = OMA.S_mo_343255_Proof.s x := by
      dsimp [OMA.S_mo_343255_Proof.s]
      rw [hsq]
    funext k
    simp [OMA.S_mo_343255_Proof.gMap, hsy, hy]
