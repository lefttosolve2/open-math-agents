import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4

/-!
# Univariate root bound for a bivariate polynomial restricted to a line

Restricting `G : MvPolynomial (Fin 2) ℝ` along the affine parametrization
`t ↦ AffineMap.lineMap a b t = t • (b - a) + a` of `line[ℝ, a, b]` produces a
univariate polynomial `P : Polynomial ℝ` of degree at most `G.totalDegree`.
Because `G` does not vanish identically on `line[ℝ, a, b]`, `P ≠ 0`, and since
`a ≠ b` makes `AffineMap.lineMap a b` injective, the roots of `G` in `S ∩ line[ℝ, a, b]`
inject into `P.roots.toFinset`, giving cardinality at most `P.natDegree ≤ G.totalDegree`.
-/

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4
-- Credit: @tarnhold

open EuclideanGeometry

private lemma natDegree_aeval_linear_le (f : Fin 2 → Polynomial ℝ)
    (hf : ∀ i, (f i).natDegree ≤ 1) (G : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval f G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have h1 : (Polynomial.C (G.coeff d) * d.prod fun i e => f i ^ e).natDegree ≤
      (d.prod fun i e => f i ^ e).natDegree :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => f i ^ e).natDegree ≤ d.sum fun _ e => e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    calc (f i ^ d i).natDegree ≤ d i * (f i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hf i)
      _ = d i := mul_one _
  have h3 : (d.sum fun _ e => e) ≤ G.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hd
  exact h1.trans (h2.trans h3)

private lemma eval_aeval_lineMap (a b : ℝ²) (t : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X) G).eval t =
      MvPolynomial.eval (fun i => (AffineMap.lineMap a b t) i) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  classical
  intro G S a b hab hnz
  let f : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X
  let P : Polynomial ℝ := MvPolynomial.aeval f G
  have hfdeg : ∀ i, (f i).natDegree ≤ 1 := by
    intro i
    dsimp [f]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hPdeg : P.natDegree ≤ G.totalDegree := natDegree_aeval_linear_le f hfdeg G
  have heval : ∀ t : ℝ, P.eval t = MvPolynomial.eval (fun i => (AffineMap.lineMap a b t) i) G :=
    fun t => eval_aeval_lineMap a b t G
  have hPne : P ≠ 0 := by
    obtain ⟨p, hpL, hpG⟩ := hnz
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
    intro hP0
    have h0 : P.eval t = 0 := by rw [hP0]; simp
    rw [heval t, ht] at h0
    exact hpG h0
  have hline_inj : Function.Injective (AffineMap.lineMap a b : ℝ → ℝ²) := by
    intro t1 t2 h
    have hsub : (t1 - t2) • (b - a) = 0 := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] at h
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_right_cancel h)
    rcases smul_eq_zero.mp hsub with ht | hba
    · exact sub_eq_zero.mp ht
    · exact (hab (sub_eq_zero.mp hba).symm).elim
  let Z := S.filter (fun p => p ∈ line[ℝ, a, b] ∧ MvPolynomial.eval (fun i => p i) G = 0)
  have hex : ∀ p : Z, ∃ t : ℝ, AffineMap.lineMap a b t = p.val := fun p =>
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp p.property).2.1
  choose τ hτ using hex
  let g : Z → P.roots.toFinset := fun p =>
    ⟨τ p, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (by
      rw [Polynomial.IsRoot, heval (τ p), hτ p]
      exact (Finset.mem_filter.mp p.property).2.2))⟩
  have hg_inj : Function.Injective g := by
    intro p q h
    have ht : τ p = τ q := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hτ p, ← hτ q, ht]
  have hcard1 : Z.card ≤ P.roots.toFinset.card := by
    have h := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe] using h
  have hcard2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have hcard3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  exact hcard1.trans (hcard2.trans (hcard3.trans hPdeg))
