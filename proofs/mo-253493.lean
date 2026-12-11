import OMAStatements.S_mo_253493

open Matrix NormedSpace
open scoped BigOperators Matrix.Norms.Operator
open OMA.S_mo_253493

private def entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_apply_apply i j⟩

private theorem exp_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (i j : ι) :
    0 ≤ exp B i j := by
  have hp : ∀ (n : ℕ) (k l : ι), 0 ≤ (B ^ n) k l := by
    intro n
    induction n with
    | zero =>
      intro k l
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro k l
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (ih k p) (hB p l)
  have hs := (entry i j).hasSum (exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hsum : 0 ≤ ∑' n : ℕ, entry i j ((↑(Nat.factorial n) : ℝ)⁻¹ • B ^ n) := by
    apply tsum_nonneg
    intro n
    change 0 ≤ (↑(Nat.factorial n) : ℝ)⁻¹ * (B ^ n) i j
    exact mul_nonneg (by positivity) (hp n i j)
  rw [hs.tsum_eq] at hsum
  exact hsum

/- A scalar diagonal shift gives entrywise nonnegativity of the exponential. -/
private theorem shifted_exp_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (hc : ∀ i j, 0 ≤ (A + c • 1) i j)
    {s : ℝ} (hs : 0 ≤ s) (i j : ι) : 0 ≤ exp (s • A) i j := by
  let B : Matrix ι ι ℝ := s • (A + c • 1)
  let k : ℝ := -(s * c)
  have hB : ∀ p q, 0 ≤ B p q := fun p q => mul_nonneg hs (hc p q)
  have heq : s • A = B + k • 1 := by
    dsimp [B, k]
    rw [smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have hdiag : k • (1 : Matrix ι ι ℝ) = diagonal (fun _ => k) := by
    ext p q
    by_cases h : p = q <;> simp [Matrix.smul_apply, Matrix.diagonal, h]
  rw [heq, Matrix.exp_add_of_commute _ _ ((Commute.one_right B).smul_right k),
    hdiag, Matrix.exp_diagonal, Matrix.mul_diagonal]
  exact mul_nonneg (exp_entry_nonneg B hB i j) (by
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    exact (Real.exp_pos _).le)

/- Differentiate the barrier after propagation from time s to time t. -/
private theorem barrier_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (t s : ℝ) (i : ι) :
    let g := fun u j => Real.exp (u * d j)
    let E := fun u => exp ((t - u) • A)
    HasDerivAt (fun u => (E u).mulVec (g u) i)
      ((E s).mulVec ((fun j => g s j * d j) - A.mulVec (g s)) i) s := by
  dsimp
  let E : ℝ → Matrix ι ι ℝ := fun u => exp ((t - u) • A)
  let g : ℝ → ι → ℝ := fun u j => Real.exp (u * d j)
  change HasDerivAt (fun u => (E u).mulVec (g u) i)
    ((E s).mulVec ((fun j => g s j * d j) - A.mulVec (g s)) i) s
  have hE :=
    (hasDerivAt_exp_smul_const A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
  have hEntry (j : ι) : HasDerivAt (fun u => E u i j) (-(E s * A) i j) s := by
    have h := (entry i j).hasFDerivAt.comp_hasDerivAt s hE
    change HasDerivAt (fun u => E u i j) ((-1 : ℝ) * ((E s * A) i j)) s at h
    simpa only [neg_mul, one_mul] using h
  have hg (j : ι) : HasDerivAt (fun u => g u j) (g s j * d j) s := by
    simpa [g, Function.comp_def] using (Real.hasDerivAt_exp (s * d j)).comp s
      ((hasDerivAt_id s).mul_const (d j))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hEntry j).mul (hg j)
  have hvalue :
      (∑ j, ((-(E s * A) i j) * g s j + E s i j * (g s j * d j))) =
        (E s).mulVec ((fun j => g s j * d j) - A.mulVec (g s)) i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    exact add_comm _ _
  rw [← hvalue]
  exact hsum

private theorem neighbor_card {N : ℕ} (i : Fin (2 * N + 1)) :
    (Finset.univ.filter (Adjacent i)).card ≤ 2 := by
  classical
  let neighbors := Finset.univ.filter (Adjacent i)
  rw [← Finset.card_image_of_injective neighbors Fin.val_injective]
  calc
    (neighbors.image Fin.val).card ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hj' with h | h
      · exact Or.inr h.symm
      · exact Or.inl (by omega)
    _ ≤ 2 := Finset.card_le_two

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_253493.main := by
  intro a b t ha hb ht
  let K : ℝ := 2 * b * Real.exp a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.exp (a + K), Real.exp (a + K), Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro N i j hij
  let ι := Fin (2 * N + 1)
  let d := diagonalRate N a
  let A := tridiagonal N a b
  let g (c s : ℝ) (p : ι) := Real.exp (s * (d p + c))
  have haN : ∀ p q : ι, 0 ≤ (A + (a * N) • 1) p q := by
    intro p q
    by_cases h : p = q
    · subst q
      have hn : ¬ Adjacent p p := by unfold Adjacent; omega
      simp only [A, tridiagonal, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.of_apply, hn, if_false, add_zero, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, diagonalRate]
      have hp : (0 : ℝ) ≤ p.val := by positivity
      nlinarith
    · simp only [A, tridiagonal, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.of_apply, zero_add, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, add_zero]
      split <;> positivity
  have hpos (s : ℝ) (hs : s ∈ Set.Icc 0 t) (p q : ι) :
      0 ≤ exp ((t - s) • A) p q :=
    shifted_exp_entry_nonneg A (a * N) haN (sub_nonneg.mpr hs.2) p q
  have hrate (p q : ι) (h : Adjacent p q) : d q ≤ d p + a := by
    have hn : q.val ≤ p.val + 1 := by rcases h with h | h <;> omega
    have hr : (q.val : ℝ) ≤ (p.val : ℝ) + 1 := by exact_mod_cast hn
    dsimp [d, diagonalRate]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hr)]
  have hexp (s : ℝ) (hs : s ∈ Set.Icc 0 t) (p q : ι) (h : Adjacent p q) :
      ∀ c : ℝ, g c s q ≤ g c s p * Real.exp a := by
    intro c
    dsimp only [g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hst : s ≤ 1 := hs.2.trans ht.2
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr (hrate p q h)),
      mul_nonneg ha (sub_nonneg.mpr hst)]
  have hrow (c s : ℝ) (p : ι) :
      A.mulVec (g c s) p = d p * g c s p +
        ∑ q ∈ Finset.univ.filter (Adjacent p), b * g c s q := by
    change (diagonal d + Matrix.of (fun p q => if Adjacent p q then b else 0)).mulVec
      (g c s) p = _
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
      Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : Adjacent p q <;> simp [h]
  have hsub (s : ℝ) (p : ι) :
      g 0 s p * (d p + 0) ≤ A.mulVec (g 0 s) p := by
    rw [hrow]
    have hsum : 0 ≤ ∑ q ∈ Finset.univ.filter (Adjacent p), b * g 0 s q :=
      Finset.sum_nonneg fun q _ => mul_nonneg hb.le (Real.exp_pos _).le
    linarith
  have hsup (s : ℝ) (hs : s ∈ Set.Icc 0 t) (p : ι) :
      A.mulVec (g K s) p ≤ g K s p * (d p + K) := by
    rw [hrow]
    have hsum : (∑ q ∈ Finset.univ.filter (Adjacent p), b * g K s q) ≤
        K * g K s p := by
      calc
        _ ≤ ∑ _q ∈ Finset.univ.filter (Adjacent p), b * (g K s p * Real.exp a) := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left (hexp s hs p q (Finset.mem_filter.mp hq).2 K) hb.le
        _ = ((Finset.univ.filter (Adjacent p)).card : ℝ) * (b * (g K s p * Real.exp a)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * g K s p := by
          have hcard : ((Finset.univ.filter (Adjacent p)).card : ℝ) ≤ 2 := by
            exact_mod_cast neighbor_card p
          calc
            _ ≤ 2 * (b * (g K s p * Real.exp a)) :=
              mul_le_mul_of_nonneg_right hcard (by dsimp [g]; positivity)
            _ = _ := by dsimp [K]; ring
    linarith
  have hbarr (p : ι) : g 0 t p ≤ solutionVector N a b t p ∧
      solutionVector N a b t p ≤ g K t p := by
    let F (c s : ℝ) := (exp ((t - s) • A)).mulVec (g c s) p
    let D (c s : ℝ) := (exp ((t - s) • A)).mulVec
      ((fun q => g c s q * (d q + c)) - A.mulVec (g c s)) p
    have hd (c s : ℝ) : HasDerivAt (F c) (D c s) s :=
      barrier_deriv A (fun q => d q + c) t s p
    have hcont (c : ℝ) : ContinuousOn (F c) (Set.Icc 0 t) :=
      fun s _ => (hd c s).continuousAt.continuousWithinAt
    have hdiff (c : ℝ) : DifferentiableOn ℝ (F c) (interior (Set.Icc 0 t)) :=
      fun s _ => (hd c s).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn (F 0) (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcont 0) (hdiff 0)
      intro s hs
      rw [(hd 0 s).deriv]
      simp only [D, Matrix.mulVec, dotProduct, Pi.sub_apply]
      exact Finset.sum_nonpos fun q _ =>
        mul_nonpos_of_nonneg_of_nonpos (hpos s (interior_subset hs) p q)
          (sub_nonpos.mpr (hsub s q))
    have hmono : MonotoneOn (F K) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcont K) (hdiff K)
      intro s hs
      rw [(hd K s).deriv]
      simp only [D, Matrix.mulVec, dotProduct, Pi.sub_apply]
      exact Finset.sum_nonneg fun q _ =>
        mul_nonneg (hpos s (interior_subset hs) p q)
          (sub_nonneg.mpr (hsup s (interior_subset hs) q))
    have hzero (c : ℝ) : F c 0 = solutionVector N a b t p := by
      simp [F, g, A, solutionVector]
      rfl
    have htime (c : ℝ) : F c t = g c t p := by
      simp [F, exp_zero, Matrix.one_mulVec]
    have h0 : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
    have h1 : t ∈ Set.Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
    constructor
    · simpa only [htime, hzero] using hanti h0 h1 ht.1
    · simpa only [htime, hzero] using hmono h0 h1 ht.1
  have hquot (p q : ι) (h : Adjacent p q) :
      solutionVector N a b t q / solutionVector N a b t p ≤ Real.exp (a + K) := by
    have hp : 0 < solutionVector N a b t p := (Real.exp_pos _).trans_le (hbarr p).1
    apply (div_le_iff₀ hp).2
    calc
      solutionVector N a b t q ≤ g K t q := (hbarr q).2
      _ ≤ Real.exp (a + K) * g 0 t p := by
        dsimp only [g]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiff : d q + K ≤ d p + (a + K) := by linarith [hrate p q h]
        nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hdiff),
          mul_nonneg (add_nonneg ha hK) (sub_nonneg.mpr ht.2)]
      _ ≤ Real.exp (a + K) * solutionVector N a b t p :=
        mul_le_mul_of_nonneg_left (hbarr p).1 (Real.exp_pos _).le
  exact ⟨hquot i j (Or.inl hij), hquot j i (Or.inr hij)⟩
