import OMAReductions.R_arxiv_2502_17274_R1_H1_R1

-- Step arxiv-2502.17274.R1.H1.R1.H1: distinct increasing negative roots of A(n-1).
-- Credit: @ywd05 (reciprocal-root transport and extension from Fin to Nat).
-- Reused proved declarations: @xor2k's accepted root proof, through the complete
-- theorem exists_pPoly_interlacing_roots. No root solution is assumed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53124819185bb1f68ff223808b3d3d76b7ae078c/proofs/arxiv-2502.17274.lean
-- The source at this revision has blob SHA c44bcf12c9571048a48e21df0e8ba04453204849.

open scoped BigOperators

namespace Arxiv250217274

noncomputable def scaledPowerR (k : ℕ) (a : ℝ) : Polynomial ℝ :=
  Polynomial.C (a ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

noncomputable def fPoly (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), scaledPowerR (n - j) ((j : ℝ) + 1)

noncomputable def negUnitPolyR (n : ℕ) : Polynomial ℝ :=
  fPoly n + fPoly (n - 1) - scaledPowerR n (-1)

lemma map_scaledPowerR (k : ℕ) (a : ℝ) :
    (scaledPowerR k a).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.scaledPower k (a : ℂ) := by
  simp only [scaledPowerR, OMA.S_arxiv_2502_17274.scaledPower, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Complex.coe_algebraMap]
  congr 2
  push_cast
  rfl

lemma map_fPoly (n : ℕ) :
    (fPoly n).map (algebraMap ℝ ℂ) =
      ∑ j ∈ Finset.range (n + 1),
        OMA.S_arxiv_2502_17274.scaledPower (n - j) ((j : ℂ) + 1) := by
  simp only [fPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa using map_scaledPowerR (n - j) ((j : ℝ) + 1)

lemma map_negUnitPolyR {n : ℕ} (hn : 1 ≤ n) :
    (negUnitPolyR n).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.negativeUnitPolynomial n := by
  simp only [negUnitPolyR, OMA.S_arxiv_2502_17274.negativeUnitPolynomial,
    Polynomial.map_sub, Polynomial.map_add, map_fPoly]
  have hsub : (scaledPowerR n (-1)).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.scaledPower n (-1) := by
    simpa using map_scaledPowerR n (-1)
  rw [hsub]
  have hrange : n - 1 + 1 = n := by omega
  rw [hrange]

lemma coeff_scaledPowerR (k : ℕ) (a : ℝ) (m : ℕ) :
    (scaledPowerR k a).coeff m = if m = k then a ^ k / (k.factorial : ℝ) else 0 := by
  simp [scaledPowerR]

lemma coeff_fPoly (n k : ℕ) :
    (fPoly n).coeff k =
      if k ≤ n then ((n - k : ℕ) + 1 : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
  simp only [fPoly, Polynomial.finsetSum_coeff, coeff_scaledPowerR]
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    rw [Finset.sum_eq_single (n - k)]
    · have hsub : n - (n - k) = k := Nat.sub_sub_self hk
      simp [hsub]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have : ¬ (k = n - j) := by omega
      simp [this]
    · intro hmem
      rw [Finset.mem_range] at hmem
      omega
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : ¬ (k = n - j) := by omega
    simp [this]

lemma eval_zero_fPoly (n : ℕ) : (fPoly n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_fPoly]
  simp

lemma eval_zero_negUnitPolyR {n : ℕ} (hn : 1 ≤ n) :
    (negUnitPolyR n).eval 0 = 2 := by
  simp only [negUnitPolyR, Polynomial.eval_sub, Polynomial.eval_add, eval_zero_fPoly]
  have hz : (scaledPowerR n (-1)).eval 0 = 0 := by
    simp only [scaledPowerR, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  rw [hz]
  norm_num

lemma coeff_negUnitPolyR_eq_zero_of_gt {n k : ℕ} (hk : n < k) :
    (negUnitPolyR n).coeff k = 0 := by
  simp only [negUnitPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_fPoly,
    coeff_scaledPowerR]
  have h1 : ¬ k ≤ n := by omega
  have h2 : ¬ k ≤ n - 1 := by omega
  have h3 : ¬ k = n := by omega
  simp [h1, h2, h3]

lemma coeff_negUnitPolyR_self (n : ℕ) (hn : 1 ≤ n) :
    (negUnitPolyR n).coeff n = (1 - (-1 : ℝ) ^ n) / (n.factorial : ℝ) := by
  simp only [negUnitPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_fPoly,
    coeff_scaledPowerR]
  have h2 : ¬ n ≤ n - 1 := by omega
  simp [h2]
  ring

lemma coeff_negUnitPolyR_pred {n : ℕ} (hn : 2 ≤ n) :
    (negUnitPolyR n).coeff (n - 1) =
      ((2 : ℝ) ^ (n - 1) + 1) / ((n - 1).factorial : ℝ) := by
  simp only [negUnitPolyR, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_fPoly,
    coeff_scaledPowerR]
  have h1 : n - 1 ≤ n := by omega
  have h2 : n - 1 ≤ n - 1 := le_rfl
  have h3 : ¬ (n - 1 = n) := by omega
  rw [if_pos h1, if_pos h2, if_neg h3]
  have hsub1 : n - (n - 1) = 1 := by omega
  have hsub2 : n - 1 - (n - 1) = 0 := Nat.sub_self _
  rw [hsub1, hsub2]
  norm_num
  ring

lemma natDegree_negUnitPolyR_odd {n : ℕ} (hn : Odd n) :
    (negUnitPolyR n).natDegree = n := by
  have hn1 : 1 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    omega
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
      coeff_negUnitPolyR_eq_zero_of_gt hk
  · rw [coeff_negUnitPolyR_self n hn1, hn.neg_one_pow]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    positivity

lemma natDegree_negUnitPolyR_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (negUnitPolyR n).natDegree = n - 1 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    by_cases hkn : k = n
    · subst hkn
      rw [coeff_negUnitPolyR_self k (by omega), he.neg_one_pow]
      simp
    · exact coeff_negUnitPolyR_eq_zero_of_gt (by omega)
  · rw [coeff_negUnitPolyR_pred hn]
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    positivity

lemma negUnitPolyR_ne_zero {n : ℕ} (hn : 1 ≤ n) : negUnitPolyR n ≠ 0 := by
  intro h
  have := eval_zero_negUnitPolyR hn
  rw [h, Polynomial.eval_zero] at this
  norm_num at this

lemma second_conjunct :
    ∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  intro N
  induction N with
  | zero =>
    refine ⟨1, one_pos, fun n _ hn => by omega⟩
  | succ N ih =>
    rcases ih with ⟨r₁, hr₁, hprev⟩
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨1, one_pos, fun n hn1 hn => by omega⟩
    · have hN1 : 1 ≤ N := by omega
      have heval0 : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (0 : ℂ) = 2 := by
        rw [← map_negUnitPolyR hN1, Polynomial.eval_map, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero, eval_zero_negUnitPolyR hN1]
        norm_num
      have hcont : Continuous fun x : ℝ =>
          (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (x : ℂ) :=
        (Polynomial.continuous _).comp Complex.continuous_ofReal
      have hne : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval ((0 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_zero, heval0]
        norm_num
      have hev : ∀ᶠ x : ℝ in nhds (0 : ℝ),
          (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (x : ℂ) ≠ 0 :=
        hcont.continuousAt.eventually_ne hne
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      refine ⟨min r₁ δ, lt_min hr₁ hδ, fun n hn1 hnN x hrx hx0 hroot => ?_⟩
      by_cases hn_lt : n < N
      · exact hprev n hn1 hn_lt x (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hrx) hx0 hroot
      · have hn_eq : n = N := by omega
        subst hn_eq
        have hdist : dist x (0 : ℝ) < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonpos hx0]
          have : -δ < x := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hrx
          linarith
        exact hball hdist hroot

lemma all_complex_roots_neg_real_simple {p : Polynomial ℝ} (hp : p ≠ 0)
    (r : Fin p.natDegree → ℝ)
    (hr_inj : Function.Injective r)
    (hr_neg : ∀ i, r i < 0)
    (hr_root : ∀ i, p.IsRoot (r i)) :
    ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (p.map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0 := by
  let q := p.map (algebraMap ℝ ℂ)
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp
  have hqdeg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective p
  let S : Finset ℂ := Finset.univ.image (fun i => (r i : ℂ))
  have hinjC : Function.Injective (fun i => (r i : ℂ)) :=
    Complex.ofReal_injective.comp hr_inj
  have hScard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injective _ hinjC, Finset.card_fin]
  have hS_le : S.val ≤ q.roots := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hc]
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      have hqr : q.IsRoot (r i : ℂ) := by
        simpa [q] using (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective).mpr (hr_root i)
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hq0).mpr hqr)
    · have hc0 : S.val.count c = 0 := Multiset.count_eq_zero.mpr hc
      rw [hc0]
      exact Nat.zero_le _
  have hcard_le : q.roots.card ≤ S.val.card := by
    have h1 := Polynomial.card_roots' q
    have h2 : S.val.card = S.card := rfl
    omega
  have hroots_eq : q.roots = S.val :=
    (Multiset.eq_of_le_of_card_le hS_le hcard_le).symm
  intro z hz
  have hz_mem : z ∈ q.roots := (Polynomial.mem_roots hq0).mpr hz
  rw [hroots_eq] at hz_mem
  have hzS : z ∈ S := hz_mem
  rcases Finset.mem_image.mp hzS with ⟨i, _, rfl⟩
  refine ⟨Complex.ofReal_im _, hr_neg i, ?_⟩
  have hmult : q.rootMultiplicity (r i : ℂ) = 1 := by
    rw [← Polynomial.count_roots, hroots_eq]
    exact Multiset.count_eq_one_of_mem S.nodup hzS
  have hdvd : Polynomial.X - Polynomial.C (r i : ℂ) ∣ q :=
    Polynomial.dvd_iff_isRoot.mpr hz
  rcases hdvd with ⟨g, hg⟩
  have hg_nroot : ¬ g.IsRoot (r i : ℂ) := by
    intro hgr
    have hdvd2 : (Polynomial.X - Polynomial.C (r i : ℂ)) ^ 2 ∣ q := by
      rcases Polynomial.dvd_iff_isRoot.mpr hgr with ⟨h, hh⟩
      refine ⟨h, ?_⟩
      rw [hg, hh]
      ring
    have hle : 2 ≤ q.rootMultiplicity (r i : ℂ) :=
      (Polynomial.le_rootMultiplicity_iff hq0).mpr hdvd2
    omega
  have hderiv : q.derivative = g + (Polynomial.X - Polynomial.C (r i : ℂ)) * g.derivative := by
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]
  exact hg_nroot

lemma negUnitPolyR_one_eq :
    negUnitPolyR 1 = Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
  ext k
  rcases k with _ | _ | k
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · have hk : 1 < k + 2 := by omega
    rw [coeff_negUnitPolyR_eq_zero_of_gt hk]
    simp

lemma negUnitPolyR_two_eq :
    negUnitPolyR 2 = Polynomial.C 3 * Polynomial.X + Polynomial.C 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]
  · have hk : 2 < k + 3 := by omega
    rw [coeff_negUnitPolyR_eq_zero_of_gt hk]
    simp

lemma first_conjunct_one :
    ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 1).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 1).derivative.eval z ≠ 0 := by
  rw [← map_negUnitPolyR (le_refl 1)]
  have hdeg : (negUnitPolyR 1).natDegree = 1 :=
    natDegree_negUnitPolyR_odd (by decide : Odd 1)
  have : Subsingleton (Fin (negUnitPolyR 1).natDegree) := by
    rw [hdeg]; infer_instance
  let r : Fin (negUnitPolyR 1).natDegree → ℝ := fun _ => -1
  refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero (le_refl 1)) r
    (fun i j _ => Subsingleton.elim i j) (fun _ => by norm_num) ?_
  intro i
  rw [Polynomial.IsRoot, negUnitPolyR_one_eq]
  simp [r]

lemma first_conjunct_two :
    ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 2).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 2).derivative.eval z ≠ 0 := by
  rw [← map_negUnitPolyR (by decide : 1 ≤ 2)]
  have hdeg : (negUnitPolyR 2).natDegree = 1 :=
    natDegree_negUnitPolyR_even (le_refl 2) (by decide : Even 2)
  have : Subsingleton (Fin (negUnitPolyR 2).natDegree) := by
    rw [hdeg]; infer_instance
  let r : Fin (negUnitPolyR 2).natDegree → ℝ := fun _ => -(2 / 3 : ℝ)
  refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero (by decide : 1 ≤ 2)) r
    (fun i j _ => Subsingleton.elim i j) (fun _ => by norm_num) ?_
  intro i
  rw [Polynomial.IsRoot, negUnitPolyR_two_eq]
  simp [r]
  norm_num

noncomputable def pTilde (n : ℕ) (s : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j)) *
      Polynomial.X ^ j

noncomputable def pPoly (n : ℕ) : Polynomial ℝ := pTilde n 1

noncomputable def SPoly (n : ℕ) : Polynomial ℝ :=
  pPoly n + Polynomial.C (n : ℝ) * Polynomial.X * pPoly (n - 1)

lemma eval_pTilde (n : ℕ) (s y : ℝ) :
    (pTilde n s).eval y =
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j) * y ^ j := by
  simp only [pTilde, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

lemma eval_pPoly_inv (n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    (pPoly n).eval y = (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ := by
  rw [pPoly, eval_pTilde]
  simp only [fPoly, Polynomial.eval_finsetSum, scaledPowerR, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjn : j ≤ n := by omega
  have hpow : y ^ n * (y⁻¹) ^ (n - j) = y ^ j := by
    rw [inv_pow]
    have hsplit : y ^ n = y ^ j * y ^ (n - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    have hynj : y ^ (n - j) ≠ 0 := pow_ne_zero _ hy
    field_simp [hynj]
  have hadd : (1 : ℝ) + (j : ℝ) = ((j : ℝ) + 1) := add_comm _ _
  rw [hadd]
  calc
    (n.factorial : ℝ) / ((n - j).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - j) * y ^ j
      = (n.factorial : ℝ) * (y ^ n * (y⁻¹) ^ (n - j)) *
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) := by
          rw [hpow]; ring
    _ = (n.factorial : ℝ) * y ^ n *
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (y⁻¹) ^ (n - j)) := by ring

lemma eval_SPoly_sub_eq {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≠ 0) :
    (SPoly n).eval y - (-1 : ℝ) ^ n =
      (n.factorial : ℝ) * y ^ n * (negUnitPolyR n).eval y⁻¹ := by
  simp only [SPoly, negUnitPolyR, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [eval_pPoly_inv n hy, eval_pPoly_inv (n - 1) hy]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hpow : y ^ n = y * y ^ (n - 1) := by
    have : n = 1 + (n - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hsc : (scaledPowerR n (-1)).eval y⁻¹ = (-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n := by
    simp [scaledPowerR]
  rw [hsc]
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hyn0 : y ^ n ≠ 0 := pow_ne_zero n hy
  calc
    (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ +
        (n : ℝ) * y * (((n - 1).factorial : ℝ) * y ^ (n - 1) * (fPoly (n - 1)).eval y⁻¹) -
        (-1 : ℝ) ^ n
      = (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ +
          (n.factorial : ℝ) * y ^ n * (fPoly (n - 1)).eval y⁻¹ -
          (n.factorial : ℝ) * y ^ n * ((-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n) := by
        congr 1
        · congr 1
          rw [hfac, hpow]
          ring
        · rw [inv_pow]
          field_simp [hfac0, hyn0]
    _ = (n.factorial : ℝ) * y ^ n *
          ((fPoly n).eval y⁻¹ + (fPoly (n - 1)).eval y⁻¹ -
            (-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n) := by ring

lemma eval_pTilde_zero_y (n : ℕ) (s : ℝ) : (pTilde n s).eval 0 = s ^ n := by
  rw [eval_pTilde, Finset.sum_eq_single 0]
  · have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hfac]
  · intro j _ hj0
    simp [zero_pow hj0]
  · intro hmem
    simp at hmem

lemma pTilde_zero_s {n : ℕ} (hn : 1 ≤ n) :
    pTilde n 0 = Polynomial.C (n : ℝ) * Polynomial.X * pPoly (n - 1) := by
  simp only [pTilde, pPoly]
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, zero_add, Nat.cast_zero, zero_pow hn0, mul_zero,
    Polynomial.C_0, zero_mul, add_zero]
  have hr : (n - 1) + 1 = n := by omega
  conv_rhs => rw [hr]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hsub1 : n - (j + 1) = (n - 1) - j := by omega
  rw [hsub1]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have hpow : (Polynomial.X : Polynomial ℝ) ^ (j + 1) =
      (Polynomial.X : Polynomial ℝ) * (Polynomial.X : Polynomial ℝ) ^ j := by
    rw [pow_succ']
  have hadd : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by
    push_cast
    ring
  rw [hfac, hpow, hadd]
  have hcoef : (n : ℝ) * ((n - 1).factorial : ℝ) / ((n - 1 - j).factorial : ℝ) *
      (1 + (j : ℝ)) ^ (n - 1 - j) =
    (n : ℝ) * (((n - 1).factorial : ℝ) / ((n - 1 - j).factorial : ℝ) *
      (1 + (j : ℝ)) ^ (n - 1 - j)) := by ring
  rw [hcoef, Polynomial.C_mul]
  ring

lemma hasDerivAt_eval_pTilde_s {n : ℕ} (hn : 1 ≤ n) (y s : ℝ) :
    HasDerivAt (fun t => (pTilde n t).eval y) ((n : ℝ) * (pTilde (n - 1) s).eval y) s := by
  have hfun : (fun t => (pTilde n t).eval y) = fun t =>
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (t + j) ^ (n - j) * y ^ j := by
    ext t
    exact eval_pTilde n t y
  rw [hfun]
  have hsum : HasDerivAt
      (fun t => ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (t + j) ^ (n - j) * y ^ j)
      (∑ j ∈ Finset.range (n + 1),
        if j = n then 0 else
          (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            (s + j) ^ ((n - 1) - j) * y ^ j)) s := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjn : j = n
    · subst hjn
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact hasDerivAt_const s _
    · rw [if_neg hjn]
      have hjn_lt : j < n := by omega
      have hlin : HasDerivAt (fun t : ℝ => t + (j : ℝ)) 1 s :=
        (hasDerivAt_id s).add_const (j : ℝ)
      have hpow0 := hlin.fun_pow (n - j)
      rw [mul_one] at hpow0
      have hconst := (hpow0.const_mul ((n.factorial : ℝ) / ((n - j).factorial : ℝ))).mul_const (y ^ j)
      have hfac1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      have hfac2 : ((n - j).factorial : ℝ) =
          ((n - j : ℕ) : ℝ) * (((n - 1) - j).factorial : ℝ) := by
        have hsub : n - j - 1 = (n - 1) - j := by omega
        rw [← hsub]
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n - j ≠ 0)).symm
      have hnj0 : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : n - j - 1 = (n - 1) - j := by omega
      have heq : (n.factorial : ℝ) / ((n - j).factorial : ℝ) *
            (((n - j : ℕ) : ℝ) * (s + (j : ℝ)) ^ (n - j - 1)) * y ^ j =
          (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            (s + (j : ℝ)) ^ ((n - 1) - j) * y ^ j) := by
        rw [hsub, hfac1, hfac2]
        field_simp [hnj0]
      rwa [heq] at hconst
  convert hsum using 1
  rw [Finset.sum_range_succ, if_pos rfl, add_zero]
  have hcongr : ∑ j ∈ Finset.range n,
      (if j = n then (0 : ℝ) else
        (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
          (s + j) ^ ((n - 1) - j) * y ^ j)) =
      ∑ j ∈ Finset.range n,
        (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
          (s + j) ^ ((n - 1) - j) * y ^ j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  rw [hcongr, ← Finset.mul_sum, eval_pTilde]
  have hr : (n - 1) + 1 = n := by omega
  rw [hr]

lemma coeff_pTilde_eq_zero_of_gt {n k : ℕ} (s : ℝ) (hk : n < k) :
    (pTilde n s).coeff k = 0 := by
  simp only [pTilde, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have : k ≠ j := by omega
  simp [this]

lemma coeff_pTilde_self (n : ℕ) (s : ℝ) :
    (pTilde n s).coeff n = (n.factorial : ℝ) := by
  simp only [pTilde, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    simp [hne.symm]
  · intro hmem
    simp at hmem

lemma natDegree_pTilde (n : ℕ) (s : ℝ) : (pTilde n s).natDegree = n := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
      coeff_pTilde_eq_zero_of_gt s hk
  · rw [coeff_pTilde_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma coeff_SPoly_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    (SPoly n).coeff k = 0 := by
  simp only [SPoly, Polynomial.coeff_add, pPoly]
  rw [coeff_pTilde_eq_zero_of_gt 1 hk]
  have hmul : (Polynomial.C (n : ℝ) * Polynomial.X * pTilde (n - 1) 1).coeff k = 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    rcases k with _ | k
    · omega
    · rw [Polynomial.coeff_X_mul]
      rw [coeff_pTilde_eq_zero_of_gt 1 (by omega)]
      simp
  rw [hmul, add_zero]

lemma coeff_SPoly_self {n : ℕ} (hn : 1 ≤ n) :
    (SPoly n).coeff n = 2 * (n.factorial : ℝ) := by
  simp only [SPoly, Polynomial.coeff_add, pPoly, coeff_pTilde_self]
  rw [mul_assoc, Polynomial.coeff_C_mul]
  have hsplit : n = (n - 1) + 1 := by omega
  have hcoeff : (Polynomial.X * pTilde (n - 1) 1).coeff n = (pTilde (n - 1) 1).coeff (n - 1) := by
    conv_lhs => rw [hsplit]
    exact Polynomial.coeff_X_mul _ _
  rw [hcoeff, coeff_pTilde_self]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  rw [hfac]
  ring

lemma natDegree_SPoly {n : ℕ} (hn : 1 ≤ n) : (SPoly n).natDegree = n := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
      coeff_SPoly_eq_zero_of_gt hn hk
  · rw [coeff_SPoly_self hn]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    positivity

lemma pos_neg_one_pow_eval_of_le {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : 0 < p.coeff n) :
    ∃ M < 0, ∀ y ≤ M, 0 < (-1 : ℝ) ^ n * p.eval y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨-1, by norm_num, fun y _ => ?_⟩
    have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [hp, Polynomial.eval_C]
    simpa using hlead
  · let B : ℝ := ∑ k ∈ Finset.range n, |p.coeff k|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM : -(1 + B / p.coeff n) < 0 := by
      have : 0 < 1 + B / p.coeff n := by positivity
      linarith
    refine ⟨-(1 + B / p.coeff n), hM, fun y hy => ?_⟩
    have hy_neg : 1 + B / p.coeff n ≤ -y := by linarith
    have hmy_pos : 0 < -y := by
      have : 0 ≤ B / p.coeff n := div_nonneg hB hlead.le
      linarith
    have hmy_ge1 : 1 ≤ -y := by
      have : 0 ≤ B / p.coeff n := div_nonneg hB hlead.le
      linarith
    have heval : p.eval y = p.coeff n * y ^ n + ∑ k ∈ Finset.range n, p.coeff k * y ^ k := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
    rw [heval, mul_add]
    have hlead_term : (-1 : ℝ) ^ n * (p.coeff n * y ^ n) = p.coeff n * (-y) ^ n := by
      calc
        (-1 : ℝ) ^ n * (p.coeff n * y ^ n) = p.coeff n * ((-1 : ℝ) * y) ^ n := by
          rw [mul_pow]; ring
        _ = p.coeff n * (-y) ^ n := by ring_nf
    rw [hlead_term]
    have htail_bound : |(-1 : ℝ) ^ n * ∑ k ∈ Finset.range n, p.coeff k * y ^ k| ≤
        B * (-y) ^ (n - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc
        |∑ k ∈ Finset.range n, p.coeff k * y ^ k|
          ≤ ∑ k ∈ Finset.range n, |p.coeff k * y ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, |p.coeff k| * (-y) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_pow, ← abs_neg y, abs_of_pos hmy_pos]
        _ ≤ ∑ k ∈ Finset.range n, |p.coeff k| * (-y) ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmy_ge1 (by omega)) (abs_nonneg _)
        _ = B * (-y) ^ (n - 1) := by rw [← Finset.sum_mul]
    have hlt : B * (-y) ^ (n - 1) < p.coeff n * (-y) ^ n := by
      have h1 : B < p.coeff n * (-y) := by
        calc
          B < p.coeff n * 1 + B := by linarith
          _ = p.coeff n * (1 + B / p.coeff n) := by field_simp [hlead.ne']
          _ ≤ p.coeff n * (-y) := mul_le_mul_of_nonneg_left hy_neg hlead.le
      have hpow_pos : 0 < (-y) ^ (n - 1) := pow_pos hmy_pos _
      have hsplit : (-y) ^ n = (-y) * (-y) ^ (n - 1) := by
        have : n = 1 + (n - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
      rw [hsplit]
      calc
        B * (-y) ^ (n - 1) < (p.coeff n * (-y)) * (-y) ^ (n - 1) :=
          mul_lt_mul_of_pos_right h1 hpow_pos
        _ = p.coeff n * ((-y) * (-y) ^ (n - 1)) := by ring
    have hab := (abs_le.mp htail_bound).1
    linarith

lemma prod_X_sub_C_dvd_of_roots {p : Polynomial ℝ} (S : Finset ℝ)
    (hS : ∀ a ∈ S, p.IsRoot a) :
    (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ∣ p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a S ha ih =>
    have ha_root : p.IsRoot a := hS a (Finset.mem_insert_self a S)
    rcases Polynomial.dvd_iff_isRoot.mpr ha_root with ⟨g, hg⟩
    have hg_roots : ∀ b ∈ S, g.IsRoot b := by
      intro b hb
      have hb_root : p.IsRoot b := hS b (Finset.mem_insert_of_mem hb)
      rw [Polynomial.IsRoot, hg, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hb_root
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
      exact (mul_eq_zero.mp hb_root).resolve_left hba
    rcases ih hg_roots with ⟨h, hh⟩
    refine ⟨h, ?_⟩
    rw [Finset.prod_insert ha, hg, hh]
    ring

lemma eval_eq_lead_mul_prod {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : p.coeff n ≠ 0) {r : Fin n → ℝ} (hr_inj : Function.Injective r)
    (hr_root : ∀ i, p.IsRoot (r i)) (y : ℝ) :
    p.eval y = p.coeff n * ∏ i : Fin n, (y - r i) := by
  let S : Finset ℝ := Finset.univ.image r
  have hS_roots : ∀ a ∈ S, p.IsRoot a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact hr_root i
  rcases prod_X_sub_C_dvd_of_roots S hS_roots with ⟨g, hg⟩
  let prodP : Polynomial ℝ := ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
  have hprod_monic : prodP.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hprod_ne : prodP ≠ 0 := hprod_monic.ne_zero
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.coeff_zero] at hlead
    exact hlead rfl
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hg
    exact hp_ne hg
  have hprod_deg : prodP.natDegree = n := by
    dsimp [prodP]
    rw [Polynomial.natDegree_prod _ _ (fun a _ => Polynomial.X_sub_C_ne_zero a)]
    have hsum1 : ∑ a ∈ S, (Polynomial.X - Polynomial.C a).natDegree = ∑ _ ∈ S, 1 :=
      Finset.sum_congr rfl fun a _ => Polynomial.natDegree_X_sub_C a
    rw [hsum1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hdeg_add : p.natDegree = prodP.natDegree + g.natDegree := by
    rw [hg]
    exact Polynomial.natDegree_mul hprod_ne hg_ne
  have hg_deg : g.natDegree = 0 := by omega
  have hg_const : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
  have hlead_eq : p.coeff n = g.coeff 0 := by
    have hlc : p.leadingCoeff = prodP.leadingCoeff * g.leadingCoeff := by
      rw [hg, Polynomial.leadingCoeff_mul]
    rw [hprod_monic.leadingCoeff, one_mul] at hlc
    have h1 : p.leadingCoeff = p.coeff n := by
      rw [Polynomial.leadingCoeff, hdeg]
    have h2 : g.leadingCoeff = g.coeff 0 := by
      rw [Polynomial.leadingCoeff, hg_deg]
    rw [← h1, ← h2, hlc]
  have hp_eq : p = Polynomial.C (p.coeff n) * prodP := by
    calc
      p = prodP * g := hg
      _ = prodP * Polynomial.C (g.coeff 0) := by conv_lhs => rw [hg_const]
      _ = Polynomial.C (p.coeff n) * prodP := by rw [← hlead_eq, mul_comm]
  conv_lhs => rw [hp_eq]
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  dsimp [prodP, S]
  rw [Polynomial.eval_prod, Finset.prod_image (fun i _ j _ hij => hr_inj hij)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

lemma sign_prod_of_split {n m : ℕ} (hm : m ≤ n) {r : Fin n → ℝ} {y : ℝ}
    (hlt : ∀ i : Fin n, i.val < m → y < r i)
    (hgt : ∀ i : Fin n, m ≤ i.val → r i < y) :
    0 < (-1 : ℝ) ^ m * ∏ i : Fin n, (y - r i) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hScard : S.card = m := by
    have himg : S.image Fin.val = Finset.range m := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, S]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Finset.card_range]
  have hpow_neg : (-1 : ℝ) ^ m = ∏ _ ∈ S, (-1 : ℝ) := by
    rw [Finset.prod_const, hScard]
  have hsplit : ∏ i : Fin n, (y - r i) =
      (∏ i ∈ S, (y - r i)) * (∏ i ∈ Finset.univ \ S, (y - r i)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  rw [hpow_neg, hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
    have := hlt i hi
    linarith
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt, S] at hi
    have := hgt i hi
    linarith

lemma sign_of_deg_n_roots {p : Polynomial ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree = n) (hlead : 0 < p.coeff n)
    {r : Fin n → ℝ} (hr_anti : StrictAnti r)
    (hr_root : ∀ i, p.IsRoot (r i)) :
    (∀ y, r ⟨0, hn⟩ < y → 0 < p.eval y) ∧
    (∀ k : Fin (n - 1), ∀ y, r ⟨k.val + 1, by omega⟩ < y → y < r ⟨k.val, by omega⟩ →
      0 < (-1 : ℝ) ^ (k.val + 1) * p.eval y) ∧
    (∀ y, y < r ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ → 0 < (-1 : ℝ) ^ n * p.eval y) := by
  have heq : ∀ y, p.eval y = p.coeff n * ∏ i : Fin n, (y - r i) :=
    eval_eq_lead_mul_prod hdeg hlead.ne' hr_anti.injective hr_root
  refine ⟨fun y hy => ?_, fun k y hy1 hy2 => ?_, fun y hy => ?_⟩
  · rw [heq y]
    refine mul_pos hlead (Finset.prod_pos fun i _ => ?_)
    have hle : r i ≤ r ⟨0, hn⟩ := hr_anti.antitone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val)
    linarith
  · rw [heq y, mul_left_comm]
    refine mul_pos hlead (sign_prod_of_split (by omega : k.val + 1 ≤ n) ?_ ?_)
    · intro i hi
      have hle : r ⟨k.val, by omega⟩ ≤ r i :=
        hr_anti.antitone (show i ≤ ⟨k.val, by omega⟩ from by change i.val ≤ k.val; omega)
      linarith
    · intro i hi
      have hle : r i ≤ r ⟨k.val + 1, by omega⟩ :=
        hr_anti.antitone (show ⟨k.val + 1, by omega⟩ ≤ i from by change k.val + 1 ≤ i.val; omega)
      linarith
  · rw [heq y, mul_left_comm]
    refine mul_pos hlead (sign_prod_of_split (le_refl n) ?_ ?_)
    · intro i _
      have hle : r ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ r i :=
        hr_anti.antitone (show i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from by
          change i.val ≤ n - 1; omega)
      linarith
    · intro i hi
      omega

lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (i : Fin n) :
    f i = i := by
  have h_ge : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := by
        change k < k + 1; omega
      have hflt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val := hf hlt
      have hprev := ih (by omega)
      omega
  have h_le : ∀ d (hd : d < n), (f ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (f ⟨n - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have hlt : (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩ := by
        change n - 1 - (d + 1) < n - 1 - d; omega
      have hflt : (f ⟨n - 1 - (d + 1), by omega⟩).val < (f ⟨n - 1 - d, by omega⟩).val := hf hlt
      have hprev := ih (by omega)
      omega
  have h1 : i.val ≤ (f i).val := h_ge i.val i.isLt
  have h2 : (f i).val ≤ i.val := by
    have hd : n - 1 - i.val < n := by omega
    have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    have := h_le (n - 1 - i.val) hd
    rw [hidx] at this
    omega
  exact Fin.ext (by omega)

lemma roots_unique_of_strictAnti {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : p.coeff n ≠ 0) {r₁ r₂ : Fin n → ℝ} (hr₁ : StrictAnti r₁) (hr₂ : StrictAnti r₂)
    (hroot₁ : ∀ i, p.IsRoot (r₁ i)) (hroot₂ : ∀ i, p.IsRoot (r₂ i)) : r₁ = r₂ := by
  have hex : ∀ j : Fin n, ∃ i : Fin n, r₂ j = r₁ i := by
    intro j
    have hev := eval_eq_lead_mul_prod hdeg hlead hr₁.injective hroot₁ (r₂ j)
    rw [(hroot₂ j).eq_zero] at hev
    have hprod : ∏ i : Fin n, (r₂ j - r₁ i) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left hlead
    rcases Finset.prod_eq_zero_iff.mp hprod with ⟨i, _, hi⟩
    exact ⟨i, sub_eq_zero.mp hi⟩
  choose f hf using hex
  have hf_mono : StrictMono f := by
    intro i j hij
    have hr2_lt : r₂ j < r₂ i := hr₂ hij
    rw [hf i, hf j] at hr2_lt
    rcases le_or_gt (f j) (f i) with hle | hlt
    · have hge : r₁ (f i) ≤ r₁ (f j) := hr₁.antitone hle
      linarith
    · exact hlt
  funext j
  have hfj : f j = j := strictMono_fin_eq_id hf_mono j
  rw [hf j, hfj]

lemma exists_root_Ioo_of_opposite_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    {m : ℕ} (ha : 0 < (-1 : ℝ) ^ (m + 1) * f a) (hb : 0 < (-1 : ℝ) ^ m * f b) :
    ∃ y ∈ Set.Ioo a b, f y = 0 := by
  rcases neg_one_pow_eq_or ℝ m with hm | hm
  · have hm1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hm]; ring
    rw [hm1, neg_one_mul, neg_pos] at ha
    rw [hm, one_mul] at hb
    have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
    rcases intermediate_value_Icc hab.le hf.continuousOn hmem with ⟨y, hy_mem, hy0⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
    · intro heq; subst heq; linarith
    · intro heq; subst heq; linarith
  · have hm1 : (-1 : ℝ) ^ (m + 1) = 1 := by rw [pow_succ, hm]; ring
    rw [hm1, one_mul] at ha
    rw [hm, neg_one_mul, neg_pos] at hb
    have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
    rcases intermediate_value_Icc' hab.le hf.continuousOn hmem with ⟨y, hy_mem, hy0⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
    · intro heq; subst heq; linarith
    · intro heq; subst heq; linarith

lemma exists_interlacing_roots_from_signs {p : Polynomial ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hdeg : p.natDegree = n) (hlead : 0 < p.coeff n) {q : Fin (n - 1) → ℝ}
    (hq_neg : ∀ k, q k < 0) (hq_anti : StrictAnti q) (hp0 : 0 < p.eval 0)
    (hpq : ∀ k : Fin (n - 1), 0 < (-1 : ℝ) ^ (k.val + 1) * p.eval (q k)) :
    ∃ r : Fin n → ℝ,
      (∀ i, r i < 0) ∧
      StrictAnti r ∧
      (∀ i, p.IsRoot (r i)) ∧
      (∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < q k ∧ q k < r ⟨k.val, by omega⟩) := by
  have hcont : Continuous (fun y : ℝ => p.eval y) := Polynomial.continuous p
  have hright : ∃ y ∈ Set.Ioo (q ⟨0, by omega⟩) 0, p.eval y = 0 := by
    refine exists_root_Ioo_of_opposite_sign hcont (hq_neg ⟨0, by omega⟩) (m := 0) ?_ ?_
    · simpa using hpq ⟨0, by omega⟩
    · simpa using hp0
  have hmid : ∀ k : Fin (n - 2),
      ∃ y ∈ Set.Ioo (q ⟨k.val + 1, by omega⟩) (q ⟨k.val, by omega⟩), p.eval y = 0 := by
    intro k
    have hlt : q ⟨k.val + 1, by omega⟩ < q ⟨k.val, by omega⟩ :=
      hq_anti (show (⟨k.val, by omega⟩ : Fin (n - 1)) < ⟨k.val + 1, by omega⟩ from
        by change k.val < k.val + 1; omega)
    refine exists_root_Ioo_of_opposite_sign hcont hlt ?_ (hpq ⟨k.val, by omega⟩)
    have hadd : (k.val + 1) + 1 = k.val + 2 := by omega
    simpa [hadd] using hpq ⟨k.val + 1, by omega⟩
  have hleft : ∃ M < q ⟨n - 2, by omega⟩,
      ∃ y ∈ Set.Ioo M (q ⟨n - 2, by omega⟩), p.eval y = 0 := by
    rcases pos_neg_one_pow_eval_of_le hdeg hlead with ⟨M0, _, hM0⟩
    let M : ℝ := min M0 (q ⟨n - 2, by omega⟩ - 1)
    have hM_lt : M < q ⟨n - 2, by omega⟩ :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hM_sign : 0 < (-1 : ℝ) ^ n * p.eval M := hM0 M (min_le_left _ _)
    refine ⟨M, hM_lt, exists_root_Ioo_of_opposite_sign hcont hM_lt (m := n - 1) ?_ ?_⟩
    · have hn_eq : (n - 1) + 1 = n := by omega
      rwa [hn_eq]
    · have hnm : (n - 2) + 1 = n - 1 := by omega
      simpa [hnm] using hpq ⟨n - 2, by omega⟩
  rcases hright with ⟨y_right, hy_right_mem, hy_right_zero⟩
  choose y_mid hy_mid_mem hy_mid_zero using hmid
  rcases hleft with ⟨M, _, y_left, hy_left_mem, hy_left_zero⟩
  let r : Fin n → ℝ := fun i =>
    if h0 : i.val = 0 then y_right
    else if h1 : i.val - 1 < n - 2 then y_mid ⟨i.val - 1, h1⟩
    else y_left
  have hr_neg : ∀ i, r i < 0 := by
    intro i
    dsimp [r]
    split_ifs with h0 h1
    · exact hy_right_mem.2
    · exact lt_trans (hy_mid_mem ⟨i.val - 1, h1⟩).2 (hq_neg _)
    · exact lt_trans hy_left_mem.2 (hq_neg _)
  have hr_root : ∀ i, p.IsRoot (r i) := by
    intro i
    rw [Polynomial.IsRoot]
    dsimp [r]
    split_ifs
    · exact hy_right_zero
    · exact hy_mid_zero _
    · exact hy_left_zero
  have hr_inter : ∀ k : Fin (n - 1),
      r ⟨k.val + 1, by omega⟩ < q k ∧ q k < r ⟨k.val, by omega⟩ := by
    intro k
    constructor
    · dsimp [r]
      by_cases hk : k.val < n - 2
      · rw [dif_pos hk]
        exact (hy_mid_mem ⟨k.val, hk⟩).2
      · rw [dif_neg hk]
        have hkeq : k = ⟨n - 2, by omega⟩ := by
          ext; dsimp; have := k.isLt; omega
        rw [hkeq]
        exact hy_left_mem.2
    · dsimp [r]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkeq]
        exact hy_right_mem.1
      · rw [if_neg hk0]
        have hk1 : k.val - 1 < n - 2 := by have := k.isLt; omega
        rw [dif_pos hk1]
        have h1 := (hy_mid_mem ⟨k.val - 1, hk1⟩).1
        have hidx : (⟨(k.val - 1) + 1, by omega⟩ : Fin (n - 1)) = k := by
          ext; dsimp; omega
        rwa [hidx] at h1
  have hr_anti : StrictAnti r := by
    intro i j hij
    have hi_lt : i.val < j.val := hij
    have h1 := (hr_inter ⟨i.val, by omega⟩).2
    have h2 := (hr_inter ⟨j.val - 1, by omega⟩).1
    have hidx1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    have hidx2 : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j := by
      ext; dsimp; omega
    rw [hidx1] at h1
    rw [hidx2] at h2
    have hq_le : q ⟨j.val - 1, by omega⟩ ≤ q ⟨i.val, by omega⟩ := by
      by_cases h_eq : i.val = j.val - 1
      · have hidx : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx]
      · exact (hq_anti (show (⟨i.val, by omega⟩ : Fin (n - 1)) < ⟨j.val - 1, by omega⟩ from
          by change i.val < j.val - 1; omega)).le
    linarith
  exact ⟨r, hr_neg, hr_anti, hr_root, hr_inter⟩

lemma strictAntiOn_Ioc_of_local {f : ℝ → ℝ}
    (hloc : ∀ s₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |s - s₀| < δ →
      (s₀ < s → f s < f s₀) ∧ (s < s₀ → f s₀ < f s)) :
    StrictAntiOn f (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  let S : Set ℝ := {x ∈ Set.Icc a b | ∀ t ∈ Set.Ioc a x, f t < f a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, fun t ht => by linarith [ht.1, ht.2]⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  let c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hS_bdd haS
  have hcb : c ≤ b := csSup_le hS_ne (fun x hx => hx.1.2)
  have hc_Ioc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hac, le_trans hcb hb.2⟩
  have hlt_c : ∀ t ∈ Set.Ioo a c, f t < f a := by
    intro t ht
    rcases exists_lt_of_lt_csSup hS_ne ht.2 with ⟨x, hxS, htx⟩
    exact hxS.2 t ⟨ht.1, htx.le⟩
  rcases hloc a ha with ⟨δa, hδa, ha_loc⟩
  let a1 : ℝ := min b (a + δa / 2)
  have ha1_gt : a < a1 := lt_min hab (by linarith)
  have ha1S : a1 ∈ S := by
    refine ⟨⟨ha1_gt.le, min_le_left _ _⟩, fun t ht => ?_⟩
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_trans ha.1 ht.1, le_trans ht.2 (le_trans (min_le_left _ _) hb.2)⟩
    have hdist : |t - a| < δa := by
      rw [abs_of_pos (sub_pos.mpr ht.1)]
      have : t ≤ a + δa / 2 := le_trans ht.2 (min_le_right _ _)
      linarith
    exact (ha_loc t ht_Ioc hdist).1 ht.1
  have hac_lt : a < c := lt_of_lt_of_le ha1_gt (le_csSup hS_bdd ha1S)
  rcases hloc c hc_Ioc with ⟨δc, hδc, hc_loc⟩
  have hfc : f c < f a := by
    let t : ℝ := (max a (c - δc / 2) + c) / 2
    have hta : a < t := by
      have : a ≤ max a (c - δc / 2) := le_max_left _ _
      dsimp [t]; linarith
    have htc : t < c := by
      have : max a (c - δc / 2) < c := max_lt hac_lt (by linarith)
      dsimp [t]; linarith
    have hft : f t < f a := hlt_c t ⟨hta, htc⟩
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans ha.1 hta, le_trans htc.le hc_Ioc.2⟩
    have hdist : |t - c| < δc := by
      rw [abs_of_neg (sub_neg.mpr htc)]
      have : c - δc / 2 ≤ max a (c - δc / 2) := le_max_right _ _
      dsimp [t]; linarith
    exact lt_trans ((hc_loc t ht_Ioc hdist).2 htc) hft
  have hcb_eq : c = b := by
    by_contra hne
    have hcb_lt : c < b := lt_of_le_of_ne hcb hne
    let y : ℝ := min b (c + δc / 2)
    have hcy : c < y := lt_min hcb_lt (by linarith)
    have hyS : y ∈ S := by
      refine ⟨⟨le_trans hac hcy.le, min_le_left _ _⟩, fun t ht => ?_⟩
      rcases lt_trichotomy t c with htc | rfl | hct
      · exact hlt_c t ⟨ht.1, htc⟩
      · exact hfc
      · have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_trans ha.1 ht.1, le_trans ht.2 (le_trans (min_le_left _ _) hb.2)⟩
        have hdist : |t - c| < δc := by
          rw [abs_of_pos (sub_pos.mpr hct)]
          have : t ≤ c + δc / 2 := le_trans ht.2 (min_le_right _ _)
          linarith
        exact lt_trans ((hc_loc t ht_Ioc hdist).1 hct) hfc
    have hyc : y ≤ c := le_csSup hS_bdd hyS
    linarith
  rwa [← hcb_eq]

lemma continuous_eval_pTilde_s (n : ℕ) (y : ℝ) :
    Continuous (fun s : ℝ => (pTilde n s).eval y) := by
  have hfun : (fun s : ℝ => (pTilde n s).eval y) = fun s =>
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j) * y ^ j := by
    ext s; exact eval_pTilde n s y
  rw [hfun]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.mul ((continuous_id.add continuous_const).pow (n - j))).mul continuous_const

lemma pTilde_roots_continuous_at {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → Fin n → ℝ}
    (hρ_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ s))
    (hρ_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde n s).IsRoot (ρ s i))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |s - s₀| < δ → ∀ i : Fin n, |ρ s i - ρ s₀ i| < ε := by
  have hex_eps' : ∃ ε' > 0, ε' ≤ ε ∧
      ∀ k : Fin (n - 1), 2 * ε' < ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩ := by
    by_cases hn1 : n = 1
    · refine ⟨ε, hε, le_rfl, fun k => by have := k.isLt; omega⟩
    · have hn2 : 2 ≤ n := by omega
      let diffs : Finset ℝ := Finset.univ.image
        (fun k : Fin (n - 1) => (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3)
      have hne : diffs.Nonempty := by
        have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
        exact Finset.univ_nonempty.image _
      let m := diffs.min' hne
      have hm_pos : 0 < m := by
        rcases Finset.mem_image.mp (Finset.min'_mem diffs hne) with ⟨k, _, hk⟩
        have hlt : ρ s₀ ⟨k.val + 1, by omega⟩ < ρ s₀ ⟨k.val, by omega⟩ :=
          hρ_anti s₀ hs₀ (show (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ from
            by change k.val < k.val + 1; omega)
        linarith
      refine ⟨min ε m, lt_min hε hm_pos, min_le_left _ _, fun k => ?_⟩
      have hmem : (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3 ∈ diffs :=
        Finset.mem_image_of_mem _ (Finset.mem_univ k)
      have hle : min ε m ≤ (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3 :=
        le_trans (min_le_right _ _) (Finset.min'_le diffs _ hmem)
      have hpos : 0 < ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩ := by
        have hlt : ρ s₀ ⟨k.val + 1, by omega⟩ < ρ s₀ ⟨k.val, by omega⟩ :=
          hρ_anti s₀ hs₀ (show (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ from
            by change k.val < k.val + 1; omega)
        linarith
      linarith
  rcases hex_eps' with ⟨ε', hε'_pos, hε'_le, hε'_sep⟩
  have hlead0 : 0 < (pTilde n s₀).coeff n := by
    rw [coeff_pTilde_self]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsign0 := sign_of_deg_n_roots hn (natDegree_pTilde n s₀) hlead0
    (hρ_anti s₀ hs₀) (hρ_root s₀ hs₀)
  have h_hi : ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * (pTilde n s₀).eval (ρ s₀ i + ε') := by
    intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hieq]
      simpa using hsign0.1 (ρ s₀ ⟨0, hn⟩ + ε') (by linarith)
    · have hipred : i.val - 1 < n - 1 := by have := i.isLt; omega
      have hlt_right : ρ s₀ i + ε' < ρ s₀ ⟨i.val - 1, by omega⟩ := by
        have hsep := hε'_sep ⟨i.val - 1, hipred⟩
        have hidx1 : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by
          ext; dsimp; omega
        rw [hidx1] at hsep
        linarith
      have hgt_left : ρ s₀ i < ρ s₀ i + ε' := by linarith
      have hres := hsign0.2.1 ⟨i.val - 1, hipred⟩ (ρ s₀ i + ε')
        (by have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
            simpa [hidx] using hgt_left)
        hlt_right
      have hpow : (i.val - 1) + 1 = i.val := by omega
      simpa [hpow] using hres
  have h_lo : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (i.val + 1) * (pTilde n s₀).eval (ρ s₀ i - ε') := by
    intro i
    by_cases hilast : i.val + 1 < n
    · have hlt_right : ρ s₀ i - ε' < ρ s₀ i := by linarith
      have hgt_left : ρ s₀ ⟨i.val + 1, hilast⟩ < ρ s₀ i - ε' := by
        have hsep := hε'_sep ⟨i.val, by omega⟩
        have hidx : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hidx] at hsep
        linarith
      exact hsign0.2.1 ⟨i.val, by omega⟩ (ρ s₀ i - ε') hgt_left hlt_right
    · have hieq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; dsimp; have := i.isLt; omega
      rw [hieq]
      have hpow : (n - 1) + 1 = n := by omega
      simpa [hpow] using hsign0.2.2 (ρ s₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - ε') (by linarith)
  have hdelta_i : ∀ i : Fin n, ∃ δ > 0, ∀ s : ℝ, |s - s₀| < δ →
      0 < (-1 : ℝ) ^ i.val * (pTilde n s).eval (ρ s₀ i + ε') ∧
      0 < (-1 : ℝ) ^ (i.val + 1) * (pTilde n s).eval (ρ s₀ i - ε') := by
    intro i
    let fhi : ℝ → ℝ := fun s => (-1 : ℝ) ^ i.val * (pTilde n s).eval (ρ s₀ i + ε')
    let flo : ℝ → ℝ := fun s => (-1 : ℝ) ^ (i.val + 1) * (pTilde n s).eval (ρ s₀ i - ε')
    have hfhi : Continuous fhi := continuous_const.mul (continuous_eval_pTilde_s n (ρ s₀ i + ε'))
    have hflo : Continuous flo := continuous_const.mul (continuous_eval_pTilde_s n (ρ s₀ i - ε'))
    rcases (Metric.continuousAt_iff.mp hfhi.continuousAt) (fhi s₀) (h_hi i) with ⟨δ₁, hδ₁, h1⟩
    rcases (Metric.continuousAt_iff.mp hflo.continuousAt) (flo s₀) (h_lo i) with ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ⟨?_, ?_⟩⟩
    · have hd1 : dist s s₀ < δ₁ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _)
      have hdist := h1 hd1
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    · have hd2 : dist s s₀ < δ₂ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_right _ _)
      have hdist := h2 hd2
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
  choose δ_i hδ_i_pos hδ_i_prop using hdelta_i
  let δs : Finset ℝ := Finset.univ.image δ_i
  have hne_δ : δs.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty.image _
  refine ⟨δs.min' hne_δ, ?_, fun s hs_Ioc hs_dist => ?_⟩
  · rcases Finset.mem_image.mp (Finset.min'_mem δs hne_δ) with ⟨i, _, hi⟩
    rw [← hi]; exact hδ_i_pos i
  · have h_exists_z : ∀ i : Fin n,
        ∃ z ∈ Set.Ioo (ρ s₀ i - ε') (ρ s₀ i + ε'), (pTilde n s).eval z = 0 := by
      intro i
      have hdist_i : |s - s₀| < δ_i i :=
        lt_of_lt_of_le hs_dist (Finset.min'_le δs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hsigns := hδ_i_prop i s hdist_i
      exact exists_root_Ioo_of_opposite_sign (Polynomial.continuous (pTilde n s))
        (by linarith : ρ s₀ i - ε' < ρ s₀ i + ε') hsigns.2 hsigns.1
    choose z hz_mem hz_zero using h_exists_z
    have hz_anti : StrictAnti z := by
      intro i j hij
      have h_le : ρ s₀ j + ε' < ρ s₀ i - ε' := by
        have h1 : ρ s₀ j ≤ ρ s₀ ⟨i.val + 1, by omega⟩ := by
          by_cases heq : i.val + 1 = j.val
          · have hidx : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext heq
            rw [hidx]
          · exact (hρ_anti s₀ hs₀ (show (⟨i.val + 1, by omega⟩ : Fin n) < j from
              by change i.val + 1 < j.val; omega)).le
        have hsep := hε'_sep ⟨i.val, by have := j.isLt; omega⟩
        have hidx : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hidx] at hsep
        linarith
      linarith [(hz_mem i).1, (hz_mem j).2]
    have hlead_s : (pTilde n s).coeff n ≠ 0 := by
      rw [coeff_pTilde_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hz_eq : z = ρ s :=
      roots_unique_of_strictAnti (natDegree_pTilde n s) hlead_s hz_anti (hρ_anti s hs_Ioc)
        hz_zero (hρ_root s hs_Ioc)
    intro i
    rw [← hz_eq]
    have hzi := hz_mem i
    rw [abs_lt]
    constructor <;> linarith [hzi.1, hzi.2]

lemma pTilde_roots_strictAntiOn {n : ℕ} (hn2 : 2 ≤ n)
    {ρ' : ℝ → Fin (n - 1) → ℝ} {ρ : ℝ → Fin n → ℝ}
    (hρ'_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ' s))
    (hρ'_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde (n - 1) s).IsRoot (ρ' s i))
    (hρ_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ s))
    (hρ_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde n s).IsRoot (ρ s i))
    (hinter : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
      ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩)
    (k : Fin n) : StrictAntiOn (fun s => ρ s k) (Set.Ioc (0 : ℝ) 1) := by
  refine strictAntiOn_Ioc_of_local fun s₀ hs₀ => ?_
  let y₀ : ℝ := ρ s₀ k
  have hnm1 : 1 ≤ n - 1 := by omega
  have hlead' : 0 < (pTilde (n - 1) s₀).coeff (n - 1) := by
    rw [coeff_pTilde_self]
    exact Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  have hsign' := sign_of_deg_n_roots hnm1 (natDegree_pTilde (n - 1) s₀) hlead'
    (hρ'_anti s₀ hs₀) (hρ'_root s₀ hs₀)
  have hy₀_sign : 0 < (-1 : ℝ) ^ k.val * (pTilde (n - 1) s₀).eval y₀ := by
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk0, pow_zero, one_mul]
      have h1 := (hinter s₀ hs₀ ⟨0, by omega⟩).2
      have hidx : (⟨0, by omega⟩ : Fin n) = k := hkeq.symm
      rw [hidx] at h1
      exact hsign'.1 y₀ h1
    · by_cases hklast : k.val < n - 1
      · have h1 := (hinter s₀ hs₀ ⟨k.val - 1, by omega⟩).1
        have h2 := (hinter s₀ hs₀ ⟨k.val, hklast⟩).2
        have hidx1 : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := by
          ext; dsimp; omega
        have hidx2 : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
        have hidx3 : (⟨(⟨k.val - 1, by omega⟩ : Fin (n - 2)).val + 1, by omega⟩ : Fin (n - 1)) =
            ⟨k.val, hklast⟩ := by
          ext; dsimp; omega
        rw [hidx1] at h1
        rw [hidx2, ← hidx3] at h2
        have hres := hsign'.2.1 ⟨k.val - 1, by omega⟩ y₀ h2 h1
        have hpow : (k.val - 1) + 1 = k.val := by omega
        simpa [hpow] using hres
      · have hkeq : k = ⟨n - 1, by omega⟩ := by ext; dsimp; have := k.isLt; omega
        have hkval : k.val = n - 1 := by omega
        have h1 := (hinter s₀ hs₀ ⟨n - 2, by omega⟩).1
        have hidx : (⟨(n - 2) + 1, by omega⟩ : Fin n) = k := by
          ext; dsimp; omega
        rw [hidx] at h1
        rw [hkval]
        exact hsign'.2.2 y₀ h1
  let d_fun : ℝ → ℝ := fun t => (-1 : ℝ) ^ k.val * ((n : ℝ) * (pTilde (n - 1) t).eval y₀)
  have hd_cont : Continuous d_fun :=
    continuous_const.mul (continuous_const.mul (continuous_eval_pTilde_s (n - 1) y₀))
  have hd_pos0 : 0 < d_fun s₀ := by
    dsimp [d_fun]
    rw [mul_left_comm]
    exact mul_pos (by positivity : (0 : ℝ) < n) hy₀_sign
  rcases (Metric.continuousAt_iff.mp hd_cont.continuousAt) (d_fun s₀) hd_pos0 with
    ⟨δ₁, hδ₁, hd₁⟩
  have hmono : StrictMonoOn (fun t : ℝ => (-1 : ℝ) ^ k.val * (pTilde n t).eval y₀)
      (Set.Ioo (s₀ - δ₁) (s₀ + δ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact (continuous_const.mul (continuous_eval_pTilde_s n y₀)).continuousOn
    · intro t ht
      rw [interior_Ioo] at ht
      have hderiv_eq : deriv (fun u : ℝ => (-1 : ℝ) ^ k.val * (pTilde n u).eval y₀) t = d_fun t := by
        have hd := (hasDerivAt_eval_pTilde_s (by omega : 1 ≤ n) y₀ t).const_mul ((-1 : ℝ) ^ k.val)
        exact hd.deriv
      rw [hderiv_eq]
      have hdist : dist t s₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have hdt := hd₁ hdist
      rw [Real.dist_eq] at hdt
      linarith [(abs_lt.mp hdt).1]
  have hex_eps : ∃ ε > 0,
      (∀ h : 0 < k.val, ε < ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) ∧
      (∀ h : k.val + 1 < n, ε < y₀ - ρ s₀ ⟨k.val + 1, h⟩) := by
    by_cases hk0 : k.val = 0
    · have hk1 : k.val + 1 < n := by omega
      have hlt : ρ s₀ ⟨k.val + 1, hk1⟩ < y₀ := by
        have : k < ⟨k.val + 1, hk1⟩ := by change k.val < k.val + 1; omega
        exact hρ_anti s₀ hs₀ this
      refine ⟨(y₀ - ρ s₀ ⟨k.val + 1, hk1⟩) / 2, by linarith, fun h => by omega, fun _ => by linarith⟩
    · by_cases hk1 : k.val + 1 < n
      · have hlt1 : y₀ < ρ s₀ ⟨k.val - 1, by omega⟩ := by
          have : (⟨k.val - 1, by omega⟩ : Fin n) < k := by change k.val - 1 < k.val; omega
          exact hρ_anti s₀ hs₀ this
        have hlt2 : ρ s₀ ⟨k.val + 1, hk1⟩ < y₀ := by
          have : k < ⟨k.val + 1, hk1⟩ := by change k.val < k.val + 1; omega
          exact hρ_anti s₀ hs₀ this
        let ε := min (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩) / 2
        have hε_pos : 0 < ε := by positivity
        refine ⟨ε, hε_pos, fun _ => ?_, fun _ => ?_⟩
        · have := min_le_left (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩)
          dsimp [ε]; linarith
        · have := min_le_right (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩)
          dsimp [ε]; linarith
      · have hlt1 : y₀ < ρ s₀ ⟨k.val - 1, by omega⟩ := by
          have : (⟨k.val - 1, by omega⟩ : Fin n) < k := by change k.val - 1 < k.val; omega
          exact hρ_anti s₀ hs₀ this
        refine ⟨(ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) / 2, by linarith, fun _ => by linarith, fun h => by omega⟩
  rcases hex_eps with ⟨ε, hε_pos, hε_up, hε_dn⟩
  rcases pTilde_roots_continuous_at (by omega : 1 ≤ n) hρ_anti hρ_root hs₀ hε_pos with ⟨δ₂, hδ₂, hcont_r⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_Ioc hs_dist => ?_⟩
  have hs_d1 : |s - s₀| < δ₁ := lt_of_lt_of_le hs_dist (min_le_left _ _)
  have hs_d2 : |s - s₀| < δ₂ := lt_of_lt_of_le hs_dist (min_le_right _ _)
  have hs_mem : s ∈ Set.Ioo (s₀ - δ₁) (s₀ + δ₁) := by
    rw [abs_lt] at hs_d1
    exact ⟨by linarith, by linarith⟩
  have hs0_mem : s₀ ∈ Set.Ioo (s₀ - δ₁) (s₀ + δ₁) := ⟨by linarith, by linarith⟩
  have hval0 : (-1 : ℝ) ^ k.val * (pTilde n s₀).eval y₀ = 0 := by
    rw [(hρ_root s₀ hs₀ k).eq_zero, mul_zero]
  have hlead_s : 0 < (pTilde n s).coeff n := by
    rw [coeff_pTilde_self]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsign_s := sign_of_deg_n_roots (by omega : 1 ≤ n) (natDegree_pTilde n s) hlead_s
    (hρ_anti s hs_Ioc) (hρ_root s hs_Ioc)
  constructor
  · intro hs_gt
    have hpos : 0 < (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ := by
      have := hmono hs0_mem hs_mem hs_gt
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz : (pTilde n s).eval y₀ = 0 := by dsimp [y₀]; rw [heq]; exact (hρ_root s hs_Ioc k).eq_zero
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · have h_opp : 0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval y₀ := by
        by_cases hk1 : k.val + 1 < n
        · have hdist_k1 := hcont_r s hs_Ioc hs_d2 ⟨k.val + 1, hk1⟩
          have hε_bound := hε_dn hk1
          have hgt : ρ s ⟨k.val + 1, hk1⟩ < y₀ := by
            linarith [(abs_lt.mp hdist_k1).2]
          have hres := hsign_s.2.1 ⟨k.val, by omega⟩ y₀ hgt (by
            have hidx : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
            rwa [hidx])
          exact hres
        · have hkeq : k = ⟨n - 1, Nat.sub_lt (by omega : 1 ≤ n) zero_lt_one⟩ := by
            ext; dsimp; have := k.isLt; omega
          have hkval : k.val + 1 = n := by omega
          rw [hkval]
          exact hsign_s.2.2 y₀ (by rwa [← hkeq])
      rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ) _, ← mul_assoc] at h_opp
      have : (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ * (-1) =
          -((-1 : ℝ) ^ k.val * (pTilde n s).eval y₀) := by ring
      rw [this, neg_pos] at h_opp
      linarith
  · intro hs_lt
    have hneg : (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ < 0 := by
      have := hmono hs_mem hs0_mem hs_lt
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz : (pTilde n s).eval y₀ = 0 := by dsimp [y₀]; rw [← heq]; exact (hρ_root s hs_Ioc k).eq_zero
      rw [hz, mul_zero] at hneg
      exact lt_irrefl 0 hneg
    · have h_pos : 0 < (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ := by
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk0, pow_zero, one_mul]
          exact hsign_s.1 y₀ (by rwa [← hkeq])
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
          have hdist_km1 := hcont_r s hs_Ioc hs_d2 ⟨k.val - 1, by omega⟩
          have hε_bound := hε_up hkpos
          have hlt_up : y₀ < ρ s ⟨k.val - 1, by omega⟩ := by
            linarith [(abs_lt.mp hdist_km1).1]
          have hres := hsign_s.2.1 ⟨k.val - 1, by omega⟩ y₀
            (by have hidx : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := by ext; dsimp; omega
                rwa [hidx])
            hlt_up
          have hpow : (k.val - 1) + 1 = k.val := by omega
          simpa [hpow] using hres
      linarith

lemma exists_pTilde_roots_family :
    ∀ n : ℕ, 1 ≤ n → ∃ ρ : ℝ → Fin n → ℝ,
      (∀ s ∈ Set.Ioc (0 : ℝ) 1,
        (∀ i, ρ s i < 0) ∧ StrictAnti (ρ s) ∧ (∀ i, (pTilde n s).IsRoot (ρ s i))) ∧
      (∀ i : Fin n, StrictAntiOn (fun s => ρ s i) (Set.Ioc (0 : ℝ) 1)) ∧
      (∀ (hn2 : 2 ≤ n), ∀ ρ' : ℝ → Fin (n - 1) → ℝ,
        (∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (∀ i, ρ' s i < 0) ∧ StrictAnti (ρ' s) ∧ (∀ i, (pTilde (n - 1) s).IsRoot (ρ' s i))) →
        (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < ρ s ⟨k.val, by omega⟩) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      let ρ : ℝ → Fin 1 → ℝ := fun s _ => -s
      refine ⟨ρ, fun s hs => ?_, fun i s₁ hs₁ s₂ hs₂ hlt => ?_, fun hn2 => by omega⟩
      · refine ⟨fun _ => neg_lt_zero.mpr hs.1, fun i j hij => by
          exfalso; have := i.isLt; have := j.isLt; omega, fun _ => ?_⟩
        rw [Polynomial.IsRoot, eval_pTilde, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]
        simp [ρ]
      · dsimp [ρ]; linarith
    · have hn2 : 2 ≤ n := by omega
      have hnm1 : 1 ≤ n - 1 := by omega
      rcases ih (n - 1) (by omega) hnm1 with ⟨ρ', hρ'_props, hρ'_dec, hρ'_inter⟩
      have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      have hsign_at_1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval (ρ' 1 k) := by
        intro s hs k
        let y : ℝ := ρ' 1 k
        let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k.val + 1) * (pTilde n t).eval y
        have hg0 : g 0 = 0 := by
          dsimp [g]
          rw [pTilde_zero_s hn, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          have hr0 : (pPoly (n - 1)).IsRoot y := (hρ'_props 1 h1_Ioc).2.2 k
          rw [hr0.eq_zero, mul_zero, mul_zero]
        have hg_cont : Continuous g :=
          continuous_const.mul (continuous_eval_pTilde_s n y)
        have hg_mono : StrictMonoOn g (Set.Icc 0 s) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont.continuousOn fun t ht => ?_
          rw [interior_Icc] at ht
          have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le hs.2⟩
          have hd : deriv g t = (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * (pTilde (n - 1) t).eval y) :=
            ((hasDerivAt_eval_pTilde_s hn y t).const_mul ((-1 : ℝ) ^ (k.val + 1))).deriv
          rw [hd, mul_left_comm]
          refine mul_pos (by positivity : (0 : ℝ) < n) ?_
          have hlead_t : 0 < (pTilde (n - 1) t).coeff (n - 1) := by
            rw [coeff_pTilde_self]
            exact Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
          have hev_t := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) t) hlead_t.ne'
            (hρ'_props t ht_Ioc).2.1.injective (hρ'_props t ht_Ioc).2.2 y
          rw [hev_t, mul_left_comm]
          refine mul_pos hlead_t (sign_prod_of_split (by omega : k.val + 1 ≤ n - 1) ?_ ?_)
          · intro i hi
            have hle : ρ' t k ≤ ρ' t i :=
              (hρ'_props t ht_Ioc).2.1.antitone (show i ≤ k from by change i.val ≤ k.val; omega)
            have hts : t < 1 := lt_of_lt_of_le ht.2 hs.2
            have hlt_s : ρ' 1 k < ρ' t k := hρ'_dec k ht_Ioc h1_Ioc hts
            linarith
          · intro i hi
            have hn3 : 3 ≤ n := by have := i.isLt; omega
            have hnm2 : 1 ≤ n - 2 := by omega
            rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
            have hinter_t := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 t ht_Ioc ⟨k.val, by omega⟩
            have hinter_1 := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 1 h1_Ioc ⟨k.val, by omega⟩
            have hle : ρ' t i ≤ ρ' t ⟨k.val + 1, by omega⟩ :=
              (hρ'_props t ht_Ioc).2.1.antitone
                (show (⟨k.val + 1, by omega⟩ : Fin (n - 1)) ≤ i from by change k.val + 1 ≤ i.val; omega)
            linarith [hinter_t.1, hinter_1.2]
        have hgt : g 0 < g s := hg_mono (Set.left_mem_Icc.mpr hs.1.le) (Set.right_mem_Icc.mpr hs.1.le) hs.1
        rwa [hg0] at hgt
      have hex_rho : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 → ∃ r : Fin n → ℝ,
          (∀ i, r i < 0) ∧ StrictAnti r ∧ (∀ i, (pTilde n s).IsRoot (r i)) ∧
          (∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < r ⟨k.val, by omega⟩) := by
        intro s hs
        have hlead_s : 0 < (pTilde n s).coeff n := by
          rw [coeff_pTilde_self]
          exact Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hp0 : 0 < (pTilde n s).eval 0 := by
          rw [eval_pTilde_zero_y]
          exact pow_pos hs.1 n
        exact exists_interlacing_roots_from_signs hn2 (natDegree_pTilde n s) hlead_s
          (hρ'_props 1 h1_Ioc).1 (hρ'_props 1 h1_Ioc).2.1 hp0 (hsign_at_1 s hs)
      classical
      let ρ : ℝ → Fin n → ℝ := fun s =>
        if hs : s ∈ Set.Ioc (0 : ℝ) 1 then Classical.choose (hex_rho s hs) else 0
      have hρ_props : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (∀ i, ρ s i < 0) ∧ StrictAnti (ρ s) ∧ (∀ i, (pTilde n s).IsRoot (ρ s i)) := by
        intro s hs
        have hspec := Classical.choose_spec (hex_rho s hs)
        dsimp [ρ]
        rw [dif_pos hs]
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
      have hρ_inter1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < ρ s ⟨k.val, by omega⟩ := by
        intro s hs k
        have hspec := Classical.choose_spec (hex_rho s hs)
        dsimp [ρ]
        rw [dif_pos hs]
        exact hspec.2.2.2 k
      have hsign_at_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval (ρ' s k) := by
        intro s hs k
        let y : ℝ := ρ' s k
        let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k.val + 1) * (pTilde n t).eval y
        have hg0_nonneg : 0 ≤ g 0 := by
          dsimp [g]
          rw [pTilde_zero_s hn, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          by_cases hs1 : s = 1
          · subst hs1
            have hr0 : (pPoly (n - 1)).IsRoot y := (hρ'_props 1 h1_Ioc).2.2 k
            rw [hr0.eq_zero, mul_zero, mul_zero]
          · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
            have hy_neg : y < 0 := (hρ'_props s hs).1 k
            have heq : (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * y * (pPoly (n - 1)).eval y) =
                ((n : ℝ) * (-y)) * ((-1 : ℝ) ^ k.val * (pPoly (n - 1)).eval y) := by
              rw [pow_succ]; ring
            rw [heq]
            have hny_pos : 0 < (n : ℝ) * (-y) := mul_pos (by positivity) (neg_pos.mpr hy_neg)
            refine (mul_pos hny_pos ?_).le
            have hlead_1 : 0 < (pPoly (n - 1)).coeff (n - 1) := by
              rw [pPoly, coeff_pTilde_self]
              exact Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
            have hev_1 := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) 1) hlead_1.ne'
              (hρ'_props 1 h1_Ioc).2.1.injective (hρ'_props 1 h1_Ioc).2.2 y
            rw [pPoly] at hlead_1 ⊢
            rw [hev_1, mul_left_comm]
            refine mul_pos hlead_1 (sign_prod_of_split (by omega : k.val ≤ n - 1) ?_ ?_)
            · intro i hi
              have hn3 : 3 ≤ n := by have := k.isLt; omega
              have hnm2 : 1 ≤ n - 2 := by omega
              rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
              have hinter_s := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 s hs ⟨k.val - 1, by omega⟩
              have hinter_1 := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 1 h1_Ioc ⟨k.val - 1, by omega⟩
              have hle : ρ' 1 ⟨k.val - 1, by omega⟩ ≤ ρ' 1 i :=
                (hρ'_props 1 h1_Ioc).2.1.antitone
                  (show i ≤ ⟨k.val - 1, by omega⟩ from by change i.val ≤ k.val - 1; omega)
              have hidx_s : (⟨(k.val - 1) + 1, by omega⟩ : Fin (n - 1)) = k := by
                ext; dsimp; omega
              rw [hidx_s] at hinter_s
              linarith [hinter_s.1, hinter_1.2]
            · intro i hi
              have hle : ρ' 1 i ≤ ρ' 1 k :=
                (hρ'_props 1 h1_Ioc).2.1.antitone (show k ≤ i from by change k.val ≤ i.val; omega)
              have hlt_s : ρ' 1 k < y := hρ'_dec k hs h1_Ioc hs_lt
              linarith
        have hg_cont : Continuous g :=
          continuous_const.mul (continuous_eval_pTilde_s n y)
        have hg_mono : StrictMonoOn g (Set.Icc 0 s) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont.continuousOn fun t ht => ?_
          rw [interior_Icc] at ht
          have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le hs.2⟩
          have hd : deriv g t = (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * (pTilde (n - 1) t).eval y) :=
            ((hasDerivAt_eval_pTilde_s hn y t).const_mul ((-1 : ℝ) ^ (k.val + 1))).deriv
          rw [hd, mul_left_comm]
          refine mul_pos (by positivity : (0 : ℝ) < n) ?_
          have hlead_t : 0 < (pTilde (n - 1) t).coeff (n - 1) := by
            rw [coeff_pTilde_self]
            exact Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
          have hev_t := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) t) hlead_t.ne'
            (hρ'_props t ht_Ioc).2.1.injective (hρ'_props t ht_Ioc).2.2 y
          rw [hev_t, mul_left_comm]
          refine mul_pos hlead_t (sign_prod_of_split (by omega : k.val + 1 ≤ n - 1) ?_ ?_)
          · intro i hi
            have hle : ρ' t k ≤ ρ' t i :=
              (hρ'_props t ht_Ioc).2.1.antitone (show i ≤ k from by change i.val ≤ k.val; omega)
            have hlt_s : y < ρ' t k := hρ'_dec k ht_Ioc hs ht.2
            linarith
          · intro i hi
            have hn3 : 3 ≤ n := by have := i.isLt; omega
            have hnm2 : 1 ≤ n - 2 := by omega
            rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
            have hinter_t := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 t ht_Ioc ⟨k.val, by omega⟩
            have hinter_s := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 s hs ⟨k.val, by omega⟩
            have hle : ρ' t i ≤ ρ' t ⟨k.val + 1, by omega⟩ :=
              (hρ'_props t ht_Ioc).2.1.antitone
                (show (⟨k.val + 1, by omega⟩ : Fin (n - 1)) ≤ i from by change k.val + 1 ≤ i.val; omega)
            linarith [hinter_t.1, hinter_s.2]
        have hgt : g 0 < g s := hg_mono (Set.left_mem_Icc.mpr hs.1.le) (Set.right_mem_Icc.mpr hs.1.le) hs.1
        linarith
      have hρ_inter_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩ := by
        intro s hs
        have hlead_s : 0 < (pTilde n s).coeff n := by
          rw [coeff_pTilde_self]
          exact Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hp0 : 0 < (pTilde n s).eval 0 := by
          rw [eval_pTilde_zero_y]
          exact pow_pos hs.1 n
        rcases exists_interlacing_roots_from_signs hn2 (natDegree_pTilde n s) hlead_s
            (hρ'_props s hs).1 (hρ'_props s hs).2.1 hp0 (hsign_at_s s hs) with
          ⟨z, _, hz_anti, hz_root, hz_inter⟩
        have hz_eq : z = ρ s :=
          roots_unique_of_strictAnti (natDegree_pTilde n s) hlead_s.ne' hz_anti
            (hρ_props s hs).2.1 hz_root (hρ_props s hs).2.2
        rwa [← hz_eq]
      have hρ_dec : ∀ i : Fin n, StrictAntiOn (fun s => ρ s i) (Set.Ioc (0 : ℝ) 1) :=
        pTilde_roots_strictAntiOn hn2 (fun s hs => (hρ'_props s hs).2.1)
          (fun s hs => (hρ'_props s hs).2.2) (fun s hs => (hρ_props s hs).2.1)
          (fun s hs => (hρ_props s hs).2.2) hρ_inter_s
      refine ⟨ρ, hρ_props, hρ_dec, fun _ ρ_any hρ_any_props => ?_⟩
      have h_eq : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ρ_any s = ρ' s := by
        intro s hs
        have hlead_s : (pTilde (n - 1) s).coeff (n - 1) ≠ 0 := by
          rw [coeff_pTilde_self]
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
        exact roots_unique_of_strictAnti (natDegree_pTilde (n - 1) s) hlead_s
          (hρ_any_props s hs).2.1 (hρ'_props s hs).2.1
          (hρ_any_props s hs).2.2 (hρ'_props s hs).2.2
      refine ⟨fun s hs k => ?_, fun s hs k => ?_⟩
      · rw [h_eq 1 h1_Ioc]
        exact hρ_inter1 s hs k
      · rw [h_eq s hs]
        exact hρ_inter_s s hs k

lemma exists_pPoly_interlacing_roots :
    ∀ n : ℕ, 1 ≤ n → ∃ r : Fin n → ℝ,
      (∀ i, r i < 0) ∧
      StrictAnti r ∧
      (∀ i, (pPoly n).IsRoot (r i)) ∧
      (∀ (hn2 : 2 ≤ n),
        ∀ r' : Fin (n - 1) → ℝ,
          (∀ i, r' i < 0) → StrictAnti r' → (∀ i, (pPoly (n - 1)).IsRoot (r' i)) →
          ∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < r' k ∧ r' k < r ⟨k.val, by omega⟩) := by
  intro n hn
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases exists_pTilde_roots_family n hn with ⟨ρ, hρ_props, _, hρ_inter⟩
  refine ⟨ρ 1, (hρ_props 1 h1_Ioc).1, (hρ_props 1 h1_Ioc).2.1, (hρ_props 1 h1_Ioc).2.2, ?_⟩
  intro hn2 r' hr'_neg hr'_anti hr'_root k
  rcases exists_pTilde_roots_family (n - 1) (by omega) with ⟨ρ', hρ'_props, _, _⟩
  have hlead_1 : (pPoly (n - 1)).coeff (n - 1) ≠ 0 := by
    rw [pPoly, coeff_pTilde_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hr'_eq : r' = ρ' 1 :=
    roots_unique_of_strictAnti (natDegree_pTilde (n - 1) 1) hlead_1 hr'_anti
      (hρ'_props 1 h1_Ioc).2.1 hr'_root (hρ'_props 1 h1_Ioc).2.2
  rw [hr'_eq]
  exact (hρ_inter hn2 ρ' hρ'_props).1 1 h1_Ioc k



end Arxiv250217274

/-! The reciprocal map reverses order on the negative real axis. The accepted
root construction supplies decreasing negative roots of `pPoly`; its reciprocal
identity therefore supplies the increasing roots required by this reduction. -/

theorem OMA.solution : OMA.R_arxiv_2502_17274_R1_H1_R1.H1 := by
  classical
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i j hij hj
      omega
    · intro i hi
      omega
  have hpred : 1 ≤ n - 1 := by omega
  obtain ⟨s, hsneg, hsanti, hsroot, _⟩ :=
    Arxiv250217274.exists_pPoly_interlacing_roots (n - 1) hpred
  let r : ℕ → ℝ := fun i => if hi : i < n - 1 then (s ⟨i, hi⟩)⁻¹ else 0
  refine ⟨r, ?_, ?_⟩
  · intro i j hij hj
    have hi : i < n - 1 := by omega
    dsimp only [r]
    rw [dif_pos hi, dif_pos hj]
    exact (inv_lt_inv_of_neg (hsneg ⟨i, hi⟩) (hsneg ⟨j, hj⟩)).mpr
      (hsanti (show (⟨i, hi⟩ : Fin (n - 1)) < ⟨j, hj⟩ from hij))
  · intro i hi
    dsimp only [r]
    rw [dif_pos hi]
    refine ⟨inv_lt_zero.mpr (hsneg ⟨i, hi⟩), ?_⟩
    have hy : s ⟨i, hi⟩ ≠ 0 := (hsneg ⟨i, hi⟩).ne
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have heq := Arxiv250217274.eval_pPoly_inv (n - 1) hy
    rw [(hsroot ⟨i, hi⟩).eq_zero] at heq
    have hzero : (Arxiv250217274.fPoly (n - 1)).eval (s ⟨i, hi⟩)⁻¹ = 0 :=
      (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero hfac (pow_ne_zero _ hy))
    have hpoly : (Arxiv250217274.fPoly (n - 1)).map (algebraMap ℝ ℂ) =
        ∑ j ∈ Finset.range n,
          OMA.S_arxiv_2502_17274.scaledPower (n - 1 - j) ((j : ℂ) + 1) := by
      simpa only [show n - 1 + 1 = n by omega] using
        Arxiv250217274.map_fPoly (n - 1)
    rw [← hpoly]
    change ((Arxiv250217274.fPoly (n - 1)).map (algebraMap ℝ ℂ)).eval
      ((algebraMap ℝ ℂ) ((s ⟨i, hi⟩)⁻¹)) = 0
    rw [Polynomial.eval_map_apply, hzero, map_zero]
