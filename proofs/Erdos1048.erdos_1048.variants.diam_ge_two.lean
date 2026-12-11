import FormalConjectures.ErdosProblems.«1048»

section
open Polynomial Finset Set Metric Complex
open scoped Classical

private lemma enR (p : ℂ[X]) {n : ℕ} (h : p.natDegree = n) : ∃ a : Fin n → ℂ, univ.val.map a = p.roots ∧ ∀ i, a i ∈ p.roots := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := Quot.exists_rep _
  have := (splits_iff_card_roots.1 (IsAlgClosed.splits p)).trans h
  rw [← hl, Multiset.coe_card] at this; subst this
  have e : univ.val.map l.get = p.roots := by simp [hl]
  exact ⟨_, e, fun i => e ▸ Multiset.mem_map_of_mem _ (mem_univ i)⟩

open MvPolynomial in
private lemma psP (H : ℂ[X][X]) (hH : H.Monic) (k : ℕ) :
    ∃ q : ℂ[X], ∀ v (x : Fin H.natDegree → ℂ), univ.val.map x = (H.map (evalRingHom v)).roots → q.eval v = ∑ i, x i ^ k := by
  obtain ⟨p, hp⟩ := esymmAlgHom_surjective (σ := Fin H.natDegree) (R := ℂ) (Fintype.card_fin _).le ⟨_, psum_isSymmetric _ ℂ k⟩
  refine ⟨MvPolynomial.aeval (fun i : Fin _ => (-1) ^ (i.1 + 1) * H.coeff (H.natDegree - (i.1 + 1))) p, fun v x hx => ?_⟩
  have h := congrArg (fun q => MvPolynomial.aeval x q.1) hp
  simp only [esymmAlgHom_apply, comp_aeval_apply, aeval_esymm_eq_multiset_esymm, hx, psum, map_sum, map_pow, MvPolynomial.aeval_X] at h
  rw [← h, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]; refine congrArg (MvPolynomial.aeval · p) (funext fun i => ?_)
  simp only [Polynomial.coe_aeval_eq_eval, map_mul, map_pow, map_neg, map_one]
  rw [← coe_evalRingHom, ← Polynomial.coeff_map, coeff_eq_esymm_roots_of_card (splits_iff_card_roots.1 (IsAlgClosed.splits _)) (by rw [hH.natDegree_map]; omega),
    (hH.map _).leadingCoeff, hH.natDegree_map, Nat.sub_sub_self (by omega)]
  simp [← mul_assoc, ← mul_pow]

private lemma rd {z a : ℂ} {t : ℝ} (ht : t ≤ 1) (ha : ‖a‖ ≤ t * ‖z‖) : ‖t • z - a‖ ≤ ‖z - a‖ := by
  have h := re_le_norm (z * starRingEnd ℂ a); have hz := Complex.sq_norm z; have u : 0 ≤ 1 - t := sub_nonneg.2 ht
  rw [norm_mul, norm_conj] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, smul_re, smul_im, smul_eq_mul, mul_re, conj_re, conj_im] at h hz ⊢
  nlinarith [congrArg ((1 - t ^ 2) * ·) hz, mul_nonneg u (sub_nonneg.2 h),
    mul_nonneg (mul_nonneg u (norm_nonneg z)) (sub_nonneg.2 ha), mul_nonneg u (mul_nonneg u (sq_nonneg ‖z‖))]

private lemma rP {n k : ℕ} {x y : ℂ} (hn : 0 < n) (hx : x ^ n = 1) (hy : y ^ n = 1) : 0 ≤ ((x + y) ^ (2 * n * k)).re := by
  let J := starRingEnd ℂ
  have h (z : ℂ) (hz : z ^ n = 1) : z * J z = 1 := by
    rw [mul_conj', (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').1 (by rw [← norm_pow, hz, norm_one])]; simp
  have e : (x + y) ^ 2 * (J x * J y) = (x + y) * J (x + y) := by
    rw [map_add]; linear_combination (x * J y + 2 * y * J y - 1) * h x hx + (y * J x + 1) * h y hy
  have : (J x * J y) ^ (n * k) = 1 := by rw [← map_mul, ← map_pow, mul_pow, pow_mul, pow_mul, hx, hy]; simp
  rw [mul_assoc, pow_mul, ← mul_one (((x + y) ^ 2) ^ (n * k)), ← this, ← mul_pow, e, mul_conj, ← ofReal_pow, ofReal_re]
  exact pow_nonneg (normSq_nonneg _) _

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two := fun r hr₀ hr₁ f hmonic hdeg hroots => by
  have hn : 0 < f.natDegree := natDegree_pos_iff_degree_pos.2 (zero_lt_one.trans_le hdeg)
  obtain ⟨w, hw, hwr⟩ := enR f rfl; replace hwr i := hroots _ (hwr i)
  have hf (z : ℂ) : ‖f.eval z‖ = ∏ i, ‖z - w i‖ := by rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hmonic, ← hw, Multiset.map_map, ← norm_prod]; rfl
  have h0 : ‖f.eval 0‖ ≤ 1 := by rw [hf]; exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by simpa using (hwr i).trans (by linarith)
  have hE := (StarConvex.isPathConnected (s := Erdos1043.levelSet f) (fun z (hz : ‖_‖ ≤ 1) a b _ hb hab => by
    show ‖f.eval _‖ ≤ 1; rw [smul_zero, zero_add, hf]; rw [hf] at hz
    by_cases h : ‖b • z‖ ≤ r
    · exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ => (norm_sub_le _ _).trans (by linarith [hwr i])
    rw [norm_smul, Real.norm_of_nonneg hb] at h
    exact (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => rd (by linarith) ((hwr i).trans (not_le.1 h).le)).trans hz) h0
    ).isConnected.isPreconnected.subset_connectedComponentIn h0 subset_rfl
  refine le_of_forall_lt fun c hc => by_contra fun hcon => ?_; push Not at hcon
  have hdist (z z' : ℂ) (hz : ‖f.eval z‖ ≤ 1) (hz' : ‖f.eval z'‖ ≤ 1) : dist z z' ≤ c.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_lt hc), ← edist_dist]; exact (edist_le_ediam_of_mem (hE hz) (hE hz')).trans hcon
  let P : ℂ[X][X] := ∏ i, (X - C (C (w i) * X)) - 1; let ev := evalRingHom (R := ℂ)
  have hP : P.Monic := (monic_prod_X_sub_C _ _).sub_of_left (by simp only [degree_one, degree_prod, degree_X_sub_C, sum_const, card_univ, Fintype.card_fin, nsmul_one]; exact_mod_cast hn)
  have hPv v : P.map (ev v) = ∏ i, (X - C (w i * v)) - 1 := by simp [P, ev, Polynomial.map_sub, Polynomial.map_prod]
  have hR v x (hx : x ∈ (P.map (ev v)).roots) : ∏ i, (x - w i * v) = 1 := by
    have := (mem_roots (hP.map _).ne_zero).1 hx; rw [hPv] at this; simpa [sub_eq_zero, eval_prod] using this
  have hen v := enR (P.map (ev v)) (hP.natDegree_map _); choose q hq using psP P hP; let d := P.natDegree
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (d * d + 1))
    (pow_lt_one₀ (by positivity) (by linarith [ENNReal.toReal_lt_of_lt_ofReal (b := 2) (by simpa using hc)] : c.toReal / 2 < 1) (by omega : 2 * f.natDegree ≠ 0))
  let m := 2 * f.natDegree * j; let b := ∑ k ∈ range (m + 1), (q (m - k)).comp (-X) * (C (m.choose k : ℂ) * q k)
  have hb v (x y : Fin d → ℂ) (hx : univ.val.map x = (P.map (ev v)).roots) (hy : univ.val.map y = (P.map (ev (-v))).roots) :
      b.eval v = ∑ p : _ × _, (x p.1 + y p.2) ^ m := by
    simp only [Fintype.sum_prod_type, b, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_neg, eval_X, hq _ _ _ hx, hq _ _ _ hy, add_pow, sum_mul, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have key u x (hu : ‖u‖ = 1) (hx : x ∈ (P.map (ev u)).roots) : ‖f.eval (x / u)‖ ≤ 1 := by
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    rw [hf, ← norm_one (α := ℂ), ← hR u x hx, norm_prod]
    exact (prod_congr rfl fun i _ => by rw [show x / u - w i = (x - w i * u) / u by field_simp, norm_div, hu, div_one]).le
  have h0' : ‖b.eval 0‖ ≤ d * d * c.toReal ^ m := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball b.differentiable.diffContOnCl (fun v hv => ?_) (subset_closure (mem_ball_self one_pos))
    replace hv : ‖v‖ = 1 := by simpa using frontier_ball_subset_sphere hv
    obtain ⟨x, hx, hxm⟩ := hen v; obtain ⟨y, hy, hym⟩ := hen (-v); rw [hb v x y hx hy]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (c.toReal ^ m) fun p _ => ?_).trans_eq (by simp [d, mul_assoc]))
    have := hdist _ _ (key v _ hv (hxm p.1)) (key (-v) _ (by rwa [norm_neg]) (hym p.2))
    rw [dist_eq_norm, div_neg, sub_neg_eq_add, ← add_div, norm_div, hv, div_one] at this; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) this _
  obtain ⟨x, hx, hxm⟩ := hen 0; obtain ⟨y, hy, hym⟩ := hen (-0); have e := hb 0 x y hx hy; rw [neg_zero] at hy hym
  have oM : (1 : ℂ) ∈ (P.map (ev 0)).roots := by rw [mem_roots (hP.map _).ne_zero, hPv]; simp
  have hu z (hz : z ∈ (P.map (ev 0)).roots) : z ^ f.natDegree = 1 := by simpa using hR 0 z hz
  obtain ⟨i0, -, hi0⟩ := Multiset.mem_map.1 (hx ▸ oM); obtain ⟨j0, -, hj0⟩ := Multiset.mem_map.1 (hy ▸ oM)
  have hlow : (2 : ℝ) ^ m ≤ (b.eval 0).re := by
    rw [e, re_sum]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => rP hn (hu _ (hxm p.1)) (hu _ (hym p.2))) (mem_univ (i0, j0)))
    dsimp only; rw [hi0, hj0, show (1 : ℂ) + 1 = (2 : ℝ) by norm_num, ← ofReal_pow, ofReal_re]
  rw [← pow_mul, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  nlinarith [hlow.trans ((re_le_norm _).trans h0'), pow_nonneg (ENNReal.toReal_nonneg (a := c)) m]

end
