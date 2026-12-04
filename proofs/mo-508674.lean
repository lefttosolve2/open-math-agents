import OMAStatements.S_mo_508674

/-!
# Proof of OMA.S_mo_508674.main

Prior art attribution:
- Question posed by Alberto Caldera (https://mathoverflow.net/questions/508674).
- Statement formalized by Sudharsan Rajendiran (`statements/mo-508674.lean`).
- Known in Banach space theory: cf. W. B. Johnson and G. Schechtman, *Multiplication operators
  on L(L_p) and ℓ_p-strictly singular operators*, J. Eur. Math. Soc. 10 (2008), 1105-1119,
  Section 3, Lemma 1 (arXiv:0708.0560), and M. I. Kadec and A. Pełczyński (1962).

Elementary self-contained proof via Markov truncation `F_n = G_n + H_n`, `L_p ≤ L_2` on `[0, 1]`,
and a single unified Rademacher type-`q` bound applied at `q = 2` (for `G`) and `q = p` (for `H`).
-/

namespace OMA.Proof_mo_508674

open MeasureTheory OMA.S_mo_508674
open scoped ENNReal BigOperators

private abbrev sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma mu_univ : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]

private instance : IsProbabilityMeasure μ := ⟨mu_univ⟩

private lemma eLpNorm_pow {q : ℝ} (hq : 0 < q) (g : ℝ → ℝ) :
    eLpNorm g (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [ENNReal.ofReal_eq_zero]; linarith)
    ENNReal.ofReal_ne_top (f := g) (μ := μ)
  rw [ENNReal.toReal_ofReal hq.le] at h
  rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

private lemma pair_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (u v : ℝ) :
    |u + v| ^ p + |u - v| ^ p ≤ 2 * (|u| ^ p + |v| ^ p) := by
  have h0 : 0 ≤ p / 2 := by linarith
  have h1 : p / 2 ≤ 1 := by linarith
  have hsq : ∀ t : ℝ, |t| ^ p = (t ^ 2) ^ (p / 2) := fun t => by
    rw [← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
    congr 1; push_cast; ring
  rw [hsq (u + v), hsq (u - v), hsq u, hsq v]
  have hm := (Real.concaveOn_rpow h0 h1).2 (sq_nonneg (u + v)) (sq_nonneg (u - v))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1 / 2 : ℝ) * (u + v) ^ 2 + (1 / 2 : ℝ) * (u - v) ^ 2 = u ^ 2 + v ^ 2 by ring] at hm
  have hs := Real.rpow_add_le_add_rpow (sq_nonneg u) (sq_nonneg v) h0 h1
  linarith

private lemma rad_pt {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∀ (N : ℕ) (x : Fin N → ℝ),
      ∑ s : Fin N → Bool, |∑ i : Fin N, sgn (s i) * x i| ^ p ≤
        (2 : ℝ) ^ N * ∑ i : Fin N, |x i| ^ p
  | 0, _ => by simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | N + 1, x => by
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
      ⟨fun q => Fin.cons q.1 q.2, fun s => (s 0, fun i => s i.succ),
       fun ⟨_, _⟩ => by ext <;> simp, fun _ => funext fun i => Fin.cases (by simp) (fun _ => by simp) i⟩
    rw [← Fintype.sum_equiv e (fun q => |∑ i : Fin (N + 1), sgn (e q i) * x i| ^ p) _ fun _ => rfl,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have hst : ∀ s : Fin N → Bool,
        |∑ i : Fin (N + 1), sgn (e (true, s) i) * x i| ^ p +
          |∑ i : Fin (N + 1), sgn (e (false, s) i) * x i| ^ p ≤
        2 * (|∑ i : Fin N, sgn (s i) * x i.succ| ^ p + |x 0| ^ p) := fun s => by
      simp only [Fin.sum_univ_succ, e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, sgn,
        Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul]
      rw [add_comm (x 0), add_comm (-x 0), ← sub_eq_add_neg]
      exact pair_le hp1 hp2 _ _
    have ih := rad_pt hp1 hp2 N (fun i => x i.succ)
    have hcard : (∑ _s : Fin N → Bool, |x 0| ^ p) = (2 : ℝ) ^ N * |x 0| ^ p := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hle : ∑ s : Fin N → Bool,
        (|∑ i : Fin (N + 1), sgn (e (true, s) i) * x i| ^ p +
          |∑ i : Fin (N + 1), sgn (e (false, s) i) * x i| ^ p) ≤
        2 * (∑ s : Fin N → Bool, |∑ i : Fin N, sgn (s i) * x i.succ| ^ p +
          ∑ _s : Fin N → Bool, |x 0| ^ p) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hst s
    have : (2 : ℝ) ^ (N + 1) * ∑ i : Fin (N + 1), |x i| ^ p =
        2 * ((2 : ℝ) ^ N * ∑ i : Fin N, |x i.succ| ^ p + (2 : ℝ) ^ N * |x 0| ^ p) := by
      rw [Fin.sum_univ_succ, pow_succ]; ring
    linarith

private lemma rad_bound {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) {N : ℕ}
    (U : Fin N → ℝ → ℝ) (hU : ∀ i, Measurable (U i))
    {B : ℝ} (hB : 0 ≤ B) (hUB : ∀ i, ∫⁻ x, ‖U i x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (B ^ q)) :
    (∀ s : Fin N → Bool, eLpNorm (fun x => ∑ i : Fin N, sgn (s i) * U i x) (ENNReal.ofReal q) μ ≠ ∞) ∧
    (∑ s : Fin N → Bool,
        (eLpNorm (fun x => ∑ i : Fin N, sgn (s i) * U i x) (ENNReal.ofReal q) μ).toReal) /
        (2 : ℝ) ^ N ≤ B * (N : ℝ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  let S : (Fin N → Bool) → ℝ → ℝ := fun s x => ∑ i : Fin N, sgn (s i) * U i x
  let u : (Fin N → Bool) → ℝ := fun s => (eLpNorm (S s) (ENNReal.ofReal q) μ).toReal
  have hmS : ∀ s, Measurable (S s) := fun s =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hU i)
  have hrad : ∑ s : Fin N → Bool, ∫⁻ x, ‖S s x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * (N * B ^ q)) := by
    rw [← lintegral_finsetSum _ fun s _ => (hmS s).enorm.pow_const q]
    have hstep : ∫⁻ x, ∑ s : Fin N → Bool, ‖S s x‖ₑ ^ q ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) * ∑ i : Fin N, ∫⁻ x, ‖U i x‖ₑ ^ q ∂μ := by
      rw [← lintegral_finsetSum _ fun i _ => (hU i).enorm.pow_const q,
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hU i).enorm.pow_const q)]
      refine lintegral_mono fun x => ?_
      have hc : ∀ t : ℝ, ‖t‖ₑ ^ q = ENNReal.ofReal (|t| ^ q) := fun t => by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) hq0.le]
      simp_rw [S, hc]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (rad_pt hq1 hq2 N fun i => U i x)
    refine hstep.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact (Finset.sum_le_sum fun i _ => hUB i).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hfin : ∀ s, eLpNorm (S s) (ENNReal.ofReal q) μ ≠ ∞ := fun s => by
    have hlt : eLpNorm (S s) (ENNReal.ofReal q) μ ^ q < ∞ := by
      rw [eLpNorm_pow hq0]
      exact lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ s)).trans hrad)
        ENNReal.ofReal_lt_top
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hq0] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hfin, ?_⟩
  have hsum : ∑ s : Fin N → Bool, u s ^ q ≤ (2 : ℝ) ^ N * (N * B ^ q) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _]
    have heq : ∀ s, ENNReal.ofReal (u s ^ q) = ∫⁻ x, ‖S s x‖ₑ ^ q ∂μ := fun s => by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
        ENNReal.ofReal_toReal (hfin s), eLpNorm_pow hq0]
    exact (Finset.sum_congr rfl fun s _ => heq s).trans_le hrad
  have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hj := (convexOn_rpow hq1).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin N → Bool => ((2 : ℝ) ^ N)⁻¹) (p := u)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ h2p.ne'])
    (fun _ _ => ENNReal.toReal_nonneg)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  have hqle : ((∑ s : Fin N → Bool, u s) / (2 : ℝ) ^ N) ^ q ≤ (B * (N : ℝ) ^ (1 / q)) ^ q :=
    hj.trans <| ((div_le_div_of_nonneg_right hsum h2p.le).trans_eq (mul_div_cancel_left₀ _ h2p.ne')).trans_eq <| by
      rw [Real.mul_rpow hB (Real.rpow_nonneg (Nat.cast_nonneg N) _),
        ← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hq0.ne', Real.rpow_one, mul_comm]
  have hnn : 0 ≤ (∑ s : Fin N → Bool, u s) / (2 : ℝ) ^ N :=
    div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) h2p.le
  calc
    (∑ s : Fin N → Bool, u s) / (2 : ℝ) ^ N
        = (((∑ s : Fin N → Bool, u s) / (2 : ℝ) ^ N) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hnn, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ ((B * (N : ℝ) ^ (1 / q)) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hqle (by positivity)
    _ = B * (N : ℝ) ^ (1 / q) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]

private lemma lp_sum_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset ℕ) (g : ℕ → Lp ℝ p μ) :
    ((∑ i ∈ s, g i : Lp ℝ p μ) : ℝ → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, (g i : ℝ → ℝ) x := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ] with x _; simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ t, g i), ih] with x h1 h2
    simp only [Pi.add_apply] at h1
    rw [h1, h2, Finset.sum_insert ha]

end OMA.Proof_mo_508674

open MeasureTheory OMA.S_mo_508674 OMA.Proof_mo_508674
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_508674.main := by
  intro p hp1 hp2 hfact C hCb _ hCei
  rintro ⟨f, hfC, c, hc, hEq⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hCb
  set M₀ := max M 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, hδ0, hδ⟩ := hCei (c / 2) (half_pos hc)
  set K := (2 * M₀ ^ p / δ) ^ (1 / p) + 1
  have hK0 : 0 < K := by positivity
  have hKp : 2 * M₀ ^ p / δ < K ^ p := by
    have hb : 0 ≤ 2 * M₀ ^ p / δ := by positivity
    calc
      2 * M₀ ^ p / δ = ((2 * M₀ ^ p / δ) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hb, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ < K ^ p := Real.rpow_lt_rpow (Real.rpow_nonneg hb _) (by linarith) hp0
  let F : ℕ → ℝ → ℝ := fun n => (Lp.aestronglyMeasurable (f n)).mk (f n)
  have hFm : ∀ n, Measurable (F n) := fun n => (Lp.aestronglyMeasurable (f n)).stronglyMeasurable_mk.measurable
  have hFae : ∀ n, (f n : ℝ → ℝ) =ᵐ[μ] F n := fun n => (Lp.aestronglyMeasurable (f n)).ae_eq_mk
  let A : ℕ → Set ℝ := fun n => {x | K < |F n x|}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const (hFm n).abs
  let G : ℕ → ℝ → ℝ := fun n => (A n)ᶜ.indicator (F n)
  let H : ℕ → ℝ → ℝ := fun n => (A n).indicator (F n)
  have hGm : ∀ n, Measurable (G n) := fun n => (hFm n).indicator (hAm n).compl
  have hHm : ∀ n, Measurable (H n) := fun n => (hFm n).indicator (hAm n)
  have hGb : ∀ n x, |G n x| ≤ K := fun n x => by
    by_cases hx : x ∈ A n
    · simp [G, hx, hK0.le]
    · simpa [G, A, hx] using le_of_not_gt hx
  have hH_le : ∀ n, eLpNorm (H n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c / 2) := fun n => by
    rw [eLpNorm_congr_ae (hFae n).symm.indicator]
    refine hδ (A n) (hAm n) ?_ (f n) (hfC n)
    have hmk : ENNReal.ofReal (K ^ p) * μ (A n) ≤ ENNReal.ofReal (M₀ ^ p) := by
      calc
        ENNReal.ofReal (K ^ p) * μ (A n) = ∫⁻ _ in A n, ENNReal.ofReal (K ^ p) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in A n, ‖F n x‖ₑ ^ p ∂μ := setLIntegral_mono' (hAm n) fun x hx => by
              rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg hK0.le hp0.le]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hx)) hp0.le
        _ ≤ ∫⁻ x, ‖F n x‖ₑ ^ p ∂μ := setLIntegral_le_lintegral _ _
        _ = eLpNorm (F n) (ENNReal.ofReal p) μ ^ p := (eLpNorm_pow hp0 _).symm
        _ = ENNReal.ofReal (‖f n‖ ^ p) := by
              rw [← eLpNorm_congr_ae (hFae n), Lp.norm_def,
                ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
                ENNReal.ofReal_toReal (Lp.memLp (f n)).eLpNorm_lt_top.ne]
        _ ≤ ENNReal.ofReal (M₀ ^ p) := ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) ((hM _ (hfC n)).trans (le_max_left _ _)) hp0.le)
    have hst : ENNReal.ofReal (M₀ ^ p) < ENNReal.ofReal (K ^ p) * ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have := (div_lt_iff₀ hδ0).mp hKp
      have : 0 < M₀ ^ p := Real.rpow_pos_of_pos hM₀ p
      linarith
    by_contra hge
    push Not at hge
    exact (not_lt_of_ge (by gcongr : ENNReal.ofReal (K ^ p) * ENNReal.ofReal δ ≤ _))
      (lt_of_le_of_lt hmk hst)
  have hexp : (0 : ℝ) < 1 / p - 1 / 2 := by
    have := one_div_lt_one_div_of_lt hp0 hp2; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K / c) ^ (1 / (1 / p - 1 / 2)) + 1)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let Gsum : (Fin N → Bool) → ℝ → ℝ := fun s x => ∑ i : Fin N, sgn (s i) * G i.val x
  let Hsum : (Fin N → Bool) → ℝ → ℝ := fun s x => ∑ i : Fin N, sgn (s i) * H i.val x
  let uG : (Fin N → Bool) → ℝ := fun s => (eLpNorm (Gsum s) (ENNReal.ofReal 2) μ).toReal
  let uH : (Fin N → Bool) → ℝ := fun s => (eLpNorm (Hsum s) (ENNReal.ofReal p) μ).toReal
  obtain ⟨hGf, hG_avg⟩ := rad_bound (q := 2) (by norm_num) le_rfl (fun i : Fin N => G i.val)
    (fun i => hGm i.val) hK0.le fun i => by
      calc
        ∫⁻ x, ‖G i.val x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ _, ENNReal.ofReal (K ^ (2 : ℝ)) ∂μ :=
          lintegral_mono fun x => by
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg hK0.le (by norm_num)]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hGb i.val x)) (by norm_num)
        _ = ENNReal.ofReal (K ^ (2 : ℝ)) := by simp
  obtain ⟨hHf, hH_avg⟩ := rad_bound hp1.le hp2.le (fun i : Fin N => H i.val)
    (fun i => hHm i.val) (half_pos hc).le fun i => by
      rw [← eLpNorm_pow hp0, ← ENNReal.ofReal_rpow_of_nonneg (half_pos hc).le hp0.le]
      exact ENNReal.rpow_le_rpow (hH_le i.val) hp0.le
  have hpt : ∀ s : Fin N → Bool, c * (N : ℝ) ^ (1 / p) ≤ uG s + uH s := fun s => by
    let a : ℕ → ℝ := fun i => if h : i < N then sgn (s ⟨i, h⟩) else 0
    have hlow := (hEq N a).1
    have hsum_a : ∑ i ∈ Finset.range N, |a i| ^ p = (N : ℝ) := by
      have : ∀ i ∈ Finset.range N, |a i| ^ p = 1 := fun i hi => by
        have hl := Finset.mem_range.mp hi
        simp only [a, hl, dite_true, sgn]
        cases s ⟨i, hl⟩ <;> simp
      rw [Finset.sum_congr rfl this]; simp
    rw [hsum_a] at hlow
    have hae : ((∑ i ∈ Finset.range N, a i • f i : Lp ℝ (ENNReal.ofReal p) μ) : ℝ → ℝ) =ᵐ[μ]
        fun x => Gsum s x + Hsum s x := by
      have h1 := lp_sum_ae (Finset.range N) (fun i => a i • f i)
      have h2 : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range N,
          ((a i • f i : Lp ℝ (ENNReal.ofReal p) μ) : ℝ → ℝ) x = a i * F i x :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ => by
          filter_upwards [Lp.coeFn_smul (a i) (f i), hFae i] with x hs hf
          rw [hs, Pi.smul_apply, smul_eq_mul, hf]
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, Finset.sum_congr rfl hx2, ← Fin.sum_univ_eq_sum_range _ N]
      simp only [Gsum, Hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, i.isLt, dite_true, G, H]
      by_cases hx : x ∈ A i.val <;> simp [hx]
    refine hlow.trans ?_
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    have hmG : Measurable (Gsum s) := Finset.measurable_sum _ fun i _ => measurable_const.mul (hGm i.val)
    have hmH : Measurable (Hsum s) := Finset.measurable_sum _ fun i _ => measurable_const.mul (hHm i.val)
    have hG2 : eLpNorm (Gsum s) (ENNReal.ofReal p) μ ≤ eLpNorm (Gsum s) (ENNReal.ofReal 2) μ := by
      have h := eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le)
        hmG.aestronglyMeasurable (μ := μ)
      simpa only [mu_univ, ENNReal.one_rpow, mul_one] using h
    have htri := (eLpNorm_add_le hmG.aestronglyMeasurable hmH.aestronglyMeasurable Fact.out).trans
      (add_le_add_left hG2 _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hGf s, hHf s⟩) htri
    rwa [ENNReal.toReal_add (hGf s) (hHf s)] at htr
  have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have havg : c * (N : ℝ) ^ (1 / p) ≤
      (∑ s : Fin N → Bool, uG s) / (2 : ℝ) ^ N + (∑ s : Fin N → Bool, uH s) / (2 : ℝ) ^ N := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hpt s
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N by simp [Fintype.card_pi, Fintype.card_bool],
      Finset.sum_add_distrib] at hsum
    have := (div_le_div_iff_of_pos_right h2p).mpr hsum
    rwa [mul_div_cancel_left₀ _ h2p.ne', add_div] at this
  have hkey : (c / 2) * (N : ℝ) ^ (1 / p) ≤ K * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith
  have hdiv : (N : ℝ) ^ (1 / p - 1 / 2) ≤ 2 * K / c := by
    rw [show (N : ℝ) ^ (1 / p) = (N : ℝ) ^ (1 / p - 1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_add hN0]; congr 1; ring] at hkey
    have : 0 < (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hN0 _
    rw [le_div_iff₀ hc]; nlinarith
  have hbig : 2 * K / c < (N : ℝ) ^ (1 / p - 1 / 2) := by
    have hb : 0 ≤ 2 * K / c := by positivity
    calc
      2 * K / c = ((2 * K / c) ^ (1 / (1 / p - 1 / 2))) ^ (1 / p - 1 / 2) := by
        rw [← Real.rpow_mul hb, one_div_mul_cancel hexp.ne', Real.rpow_one]
      _ < (N : ℝ) ^ (1 / p - 1 / 2) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hb _) (by linarith) hexp
  linarith
