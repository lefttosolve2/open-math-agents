import OMAReductions.R_oeis_a398540_R1

-- Step oeis-a398540.R1.H2: coefficient convergence in the Number Challenge
-- Credit: @Halldon
-- Source: https://lefttosolve.com/p/oeis-a398540

/-!
# Coefficient convergence for the Number Challenge recurrence

We use @minimumnz's normalization from the parent reduction, the real-axis
pole argument and the resulting Cesàro limit. The upgrade from averages
to individual coefficients uses bounds on the previous extrema. This gives
a real-variable proof of H2.
-/

open Filter Finset
open scoped Topology BigOperators

namespace OMA.Ratio

def Kernel (K : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ i j : ℕ, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2 / ((i : ℝ) + 1) + 2 / ((j : ℝ) + 1)

def Rec (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ m : ℕ, ((m : ℝ) + 1) * v (m + 1) =
    ∑ i ∈ range (m + 1), K i (m - i) * v i * v (m - i)

def Abel (a : ℕ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → x < 1 → Summable (fun i : ℕ => a i * x ^ i)) ∧
  Tendsto (fun x : ℝ => (1 - x) * (∑' i : ℕ, a i * x ^ i)) (𝓝[<] 1) (𝓝 1)

def Cesaro (a : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / (n : ℝ)) atTop (𝓝 1)

end OMA.Ratio

namespace OMA.Ratio
namespace Karamata

noncomputable def base (n : ℕ) : ℝ := Real.exp (-(1 / (n : ℝ)))

lemma base_pos (n : ℕ) : 0 < base n := Real.exp_pos _

lemma base_lt {n : ℕ} (hn : 0 < n) : base n < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact neg_neg_of_pos (by positivity)

lemma base_pow (n i : ℕ) : base n ^ i = Real.exp (-((i : ℝ) / n)) := by
  unfold base
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma base_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => base n ^ k) atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have t := tendsto_one_div_atTop_nhds_zero_nat.neg.rexp
    simpa [base] using t.pow k
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact pow_lt_one₀ (base_pos n).le (base_lt hn) hk.ne'

lemma exp_scale (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - base n ^ k)) atTop (𝓝 (k : ℝ)) := by
  have hkn : Tendsto (fun n : ℕ => -((k : ℝ) / n)) atTop (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (k : ℝ)) |>.mul
        tendsto_one_div_atTop_nhds_zero_nat).neg
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change -((k : ℝ) / n) < 0
      exact neg_neg_of_pos (by positivity)
  have t := ((Real.hasDerivAt_exp 0).tendsto_slope_zero_left.comp hkn).mul_const (k : ℝ)
  rw [Real.exp_zero, one_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [base_pow]
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp
  ring

lemma abel_scale {a : ℕ → ℝ} (h : Abel a) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑' i : ℕ, a i * (base n ^ k) ^ i) / n)
      atTop (𝓝 (1 / k : ℝ)) := by
  have t := (h.2.comp (base_tendsto k hk)).div (exp_scale k hk) (by positivity)
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hpos : 0 < 1 - base n ^ k :=
    sub_pos.mpr (pow_lt_one₀ (base_pos n).le (base_lt hn) hk.ne')
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

lemma units : Abel (fun _ => 1) := by
  constructor
  · intro x hx hx'
    simpa using summable_geometric_of_lt_one hx.le hx'
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx' hx
    change x < 1 at hx'
    simp only [one_mul, tsum_geometric_of_lt_one hx.le hx', mul_inv_cancel₀ (sub_pos.mpr hx').ne']

/-- Every polynomial test has a limiting average independent of the weights. -/
lemma polynomial (P : Polynomial ℝ) :
    ∃ c : ℝ, ∀ a : ℕ → ℝ, Abel a →
      ∃ S : ℕ → ℝ, (∀ n, 0 < n →
        HasSum (fun i : ℕ => a i * base n ^ i * P.eval (base n ^ i)) (S n)) ∧
        Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (𝓝 c) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    refine ⟨p + q, fun a ha => ?_⟩
    obtain ⟨U,hu,tu⟩ := hp a ha
    obtain ⟨V,hv,tv⟩ := hq a ha
    refine ⟨fun n => U n + V n, fun n hn => ?_, ?_⟩
    · simp only [Polynomial.eval_add, mul_add]
      exact (hu n hn).add (hv n hn)
    · simpa only [add_div] using tu.add tv
  | monomial k c =>
    refine ⟨(1 / ↑(k+1) : ℝ) * c, fun a ha =>
      ⟨fun n => (∑' i : ℕ, a i * (base n ^ (k+1)) ^ i) * c, fun n hn => ?_, ?_⟩⟩
    · have s := ha.1 (base n ^ (k+1)) (pow_pos (base_pos n) _)
        (pow_lt_one₀ (base_pos n).le (base_lt hn) (by omega))
      have heq (i : ℕ) : a i * base n ^ i * (Polynomial.monomial k c).eval (base n ^ i)
          = a i * (base n ^ (k + 1)) ^ i * c := by
        rw [Polynomial.eval_monomial, ← pow_mul, ← pow_mul, Nat.mul_comm i k,
          Nat.add_mul, one_mul, pow_add]
        ring
      simp only [heq]
      exact s.hasSum.mul_right c
    · apply ((abel_scale ha (k+1) (by omega)).mul_const c).congr'
      filter_upwards with n
      ring

/-- Sandwich the two sharp cutoffs by one polynomial, allowing a small
multiple of the geometric kernel on each side. -/
lemma cutoff (u v : ℝ) (huv : u < v) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Polynomial ℝ, ∀ n : ℕ, 0 < n → ∀ i : ℕ,
      (if i < ⌈u * n⌉₊ then (1 : ℝ) else 0) ≤
          base n ^ i * (P.eval (base n ^ i) + δ) ∧
      base n ^ i * (P.eval (base n ^ i) - δ) ≤
          (if i < ⌈v * n⌉₊ then (1 : ℝ) else 0) := by
  let l := Real.exp (-v)
  let r := Real.exp (-u)
  have hl : 0 < l := Real.exp_pos _
  have hlt : l < r := Real.exp_lt_exp.mpr (neg_lt_neg huv)
  let f : ℝ → ℝ := fun x => max 0 (min 1 ((x-l)/(r-l))) / max x l
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    exact (continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const (r-l)))).div
      (continuous_id.max continuous_const) (fun x => (hl.trans_le (le_max_right x l)).ne')
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hcont δ hδ
  refine ⟨P, fun n hn i => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let x := base n ^ i
  have hx : 0 < x := pow_pos (base_pos n) _
  have hxl : x ≤ 1 := pow_le_one₀ (base_pos n).le (base_lt hn).le
  have he (s : ℝ) : i < ⌈s * n⌉₊ ↔ Real.exp (-s) < x := by
    dsimp [x]
    rw [Nat.lt_ceil, base_pow, Real.exp_lt_exp, neg_lt_neg_iff, div_lt_iff₀ hn']
  obtain ⟨hp,hq⟩ := abs_lt.mp (hP x ⟨hx.le,hxl⟩)
  have hmin : (if i < ⌈u * n⌉₊ then (1 : ℝ) else 0) ≤ x * f x := by
    split
    · next hi =>
      have hrx : r < x := (he u).mp hi
      have hfrac : 1 ≤ (x-l) / (r-l) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt)]
        linarith
      simp [f, min_eq_left hfrac, max_eq_left (hlt.trans hrx).le, hx.ne']
    · dsimp [f]
      positivity
  have hmax : x * f x ≤ (if i < ⌈v * n⌉₊ then (1 : ℝ) else 0) := by
    split
    · next hi =>
      have hlx : l < x := (he v).mp hi
      dsimp [f]
      rw [max_eq_left hlx.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']
      exact max_le zero_le_one (min_le_left _ _)
    · next hi =>
      have hxl' : x ≤ l := not_lt.mp (fun h => hi ((he v).mpr h))
      have hfrac : (x-l) / (r-l) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxl') (sub_nonneg.mpr hlt.le)
      simp [f, max_eq_left (le_trans (min_le_right (1 : ℝ) _) hfrac)]
  exact ⟨hmin.trans (mul_le_mul_of_nonneg_left (by linarith) hx.le),
    (mul_le_mul_of_nonneg_left (by linarith) hx.le).trans hmax⟩

lemma finiteSum (a : ℕ → ℝ) (n : ℕ) :
    HasSum (fun i : ℕ => a i * (if i < n then (1 : ℝ) else 0)) (∑ i ∈ range n, a i) := by
  have t : ∑ i ∈ range n, a i * (if i < n then (1 : ℝ) else 0) = ∑ i ∈ range n, a i := by
    apply sum_congr rfl
    intro i hi
    simp [(mem_range.mp hi)]
  rw [← t]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp [mt mem_range.mpr hi]

/-- A Tauberian comparison of nonnegative sequences at any two separated
scales. The common polynomial limit cancels, so no evaluation of it is needed. -/
lemma compare {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (A : Abel a) (B : Abel b) (u v : ℝ) (huv : u < v) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range ⌈u * n⌉₊, a i) / (n : ℝ) <
      (∑ i ∈ range ⌈v * n⌉₊, b i) / (n : ℝ) + 3 * δ := by
  obtain ⟨P,hP⟩ := cutoff u v huv δ hδ
  obtain ⟨c,hc⟩ := polynomial P
  obtain ⟨U,hU,tU⟩ := hc a A
  obtain ⟨V,hV,tV⟩ := hc b B
  have ta : Tendsto (fun n : ℕ => (∑' i, a i * base n ^ i) / n) atTop (𝓝 1) := by
    simpa using abel_scale A 1 (by norm_num)
  have tb : Tendsto (fun n : ℕ => (∑' i, b i * base n ^ i) / n) atTop (𝓝 1) := by
    simpa using abel_scale B 1 (by norm_num)
  have t := (tU.add (ta.mul_const δ)).sub (tV.sub (tb.mul_const δ))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
      t.eventually (eventually_lt_nhds (show c + 1 * δ - (c - 1 * δ) < 3 * δ by linarith))]
    with n hn ht
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have L : (∑ i ∈ range ⌈u * n⌉₊, a i) ≤ U n + (∑' i, a i * base n ^ i) * δ := by
    apply hasSum_le _ (finiteSum a _) ((hU n hn).add
      ((A.1 (base n) (base_pos n) (base_lt hn)).hasSum.mul_right δ))
    intro i
    rw [← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP n hn i).1 (ha i).le
  have R : V n - (∑' i, b i * base n ^ i) * δ ≤ (∑ i ∈ range ⌈v * n⌉₊, b i) := by
    apply hasSum_le _ ((hV n hn).sub
      ((B.1 (base n) (base_pos n) (base_lt hn)).hasSum.mul_right δ)) (finiteSum b _)
    intro i
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hP n hn i).2 (hb i).le
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right L hn'.le)
  apply lt_of_lt_of_le _ (add_le_add_left (div_le_div_of_nonneg_right R hn'.le) _)
  rw [add_div, sub_div, mul_div_right_comm, mul_div_right_comm]
  linarith

end Karamata

open Karamata in
theorem transfer (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (h : Abel a) : Cesaro a := by
  unfold Cesaro
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by unfold δ; positivity
  have L := compare (a := fun _ => 1) (fun _ => zero_lt_one) ha units h
    (1 - δ) 1 (by linarith) δ hδ
  have R := compare (b := fun _ => 1) ha (fun _ => zero_lt_one) h units
    1 (1 + δ) (by linarith) δ hδ
  filter_upwards [L, R, eventually_gt_atTop (0 : ℕ),
      tendsto_one_div_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)]
    with n hl hr hn hsmall
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [one_mul, Nat.ceil_natCast, sum_const, card_range, nsmul_eq_mul, mul_one] at hl hr
  have hl' : 1 - δ ≤ (⌈(1 - δ) * n⌉₊ : ℝ) / n :=
    (le_div_iff₀ hn').mpr (Nat.le_ceil _)
  have hr' : (⌈(1 + δ) * n⌉₊ : ℝ) / n < 1 + δ + 1 / n := by
    rw [div_lt_iff₀ hn', add_mul (1 + δ), div_mul_cancel₀ _ hn'.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  rw [Real.dist_eq, abs_lt]
  unfold δ at *
  constructor <;> linarith

end OMA.Ratio

namespace OMA.Ratio

/-! ## From convergence of averages to convergence of coefficients

A running minimum `b` gives the lower bound `u*v ≥ b*(u+v-b)`.
Conversely, if `u ≥ b` and `v ≤ M`, then `u*v ≤ b*v + M*(u-b)`.
After averaging, the first inequality raises every eventual lower bound
below one. The second bounds the running maximum and then forces the
upper limit to be at most one. -/

private theorem interior_kernel {K : ℕ → ℕ → ℝ} {c : ℝ} (hK : Kernel K c)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → 1 - δ ≤ K i j := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  have oneSide (i : ℕ) (hi : N ≤ i) : 2 / ((i : ℝ) + 1) ≤ δ / 2 := by
    have h : (4 : ℝ) < (i : ℝ) * δ := (div_lt_iff₀ hδ).mp
      (hN.trans_le (Nat.cast_le.mpr hi))
    apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
    nlinarith
  exact ⟨N, fun i j hi hj => by linarith [(hK i j).2.2, oneSide i hi, oneSide j hj]⟩

private noncomputable def mid (a : ℕ → ℝ) (N n : ℕ) : ℝ :=
  (∑ i ∈ Ico N (n - N), a i) / (n : ℝ)

private theorem mid_lim {a : ℕ → ℝ} (h : Cesaro a) (N : ℕ) :
    Tendsto (mid a N) atTop (𝓝 1) := by
  have hdiv (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((show Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / (n : ℝ)) atTop (𝓝 1)
      from h).sub (hdiv (∑ i ∈ range N, a i))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hdiv N)) (by norm_num)
  rw [sub_zero, add_zero, div_one] at ht
  apply (tendsto_add_atTop_iff_nat N).mp
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  simp only [Pi.div_apply, mid, Nat.add_sub_cancel, sum_Ico_eq_sub a hn, Nat.cast_add]
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  have hq : (0 : ℝ) < n + (N : ℝ) := by positivity
  field_simp

private theorem lower_bound {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K)
    {b δ : ℝ} {N m : ℕ} (hb : 0 ≤ b) (hd : δ ≤ 1)
    (hk : ∀ i j : ℕ, N ≤ i → N ≤ j → 1 - δ ≤ K i j)
    (hmin : ∀ i : ℕ, N ≤ i → i < m + 1 → b ≤ a i) :
    (1 - δ) * b * (2 * mid a N (m + 1) - b) ≤ a (m + 1) := by
  let s := Ico N (m + 1 - N)
  let f := fun i : ℕ => if i ∈ s then a i else 0
  have hδ : 0 ≤ 1 - δ := sub_nonneg.mpr hd
  have hf : ∑ i ∈ range (m + 1), f i = ∑ i ∈ s, a i := by
    have hs : s ⊆ range (m + 1) := by
      intro i hi
      rw [mem_range]
      simp only [s, mem_Ico] at hi
      omega
    simp only [f, sum_ite_mem, inter_eq_right.mpr hs]
  have hr : ∑ i ∈ range (m + 1), f (m - i) = ∑ i ∈ s, a i :=
    (sum_range_reflect f (m + 1)).trans hf
  have hs : ∑ i ∈ range (m + 1), (1 - δ) * b * (f i + f (m - i) - b) ≤
      ∑ i ∈ range (m + 1), K i (m - i) * a i * a (m - i) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hg : i ∈ s
    · have hj : m - i ∈ s := by
        simp only [s, mem_Ico] at hg ⊢
        omega
      simp only [f, if_pos hg, if_pos hj]
      have hiN := (mem_Ico.mp hg).1
      have hjN := (mem_Ico.mp hj).1
      calc
        _ ≤ (1 - δ) * (a i * a (m - i)) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hδ
          nlinarith [mul_nonneg (sub_nonneg.mpr (hmin i hiN hi'))
            (sub_nonneg.mpr (hmin (m - i) hjN (by omega)))]
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hk _ _ hiN hjN) (mul_pos (ha _) (ha _)).le
    · have hj : m - i ∉ s := by
        simp only [s, mem_Ico] at hg ⊢
        omega
      simp only [f, if_neg hg, if_neg hj, zero_add, zero_sub]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ hb) (neg_nonpos.mpr hb))
        (mul_pos (mul_pos (hc.trans_le (hK _ _).1) (ha _)) (ha _)).le
  rw [← hrec, ← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, hf, hr, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  simp only [mid, Nat.cast_add, Nat.cast_one]
  change (1 - δ) * b * (2 * ((∑ i ∈ s, a i) / ((m : ℝ) + 1)) - b) ≤ _
  have hm : 0 < (m : ℝ) + 1 := by positivity
  field_simp
  linarith

private theorem step_up {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K) (h : Cesaro a)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ q : ℝ, 1 < q ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 0 ≤ b → b ≤ t → (∀ i : ℕ, L ≤ i → i < n → b ≤ a i) → b * q ≤ a n := by
  let δ := (1 - t) / 8
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ ≤ 1 := by unfold δ; linarith
  obtain ⟨B, hB⟩ := interior_kernel hK hδ
  refine ⟨(1 - δ) * (2 * (1 - δ) - t), ?_, ?_⟩
  · unfold δ
    nlinarith [sq_nonneg (1 - t)]
  intro L
  let N := max B L
  have hm := (tendsto_order.mp (mid_lim h N)).1 (1 - δ) (by linarith)
  filter_upwards [hm, eventually_gt_atTop 0] with n hn hn'
  intro b hb hbt hmin
  cases n with
  | zero => omega
  | succ m =>
    calc
      b * ((1 - δ) * (2 * (1 - δ) - t)) = (1 - δ) * b * (2 * (1 - δ) - t) := by ring
      _ ≤ (1 - δ) * b * (2 * mid a N (m + 1) - b) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_nonneg.mpr hδ') hb)
      _ ≤ _ := lower_bound hc ha hK hrec hb hδ'
        (fun i j hi hj => hB i j ((le_max_left B L).trans hi) ((le_max_left B L).trans hj))
        (fun i hi => hmin i ((le_max_right B L).trans hi))

private theorem eventually_lower {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K) (h : Cesaro a)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : ∀ᶠ n : ℕ in atTop, t < a n := by
  obtain ⟨q, hq, hstep⟩ := step_up hc ha hK hrec h ht ht'
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hstep 0)
  obtain ⟨i, _, hi⟩ := exists_min_image (range (M + 1)) a ⟨0, mem_range.mpr (by omega)⟩
  let b := min t (a i)
  have hb : 0 < b := lt_min ht (ha i)
  have hl : ∀ n : ℕ, b ≤ a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < M
      · exact (min_le_right _ _).trans (hi n (mem_range.mpr (by omega)))
      have hs := hM n (by omega) b hb.le (min_le_left _ _) (fun j _ hj => ih j hj)
      exact le_trans (le_mul_of_one_le_right hb.le hq.le) hs
  have grow (k : ℕ) : ∀ᶠ n : ℕ in atTop, t < a n ∨ b * q ^ k ≤ a n := by
    induction k with
    | zero => exact Eventually.of_forall fun n => Or.inr (by simpa using hl n)
    | succ k ih =>
      obtain ⟨L, hL⟩ := eventually_atTop.mp ih
      filter_upwards [hstep L] with n hn
      have hq0 : 0 < q := by linarith
      by_cases hk : b * q ^ k ≤ t
      · right
        rw [pow_succ, ← mul_assoc]
        exact hn _ (by positivity) hk fun j hj _ => (hL j hj).elim (fun h => hk.trans h.le) id
      · left
        have hh := hn t ht.le le_rfl fun j hj _ =>
          (hL j hj).elim (fun h => h.le) ((le_of_not_ge hk).trans ·)
        exact lt_of_lt_of_le (by nlinarith : t < t * q) hh
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_gt_atTop (t / b))).exists
  have hkt : t < b * q ^ k := by simpa [mul_comm] using (div_lt_iff₀ hb).mp hk
  filter_upwards [grow k] with n hn
  exact hn.elim id (hkt.trans_le ·)

private theorem upper_bound {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K)
    {t M : ℝ} {N m : ℕ} (ht : 0 ≤ t) (hN : N ≤ m + 1)
    (hl : ∀ i : ℕ, N ≤ i → t < a i) (hmax : ∀ i : ℕ, i < m + 1 → a i ≤ M) :
    a (m + 1) ≤ t * ((∑ i ∈ range (m + 1), a i) / ((m : ℝ) + 1)) +
      M * ((∑ i ∈ range (m + 1), a i) / ((m : ℝ) + 1) - t +
        t * (N : ℝ) / ((m : ℝ) + 1)) := by
  let f := fun i : ℕ => if i ∈ range N then t else 0
  have hf : ∑ i ∈ range (m + 1), f i = (N : ℝ) * t := by
    simp only [f, sum_ite_mem, inter_eq_right.mpr (range_subset_range.mpr hN),
      sum_const, card_range, nsmul_eq_mul]
  have hr : ∑ i ∈ range (m + 1), a (m - i) = ∑ i ∈ range (m + 1), a i :=
    sum_range_reflect a (m + 1)
  have hs : (∑ i ∈ range (m + 1), K i (m - i) * a i * a (m - i)) ≤
      ∑ i ∈ range (m + 1), (t * a (m - i) + M * (a i - t + f i)) := by
    apply sum_le_sum
    intro i hi
    have hu := hmax (m - i) (by omega)
    have hp := ha (m - i)
    calc
      _ ≤ a i * a (m - i) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_pos (ha i) hp).le (hK _ _).2.1
      _ ≤ _ := by
        by_cases hiN : i < N
        · simp only [f, if_pos (mem_range.mpr hiN), sub_add_cancel]
          nlinarith [mul_nonneg (ha i).le (sub_nonneg.mpr hu), mul_nonneg ht hp.le]
        · simp only [f, if_neg (show i ∉ range N from fun h => hiN (mem_range.mp h)), add_zero]
          nlinarith [mul_nonneg (sub_nonneg.mpr (hl i (by omega)).le) (sub_nonneg.mpr hu)]
  rw [← hrec, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib,
    sum_sub_distrib, hf, hr, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have hm : 0 < (m : ℝ) + 1 := by positivity
  field_simp
  linarith

private theorem step_down {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K) (h : Cesaro a)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, 0 ≤ M → (∀ i : ℕ, i < n → a i ≤ M) →
      a n ≤ 1 + M * (3 * δ) := by
  let t := 1 - δ
  have ht : 0 < t := sub_pos.mpr hδ'
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lower hc ha hK hrec h ht (sub_lt_self _ hδ))
  have hdiv : Tendsto (fun n : ℕ => t * (N : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold Cesaro at h
  filter_upwards [(tendsto_order.mp hdiv).2 δ hδ,
    (tendsto_order.mp h).2 (1 + δ) (by linarith), eventually_ge_atTop N,
    eventually_gt_atTop 0] with n hdiv hsum hn hn0
  intro M hM hmax
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.cast_add, Nat.cast_one] at hdiv hsum
    refine (upper_bound ha hK hrec ht.le hn hN hmax).trans ?_
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left hsum.le ht.le).trans (by unfold t; nlinarith)
    · apply mul_le_mul_of_nonneg_left _ hM
      unfold t at *
      linarith

theorem upgrade (a : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, 0 < a i) (hK : Kernel K c) (hrec : Rec a K) (h : Cesaro a) :
    Tendsto a atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (step_down hc ha hK hrec h (by norm_num : (0 : ℝ) < 1/6) (by norm_num))
  obtain ⟨i, _, hi⟩ := exists_max_image (range (N + 1)) a ⟨0, mem_range.mpr (by omega)⟩
  let M := max 2 (a i)
  have hM : (2 : ℝ) ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hmax : ∀ n : ℕ, a n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · exact (hi n (mem_range.mpr (by omega))).trans (le_max_right _ _)
      exact (hN n (by omega) M hM0.le ih).trans (by linarith)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · exact Eventually.of_forall fun n => ht0.trans_lt (ha n)
    exact eventually_lower hc ha hK hrec h ht0 ht
  · intro t ht
    let δ := min (1 / 2 : ℝ) ((t - 1) / (6 * M))
    have hd : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr ht) (by positivity))
    have hd' : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hdM := (le_div_iff₀ (by positivity : 0 < 6 * M)).mp
      (show δ ≤ (t - 1) / (6 * M) from min_le_right _ _)
    filter_upwards [step_down hc ha hK hrec h hd hd'] with n hn
    exact (hn M hM0.le (fun j _ => hmax j)).trans_lt (by linarith)

end OMA.Ratio

namespace OMA.Ratio
namespace Pole

noncomputable section
variable {v : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ}

def P (v : ℕ → ℝ) (N : ℕ) (x : ℝ) := ∑ i ∈ range N, v i * x ^ i
def W (v : ℕ → ℝ) (x : ℝ) := ∑' i : ℕ, v i * x ^ i
def convSet (v : ℕ → ℝ) : Set ℝ :=
  { x | 0 ≤ x ∧ Summable (fun i => v i * x ^ i) }
def radius (v : ℕ → ℝ) := sSup (convSet v)

lemma vbound (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K)
    (n : ℕ) : v 0 * (c * v 0)^n ≤ v n ∧ v n ≤ v 0 * (v 0)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have v0 := hv 0
      have eq : ∀ u : ℝ, (m + 1 : ℝ) * (v 0 * (u * v 0)^(m+1)) =
          ∑ i ∈ range (m+1), u * (v 0 * (u * v 0)^i) * (v 0 * (u * v 0)^(m-i)) := by
        intro u
        calc
          _ = ∑ _i ∈ range (m+1), v 0 * (u * v 0)^(m+1) := by simp
          _ = _ := by
            refine sum_congr rfl ?_
            intro i hi
            have em : m + 1 = i + (m-i) + 1 := by have := mem_range.mp hi; omega
            conv_lhs => rw [em, pow_succ, pow_add]
            ring
      constructor
      · apply le_of_mul_le_mul_left _ (show (0:ℝ) < m + 1 by positivity)
        rw [eq c, hrec]
        refine sum_le_sum ?_
        intro i hi
        have h1 := ih i (mem_range.mp hi)
        have h2 := ih (m-i) (by omega)
        exact mul_le_mul (mul_le_mul (hK i _).1 h1.1 (by positivity) (hc.le.trans (hK i _).1))
          h2.1 (by positivity) (mul_nonneg (hc.le.trans (hK i _).1) (hv i).le)
      · apply le_of_mul_le_mul_left _ (show (0:ℝ) < m + 1 by positivity)
        have e1 := eq 1
        simp only [one_mul] at e1
        rw [e1, hrec]
        refine sum_le_sum ?_
        intro i hi
        have h1 := ih i (mem_range.mp hi)
        have h2 := ih (m-i) (by omega)
        exact mul_le_mul ((mul_le_of_le_one_left (hv i).le (hK i _).2.1).trans h1.2)
          h2.2 (hv _).le (by positivity)

lemma radius_ok (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K) :
    BddAbove (convSet v) ∧ 0 < radius v := by
  have v0 := hv 0
  have hb : BddAbove (convSet v) := by
    refine ⟨1 / (c * v 0), ?_⟩
    rintro x ⟨hx, hs⟩
    have hg : Summable (fun i : ℕ => (c * v 0 * x) ^ i) := by
      refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hs.div_const (v 0))
      intro i
      rw [le_div_iff₀ v0, mul_pow]
      have h := mul_le_mul_of_nonneg_right (vbound hc hv hK hrec i).1 (pow_nonneg hx i)
      linarith
    have h := summable_geometric_iff_norm_lt_one.mp hg
    rw [Real.norm_of_nonneg (by positivity)] at h
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨hb, ?_⟩
  let x := 1 / (2 * v 0)
  have hx : 0 < x := by unfold x; positivity
  have hh : v 0 * x < 1 := by
    unfold x
    field_simp
    norm_num
  apply lt_of_lt_of_le hx
  apply le_csSup hb
  refine ⟨hx.le, Summable.of_nonneg_of_le (fun i => mul_nonneg (hv i).le (pow_nonneg hx.le i))
    ?_ ((summable_geometric_of_lt_one (by positivity) hh).mul_left (v 0))⟩
  intro i
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (vbound hc hv hK hrec i).2 (pow_nonneg hx.le _)

lemma inRadius (hv : ∀ i, 0 < v i) {x : ℝ} (hx : 0 ≤ x) (hxR : x < radius v) :
    Summable (fun i => v i * x ^ i) := by
  have he : (convSet v).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro hh; simp [radius, hh, Real.sSup_empty, not_lt_of_ge hx] at hxR)
  obtain ⟨y, ⟨_, hy⟩, hxy⟩ := exists_lt_of_lt_csSup he hxR
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hv i).le (pow_nonneg hx i))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le i) (hv i).le) hy

lemma eval_mono (hv : ∀ i, 0 < v i) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {n m : ℕ} (hnm : n ≤ m) : P v n x ≤ P v m y := by
  refine le_trans (b := P v n y) ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono hnm) (fun i _ _ => mul_nonneg (hv i).le (pow_nonneg (hx.trans hxy) i)))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (hv i).le

lemma eval_pos (hv : ∀ i, 0 < v i) {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    0 < P v n x :=
  lt_of_lt_of_le (show 0 < P v 1 x by simpa [P] using hv 0)
    (eval_mono hv hx le_rfl hn)

lemma eval_le (hv : ∀ i, 0 < v i) {x : ℝ} (hx : 0 ≤ x) (hxR : x < radius v) (n : ℕ) :
    P v n x ≤ W v x :=
  (inRadius hv hx hxR).sum_le_tsum _ (fun i _ => mul_nonneg (hv i).le (pow_nonneg hx _))


def triangle (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun p => p.1 + p.2 < n

lemma mem_triangle {m i j : ℕ} : (i,j) ∈ triangle m ↔ i+j < m := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

def D (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ triangle n, K p.1 p.2 * ((v p.1 * x^p.1) * (v p.2 * x^p.2))

lemma deriv (hrec : Rec v K) (n : ℕ) (x : ℝ) :
    HasDerivAt (P v (n+1)) (D v K n x) x := by
  have hh : HasDerivAt (P v (n+1))
      (∑ i ∈ range (n+1), v i * ((i : ℝ) * x^(i-1))) x :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i x).const_mul (v i)
  convert hh using 1
  symm
  rw [sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
  calc
    _ = ∑ m ∈ range n, ∑ i ∈ range (m+1),
        K i (m-i) * ((v i * x^i) * (v (m-i) * x^(m-i))) := by
      refine sum_congr rfl ?_
      intro m hm
      rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, ← mul_assoc,
        mul_comm (v _), hrec m, sum_mul]
      refine sum_congr rfl ?_
      intro i hi
      have e : x ^ m = x ^ i * x ^ (m-i) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
      rw [e]
      ring
    _ = _ := by
      rw [sum_sigma' (σ := fun _ => ℕ)]
      refine sum_bij' (fun p _ => (p.2, p.1 - p.2)) (fun p _ => ⟨p.1 + p.2,p.1⟩)
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨m,i⟩ hi
        simp only [mem_sigma, mem_range] at hi
        rw [mem_triangle]
        dsimp
        omega
      · rintro ⟨i,j⟩ hi
        rw [mem_triangle] at hi
        simp only [mem_sigma, mem_range]
        omega
      · rintro ⟨m,i⟩ hi
        simp only [mem_sigma, mem_range] at hi
        dsimp
        rw [Nat.add_sub_of_le (by omega)]
      · rintro ⟨i,j⟩ _
        simp

lemma deriv_upper (hv : ∀ i, 0 < v i) (hK : Kernel K c)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : D v K n x ≤ P v (n+1) x ^ 2 := by
  have hn : triangle n ⊆ range (n+1) ×ˢ range (n+1) := by
    rintro ⟨i,j⟩ hp
    rw [mem_triangle] at hp
    simp only [mem_product, mem_range]
    omega
  unfold D P
  rw [sq, sum_mul_sum, ← sum_product' ]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hn ?_)
  · refine sum_le_sum fun p _ => mul_le_of_le_one_left ?_ (hK _ _).2.1
    have hp := hv p.1
    have hq := hv p.2
    positivity
  · intro p _ _
    have hp := hv p.1
    have hq := hv p.2
    positivity


lemma deriv_lower (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c)
    {a : ℝ} {B n : ℕ} (hB : ∀ i j : ℕ, B ≤ i → B ≤ j → a ≤ K i j)
    (hBn : B ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    a * (P v n x - P v B x)^2 ≤ D v K (2*n) x := by
  have hn : Ico B n ×ˢ Ico B n ⊆ triangle (2*n) := by
    rintro ⟨i,j⟩ hp
    simp only [mem_product, mem_Ico] at hp
    rw [mem_triangle]
    omega
  have eq : P v n x - P v B x = ∑ i ∈ Ico B n, v i * x^i := by
    exact sub_eq_of_eq_add' (sum_range_add_sum_Ico _ hBn).symm
  unfold D
  rw [eq, sq, sum_mul_sum, ← sum_product', mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hn ?_)
  · refine sum_le_sum ?_
    rintro ⟨i,j⟩ hp
    simp only [mem_product, mem_Ico] at hp
    have hi := hv i
    have hj := hv j
    exact mul_le_mul_of_nonneg_right (hB i j hp.1.1 hp.2.1) (by dsimp; positivity)
  · intro p _ _
    have hp := hv p.1
    have hq := hv p.2
    have hk := hc.trans_le (hK p.1 p.2).1
    positivity

lemma recip_mvt (hv : ∀ i, 0 < v i) (hrec : Rec v K) (n : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : ∃ z ∈ Set.Ioo x y,
      -D v K n z / P v (n+1) z ^ 2 =
        ((P v (n+1) y)⁻¹ - (P v (n+1) x)⁻¹) / (y-x) := by
  have hd : ∀ z : ℝ, 0 ≤ z → HasDerivAt (fun u => (P v (n+1) u)⁻¹)
      (-D v K n z / P v (n+1) z ^ 2) z := by
    intro z hz
    exact (deriv hrec n z).inv (eval_pos hv hz (Nat.succ_pos n)).ne'
  exact exists_hasDerivAt_eq_slope (fun u => (P v (n+1) u)⁻¹)
    (fun z => -D v K n z / P v (n+1) z ^ 2) hxy
    (fun z hz => (hd z (hx.trans hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hx.trans hz.1.le))

lemma lower_at_radius (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K)
    (hb : BddAbove (convSet v)) {x : ℝ} (hx : 0 ≤ x) (hxR : x < radius v) :
    1 ≤ (radius v - x) * W v x := by
  have hW := (eval_pos hv hx (Nat.succ_pos 0)).trans_le (eval_le hv hx hxR _)
  by_contra! bad
  have hbold : radius v < x + (W v x)⁻¹ := by
    rw [add_comm, ← sub_lt_iff_lt_add, ← one_div, lt_div_iff₀ hW]
    exact bad
  obtain ⟨y,hRy,hy⟩ := exists_between hbold
  have hxy := hxR.trans hRy
  have hpos : 0 < (W v x)⁻¹ - (y-x) := by linarith
  have hsy : y ∈ convSet v := by
    have hy0 := hx.trans hxy.le
    refine ⟨hy0, summable_of_sum_range_le (c := ((W v x)⁻¹ - (y-x))⁻¹)
      (fun i => mul_nonneg (hv i).le (pow_nonneg hy0 i)) ?_⟩
    rintro (_|n)
    · simp only [range_zero, sum_empty]
      positivity
    change P v (n+1) y ≤ _
    obtain ⟨z, hz, hmv⟩ := recip_mvt hv hrec n hx hxy
    have hp := eval_pos hv (hx.trans hz.1.le) (Nat.succ_pos n)
    have h1 : (-1 : ℝ) ≤ -D v K n z / P v (n+1) z ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [deriv_upper hv hK n (hx.trans hz.1.le)])
    rw [hmv, le_div_iff₀ (by linarith : 0 < y-x)] at h1
    have h2 := one_div_le_one_div_of_le (eval_pos hv hx (Nat.succ_pos n)) (eval_le hv hx hxR _)
    rw [one_div, one_div] at h2
    exact (le_inv_comm₀ (eval_pos hv hy0 (Nat.succ_pos n)) hpos).mpr (by linarith)
  exact hRy.not_ge (le_csSup hb hsy)


lemma Kfloor (hK : Kernel K c) {a : ℝ} (ha : a < 1) :
    ∃ B : ℕ, ∀ i j : ℕ, B ≤ i → B ≤ j → a ≤ K i j := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4/(1-a))
  have hg : ∀ i : ℕ, B ≤ i → 2 / ((i:ℝ)+1) ≤ (1-a)/2 := by
    intro i hi
    have h : (B:ℝ) ≤ i := by exact_mod_cast hi
    have h' := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hB
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha.le)]
  refine ⟨B, fun i j hi hj => ?_⟩
  linarith [(hK i j).2.2, hg i hi, hg j hj]

lemma diff_le (hv : ∀ i, 0 < v i) {z y : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyR : y < radius v) (n : ℕ) :
    P v (2*n+1) z - P v n z ≤ W v y - P v n y := by
  apply le_trans _ (sub_le_sub_right (eval_le hv (hz.trans hzy) hyR (2*n+1)) _ : 
    P v (2*n+1) y - P v n y ≤ W v y - P v n y)
  have aux (u : ℝ) : P v (2*n+1) u - P v n u =
      ∑ i ∈ Ico n (2*n+1), v i * u^i :=
    sub_eq_of_eq_add' (sum_range_add_sum_Ico _ (by omega : n ≤ 2*n+1)).symm
  rw [aux, aux]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzy i) (hv i).le

lemma upper_aux (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyR : y < radius v)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {B n : ℕ}
    (hB : ∀ i j : ℕ, B ≤ i → B ≤ j → a ≤ K i j) (hBn : B ≤ n)
    (hnear : 1 + P v B (radius v) ≤ (1-a) * P v (2*n+1) x)
    (htail : W v y - P v n y ≤ 1) :
    a^3 * (y-x) * P v (2*n+1) x ≤ 1 := by
  obtain ⟨z,hz,hmv⟩ := recip_mvt hv hrec (2*n) hx hxy
  have hz0 := hx.trans hz.1.le
  have hp := eval_pos hv hz0 (Nat.succ_pos (2*n))
  have e1 : a * P v (2*n+1) z ≤ P v n z - P v B z := by
    have h1 := (diff_le hv hz0 hz.2.le hyR n).trans htail
    have h2 := eval_mono hv hz0 (hz.2.trans hyR).le (le_refl B)
    have h3 := mul_le_mul_of_nonneg_left
      (eval_mono hv hx hz.1.le (le_refl (2*n+1))) (sub_nonneg.mpr ha1.le)
    linarith
  have e2 : a^3 * P v (2*n+1) z ^ 2 ≤ D v K (2*n) z := by
    rw [show a^3 * P v (2*n+1) z ^ 2 = a * (a * P v (2*n+1) z)^2 by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e1 2) ha.le).trans
      (deriv_lower hc hv hK hB hBn hz0)
  have h3 : -D v K (2*n) z / P v (2*n+1) z ^ 2 ≤ -(a^3) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [hmv, div_le_iff₀ (by linarith : 0 < y-x)] at h3
  have h4 := inv_pos.mpr (eval_pos hv (hx.trans hxy.le) (Nat.succ_pos (2*n)))
  have h5 : a^3 * (y-x) ≤ (P v (2*n+1) x)⁻¹ := by linarith
  rw [← one_div, le_div_iff₀ (eval_pos hv hx (Nat.succ_pos (2*n)))] at h5
  exact h5


lemma upper_at_radius (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K)
    {x : ℝ} (hx : 0 ≤ x) (hxR : x < radius v)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {B : ℕ}
    (hB : ∀ i j : ℕ, B ≤ i → B ≤ j → a ≤ K i j)
    (hnear : 1 + P v B (radius v) < (1-a) * W v x) :
    a^3 * (radius v-x) * W v x ≤ 1 := by
  have tid : Tendsto (fun y : ℝ => y) (𝓝[<] radius v) (𝓝 (radius v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto (((tid.sub_const x).const_mul (a^3)).mul_const (W v x)) ?_
  filter_upwards [tid.eventually (lt_mem_nhds hxR),
    (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[<] radius v, y ∈ Set.Iio (radius v))] with y hxy hyR
  have hxlim : Tendsto (fun n : ℕ => P v (2*n+1) x) atTop (𝓝 (W v x)) :=
    (inRadius hv hx hxR).tendsto_sum_tsum_nat.comp
      (tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2*n+1) (fun n => by dsimp; omega) tendsto_id)
  have hylim : Tendsto (fun n : ℕ => P v n y) atTop (𝓝 (W v y)) :=
    (inRadius hv (hx.trans hxy.le) hyR).tendsto_sum_tsum_nat
  refine le_of_tendsto (hxlim.const_mul (a^3 * (y-x))) ?_
  filter_upwards [eventually_ge_atTop B,
    (hxlim.const_mul (1-a)).eventually_const_le hnear,
    hylim.eventually_const_le (show W v y - 1 < W v y by linarith)] with n hn ha' hy'
  exact upper_aux hc hv hK hrec hx hxy hyR ha ha1 hB hn ha' (by linarith)

lemma limit (hc : 0 < c) (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K)
    (hb : BddAbove (convSet v)) (hR : 0 < radius v) :
    Tendsto (fun x : ℝ => (radius v - x) * W v x) (𝓝[<] radius v) (𝓝 1) := by
  have tid : Tendsto (fun x : ℝ => x) (𝓝[<] radius v) (𝓝 (radius v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := tid.eventually (lt_mem_nhds hR)
  have hl : ∀ᶠ x in 𝓝[<] radius v, x < radius v := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb1
    filter_upwards [hp, hl] with x hx hxR
    exact hb1.trans_le (lower_at_radius hv hK hrec hb hx.le hxR)
  · intro b hb1
    obtain ⟨a, ha, ha1, hab⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 < a^3*b := by
      have te : Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hg := ((te.pow 3).mul_const b).eventually
        (lt_mem_nhds (show (1:ℝ) < 1^3*b by simpa using hb1))
      exact ((te.eventually (lt_mem_nhds zero_lt_one)).and
        ((show ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 from self_mem_nhdsWithin).and hg)).exists
    obtain ⟨B, hB⟩ := Kfloor hK ha1
    have he := ((tid.const_sub (radius v)).mul_const (1 + P v B (radius v))).eventually
      (eventually_lt_nhds (show (radius v - radius v) * (1 + P v B (radius v)) < 1-a by
        simpa using sub_pos.mpr ha1))
    filter_upwards [hp, hl, he] with x hx hxR hh
    have h1 := lower_at_radius hv hK hrec hb hx.le hxR
    have hnear : 1 + P v B (radius v) < (1-a) * W v x := by
      apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hxR.le)
      calc
        _ < 1-a := hh
        _ ≤ (1-a) * ((radius v-x) * W v x) :=
          le_mul_of_one_le_right (sub_nonneg.mpr ha1.le) h1
        _ = _ := by ring
    have hu := upper_at_radius hc hv hK hrec hx.le hxR ha ha1 hB hnear
    rw [mul_assoc] at hu
    exact lt_of_mul_lt_mul_left (hu.trans_lt hab) (by positivity : 0 ≤ a^3)


end
end Pole

open Pole in
/-- The dominant singularity is a simple pole along the positive real axis.
Comparison of the reciprocals of finite Taylor polynomials suffices. -/
theorem pole (v : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hv : ∀ i, 0 < v i) (hK : Kernel K c) (hrec : Rec v K) :
    ∃ R : ℝ, 0 < R ∧ Abel (fun i => v i * R ^ (i + 1)) := by
  obtain ⟨hb, hR⟩ := radius_ok hc hv hK hrec
  let R := radius v
  have e (x : ℝ) : (fun i : ℕ => v i * R ^ (i+1) * x^i) =
      fun i => R * (v i * (R*x)^i) := by
    funext i
    rw [pow_succ, mul_pow]
    ring
  have lt (x : ℝ) (hx : x < 1) : R*x < R := mul_lt_of_lt_one_right hR hx
  refine ⟨R, hR, ?_, ?_⟩
  · intro x hx hx1
    rw [e]
    exact (inRadius hv (mul_nonneg hR.le hx.le) (lt x hx1)).mul_left R
  · have h : Tendsto (fun x : ℝ => R*x) (𝓝[<] 1) (𝓝[<] R) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hh : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using hh.const_mul R
      · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1)] with x hx
        exact lt x hx
    refine ((Pole.limit hc hv hK hrec hb hR).comp h).congr' (Eventually.of_forall ?_)
    intro x
    change (R - R*x) * W v (R*x) = (1-x) * ∑' i, v i * R^(i+1) * x^i
    rw [e x, tsum_mul_left]
    change (R - R*x) * W v (R*x) = (1-x) * (R * W v (R*x))
    ring

end OMA.Ratio

namespace OMA.Ratio

private theorem positive_coeffs {v : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : 0 < v 0) (hK : Kernel K c) (hrec : Rec v K) :
    ∀ i, 0 < v i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hv
    | succ m =>
      have hs : 0 < ((m : ℝ) + 1) * v (m + 1) := by
        rw [hrec]
        apply sum_pos _ ⟨0, mem_range.mpr (by omega)⟩
        intro i hi
        exact mul_pos (mul_pos (hc.trans_le (hK _ _).1) (ih i (mem_range.mp hi)))
          (ih (m - i) (by omega))
      exact pos_of_mul_pos_right hs (by positivity)

private theorem scale_rec {v : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hrec : Rec v K) (R : ℝ) :
    Rec (fun i => v i * R ^ (i + 1)) K := by
  intro m
  rw [← mul_assoc, hrec, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i < m + 1 := mem_range.mp hi
  have hp : R ^ (m + 1 + 1) = R ^ (i + 1) * R ^ (m - i + 1) := by
    rw [← pow_add, show i + 1 + (m - i + 1) = m + 1 + 1 by omega]
  rw [hp]
  ring

end OMA.Ratio

open OMA.Ratio in
theorem OMA.solution : OMA.R_oeis_a398540_R1.H2 := by
  intro v K c hc hv hK hrec
  have hv' := positive_coeffs hc hv hK hrec
  obtain ⟨R, hR, hAbel⟩ := pole v K c hc hv' hK hrec
  let a := fun i : ℕ => v i * R ^ (i + 1)
  have ha : ∀ i, 0 < a i := fun i => mul_pos (hv' i) (pow_pos hR _)
  have hlim := upgrade a K c hc ha hK (scale_rec hrec R) (transfer a ha hAbel)
  refine ⟨R⁻¹, inv_pos.mpr hR, ?_⟩
  simpa only [inv_pow, div_inv_eq_mul, a] using hlim
