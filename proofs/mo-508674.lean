import OMAStatements.S_mo_508674

/-!
For 1 < p < 2, equi-integrability forces the average pth power of finite sign sums
to be sublinear in the number of terms. The implication also follows from Johnson
and Schechtman, Multiplication operators on L(L_p) and ell_p-strictly singular
operators, Section 3, Lemma 1 (JEMS, 2008).
-/

namespace OMA.MO508674

open scoped BigOperators

/-- Uniform average over the vertices of the n-dimensional sign cube. -/
noncomputable def cubeMean : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n+1, F => (cubeMean n (fun s => F (Fin.cons 1 s)) +
      cubeMean n (fun s => F (Fin.cons (-1) s))) / 2

theorem cubeMean_sq_rpow {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n : ℕ) (f : Fin n → ℝ) (z : ℝ) :
    cubeMean n (fun s => ((z + ∑ i, s i * f i)^2) ^ q)
      ≤ (z^2 + ∑ i, (f i)^2) ^ q := by
  induction n generalizing z with
  | zero => simp [cubeMean]
  | succ n ih =>
    let f' := fun i : Fin n => f i.succ
    let b := ∑ i, (f' i)^2
    have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hplus := ih f' (z + f 0)
    have hminus := ih f' (z - f 0)
    have hcond := (Real.concaveOn_rpow hq hq').2
      (show 0 ≤ (z + f 0)^2 + b from add_nonneg (sq_nonneg _) hb)
      (show 0 ≤ (z - f 0)^2 + b from add_nonneg (sq_nonneg _) hb)
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hcond
    have hmid : (1/2:ℝ)*((z + f 0)^2 + b) + (1/2:ℝ)*((z - f 0)^2 + b)
        = z^2 + ((f 0)^2 + b) := by ring
    rw [hmid] at hcond
    simp only [cubeMean, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      one_mul, neg_one_mul]
    simp_rw [show ∀ t : ℝ, z + (f 0 + t) = (z + f 0) + t by intro; ring,
      show ∀ t : ℝ, z + (-f 0 + t) = (z - f 0) + t by intro; ring]
    change (_ + _) / 2 ≤ (z^2 + ((f 0)^2 + b))^q
    change _ ≤ ((z + f 0)^2 + b)^q at hplus
    change _ ≤ ((z - f 0)^2 + b)^q at hminus
    linarith


theorem abs_rpow_eq_sq_rpow (x p : ℝ) : |x| ^ p = (x^2) ^ (p/2) := by
  calc
    |x| ^ p = |x| ^ ((2 : ℝ) * (p/2)) := by congr 1; ring
    _ = (|x| ^ (2 : ℝ)) ^ (p/2) := Real.rpow_mul (abs_nonneg _) _ _
    _ = _ := by rw [Real.rpow_two, sq_abs]

theorem squareTruncation {q M : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (_hM : 0 ≤ M)
    (n : ℕ) (f : Fin n → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    (b + ∑ i, (f i)^2)^q ≤ (b + (n:ℝ)*M^2)^q +
      ∑ i, (if M ≤ |f i| then ((f i)^2)^q else 0) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    let f' := fun i : Fin n => f i.succ
    let S := ∑ i, (f' i)^2
    let U := ∑ i, if M ≤ |f' i| then ((f' i)^2)^q else 0
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hn : 0 ≤ (n:ℝ)*M^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    simp only [Fin.sum_univ_succ, Nat.cast_succ]
    change (b + ((f 0)^2 + S))^q ≤ (b + ((n:ℝ)+1)*M^2)^q +
      ((if M ≤ |f 0| then ((f 0)^2)^q else 0) + U)
    by_cases h0 : M ≤ |f 0|
    · rw [if_pos h0]
      have ht := Real.rpow_add_le_add_rpow (add_nonneg hb hS) (sq_nonneg (f 0)) hq hq'
      have hi := ih f' b hb
      change (b + S)^q ≤ (b + (n:ℝ)*M^2)^q + U at hi
      have hm : (b + (n:ℝ)*M^2)^q ≤ (b + ((n:ℝ)+1)*M^2)^q :=
        Real.rpow_le_rpow (add_nonneg hb hn) (by nlinarith [sq_nonneg M]) hq
      rw [show b + ((f 0)^2 + S) = (b + S) + (f 0)^2 by ring]
      linarith
    · rw [if_neg h0, zero_add]
      have hsq := sq_le_sq' (abs_le.mp ((lt_of_not_ge h0).le)).1 (abs_le.mp ((lt_of_not_ge h0).le)).2
      have hi := ih f' (b + (f 0)^2) (add_nonneg hb (sq_nonneg _))
      change (b + (f 0)^2 + S)^q ≤ (b + (f 0)^2 + (n:ℝ)*M^2)^q + U at hi
      rw [← add_assoc]
      refine hi.trans (add_le_add_left ?_ U)
      apply Real.rpow_le_rpow (add_nonneg (add_nonneg hb (sq_nonneg _)) hn) _ hq
      nlinarith

theorem cubeMean_abs_truncation {p M : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (hM : 0 ≤ M)
    (n : ℕ) (f : Fin n → ℝ) :
    cubeMean n (fun s => |∑ i, s i * f i|^p) ≤
      ((n:ℝ)*M^2)^(p/2) + ∑ i, (if M ≤ |f i| then |f i|^p else 0) := by
  have hq : 0 ≤ p/2 := by linarith
  have hq' : p/2 ≤ 1 := by linarith
  have h := (cubeMean_sq_rpow hq hq' n f 0).trans (squareTruncation hq hq' hM n f _ (by norm_num))
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, abs_rpow_eq_sq_rpow] using h

theorem cubeMean_lower (n : ℕ) (F : (Fin n → ℝ) → ℝ) (K : ℝ)
    (h : ∀ s : Fin n → ℝ, (∀ i, |s i| = 1) → K ≤ F s) : K ≤ cubeMean n F := by
  induction n with
  | zero => exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    have hl := ih (fun s => F (Fin.cons 1 s)) (fun s hs => h _ (Fin.cases (by simp) (by simpa using hs)))
    have hr := ih (fun s => F (Fin.cons (-1) s)) (fun s hs => h _ (Fin.cases (by simp) (by simpa using hs)))
    change K ≤ (_ + _) / 2
    linarith

section

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

private theorem absPowIntegral (hp : 0 < p) (g : X → ℝ)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, |g x| ^ p ∂μ := by
  have hI : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [hg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

private theorem lpNormPowIntegral (hp : 0 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖f‖ ^ p = ∫ x, |f x| ^ p ∂μ := by
  exact absPowIntegral hp f (Lp.memLp f)

private theorem signedSumAE {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, a i • f i) x = ∑ i ∈ s, a i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p) μ] with x hx
    exact hx
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • f i) (∑ j ∈ s, a j • f j),
      Lp.coeFn_smul (a i) (f i), ih] with x ha hb hc
    exact ha.trans (congrArg₂ (· + ·) hb hc)

private theorem signedSumIntegral {ι : Type*} (hp : 0 < p) (s : Finset ι) (a : ι → ℝ)
    (f : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    ‖∑ i ∈ s, a i • f i‖ ^ p = ∫ x, |∑ i ∈ s, a i * f i x| ^ p ∂μ := by
  rw [lpNormPowIntegral hp]
  apply integral_congr_ae
  filter_upwards [signedSumAE s a f] with x hx
  rw [hx]

private theorem signedSumIntegrable {ι : Type*} (hp : 0 < p) (s : Finset ι) (a : ι → ℝ)
    (f : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun x => |∑ i ∈ s, a i * f i x| ^ p) μ := by
  have h := (Lp.memLp (∑ i ∈ s, a i • f i)).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] at h
  apply h.congr
  filter_upwards [signedSumAE s a f] with x hx
  rw [hx]
end


open MeasureTheory

theorem mo508674_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (C : Set (Lp ℝ (ENNReal.ofReal p) μ)) (f : ℕ → Lp ℝ (ENNReal.ofReal p) μ)
    (hb : Bornology.IsBounded C) (hf : ∀ i, f i ∈ C)
    (hu : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ A : Set α, MeasurableSet A →
      μ A < ENNReal.ofReal d → ∀ g ∈ C,
        eLpNorm (A.indicator (g : α → ℝ)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal e)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, (∫ x, if M ≤ |(f i) x| then |(f i) x| ^ p else 0 ∂μ) ≤ ε ^ p := by
  classical
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hUI : UniformIntegrable (fun i => (f i : α → ℝ)) (ENNReal.ofReal p) μ := by
    refine ⟨fun i => Lp.aestronglyMeasurable (f i), ?_, ?_⟩
    · intro e he
      obtain ⟨d, hd, hdA⟩ := hu e he
      refine ⟨d/2, half_pos hd, fun i A hA hμA => hdA A hA ?_ (f i) (hf i)⟩
      exact hμA.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd))
    · obtain ⟨B, hB, hBC⟩ := hb.exists_pos_norm_le
      refine ⟨⟨B, hB.le⟩, fun i => ?_⟩
      calc
        eLpNorm (f i : α → ℝ) (ENNReal.ofReal p) μ = ENNReal.ofReal ‖f i‖ := by
          rw [ofReal_norm, Lp.enorm_def]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hBC _ (hf i))
        _ = _ := ENNReal.ofReal_eq_coe_nnreal hB.le
  obtain ⟨M, hM⟩ := UniformIntegrable.spec hp₀ ENNReal.ofReal_ne_top hUI hε
  refine ⟨M, M.2, fun i => ?_⟩
  let A : Set α := {x | M ≤ ‖(f i) x‖₊}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (f i)).measurable.nnnorm
  have hLp := (Lp.memLp (f i)).indicator hA
  have hi := hM i
  change eLpNorm (A.indicator (f i : α → ℝ)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ε at hi
  rw [hLp.eLpNorm_eq_integral_rpow_norm hp₀ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_le_ofReal_iff hε.le] at hi
  have nonnegInt : 0 ≤ ∫ x, ‖A.indicator (f i : α → ℝ) x‖ ^ p ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg nonnegInt _) hi hp.le
  rw [← Real.rpow_mul nonnegInt, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : M ≤ ‖(f i) x‖₊
  · have hx' : (M : ℝ) ≤ |(f i) x| := hx
    have hax : x ∈ A := hx
    simp only [if_pos hx', Set.indicator_of_mem hax, Real.norm_eq_abs]
  · have hx' : ¬(M : ℝ) ≤ |(f i) x| := hx
    have hax : x ∉ A := hx
    simp only [if_neg hx', Set.indicator_of_notMem hax, norm_zero, Real.zero_rpow hp.ne']

open MeasureTheory Filter

theorem cubeMean_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (n : ℕ) (F : (Fin n → ℝ) → X → ℝ) (hF : ∀ s, Integrable (F s) μ) :
    Integrable (fun x => cubeMean n fun s => F s x) μ ∧
      (∫ x, cubeMean n (fun s => F s x) ∂μ) = cubeMean n (fun s => ∫ x, F s x ∂μ) := by
  induction n with
  | zero => exact ⟨hF _, rfl⟩
  | succ n ih =>
    obtain ⟨hL, eL⟩ := ih (fun s => F (Fin.cons 1 s)) (fun _ => hF _)
    obtain ⟨hR, eR⟩ := ih (fun s => F (Fin.cons (-1) s)) (fun _ => hF _)
    refine ⟨(hL.add hR).div_const 2, ?_⟩
    simp only [cubeMean, integral_div, integral_add hL hR, eL, eR]

theorem sublinear_impossible {q a b K : ℝ} (hq : q < 1) (hab : b < a)
    (h : ∀ n : ℕ, a*(n:ℝ) ≤ K*(n:ℝ)^q + (n:ℝ)*b) : False := by
  have gap : 0 < a-b := sub_pos.mpr hab
  have hl := (tendsto_rpow_atTop (sub_pos.mpr hq)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (hl.eventually_gt_atTop (K/(a-b)))).exists
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg : K < (n:ℝ)^(1-q)*(a-b) := (div_lt_iff₀ gap).mp hn'
  have hh := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hpos q)
  have he : (n:ℝ)^(1-q) * (n:ℝ)^q = n := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have he' : (n:ℝ)^(1-q)*(a-b)*(n:ℝ)^q = (n:ℝ)*(a-b) := by
    rw [mul_right_comm, he]
  rw [he'] at hh
  linarith [h n]

private theorem no_signed_lower_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p) (hp' : p < 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : ℕ → Lp ℝ (ENNReal.ofReal p) μ)
    (c : ℝ) (hc : 0 < c)
    (hlo : ∀ (n : ℕ) (a : ℕ → ℝ), c*(∑ i ∈ Finset.range n, |a i|^p)^(1/p) ≤
       ‖∑ i ∈ Finset.range n, a i • f i‖)
    (M : ℝ) (hM : 0 ≤ M)
    (htail : ∀ i, (∫ x, if M ≤ |f i x| then |f i x|^p else 0 ∂μ) ≤ (c/2)^p) : False := by
  classical
  let T := fun (i : ℕ) (x : X) => if M ≤ |f i x| then |f i x|^p else 0
  have hT (i : ℕ) : Integrable (T i) μ := by
    let A : Set X := {x | M ≤ |f i x|}
    have hA : MeasurableSet A :=
      by simpa only [Real.norm_eq_abs] using (measurableSet_le (measurable_const (a := M)) (Lp.stronglyMeasurable (f i)).measurable.norm)
    have hi := ((Lp.memLp (f i)).indicator hA).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] at hi
    apply hi.congr
    filter_upwards with x
    by_cases h : M ≤ |f i x|
    · have hh : x ∈ A := h
      simp [T, h, Set.indicator_of_mem hh]
    · have hh : x ∉ A := h
      simp [T, h, Set.indicator_of_notMem hh, Real.zero_rpow hp.ne']
  apply sublinear_impossible (q := p/2) (a := c^p) (b := (c/2)^p)
    (K := μ.real Set.univ*(M^2)^(p/2)) (by linarith)
    (Real.rpow_lt_rpow (by linarith) (by linarith) hp)
  intro n
  let F := fun (s : Fin n → ℝ) (x : X) => |∑ i, s i * f i.val x|^p
  have hF (s) : Integrable (F s) μ := signedSumIntegrable hp Finset.univ s (fun i : Fin n => f i.val)
  obtain ⟨hI, hEq⟩ := cubeMean_integral n F hF
  have low : c^p*(n:ℝ) ≤ cubeMean n (fun s => ∫ x, F s x ∂μ) := by
    apply cubeMean_lower
    intro s hs
    let a := fun j : ℕ => if hj : j < n then s ⟨j, hj⟩ else 0
    have eq (i : Fin n) : a i.val = s i := by simp [a]
    have lower := hlo n a
    rw [← Fin.sum_univ_eq_sum_range (fun j => |a j|^p),
        ← Fin.sum_univ_eq_sum_range (fun j => a j • f j)] at lower
    simp only [eq, hs, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at lower
    have t := Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) lower hp.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ hp.ne',
      Real.rpow_one, signedSumIntegral hp Finset.univ s (fun i : Fin n => f i.val)] at t
    exact t
  have ht : Integrable (fun x => ∑ i : Fin n, T i.val x) μ :=
    integrable_finsetSum _ (fun i _ => hT i.val)
  let K := ((n:ℝ)*M^2)^(p/2)
  have hupper := integral_mono hI ((integrable_const K).add ht) fun x =>
    cubeMean_abs_truncation hp hp'.le hM n (fun i => f i.val x)
  rw [hEq] at hupper
  change _ ≤ ∫ x, K + (∑ i : Fin n, T i.val x) ∂μ at hupper
  rw [integral_add (integrable_const K) ht, integral_const,
      integral_finsetSum _ (fun i _ => hT i.val), smul_eq_mul] at hupper
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => htail i.val)
  change (∑ i : Fin n, ∫ x, T i.val x ∂μ) ≤ _ at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have upper := low.trans (hupper.trans (add_le_add_right hsum _))
  dsimp [K] at upper
  rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg M)] at upper
  linarith

end OMA.MO508674

open MeasureTheory OMA.S_mo_508674 OMA.MO508674

theorem OMA.solution : type_of% @OMA.S_mo_508674.main := by
  intro p hp h2 hinst C hb _ hu hseq
  obtain ⟨f, hf, c, hc, he⟩ := hseq
  have hp₀ : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨M, hM, ht⟩ := mo508674_tail hp₀ C f hb hf hu (c/2) (half_pos hc)
  exact no_signed_lower_bound hp₀ h2 f c hc (fun n a => (he n a).1) M hM ht
