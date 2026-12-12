import OMAReductions.R_oeis_a399309_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A399309
-- The polynomial coordinate bound (Pair, row, col and poly_bd)
-- is from our A399952 work in #266529. The mesh interpolation
-- theorem and its application to log norms are new here.
-- https://github.com/lefttosolve2/open-math-agents/pull/266529

open Filter Topology

namespace PrimeTransfer

theorem spread (L : ℕ → ℝ) (m : ℕ → ℕ) (c D : ℝ)
    (inc : StrictMono m) (mesh : Tendsto (fun k : ℕ => (m (k+1):ℝ) / m k) atTop (𝓝 1))
    (pos : 0 ≤ D) (rate : Tendsto (fun k : ℕ => L (m k) / m k) atTop (𝓝 c))
    (step : ∀ n, |L (n+1) - L n| ≤ D) :
    Tendsto (fun n : ℕ => L n / n) atTop (𝓝 c) := by
  have jump (i n : ℕ) (hin : i ≤ n) : |L n - L i| ≤ D * ((n:ℝ)-i) := by
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have x := abs_sub_le (L (n+1)) (L n) (L i)
      push_cast
      linarith [step n, ih]
  have near : Tendsto (fun k : ℕ => |L (m k) / m k - c| +
      (D+|c|)*((m (k+1):ℝ)/m k - 1)) atTop (𝓝 0) := by
    simpa using ((rate.sub_const c).abs.add ((mesh.sub_const 1).const_mul (D+|c|)))
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1 (near.eventually (gt_mem_nhds he))
  refine ⟨m (K+1),fun n hn => ?_⟩
  let k := Nat.findGreatest (fun i => m i ≤ n) n
  have mk : m k ≤ n := Nat.findGreatest_spec (P := fun i => m i ≤ n)
    (le_trans (inc.id_le _) hn) hn
  have lower : K+1 ≤ k := Nat.le_findGreatest (le_trans (inc.id_le _) hn) hn
  have upper : n < m (k+1) := by
    by_contra! e
    have z : k+1 ≤ k := Nat.le_findGreatest (le_trans (inc.id_le _) e) e
    omega
  have hi : (0:ℝ) < m k := by exact_mod_cast (lt_of_lt_of_le (show 0 < k by omega) (inc.id_le k))
  have hmn : (m k:ℝ) ≤ n := by exact_mod_cast mk
  have hnm : (n:ℝ) ≤ m (k+1) := by exact_mod_cast upper.le
  have hs := hK k (by omega)
  rw [Real.dist_eq]
  have eq (x y : ℝ) (p : 0 < y) : |x/y-c| = |x-c*y|/y := by
    rw [div_sub' p.ne',mul_comm y c, abs_div, abs_of_pos p]
  rw [eq _ _ (hi.trans_le hmn)]
  change |L (m k) / (m k:ℝ) - c| + (D+|c|)*((m (k+1):ℝ)/m k - 1) < ε at hs
  rw [eq _ _ hi,div_sub_one hi.ne',← mul_div_assoc,← add_div] at hs
  have tri : |L n-c*n| ≤ |L (m k)-c*m k| + (D+|c|)*((m (k+1):ℝ)-m k) := by
    calc
      _ = |(L (m k)-c*m k) + ((L n-L (m k))-c*((n:ℝ)-m k))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        have p := abs_sub (L n-L (m k)) (c*((n:ℝ)-m k))
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hmn)] at p
        have hp : 0 ≤ D + |c| := by positivity
        nlinarith [jump _ _ mk,mul_le_mul_of_nonneg_left hnm hp]
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right tri (hi.trans_le hmn).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans tri) hi hmn)) hs


theorem norm_bound (f g s : ℕ → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (i+2) = f (i+1) + s i * f i)
    (hg : ∀ i, g (i+2) = g (i+1) + s i * g i)
    (U : ℕ → ℝ)
    (hU : ∀ n, U n = 1 + |(f n : ℝ)| + |(f (n+1) : ℝ)| + |(g n : ℝ)| + |(g (n+1) : ℝ)|)
    (n : ℕ) : |Real.log (U (n+1)) - Real.log (U n)| ≤ Real.log 2 := by
  have aux (q : ℕ → ℤ) (h : ∀ i, q (i+2) = q (i+1) + s i * q i) :
      |(q (n+2) : ℝ)| ≤ |(q (n+1) : ℝ)| + |(q n : ℝ)| ∧
      |(q n : ℝ)| ≤ |(q (n+2) : ℝ)| + |(q (n+1) : ℝ)| := by
    have e : |(s n : ℝ) * (q n : ℝ)| = |(q n : ℝ)| := by
      rcases hs n with z|z <;> simp [z]
    rw [h]
    push_cast
    constructor
    · exact (abs_add_le _ _).trans (le_of_eq (by rw [e]))
    · rw [← e]
      simpa only [add_sub_cancel_left] using
        (abs_sub ((q (n+1):ℝ) + (s n:ℝ)*(q n:ℝ)) (q (n+1):ℝ))
  have u (i : ℕ) : 0 < U i := by rw [hU]; positivity
  have upper : U (n+1) ≤ 2 * U n := by
    rw [hU, hU]; linarith [(aux f hf).1,(aux g hg).1,abs_nonneg (f n:ℝ),abs_nonneg (g n:ℝ)]
  have lower : U n ≤ 2 * U (n+1) := by
    rw [hU, hU]; linarith [(aux f hf).2,(aux g hg).2,abs_nonneg (f (n+2):ℝ),abs_nonneg (g (n+2):ℝ)]
  have x := Real.log_le_log (u _) upper
  have y := Real.log_le_log (u _) lower
  rw [Real.log_mul (by norm_num) (u _).ne'] at x y
  exact abs_le.mpr ⟨by linarith,by linarith⟩


namespace VisCoordinate

inductive Pair : ℕ → ℕ → ℕ → Prop where
  | ten (k) : Pair k 1 0
  | one (k) : Pair k 0 1
  | left {k x y} : Pair k x y → Pair (k+1) (x+y) y
  | right {k x y} : Pair k x y → Pair (k+1) x (x+y)

variable {k x y : ℕ}

theorem Pair.swap (p : Pair k x y) : Pair k y x := by
  induction p with
  | ten => exact .one _
  | one => exact .ten _
  | left _ ih => simpa only [Nat.add_comm] using ih.right
  | right _ ih => simpa only [Nat.add_comm] using ih.left

theorem Pair.later (p : Pair k x y) : Pair (k+1) x y := by
  induction p with
  | ten => exact .ten _
  | one => exact .one _
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

theorem Pair.bound (p : Pair k x y) : x ≤ (k+1)*y+1 := by
  induction p with
  | ten => simp
  | one => simp
  | @left k x y _ ih => rw [Nat.succ_mul]; omega
  | @right k x y _ ih => rw [Nat.succ_mul]; omega

theorem Pair.step {a b c : ℤ} (p : Pair k a.natAbs b.natAbs)
    (hc : c = b+a ∨ c = b-a) : Pair (k+1) b.natAbs c.natAbs := by
  have t : c.natAbs = a.natAbs + b.natAbs ∨
           c.natAbs = a.natAbs - b.natAbs + (b.natAbs - a.natAbs) := by
    rcases hc with h|h <;> omega
  rcases t with h|h
  · rw [h]; exact p.left.swap
  · rw [h]
    clear h
    generalize a.natAbs = x, b.natAbs = y at *
    cases p with
    | ten => exact .one _
    | one => exact (Pair.one _).left.swap
    | @left k x y h =>
      rw [show x+y-y+(y-(x+y))=x by omega]
      exact h.later.later.swap
    | @right k x y h =>
      rw [show x-(x+y)+(x+y-x)=y by omega]
      exact h.left.later

theorem row (g s : ℕ → ℤ) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hg : ∀ i, g (i+2) = g (i+1) + s i * g i) (n : ℕ) :
    Pair n (g n).natAbs (g (n+1)).natAbs := by
  induction n with
  | zero => rw [g0, g1]; exact .one _
  | succ n ih =>
    apply ih.step
    rcases hs n with h|h <;> rw [hg, h] <;> simp [sub_eq_add_neg]

theorem col (f g s : ℕ → ℤ)
    (f0 : f 0 = 1) (f1 : f 1 = 0) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (i+2) = f (i+1) + s i * f i)
    (hg : ∀ i, g (i+2) = g (i+1) + s i * g i) (n k : ℕ)
    (u v : ℤ) (p : Pair k u.natAbs v.natAbs) :
    Pair (n+k) (u*f n+v*f (n+1)).natAbs (u*g n+v*g (n+1)).natAbs := by
  induction n generalizing k u v with
  | zero => simpa [f0,f1,g0,g1] using p
  | succ n ih =>
    have h : Pair (k+1) (v*s n).natAbs (u+v).natAbs := by
      have h' : Pair (k+1) v.natAbs (u+v).natAbs := p.step (Or.inl (add_comm _ _))
      rcases hs n with h|h <;> simpa [h] using h'
    rw [hf,hg,show n.succ+k=n+(k+1) by omega,
        show u * f (n+1) + v * (f (n+1) + s n * f n) =
          v*s n*f n + (u+v)*f (n+1) by ring,
        show u * g (n+1) + v * (g (n+1) + s n * g n) =
          v*s n*g n + (u+v)*g (n+1) by ring]
    exact ih (k+1) (v*s n) (u+v) h

end VisCoordinate

open VisCoordinate

theorem poly_bd :
∀ (f g s : ℕ → ℤ), f 0 = 1 → f 1 = 0 → g 0 = 0 → g 1 = 1 →
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ i, f (i+2) = f (i+1) + s i * f i) →
    (∀ i, g (i+2) = g (i+1) + s i * g i) →
    ∀ n : ℕ,
      |(f n : ℝ)| + |(f (n+1) : ℝ)| + |(g n : ℝ)| + |(g (n+1) : ℝ)| ≤
      ((n : ℝ) + 3)^2 * max 1 |(g n : ℝ)| := by
  intro f g s f0 f1 g0 g1 hs hf hg n
  have h := col f g s f0 f1 g0 g1 hs hf hg n 0
  have h₁ : Pair n (f n).natAbs (g n).natAbs := by simpa using h 1 0 (.ten _)
  have h₂ : Pair n (f (n+1)).natAbs (g (n+1)).natAbs := by simpa using h 0 1 (.one _)
  have h₃ := (row g s g0 g1 hs hg n).swap
  let t := max 1 (g n).natAbs
  have ht : 1 ≤ t := le_max_left _ _
  have ha : (g n).natAbs ≤ t := le_max_right _ _
  have hb : (f n).natAbs ≤ (n+2)*t := by
    have z := Nat.mul_le_mul_left (n+1) ha
    have := h₁.bound
    rw [Nat.succ_mul]; omega
  have hc : (g (n+1)).natAbs ≤ (n+2)*t := by
    have z := Nat.mul_le_mul_left (n+1) ha
    have := h₃.bound
    rw [Nat.succ_mul]; omega
  have hd : (f (n+1)).natAbs ≤ (n+2)*((n+2)*t) := by
    have z := Nat.mul_le_mul_left (n+1) hc
    have := h₂.bound
    have h' : 1 ≤ (n+2)*t := Nat.mul_pos (by omega) ht
    rw [Nat.succ_mul]; omega
  have all : (f n).natAbs + (f (n+1)).natAbs + (g n).natAbs + (g (n+1)).natAbs ≤
      (n+3)^2 * t := by
    rw [show (n+3)^2*t=(n+2)*t+(n+2)*((n+2)*t)+t+(n+2)*t by ring]
    omega
  have he := Nat.cast_le (α := ℝ) |>.mpr all
  have aux (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simpa [t,aux] using he


theorem interpolate :
  ∀ (m : ℕ → ℕ), StrictMono m →
    Tendsto (fun k : ℕ => (m (k+1):ℝ) / m k) atTop (𝓝 1) →
    ∀ (f g s : ℕ → ℤ), f 0 = 1 → f 1 = 0 → g 0 = 0 → g 1 = 1 →
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ i, f (i+2) = f (i+1) + s i * f i) →
    (∀ i, g (i+2) = g (i+1) + s i * g i) →
    ∀ c : ℝ, 1 < c →
    Tendsto (fun k : ℕ =>
      Real.log (1 + |(f (m k) : ℝ)| + |(f (m k+1) : ℝ)| +
        |(g (m k) : ℝ)| + |(g (m k+1) : ℝ)|) / m k) atTop (𝓝 (Real.log c)) →
    Tendsto (fun n : ℕ => |(g n:ℝ)| ^ ((1:ℝ)/n)) atTop (𝓝 c) := by
  intro m inc mesh f g s f0 f1 g0 g1 hs hf hg c hc hcvg
  let U (n : ℕ) := 1 + |(f n : ℝ)| + |(f (n+1) : ℝ)| + |(g n : ℝ)| + |(g (n+1) : ℝ)|
  have up (n : ℕ) : 0 < U n := by unfold U; positivity
  have bd (n : ℕ) : U n ≤ ((n:ℝ)+4)^2 * max 1 |(g n:ℝ)| := by
    have pb := poly_bd f g s f0 f1 g0 g1 hs hf hg n
    have u : (1:ℝ) ≤ max 1 |(g n:ℝ)| := le_max_left _ _
    unfold U
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (le_trans zero_le_one u)]
  have hl := spread (fun n => Real.log (U n)) m (Real.log c) (Real.log 2) inc mesh
    (Real.log_nonneg (by norm_num)) hcvg (norm_bound f g s hs hf hg U (fun _ => rfl))
  have ht : Tendsto (fun n : ℕ => U n ^ ((1:ℝ)/n)) atTop (𝓝 c) := by
    have w := hl.rexp
    rw [Real.exp_log (by linarith : 0 < c)] at w
    refine w.congr' ?_
    filter_upwards with n
    rw [Real.rpow_def_of_pos (up n)]
    simp [div_eq_mul_inv]
  have tm : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have tp : Tendsto (fun n : ℕ => (((n : ℝ) + 4)^2) ^ ((1:ℝ)/n)) atTop (𝓝 1) := by
    have hv := (tendsto_rpow_div_mul_add 1 1 (-4) zero_ne_one).comp tm
    have hq := hv.pow 2
    simp only [Function.comp_def,one_mul, add_neg_cancel_right,one_pow] at hq
    refine hq.congr' ?_
    filter_upwards with n
    rw [sq, sq, Real.mul_rpow (by positivity) (by positivity)]
  have hlow : Tendsto (fun n : ℕ => U n ^ ((1:ℝ)/n) /
      (((n:ℝ)+4)^2) ^ ((1:ℝ)/n)) atTop (𝓝 c) := by
    simpa only [div_one, Pi.div_def, U] using ht.div tp one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ht ?_ ?_
  · filter_upwards [hlow.eventually (lt_mem_nhds (show 1 < c by linarith))] with n hn
    have hv : U n ^ ((1:ℝ)/n) / (((n:ℝ)+4)^2) ^ ((1:ℝ)/n) ≤
        (max 1 |(g n:ℝ)|) ^ ((1:ℝ)/n) := by
      apply (div_le_iff₀ (by positivity : 0 < (((n:ℝ)+4)^2) ^ ((1:ℝ)/n))).mpr
      rw [mul_comm, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by unfold U; positivity) (bd n) (by positivity)
    rcases le_total 1 |(g n:ℝ)| with h1|h1
    · rwa [max_eq_right h1] at hv
    · rw [max_eq_left h1, Real.one_rpow] at hv
      exact False.elim ((not_lt_of_ge hv) hn)
  · filter_upwards with n
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    have h₁ := abs_nonneg (f n : ℝ)
    have h₂ := abs_nonneg (f (n+1) : ℝ)
    have h₃ := abs_nonneg (g (n+1) : ℝ)
    linarith


end PrimeTransfer

theorem OMA.solution : OMA.R_oeis_a399309_R1.H2 := PrimeTransfer.interpolate
