import OMAReductions.R_oeis_a264946_R1
import Mathlib

/-!
# The dominant branch for the balanced three-color array recurrence

Problem: oeis-a264946.R1.H2. Credit: @vincentkoc.

Manuel Kauers and Christoph Koutschan proposed the array recurrence in 2023.
Vaclav Kotesovec conjectured the leading asymptotic for R. H. Hardin’s sequence.
Sudharsan Rajendiran formalized the OMA statement. Dawson Metzger-Fleetwood previously
proved the array asymptotic by Fourier analysis (see OMA issue 111367).
@minimumnz supplied the H1/H2 reduction and a generating-function proof of the asymptotic:
https://github.com/minimumnz/open-math-agents/tree/027f384acf764fb4f94c5388b337c9395c3e4c1b/research/balanced-color-arrays

Here the order-two branch is a rational combination of successive Franel numbers.
A contracting affine recurrence transfers the leading constant from the Franel numbers.
Fourier orthogonality expresses their binomial-cube sum as a double cosine integral.
After scaling by √n, dominated convergence gives a Gaussian of mass 2π/√3.

The binomial-cube telescoping certificate is adapted from @caa1982:
https://github.com/lefttosolve2/open-math-agents/blob/ab08be89071dbc3b066a08e14dd3a3c6b9e1512e/proofs/oeis-a207318.lean
-/

namespace ArrayFranel

def left (x : ℝ) := 8*x^2*(x+1)*(19683*x^6+301806*x^5+1826145*x^4+5581710*x^3+9106992*x^2+7537104*x+2468480)
def middle (x : ℝ) := (x+1)*(137781*x^8+1935495*x^7+10394811*x^6+27054405*x^5+35784504*x^4+22887900*x^3+5519024*x^2-82560*x+44800)
def right (x : ℝ) := -x*(x+2)*(x+5)*(19683*x^6+183708*x^5+612360*x^4+901530*x^3+595917*x^2+154602*x+680)

def P (x : ℝ) := 11664*x^6+73872*x^5+153765*x^4+122922*x^3+34641*x^2-324*x+180
def Q (x : ℝ) := -1458*x^6-10692*x^5-27513*x^4-29277*x^3-10611*x^2+297*x-90
noncomputable def trans (x u v : ℝ) := (P x*u+Q x*v)/(4*x^2*(x+2)*(x+3))
noncomputable def advance (x u v : ℝ) := ((7*(x+2)*(x+1)+2)*v+8*(x+1)^2*u)/(x+2)^2

set_option maxHeartbeats 2000000 in
theorem transfer (x u v : ℝ) (hx : 0 < x) :
    let z := advance x u v
    let w := advance (x+1) v z
    left x * trans x u v + middle x * trans (x+1) v z +
      right x * trans (x+2) z w = 0 := by
  dsimp [advance,trans,P,Q,left,middle,right]
  field_simp
  ring

theorem positive_right {x : ℝ} (h : 0 < x) : right x ≠ 0 := by
  unfold right
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero (neg_ne_zero.mpr h.ne') (by positivity)
    · positivity
  · positivity

end ArrayFranel

namespace ArrayFranel

noncomputable def f : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => advance n (f n) (f (n+1))

noncomputable def g (n : ℕ) : ℝ := trans n (f n) (f (n+1))

lemma g_one : g 1 = 0 := by norm_num [g,trans,P,Q,f,advance]
lemma g_two : g 2 = 7560 := by norm_num [g,trans,P,Q,f,advance]

lemma g_rec (n : ℕ) (hn : 1≤n) :
    left n*g n + middle n*g (n+1) + right n*g (n+2)=0 := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h2 : f (n+2) = advance n (f n) (f (n+1)) := by rw [f]
  have h3 : f (n+3) = advance (n+1:ℕ) (f (n+1)) (f (n+2)) := by rw [f]
  unfold g
  change left n*trans n (f n) (f (n+1)) + middle n*trans (n+1:ℕ) (f (n+1)) (f (n+2)) +
    right n*trans (n+2:ℕ) (f (n+2)) (f (n+3))=0
  rw [h3,h2]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using transfer (n:ℝ) (f n) (f (n+1)) pos

theorem unique (b : ℕ → ℝ) (one : b 1 = 0) (two : b 2 = 7560)
    (rec : ∀ n : ℕ, 1≤n → left n*b n + middle n*b (n+1) + right n*b (n+2) = 0) :
    ∀ n : ℕ, 1≤n → b n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain rfl | rfl | ⟨k,rfl⟩ : n=1 ∨ n=2 ∨ ∃ k, n=k+3 := by
      by_cases h : n≤2
      · omega
      · exact Or.inr (Or.inr ⟨n-3, by omega⟩)
    · exact one.trans g_one.symm
    · exact two.trans g_two.symm
    · have h0 := rec (k+1) (by omega)
      have h1 := g_rec (k+1) (by omega)
      rw [ih (k+1) (by omega) (by omega), ih (k+2) (by omega) (by omega)] at h0
      have pos : 0 < ((k+1:ℕ):ℝ) := by positivity
      apply mul_left_cancel₀ (positive_right pos)
      linarith
end ArrayFranel

namespace ArrayFranel
open Filter Topology

def den (t : ℝ) := 648+6696*t+24540*t^2+37384*t^3+19380*t^4-648*t^5+160*t^6
def numC (t : ℝ) := -81-999*t-4971*t^2-12689*t^3-16652*t^4-8816*t^5+0*t^6
def numD (t : ℝ) := 2657205+24800580*t+82668600*t^2+121706550*t^3+80448795*t^4+20871270*t^5+91800*t^6
noncomputable def cf (t : ℝ) := numC t / den t
noncomputable def df (t : ℝ) := numD t / (4*den t)

-- The normalized first order transfer has no growing coefficients near infinity.
set_option maxHeartbeats 2000000 in
theorem first_order (x u v : ℝ) (hx : 0<x) :
    4*den x⁻¹*((x+1)*trans (x+1) v (advance x u v)) =
      32*x*numC x⁻¹*trans x u v + 8*x*numD x⁻¹*u := by
  dsimp [advance,trans,P,Q,den,numC,numD]
  field_simp
  ring

noncomputable def normAt (s : ℕ → ℝ) (n : ℕ) := s n*n/8^n

theorem normalized_step (n : ℕ) (hn : 0<n) (hd : den (n:ℝ)⁻¹≠0) :
    normAt g (n+1) = cf (n:ℝ)⁻¹ * normAt g n + df (n:ℝ)⁻¹ * normAt f n := by
  have hx : 0<(n:ℝ) := by exact_mod_cast hn
  have hh := first_order (n:ℝ) (f n) (f (n+1)) hx
  unfold normAt g cf df
  rw [show f (n+1+1) = advance n (f n) (f (n+1)) by rw [f]]
  push_cast
  rw [pow_succ]
  field_simp [hd]
  simp only [one_div] at *
  linear_combination hh

end ArrayFranel

namespace ArrayFranel
open Filter Topology

theorem affine_limit {u c v : ℕ → ℝ} {a : ℝ}
    (rec : ∀ᶠ n in atTop, u (n+1) = c n*u n+v n)
    (hc : Tendsto c atTop (𝓝 (-(1/8):ℝ)))
    (hv : Tendsto v atTop (𝓝 (9*a/8))) : Tendsto u atTop (𝓝 a) := by
  have herr : Tendsto (fun n => c n*a+v n-a) atTop (𝓝 0) := by
    have heq : -(1/8:ℝ)*a+9*a/8-a=0 := by ring
    rw [← heq]
    exact ((hc.mul_const a).add hv).sub_const a
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : ∀ᶠ n in atTop, |c n*a+v n-a|<ε/4 := by
    simpa [Real.dist_eq] using herr.eventually (Metric.ball_mem_nhds (0:ℝ) (show 0<ε/4 by positivity))
  have hhalf : ∀ᶠ n in atTop, |c n| ≤ 1/2 :=
    (hc.abs.eventually_lt_const (by norm_num : |(-(1/8):ℝ)| < 1/2)).mono fun _ h => h.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (rec.and (hhalf.and he))
  have bound (j : ℕ) : |u (N+j)-a| ≤ (1/2:ℝ)^j*|u N-a| + ε/2 := by
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      obtain ⟨hs,hc',he'⟩ := hN (N+j) (by omega)
      calc
        |u (N+(j+1))-a| = |c (N+j)*(u (N+j)-a)+(c (N+j)*a+v (N+j)-a)| := by rw [← Nat.add_assoc,hs]; congr 1; ring
        _ ≤ |c (N+j)| *|u (N+j)-a|+|c (N+j)*a+v (N+j)-a| := by rw [← abs_mul]; exact abs_add_le .. 
        _ ≤ (1/2:ℝ)*((1/2:ℝ)^j*|u N-a|+ε/2)+ε/4 := add_le_add
          ((mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))) he'.le
        _ = _ := by rw [pow_succ]; ring
  have hge : Tendsto (fun j : ℕ => (1/2:ℝ)^j*|u N-a|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_const |u N-a|
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hge.eventually_lt_const (show 0<ε/2 by positivity))
  refine ⟨N+J,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
  have hb := bound j
  have hj := hJ j (by omega)
  rw [Real.dist_eq]
  linarith
end ArrayFranel

namespace ArrayFranel
/-- The binomial-cube Franel numbers. The following telescoping certificate is from
caa1982's OMA proof of A207318, commit ab08be89071dbc3b066a08e14dd3a3c6b9e1512e. -/
def franel (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), n.choose k ^ 3
private def Pc (n k : ℚ) : ℚ := (72) * n ^ 0 * k ^ 3 + (-78) * n ^ 0 * k ^ 4 + (30) * n ^ 0 * k ^ 5 + (-4) * n ^ 0 * k ^ 6 + (272) * n ^ 1 * k ^ 3 + (-249) * n ^ 1 * k ^ 4 + (78) * n ^ 1 * k ^ 5 + (-8) * n ^ 1 * k ^ 6 + (402) * n ^ 2 * k ^ 3 + (-291) * n ^ 2 * k ^ 4 + (66) * n ^ 2 * k ^ 5 + (-4) * n ^ 2 * k ^ 6 + (290) * n ^ 3 * k ^ 3 + (-147) * n ^ 3 * k ^ 4 + (18) * n ^ 3 * k ^ 5 + (102) * n ^ 4 * k ^ 3 + (-27) * n ^ 4 * k ^ 4 + (14) * n ^ 5 * k ^ 3

private def H (n k : ℕ) : ℚ := Pc n k * ((n + 2).choose k : ℚ) ^ 3 / (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 3

private lemma c1 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma c0 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [c1 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma cs (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma term (n k : ℕ) (hk : k ≤ n + 2) :
    8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3 + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3 = H n (k + 1) - H n k := by
  unfold H
  rw [cs n k hk, c0 n k hk, c1 n k hk]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  unfold Pc
  push_cast
  field_simp
  ring

private lemma ext_sum (n e : ℕ) : (franel n : ℚ) = ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ)) ^ 3 := by
  induction e with
  | zero => unfold franel; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma frec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
    (7 * (n : ℚ) ^ 2 + 21 * n + 16) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  have htel := Finset.sum_range_sub (H n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3
      + (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
      - ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3) = H n (n + 3) - H n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => term n k (by simp at hk; omega))
  have h0 : H n 0 = 0 := by simp [H, Pc]
  have h3 : H n (n + 3) = 0 := by simp [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [ext_sum n 2, ext_sum (n + 1) 1, ext_sum (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith


theorem f_eq_binomial (n : ℕ) : f n = franel n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [f,franel]
  | one => norm_num [f,franel,Finset.sum_range_succ]
  | more n ih0 ih1 =>
    rw [f,ih0,ih1]
    unfold advance
    apply (div_eq_iff (by positivity)).2
    have h : ((n:ℝ)+2)^2*(franel (n+2):ℝ) =
      (7*(n:ℝ)^2+21*n+16)*(franel (n+1):ℝ)+8*((n:ℝ)+1)^2*(franel n:ℝ) := by exact_mod_cast frec n
    linear_combination -h
end ArrayFranel

namespace ArrayFranel
open Real
open scoped BigOperators

noncomputable def wave (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k:ℂ)*2*Complex.I*x)
noncomputable def binK (n : ℕ) (x : ℝ) : ℂ := (wave 1 x + 1)^n
noncomputable def av (f : ℝ → ℂ) := ∫ x in (-(π/2))..(π/2), f x

lemma wave_mul (k l : ℤ) (x : ℝ) : wave k x * wave l x = wave (k+l) x := by
  unfold wave
  rw [← Complex.exp_add,Int.cast_add]; congr 1; ring

lemma wave_flip (k : ℤ) (x y : ℝ) : wave k (-(x+y)) = wave (-k) x * wave (-k) y := by
  unfold wave
  rw [← Complex.exp_add]; push_cast; congr 1; ring

lemma binK_expand (n : ℕ) (x : ℝ) :
    binK n x = ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)*wave k x := by
  unfold binK
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [one_pow,mul_one]
  rw [mul_comm]
  congr 1
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma av_wave (k : ℤ) : av (wave k) = if k=0 then (π:ℂ) else 0 := by
  by_cases hk : k=0
  · subst k
    simp [av,wave]
  · rw [if_neg hk]
    unfold av wave
    rw [integral_exp_mul_complex (by exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hk) (by norm_num)) Complex.I_ne_zero)]
    have heq : Complex.exp ((k:ℂ)*((π:ℂ)*Complex.I)) =
        Complex.exp ((k:ℂ)*(-((π:ℂ)*Complex.I))) := by
      rw [Complex.exp_int_mul,Complex.exp_int_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
      simp
    push_cast
    rw [show (k:ℂ)*2*Complex.I*((π:ℂ)/2) = (k:ℂ)*((π:ℂ)*Complex.I) by ring,
        show (k:ℂ)*2*Complex.I*(-((π:ℂ)/2)) = (k:ℂ)*(-((π:ℂ)*Complex.I)) by ring,heq]
    simp

lemma av_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℂ) (hc : ∀ i ∈ s, Continuous (h i)) :
    av (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, av (h i) :=
  intervalIntegral.integral_finsetSum (fun i hi => (hc i hi).intervalIntegrable ..)

lemma av_const_mul (c : ℂ) (h : ℝ → ℂ) : av (fun x => c*h x) = c*av h :=
  intervalIntegral.integral_const_mul .. 

lemma binK_coeff (n l : ℕ) (hl : l≤n) :
    av (fun x => binK n x * wave (-(l:ℤ)) x) = (n.choose l:ℂ)*π := by
  have ex (x : ℝ) : binK n x * wave (-(l:ℤ)) x =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)*wave ((k:ℤ)-l) x := by
    rw [binK_expand,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc,wave_mul]; rfl
  simp_rw [ex]
  rw [av_sum _ _ (by intros; unfold wave; fun_prop)]
  simp_rw [av_const_mul, av_wave]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hkl
    rw [if_neg (by exact sub_ne_zero.mpr (by exact_mod_cast hkl)),mul_zero]

end ArrayFranel

namespace ArrayFranel
open Real
noncomputable def triple (n : ℕ) (x y : ℝ) := binK n x * binK n y * binK n (-(x+y))
lemma triple_sum (n : ℕ) (x y : ℝ) : triple n x y =
    ∑ k ∈ Finset.range (n+1), ((n.choose k:ℂ)*(binK n x*wave (-(k:ℤ)) x))*(binK n y*wave (-(k:ℤ)) y) := by
  unfold triple
  rw [binK_expand n (-(x+y)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [wave_flip]
  ring

theorem triple_integral (n : ℕ) : av (fun x => av (triple n x)) = (franel n:ℂ)*π^2 := by
  have inner (x : ℝ) : av (triple n x) =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)^2*π*(binK n x*wave (-(k:ℤ)) x) := by
    have eq := funext (triple_sum n x)
    rw [eq,av_sum _ _ (by intros; unfold binK wave; fun_prop)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [av_const_mul,binK_coeff n k (by simp at hk; omega)]
    ring
  simp_rw [inner]
  rw [av_sum _ _ (by intros; unfold binK wave; fun_prop)]
  unfold franel
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [av_const_mul,binK_coeff n k (by simp at hk; omega)]
  ring

lemma wave_one (x : ℝ) : wave 1 x + 1 = 2*(cos x:ℂ)*Complex.exp ((x:ℂ)*Complex.I) := by
  unfold wave
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  have h (u v : ℂ) : 2*((u+v)/2)=u+v := by ring
  rw [h,add_mul,← Complex.exp_add,← Complex.exp_add]
  simp only [neg_mul,neg_add_cancel, Complex.exp_zero]
  congr 2; ring

lemma triple_cos (n : ℕ) (x y : ℝ) : triple n x y =
    (8:ℂ)^n * ((cos x*cos y*cos (x+y):ℝ):ℂ)^n := by
  unfold triple binK
  simp_rw [wave_one]
  push_cast
  rw [← mul_pow,← mul_pow,← mul_pow]
  congr 1
  rw [Complex.cos_neg]
  have h : Complex.exp ((x:ℂ)*Complex.I)*Complex.exp ((y:ℂ)*Complex.I)*
      Complex.exp ((-(x+y):ℂ)*Complex.I)=1 := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_zero]; congr 1; ring
  linear_combination 8*(Complex.cos x)*(Complex.cos y)*Complex.cos ((x:ℂ)+y)*h
end ArrayFranel

namespace ArrayFranel
open Filter Real Topology

theorem cos_gaussian (x : ℝ) :
    Tendsto (fun n : ℕ => (cos (x/√(n:ℝ)))^n) atTop (𝓝 (exp (-(x^2)/2))) := by
  have hscale : Tendsto (fun n : ℕ => x/√(n:ℝ)/2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).div_const 2
  have hs := Real.continuous_sinc.continuousAt.tendsto.comp hscale
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*(cos (x/√(n:ℝ))-1)) atTop (𝓝 (-(x^2)/2)) := by
    have h := (hs.pow 2).const_mul (-(x^2)/2)
    simp only [sinc_zero,one_pow,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    let z := x/√(n:ℝ)/2
    have hz : x/√(n:ℝ) = 2*z := by dsimp [z]; ring
    have hsine : z*sinc z=sin z := by
      by_cases h : z=0
      · simp [h]
      · rw [sinc_of_ne_zero h]; field_simp
    have hzcos : cos (x/√(n:ℝ))-1 = -(2*(z*sinc z)^2) := by
      rw [hz,Real.cos_two_mul,hsine]
      nlinarith [Real.sin_sq_add_cos_sq z]
    have hsq : (√(n:ℝ))^2 = n := sq_sqrt (by positivity)
    have hp : √(n:ℝ) ≠ 0 := by positivity
    rw [hzcos]
    change -(x^2)/2*(sinc z)^2 = (n:ℝ)* -(2*(z*sinc z)^2)
    have hzz : n*z^2=x^2/4 := by
      dsimp [z]
      field_simp
      rw [hsq]
      ring
    linear_combination 2*(sinc z)^2*hzz
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto hlim

theorem cos_gaussian_bound (u : ℝ) (hu : |u| ≤ π/2) :
    |cos u| ≤ exp (-(2/π^2)*u^2) := by
  have h := abs_le.mp hu
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [h.1],h.2⟩)]
  have hcos := cos_le_one_sub_mul_cos_sq (show |u|≤π by linarith [Real.pi_pos])
  linarith [Real.add_one_le_exp (-(2/π^2)*u^2)]

end ArrayFranel

namespace ArrayFranel
open Filter Real Set MeasureTheory Topology
noncomputable def kern (x y : ℝ) := cos x*cos y*cos (x+y)
noncomputable def box (s : ℝ) := Ioc (-(π/2)*s) (π/2*s)
noncomputable def cut (n : ℕ) (z : ℝ×ℝ) := ((box √(n:ℝ)) ×ˢ (box √(n:ℝ))).indicator
  (fun w : ℝ×ℝ => kern (w.1/√(n:ℝ)) (w.2/√(n:ℝ)) ^ n) z
noncomputable def gauss (z : ℝ×ℝ) := exp (-(z.1^2+z.2^2+(z.1+z.2)^2)/2)
noncomputable def envelope (z : ℝ×ℝ) := exp (-(2/π^2)*z.1^2)*exp (-(2/π^2)*z.2^2)

lemma box_event (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ box √(n:ℝ) := by
  have he := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (|x|/(π/2))
  filter_upwards [he] with n hn
  have h := (div_lt_iff₀ (show 0<π/2 by positivity)).mp hn
  change |x| < √(n:ℝ)*(π/2) at h
  have hx := neg_abs_le x
  have hy := le_abs_self x
  constructor <;> nlinarith

lemma cut_point (z : ℝ×ℝ) : Tendsto (fun n => cut n z) atTop (𝓝 (gauss z)) := by
  have h := ((cos_gaussian z.1).mul (cos_gaussian z.2)).mul (cos_gaussian (z.1+z.2))
  have he : exp (-(z.1^2)/2)*exp (-(z.2^2)/2)*exp (-((z.1+z.2)^2)/2) = gauss z := by
    unfold gauss; rw [← exp_add,← exp_add]; congr 1; ring
  rw [← he]
  apply h.congr'
  filter_upwards [box_event z.1,box_event z.2] with n hx hy
  simp only [cut,Set.indicator_of_mem (Set.mk_mem_prod hx hy),kern,mul_pow,add_div]

lemma cut_meas (n : ℕ) : AEStronglyMeasurable (cut n) (volume.prod volume) := by
  unfold cut
  apply AEStronglyMeasurable.indicator
  · apply Continuous.aestronglyMeasurable
    unfold kern
    fun_prop
  · exact measurableSet_Ioc.prod measurableSet_Ioc

lemma integrable_envelope : Integrable envelope (volume.prod volume) := by
  have h := integrable_exp_neg_mul_sq (show 0<(2/π^2:ℝ) by positivity)
  exact h.mul_prod h

lemma factor_bound (n : ℕ) (hn : 0<n) (x : ℝ) (hx : x ∈ box √(n:ℝ)) :
    |cos (x/√(n:ℝ))|^n ≤ exp (-(2/π^2)*x^2) := by
  have hs : 0<√(n:ℝ) := by positivity
  have h0 : -(π/2)*√(n:ℝ)<x ∧ x≤π/2*√(n:ℝ) := hx
  have hc := cos_gaussian_bound (x/√(n:ℝ)) (abs_le.mpr ⟨(le_div_iff₀ hs).mpr h0.1.le,(div_le_iff₀ hs).mpr h0.2⟩)
  refine (pow_le_pow_left₀ (abs_nonneg _) hc n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem cut_bound (n : ℕ) (z : ℝ×ℝ) : ‖cut n z‖ ≤ envelope z := by
  by_cases h : z ∈ box √(n:ℝ) ×ˢ box √(n:ℝ)
  · have hn : 0<n := by
      by_contra! hz
      have h0 : n=0 := by omega
      subst n
      simp [box] at h
    have hx := factor_bound n hn _ h.1
    have hy := factor_bound n hn _ h.2
    have ht : |cos (z.1/√(n:ℝ)+z.2/√(n:ℝ))|^n ≤ 1 := pow_le_one₀ (abs_nonneg (cos (z.1/√(n:ℝ)+z.2/√(n:ℝ)))) (abs_cos_le_one _)
    unfold cut
    rw [indicator_of_mem h,Real.norm_eq_abs,abs_pow,kern,abs_mul,abs_mul,mul_pow,mul_pow]
    exact (mul_le_of_le_one_right (by positivity) ht).trans (mul_le_mul hx hy (by positivity) (by positivity))
  · simp only [cut,indicator_of_notMem h,norm_zero,envelope]; positivity

theorem cut_integral_tendsto :
    Tendsto (fun n => ∫ z, cut n z ∂volume.prod volume) atTop (𝓝 (∫ z, gauss z ∂volume.prod volume)) :=
  tendsto_integral_of_dominated_convergence envelope cut_meas integrable_envelope
    (fun n => ae_of_all _ (cut_bound n)) (ae_of_all _ cut_point)
end ArrayFranel

namespace ArrayFranel
open Filter Real Set MeasureTheory Topology

theorem gaussian_mass : (∫ z, gauss z ∂volume.prod volume) = 2*π/√3 := by
  have hg : Integrable gauss (volume.prod volume) := by
    apply integrable_envelope.mono'
    · apply Continuous.aestronglyMeasurable
      unfold gauss
      fun_prop
    · exact ae_of_all _ fun z => le_of_tendsto (cut_point z).norm (Eventually.of_forall (fun n => cut_bound n z))
  rw [integral_prod gauss hg]
  have inner (x : ℝ) : (∫ y, gauss (x,y)) = exp (-(3/4)*x^2)*√π := by
    have he (y : ℝ) : gauss (x,y)=exp (-(3/4)*x^2)*exp (-(1:ℝ)*(y+x/2)^2) := by
      unfold gauss
      rw [← exp_add]; congr 1; ring
    simp_rw [he]
    rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ => exp (-(1:ℝ)*y^2)) (x/2),integral_gaussian]
    simp
  simp_rw [inner]
  rw [integral_mul_const,integral_gaussian,sqrt_div pi_pos.le, sqrt_div (by norm_num : (0:ℝ)≤3)]
  rw [show √(4:ℝ)=2 by norm_num]
  have hp := Real.mul_self_sqrt pi_pos.le
  field_simp
  nlinarith only [hp]

noncomputable def squareIntegral (n : ℕ) :=
  ∫ x in (-(π/2))..(π/2), ∫ y in (-(π/2))..(π/2), (kern x y)^n

theorem rescale_integral (n : ℕ) (hn : 0<n) :
    (∫ z, cut n z ∂volume.prod volume) = n*squareIntegral n := by
  let s := √(n:ℝ)
  have hs : 0<s := by dsimp [s]; positivity
  have hme : MeasurableSet ((box s) ×ˢ (box s)) := measurableSet_Ioc.prod measurableSet_Ioc
  have hi : Integrable (cut n) (volume.prod volume) :=
    integrable_envelope.mono' (cut_meas n) (ae_of_all _ (cut_bound n))
  let K := fun w : ℝ×ℝ => kern (w.1/s) (w.2/s)^n
  change (∫ z, ((box s) ×ˢ (box s)).indicator K z ∂volume.prod volume) = _
  have hi' : IntegrableOn K ((box s) ×ˢ (box s)) (volume.prod volume) := (integrable_indicator_iff hme).mp hi
  rw [integral_indicator hme,setIntegral_prod _ hi']
  have hle : -(π/2)*s ≤ π/2*s := by nlinarith [Real.pi_pos]
  unfold box
  simp_rw [← intervalIntegral.integral_of_le hle]
  have sc (f : ℝ → ℝ) :
      (∫ x in (-(π/2)*s)..(π/2*s), f (x/s)) = s*(∫ x in (-(π/2))..(π/2), f x) := by
    rw [intervalIntegral.integral_comp_div _ hs.ne']
    simp [neg_div,hs.ne']
  have inner (x : ℝ) : (∫ y in (-(π/2)*s)..(π/2*s), K (x,y)) =
    s*(∫ y in (-(π/2))..(π/2), (kern (x/s) y)^n) := sc (fun y => (kern (x/s) y)^n)
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul,sc (fun x => ∫ y in (-(π/2))..(π/2), (kern x y)^n)]
  unfold squareIntegral
  rw [← mul_assoc, show s*s=(n:ℝ) from Real.mul_self_sqrt (by positivity)]

end ArrayFranel

namespace ArrayFranel
open Filter Topology

theorem host_of_transformed_limit
    (lg : Tendsto (fun n : ℕ => g n*n/8^n) atTop (𝓝 (720*(3:ℝ)^(7/2:ℝ)/(32*Real.pi)))) :
    OMA.R_oeis_a264946_R1.H2 := by
  intro b h1 h2 hb
  have rr (n : ℕ) (hn : 1≤n) :
      left n*(b n : ℝ) + middle n*(b (n+1) : ℝ) + right n*(b (n+2) : ℝ)=0 := by
    unfold left middle right
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (hb n hn)
    dsimp only at hh
    push_cast at hh
    simpa using hh
  have hg := unique (fun n => (b n:ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2) rr
  apply lg.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hg n hn]

end ArrayFranel

namespace ArrayFranel
open Filter Topology

theorem transformed_limit_of_franel {L : ℝ} (hf : Tendsto (normAt f) atTop (𝓝 L)) :
    Tendsto (normAt g) atTop (𝓝 (3645*L/4)) := by
  have ht := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hd : Continuous den := by unfold den; fun_prop
  have hd0 : den 0 ≠ 0 := by norm_num [den]
  have ha : ContinuousAt cf 0 := by unfold cf numC; fun_prop (disch := assumption)
  have hb : ContinuousAt df 0 := by unfold df numD; fun_prop (disch := positivity)
  apply affine_limit (c := fun n => cf (n:ℝ)⁻¹) (v := fun n => df (n:ℝ)⁻¹ * normAt f n)
  · filter_upwards [eventually_gt_atTop 0, (hd.continuousAt.tendsto.comp ht).eventually_ne hd0] with n hn hn'
    exact normalized_step n hn hn'
  · have hc0 : cf 0 = -(1/8:ℝ) := by norm_num [cf,numC,den]
    rw [← hc0]
    exact ha.tendsto.comp ht
  · have hb0 : df 0*L = 9*(3645*L/4)/8 := by norm_num [df,numD,den]; ring
    rw [← hb0]
    exact (hb.tendsto.comp ht).mul hf

theorem constant_identity :
    3645 * (2/(Real.sqrt 3*Real.pi))/4 = 720*(3:ℝ)^(7/2:ℝ)/(32*Real.pi) := by
  rw [Real.rpow_div_two_eq_sqrt 7 (by norm_num : (0:ℝ) ≤ 3)]
  norm_cast
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.pi_pos.ne'
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  have h8 : (Real.sqrt 3)^8=81 := by
    rw [show (Real.sqrt 3)^8=((Real.sqrt 3)^2)^4 by ring,h]
    norm_num
  nlinarith only [h8]
end ArrayFranel

namespace ArrayFranel
open Real MeasureTheory Filter Topology
lemma binomial_integral (n : ℕ) :
    (8:ℝ)^n*squareIntegral n = (franel n:ℝ)*π^2 := by
  have h := triple_integral n
  unfold av at h
  simp_rw [show ∀ x y : ℝ, triple n x y=(8:ℂ)^n*((kern x y^n:ℝ):ℂ) from
    fun x y => by simpa only [kern,Complex.ofReal_pow] using triple_cos n x y] at h
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

theorem cube_asymptotic : Tendsto (normAt f) atTop (𝓝 (2/(√3*π))) := by
  have h := cut_integral_tendsto.div_const (π^2)
  rw [gaussian_mass] at h
  have hc : (2*π/√3)/π^2=2/(√3*π) := by field_simp
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rescale_integral n hn]
  unfold normAt
  rw [f_eq_binomial]
  have hb := binomial_integral n
  field_simp
  linear_combination hb

theorem original : OMA.R_oeis_a264946_R1.H2 := by
  apply host_of_transformed_limit
  rw [← constant_identity]
  exact transformed_limit_of_franel cube_asymptotic
end ArrayFranel

theorem OMA.solution : OMA.R_oeis_a264946_R1.H2 := ArrayFranel.original
