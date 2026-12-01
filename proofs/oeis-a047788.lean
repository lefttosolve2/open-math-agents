import OMAStatements.S_oeis_a047788


/-! Glaisher I-number L-value formula of OEIS A047788. Statement credit @max-otc; proof by AndrewG179 with ax-an-4, an-1, an-3 and an-6 (Lean/AI). The endpoint cotangent-series argument adapts theorems d18d/d83/d84 of proofs/Arxiv.2501.03234.conjecture_4_4.lean. Positive powers use Mathlib’s Bernoulli Fourier series. -/

/-! Cotangent-series reduction adapted from proofs/Arxiv.2501.03234.conjecture_4_4.lean, theorems d18d, d83, d84. Source: OEIS A047788. -/
namespace A047788Zero
namespace Nc2
open Finset Filter
open scoped Topology
theorem d368 (x:ℝ) (N:ℕ):
    (∑n∈range N,(1/((n:ℝ)+x)-1/((n:ℝ)+1+x)))=1/x-1/((N:ℝ)+x):=by
  induction N with
  | zero=> simp
  | succ N ih=>
    rw [sum_range_succ,ih]
    push_cast
    ring
theorem d18d (x:ℝ) (hx:0< x):
    HasSum (fun n:ℕ=>1/((n:ℝ)+x)-1/((n:ℝ)+1+x)) (1/x):=by
  have hn:∀n:ℕ,0≤1/((n:ℝ)+x)-1/((n:ℝ)+1+x):=by
    intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (by linarith:(n:ℝ)+x≤(n:ℝ)+1+x))
  have hNat:Tendsto (fun N:ℕ=>(N:ℝ)+x) atTop atTop:=
    tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun N:ℕ=>1/((N:ℝ)+x)) atTop (𝓝 0):=hNat.const_div_atTop 1
  have h66:Tendsto (fun N:ℕ=>1/x-1/((N:ℝ)+x)) atTop (𝓝 (1/x)):=by
    simpa only [sub_zero] using
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>1/x) atTop (𝓝 (1/x))).sub hInv
  apply (hasSum_iff_tendsto_nat_of_nonneg hn (1/x)).mpr
  simpa only [d368] using h66
end Nc2

namespace N22
open Finset Filter Nc2
open scoped Topology
theorem d2ab (x:ℝ) (hx:0< x) (hx1:x<1):
    (x:ℂ)∈Complex.integerComplement:=by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n,hn⟩
  have hnR:(n:ℝ)=x:=by simpa using congrArg Complex.re hn
  have hn0:(0:ℤ)< n:=by exact_mod_cast (show (0:ℝ)<(n:ℝ) by rw [hnR];exact hx)
  have hn1:n<(1:ℤ):=by exact_mod_cast (show (n:ℝ)<(1:ℝ) by rw [hnR];exact hx1)
  omega
theorem d83 (x:ℝ) (hx:0< x) (hx1:x<1):
    HasSum (fun n:ℕ=>1/((n:ℝ)+x)-1/((n:ℝ)+1-x))
      (Real.pi*Real.cot (Real.pi*x)):=by
  have hz:=d2ab x hx hx1
  have hC:HasSum (cotTerm (x:ℂ))
      ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ)):=by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hcoef:∀n:ℕ,(cotTerm (x:ℂ) n).re=
      1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)):=by
    intro n
    have he:cotTerm (x:ℂ) n=
        ((1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)):ℝ):ℂ):=by
      unfold cotTerm
      push_cast <;> ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have hval:((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ)).re=
      Real.pi*Real.cot (Real.pi*x)-1/x:=by
    have he:((Real.pi*Real.cot (Real.pi*x)-1/x:ℝ):ℂ)=
        (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ):=by
      simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_cot]
    have h:=congrArg Complex.re he
    simpa only [Complex.ofReal_re] using h.symm
  have hR:=Complex.hasSum_re hC
  simp only [hcoef,hval] at hR
  have hAdd:=hR.add (d18d x hx)
  have hfun:∀n:ℕ,
      (1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)))+
        (1/((n:ℝ)+x)-1/((n:ℝ)+1+x))=
      1/((n:ℝ)+x)-1/((n:ℝ)+1-x):=by
    intro n
    have he1:x-((n:ℝ)+1)=-((n:ℝ)+1-x):=by ring
    have he2:x+((n:ℝ)+1)=(n:ℝ)+1+x:=by ring
    rw [he1,he2]
    simp only [div_neg]
    ring
  simpa only [sub_add_cancel] using hAdd.congr_fun (fun n=> (hfun n).symm)
theorem d84 (q r:ℕ) (hr:0< r) (hrq:r< q):
    HasSum (fun n:ℕ=>1/((q:ℝ)*(n:ℝ)+(r:ℝ))-
      1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ)))
      ((Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ))):=by
  have hq:0< q:=hr.trans hrq
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  let x:ℝ:=(r:ℝ)/(q:ℝ)
  have hx:0< x:=div_pos hrR hqR
  have hx1:x<1:=(div_lt_one hqR).mpr (by exact_mod_cast hrq)
  have h:=(d83 x hx hx1).mul_left (1/(q:ℝ))
  have hfun:∀n:ℕ,(1/(q:ℝ))*(1/((n:ℝ)+x)-1/((n:ℝ)+1-x))=
      1/((q:ℝ)*(n:ℝ)+(r:ℝ))-1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ)):=by
    intro n
    have hD1:(q:ℝ)*((n:ℝ)+x)=(q:ℝ)*(n:ℝ)+(r:ℝ):=by
      dsimp [x]
      field_simp [ne_of_gt hqR] <;> ring
    have hD2:(q:ℝ)*((n:ℝ)+1-x)=(q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ):=by
      dsimp [x]
      field_simp [ne_of_gt hqR] <;> ring
    calc
      _=1/((q:ℝ)*((n:ℝ)+x))-1/((q:ℝ)*((n:ℝ)+1-x)):=by
        simp only [one_div,mul_inv_rev]
        ring
      _=_:=by rw [hD1,hD2]
  have hArg:Real.pi*x=Real.pi*(r:ℝ)/(q:ℝ):=by dsimp [x];ring
  have hval:(1/(q:ℝ))*(Real.pi*Real.cot (Real.pi*x))=
      (Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ)):=by rw [hArg];ring
  simpa only [hval] using h.congr_fun (fun n=> (hfun n).symm)
end N22
open Filter Finset
open scoped Topology
noncomputable def psi (k : ℕ) : ℝ := if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0
noncomputable def part (N : ℕ) := ∑ i ∈ range N, psi (i+1) / ((i:ℝ)+1)
private lemma part_succ (k : ℕ) : part (k+1) = part k + psi (k+1) / ((k:ℝ)+1) := sum_range_succ _ _
noncomputable def block (k : ℕ) : ℝ := 1/(3*(k:ℝ)+1) - 1/(3*(k:ℝ)+2)
private lemma off₁ (k : ℕ) : part (3*k+1) = part (3*k)+1/(3*(k:ℝ)+1) := by
  rw [part_succ]; norm_num [psi, Nat.add_mod, Nat.mul_mod]
private lemma off₂ (k : ℕ) : part (3*k+2) = part (3*k)+block k := by
  rw [show 3*k+2=3*k+1+1 by omega, part_succ, off₁]
  norm_num [psi, Nat.add_mod, Nat.mul_mod,block]; ring
private lemma off₃ (k : ℕ) : part (3*(k+1)) = part (3*k)+block k := by
  rw [show 3*(k+1)=3*k+2+1 by omega, part_succ, off₂]; norm_num [psi, Nat.add_mod, Nat.mul_mod]
private lemma blocks_eq (k : ℕ) : part (3*k) = ∑ i ∈ range k, block i := by
  induction k with
  | zero => simp [part]
  | succ k ih => rw [off₃, ih, sum_range_succ]

theorem partial_zero : Tendsto part atTop (𝓝 (Real.pi / (3 * Real.sqrt 3))) := by
  have h := N22.d84 3 1 (by decide) (by decide)
  have hv : HasSum block (Real.pi / (3 * Real.sqrt 3)) := by
    convert h using 1
    · ext n; dsimp [block]; norm_num; ring_nf
    · norm_num [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  have hh : Tendsto (fun k => part (3*k)) atTop (𝓝 (Real.pi / (3 * Real.sqrt 3))) := by simpa only [blocks_eq] using hv.tendsto_sum_nat
  have hd : Tendsto (fun N : ℕ => N / 3) atTop atTop := by
    apply tendsto_atTop.2; intro b; filter_upwards [eventually_ge_atTop (3*b)] with N hN; omega
  have ht := hh.comp hd
  have hn : Tendsto (fun k : ℕ => 3*(k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
    intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz := ((hn.const_div_atTop 1).comp hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht (by simpa using ht.add hz)
  all_goals
    intro N
    simp only [Function.comp_apply]
    generalize hD : N/3 = k
    have hk : N=3*k ∨ N=3*k+1 ∨ N=3*k+2 := by omega
    have A : 0 ≤ 1/(3*(k:ℝ)+1) := by positivity
    have B : 0 ≤ 1/(3*(k:ℝ)+2) := by positivity
    have C : 1/(3*(k:ℝ)+2) ≤ 1/(3*(k:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    try simp only [← one_div]
    rcases hk with h0|h1|h2
    · rw [h0] <;> linarith
    · rw [h1, off₁] <;> linarith
    · rw [h2, off₂]; unfold block; linarith

end A047788Zero


namespace A047788Norm
open OMA.S_oeis_a047788
open PowerSeries

theorem exists_F : ∃ F : PowerSeries ℚ, F * (exp ℚ + 1 + rescale (-1) (exp ℚ)) = C (3/2) := by
  let D := (exp ℚ + 1 + rescale (-1) (exp ℚ) : PowerSeries ℚ)
  have hd : constantCoeff D ≠ 0 := by norm_num [D, ← coeff_zero_eq_constantCoeff, coeff_rescale]
  exact ⟨C (3/2) * D⁻¹, by rw [show exp ℚ + 1 + rescale (-1) (exp ℚ) = D from rfl,mul_assoc, PowerSeries.inv_mul_cancel _ hd, mul_one]⟩

theorem three_pow (n : ℕ) : (3:ℝ)^((2*n:ℝ)+3/2) = (3:ℝ)^(2*n+1)*Real.sqrt 3 := by
  rw [show (2*n:ℝ)+3/2 = ((2*n+1:ℕ):ℝ)+(1/2:ℝ) by push_cast; ring,
    Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]

noncomputable def rhs (n : ℕ) : ℝ :=
  (a n : ℝ) / (b n : ℝ) * (2 * Real.pi) ^ (2 * n + 1) /
        (((2 * n).factorial : ℝ) * (3 : ℝ) ^ ((2 * n : ℝ) + 3 / 2))

theorem rhs_zero : rhs 0 = Real.pi / (3*Real.sqrt 3) := by
  rw [rhs,three_pow]; norm_num [a,b,I,seq] <;> ring

theorem value_norm (n : ℕ) (h : (seq n).getD n 0 =
    -(3:ℚ)^(2*n+1) * (Polynomial.bernoulli (2*n+1)).eval (1/3) / ((2*n+1).factorial : ℚ)) :
    rhs n = (-1:ℝ)^(n+1) * (2*Real.pi)^(2*n+1) * (((Polynomial.bernoulli (2*n+1)).eval (1/3:ℚ) : ℚ):ℝ) /
       (Real.sqrt 3 * ((2*n+1).factorial:ℝ)) := by
  have hi : (a n:ℝ)/(b n:ℝ) = ((I n:ℚ):ℝ) := by rw [a,b,Rat.cast_def]
  rw [rhs,hi,three_pow,I,h]
  push_cast
  rw [pow_succ (-1:ℝ) n]
  field_simp <;> ring
end A047788Norm


namespace A047788Seq
open PowerSeries OMA.S_oeis_a047788
private noncomputable abbrev D := PowerSeries.exp ℚ + 1 + PowerSeries.rescale (-1) (PowerSeries.exp ℚ)
private lemma Dzero : coeff 0 D = 3 := by unfold D; rw [map_add,map_add,coeff_rescale,coeff_exp,coeff_one]; norm_num
private lemma Deven (i:ℕ) : coeff (2*(i+1)) D = 2 / ((2*(i+1)).factorial:ℚ) := by
  simp [D,coeff_rescale,coeff_one,pow_mul]; ring
private lemma Dodd (i:ℕ) : coeff (2*i+1) D = 0 := by
  simp [D,coeff_rescale,coeff_one,pow_succ,pow_mul]
private theorem pairs (f : ℕ → ℚ) (n:ℕ) :
    ∑ i ∈ Finset.range (2*n+1), f i = f 0 + ∑ i ∈ Finset.range n, (f (2*i+1) + f (2*(i+1))) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ (n:=n)]; ring_nf
private theorem len (n:ℕ) : (seq n).length = n+1 := by induction n with | zero => rfl | succ n ih => simp [seq,ih]

theorem coeff_eq_seq (F : PowerSeries ℚ)
    (hF : F * (PowerSeries.exp ℚ + 1 + PowerSeries.rescale (-1) (PowerSeries.exp ℚ)) = PowerSeries.C (3/2)) (n : ℕ) :
    coeff (2*n) F = (seq n).getD n 0 := by
  have hrec (m : ℕ) : 3 * coeff (2*m) F + (∑ j ∈ Finset.range m,
      (2/((2*(j+1)).factorial:ℚ))*coeff (2*m-2*(j+1)) F) = if 2*m=0 then 3/2 else 0 := by
    have H : D*F=C (3/2) := (mul_comm D F).trans hF
    have K := congrArg (fun G : PowerSeries ℚ => coeff (2*m) G) H
    change coeff (2*m) (D*F) = coeff (2*m) (C (3/2)) at K
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,pairs] at K
    simpa [Dzero,Dodd,Deven,coeff_C] using K
  suffices hh : ∀ k ≤ n, coeff (2*k) F = (seq n).getD k 0 by exact hh n le_rfl
  induction n with
  | zero =>
    intro k hk; obtain rfl : k=0 := by omega
    have H := hrec 0; norm_num [seq] at H ⊢; linarith
  | succ n ih =>
    intro k hk
    by_cases hl : k ≤ n
    · rw [seq,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [len]; omega),← List.getD_eq_getElem?_getD]; exact ih k hl
    · obtain rfl : k=n+1 := by omega
      rw [seq,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len]),len,Nat.sub_self]; simp only [List.getElem?_cons_zero,Option.getD_some]
      have H := hrec (n+1)
      rw [if_neg (by omega)] at H
      have HH : (∑ j ∈ Finset.range (n+1), (2/((2*(j+1)).factorial:ℚ))*coeff (2*(n+1)-2*(j+1)) F) = ∑ j ∈ Finset.range (n+1), (2/((2*(j+1)).factorial:ℚ))*(seq n).getD (n-j) 0 := by
        apply Finset.sum_congr rfl; intro j hj; rw [show 2*(n+1)-2*(j+1)=2*(n-j) by omega,ih (n-j) (by omega)]
      rw [HH] at H; linarith
end A047788Seq



namespace A047788Bern
open PowerSeries

noncomputable def B (t : ℚ) : PowerSeries ℚ :=
  mk fun k => (Polynomial.bernoulli k).eval t / (k.factorial : ℚ)

private theorem gen (t : ℚ) : B t * (exp ℚ - 1) = X * rescale t (exp ℚ) := by
  simpa [B, div_eq_inv_mul, Algebra.smul_def, mul_comm] using
    Polynomial.bernoulli_generating_function t

private theorem scalegen (t : ℚ) :
    rescale 3 (B t) * (exp ℚ ^ 3 - 1) = 3 * X * rescale (t*3) (exp ℚ) := by
  have h := congrArg (rescale (3:ℚ)) (gen t)
  simpa only [map_mul, map_sub, map_one, rescale_X, rescale_rescale,
    exp_pow_eq_rescale_exp, Nat.cast_ofNat, map_ofNat] using h

private theorem series (F : PowerSeries ℚ)
    (hF : F * (exp ℚ + 1 + rescale (-1) (exp ℚ)) = C (3/2)) :
    rescale 3 (B (2/3)) - rescale 3 (B (1/3)) = 2*(X*F) := by
  let E := exp ℚ
  have H2 := scalegen (2/3)
  have H1 := scalegen (1/3)
  norm_num only [show (2 / 3 : ℚ) * 3 = 2 by norm_num,
    show (1 / 3 : ℚ) * 3 = 1 by norm_num, rescale_one, RingHom.id_apply] at H1 H2
  have hpow : exp ℚ ^ 2 = rescale (2:ℚ) (exp ℚ) := by simpa using exp_pow_eq_rescale_exp (A := ℚ) 2
  rw [← hpow] at H2
  have hinv : exp ℚ * rescale (-1) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one
  have hh : 2*F*(E^2+E+1) = 3*E := by
    have htwo : (2 : PowerSeries ℚ) = C (R:=ℚ) 2 := by
      rw [C_eq_algebraMap]
      exact (map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 2).symm
    have hC : 2 * C (R:=ℚ) (3/2) = C 3 := by
      rw [htwo]
      have hm := (map_mul (algebraMap ℚ (PowerSeries ℚ)) (2:ℚ) (3/2)).symm
      rw [show (2:ℚ) * (3/2) = 3 by norm_num] at hm
      simpa only [C_eq_algebraMap] using hm
    have hthree : (3 : PowerSeries ℚ) = C (R:=ℚ) 3 := by
      rw [C_eq_algebraMap]
      exact (map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 3).symm
    have hcE : exp ℚ * C (R:=ℚ) (3/2) * 2 = 3 * exp ℚ := by
      calc
        exp ℚ * C (R:=ℚ) (3/2) * 2 = exp ℚ * (2 * C (R:=ℚ) (3/2)) := by ring
        _ = exp ℚ * C 3 := by rw [hC]
        _ = exp ℚ * (3 : PowerSeries ℚ) := by rw [hthree]
        _ = 3 * exp ℚ := by ring
    dsimp [E]
    linear_combination 2 * exp ℚ * hF - 2*F*hinv + hcE
  have hne : E^3 - 1 ≠ 0 := by
    intro h
    have g := congrArg (coeff 1) h
    norm_num [E, exp_pow_eq_rescale_exp, coeff_exp] at g
  apply mul_right_cancel₀ hne
  change _ * (E^3 - 1) = _ * (E^3 - 1)
  change _ * (E^3 - 1) = 3*X*E^2 at H2
  change _ * (E^3 - 1) = 3*X*E at H1
  linear_combination H2 - H1 - X*(E-1)*hh

theorem even_coeff (F : PowerSeries ℚ)
    (hF : F * (exp ℚ + 1 + rescale (-1) (exp ℚ)) = C (3/2)) (n : ℕ) :
    coeff (2*n) F = -(3:ℚ)^(2*n+1) * (Polynomial.bernoulli (2*n+1)).eval (1/3) /
      ((2*n+1).factorial : ℚ) := by
  have h := congrArg (coeff (2*n+1)) (series F hF)
  rw [two_mul (X * F), map_sub, map_add, coeff_succ_X_mul, coeff_rescale, coeff_rescale] at h
  simp only [B, coeff_mk] at h
  have href := Polynomial.bernoulli_eval_one_sub (2*n+1) (1/3)
  rw [show (1-1/3:ℚ)=2/3 by norm_num, pow_succ, pow_mul] at href
  norm_num at href
  rw [href] at h
  linear_combination (norm := ring) -h/2
end A047788Bern


namespace A047788Eval
open OMA.S_oeis_a047788

lemma chi3_sine (k : ℕ) :
    chi3 k = (2 / Real.sqrt 3) * Real.sin (2 * Real.pi * k / 3) := by
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have he : (k : ℝ) = ((k % 3 : ℕ) : ℝ) + 3 * ((k / 3 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 3).symm
  have ha : 2 * Real.pi * (k:ℝ) / 3 = 2 * Real.pi * ((k%3:ℕ):ℝ) / 3 + ((k/3:ℕ):ℝ) * (2 * Real.pi) := by
    nth_rw 1 [he]; ring
  rw [ha, Real.sin_add_nat_mul_two_pi]
  have h₁ : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h₂ : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub, h₁]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  rcases hr with h|h|h
  · simp [chi3, h]
  · simp [chi3, h, h₁]
  · simp [chi3, h, h₂]

/-- The literal positive-index series expressed in the root's Bernoulli normalization. -/
theorem value (n : ℕ) (hn : 0 < n) :
    HasSum (fun k : ℕ => chi3 (k+1) / ((k+1 : ℝ)^(2*n+1)))
      (((-1:ℝ)^(n+1) * (2*Real.pi)^(2*n+1) *
        (((Polynomial.bernoulli (2*n+1)).eval (1/3:ℚ):ℚ):ℝ)) /
        (Real.sqrt 3 * ((2*n+1).factorial : ℝ))) := by
  let P := Polynomial.bernoulli (2*n+1)
  have hcast : (P.map (algebraMap ℚ ℝ)).eval (1/3:ℝ) = ((P.eval (1/3:ℚ):ℚ):ℝ) := by
    simpa using Polynomial.eval_map_apply (p:=P) (f:=algebraMap ℚ ℝ) (1/3:ℚ)
  have H := (hasSum_one_div_nat_pow_mul_sin (k:=n) hn.ne' (x:=1/3) (by constructor <;> norm_num)).mul_left (2 / Real.sqrt 3)
  have Hscaled : HasSum (fun k : ℕ => chi3 k / (k:ℝ)^(2*n+1))
      (((-1:ℝ)^(n+1) * (2*Real.pi)^(2*n+1) *
        (((Polynomial.bernoulli (2*n+1)).eval (1/3:ℚ):ℚ):ℝ)) /
        (Real.sqrt 3 * ((2*n+1).factorial : ℝ))) := by
    have heq : ∀ k : ℕ,
        chi3 k / (k:ℝ)^(2*n+1) =
          (2 / Real.sqrt 3) * (1 / (k:ℝ)^(2*n+1) *
            Real.sin (2 * Real.pi * (k:ℝ) * (1/3))) := by
      intro k
      rw [chi3_sine]
      ring
    have H' := H.congr_fun (fun k => heq k)
    rw [show ((Polynomial.bernoulli (2*n+1)).map (algebraMap ℚ ℝ)).eval (1/3:ℝ) = _ from hcast] at H'
    convert! H' using 1 <;> ring
  simp_rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  apply (hasSum_nat_add_iff (f:=fun k : ℕ => chi3 k/(k:ℝ)^(2*n+1)) 1).2
  have hz : chi3 0 = 0 := rfl
  simpa only [Finset.sum_range_one, hz, zero_div, add_zero, Nat.cast_one] using Hscaled

end A047788Eval


open OMA.S_oeis_a047788
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a047788.main := by
  intro n
  change Tendsto _ atTop (𝓝 (A047788Norm.rhs n))
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [A047788Norm.rhs_zero]
    have hp : (fun N : ℕ => A047788Zero.part N) =
        (fun N : ℕ => ∑ k ∈ Finset.range N,
          chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * 0 + 1))) := by
      funext N
      simp only [A047788Zero.part]
      apply Finset.sum_congr rfl
      intro k hk
      simp [A047788Zero.psi, chi3]
    rw [← hp]
    simpa only [Nat.mul_zero,Nat.zero_add,pow_one] using A047788Zero.partial_zero
  · obtain ⟨F,hF⟩ := A047788Norm.exists_F
    have hc := (A047788Seq.coeff_eq_seq F hF n).symm.trans (A047788Bern.even_coeff F hF n)
    rw [A047788Norm.value_norm n hc]
    exact (A047788Eval.value n hn).tendsto_sum_nat
