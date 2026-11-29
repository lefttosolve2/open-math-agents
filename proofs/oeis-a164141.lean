import OMAStatements.S_oeis_a164141

-- Problem: A164141: Binary strings with equally many 001 and 010 substrings.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a164141.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A164141

noncomputable section
open MvPowerSeries
open OMA.S_oeis_a164141

abbrev S := MvPowerSeries Bool ℚ
noncomputable abbrev u : S := X false
noncomputable abbrev v : S := X true
noncomputable abbrev z : S := u*v

def ix (n k : ℕ) : Bool →₀ ℕ := Finsupp.single false n + Finsupp.single true k

def eu (i : Bool) (f : S) : S := X i * pderiv ℚ i f

def vert (f : S) : S := eu true f - eu false f

def cost (a b c : Bool) : ℕ :=
  if a = false ∧ b = false ∧ c = true then 2 else
  if a = false ∧ b = true ∧ c = false then 0 else 1

def score (a b : Bool) : List Bool → ℕ
  | [] => 0
  | c :: cs => cost a b c + score b c cs

/-- The cost of each transition is one plus its signed pattern increment. -/
theorem score_counts (a b : Bool) (l : List Bool) :
    score a b l + cnt010 (a :: b :: l) = l.length + cnt001 (a :: b :: l) := by
  induction l generalizing a b with
  | nil => simp [score, cnt001, cnt010]
  | cons c cs ih =>
    specialize ih b c
    cases a <;> cases b <;> cases c <;>
      simp only [score, cost, cnt001.eq_1, cnt010.eq_1, List.length_cons,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_self,
        and_true, if_true, if_false] at * <;> omega

theorem pad_counts (l : List Bool) :
    cnt001 (true :: true :: l) = cnt001 l ∧ cnt010 (true :: true :: l) = cnt010 l := by
  cases l with
  | nil => decide
  | cons a l =>
    cases l with
    | nil => cases a <;> decide
    | cons b l => simp only [cnt001.eq_1, cnt010.eq_1, Bool.true_eq_false, false_and,
        if_false, zero_add, and_self]

def hist (a b : Bool) (n k : ℕ) : ℚ :=
  ∑ f : Fin n → Bool, if score a b ((List.finRange n).map f) = k then 1 else 0

theorem hist_diag (n : ℕ) : hist true true n n = (a164141Z n : ℚ) := by
  classical
  have h (f : Fin n → Bool) :
      score true true ((List.finRange n).map f) = n ↔
        cnt001 ((List.finRange n).map f) = cnt010 ((List.finRange n).map f) := by
    have e := score_counts true true ((List.finRange n).map f)
    have p := pad_counts ((List.finRange n).map f)
    rw [p.1, p.2, List.length_map, List.length_finRange] at e
    omega
  simp [hist, h, a164141Z, a164141, Finset.sum_boole]

theorem hist_zero (a b : Bool) (k : ℕ) :
    hist a b 0 k = if k = 0 then 1 else 0 := by
  classical
  simp [hist, score, eq_comm]

/-- Split a word into its first bit and its remaining bits. -/
theorem hist_succ (a b : Bool) (n k : ℕ) :
    hist a b (n+1) k = ∑ c : Bool,
      if cost a b c ≤ k then hist b c n (k-cost a b c) else 0 := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  unfold hist
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : cost a b c ≤ k
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro f _
    change (if score a b ((List.finRange (n+1)).map (Fin.cons c f)) = k then _ else _) = _
    simp only [List.finRange_succ, List.map_cons, Fin.cons_zero, List.map_map,
      Function.comp_def, Fin.cons_succ, score]
    have he (w : ℕ) : cost a b c + w = k ↔ w = k - cost a b c := by omega
    simp only [he]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f _
    change (if score a b ((List.finRange (n+1)).map (Fin.cons c f)) = k then _ else _) = 0
    simp only [List.finRange_succ, List.map_cons, Fin.cons_zero, score]
    exact if_neg (by omega)

def series (a b : Bool) : S := fun m => hist a b (m false) (m true)

theorem ix_low (n k : ℕ) : ix n k false = n := by simp [ix]
theorem ix_high (n k : ℕ) : ix n k true = k := by simp [ix]

theorem ix_eta (m : Bool →₀ ℕ) : ix (m false) (m true) = m := by
  ext i
  cases i <;> simp [ix]

theorem ix_le (i j n k : ℕ) : ix i j ≤ ix n k ↔ i ≤ n ∧ j ≤ k := by
  constructor
  · intro h
    exact ⟨by simpa [ix] using h false, by simpa [ix] using h true⟩
  · rintro ⟨h₁,h₂⟩ b
    cases b <;> simpa [ix]

theorem shift_xy (f : S) (i j n k : ℕ) :
    coeff (ix n k) ((u^i*v^j)*f) =
      if i ≤ n ∧ j ≤ k then coeff (ix (n-i) (k-j)) f else 0 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  change coeff _ (monomial (ix i j) 1 * f) = _
  have he : ix n k - ix i j = ix (n-i) (k-j) := by
    ext b
    cases b <;> simp [ix]
  simp only [coeff_monomial_mul, ix_le, he, one_mul]

theorem coeff_series (a b : Bool) (n k : ℕ) :
    coeff (ix n k) (series a b) = hist a b n k := by
  change hist a b (ix n k false) (ix n k true) = _
  rw [ix_low, ix_high]

/-- The four continuation series satisfy the transition equations. -/
theorem state_eq (a b : Bool) :
    series a b = 1 + (u^1*v^cost a b false)*series b false +
      (u^1*v^cost a b true)*series b true := by
  classical
  ext m
  rw [← ix_eta m]
  generalize m false = n
  generalize m true = k
  rw [map_add, map_add, coeff_one, shift_xy, shift_xy, coeff_series]
  have hi : ix n k = 0 ↔ n = 0 ∧ k = 0 := by
    constructor
    · intro h
      exact ⟨by simpa [ix] using congrArg (fun d : Bool →₀ ℕ => d false) h,
        by simpa [ix] using congrArg (fun d : Bool →₀ ℕ => d true) h⟩
    · rintro ⟨rfl,rfl⟩
      simp [ix]
  cases n with
  | zero => simp [hist_zero, hi]
  | succ n =>
    rw [hist_succ]
    simp [hi, coeff_series, add_comm]

def num {R : Type*} [CommRing R] (p t : R) : R :=
  p^2 * (p*t^2*(t*(t-2)+1)+t*(t-1))+1

def den {R : Type*} [CommRing R] (p t : R) : R :=
  p*(p*(p*(p*t^3*(t*(2-t)-1)+t^2*(2-2*t))+t*(t-1))-2*t)+1

def cert {R : Type*} [CommRing R] (p t : R) : R :=
  p^3*(p*(p*(p*(p*(p*(p*t^8*(t*(8*t-16)+8)+t^7*(t*(40-20*t)-20))+
    t^6*(t*(24*t-40)+16))+t^5*(t*(28-26*t)-2))+t^4*(t*(20*t-14)-6))+
    t^3*(t*(4-10*t)+6))+t^2*(t*(4*t-2)-2))

/-- The last row of the adjugate eliminates the three other states. -/
theorem rational_eq : den u v * series true true = num u v := by
  have h₀ := state_eq false false
  have h₁ := state_eq false true
  have h₂ := state_eq true false
  have h₃ := state_eq true true
  norm_num [cost] at h₀ h₁ h₂ h₃
  unfold den num
  linear_combination (norm := ring)
    (u^2*v^2)*h₀ + (u^2*(u*v^3*(v-1)+v^2))*h₁ +
      (u*(-u*v^2+v))*h₂ + (u*(u*(u*v^2*(1-v)-v)-v)+1)*h₃

theorem den_const : constantCoeff (den u v) ≠ 0 := by simp [den]

theorem den_nonzero : den u v ≠ 0 := fun h => den_const (by rw [h, map_zero])

theorem series_rat : series true true = num u v * (den u v)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq den_const, mul_comm]
  exact rational_eq

theorem eu_quot (i : Bool) (b q : S) (hq : constantCoeff q ≠ 0) :
    q^2 * eu i (b*q⁻¹) = q*eu i b - b*eu i q := by
  have hi := MvPowerSeries.mul_inv_cancel q hq
  simp only [eu, Derivation.leibniz, smul_eq_mul, pderiv_inv']
  linear_combination (norm := ring)
    (X i * (q*pderiv ℚ i b - b*(q*q⁻¹+1)*pderiv ℚ i q)) * hi

theorem vert_quot (b q : S) (hq : constantCoeff q ≠ 0) :
    q^2 * vert (b*q⁻¹) = q*vert b - b*vert q := by
  unfold vert
  linear_combination eu_quot true b q hq - eu_quot false b q hq

theorem coeff_euler_all (i : Bool) (f : S) (m : Bool →₀ ℕ) :
    coeff m (eu i f) = (m i : ℚ) * coeff m f := by
  classical
  unfold eu
  rw [X_def, coeff_monomial_mul]
  by_cases h : Finsupp.single i 1 ≤ m
  · rw [if_pos h, one_mul, coeff_pderiv, tsub_add_cancel_of_le h]
    have hi : 1 ≤ m i := by simpa using h i
    simp [Finsupp.tsub_apply, Nat.cast_sub hi, mul_comm]
  · rw [if_neg h]
    have hz : m i = 0 := by
      by_contra hn
      apply h
      intro j
      by_cases hj : j = i
      · subst j
        simp [Nat.one_le_iff_ne_zero, hn]
      · simp [Finsupp.single_eq_of_ne hj]
    simp [hz]

theorem euler_comm (f : S) : eu false (vert f) = vert (eu false f) := by
  ext m
  simp only [vert, coeff_euler_all, map_sub]
  ring

/-- The logarithmic derivative has zero diagonal, including the constant term. -/
theorem logder_diag (q : S) (hq : constantCoeff q ≠ 0) (n : ℕ) :
    coeff (ix n n) (vert q*q⁻¹) = 0 := by
  have hne : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  have he : eu false (vert q*q⁻¹) = vert (eu false q*q⁻¹) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    rw [eu_quot _ _ _ hq, vert_quot _ _ hq, euler_comm]
    ring
  have h := congrArg (coeff (R := ℚ) (ix n n)) he
  simp only [vert, coeff_euler_all, map_sub, ix_low, ix_high, sub_self] at h
  cases n with
  | zero =>
    have h0 : ix 0 0 = 0 := by simp [ix]
    rw [h0, coeff_zero_eq_constantCoeff, map_mul]
    suffices constantCoeff (vert q) = 0 by rw [this, zero_mul]
    rw [← coeff_zero_eq_constantCoeff]
    simp only [vert, map_sub, coeff_euler_all, Finsupp.zero_apply, Nat.cast_zero, zero_mul, sub_self]
  | succ n => exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem coeff_vert_diag (n : ℕ) (f : S) :
    MvPowerSeries.coeff (ix n n) (vert f) = 0 := by
  simp [vert, coeff_euler_all, ix_low, ix_high]

theorem diag_shift (n i : ℕ) (hi : i ≤ n) (f : S) :
    MvPowerSeries.coeff (ix n n) (z ^ i * f) =
      MvPowerSeries.coeff (ix (n - i) (n - i)) f := by
  have h : ix n n = ix i i + ix (n-i) (n-i) := by
    ext b
    cases b <;> simp [ix_low, ix_high] <;> omega
  rw [h]
  change MvPowerSeries.coeff _ ((u * v)^i * f) = _
  rw [mul_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, one_mul]
  exact (MvPowerSeries.coeff_add_monomial_mul (ix i i) (ix (n-i) (n-i)) f 1).trans
    (one_mul _)

def polyP {R : Type*} [CommRing R] (x : R) : R :=
  1 - 4*x + 8*x^2 - 14*x^3 + 19*x^4 - 22*x^5 + 20*x^6 - 8*x^7

def polyS {R : Type*} [CommRing R] (x : R) : R :=
  1 - 5*x + 7*x^2 - 15*x^3 + 36*x^4 - 40*x^5 + 32*x^6 - 16*x^7

def polyJ {R : Type*} [CommRing R] (x : R) : R :=
  1 - x + x^2 - 13*x^3 + 18*x^4 - 12*x^5 + 8*x^6

def weightedTerm (i : ℕ) (c : ℚ) (f : S) : S :=
  MvPowerSeries.C c * (z ^ i * f)

theorem diag_weighted (n i : ℕ) (c : ℚ) (f : S) (hi : i ≤ n) :
    MvPowerSeries.coeff (ix n n) (weightedTerm i c f) =
      c * MvPowerSeries.coeff (ix (n-i) (n-i)) f := by
  rw [weightedTerm, MvPowerSeries.coeff_C_mul, diag_shift n i hi]

theorem diag_one_of_pos (n : ℕ) (hn : 0 < n) :
    MvPowerSeries.coeff (ix n n) (1 : S) = 0 := by
  rw [MvPowerSeries.coeff_one, if_neg]
  intro h
  have hh := congrArg (fun d : Bool →₀ ℕ => d false) h
  simp [ix_low, Nat.ne_of_gt hn] at hh

/-- Extract the coefficient with length and cost both equal to the given index. -/
theorem diagonal_finish (f : S)
    (hf : ∀ n : ℕ, MvPowerSeries.coeff (ix n n) f =
      (OMA.S_oeis_a164141.a164141Z n : ℚ))
    (he : ∀ n : ℕ, MvPowerSeries.coeff (ix n n)
      (polyP z * eu false f + polyS z * f - polyJ z) = 0)
    (n : ℕ) (hn : 7 ≤ n) :
    ((n : ℤ) + 1) * OMA.S_oeis_a164141.a164141Z n
      + (-(4 * (n : ℤ)) - 1) * OMA.S_oeis_a164141.a164141Z (n - 1)
      + (8 * (n : ℤ) - 9) * OMA.S_oeis_a164141.a164141Z (n - 2)
      + (-(14 * (n : ℤ)) + 27) * OMA.S_oeis_a164141.a164141Z (n - 3)
      + (19 * (n : ℤ) - 40) * OMA.S_oeis_a164141.a164141Z (n - 4)
      + 2 * (-(11 * (n : ℤ)) + 35) * OMA.S_oeis_a164141.a164141Z (n - 5)
      + 4 * (5 * (n : ℤ) - 22) * OMA.S_oeis_a164141.a164141Z (n - 6)
      + 8 * (-(n : ℤ) + 5) * OMA.S_oeis_a164141.a164141Z (n - 7) = 0 := by
  have expand : polyP z * eu false f + polyS z * f - polyJ z =
      (weightedTerm 0 1 (eu false f) + weightedTerm 1 (-4) (eu false f)
        + weightedTerm 2 8 (eu false f) + weightedTerm 3 (-14) (eu false f)
        + weightedTerm 4 19 (eu false f) + weightedTerm 5 (-22) (eu false f)
        + weightedTerm 6 20 (eu false f) + weightedTerm 7 (-8) (eu false f))
      + (weightedTerm 0 1 f + weightedTerm 1 (-5) f + weightedTerm 2 7 f
        + weightedTerm 3 (-15) f + weightedTerm 4 36 f + weightedTerm 5 (-40) f
        + weightedTerm 6 32 f + weightedTerm 7 (-16) f)
      - (weightedTerm 0 1 1 + weightedTerm 1 (-1) 1 + weightedTerm 2 1 1
        + weightedTerm 3 (-13) 1 + weightedTerm 4 18 1 + weightedTerm 5 (-12) 1
        + weightedTerm 6 8 1) := by
    simp only [polyP, polyS, polyJ, weightedTerm, map_ofNat, map_one, map_neg]
    ring
  have h := he n
  rw [expand] at h
  simp (disch := omega) only [map_add, map_sub, diag_weighted, coeff_euler_all, ix_low,
    diag_one_of_pos, hf, Nat.sub_zero, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, add_zero, sub_zero, one_mul] at h
  qify
  linear_combination h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cert_poly :
    polyP z * (den u v * eu false (num u v) - num u v * eu false (den u v))
      + polyS z * num u v * den u v - polyJ z * (den u v)^2 =
    den u v * vert (cert u v) - cert u v * vert (den u v)
      + (2*z - 4*z^3) * vert (den u v) * den u v := by
  have hc (i : Bool) (n : ℕ) [n.AtLeastTwo] :
      pderiv ℚ i (OfNat.ofNat n : S) = 0 := (pderiv ℚ i).map_natCast n
  norm_num [hc, polyP, polyS, polyJ, vert, eu, num, den, cert, z, u, v,
    Derivation.leibniz, smul_eq_mul, pderiv_pow, pderiv_X_of_ne]
  ring

/-- The differential identity after division by the square of the denominator. -/
theorem cert_rat :
    polyP z * eu false (num u v * (den u v)⁻¹)
      + polyS z * (num u v * (den u v)⁻¹) - polyJ z =
    vert (cert u v * (den u v)⁻¹)
      + (2*z-4*z^3)*(vert (den u v)*(den u v)⁻¹) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 den_nonzero)
  linear_combination (norm := ring)
    polyP z * eu_quot false (num u v) (den u v) den_const
    - vert_quot (cert u v) (den u v) den_const + cert_poly
    + (den u v * (polyS z * num u v - (2*z-4*z^3)*vert (den u v))) *
      MvPowerSeries.mul_inv_cancel (den u v) den_const

theorem diag_log_shift (i n : ℕ) : coeff (ix n n)
    ((z ^ i) * (vert (den u v) * (den u v)⁻¹)) = 0 := by
  change coeff (ix n n) (((u * v)^i)*_) = 0
  rw [mul_pow, shift_xy]
  simp [logder_diag (den u v) den_const]

theorem ode_diag (n : ℕ) : coeff (ix n n)
    (polyP z * eu false (series true true) + polyS z * series true true - polyJ z) = 0 := by
  rw [series_rat, cert_rat, map_add]
  rw [coeff_vert_diag, zero_add]
  let k := vert (den u v) * (den u v)⁻¹
  change coeff (ix n n) ((2*z - 4*z^3) * k) = 0
  have hx : (2*z-4*z^3)*k =
      C (2 : ℚ) * (z^1*k) - C (4 : ℚ) * (z^3*k) := by
    simp only [map_ofNat, pow_one]
    ring
  rw [hx, map_sub, coeff_C_mul, coeff_C_mul]
  simp only [k, diag_log_shift, mul_zero, sub_zero]

end
end A164141

open A164141 in
theorem OMA.solution : type_of% @OMA.S_oeis_a164141.main := by
  exact diagonal_finish (series true true)
    (fun n => (coeff_series true true n n).trans (hist_diag n)) ode_diag
