import OMAStatements.S_oeis_a332918

namespace OMA.A332918
open OMA.S_oeis_a332918 PowerSeries

private structure Model where
  p0 : ℤ
  p1 : ℤ
  p2 : ℤ
  p3 : ℤ
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  deriving DecidableEq

private def Model.eval (v : Model) (n : ℕ) : ℤ :=
  2^n * (v.p0 + v.p1*n + v.p2*n^2 + v.p3*n^3) + (v.q0 + v.q1*n + v.q2*n^2)

private def Model.shift (v : Model) : Model :=
  ⟨2*(v.p0+v.p1+v.p2+v.p3), 2*(v.p1+2*v.p2+3*v.p3), 2*(v.p2+3*v.p3),
    2*v.p3, v.q0+v.q1+v.q2, v.q1+2*v.q2, v.q2⟩

private def Model.add (v w : Model) : Model :=
  ⟨v.p0+w.p0, v.p1+w.p1, v.p2+w.p2, v.p3+w.p3, v.q0+w.q0, v.q1+w.q1, v.q2+w.q2⟩

private theorem eval_shift (v : Model) (n : ℕ) : v.shift.eval n = v.eval (n+1) := by
  simp only [Model.shift, Model.eval, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℤ)]
  ring

private theorem eval_add (v w : Model) (n : ℕ) : (v.add w).eval n = v.eval n + w.eval n := by
  simp only [Model.add, Model.eval]
  ring

-- Coefficients of twelve times the count, grouped by their live masks.
private def models : List (List ℕ × Model) :=
  [([1, 273, 545, 4369, 6817, 5457, 4641, 13649, 15009], ⟨-498, 331, -72, 8, 480, 72, -48⟩),
   ([530, 290, 8786, 9506, 10770, 8610, 10834, 9634], ⟨267, -120, 24, 0, -228, -84, 24⟩),
   ([5202, 6786, 5442, 6306, 13394, 14978, 13634, 14498], ⟨168, -72, 18, 0, -156, -30, 6⟩),
   ([10308, 9348], ⟨-18, 24, 0, 0, 36, 0, 0⟩),
   ([9636, 10836, 10840, 9640, 9632, 10832], ⟨24, -24, 12, 0, -12, 24, 12⟩),
   ([9380, 13636, 14500, 9604, 10820, 13396, 14980, 10324, 10328, 13400, 14984, 10824, 9608, 13640, 14504, 9384, 9376, 13632, 14496, 9600, 10816, 13392, 14976, 10320], ⟨0, 6, 6, 0, 12, 12, 0⟩),
   ([14466, 13378], ⟨78, -30, 12, 0, -72, 0, 0⟩),
   ([8260, 10244, 9220, 8324, 14340, 12356, 12420, 13316, 13320, 12424, 12360, 14344, 14336, 12352, 12416, 13312], ⟨0, 18, 0, 0, 12, 0, 0⟩),
   ([8, 8200, 8192], ⟨12, 0, 0, 0, 0, 0, 0⟩),
   ([1160, 9352, 10312, 2120, 2112, 10304, 1152, 9344], ⟨0, 12, 0, 0, 12, 0, 0⟩),
   ([13380, 14468, 14472, 13384, 13376, 14464], ⟨-12, 24, 0, 0, 24, 0, 0⟩),
   ([8328, 136, 9224, 1032, 10248, 8264, 2056, 72, 8256, 64, 2048, 10240, 1024, 9216, 8320, 128], ⟨12, 6, 0, 0, 0, 0, 0⟩),
   ([12452, 10760, 8280, 13572, 14852, 8360, 9480, 12372, 12376, 9472, 14856, 8352, 13576, 8272, 12456, 10752, 12448, 13568, 14848, 12368], ⟨24, 0, 6, 0, -12, 0, 0⟩),
   ([8196, 12292, 12296, 12288], ⟨12, 12, 0, 0, 0, 0, 0⟩),
   ([0], ⟨0, 0, 0, 0, 0, 0, 0⟩)]

private def table : List (ℕ × Model) :=
  models.flatMap fun (ss, v) => ss.map fun s => (s, v)

private def model (s : ℕ) : Model := (table.lookup s).getD ⟨0,0,0,0,0,0,0⟩
private def states : List ℕ := table.map Prod.fst
private def next (s k : ℕ) : ℕ := follow (moves k) s

private def valid (s : ℕ) : Prop :=
  next s 0 ∈ states ∧ next s 1 ∈ states ∧ next s 2 ∈ states ∧ next s 3 ∈ states ∧
  (model s).eval 2 = 12 * (count 2 s : ℤ) ∧
  (model s).shift =
    (((model (next s 0)).add (model (next s 1))).add (model (next s 2))).add (model (next s 3))

private instance (s : ℕ) : Decidable (valid s) := by unfold valid; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certificate : states.all (fun s => decide (valid s)) = true := by
  decide

private theorem count_model (n s : ℕ) (hn : 2 ≤ n) (hs : s ∈ states) :
    (model s).eval n = 12 * (count n s : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  clear hn
  induction k generalizing s with
  | zero => exact ((of_decide_eq_true (List.all_eq_true.mp certificate s hs) : valid s)).2.2.2.2.1
  | succ k ih =>
    obtain ⟨h0,h1,h2,h3,_,he⟩ := (of_decide_eq_true (List.all_eq_true.mp certificate s hs) : valid s)
    change (model s).eval (k + 2 + 1) = 12 * (count (k + 2 + 1) s : ℤ)
    rw [← eval_shift, he]
    simp only [eval_add, ih _ h0, ih _ h1, ih _ h2, ih _ h3]
    conv_rhs => rw [count]
    push_cast
    unfold next
    ring

private def p (x : ℚ) : ℚ := (8*x^3-72*x^2+331*x-498)/12
private def err (n : ℕ) : ℚ := (-4*(n : ℚ)^2+6*n+40)/2^n

private theorem mean_formula (n : ℕ) (hn : 2 ≤ n) : mean n = p n + err n := by
  have h := count_model n 1 hn (by decide)
  have hmodel : model 1 = ⟨-498,331,-72,8,480,72,-48⟩ := by decide
  rw [hmodel] at h
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast [Model.eval] at hq
  unfold mean p err
  field_simp
  linarith only [hq]


-- After length eleven the correction is negative and smaller than a quarter.
-- Its sign determines the rounding at the half-integer values of the cubic.
private theorem err_bounds (n : ℕ) (hn : 11 ≤ n) : -(1/4 : ℚ) < err n ∧ err n < 0 := by
  have lower (k : ℕ) : 4*((k+11 : ℕ) : ℚ)^2 - 6*(k+11 : ℕ) - 40 < (2:ℚ)^(k+11)/4 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 11 = (k+11)+1 by omega, pow_succ (2 : ℚ) (k+11), Nat.cast_add, Nat.cast_one]
      push_cast at ih ⊢
      nlinarith [sq_nonneg (k : ℚ), Nat.cast_nonneg (α := ℚ) k]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+11 := ⟨n-11, by omega⟩
  have h := lower k
  have hp : 0 < (2:ℚ)^(k+11) := by positivity
  unfold err
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith
  · refine div_neg_of_neg_of_pos ?_ hp
    push_cast
    nlinarith [sq_nonneg (k : ℚ), Nat.cast_nonneg (α := ℚ) k]

private def r (n : ℕ) : ℤ :=
  4*(n.choose 3 : ℤ) - 8*(n.choose 2 : ℤ) + 22*n + ((n : ℤ)-1)/4 - 41

private def residue (n : ℕ) : ℤ := ((n : ℤ)-1)%4

private theorem poly_rounding (n : ℕ) (hn : 11 ≤ n) :
    p n = (r n : ℚ) + ((residue n : ℚ)-1)/4 := by
  have hc := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
    Nat.factorial_zero, mul_one, Nat.sub_zero] at hc
  have hcq := congrArg (fun v : ℕ => (v : ℚ)) hc
  have h2 : 2 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  push_cast [Nat.cast_sub h2, Nat.cast_sub h1] at hcq
  have hd : 4 * (((n : ℤ)-1)/4) + residue n = (n : ℤ)-1 := by
    unfold residue
    omega
  have hdq := congrArg (fun z : ℤ => (z : ℚ)) hd
  push_cast at hdq
  unfold p r
  push_cast
  rw [Nat.cast_choose_two]
  linarith only [hcq, hdq]

private theorem a_large (n : ℕ) (hn : 11 ≤ n) : a n = r n := by
  rw [a, if_neg (by omega), round_eq_iff, mean_formula n (by omega), poly_rounding n hn]
  have hb := err_bounds n hn
  have hr : 0 ≤ residue n ∧ residue n ≤ 3 := by unfold residue; omega
  have hr0 : (0:ℚ) ≤ (residue n : ℚ) := by exact_mod_cast hr.1
  have hr3 : (residue n : ℚ) ≤ 3 := by exact_mod_cast hr.2
  constructor <;> linarith [hb.1, hb.2]

private theorem a_rat (n : ℕ) (hn : 11 ≤ n) :
    (a n : ℚ) = p n - ((residue n : ℚ)-1)/4 := by
  rw [a_large n hn, poly_rounding n hn]
  ring

private theorem residue_period (n : ℕ) : residue (n+4) = residue n := by
  unfold residue
  push_cast
  omega

private theorem recurrence (n : ℕ) (hn : 17 ≤ n) :
    a n = 3*a (n-1)-3*a (n-2)+a (n-3)+a (n-4)-3*a (n-5)+3*a (n-6)-a (n-7) := by
  by_cases h : n = 17
  · subst n
    norm_num [a, mean_formula, p, err, round_eq]
  have hn' : 18 ≤ n := by omega
  have hsub (k : ℕ) (hk : k ≤ 7) : ((n-k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) :=
    Nat.cast_sub (by omega)
  have hperiod (k : ℕ) (hk : k ≤ 3) : residue (n-k) = residue (n-(k+4)) := by
    conv_lhs => rw [show n-k = (n-(k+4))+4 by omega, residue_period]
  have hzero : residue n = residue (n-4) := by simpa using hperiod 0 (by decide)
  apply (Int.cast_injective (α := ℚ))
  push_cast
  rw [a_rat n (by omega), a_rat (n-1) (by omega), a_rat (n-2) (by omega),
    a_rat (n-3) (by omega), a_rat (n-4) (by omega), a_rat (n-5) (by omega),
    a_rat (n-6) (by omega), a_rat (n-7) (by omega), hzero,
    hperiod 1 (by decide), hperiod 2 (by decide), hperiod 3 (by decide)]
  simp only [p, hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide),
    hsub 4 (by decide), hsub 5 (by decide), hsub 6 (by decide), hsub 7 (by decide),
    Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem generating :
    (1-X)^4*(1+X)*(1+X^2)*series = X^3*(8-8*X+5*X^2+4*X^3-5*X^4+
    13*X^5-3*X^6+2*X^7-X^8+3*X^10-4*X^11+3*X^12-X^13) := by
  calc
    _ = series - 3 • (X^1*series) + 3 • (X^2*series) - X^3*series -
        X^4*series + 3 • (X^5*series) - 3 • (X^6*series) + X^7*series := by
      simp only [nsmul_eq_mul]
      ring
    _ = 8 • (X^3 : ℤ⟦X⟧) - 8 • X^4 + 5 • X^5 + 4 • X^6 - 5 • X^7 +
        13 • X^8 - 3 • X^9 + 2 • X^10 - X^11 + 3 • X^13 - 4 • X^14 + 3 • X^15 - X^16 := by
      ext n
      simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul', coeff_X_pow,
        series, coeff_mk]
      simp only [nsmul_eq_mul]
      by_cases hn : 17 ≤ n
      · have h := recurrence n hn
        have hle (j : ℕ) (hj : j ≤ 7) : j ≤ n := by omega
        have hne (j : ℕ) (hj : j ≤ 16) : n ≠ j := by omega
        simp only [hle 1 (by decide), hle 2 (by decide), hle 3 (by decide),
          hle 4 (by decide), hle 5 (by decide), hle 6 (by decide), hle 7 (by decide),
          if_true, hne 3 (by decide), hne 4 (by decide), hne 5 (by decide),
          hne 6 (by decide), hne 7 (by decide), hne 8 (by decide), hne 9 (by decide),
          hne 10 (by decide), hne 11 (by decide), hne 13 (by decide),
          hne 14 (by decide), hne 15 (by decide), hne 16 (by decide), if_false]
        norm_num
        linarith only [h]
      · interval_cases n <;> norm_num [a, mean_formula, p, err, round_eq]
    _ = _ := by
      simp only [nsmul_eq_mul]
      ring

end OMA.A332918

theorem OMA.solution : type_of% @OMA.S_oeis_a332918.main :=
  ⟨OMA.A332918.recurrence, OMA.A332918.generating⟩
