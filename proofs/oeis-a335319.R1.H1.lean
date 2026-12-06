import OMAReductions.R_oeis_a335319_R1
open scoped BigOperators
open Finset

private def hExps : List ℤ := [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
private def ex (s : ℕ) : ℤ := hExps[s]?.getD 0

private def hEval {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | c::cs => c + x * hEval x cs

private def hAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::hAdd as bs

private def hScale (a : ℚ) (p : List ℚ) : List ℚ := p.map (a * ·)
private def hShift (n : ℕ) (p : List ℚ) : List ℚ := List.replicate n 0 ++ p
private def hEvalR (x : ℝ) (p : List ℚ) : ℝ := hEval x (p.map Rat.cast)

private theorem hEvalR_add (x : ℝ) (a b : List ℚ) :
    hEvalR x (hAdd a b) = hEvalR x a + hEvalR x b := by
  induction a generalizing b with
  | nil => simp [hAdd,hEvalR,hEval]
  | cons c cs ih =>
    cases b with
    | nil => simp [hAdd,hEvalR,hEval]
    | cons d ds =>
      have H := ih ds
      simp only [hAdd,hEvalR,List.map_cons,hEval,Rat.cast_add] at H ⊢
      rw [H]
      ring

private theorem hEvalR_scale (x : ℝ) (a : ℚ) (p : List ℚ) :
    hEvalR x (hScale a p) = (a:ℝ) * hEvalR x p := by
  induction p with
  | nil => simp [hScale,hEvalR,hEval]
  | cons c cs ih =>
    simp only [hScale,hEvalR,List.map_cons,hEval,Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem hEvalR_shift (x : ℝ) (n : ℕ) (p : List ℚ) :
    hEvalR x (hShift n p) = x^n * hEvalR x p := by
  induction n with
  | zero => simp [hShift]
  | succ n ih =>
    simp only [hShift,List.replicate_succ,List.cons_append,hEvalR,List.map_cons,hEval,
      Rat.cast_zero,zero_add,pow_succ'] at ih ⊢
    rw [ih,mul_assoc]

private def hPolySum (l : List ℕ) (f : ℕ → List ℚ) : List ℚ :=
  l.foldr (fun i a => hAdd (f i) a) []

private theorem hEvalR_polySum (x : ℝ) (l : List ℕ) (f : ℕ → List ℚ) :
    hEvalR x (hPolySum l f) = (l.map (fun i => hEvalR x (f i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change hEvalR x (hAdd (f i) (hPolySum l f)) = hEvalR x (f i) + _
    rw [hEvalR_add,ih]
    rfl

private theorem hEvalR_range (x : ℝ) (n : ℕ) (f : ℕ → List ℚ) :
    hEvalR x (hPolySum (List.range n) f) = ∑ i ∈ range n, hEvalR x (f i) := by
  rw [hEvalR_polySum]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

private def powerAlt : ℕ → List ℚ
  | 0 => [1]
  | n+1 => let p := powerAlt n; hAdd (hShift 1 p) (hShift 3 (hScale (-1) p))

private theorem hEvalR_alt (x : ℝ) (n : ℕ) : hEvalR x (powerAlt n) = (x - x^3)^n := by
  induction n with
  | zero => simp [powerAlt,hEvalR,hEval]
  | succ n ih =>
    simp only [powerAlt,hEvalR_add,hEvalR_shift,hEvalR_scale,ih,Rat.cast_neg,Rat.cast_one]
    rw [pow_succ]
    ring

private noncomputable def logPart (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x^(i+1) / (i+1)

private def logA : List ℚ := hPolySum (List.range 80) fun i =>
  hScale (-1 / (i+1 : ℚ)) (powerAlt (i+1))

private def logB : List ℚ := hPolySum (List.range 80) fun i =>
  hShift (i+1) [(2 + (-1 : ℚ)^(i+1)) / (i+1)]

private def logC (s : ℕ) : List ℚ := hPolySum (List.range (80/s)) fun i =>
  hShift (s*(i+1)) [-(ex s : ℚ) / (i+1)]

private def totalPoly : List ℚ := hAdd logA (hAdd logB
  (hPolySum (List.range 81) fun s => if 2 ≤ s then logC s else []))

private theorem logA_eval (x : ℝ) : hEvalR x logA = -logPart (x-x^3) 80 := by
  rw [logA,hEvalR_range,logPart,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [hEvalR_scale,hEvalR_alt,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
  ring

private theorem logB_eval (x : ℝ) : hEvalR x logB = 2*logPart x 80 + logPart (-x) 80 := by
  rw [logB,hEvalR_range,logPart,logPart,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEvalR_shift]
  simp only [hEvalR,List.map_cons,List.map_nil,hEval,mul_zero,add_zero,Rat.cast_div,
    Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,neg_eq_neg_one_mul x,
    mul_pow]
  ring

private theorem logC_eval (x : ℝ) (s : ℕ) : hEvalR x (logC s) = -(ex s : ℝ)*logPart (x^s) (80/s) := by
  rw [logC,hEvalR_range,logPart,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEvalR_shift]
  simp only [hEvalR,List.map_cons,List.map_nil,hEval,mul_zero,add_zero,Rat.cast_div,
    Rat.cast_neg,Rat.cast_one,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,Rat.cast_intCast,pow_mul]
  ring

private theorem total_eval (x : ℝ) : hEvalR x totalPoly = -logPart (x-x^3) 80 +
    (2*logPart x 80 + logPart (-x) 80) + ∑ s ∈ Icc 2 80, -(ex s : ℝ)*logPart (x^s) (80/s) := by
  rw [totalPoly,hEvalR_add,hEvalR_add,hEvalR_range,logA_eval,logB_eval,←add_assoc]
  congr 1
  simp only [apply_ite (hEvalR x), show hEvalR x [] = 0 from rfl,←Finset.sum_filter]
  apply Finset.sum_congr ?_ ?_
  · ext n; simp [Finset.mem_Icc]; omega
  · intro s hs
    exact logC_eval x s

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem leading_zero : totalPoly.take 81 = List.replicate 81 0 := by decide +kernel
private def tailCoeffs := totalPoly.drop 81
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem tailChecked : tailCoeffs.all (fun c => decide (c.num.natAbs ≤ 2^80 * c.den)) = true := by decide +kernel

private theorem coefficient_bound {q : ℚ} (h : q ∈ tailCoeffs) : |(q:ℝ)| ≤ 2^80 := by
  have H := of_decide_eq_true (List.all_eq_true.mp tailChecked q h)
  have H' : (q.num.natAbs : ℝ) ≤ (2:ℝ)^80 * q.den := by exact_mod_cast H
  rw [Rat.cast_def, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.den : ℝ)), ←Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ (by exact_mod_cast q.pos)]
  exact H'

private theorem eval_abs_le {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) (p : List ℚ)
    (H : ∀ q ∈ p, |(q:ℝ)| ≤ 2^80) : |hEvalR x p| ≤ 2^81 := by
  induction p with
  | nil => simp [hEvalR,hEval]
  | cons c cs ih =>
    change |(c:ℝ)+x*hEvalR x cs| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hx]
    have I := ih (fun q hq => H q (List.mem_cons_of_mem _ hq))
    have J := mul_le_mul hb I (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    have K := H c (List.mem_cons_self ..)
    linarith

private theorem total_small {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    |hEvalR x totalPoly| ≤ (2:ℝ)^81*x^81 := by
  have h : totalPoly = hShift 81 tailCoeffs := by
    rw [hShift,←leading_zero,tailCoeffs,List.take_append_drop]
  conv_lhs => rw [h]
  rw [hEvalR_shift,abs_mul,abs_of_nonneg (pow_nonneg hx _),mul_comm ((2:ℝ)^81)]
  exact mul_le_mul_of_nonneg_left (eval_abs_le hx hb _ (fun _ => coefficient_bound)) (by positivity)


private noncomputable def eF (p : ℕ) : ℝ := 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))
private noncomputable def qF (s p : ℕ) : ℝ := 1 - 1/(p:ℝ)^s
private noncomputable def ds (p : ℕ) : ℝ := Real.log (eF p) + ∑ s ∈ Icc 2 80, (ex s : ℝ)*Real.log (qF s p)

private theorem ep_pos {p : ℕ} (h : 2 ≤ p) : 0 < eF p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have hn : (0:ℝ)<(p:ℝ)-1 := by linarith
  unfold eF
  positivity

private theorem qp_pos {p s : ℕ} (h : 2 ≤ p) (hs : 1 ≤ s) : 0 < qF s p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have H : (1:ℝ) < (p:ℝ) := by linarith
  unfold qF
  apply sub_pos.mpr
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ H (by omega)

private theorem elogr {p : ℕ} (h : 2 ≤ p) :
    let x := 1/(p:ℝ)
    Real.log (eF p) = Real.log (1-(x-x^3)) - 2*Real.log (1-x) - Real.log (1-(-x)) := by
  dsimp
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have h0 : (0:ℝ)<p := by linarith
  have h1 : (0:ℝ)<(p:ℝ)-1 := by linarith
  have h2 : (0:ℝ)<(p:ℝ)+1 := by linarith
  set x := 1/(p:ℝ) with hx
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : x < 1 := by rw [hx,div_lt_iff₀ h0]; linarith
  have u : eF p = (1-(x-x^3))/((1-x)^2*(1-(-x))) := by
    rw [hx,eF]
    field_simp [h0.ne',h1.ne',h2.ne'] <;> ring
  have a : 1-(x-x^3) ≠ 0 := (show 0<1-(x-x^3) by nlinarith [pow_nonneg x0.le 3]).ne'
  have b : 1-x ≠ 0 := (sub_pos.mpr x1).ne'
  have c : 1-(-x) ≠ 0 := (show 0<1-(-x) by linarith).ne'
  rw [u,Real.log_div a (mul_ne_zero (pow_ne_zero _ b) c),Real.log_mul (pow_ne_zero _ b) c,Real.log_pow]
  push_cast
  ring

private theorem rem_bound {x u : ℝ} {s k : ℕ} (hx : 0 ≤ x) (hb : x ≤ 1/2)
    (hs : 0 < s) (hu : |u| ≤ x^s) (hk : 81 ≤ s*(k+1)) :
    |logPart u k + Real.log (1-u)| ≤ 2*x^81 := by
  have hs1 : x^s ≤ x^1 := pow_le_pow_of_le_one hx (by linarith) hs
  rw [pow_one] at hs1
  have hb' : |u| ≤ 1/2 := hu.trans (hs1.trans hb)
  have t := Real.abs_log_sub_add_sum_range_le (show |u|<1 by linarith) k
  apply t.trans
  have hn : |u|^(k+1) ≤ x^81 := calc
    _ ≤ (x^s)^(k+1) := pow_le_pow_left₀ (abs_nonneg _) hu _
    _ = x^(s*(k+1)) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one hx (by linarith) hk
  rw [div_le_iff₀ (show 0<1-|u| by linarith)]
  nlinarith [mul_nonneg (pow_nonneg hx 81) (show (0:ℝ)≤1-2*|u| by linarith)]

private theorem intWeight : ∑ s ∈ Icc 2 80, (ex s).natAbs = 10426 := by decide +kernel
private theorem realWeight : ∑ s ∈ Icc 2 80, |(ex s : ℝ)| = 10426 := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) intWeight
  push_cast at h
  simpa only [Nat.cast_natAbs,Int.cast_abs] using h

private theorem local_residual {p : ℕ} (hp : 128 ≤ p) :
    |ds p| ≤ (2:ℝ)^82 / (p:ℝ)^81 := by
  let x := 1/(p:ℝ)
  have hp' : (128:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have xb : x ≤ 1/2 := by dsimp [x]; rw [div_le_iff₀ hp0]; nlinarith
  let err := fun u k => logPart u k + Real.log (1-u)
  have alt : |x-x^3| ≤ x^1 := by
    rw [pow_one,abs_le]
    have h : x^3 ≤ x^1 := pow_le_pow_of_le_one x0 (by linarith) (by decide)
    rw [pow_one] at h
    constructor <;> nlinarith [pow_nonneg x0 3]
  have r1 : |err (x-x^3) 80| ≤ 2*x^81 := rem_bound x0 xb (s:=1) (by decide) alt (by decide)
  have r2 : |err x 80| ≤ 2*x^81 := rem_bound x0 xb (s:=1) (by decide) (by simp [abs_of_nonneg x0]) (by decide)
  have r3 : |err (-x) 80| ≤ 2*x^81 := rem_bound x0 xb (s:=1) (by decide) (by simp [abs_of_nonneg x0]) (by decide)
  have r4 (s : ℕ) (hs : s ∈ Icc 2 80) : |err (x^s) (80/s)| ≤ 2*x^81 := by
    have H := Finset.mem_Icc.mp hs
    apply rem_bound x0 xb (s:=s) (by omega) (by simp [abs_of_nonneg (pow_nonneg x0 _)])
    rw [Nat.mul_add,Nat.mul_one]
    have hm := Nat.mod_add_div 80 s
    have hr := Nat.mod_lt 80 (show 0<s by omega)
    omega
  have qeq (s : ℕ) : qF s p = 1 - x^s := by simp [qF,x,div_pow]
  have decomp : ds p = hEvalR x totalPoly +
      (err (x-x^3) 80 - 2*err x 80 - err (-x) 80) +
      ∑ s ∈ Icc 2 80, (ex s : ℝ)*err (x^s) (80/s) := by
    unfold ds
    rw [elogr (by omega : 2 ≤ p),total_eval]
    simp only [qeq]
    change _ = _ + _ + ∑ s ∈ Icc 2 80, (↑(ex s):ℝ)*(logPart (x^s) (80/s) + Real.log (1-x^s))
    simp only [mul_add,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib]
    dsimp [err,x]
    ring
  have ast (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa using abs_sub_le a 0 b
  have err1 : |err (x-x^3) 80 - 2*err x 80 - err (-x) 80| ≤ 8*x^81 := calc
    _ ≤ |err (x-x^3) 80 - 2*err x 80| + |err (-x) 80| := ast ..
    _ ≤ (|err (x-x^3) 80| + |2*err x 80|) + 2*x^81 := add_le_add (ast ..) r3
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith
  have err2 : |∑ s ∈ Icc 2 80, (ex s : ℝ)*err (x^s) (80/s)| ≤ 10426*(2*x^81) := calc
    _ ≤ ∑ s ∈ Icc 2 80, |(ex s : ℝ)*err (x^s) (80/s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Icc 2 80, |(ex s : ℝ)| * (2*x^81) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (r4 s hs) (abs_nonneg _)
    _ = _ := by rw [←Finset.sum_mul,realWeight]
  rw [decomp]
  calc
    _ ≤ |hEvalR x totalPoly + _| + |∑ s ∈ Icc 2 80, (ex s : ℝ)*err (x^s) (80/s)| := abs_add_le ..
    _ ≤ ((2:ℝ)^81*x^81 + 8*x^81) + 10426*(2*x^81) :=
      add_le_add ((abs_add_le ..).trans (add_le_add (total_small x0 xb) err1)) err2
    _ ≤ (2:ℝ)^82 * x^81 := by
      have H : ((2:ℝ)^81+8+10426*2) ≤ 2^82 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right H (pow_nonneg x0 81)]
    _ = _ := by dsimp [x]; rw [div_pow,one_pow,mul_one_div]


open Filter
open scoped Topology

private noncomputable def tel (n : ℕ) : ℝ := 1 / ((n:ℝ)-1)

private theorem tel_ge {n : ℕ} (h : 2 ≤ n) :
    1/(n:ℝ)^2 ≤ tel n - tel (n+1) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  have h0 : (0:ℝ)<n := by linarith
  have h1 : (0:ℝ)<(n:ℝ)-1 := by linarith
  simp only [tel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  nlinarith

private theorem tel_sum {S : Finset ℕ} {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hS : S ⊆ Ico k n) : ∑ p ∈ S, (tel p - tel (p+1)) ≤ tel k := by
  calc
    _ ≤ ∑ p ∈ Ico k n, (tel p - tel (p+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro p hp _
      exact (by positivity : 0 ≤ 1/(p:ℝ)^2).trans (tel_ge (hk.trans (Finset.mem_Ico.mp hp).1))
    _ = tel k - tel n := by
      rw [Finset.sum_Ico_eq_sub _ hn,Finset.sum_range_sub',Finset.sum_range_sub']
      ring
    _ ≤ _ := by
      have H : (2:ℝ)≤n := by exact_mod_cast hk.trans hn
      exact sub_le_self _ (by unfold tel; apply div_nonneg zero_le_one; linarith)

private theorem hp_small {p : ℕ} (hp : 128 ≤ p) :
    (2:ℝ)^82 / (p:ℝ)^81 ≤ ((2:ℝ)^82 / 128^79) * (1/(p:ℝ)^2) := by
  have H : (128:ℝ)≤p := by exact_mod_cast hp
  have hn : (0:ℝ)<p := by linarith
  rw [show (81:ℕ)=79+2 by decide,pow_add,div_mul_div_comm,mul_one]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) H 79) (by positivity)

private noncomputable def smallProd : ℝ := ∏ p ∈ Nat.primesBelow 128, eF p
private def large (n : ℕ) : Finset ℕ := (Nat.primesBelow n).filter (128 ≤ ·)
private noncomputable def eProd (n : ℕ) : ℝ := ∏ p ∈ Nat.primesBelow n, eF p
private noncomputable def qProd (s n : ℕ) : ℝ := ∏ p ∈ large n, (qF s p)⁻¹
private noncomputable def aProd (n : ℕ) : ℝ := smallProd * ∏ s ∈ Icc 2 80, (qProd s n)^(ex s)
private noncomputable def approx : ℝ := smallProd * ∏ s ∈ Icc 2 80,
  ((∑' n : ℕ, 1/(n:ℝ)^s) * ∏ p ∈ Nat.primesBelow 128, qF s p)^(ex s)

private theorem prod_split {M : Type*} [CommMonoid M] {n : ℕ} (hn : 128 ≤ n) (f : ℕ → M) :
    (∏ p ∈ Nat.primesBelow 128, f p) * (∏ p ∈ large n, f p) = ∏ p ∈ Nat.primesBelow n, f p := by
  have A : (Nat.primesBelow n).filter (· < 128) = Nat.primesBelow 128 := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesBelow]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hn,h.2⟩,h.1⟩⟩
  rw [← A]
  simpa only [large,not_lt] using (Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow n) (· < 128) f)

private theorem log_bound (n : ℕ) : Real.log (eProd n) ≤ 4 := by
  have eLog {p : ℕ} (h : 2 ≤ p) : Real.log (eF p) ≤ 4/(p:ℝ)^2 := by
    have H : (2:ℝ)≤p := by exact_mod_cast h
    have h0 : (0:ℝ)<p := by linarith
    have h1 : (0:ℝ)<(p:ℝ)-1 := by linarith
    have h2 : (0:ℝ)<(p:ℝ)+1 := by linarith
    refine (Real.log_le_sub_one_of_pos (ep_pos h)).trans ?_
    unfold eF
    rw [add_sub_cancel_left]
    have a : (p:ℝ)/2 ≤ (p:ℝ)-1 := by linarith
    have b : (p:ℝ)^2/4 ≤ ((p:ℝ)-1)^2 := by
      have H := pow_le_pow_left₀ (show (0:ℝ)≤(p:ℝ)/2 by positivity) a 2
      nlinarith
    have c := mul_le_mul b (show (p:ℝ)≤(p:ℝ)+1 by linarith)
      (show (0:ℝ)≤(p:ℝ) by positivity) (sq_nonneg ((p:ℝ)-1))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [eProd,Real.log_prod (fun p hp => (ep_pos (Nat.two_le_of_mem_primesBelow hp)).ne')]
  by_cases hn : 2 ≤ n
  · calc
      _ ≤ ∑ p ∈ Nat.primesBelow n, 4*(tel p - tel (p+1)) := by
        apply Finset.sum_le_sum
        intro p hp
        have H := Nat.two_le_of_mem_primesBelow hp
        exact (eLog H).trans (by rw [div_eq_mul_inv]; simpa [one_div] using mul_le_mul_of_nonneg_left (tel_ge H) (by norm_num : (0:ℝ)≤4))
      _ ≤ 4:= by
        rw [←Finset.mul_sum]
        have T : tel 2 = 1 := by norm_num [tel]
        simpa only [T,mul_one] using mul_le_mul_of_nonneg_left
          (tel_sum (by decide : 2 ≤ 2) hn (S:=Nat.primesBelow n)
            (fun p hp => Finset.mem_Ico.mpr ⟨Nat.two_le_of_mem_primesBelow hp,Nat.lt_of_mem_primesBelow hp⟩))
          (by norm_num : (0:ℝ)≤4)
  · have H : Nat.primesBelow n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have A := Nat.two_le_of_mem_primesBelow hp
      have B := Nat.lt_of_mem_primesBelow hp
      omega
    simp [H]

private theorem log_gap {n : ℕ} (hn : 128 ≤ n) :
    Real.log (eProd n) - Real.log (aProd n) = ∑ p ∈ large n, ds p := by
  have pe : ∀ p ∈ Nat.primesBelow n, 0 < eF p := fun p hp => ep_pos (Nat.two_le_of_mem_primesBelow hp)
  have ps : ∀ p ∈ Nat.primesBelow 128, eF p ≠ 0 := fun p hp => (ep_pos (Nat.two_le_of_mem_primesBelow hp)).ne'
  have pp : ∀ p ∈ large n, 2 ≤ p := by intro p hp; exact Nat.two_le_of_mem_primesBelow (Finset.mem_filter.mp hp).1
  have pq (s : ℕ) (hs : s ∈ Icc 2 80) (p : ℕ) (hp : p ∈ large n) : 0 < qF s p :=
    qp_pos (pp p hp) (by have := (Finset.mem_Icc.mp hs).1; omega)
  have qpos (s : ℕ) (hs : s ∈ Icc 2 80) : 0 < qProd s n :=
    Finset.prod_pos fun p hp => inv_pos.mpr (pq s hs p hp)
  have smallnz : smallProd ≠ 0 := Finset.prod_ne_zero_iff.mpr ps
  have prnz : (∏ s ∈ Icc 2 80, qProd s n ^ ex s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun s hs => zpow_ne_zero _ (qpos s hs).ne')
  have Q (s : ℕ) (hs : s ∈ Icc 2 80) : Real.log (qProd s n ^ ex s) =
      -∑ p ∈ large n, (ex s : ℝ)*Real.log (qF s p) := by
    rw [Real.log_zpow,qProd,Real.log_prod (fun p hp => (inv_pos.mpr (pq s hs p hp)).ne')]
    simp_rw [Real.log_inv,Finset.sum_neg_distrib,mul_neg,Finset.mul_sum]
  rw [eProd,← prod_split hn eF]
  change Real.log (smallProd * _) - _ = _
  rw [aProd, Real.log_mul smallnz prnz,
     Real.log_mul smallnz (Finset.prod_ne_zero_iff.mpr (fun p hp => (ep_pos (pp p hp)).ne')),
     Real.log_prod (fun s hs => zpow_ne_zero _ (qpos s hs).ne'),
     Real.log_prod (fun p hp => (ep_pos (pp p hp)).ne')]
  rw [Finset.sum_congr rfl Q,Finset.sum_neg_distrib,Finset.sum_comm]
  simp only [ds,Finset.sum_add_distrib]
  ring

private theorem gap_small {n : ℕ} (hn : 128 ≤ n) :
    |Real.log (eProd n) - Real.log (aProd n)| ≤ (1:ℝ)/10^120 := by
  rw [log_gap hn]
  have p_mem {p : ℕ} (hp : p ∈ large n) : 128 ≤ p := (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∑ p ∈ large n, |ds p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ large n, ((2:ℝ)^82/128^79) * (tel p - tel (p+1)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact ((local_residual (p_mem hp)).trans (hp_small (p_mem hp))).trans
        (mul_le_mul_of_nonneg_left (tel_ge (by have := p_mem hp; omega)) (by positivity))
    _ ≤ ((2:ℝ)^82/128^79) * tel 128 := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left (tel_sum (by decide : 2 ≤ 128) hn ?_) (by positivity)
      intro p hp
      exact Finset.mem_Ico.mpr ⟨p_mem hp,Nat.lt_of_mem_primesBelow (Finset.mem_filter.mp hp).1⟩
    _ ≤ _ := by norm_num [tel]

private theorem exp_closeness {u ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1/2) (hu : |u| ≤ ε) :
    |1-Real.exp u| ≤ 2*ε := by
  rw [abs_le] at hu ⊢
  have el : ε < 1 := e1.trans_lt (by norm_num)
  have L := Real.add_one_le_exp u
  have U := (Real.exp_le_exp.mpr hu.2).trans (Real.exp_bound_div_one_sub_of_interval e0 el)
  have U' : 1/(1-ε) ≤ 1+2*ε := by
    rw [div_le_iff₀ (sub_pos.mpr el)]
    nlinarith [mul_nonneg e0 (show 0≤1-2*ε by linarith)]
  constructor <;> linarith [U.trans U']

private theorem finite_bound {n : ℕ} (hn : 128 ≤ n) : |eProd n - aProd n| ≤ (1:ℝ)/10^100 := by
  have E : 0 < eProd n := Finset.prod_pos (fun p hp => ep_pos (Nat.two_le_of_mem_primesBelow hp))
  have A : 0 < aProd n := by
    unfold aProd smallProd qProd
    apply mul_pos (Finset.prod_pos (fun p hp => ep_pos (Nat.two_le_of_mem_primesBelow hp)))
    apply Finset.prod_pos
    intro s hs
    apply zpow_pos
    apply Finset.prod_pos
    intro p hp
    have pp := Nat.two_le_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    have sp := (Finset.mem_Icc.mp hs).1
    exact inv_pos.mpr (qp_pos pp (by omega))
  set δ := Real.log (aProd n) - Real.log (eProd n)
  set ε : ℝ := 1/10^120
  have hδ : |δ|≤ε := by rw [abs_sub_comm]; exact gap_small hn
  have e0 : 0≤ε := by positivity
  have e1 : ε≤1/2 := by norm_num [ε]
  have H := exp_closeness e0 e1 hδ
  have P : eProd n ≤ 81 := calc
    _ = Real.exp (Real.log (eProd n)) := (Real.exp_log E).symm
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (log_bound n)
    _ = (Real.exp 1)^4 := by rw [←Real.exp_nat_mul]; norm_num
    _ ≤ _ := by simpa only [show (3:ℝ)^4 = 81 by norm_num] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
  have K : eProd n*Real.exp δ = aProd n := by
    dsimp [δ]
    rw [Real.exp_sub,Real.exp_log A,Real.exp_log E]
    field_simp
  calc
    _ = eProd n * |1-Real.exp δ| := by conv_rhs => rw [←abs_of_nonneg E.le,←abs_mul,mul_sub,mul_one,K]
    _ ≤ 81*(2*ε) := mul_le_mul P H (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num [ε]

private noncomputable def zHom (s : ℕ) (hs : 0 < s) : ℕ →*₀ ℝ where
  toFun n := 1/(n:ℝ)^s
  map_zero' := by simp [zero_pow hs.ne']
  map_one' := by simp
  map_mul' n m := by simp [Nat.cast_mul,mul_pow,one_div,mul_inv_rev, mul_comm]

private theorem zeta_fin {s : ℕ} (hs : 1 < s) :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (qF s p)⁻¹) atTop (𝓝 (∑' n : ℕ, 1/(n:ℝ)^s)) := by
  have H := EulerProduct.eulerProduct_completely_multiplicative (f:=zHom s (by omega)) ?_
  · exact H
  · change Summable (fun n : ℕ => ‖1/(n:ℝ)^s‖)
    apply (Real.summable_one_div_nat_pow.mpr hs).congr
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem inv_cancel {n : ℕ} {s : ℕ} (hn : 128 ≤ n) (hs : 1 < s) :
    (∏ p ∈ Nat.primesBelow n, (qF s p)⁻¹) * (∏ p ∈ Nat.primesBelow 128, qF s p) = qProd s n := by
  rw [←prod_split hn (fun p => (qF s p)⁻¹),Finset.prod_inv_distrib]
  have hz : (∏ p ∈ Nat.primesBelow 128, qF s p) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p hp => (qp_pos (Nat.two_le_of_mem_primesBelow hp) (by omega)).ne')
  change (_ * qProd s n) * _ = _
  rw [mul_comm _ (qProd s n),mul_assoc,inv_mul_cancel₀ hz,mul_one]

private theorem approx_limit : Tendsto aProd atTop (𝓝 approx) := by
  unfold approx aProd
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro s hs
  have h := (Finset.mem_Icc.mp hs).1
  let Q : ℝ := ∏ p ∈ Nat.primesBelow 128, qF s p
  have Qp : 0 < Q := Finset.prod_pos fun p hp => qp_pos (Nat.two_le_of_mem_primesBelow hp) (by omega)
  have sz : (0:ℝ) < ∑' n : ℕ, 1/(n:ℝ)^s := by
    have H := (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s)).le_tsum 1 (fun _ _ => by positivity)
    have H' : (1:ℝ) ≤ ∑' n : ℕ, 1/(n:ℝ)^s := by simpa only [Nat.cast_one,one_pow,div_one] using H
    exact zero_lt_one.trans_le H'
  have ht := (zeta_fin (by omega : 1 < s)).mul_const Q
  have hq : Tendsto (qProd s) atTop (𝓝 ((∑' n : ℕ, 1/(n:ℝ)^s) * Q)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (128:ℕ)] with n hn
    exact inv_cancel hn (by omega)
  exact hq.zpow₀ (ex s) (Or.inl (mul_pos sz Qp).ne')

private theorem euler_limit : Tendsto eProd atTop (𝓝 (∏' p : Nat.Primes, eF (p:ℕ))) := by
  have H := TotientSeries.product_formula
  change HasProd (eF ∘ (Subtype.val : Nat.Primes → ℕ)) _ at H
  have D : HasProd (eF ∘ (Subtype.val : Nat.Primes → ℕ)) (∏' p : Nat.Primes, eF (p:ℕ)) := H.multipliable.hasProd
  have J := (hasProd_subtype_iff_mulIndicator.mp D).tendsto_prod_nat
  rw [show (Irreducible : Set ℕ) = {p : ℕ | Nat.Prime p} by ext p; exact Nat.irreducible_iff_nat_prime p] at J
  have K (n : ℕ) : ∏ p ∈ range n, {p : ℕ | Nat.Prime p}.mulIndicator eF p = eProd n :=
    prod_mulIndicator_eq_prod_filter _ (fun _ => eF) _ id
  simpa only [K] using J

/- The local logarithms cancel through degree 80. The kernel checks the rational
   Taylor coefficients and bounds the rest absolutely; a telescoping majorant
   makes the finite-prime error bound uniform before passing to the limit. -/
theorem OMA.solution : OMA.R_oeis_a335319_R1.H1 := by
  change |(∏' p : Nat.Primes, eF (p:ℕ)) - approx| ≤ (1:ℝ)/10^100
  apply le_of_tendsto (f:=fun n => |eProd n - aProd n|) ((euler_limit.sub approx_limit).abs)
  exact (eventually_ge_atTop 128).mono fun n hn => finite_bound hn
