import OMAReductions.R_oeis_a400649_R1

-- Credit: @manolosake

namespace NewtonThresholds

open OMA.S_oeis_a400649 Function

def error (q e : ℕ) : ℕ := e^2 / (2*(q+e))

def ceilRoot (u : ℕ) : ℕ := if u=0 then 0 else (u-1).sqrt+1

def back (q c : ℕ) : ℕ := c+ceilRoot (c*(c+2*q))

def cut (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => back q (cut q t)

theorem exact_error {q : ℕ} (hq : 0<q) (e : ℕ) : step q (q+e) = q+error q e := by
  let x := q+e
  have hx : 0<x := by dsimp [x]; omega
  have h : q^2 + x*x = e^2+(2*q)*x := by dsimp [x]; ring
  have h' := congrArg (fun a : ℕ => a / x) h
  change (q^2+x*x)/x = (e^2+2*q*x)/x at h'
  rw [Nat.add_mul_div_right _ _ hx,Nat.add_mul_div_right _ _ hx] at h'
  change (x+q^2/x)/2 = q+e^2/(2*x)
  rw [Nat.add_comm x _,h',show 2*q=q*2 by omega,Nat.add_mul_div_right _ _ (by decide),Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm x 2,Nat.add_comm]

theorem ceilRoot_le (u e : ℕ) : ceilRoot u ≤ e ↔ u ≤ e^2 := by
  by_cases hu : u=0
  · simp [ceilRoot,hu]
  rw [ceilRoot,if_neg hu,Nat.succ_le_iff,Nat.sqrt_lt']
  omega

theorem backward {q c e : ℕ} (hq : 0<q) (hc : 0<c) : c ≤ error q e ↔ back q c ≤ e := by
  rw [error,Nat.le_div_iff_mul_le (by positivity)]
  by_cases h : c ≤ e
  · obtain ⟨s,es⟩ := Nat.exists_eq_add_of_le h
    rw [es,back,Nat.add_le_add_iff_left,ceilRoot_le]
    constructor <;> intro a <;> nlinarith
  · have u : e < c := by omega
    have v := Nat.mul_self_le_mul_self (Nat.le_of_lt u)
    have z : 0 < c*q := Nat.mul_pos hc hq
    have v' := Nat.mul_le_mul_left e (Nat.le_of_lt u)
    constructor
    · intro a; nlinarith
    · unfold back; omega

theorem cut_pos (q t : ℕ) : 0 < cut q t := by
  induction t with
  | zero => simp [cut]
  | succ t ih => simp only [cut,back]; omega

theorem cut_mono (q : ℕ) : Monotone (cut q) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [cut,back]

theorem iterate_error {q : ℕ} (hq : 0<q) (e t : ℕ) :
    (step q)^[t] (q+e) = q+(error q)^[t] e := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,exact_error hq,ih]

theorem survival {q : ℕ} (hq : 0<q) (t e : ℕ) : 0 < (error q)^[t] e ↔ cut q t ≤ e := by
  induction t generalizing e with
  | zero => simp [cut]; omega
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih,backward hq (cut_pos q t),cut]

def initError (q : ℕ) : ℕ := q^2-q

theorem state {q : ℕ} (hq : 0<q) (t : ℕ) :
    (step q)^[t] (q^2) = q + (error q)^[t] (initError q) := by
  have h : q+initError q=q^2 := by unfold initError; have := Nat.le_mul_of_pos_right q hq; rw [pow_two]; omega
  simpa only [h] using iterate_error hq (initError q) t

theorem hit_at {q : ℕ} (hq : 0<q) (t : ℕ) :
    (step q)^[t] (q^2) = q ↔ initError q < cut q t := by
  have h := survival hq t (initError q)
  rw [state hq]
  omega

theorem first_hit {q : ℕ} (hq : 0<q) (t : ℕ) :
    FirstHit q (t+1) ↔ cut q t ≤ initError q ∧ initError q < cut q (t+1) := by
  constructor
  · rintro ⟨h,early⟩
    refine ⟨?_,(hit_at hq _).mp h⟩
    by_contra! b
    have e := early ((hit_at hq t).mpr b)
    omega
  · rintro ⟨a,b⟩
    refine ⟨(hit_at hq _).mpr b,?_⟩
    intro i hi
    have hz := (hit_at hq i).mp hi
    by_contra! h
    have hc := cut_mono q (show i ≤ t by omega)
    omega

end NewtonThresholds

namespace NewtonSquare

open NewtonThresholds OMA.S_oeis_a400649 Function

theorem direct {q : ℕ} (hq : 0<q) (t : ℕ) :
    FirstHit q (t+1) ↔ (error q)^[t] (initError q) ≠ 0 ∧ (error q)^[t+1] (initError q) = 0 := by
  rw [first_hit hq]
  have a := survival hq t (initError q)
  have b := survival hq (t+1) (initError q)
  omega

theorem square_drop {q m t : ℕ} (hq : 0<q) (h : m^2=2*q+1)
    (a : (error q)^[t] (initError q) = m+1)
    (b : (error (q+1))^[t] (initError (q+1)) = m+1) :
    FirstHit q (t+2) ∧ FirstHit (q+1) (t+1) := by
  have num : (m+1)^2 = 2*(q+(m+1)) := by nlinarith
  have one : error q (m+1) = 1 := by rw [error,num,Nat.div_self (by positivity)]
  have zero : error (q+1) (m+1) = 0 := by apply Nat.div_eq_of_lt; nlinarith
  have next : error q 1 = 0 := by apply Nat.div_eq_of_lt; nlinarith
  have a' : (error q)^[t+1] (initError q) = 1 := by rw [Function.iterate_succ_apply',a,one]
  constructor
  · apply (direct hq (t+1)).mpr
    refine ⟨by rw [a']; decide,?_⟩
    rw [Function.iterate_succ_apply',a',next]
  · apply (direct (Nat.succ_pos _) t).mpr
    refine ⟨by rw [b]; omega,?_⟩
    rw [Function.iterate_succ_apply',b,zero]

end NewtonSquare

namespace NewtonTracking

open NewtonThresholds Function

noncomputable def g (q x : ℝ) : ℝ := x^2/(2*(q+x))

theorem roundoff {q : ℕ} (hq : 0<q) (e : ℕ) :
    (error q e : ℝ) ≤ g q e ∧ g q e < (error q e : ℝ)+1 := by
  let d := 2*(q+e)
  have hd : 0<d := by dsimp [d]; positivity
  have kn := Nat.div_add_mod (e^2) d
  have rem := Nat.mod_lt (e^2) hd
  have lo : error q e * d ≤ e^2 := Nat.div_mul_le_self _ _
  have hi : e^2 < (error q e+1)*d := by change _ < (e^2/d+1)*d; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (e^2/d) d]; omega
  have dcast : (d:ℝ) = 2*((q:ℝ)+e) := by simp [d]
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  rw [g,←dcast]
  constructor
  · apply (le_div_iff₀ dpos).mpr; exact_mod_cast lo
  · apply (div_lt_iff₀ dpos).mpr; exact_mod_cast hi

theorem contraction {q x y : ℝ} (hq : 0<q) (hx : 0≤x) (hxy : x≤y) :
    0 ≤ g q y - g q x ∧ g q y - g q x ≤ (y-x)/2 ∧
    g q y - g q x ≤ (y-x)*y/q := by
  have hy : 0≤y := hx.trans hxy
  have a : 0 < q+x := by linarith
  have b : 0 < q+y := by linarith
  have id : g q y - g q x = (y-x)*(q*(x+y)+x*y)/(2*(q+x)*(q+y)) := by
    unfold g; field_simp; ring
  rw [id]
  have h : 0 ≤ y-x := by linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg h (sq_nonneg q)]
  · rw [div_le_div_iff₀ (by positivity) hq]
    have c : q*(x+y)+x*y ≤ 2*y*(q+x) := by nlinarith [mul_nonneg h hq.le,mul_nonneg hx hy]
    have v := mul_le_mul_of_nonneg_left c h
    nlinarith [mul_le_mul_of_nonneg_right v hq.le,mul_nonneg (mul_nonneg h hy) (mul_nonneg (by linarith : 0≤2*(q+x)) hy)]

theorem tracking {q : ℕ} (hq : 0<q) (t e : ℕ) :
    (((error q)^[t] e : ℕ):ℝ) ≤ (g q)^[t] (e:ℝ) ∧
    (g q)^[t] (e:ℝ) < (((error q)^[t] e : ℕ):ℝ) + 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let x := (error q)^[t] e
    let y := (g q)^[t] (e:ℝ)
    have round := roundoff hq x
    have cont := contraction (q:=(q:ℝ)) (by exact_mod_cast hq) (x:=(x:ℝ)) (by positivity) (y:=y) ih.1
    change (x:ℝ) ≤ y ∧ y < (x:ℝ)+2 at ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (error q x : ℝ) ≤ g q y ∧ g q y < (error q x : ℝ)+2
    constructor <;> linarith [cont.1,cont.2.1,round.1,round.2]

theorem final_rounding {q : ℕ} (hq : 0<q) (t e : ℕ) {m : ℕ}
    (late : (g q)^[t] (e:ℝ) ≤ (q:ℝ)/8)
    (lo : (m:ℝ)+5/4 ≤ (g q)^[t+1] (e:ℝ))
    (hi : (g q)^[t+1] (e:ℝ) < (m:ℝ)+2) :
    (error q)^[t+1] e = m+1 := by
  let x := (error q)^[t] e
  let y := (g q)^[t] (e:ℝ)
  have tq := tracking hq t e
  change (x:ℝ) ≤ y ∧ y < (x:ℝ)+2 at tq
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have r := roundoff hq x
  have c := contraction hq' (x:=(x:ℝ)) (by positivity) (y:=y) tq.1
  have diff : g q y - g q x ≤ 1/4 := by
    apply c.2.2.trans
    rw [div_le_iff₀ hq']
    change y ≤ (q:ℝ)/8 at late
    have y0 : 0≤y := le_trans (by positivity : (0:ℝ)≤x) tq.1
    nlinarith [mul_nonneg (by linarith : 0≤2-(y-x)) y0]
  rw [Function.iterate_succ_apply'] at lo hi ⊢
  change (m:ℝ)+5/4 ≤ g q y at lo
  change g q y < (m:ℝ)+2 at hi
  change error q x = m+1
  have lower : (m:ℝ)<error q x := by linarith [r.2]
  have upper : (error q x:ℝ)<(m:ℝ)+2 := by linarith [r.1,c.1]
  have u : m < error q x := by exact_mod_cast lower
  have v : error q x < m+2 := by exact_mod_cast upper
  omega

end NewtonTracking

namespace NewtonAnalytic

open NewtonTracking NewtonThresholds NewtonSquare OMA.S_oeis_a400649 Function

noncomputable def continuousError (Q : ℝ) (j : ℕ) : ℝ :=
  2*Q / (((Q+1)/(Q-1))^(2^j)-1)

theorem closed (Q : ℝ) (hQ : 1<Q) (j : ℕ) :
    (g Q)^[j] (Q^2-Q) = continuousError Q j := by
  have d : 0<Q-1 := by linarith
  have b : 1<(Q+1)/(Q-1) := (lt_div_iff₀ d).mpr (by linarith)
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,continuousError,pow_zero,pow_one]
    field_simp; ring
  | succ j ih =>
    have p := one_lt_pow₀ b (show 2^j ≠ 0 by positivity)
    let u := ((Q+1)/(Q-1))^(2^j)
    have hu : 1<u := p
    rw [Function.iterate_succ_apply',ih]
    unfold continuousError
    rw [Nat.pow_succ,pow_mul]
    change g Q (2*Q/(u-1))=2*Q/(u^2-1)
    have k : Q+2*Q/(u-1) ≠ 0 := by positivity
    have k' : u^2-1 ≠ 0 := by nlinarith
    unfold g
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) k) k']
    field_simp [show u-1≠0 by linarith]
    ring

theorem exact_closed {q : ℕ} (hq : 2≤q) (j : ℕ) :
    (g q)^[j] (initError q : ℝ) = continuousError q j := by
  have p : q ≤ q^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have cast : (initError q : ℝ) = (q:ℝ)^2-q := by unfold initError; rw [Nat.cast_sub p,Nat.cast_pow]
  rw [cast]; apply closed; exact_mod_cast (by omega : 1<q)

theorem analytic_drop {q m t : ℕ} (hq : 2≤q) (hm : m^2=2*q+1)
    (h : ∀ Q : ℕ, Q=q ∨ Q=q+1 →
      continuousError Q t ≤ (Q:ℝ)/8 ∧
      (m:ℝ)+5/4 ≤ continuousError Q (t+1) ∧ continuousError Q (t+1) < (m:ℝ)+2) :
    FirstHit q (t+3) ∧ FirstHit (q+1) (t+2) := by
  apply square_drop (q:=q) (m:=m) (t:=t+1) (by omega) hm
  · obtain ⟨prev,lower,upper⟩ := h q (Or.inl rfl)
    rw [←exact_closed hq] at prev lower upper
    exact final_rounding (by omega) _ _ prev lower upper
  · obtain ⟨prev,lower,upper⟩ := h (q+1) (Or.inr rfl)
    have h' : 2≤q+1 := by omega
    rw [←exact_closed h'] at prev lower upper
    exact final_rounding (by omega) _ _ prev lower upper

end NewtonAnalytic

theorem OMA.solution : OMA.R_oeis_a400649_R1.H2 := by
  intro q m t hq square window
  exact NewtonAnalytic.analytic_drop hq square window
