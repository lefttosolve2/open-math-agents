import OMAReductions.R_mo_124216_R2

-- Reduction mo-124216.R2.H2.R1 of step mo-124216.R2.H2
-- Credit: @vovakirdan
/-!
Rational linear relations and returns on the outermost Mandelbrot slice.

For f(z)=z²+c a return of zero within 1/(8·4^n) after n+1 iterates
traps a whole disk under the return map. The proof tracks the quadratic
error through all n intermediate steps using a majorant a(1+a) at scale
a=4^i r². Two visits to the smaller disk of radius 1/(16·4^n) separated
by n+1 steps suffice as well. Since every parameter strictly beyond the
endpoint escapes, the resulting non-clustering bound holds on the closed
outward half-line by continuity, without any continuity of the infinite orbit.

The residual questions ask for one rational linear relation on the critical
orbit, separately for subexponential returns and for exponentially small
returns. In the latter case the times must be sparse by the gap inequality
proved here. A rational relation suffices because the critical polynomials
have strictly increasing degrees. Neither existence question is settled.
-/

namespace OMA.R_mo_124216_R2_H2_R1

open OMA.S_mo_124216 Set Filter Topology

lemma grows {c z : ℂ} (h : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    ‖z‖ < ‖z^2+c‖ := by
  have H := norm_sub_le (z^2+c) c
  rw [add_sub_cancel_right, norm_pow] at H
  nlinarith

/-- A small return forces boundedness up to the return. -/
lemma earlier {c : ℂ} {n : ℕ} (h : ‖(fun z : ℂ => z^2+c)^[n+1] 0‖ ≤ 2) :
    ∀ i ≤ n+1, ‖(fun z : ℂ => z^2+c)^[i] 0‖ ≤ 2 := by
  let f := fun z : ℂ => z^2+c
  change ‖f^[n+1] 0‖ ≤ 2 at h
  have runs {i : ℕ} (hi : 2 < ‖f^[i] 0‖) (hc : ‖c‖ ≤ ‖f^[i] 0‖) :
      ∀ j ≥ i, 2 < ‖f^[j] 0‖ ∧ ‖c‖ ≤ ‖f^[j] 0‖ := by
    intro j ij
    induction j, ij using Nat.le_induction with
    | base => exact ⟨hi,hc⟩
    | succ j _ ih =>
      have step := grows ih.1 ih.2
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans step, ih.2.trans step.le⟩
  have ce : ‖c‖ ≤ 2 := by
    by_contra! big
    have e : f^[1] 0 = c := by simp [f]
    exact h.not_gt (runs (i := 1) (by rwa [e]) (by rw [e]) (n+1) (by omega)).1
  intro i hi
  by_contra! large
  exact h.not_gt (runs (i := i) large (ce.trans large.le) _ hi).1

lemma perturb_step {z w c : ℂ} {a : ℝ} (ha : 0 ≤ a) (small : a ≤ 1)
    (bw : ‖w‖ ≤ 2) (d : ‖z-w‖ ≤ a*(1+a)) :
    ‖(z^2+c)-(w^2+c)‖ ≤ (4*a)*(1+4*a) := by
  rw [add_sub_add_right_eq_sub, sq_sub_sq, norm_mul]
  have hu : ‖z+w‖ ≤ 4+2*a := by
    have := norm_add_le z w
    have hz := norm_le_norm_sub_add z w
    nlinarith
  have mul := mul_le_mul hu d (norm_nonneg _) (by positivity)
  have last : (4+2*a)*(a*(1+a)) ≤ 4*a*(1+4*a) := by
    nlinarith only [sq_nonneg a, mul_le_mul_of_nonneg_right small (sq_nonneg a)]
  simpa only [mul_comm] using mul.trans last

/-- Through n+1 iterates, a disk at the critical point of radius r
propagates within 2·4^n r² of the critical value at time n+1. -/
lemma perturb {c z : ℂ} {n : ℕ} {r : ℝ} (hz : ‖z‖ ≤ r)
    (tiny : (4:ℝ)^n * r^2 ≤ 1)
    (past : ∀ i ≤ n, ‖(fun w : ℂ => w^2+c)^[i] 0‖ ≤ 2) :
    ‖(fun w : ℂ => w^2+c)^[n+1] z - (fun w : ℂ => w^2+c)^[n+1] 0‖ ≤
      2 * 4^n * r^2 := by
  let f := fun w : ℂ => w^2+c
  let a := fun i : ℕ => (4:ℝ)^i * r^2
  have sm (i) (hi : i ≤ n) : a i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi)
      (sq_nonneg r)).trans tiny
  have aux (i : ℕ) (hi : i ≤ n) :
      ‖f^[i+1] z - f^[i+1] 0‖ ≤ a i * (1+a i) := by
    induction i with
    | zero =>
      simp [f, a, norm_pow]
      nlinarith [norm_nonneg z, sq_nonneg (r^2)]
    | succ i ih =>
      have hin : i ≤ n := by omega
      have e : a (i+1) = 4*a i := by dsimp [a]; rw [pow_succ]; ring
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f _ 0, e]
      exact perturb_step (by dsimp [a]; positivity) (sm i hin) (past _ hi) (ih hin)
  calc
    _ ≤ a n * (1+a n) := aux n le_rfl
    _ ≤ a n * 2 := mul_le_mul_of_nonneg_left (by linarith [sm n le_rfl]) (by dsimp [a]; positivity)
    _ = _ := by dsimp [a]; ring

/-- A return smaller than the stated threshold traps all iterates of zero. -/
theorem trap {c : ℂ} (n : ℕ)
    (ret : ‖(fun z : ℂ => z^2+c)^[n+1] 0‖ ≤ 1 / (8 * 4^n)) : c ∈ mandelbrot := by
  let f := fun z : ℂ => z^2+c
  let r : ℝ := 1 / (4 * 4^n)
  have base : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  have rp : 0 < r := by dsimp [r]; positivity
  have rs : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ (by positivity)]; linarith
  have identity : 4^n * r^2 = r / 4 := by dsimp [r]; field_simp
  have ret' : ‖f^[n+1] 0‖ ≤ r/2 := by
    rw [show r/2 = 1/(8 * 4^n) by dsimp [r]; ring]
    exact ret
  have prev := earlier (c := c) (n := n) (show ‖f^[n+1] 0‖ ≤ 2 by linarith)
  have invariant (z : ℂ) (hz : ‖z‖ ≤ r) : ‖f^[n+1] z‖ ≤ r := by
    have d := perturb (n := n) (c := c) hz (by linarith) (fun i hi => prev i (by omega))
    change ‖f^[n+1] z - f^[n+1] 0‖ ≤ _ at d
    linarith [norm_le_norm_sub_add (f^[n+1] z) (f^[n+1] 0)]
  have multi (j : ℕ) : ‖f^[(n+1)*j] 0‖ ≤ r := by
    rw [Function.iterate_mul]
    induction j with
    | zero => simpa using rp.le
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact invariant _ ih
  refine ⟨4, ?_⟩
  intro j
  change ‖f^[j] 0‖ ≤ 4
  let z := f^[(n+1)*(j/(n+1))] 0
  have hz : ‖z‖ ≤ r := multi _
  conv_lhs =>
    arg 1
    rw [← Nat.mod_add_div j (n+1), Function.iterate_add_apply]
  change ‖f^[j % (n+1)] z‖ ≤ 4
  have low := Nat.mod_lt j (show 0 < n+1 by omega)
  cases eq : j % (n+1) with
  | zero => simpa using (hz.trans (rs.trans (by norm_num : (1:ℝ) ≤ 4)))
  | succ i =>
    have sm : 4^i * r^2 ≤ 4^n * r^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg r)
    have d := perturb (n := i) (c := c) hz (by linarith) (fun v hv => prev v (by omega))
    have p : ‖f^[i+1] 0‖ ≤ 2 := prev _ (by omega)
    change ‖f^[i+1] z - f^[i+1] 0‖ ≤ _ at d
    linarith [norm_le_norm_sub_add (f^[i+1] z) (f^[i+1] 0)]

/-- Two visits to this disk with a gap of n+1 also give a trap,
regardless of the time of the first visit. -/
theorem two_visits {c : ℂ} (m n : ℕ)
    (lo : ‖(fun z : ℂ => z^2+c)^[m] 0‖ ≤ 1 / (16 * 4^n))
    (hi : ‖(fun z : ℂ => z^2+c)^[m+(n+1)] 0‖ ≤ 1 / (16 * 4^n)) :
    c ∈ mandelbrot := by
  let f := fun z : ℂ => z^2+c
  let r : ℝ := 1 / (16 * 4^n)
  have base : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  have rp : 0 < r := by dsimp [r]; positivity
  have rs : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ (by positivity)]; linarith
  have idr : 4^n * r^2 = r / 16 := by dsimp [r]; field_simp
  change ‖f^[m+(n+1)] 0‖ ≤ r at hi
  rw [← Nat.add_assoc] at hi
  have prev := earlier (c := c) (n := m+n) (show ‖f^[m+n+1] 0‖ ≤ 2 by linarith)
  change ‖f^[m] 0‖ ≤ r at lo
  have d := perturb (n := n) (c := c) lo (by linarith) (fun i h => prev i (by omega))
  change ‖f^[n+1] (f^[m] 0) - f^[n+1] 0‖ ≤ _ at d
  rw [← Function.iterate_add_apply, show n+1+m = m+n+1 by omega, norm_sub_rev] at d
  apply trap n
  change ‖f^[n+1] 0‖ ≤ _
  rw [show (1:ℝ)/(8*4^n) = 2*r by dsimp [r]; ring]
  linarith [norm_le_norm_sub_add (f^[n+1] 0) (f^[m+n+1] 0)]

lemma continuous_iter (lam mu : ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => (fun z : ℂ => z^2 + (lam + t*mu))^[n] 0) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow 2).add (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))

/-- The non-clustering estimate holds on the entire outward half-line.
Continuity for each fixed pair of times includes the endpoint itself. -/
theorem exterior (lam mu : ℂ)
    (hb : BddAbove {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}) :
    let t := sSup {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}
    ∀ u : ℝ, t ≤ u → ∀ m n : ℕ,
      let g := fun z : ℂ => z^2 + (lam + u*mu)
      1 / (16 * 4^n) ≤ max ‖g^[m] 0‖ ‖g^[m+(n+1)] 0‖ := by
  intro t u hu m n
  let p := fun i : ℕ => fun v : ℝ => (fun z : ℂ => z^2 + (lam + v*mu))^[i] 0
  let W := {v : ℝ | 1 / (16 * 4^n) ≤ max ‖p m v‖ ‖p (m+(n+1)) v‖}
  have closed : IsClosed W := isClosed_le continuous_const
    ((continuous_iter lam mu m).norm.max (continuous_iter lam mu (m+(n+1))).norm)
  have sub : Ioi t ⊆ W := by
    intro v hv
    change 1 / (16 * 4^n) ≤ max ‖p m v‖ ‖p (m+(n+1)) v‖
    by_contra! h
    have both := max_lt_iff.mp h
    have mem : lam + (v:ℂ)*mu ∈ mandelbrot := two_visits m n both.1.le both.2.le
    exact (not_lt_of_ge (show v ≤ t from le_csSup hb mem)) hv
  have cl := closure_minimal sub closed
  rw [closure_Ioi] at cl
  exact cl hu

open Polynomial

/-- Rational prediction of just one critical iterate by its predecessors
suffices. The polynomial degrees are 1, 2, 4, ... so cancellation is impossible. -/
theorem prediction {c : ℂ} (n : ℕ) (a : ℕ → ℚ)
    (h : (fun z : ℂ => z^2+c)^[n+1] 0 =
      ∑ i ∈ Finset.range n, (a i : ℂ) * (fun z : ℂ => z^2+c)^[i+1] 0) :
    IsAlgebraic ℚ c := by
  let P : ℕ → ℚ[X] := Nat.rec X (fun _ q => q^2 + X)
  have succ (i : ℕ) : P (i+1) = (P i)^2 + X := rfl
  have deg (i : ℕ) : (P i).natDegree = 2^i := by
    induction i with
    | zero => exact natDegree_X
    | succ i ih =>
      have lt : (X : ℚ[X]).natDegree < ((P i)^2).natDegree := by
        rw [natDegree_X, natDegree_pow, ih]
        have := Nat.one_le_pow i 2 (by decide)
        omega
      rw [succ, natDegree_add_eq_left_of_natDegree_lt lt, natDegree_pow, ih, pow_succ, mul_comm]
  have evalP (i : ℕ) : aeval c (P i) = (fun z : ℂ => z^2+c)^[i+1] 0 := by
    induction i with
    | zero =>
      change aeval c X = (fun z : ℂ => z^2+c)^[1] 0
      simp
    | succ i ih =>
      rw [succ, map_add, map_pow, ih, aeval_X, Function.iterate_succ_apply' _ (i+1)]
  let Q : ℚ[X] := ∑ i ∈ Finset.range n, C (a i) * P i
  have le : Q.natDegree ≤ 2^n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Finset.mem_range.mp hi)
    exact (natDegree_C_mul_le _ _).trans (by rw [deg]; omega)
  refine ⟨P n - Q, ?_, ?_⟩
  · intro eq
    rw [← sub_eq_zero.mp eq, deg] at le
    have := Nat.one_le_pow n 2 (by decide)
    omega
  · rw [map_sub, evalP, sub_eq_zero, h]
    simp [Q, evalP]

theorem endpoint_of_prediction {lam mu : ℂ} (l : IsAlgebraic ℚ lam)
    (m : IsAlgebraic ℚ mu) (ne : mu ≠ 0) {t : ℝ}
    (alg : IsAlgebraic ℚ (lam + t*mu)) : IsAlgebraic ℚ t := by
  apply (isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp
  change IsAlgebraic ℚ (t : ℂ)
  rw [← mem_algebraicClosure_iff]
  have h := (algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr (alg.sub l))
    (mem_algebraicClosure_iff.mpr m)
  simpa [add_sub_cancel_left, ne] using h

lemma separated {p : ℕ → ℂ} {q : ℝ} (hq : 1 < q)
    (bound : ∀ m n : ℕ, 1 / (16 * 4^n) ≤ max ‖p m‖ ‖p (m+(n+1))‖)
    (m n : ℕ) (hm : q^m * ‖p m‖ < 1)
    (hn : q^(m+(n+1)) * ‖p (m+(n+1))‖ < 1) :
    q^m < 16 * 4^n := by
  have pos : 0 < q := by linarith
  have e : q^m * ‖p (m+(n+1))‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq.le (Nat.le_add_right m (n+1))) (norm_nonneg _)) hn
  have h : q^m * (1 / (16*4^n)) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound m n) (by positivity)) ?_
    rcases max_choice ‖p m‖ ‖p (m+(n+1))‖ with a|a
    · rwa [a]
    · rwa [a]
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul] at h
  exact h

/-- Returns are eventually larger than every fixed exponential threshold. -/
def H1 : Prop :=
  ∀ lam mu : ℂ, IsAlgebraic ℚ lam → IsAlgebraic ℚ mu →
    lam ∈ mandelbrot → mu ≠ 0 →
    let t := sSup {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}
    let f := fun z : ℂ => z^2 + (lam + t*mu)
    let p := fun i : ℕ => f^[i] 0
    Function.Injective p →
    (∀ n : ℕ, ∀ z : ℂ, 0 < n → f^[n] z = z →
      ‖∏ i ∈ Finset.range n, (2 * f^[i] z)‖ ≠ 1) →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖p n‖ < ε) →
    (∀ u : ℝ, t ≤ u → ∀ m n : ℕ,
      let g := fun z : ℂ => z^2 + (lam + u*mu)
      1 / (16 * 4^n) ≤ max ‖g^[m] 0‖ ‖g^[m+(n+1)] 0‖) →
    (∀ q : ℝ, 1 < q → ∃ N : ℕ, ∀ n ≥ N, 1 ≤ q^n * ‖p n‖) →
    ∃ n : ℕ, ∃ a : ℕ → ℚ, p (n+1) = ∑ i ∈ Finset.range n, (a i : ℂ) * p (i+1)

/-- Exponential returns with a quantitative restriction on every pair of times. -/
def H2 : Prop :=
  ∀ lam mu : ℂ, IsAlgebraic ℚ lam → IsAlgebraic ℚ mu →
    lam ∈ mandelbrot → mu ≠ 0 →
    let t := sSup {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}
    let f := fun z : ℂ => z^2 + (lam + t*mu)
    let p := fun i : ℕ => f^[i] 0
    Function.Injective p →
    (∀ n : ℕ, ∀ z : ℂ, 0 < n → f^[n] z = z →
      ‖∏ i ∈ Finset.range n, (2 * f^[i] z)‖ ≠ 1) →
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖p n‖ < ε) →
    (∀ u : ℝ, t ≤ u → ∀ m n : ℕ,
      let g := fun z : ℂ => z^2 + (lam + u*mu)
      1 / (16 * 4^n) ≤ max ‖g^[m] 0‖ ‖g^[m+(n+1)] 0‖) →
    (∃ q : ℝ, 1 < q ∧ q ≤ 2 ∧
      (∀ N : ℕ, ∃ n ≥ N, q^n * ‖p n‖ < 1) ∧
      ∀ m n : ℕ, q^m * ‖p m‖ < 1 → q^(m+(n+1)) * ‖p (m+(n+1))‖ < 1 →
        q^m < 16 * 4^n) →
    ∃ n : ℕ, ∃ a : ℕ → ℚ, p (n+1) = ∑ i ∈ Finset.range n, (a i : ℂ) * p (i+1)

theorem main : H1 → H2 → OMA.R_mo_124216_R2.H2 := by
  intro slow fast lam mu hl hm mem ne
  let t := sSup {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}
  let c := lam + (t : ℂ)*mu
  let f := fun z : ℂ => z^2+c
  let p := fun i : ℕ => f^[i] 0
  intro _ _ inj neutral recur
  change IsAlgebraic ℚ t
  by_cases hb : BddAbove {s : ℝ | lam + (s : ℂ)*mu ∈ mandelbrot}
  · have ext := exterior lam mu hb
    suffices h : ∃ n : ℕ, ∃ a : ℕ → ℚ,
        p (n+1) = ∑ i ∈ Finset.range n, (a i : ℂ) * p (i+1) by
      obtain ⟨n, a, eq⟩ := h
      exact endpoint_of_prediction hl hm ne (prediction (c := c) n a eq)
    by_cases cond : ∀ q : ℝ, 1 < q → ∃ N : ℕ, ∀ n ≥ N, 1 ≤ q^n * ‖p n‖
    · exact slow lam mu hl hm mem ne inj neutral recur ext cond
    push Not at cond
    obtain ⟨q, hq, frequently⟩ := cond
    let r := min q 2
    have hr : 1 < r := lt_min hq (by norm_num)
    apply fast lam mu hl hm mem ne inj neutral recur ext
    refine ⟨r, hr, min_le_right _ _, ?_, separated (p := p) hr (ext t le_rfl)⟩
    intro N
    obtain ⟨n, hn, ret⟩ := frequently N
    have le : r^n ≤ q^n := pow_le_pow_left₀ (by linarith) (min_le_left _ _) _
    exact ⟨n, hn, (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt ret⟩
  · rw [show t = 0 from Real.sSup_of_not_bddAbove hb]
    exact isAlgebraic_zero

end OMA.R_mo_124216_R2_H2_R1
