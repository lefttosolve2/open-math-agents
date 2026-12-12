import OMAStatements.S_mo_191383
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Real OMA.S_mo_191383

private lemma differentiate (r b t : ℝ) :
    deriv (lift r b) t = b*(exp (-r*t)*(-r)) := by
  have h := ((((hasDerivAt_id' t).const_mul (-r)).exp).const_mul b).deriv
  unfold lift
  simpa only [mul_one] using h

private lemma exponential (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), exp (-r*t)^2) = 1/(2*r) := by
  have eq (t : ℝ) : exp (-r*t)^2 = exp ((-2*r)*t) := by
    rw [sq,← exp_add]
    congr 1
    ring
  simp_rw [eq]
  rw [integral_exp_mul_Ioi (by linarith)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_191383.main := by
  intro a ha
  refine ⟨?_,?_,?_⟩
  · intro u v E int prod ibp en
    have le (i) : a i*(u i 0)^2 ≤ energy (a i) (u i) (v i) := by
      have h := integral_mono ((prod i).integrable.const_mul (-a i)) (int i).integrable
        (show (fun t => -a i*(2*u i t*v i t)) ≤
          (fun t => (v i t)^2+(a i*u i t)^2) from
          fun t => by nlinarith [sq_nonneg (v i t+a i*u i t)])
      rw [integral_const_mul, ibp] at h
      unfold energy
      simpa using h
    have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i).le (sq_nonneg _))
      le en.summable
    exact ⟨hs, hasSum_le le hs.hasSum en⟩
  · intro b N h
    refine ⟨fun i => by simp [lift], ?_⟩
    convert! h using 1
    funext i
    unfold energy
    have e (t : ℝ) : (deriv (lift (a i) (b i)) t)^2 + (a i*lift (a i) (b i) t)^2 =
        (2*(a i)^2*(b i)^2) * exp (-a i*t)^2 := by
      rw [differentiate]
      unfold lift
      ring
    simp_rw [e]
    rw [integral_const_mul, exponential _ (ha i)]
    have hi := ha i
    field_simp
  · intro C hc
    let r := 1/(C+1)
    have hr : 0 < r := by unfold r; positivity
    refine ⟨r, hr, ?_⟩
    have e (t : ℝ) : (deriv (lift r 1) t)^2 = r^2 * exp (-r*t)^2 := by
      rw [differentiate]
      ring
    simp_rw [e]
    rw [integral_const_mul,exponential _ hr]
    simp only [lift,one_mul]
    rw [exponential _ hr, ← mul_assoc]
    exact mul_lt_of_lt_one_left (by positivity) (by unfold r; field_simp; nlinarith)
