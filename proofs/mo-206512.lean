import OMAStatements.S_mo_206512
import Mathlib

-- Problem: mo-206512
-- Upstream: https://mathoverflow.net/questions/206512
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_206512
open OMA.S_mo_206512 intervalIntegral
variable {a b : ℝ} {f g : ℝ → ℝ}

lemma monoInt (h : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (p : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  integral_mono_on h (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) p

lemma distanceInt (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (∫ y in a..b, |x-y|) = x^2 - (a+b)*x + (a^2+b^2)/2 := by
  have hc : Continuous (fun y : ℝ => |x-y|) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a x) (hc.intervalIntegrable x b)]
  have l : (∫ y in a..x, |x-y|) = ∫ y in a..x, x-y := by
    apply integral_congr
    rw [Set.uIcc_of_le hx.1]
    exact fun y hy => abs_of_nonneg (sub_nonneg.mpr hy.2)
  have r : (∫ y in x..b, |x-y|) = ∫ y in x..b, y-x := by
    apply integral_congr
    rw [Set.uIcc_of_le hx.2]
    exact fun y hy => (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hy.1))
  rw [l, r, integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, integral_const, integral_id, integral_id, smul_eq_mul, smul_eq_mul]
  ring

lemma cs (h : a ≤ b) (hg : Continuous g) :
    (∫ t in a..b, g t)^2 ≤ (b-a) * ∫ t in a..b, g t ^ 2 := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  let d := ∫ t in a..b, g t
  have p := monoInt h (f := fun t => (2*(b-a)*d)*g t)
    (g := fun t => (b-a)^2 * g t ^ 2 + d^2) (by fun_prop) (by fun_prop)
    (fun t _ => by nlinarith [sq_nonneg ((b-a)*g t-d)])
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at p
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  dsimp [d] at p
  linarith

lemma pairBound (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x-f y| ≤ (∫ t in a..b, |g t|) ∧
    (f x-f y)^2 ≤ |x-y| * ∫ t in a..b, g t ^ 2 := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, ← neg_sub (f y) (f x), neg_sq, abs_sub_comm x]
    exact this y x hy hx (le_of_not_ge h)
  rw [← integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable y x),
    abs_of_nonneg (sub_nonneg.mpr h)]
  constructor
  · exact (abs_integral_le_integral_abs h).trans (integral_mono_interval hy.1 h hx.2
      (Filter.Eventually.of_forall fun t => abs_nonneg _) (hg.abs.intervalIntegrable _ _))
  · exact (cs h hg).trans (mul_le_mul_of_nonneg_left (integral_mono_interval hy.1 h hx.2
      (Filter.Eventually.of_forall fun t => sq_nonneg _) ((hg.pow 2).intervalIntegrable _ _))
      (sub_nonneg.mpr h))

lemma meanBound (h : a < b) (hf : Continuous f) (hz : (∫ t in a..b, f t) = 0)
    (x : ℝ) (hg : Continuous g) (p : ∀ y ∈ Set.Icc a b, |f x-f y| ≤ g y) :
    (b-a)*|f x| ≤ ∫ y in a..b, g y := by
  have q := (abs_integral_le_integral_abs (f := fun y => f x-f y) h.le).trans
    (monoInt h.le (by fun_prop) hg p)
  rw [integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _), hz, sub_zero,
    integral_const, smul_eq_mul, abs_mul, abs_of_pos (sub_pos.mpr h)] at q
  exact q

lemma supStep (h : a < b) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (hz : (∫ t in a..b, f t) = 0)
    (M : ℝ) (hm : 0 ≤ M) (p : ∀ y ∈ Set.Icc a b, |g y| ≤ M)
    (x : ℝ) (hx : x ∈ Set.Icc a b) : |f x| ≤ (b-a)/2*M := by
  have diff : ∀ z ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f z-f y| ≤ |z-y| *M := by
    intro z hz' y hy
    wlog e : y ≤ z generalizing y z
    · rw [abs_sub_comm, abs_sub_comm z]
      exact this y hy z hz' (le_of_not_ge e)
    have q := monoInt e hg.abs (g := fun _ => M) continuous_const
      (fun t ht => p t ⟨hy.1.trans ht.1, ht.2.trans hz'.2⟩)
    rw [integral_const, smul_eq_mul] at q
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable y z),
      abs_of_nonneg (sub_nonneg.mpr e)]
    exact (abs_integral_le_integral_abs e).trans q
  have q := meanBound h hf hz x (g := fun y => |x-y| *M) (by fun_prop) (diff x hx)
  rw [integral_mul_const, distanceInt x hx] at q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) hm]

lemma sqStep (h : a < b) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (hz : (∫ t in a..b, f t) = 0) :
    (∫ t in a..b, f t ^ 2) ≤ (b-a)^2/6 * ∫ t in a..b, g t ^ 2 := by
  let E := ∫ t in a..b, g t ^ 2
  let A := ∫ t in a..b, f t ^ 2
  have p : ∀ x ∈ Set.Icc a b, (b-a)*f x^2 + A ≤ (x^2-(a+b)*x+(a^2+b^2)/2)*E := by
    intro x hx
    have q := monoInt h.le (f := fun y => f x^2 - (2*f x)*f y + f y^2)
      (g := fun y => |x-y| *E) (by fun_prop) (by fun_prop)
      (fun y hy => by linarith only [(pairBound hg hd x y hx hy).2,
        show |x-y| *E = |x-y| *(∫ t in a..b, g t^2) from rfl])
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, hz, mul_zero,
      sub_zero, integral_const, smul_eq_mul, integral_mul_const, distanceInt x hx] at q
    exact q
  have q := monoInt h.le (by fun_prop) (by fun_prop) p
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    integral_const_mul, integral_const, smul_eq_mul, integral_mul_const,
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul, integral_id, integral_pow, integral_const, smul_eq_mul] at q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  dsimp [A,E] at q
  norm_num at q
  linarith only [q]

lemma iterateBound {m : ℕ} {u : ℝ → ℝ} (hu : ContDiff ℝ m u)
    (hz : HasZeroMoments m a b u) (P : (ℝ → ℝ) → ℝ → Prop)
    (C B : ℝ) (hc : 0 ≤ C) (hb : 0 ≤ B) (base : P (iteratedDeriv m u) B)
    (step : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ t, HasDerivAt f (g t) t) →
      (∫ t in a..b, f t) = 0 → ∀ D, 0 ≤ D → P g D → P f (C*D)) :
    ∀ j ≤ m, P (iteratedDeriv j u) (C^(m-j)*B) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simpa using base
  | of_succ k hk ih =>
    rw [show m-k = m-(k+1)+1 by omega, pow_succ', mul_assoc]
    apply step _ _ (hu.continuous_iteratedDeriv k (by exact_mod_cast hk.le))
      (hu.continuous_iteratedDeriv (k+1) (by exact_mod_cast hk)) _ (hz k hk) _ (by positivity) ih
    intro t
    rw [iteratedDeriv_succ]
    exact (hu.differentiable_iteratedDeriv k (by exact_mod_cast hk) t).hasDerivAt

lemma sqBound (h : a < b) (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ m u)
    (hz : HasZeroMoments m a b u) : ∀ j ≤ m,
    sobolevL2SeminormSq j a b u ≤ ((b-a)^2/6)^(m-j)*sobolevL2SeminormSq m a b u :=
  iterateBound hu hz (fun f D => (∫ t in a..b, f t^2) ≤ D) _ _
    (by positivity) (integral_nonneg h.le fun _ _ => sq_nonneg _) le_rfl
    (fun _ _ hf hg hd z _ _ p => (sqStep h hf hg hd z).trans
      (mul_le_mul_of_nonneg_left p (by positivity)))

lemma projection (h : a < b) (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ m u) :
    ∃ q : ℝ → ℝ, IsPolyDegLt m q ∧ ContDiff ℝ m (fun x => u x - q x) ∧
      HasZeroMoments m a b (fun x => u x - q x) ∧
      ∀ x, iteratedDeriv m (fun y => u y - q y) x = iteratedDeriv m u x := by
  induction m generalizing u with
  | zero =>
    refine ⟨fun _ => 0, ⟨fun _ => 0, by simp⟩, ?_, ?_, ?_⟩
    · simpa using hu
    · intro k hk
      omega
    · simp
  | succ n ih =>
    rw [Nat.cast_succ] at hu
    obtain ⟨q, ⟨c, hc⟩, _, hz, he⟩ := ih (deriv u) hu.deriv'
    let r := fun x : ℝ => ∑ i : Fin n, c i / ((i.val : ℝ)+1) * x^(i.val+1)
    have hr : ContDiff ℝ (↑n+1) r := by unfold r; fun_prop
    have dr : ∀ x, HasDerivAt r (q x) x := by
      intro x
      rw [hc]
      unfold r
      apply HasDerivAt.fun_sum
      intro i _
      have d := ((hasDerivAt_id' x).pow (i.val+1)).const_mul (c i / ((i.val : ℝ)+1))
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at d
      convert d using 1
      all_goals first | rfl | field_simp
    let C := (∫ t in a..b, u t-r t)/(b-a)
    have de : deriv (fun x => u x-(C+r x)) = fun x => deriv u x-q x := by
      funext x
      exact (((hu.differentiable (by simp) x).hasDerivAt).sub ((dr x).const_add C)).deriv
    refine ⟨fun x => C+r x, ⟨Fin.cons C (fun i : Fin n => c i / ((i.val : ℝ)+1)), ?_⟩,
      ?_, ?_, ?_⟩
    · intro x
      simp [Fin.sum_univ_succ, r]
    · rw [Nat.cast_succ]
      exact hu.sub (contDiff_const.add hr)
    · intro k hk
      cases k with
      | zero =>
        rw [iteratedDeriv_zero]
        simp_rw [← sub_sub, sub_right_comm (u _) C]
        rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const, integral_const, smul_eq_mul]
        unfold C
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne'), sub_self]
      | succ k =>
        rw [iteratedDeriv_succ', de]
        exact hz k (by omega)
    · intro x
      rw [iteratedDeriv_succ', de, iteratedDeriv_succ']
      exact he x

end OMA.Aux_mo_206512

open OMA.S_mo_206512 OMA.Aux_mo_206512 intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_206512.main := by
  refine ⟨⟨?_, ?_⟩, fun _ _ h => sqBound h, ?_, ?_, ?_⟩
  · intro a b h m u M hu hz hm p
    exact iterateBound hu hz (fun f D => ∀ x ∈ Set.Icc a b, |f x| ≤ D)
      ((b-a)/2) M (by linarith) hm p (fun _ _ => supStep h)
  · intro a b h
    dsimp only
    refine ⟨by fun_prop, ?_, ?_, ?_⟩
    · intro k hk
      rw [show k = 0 by omega, iteratedDeriv_zero,
        integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, integral_const, smul_eq_mul]
      ring
    · intro x _
      simp [iteratedDeriv_one]
    · rw [iteratedDeriv_zero, abs_of_nonneg (by linarith)]
      ring
  · intro a b h m u hu hz
    refine iterateBound hu hz (fun f D => (∫ t in a..b, |f t|) ≤ D) (b-a)
      (sobolevL1Seminorm m a b u) (sub_nonneg.mpr h.le)
      (integral_nonneg h.le fun _ _ => abs_nonneg _) le_rfl ?_
    intro f g hf hg hd z D _ p
    have q := monoInt h.le hf.abs (g := fun _ => D) continuous_const (fun x hx => by
      have r := meanBound h hf z x (g := fun _ => D) continuous_const
        (fun y hy => (pairBound hg hd x y hx hy).1.trans p)
      rw [integral_const, smul_eq_mul] at r
      exact le_of_mul_le_mul_left r (sub_pos.mpr h))
    rwa [integral_const, smul_eq_mul] at q
  · intro d m hm R M hR hM G diam u hu x hx y hy
    obtain _ | n := m
    · omega
    obtain ⟨hc, hb⟩ := hu x hx y hy
    rw [Nat.cast_succ, ← Set.uIcc_of_le (zero_le_one' ℝ)] at hc
    obtain ⟨t, ht, eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := n) zero_ne_one hc
    rw [Set.uIoo_of_lt zero_lt_one] at ht
    have e : lineSegment y x 1 = x := by ext i; simp [lineSegment]
    rw [Set.uIcc_of_le zero_le_one, e, sub_zero, one_pow, mul_one] at eq
    rw [Nat.add_sub_cancel, eq, abs_div, abs_of_nonneg (Nat.cast_nonneg (n+1).factorial : (0 : ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right ((hb t ⟨ht.1.le, ht.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.mpr ⟨hR, diam x hx y hy⟩) _) hM)) (by positivity)
  · intro a b h m u hu
    have pr := projection h m u hu
    refine ⟨pr, ?_⟩
    obtain ⟨q, hq, hv, hz, he⟩ := pr
    intro F K hk inv bound
    let v := fun x => u x-q x
    have eq : sobolevL2SeminormSq m a b v = sobolevL2SeminormSq m a b u := by
      unfold sobolevL2SeminormSq v
      simp_rw [he]
    rw [← inv u q hq, mul_assoc, Finset.sum_mul]
    apply (bound v hv).trans
    apply mul_le_mul_of_nonneg_left _ hk
    apply Finset.sum_le_sum
    intro j hj
    have p := sqBound h m v hv hz j (by have := Finset.mem_range.mp hj; omega)
    rw [eq] at p
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt p
