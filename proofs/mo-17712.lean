import OMAStatements.S_mo_17712
import Mathlib

namespace OMA.S_mo_17712.Proof

open OMA.S_mo_17712

/-- The multilinear form of the coefficient array. -/
noncomputable def M {N : ℕ} (A : Coeff N) (a b c d : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * a i * b j * c k * d l

lemma M12 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A b a c d := by
  unfold M
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(hA i j k l).1]
  ring

lemma M23 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A a c b d := by
  unfold M
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [(hA i j k l).2.1]
  ring

lemma M34 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A a b d c := by
  unfold M
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [(hA i j k l).2.2]
  ring

lemma quartic_eq_M {N : ℕ} (A : Coeff N) (x : Fin N → ℝ) : quartic A x = M A x x x x := rfl

lemma M_first {N : ℕ} (A : Coeff N) (v x : Fin N → ℝ) :
    M A v x x x = ∑ i, v i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  unfold M
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma quartic_smul {N : ℕ} (A : Coeff N) (c : ℝ) (x : Fin N → ℝ) :
    quartic A (c • x) = c ^ 4 * quartic A x := by
  simp only [quartic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma continuous_quartic {N : ℕ} (A : Coeff N) : Continuous (quartic A) := by
  unfold quartic
  fun_prop

lemma hasDerivAt_quartic {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (x v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => quartic A (x + t • v)) (4 * M A v x x x) 0 := by
  have hl : ∀ m, HasDerivAt (fun t : ℝ => (x + t • v) m) (v m) 0 := by
    intro m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v m)).const_add (x m)
  have key : ∀ i j k l, HasDerivAt
      (fun t : ℝ => A i j k l * (x + t • v) i * (x + t • v) j * (x + t • v) k * (x + t • v) l)
      (A i j k l * v i * x j * x k * x l + A i j k l * x i * v j * x k * x l +
        A i j k l * x i * x j * v k * x l + A i j k l * x i * x j * x k * v l) 0 := by
    intro i j k l
    have h := ((((hl i).const_mul (A i j k l)).fun_mul (hl j)).fun_mul (hl k)).fun_mul (hl l)
    exact h.congr_deriv (by simp <;> ring)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => key i j k l))))
  have hD : (∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * v i * x j * x k * x l +
      A i j k l * x i * v j * x k * x l + A i j k l * x i * x j * v k * x l +
      A i j k l * x i * x j * x k * v l)) =
      M A v x x x + M A x v x x + M A x x v x + M A x x x v := by
    unfold M
    simp only [Finset.sum_add_distrib]
  have e2 : M A x v x x = M A v x x x := M12 hA _ _ _ _
  have e3 : M A x x v x = M A v x x x := (M23 hA _ _ _ _).trans (M12 hA _ _ _ _)
  have e4 : M A x x x v = M A v x x x :=
    (M34 hA _ _ _ _).trans ((M23 hA _ _ _ _).trans (M12 hA _ _ _ _))
  rw [hD, e2, e3, e4] at hsum
  exact hsum.congr_deriv (by ring)

lemma sphere_bound {N : ℕ} (A : Coeff N) (f0 : ℝ)
    (hmin : ∀ u : Fin N → ℝ, ∑ i, u i ^ 2 = 1 → f0 ≤ quartic A u) (w : Fin N → ℝ) :
    f0 * (∑ i, w i ^ 2) ^ 2 ≤ quartic A w := by
  set q := ∑ i, w i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hq0.eq_or_lt with h0 | hpos
  · have hw : w = 0 := by
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).1 h0.symm i
        (Finset.mem_univ _)
      simpa using this
    rw [← h0, hw]
    simp [quartic]
  · set c := (Real.sqrt q)⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hpos)
    have hu : ∑ i, (c • w) i ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← hq, hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have h1 := hmin _ hu
    rw [quartic_smul] at h1
    have hc4 : c ^ 4 * q ^ 2 = 1 := by
      rw [hc, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow, Real.sq_sqrt hpos.le]
      field_simp
    have hq2 : 0 < q ^ 2 := by positivity
    calc f0 * q ^ 2 ≤ c ^ 4 * quartic A w * q ^ 2 := mul_le_mul_of_nonneg_right h1 hq2.le
      _ = quartic A w * (c ^ 4 * q ^ 2) := by ring
      _ = quartic A w := by rw [hc4, mul_one]

end OMA.S_mo_17712.Proof

open OMA.S_mo_17712 OMA.S_mo_17712.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx1, hx⟩
    by_contra hr
    push Not at hr
    have hq : quartic A x = r := by
      calc quartic A x = M A x x x x := rfl
        _ = ∑ i, x i * (r * x i) := by rw [M_first]; simp only [hx]
        _ = r * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = r := by rw [hx1, mul_one]
    set t : ℝ := |b| / (-r) + 1 with ht
    have hb0 : 0 ≤ |b| / (-r) := div_nonneg (abs_nonneg _) (by linarith)
    have ht1 : 1 ≤ t := by linarith
    have h4 : t ≤ t ^ 4 := by
      have := pow_le_pow_right₀ ht1 (show 1 ≤ 4 by norm_num)
      simpa using this
    have h5 := hb (t • x)
    rw [quartic_smul, hq] at h5
    have h6 : t ^ 4 * r ≤ t * r := by nlinarith
    have h7 : t * r = -|b| + r := by
      rw [ht, add_mul, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hr.ne]
      ring
    linarith [neg_abs_le b]
  · intro h
    refine ⟨0, fun y => ?_⟩
    by_contra hy
    push Not at hy
    set S : Set (Fin N → ℝ) := {x | ∑ i, x i ^ 2 = 1} with hS
    have hSc : IsCompact S := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_eq (by fun_prop) continuous_const
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun x hx => ?_⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        have h1 : x i ^ 2 ≤ 1 := by
          rw [← (show ∑ i, x i ^ 2 = 1 from hx)]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        nlinarith [sq_abs (x i), abs_nonneg (x i)]
    have hfy := sphere_bound A (quartic A y)
    -- a point of the sphere
    have hqy : 0 < ∑ i, y i ^ 2 := by
      rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i)).eq_or_lt
        with h0 | h0
      · have hw : y = 0 := by
          ext i
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).1 h0.symm i
            (Finset.mem_univ _)
          simpa using this
        rw [hw] at hy
        simp [quartic] at hy
      · exact h0
    set c := (Real.sqrt (∑ i, y i ^ 2))⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hqy)
    have hyS : c • y ∈ S := by
      show ∑ i, (c • y) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [hc, inv_pow, Real.sq_sqrt hqy.le, inv_mul_cancel₀ hqy.ne']
    obtain ⟨x0, hx0S, hmin⟩ := hSc.exists_isMinOn ⟨_, hyS⟩ (continuous_quartic A).continuousOn
    have hmin' : ∀ u : Fin N → ℝ, ∑ i, u i ^ 2 = 1 → quartic A x0 ≤ quartic A u :=
      fun u hu => hmin hu
    have hfx0 : quartic A x0 < 0 := by
      refine lt_of_le_of_lt (hmin hyS) ?_
      rw [quartic_smul]
      exact mul_neg_of_pos_of_neg (by positivity) hy
    set f0 := quartic A x0 with hf0
    have hx0 : ∑ i, x0 i ^ 2 = 1 := hx0S
    have heig : IsRealUnitEigenvalue A f0 := by
      refine ⟨x0, hx0, fun m => ?_⟩
      set v : Fin N → ℝ := Pi.single m 1 with hv
      have hg : HasDerivAt (fun t : ℝ => ∑ i, (x0 + t • v) i ^ 2) (∑ i, 2 * x0 i * v i) 0 := by
        have hl' : ∀ i, HasDerivAt (fun t : ℝ => (x0 + t • v) i ^ 2) (2 * x0 i * v i) 0 := by
          intro i
          have h1 : HasDerivAt (fun t : ℝ => (x0 + t • v) i) (v i) 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x0 i)
          exact (h1.fun_pow 2).congr_deriv (by simp <;> ring)
        exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hl' i)
      have hd := (hasDerivAt_quartic hA x0 v).sub ((hg.pow 2).const_mul f0)
      have hloc : IsLocalMin (fun t : ℝ => quartic A (x0 + t • v) -
          f0 * (∑ i, (x0 + t • v) i ^ 2) ^ 2) 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        have := sphere_bound A f0 hmin' (x0 + t • v)
        simp only [zero_smul, add_zero, hx0, one_pow, mul_one, sub_self]
        linarith
      have hz := hloc.hasDerivAt_eq_zero hd
      simp only [zero_smul, add_zero, hx0] at hz
      rw [M_first] at hz
      have hs1 : ∑ i, v i * ∑ j, ∑ k, ∑ l, A i j k l * x0 j * x0 k * x0 l =
          ∑ j, ∑ k, ∑ l, A m j k l * x0 j * x0 k * x0 l := by
        rw [Finset.sum_eq_single m]
        · simp [hv]
        · intro b _ hb
          simp [hv, Pi.single_apply, hb]
        · simp
      have hs2 : ∑ i, 2 * x0 i * v i = 2 * x0 m := by
        rw [Finset.sum_eq_single m]
        · simp [hv]
        · intro b _ hb
          simp [hv, Pi.single_apply, hb]
        · simp
      rw [hs1, hs2] at hz
      push_cast at hz
      linarith
    exact absurd (h _ heig) (not_le.2 hfx0)
