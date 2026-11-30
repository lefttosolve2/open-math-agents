import OMAStatements.S_mo_337540
import Mathlib

namespace OMA.MO337540

open OMA.S_mo_337540

abbrev E4 := EuclideanSpace ℝ (Fin (3 + 1))
abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))

/-- upper cone -/
def C1 : Set E4 := {y | |y 0| + |y 1| + |y 2| < y 3}
/-- upper half of the bridge -/
def C2 : Set E4 := {y | 10 - y 2 < y 3}
/-- lower cone (apex shifted by 5 in the coordinate that is projected away) -/
def C3 : Set E4 := {y | y 3 < -(|y 0| + |y 1 - 5| + |y 2|)}
/-- lower half of the bridge -/
def C4 : Set E4 := {y | y 3 < y 2 - 10}

/-- the domain -/
def X : Set E4 := C1 ∪ C2 ∪ C3 ∪ C4

lemma cont_coord (i : Fin 4) : Continuous fun y : E4 => y i := by fun_prop

lemma X_open : IsOpen X := by
  have c0 := cont_coord 0
  have c1 := cont_coord 1
  have c2 := cont_coord 2
  have c3 := cont_coord 3
  refine ((IsOpen.union (IsOpen.union ?_ ?_) ?_).union ?_)
  · exact isOpen_lt (by fun_prop) c3
  · exact isOpen_lt (by fun_prop) c3
  · exact isOpen_lt c3 (by fun_prop)
  · exact isOpen_lt c3 (by fun_prop)

lemma C1_convex : Convex ℝ C1 := by
  intro x hx y hy a b ha hb hab
  simp only [C1, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h0 := abs_add_le (a * x 0) (b * y 0)
  have h1 := abs_add_le (a * x 1) (b * y 1)
  have h2 := abs_add_le (a * x 2) (b * y 2)
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1 h2
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

lemma C3_convex : Convex ℝ C3 := by
  intro x hx y hy a b ha hb hab
  simp only [C3, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have h0 := abs_add_le (a * x 0) (b * y 0)
  have h1 := abs_add_le (a * (x 1 - 5)) (b * (y 1 - 5))
  have h2 := abs_add_le (a * x 2) (b * y 2)
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1 h2
  have e : a * x 1 + b * y 1 - 5 = a * (x 1 - 5) + b * (y 1 - 5) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

lemma C2_convex : Convex ℝ C2 := by
  intro x hx y hy a b ha hb hab
  simp only [C2, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

lemma C4_convex : Convex ℝ C4 := by
  intro x hx y hy a b ha hb hab
  simp only [C4, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

/-- point of the bridge joining everything -/
noncomputable def q12 : E4 := !₂[0, 0, 20, 100]
noncomputable def q24 : E4 := !₂[0, 0, 20, 0]
noncomputable def q34 : E4 := !₂[0, 5, 20, -100]

lemma X_conn : IsConnected X := by
  have h12 : IsPreconnected (C1 ∪ C2) :=
    IsPreconnected.union q12 (by simp [C1, q12]; norm_num) (by simp [C2, q12]; norm_num)
      C1_convex.isPreconnected C2_convex.isPreconnected
  have h34 : IsPreconnected (C3 ∪ C4) :=
    IsPreconnected.union q34 (by simp [C3, q34]; norm_num) (by simp [C4, q34]; norm_num)
      C3_convex.isPreconnected C4_convex.isPreconnected
  have h124 : IsPreconnected (C1 ∪ C2 ∪ C4) :=
    IsPreconnected.union q24 (Or.inr (by simp [C2, q24]; norm_num)) (by simp [C4, q24]; norm_num)
      h12 C4_convex.isPreconnected
  have hall : IsPreconnected ((C1 ∪ C2 ∪ C4) ∪ (C3 ∪ C4)) :=
    IsPreconnected.union q24 (Or.inr (by simp [C4, q24]; norm_num))
      (Or.inr (by simp [C4, q24]; norm_num)) h124 h34
  have e : X = (C1 ∪ C2 ∪ C4) ∪ (C3 ∪ C4) := by
    unfold X
    ext y
    simp only [Set.mem_union]
    tauto
  rw [e]
  exact ⟨⟨q24, Or.inl (Or.inr (by simp [C4, q24]; norm_num))⟩, hall⟩


lemma sep13 {y z : E4} (hy : y ∈ C1) (hz : z ∈ C3) : 2 ≤ dist y z := by
  by_contra h
  rw [not_le] at h
  have d1 := lt_of_le_of_lt (PiLp.dist_apply_le y z 1) h
  have d3 := lt_of_le_of_lt (PiLp.dist_apply_le y z 3) h
  rw [Real.dist_eq, abs_lt] at d1 d3
  simp only [C1, C3, Set.mem_ofPred_eq] at hy hz
  linarith [abs_nonneg (y 0), abs_nonneg (y 2), abs_nonneg (z 0), abs_nonneg (z 2),
    le_abs_self (y 1), neg_abs_le (z 1 - 5)]

lemma sep14 {y z : E4} (hy : y ∈ C1) (hz : z ∈ C4) : 2 ≤ dist y z := by
  by_contra h
  rw [not_le] at h
  have d2 := lt_of_le_of_lt (PiLp.dist_apply_le y z 2) h
  have d3 := lt_of_le_of_lt (PiLp.dist_apply_le y z 3) h
  rw [Real.dist_eq, abs_lt] at d2 d3
  simp only [C1, C4, Set.mem_ofPred_eq] at hy hz
  linarith [abs_nonneg (y 0), abs_nonneg (y 1), le_abs_self (y 2)]

lemma sep32 {y z : E4} (hy : y ∈ C3) (hz : z ∈ C2) : 2 ≤ dist y z := by
  by_contra h
  rw [not_le] at h
  have d2 := lt_of_le_of_lt (PiLp.dist_apply_le y z 2) h
  have d3 := lt_of_le_of_lt (PiLp.dist_apply_le y z 3) h
  rw [Real.dist_eq, abs_lt] at d2 d3
  simp only [C3, C2, Set.mem_ofPred_eq] at hy hz
  linarith [abs_nonneg (y 0), abs_nonneg (y 1 - 5), le_abs_self (y 2)]

lemma abs3 (a b c a' b' c' d : ℝ) (h0 : |a - a'| ≤ d) (h1 : |b - b'| ≤ d) (h2 : |c - c'| ≤ d) :
    |(|a| + |b| + |c|) - (|a'| + |b'| + |c'|)| ≤ 3 * d := by
  have e0 := abs_sub_abs_le_abs_sub a a'
  have e0' := abs_sub_abs_le_abs_sub a' a
  have e1 := abs_sub_abs_le_abs_sub b b'
  have e1' := abs_sub_abs_le_abs_sub b' b
  have e2 := abs_sub_abs_le_abs_sub c c'
  have e2' := abs_sub_abs_le_abs_sub c' c
  rw [abs_sub_comm] at e0' e1' e2'
  rw [abs_le]
  constructor <;> linarith

lemma coord_le (p q : E3) (i : Fin 3) : |p i - q i| ≤ dist p q := by
  have := PiLp.dist_apply_le p q i
  rwa [Real.dist_eq] at this

/-- chart function for the upper part -/
noncomputable def F1 (p : E3) : ℝ := min (|p 0| + |p 1| + |p 2|) (10 - p 2)
/-- chart function for the lower part (after `x ↦ -x`) -/
noncomputable def F2 (p : E3) : ℝ := min (|p 0| + |p 1 + 5| + |p 2|) (p 2 + 10)
/-- chart function for the bridge (after swapping the last two coordinates) -/
noncomputable def F3 (p : E3) : ℝ := 10 - |p 2|

lemma F1_lip : LipschitzWith 3 F1 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq]
  have hd : (0 : ℝ) ≤ dist p q := dist_nonneg
  have h := abs_min_sub_min_le_max (|p 0| + |p 1| + |p 2|) (10 - p 2) (|q 0| + |q 1| + |q 2|) (10 - q 2)
  have h1 := abs3 (p 0) (p 1) (p 2) (q 0) (q 1) (q 2) (dist p q) (coord_le p q 0) (coord_le p q 1)
    (coord_le p q 2)
  have h2 : |(10 - p 2) - (10 - q 2)| ≤ 3 * dist p q := by
    have := coord_le p q 2
    rw [show (10 - p 2) - (10 - q 2) = -(p 2 - q 2) by ring, abs_neg]
    linarith
  have : ((3 : NNReal) : ℝ) = 3 := by norm_num
  rw [this]
  exact h.trans (max_le h1 h2)

lemma F2_lip : LipschitzWith 3 F2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq]
  have hd : (0 : ℝ) ≤ dist p q := dist_nonneg
  have h := abs_min_sub_min_le_max (|p 0| + |p 1 + 5| + |p 2|) (p 2 + 10)
    (|q 0| + |q 1 + 5| + |q 2|) (q 2 + 10)
  have h1 := abs3 (p 0) (p 1 + 5) (p 2) (q 0) (q 1 + 5) (q 2) (dist p q) (coord_le p q 0)
    (by rw [show p 1 + 5 - (q 1 + 5) = p 1 - q 1 by ring]; exact coord_le p q 1) (coord_le p q 2)
  have h2 : |(p 2 + 10) - (q 2 + 10)| ≤ 3 * dist p q := by
    have := coord_le p q 2
    rw [show (p 2 + 10) - (q 2 + 10) = p 2 - q 2 by ring]
    linarith
  have : ((3 : NNReal) : ℝ) = 3 := by norm_num
  rw [this]
  exact h.trans (max_le h1 h2)

lemma F3_lip : LipschitzWith 3 F3 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq]
  have hd : (0 : ℝ) ≤ dist p q := dist_nonneg
  have e2 := abs_sub_abs_le_abs_sub (p 2) (q 2)
  have e2' := abs_sub_abs_le_abs_sub (q 2) (p 2)
  rw [abs_sub_comm] at e2'
  have := coord_le p q 2
  have h3 : ((3 : NNReal) : ℝ) = 3 := by norm_num
  rw [h3]
  unfold F3
  rw [abs_le]
  constructor <;> linarith

lemma cs0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
lemma cs1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
lemma cs2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
lemma last3 : Fin.last 3 = (3 : Fin 4) := rfl

/-- swap of the last two coordinates -/
noncomputable def Qs : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (2 : Fin 4) 3)

lemma Qs_apply (y : E4) (i : Fin 4) : Qs y i = y (Equiv.swap (2 : Fin 4) 3 i) := by
  simp [Qs, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

lemma X_charts : ∀ x ∈ frontier X, ∃ r : ℝ, 0 < r ∧ ∃ (F : E3 → ℝ) (K : NNReal),
    LipschitzWith K F ∧ ∃ Q : E4 ≃ₗᵢ[ℝ] E4,
      X ∩ Metric.ball x r =
        {y | F (WithLp.toLp 2 fun i : Fin 3 => Q y i.castSucc) < Q y (Fin.last 3)} ∩
          Metric.ball x r := by
  intro x _
  refine ⟨1, one_pos, ?_⟩
  by_cases h1 : ∃ w ∈ C1, dist w x < 1
  · obtain ⟨w, hw, hwx⟩ := h1
    refine ⟨F1, 3, F1_lip, LinearIsometryEquiv.refl ℝ E4, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_refl,
      id_eq, F1, cs0, cs1, cs2, last3, min_lt_iff]
    constructor
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      have hwz : dist w z < 2 := by
        have := dist_triangle_right w z x
        linarith
      rcases hz with ((hz | hz) | hz) | hz
      · exact Or.inl hz
      · exact Or.inr hz
      · exact absurd (sep13 hw hz) (not_le.mpr hwz)
      · exact absurd (sep14 hw hz) (not_le.mpr hwz)
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      rcases hz with hz | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inl (Or.inr hz))
  by_cases h3 : ∃ w ∈ C3, dist w x < 1
  · obtain ⟨w, hw, hwx⟩ := h3
    refine ⟨F2, 3, F2_lip, LinearIsometryEquiv.neg ℝ, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_neg,
      Pi.neg_apply, PiLp.neg_apply, F2, cs0, cs1, cs2, last3, min_lt_iff, abs_neg]
    have e5 : |-z 1 + 5| = |z 1 - 5| := by
      rw [show -z 1 + 5 = -(z 1 - 5) by ring, abs_neg]
    rw [e5]
    constructor
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      have hwz : dist w z < 2 := by
        have := dist_triangle_right w z x
        linarith
      rcases hz with ((hz | hz) | hz) | hz
      · exact absurd (sep13 hz hw) (not_le.mpr (by rwa [dist_comm]))
      · exact absurd (sep32 hw hz) (not_le.mpr hwz)
      · left
        simp only [C3, Set.mem_ofPred_eq] at hz
        linarith
      · right
        simp only [C4, Set.mem_ofPred_eq] at hz
        linarith
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      rcases hz with hz | hz
      · refine Or.inl (Or.inr ?_)
        simp only [C3, Set.mem_ofPred_eq]
        linarith
      · refine Or.inr ?_
        simp only [C4, Set.mem_ofPred_eq]
        linarith
  · simp only [not_exists, not_and, not_lt] at h1 h3
    refine ⟨F3, 3, F3_lip, Qs, ?_⟩
    ext z
    have q0 : Qs z 0 = z 0 := by rw [Qs_apply]; rfl
    have q1 : Qs z 1 = z 1 := by rw [Qs_apply]; rfl
    have q2 : Qs z 2 = z 3 := by rw [Qs_apply]; rfl
    have q3 : Qs z 3 = z 2 := by rw [Qs_apply]; rfl
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_ofPred_eq, F3, cs0, cs1, cs2, last3,
      q0, q1, q2, q3]
    constructor
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      rcases hz with ((hz | hz) | hz) | hz
      · exact absurd hzx (not_lt.mpr (h1 z hz))
      · simp only [C2, Set.mem_ofPred_eq] at hz
        linarith [le_abs_self (z 3)]
      · exact absurd hzx (not_lt.mpr (h3 z hz))
      · simp only [C4, Set.mem_ofPred_eq] at hz
        linarith [neg_abs_le (z 3)]
    · rintro ⟨hz, hzx⟩
      refine ⟨?_, hzx⟩
      rcases abs_cases (z 3) with ⟨ha, _⟩ | ⟨ha, _⟩
      · refine Or.inl (Or.inl (Or.inr ?_))
        simp only [C2, Set.mem_ofPred_eq]
        linarith
      · refine Or.inr ?_
        simp only [C4, Set.mem_ofPred_eq]
        linarith


/-- the projection matrix: columns `e_0, e_2, e_3` (the coordinate `1` is projected away) -/
def W : Matrix (Fin (3 + 1)) (Fin (2 + 1)) ℝ := !![1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 1]

lemma W_orth : W.transpose * W = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_four]

/-- the projection -/
noncomputable def proj (x : E4) : E3 := WithLp.toLp 2 (W.transpose.mulVec (WithLp.ofLp x))

lemma proj0 (y : E4) : proj y 0 = y 0 := by
  simp [proj, W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma proj1 (y : E4) : proj y 1 = y 2 := by
  simp [proj, W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma proj2 (y : E4) : proj y 2 = y 3 := by
  simp [proj, W, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- the projected set -/
def Y : Set E3 := proj '' X

/-- the vertical vector `(0, 0, s)` -/
noncomputable def e2 (s : ℝ) : E3 := EuclideanSpace.single (2 : Fin 3) s

lemma e2_0 (s : ℝ) : e2 s 0 = 0 := by simp [e2]
lemma e2_1 (s : ℝ) : e2 s 1 = 0 := by simp [e2]
lemma e2_2 (s : ℝ) : e2 s 2 = s := by simp [e2]
lemma norm_e2 (s : ℝ) : ‖e2 s‖ = |s| := by simp [e2]

lemma Y_up (s : ℝ) (hs : 0 < s) : e2 s ∈ Y := by
  refine ⟨!₂[0, 0, 0, s], Or.inl (Or.inl (Or.inl ?_)), ?_⟩
  · simp [C1]; exact hs
  · ext i
    fin_cases i
    · simp [proj0, e2]
    · simp [proj1, e2]
    · simp [proj2, e2]

lemma Y_down (s : ℝ) (hs : 0 < s) : e2 (-s) ∈ Y := by
  refine ⟨!₂[0, 5, 0, -s], Or.inl (Or.inr ?_), ?_⟩
  · simp [C3]; exact hs
  · ext i
    fin_cases i
    · simp [proj0, e2]
    · simp [proj1, e2]
    · simp [proj2, e2]

lemma Y_out (z : E3) (hz2 : z 2 = 0) (hz1 : |z 1| < 10) : z ∉ Y := by
  rintro ⟨y, hy, rfl⟩
  rw [proj2] at hz2
  rw [proj1, abs_lt] at hz1
  rcases hy with ((hy | hy) | hy) | hy
  · simp only [C1, Set.mem_ofPred_eq] at hy
    linarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  · simp only [C2, Set.mem_ofPred_eq] at hy
    linarith
  · simp only [C3, Set.mem_ofPred_eq] at hy
    linarith [abs_nonneg (y 0), abs_nonneg (y 1 - 5), abs_nonneg (y 2)]
  · simp only [C4, Set.mem_ofPred_eq] at hy
    linarith

lemma zero_frontier : (0 : E3) ∈ frontier Y := by
  rw [frontier, Set.mem_diff]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨e2 (ε / 2), Y_up _ (by positivity), ?_⟩
    rw [dist_zero_left, norm_e2, abs_of_pos (by positivity)]
    linarith
  · intro h
    exact Y_out 0 (by simp) (by simp) (interior_subset h)


lemma init_dist (u v : E3) :
    dist (WithLp.toLp 2 (fun i : Fin 2 => u i.castSucc) : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 fun i : Fin 2 => v i.castSucc) ≤ dist u v := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc (n := 2)]
  exact le_add_of_nonneg_right (by positivity)

/-- the function of the chart, in the original coordinates -/
noncomputable def Gf (F : EuclideanSpace ℝ (Fin 2) → ℝ) (Q : E3 ≃ₗᵢ[ℝ] E3) (z : E3) : ℝ :=
  F (WithLp.toLp 2 fun i : Fin 2 => Q z i.castSucc)

/-- the height of the chart, in the original coordinates -/
noncomputable def Lf (Q : E3 ≃ₗᵢ[ℝ] E3) (z : E3) : ℝ := Q z (Fin.last 2)

lemma no_chart (r : ℝ) (hr : 0 < r) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (K : NNReal)
    (hF : LipschitzWith K F) (Q : E3 ≃ₗᵢ[ℝ] E3)
    (hEq : Y ∩ Metric.ball 0 r =
      {y | F (WithLp.toLp 2 fun i : Fin 2 => Q y i.castSucc) < Q y (Fin.last 2)} ∩
        Metric.ball 0 r) : False := by
  have key : ∀ z : E3, ‖z‖ < r → (z ∈ Y ↔ Gf F Q z < Lf Q z) := by
    intro z hz
    have := Set.ext_iff.mp hEq z
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, hz, and_true] at this
    exact this
  obtain ⟨ν, hν⟩ : ∃ ν : E3, Q ν = EuclideanSpace.single (Fin.last 2) (1 : ℝ) :=
    ⟨Q.symm _, Q.apply_symm_apply _⟩
  have hνn : ‖ν‖ = 1 := by
    rw [← Q.norm_map, hν]; simp
  have hGadd : ∀ (z : E3) (t : ℝ), Gf F Q (z + t • ν) = Gf F Q z := by
    intro z t
    unfold Gf
    congr 1
    ext i
    fin_cases i <;> simp [map_add, map_smul, hν, Fin.last]
  have hLadd : ∀ (z : E3) (t : ℝ), Lf Q (z + t • ν) = Lf Q z + t := by
    intro z t
    simp [Lf, map_add, map_smul, hν]
  have hLe2 : ∀ s : ℝ, Lf Q (e2 s) = s * ν 2 := by
    intro s
    have h1 : inner ℝ (Q ν) (Q (e2 s)) = inner ℝ ν (e2 s) := Q.inner_map_map _ _
    rw [hν, EuclideanSpace.inner_single_left] at h1
    simp only [e2, EuclideanSpace.inner_single_right] at h1
    simpa [Lf, e2] using h1
  have hc1 : |ν 2| ≤ 1 := by
    have := PiLp.norm_apply_le ν 2
    rwa [Real.norm_eq_abs, hνn] at this
  have hcoord : ∀ (z : E3) (i : Fin 3), |z i| ≤ ‖z‖ := by
    intro z i
    have := PiLp.norm_apply_le z i
    rwa [Real.norm_eq_abs] at this
  set ρ : ℝ := min r 1 with hρdef
  have hρ : 0 < ρ := lt_min hr one_pos
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  rcases lt_trichotomy (ν 2) 0 with hneg | hzero | hpos
  · -- downward chart direction
    have hcle : -(ν 2) ≤ 1 := by linarith [neg_abs_le (ν 2)]
    have hne : ν 2 ≠ 0 := ne_of_lt hneg
    set s : ℝ := ρ * (-(ν 2)) / 4 with hs
    have hspos : 0 < s := by rw [hs]; nlinarith
    have hsc : s / (-(ν 2)) = ρ / 4 := by
      rw [hs]; field_simp
    set q : E3 := e2 s + (s / (-(ν 2))) • ν with hq
    have hpn : ‖e2 s‖ < r := by
      rw [norm_e2, abs_of_pos hspos, hs]; nlinarith
    have hqn : ‖q‖ < 1 ∧ ‖q‖ < r := by
      have h1 : ‖q‖ ≤ ‖e2 s‖ + ‖(s / (-(ν 2))) • ν‖ := norm_add_le _ _
      rw [norm_e2, abs_of_pos hspos, norm_smul, hνn, hsc, Real.norm_eq_abs,
        abs_of_pos (by positivity), mul_one] at h1
      have : s ≤ ρ / 4 := by rw [hs]; nlinarith
      constructor <;> linarith
    have hq2 : q 2 = 0 := by
      simp only [hq, PiLp.add_apply, PiLp.smul_apply, e2_2, smul_eq_mul]
      field_simp
      ring
    have h1 := (key _ hpn).mp (Y_up s hspos)
    have h2 : Gf F Q q < Lf Q q := by
      rw [hq, hGadd, hLadd, hsc]
      linarith
    have h3 := (key q hqn.2).mpr h2
    exact Y_out q hq2 (by linarith [hcoord q 1]) h3
  · -- horizontal chart direction
    have hz2 : ((ρ / 2) • ν) 2 = 0 := by simp [hzero]
    have hzn : ‖(ρ / 2) • ν‖ = ρ / 2 := by
      rw [norm_smul, hνn, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    have hzout : (ρ / 2) • ν ∉ Y :=
      Y_out _ hz2 (by linarith [hcoord ((ρ / 2) • ν) 1])
    have h1 : ¬ (Gf F Q ((ρ / 2) • ν) < Lf Q ((ρ / 2) • ν)) := by
      intro h
      exact hzout ((key _ (by rw [hzn]; linarith)).mpr h)
    have hG0 : Gf F Q ((ρ / 2) • ν) = Gf F Q 0 := by
      have := hGadd 0 (ρ / 2)
      rwa [zero_add] at this
    have hL0 : Lf Q ((ρ / 2) • ν) = ρ / 2 := by
      have := hLadd 0 (ρ / 2)
      rw [zero_add] at this
      rw [this]
      simp [Lf]
    rw [hG0, hL0, not_lt] at h1
    set s : ℝ := ρ / (2 * ((K : ℝ) + 1)) with hs
    have hK : (0 : ℝ) ≤ K := K.coe_nonneg
    have hspos : 0 < s := by rw [hs]; positivity
    have hsle : s ≤ ρ / 2 := by
      rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hKs : (K : ℝ) * s < ρ / 2 := by
      rw [hs, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hpn : ‖e2 s‖ < r := by
      rw [norm_e2, abs_of_pos hspos]; linarith
    have h2 := (key _ hpn).mp (Y_up s hspos)
    rw [hLe2, hzero, mul_zero] at h2
    have h3 : dist (Gf F Q 0) (Gf F Q (e2 s)) ≤ K * s := by
      unfold Gf
      refine (hF.dist_le_mul _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK
      refine (init_dist _ _).trans ?_
      rw [Q.dist_map, dist_zero_left, norm_e2, abs_of_pos hspos]
    rw [Real.dist_eq] at h3
    linarith [le_abs_self (Gf F Q 0 - Gf F Q (e2 s))]
  · -- upward chart direction
    have hcle : ν 2 ≤ 1 := by linarith [le_abs_self (ν 2)]
    have hne : ν 2 ≠ 0 := ne_of_gt hpos
    set s : ℝ := ρ * ν 2 / 4 with hs
    have hspos : 0 < s := by rw [hs]; nlinarith
    have hsc : s / ν 2 = ρ / 4 := by
      rw [hs]; field_simp
    set q : E3 := e2 (-s) + (s / ν 2) • ν with hq
    have hpn : ‖e2 (-s)‖ < r := by
      rw [norm_e2, abs_neg, abs_of_pos hspos, hs]; nlinarith
    have hqn : ‖q‖ < 1 ∧ ‖q‖ < r := by
      have h1 : ‖q‖ ≤ ‖e2 (-s)‖ + ‖(s / ν 2) • ν‖ := norm_add_le _ _
      rw [norm_e2, abs_neg, abs_of_pos hspos, norm_smul, hνn, hsc, Real.norm_eq_abs,
        abs_of_pos (by positivity), mul_one] at h1
      have : s ≤ ρ / 4 := by rw [hs]; nlinarith
      constructor <;> linarith
    have hq2 : q 2 = 0 := by
      simp only [hq, PiLp.add_apply, PiLp.smul_apply, e2_2, smul_eq_mul]
      field_simp
      ring
    have h1 := (key _ hpn).mp (Y_down s hspos)
    have h2 : Gf F Q q < Lf Q q := by
      rw [hq, hGadd, hLadd, hsc]
      linarith
    have h3 := (key q hqn.2).mpr h2
    exact Y_out q hq2 (by linarith [hcoord q 1]) h3

end OMA.MO337540

open OMA.MO337540 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := by
  intro h
  have hY := h 3 2 (by norm_num) (by norm_num) X ⟨X_open, X_conn, X_charts⟩ W W_orth
  obtain ⟨_, _, hch⟩ := hY
  obtain ⟨r, hr, F, K, hF, Q, hEq⟩ := hch 0 zero_frontier
  exact no_chart r hr F K hF Q hEq
