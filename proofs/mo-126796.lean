import OMAStatements.S_mo_126796
import Mathlib

/-!
# mo-126796: the seven-term downward lattice recurrence

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/126796

Proof sketch. Every retreat from an interior point strictly lowers the height, so
`value` stabilises once the depth reaches the height; this gives existence, and
uniqueness is an induction on height. Unrolling `value` one step at a time gives the
path-sum formula, regrouping by endpoint gives the hit formula, and `1 - transition` is
injective (again by induction on height), which gives the matrix formula. Nonnegativity
and total mass one of the weights are inductions on the depth. The Green-function formula
follows from the one-step recurrence of `green`, obtained from
`P ^ (j + 1) = P * P ^ j`, and the multinomial formula is the multinomial theorem applied
to the sum of seven monomials. A bounded affine function on all interior points has zero
slopes by the Archimedean property, and an affine function on a box is bounded
coordinate by coordinate by its values at the corners.
-/

namespace OMA.P126796

open OMA.S_mo_126796 OMA.S_mo_126796.GridWalk Finset
open scoped Matrix

/-! ### Basic facts about heights and retreats -/

lemma height_retreat_lt (s : Point) (m : Move) (hs : GridWalk.interior s) :
    height (retreat s m) < height s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp only [height, retreat, step] <;> omega

lemma not_interior_of_height_zero (s : Point) (h : height s = 0) : ¬ GridWalk.interior s := by
  obtain ⟨a, b, c⟩ := s
  simp only [height] at h
  simp only [GridWalk.interior]
  omega

lemma value_of_not_interior (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point)
    (hs : ¬ GridWalk.interior s) : value p b N s = b s := by
  cases N <;> simp [value, hs]

lemma value_succ_interior (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point)
    (hs : GridWalk.interior s) :
    value p b (N + 1) s = ∑ m, p s m * value p b N (retreat s m) := by
  simp [value, hs]

/-! ### Part 1 -/

lemma eq_value (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N s, height s ≤ N → f s = value p b N s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have hi := not_interior_of_height_zero s (by omega)
    rw [value_of_not_interior p b _ s hi]
    exact hf.1 s hi
  | succ N ih =>
    intro s hs
    by_cases hi : GridWalk.interior s
    · rw [value_succ_interior p b N s hi, hf.2 s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat_lt s m hi; omega)]
    · rw [value_of_not_interior p b _ s hi]
      exact hf.1 s hi

lemma value_succ_eq (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, height s ≤ N → value p b (N + 1) s = value p b N s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have h := not_interior_of_height_zero s (by omega)
    rw [value_of_not_interior _ _ _ _ h, value_of_not_interior _ _ _ _ h]
  | succ N ih =>
    intro s hs
    by_cases hi : GridWalk.interior s
    · rw [value_succ_interior p b (N + 1) s hi, value_succ_interior p b N s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat_lt s m hi; omega)]
    · rw [value_of_not_interior _ _ _ _ hi, value_of_not_interior _ _ _ _ hi]

lemma value_eq_solution (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point)
    (h : height s ≤ N) : value p b N s = GridWalk.solution p b s := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [value_succ_eq p b n s hn, ih]

lemma solution_isSolution (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (GridWalk.solution p b) := by
  constructor
  · intro s hs
    exact value_of_not_interior p b _ s hs
  · intro s hs
    rw [← value_eq_solution p b (height s + 1) s (Nat.le_succ _),
      value_succ_interior p b _ s hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [value_eq_solution p b (height s) _ (height_retreat_lt s m hs).le]

lemma part1 (p : Point → Move → ℝ) (b : Point → ℝ) : ∃! f, IsSolution p b f := by
  refine ⟨GridWalk.solution p b, solution_isSolution p b, fun f hf => ?_⟩
  funext s
  exact eq_value p b f hf _ s le_rfl

/-! ### Part 2 -/

lemma sum_cons {N : ℕ} (F : (Fin (N + 1) → Move) → ℝ) :
    ∑ w, F w = ∑ m : Move, ∑ w : Fin N → Move, F (Fin.cons m w) := by
  have := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Move))
    (fun q : Move × (Fin N → Move) => F (Fin.cons q.1 q.2)) F (fun _ => rfl)
  rw [← this, Fintype.sum_prod_type]

lemma value_eq_sum (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, value p b N s =
      ∑ w : Fin N → Move, GridWalk.weight p N s w * b (endpoint N s w) := by
  intro N
  induction N with
  | zero => intro s; simp [value, GridWalk.weight, endpoint]
  | succ N ih =>
    intro s
    rw [sum_cons]
    simp only [GridWalk.weight, endpoint, Fin.cons_zero, Fin.tail_cons]
    have key : ∀ m, ∑ w : Fin N → Move, coefficient p s m * GridWalk.weight p N (next s m) w *
        b (endpoint N (next s m) w) = coefficient p s m * value p b N (next s m) := by
      intro m
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl fun m _ => key m]
    by_cases hi : GridWalk.interior s
    · rw [value_succ_interior p b N s hi]
      exact Finset.sum_congr rfl fun m _ => by simp [coefficient, next, hi]
    · rw [value_of_not_interior p b _ s hi]
      simp [coefficient, next, hi, value_of_not_interior p b N s hi]

lemma sum_exits (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) :
    ∑ z ∈ exits s, hit p s z * b z =
      ∑ w : Fin (height s) → Move,
        GridWalk.weight p (height s) s w * b (endpoint (height s) s w) := by
  unfold hit
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_image_of_mem (endpoint (height s) s) (Finset.mem_univ w)

lemma retreat_le (s : Point) (m : Move) : retreat s m ≤ s := by
  obtain ⟨a, b, c⟩ := s
  simp only [retreat, Prod.mk_le_mk]
  omega

lemma interior_iff (t : Point) : GridWalk.interior t ↔ ((1, 1, 1) : Point) ≤ t := by
  obtain ⟨a, b, c⟩ := t
  simp only [GridWalk.interior, Prod.mk_le_mk]
  omega

lemma cell_interior {top : Point} (u : GridMatrix.Cell top) : GridWalk.interior u.val :=
  (interior_iff _).2 (Finset.mem_Icc.1 u.2).1

lemma matrix_eq (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (top : Point) :
    (1 - GridMatrix.transition top p) *ᵥ (fun u : GridMatrix.Cell top => f u.val) =
      GridMatrix.boundaryTerm top p b := by
  funext u
  have hu : GridWalk.interior u.val := cell_interior u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  show f u.val - ∑ t : GridMatrix.Cell top,
      (∑ m, if retreat u.val m = t.val then p u.val m else 0) * f t.val =
    ∑ m, if GridWalk.interior (retreat u.val m) then 0 else p u.val m * b (retreat u.val m)
  have key : ∑ t : GridMatrix.Cell top,
      (∑ m, if retreat u.val m = t.val then p u.val m else 0) * f t.val =
      ∑ m, if GridWalk.interior (retreat u.val m) then p u.val m * f (retreat u.val m) else 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hi : GridWalk.interior (retreat u.val m)
    · rw [if_pos hi]
      have hmem : retreat u.val m ∈ Finset.Icc ((1, 1, 1) : Point) top :=
        Finset.mem_Icc.2 ⟨(interior_iff _).1 hi, (retreat_le _ _).trans (Finset.mem_Icc.1 u.2).2⟩
      rw [Finset.sum_eq_single (⟨retreat u.val m, hmem⟩ : GridMatrix.Cell top)]
      · simp
      · intro t _ ht
        rw [if_neg (fun h => ht (Subtype.ext h.symm)), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg, zero_mul]
      intro h
      exact hi ((interior_iff _).2 (h ▸ (Finset.mem_Icc.1 t.2).1))
  rw [key, hf.2 _ hu, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hi : GridWalk.interior (retreat u.val m)
  · simp [hi]
  · simp [hi, hf.1 _ hi]

lemma transition_ker (p : Point → Move → ℝ) (top : Point) (d : GridMatrix.Cell top → ℝ)
    (h0 : (1 - GridMatrix.transition top p) *ᵥ d = 0) : d = 0 := by
  have hz : ∀ N, ∀ u : GridMatrix.Cell top, height u.val ≤ N → d u = 0 := by
    intro N
    induction N with
    | zero =>
      intro u hu
      exact absurd (cell_interior u) (not_interior_of_height_zero _ (by omega))
    | succ N ih =>
      intro u hu
      have hu' : GridWalk.interior u.val := cell_interior u
      have h1 := congrFun h0 u
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      have h2 : (GridMatrix.transition top p *ᵥ d) u = 0 := by
        show ∑ t : GridMatrix.Cell top,
          (∑ m, if retreat u.val m = t.val then p u.val m else 0) * d t = 0
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : height t.val ≤ N
        · rw [ih t ht, mul_zero]
        · rw [Finset.sum_eq_zero, zero_mul]
          intro m _
          rw [if_neg]
          intro h
          have := height_retreat_lt u.val m hu'
          rw [h] at this
          omega
      have h3 : d u - (GridMatrix.transition top p *ᵥ d) u = 0 := h1
      rw [h2, sub_zero] at h3
      exact h3
  exact funext fun u => hz _ u le_rfl

lemma transition_inj (p : Point → Move → ℝ) (top : Point) :
    Function.Injective (1 - GridMatrix.transition top p).mulVec := by
  intro v w hvw
  have h0 : (1 - GridMatrix.transition top p) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.2 hvw
  exact sub_eq_zero.1 (transition_ker p top _ h0)

lemma matrix_part (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f)
    (top : Point) :
    (fun u : GridMatrix.Cell top => f u.val) =
      (1 - GridMatrix.transition top p)⁻¹ *ᵥ GridMatrix.boundaryTerm top p b := by
  have hU : IsUnit (1 - GridMatrix.transition top p) :=
    Matrix.mulVec_injective_iff_isUnit.1 (transition_inj p top)
  have hdet : IsUnit (1 - GridMatrix.transition top p).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hU
  rw [← matrix_eq p b f hf top, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-! ### Part 3 -/

lemma coefficient_nonneg (p : Point → Move → ℝ)
    (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m) (s : Point) (m : Move) :
    0 ≤ coefficient p s m := by
  unfold coefficient
  split_ifs with h1 h2
  · exact hp s h1 m
  · exact zero_le_one
  · exact le_rfl

lemma weight_nonneg (p : Point → Move → ℝ)
    (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m) :
    ∀ N s (w : Fin N → Move), 0 ≤ GridWalk.weight p N s w := by
  intro N
  induction N with
  | zero => intro s w; simp [GridWalk.weight]
  | succ N ih =>
    intro s w
    show 0 ≤ coefficient p s (w 0) * GridWalk.weight p N (next s (w 0)) (Fin.tail w)
    exact mul_nonneg (coefficient_nonneg p hp _ _) (ih _ _)

lemma hit_nonneg (p : Point → Move → ℝ)
    (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m) (s z : Point) : 0 ≤ hit p s z := by
  unfold hit
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact weight_nonneg p hp _ _ _
  · exact le_rfl

lemma sum_coefficient (p : Point → Move → ℝ)
    (hp1 : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) (s : Point) :
    ∑ m, coefficient p s m = 1 := by
  by_cases hi : GridWalk.interior s
  · simp [coefficient, hi, hp1 s hi]
  · simp [coefficient, hi]

lemma sum_weight (p : Point → Move → ℝ)
    (hp1 : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) :
    ∀ N s, ∑ w : Fin N → Move, GridWalk.weight p N s w = 1 := by
  intro N
  induction N with
  | zero => intro s; simp [GridWalk.weight]
  | succ N ih =>
    intro s
    rw [sum_cons]
    simp only [GridWalk.weight, Fin.cons_zero, Fin.tail_cons]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact sum_coefficient p hp1 s

lemma sum_hit (p : Point → Move → ℝ)
    (hp1 : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) (s : Point) :
    ∑ z ∈ exits s, hit p s z = 1 := by
  have h := sum_exits p (fun _ => 1) s
  simp only [mul_one] at h
  rw [h]
  exact sum_weight p hp1 _ s

lemma endpoint_of_not_interior :
    ∀ N s (w : Fin N → Move), ¬ GridWalk.interior s → endpoint N s w = s := by
  intro N
  induction N with
  | zero => intro s w _; rfl
  | succ N ih =>
    intro s w hs
    show endpoint N (next s (w 0)) (Fin.tail w) = s
    have h : next s (w 0) = s := by simp [next, hs]
    rw [h]
    exact ih s _ hs

lemma endpoint_not_interior :
    ∀ N s (w : Fin N → Move), height s ≤ N → ¬ GridWalk.interior (endpoint N s w) := by
  intro N
  induction N with
  | zero =>
    intro s w h
    exact not_interior_of_height_zero s (by omega)
  | succ N ih =>
    intro s w h
    by_cases hi : GridWalk.interior s
    · show ¬ GridWalk.interior (endpoint N (next s (w 0)) (Fin.tail w))
      have h' : next s (w 0) = retreat s (w 0) := by simp [next, hi]
      rw [h']
      exact ih _ _ (by have := height_retreat_lt s (w 0) hi; omega)
    · rw [endpoint_of_not_interior _ _ _ hi]
      exact hi

lemma exits_not_interior (s z : Point) (hz : z ∈ exits s) : ¬ GridWalk.interior z := by
  unfold exits at hz
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hz
  exact endpoint_not_interior _ s w le_rfl

lemma value_bounds (p : Point → Move → ℝ)
    (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m)
    (hp1 : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) (b : Point → ℝ)
    (hb : ∀ z, ¬GridWalk.interior z → 0 ≤ b z ∧ b z ≤ 1) :
    ∀ N s, height s ≤ N → 0 ≤ value p b N s ∧ value p b N s ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro s h
    have hi := not_interior_of_height_zero s (by omega)
    rw [value_of_not_interior p b _ s hi]
    exact hb s hi
  | succ N ih =>
    intro s h
    by_cases hi : GridWalk.interior s
    · rw [value_succ_interior p b N s hi]
      have hr : ∀ m, 0 ≤ value p b N (retreat s m) ∧ value p b N (retreat s m) ≤ 1 :=
        fun m => ih _ (by have := height_retreat_lt s m hi; omega)
      constructor
      · exact Finset.sum_nonneg fun m _ => mul_nonneg (hp s hi m) (hr m).1
      · calc ∑ m, p s m * value p b N (retreat s m) ≤ ∑ m, p s m * 1 :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hr m).2 (hp s hi m)
          _ = 1 := by simp only [mul_one]; exact hp1 s hi
    · rw [value_of_not_interior p b _ s hi]
      exact hb s hi

/-! ### Part 5 -/

lemma part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.natCast_def]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rfl

/-! ### Part 4 -/

lemma pt_zero_le (s : Point) : (0 : Point) ≤ s :=
  Prod.le_def.2 ⟨Nat.zero_le _, Prod.le_def.2 ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

lemma pt_sub_zero (s : Point) : s - 0 = s := rfl

lemma pt_add_sub (a d : Point) (h : a ≤ d) : a + (d - a) = d := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨d1, d2, d3⟩ := d
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
  omega

lemma pt_of_add_eq (a d e : Point) (h : a + e = d) : e = d - a ∧ a ≤ d := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨d1, d2, d3⟩ := d
  obtain ⟨e1, e2, e3⟩ := e
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
  omega

lemma pt_F1 (t d s : Point) (h1 : t ≤ d) (h2 : d ≤ s) : d - t ≤ s - t := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨d1, d2, d3⟩ := d
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk] at h1 h2 ⊢
  omega

lemma pt_F2 (t e s : Point) (h1 : t ≤ s) (h2 : e ≤ s - t) : e + t ≤ s ∧ t ≤ e + t := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk] at h1 h2 ⊢
  omega

lemma pt_F3 (t d : Point) (h1 : t ≤ d) : d - t + t = d := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨d1, d2, d3⟩ := d
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq] at h1 ⊢
  omega

lemma pt_F4 (t e : Point) : e + t - t = e := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨e1, e2, e3⟩ := e
  simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
  omega

lemma pt_F5 (t d s : Point) (h1 : t ≤ d) (h2 : d ≤ s) : s - d = (s - t) - (d - t) := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨d1, d2, d3⟩ := d
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk.injEq] at h1 h2 ⊢
  omega

lemma retreat_eq_sub (s : Point) (m : Move) : retreat s m = s - step m := rfl

lemma step_le_of_interior (s : Point) (m : Move) (hs : GridWalk.interior s) : step m ≤ s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp only [step, Prod.mk_le_mk] <;> omega

lemma height_sub_step (d : Point) (m : Move) (h : step m ≤ d) :
    height (d - step m) < height d := by
  obtain ⟨a, b, c⟩ := d
  cases m <;> simp only [step, Prod.mk_le_mk, Prod.mk_sub_mk, height] at h ⊢ <;> omega

lemma coeff_single_mul (a : Point) (r : ℝ) (Q : GridGreen.Polynomial) (d : Point) :
    (AddMonoidAlgebra.single a r * Q).coeff d = if a ≤ d then r * Q.coeff (d - a) else 0 := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  by_cases h : a ≤ d
  · rw [if_pos h, Finsupp.sum, Finset.sum_eq_single (d - a)]
    · rw [if_pos (pt_add_sub a d h)]
    · intro e _ he
      rw [if_neg]
      intro h'
      exact he (pt_of_add_eq a d e h').1
    · intro h'
      rw [Finsupp.notMem_support_iff.1 h']
      simp
  · rw [if_neg h, Finsupp.sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    intro h'
    exact h (pt_of_add_eq a d e h').2

lemma pow_succ_coeff (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ (j + 1)).coeff d =
      ∑ m, if step m ≤ d then p m * (GridGreen.stepPolynomial p ^ j).coeff (d - step m)
        else 0 := by
  have h : GridGreen.stepPolynomial p ^ (j + 1) =
      ∑ m, AddMonoidAlgebra.single (step m) (p m) * GridGreen.stepPolynomial p ^ j := by
    rw [pow_succ', ← Finset.sum_mul]
    rfl
  rw [h, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_single_mul _ _ _ _

lemma pow_zero_coeff (p : Move → ℝ) (d : Point) :
    (GridGreen.stepPolynomial p ^ 0).coeff d = if d = 0 then 1 else 0 := by
  rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : d = 0
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma coeff_pow_vanish (p : Move → ℝ) :
    ∀ j d, height d < j → (GridGreen.stepPolynomial p ^ j).coeff d = 0 := by
  intro j
  induction j with
  | zero => intro d h; omega
  | succ j ih =>
    intro d h
    rw [pow_succ_coeff]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [ih _ (by have := height_sub_step d m hm; omega), mul_zero]
    · rfl

lemma green_eq (p : Move → ℝ) (d : Point) (N : ℕ) (hN : height d + 1 ≤ N) :
    GridGreen.green p d = ∑ j ∈ range N, (GridGreen.stepPolynomial p ^ j).coeff d := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Finset.sum_range_succ, ← ih, coeff_pow_vanish p n d hn, add_zero]

lemma green_rec (p : Move → ℝ) (d : Point) :
    GridGreen.green p d = (if d = 0 then 1 else 0) +
      ∑ m, if step m ≤ d then p m * GridGreen.green p (d - step m) else 0 := by
  rw [green_eq p d (height d + 1) le_rfl, Finset.sum_range_succ', pow_zero_coeff, add_comm]
  congr 1
  simp only [pow_succ_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : step m ≤ d
  · simp only [if_pos hm]
    rw [green_eq p (d - step m) (height d) (height_sub_step d m hm), Finset.mul_sum]
  · simp only [if_neg hm]
    exact Finset.sum_const_zero

/-- The Green-function convolution of part 4. -/
noncomputable def hsum (p : Move → ℝ) (b : Point → ℝ) (s : Point) : ℝ :=
  ∑ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d)

lemma hsum_of_not_interior (p : Move → ℝ) (b : Point → ℝ) (t : Point)
    (ht : ¬ GridWalk.interior t) : hsum p b t = 0 := by
  unfold hsum
  refine Finset.sum_eq_zero fun d _ => ?_
  have h' : ¬ GridWalk.interior (t - d) := by
    intro h
    apply ht
    obtain ⟨t1, t2, t3⟩ := t
    obtain ⟨d1, d2, d3⟩ := d
    simp only [GridWalk.interior, Prod.mk_sub_mk] at h ⊢
    omega
  unfold GridGreen.lastStep
  rw [if_neg h', mul_zero]

lemma hsum_rec (p : Move → ℝ) (b : Point → ℝ) (s : Point) (hs : GridWalk.interior s) :
    hsum p b s = GridGreen.lastStep p b s + ∑ m, p m * hsum p b (retreat s m) := by
  unfold hsum
  have e1 : ∀ d ∈ Finset.Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) =
      (if d = 0 then GridGreen.lastStep p b (s - d) else 0) +
      ∑ m, (if step m ≤ d then
        p m * (GridGreen.green p (d - step m) * GridGreen.lastStep p b (s - d)) else 0) := by
    intro d _
    rw [green_rec p d, add_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_Iic.2 (pt_zero_le s)), pt_sub_zero]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hms := step_le_of_interior s m hs
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun d => d - step m) (fun e => e + step m) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_Iic.2 (pt_F1 _ _ _ hd2 (Finset.mem_Iic.1 hd1))
    · intro e he
      have := pt_F2 (step m) e s hms (Finset.mem_Iic.1 he)
      exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 this.1, this.2⟩
    · intro d hd
      exact pt_F3 _ _ (Finset.mem_filter.1 hd).2
    · intro e _
      exact pt_F4 _ _
    · intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      show p m * (GridGreen.green p (d - step m) * GridGreen.lastStep p b (s - d)) =
        p m * (GridGreen.green p (d - step m) *
          GridGreen.lastStep p b (retreat s m - (d - step m)))
      rw [retreat_eq_sub, ← pt_F5 (step m) d s hd2 (Finset.mem_Iic.1 hd1)]

lemma part4_aux (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f) :
    ∀ N s, height s ≤ N → GridWalk.interior s → f s = hsum p b s := by
  intro N
  induction N with
  | zero =>
    intro s h hi
    exact absurd hi (not_interior_of_height_zero s (by omega))
  | succ N ih =>
    intro s h hi
    have hrec : f s = ∑ m, p m * f (retreat s m) := hf.2 s hi
    rw [hrec, hsum_rec p b s hi]
    unfold GridGreen.lastStep
    rw [if_pos hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hr : GridWalk.interior (retreat s m)
    · rw [if_pos hr, ih _ (by have := height_retreat_lt s m hi; omega) hr]
      ring
    · rw [if_neg hr, hsum_of_not_interior p b _ hr, hf.1 _ hr]
      ring

/-! ### Part 6 -/

lemma zero_of_bdd (x : ℝ) (h : ∀ n : ℕ, |x * n| ≤ 1) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.2 hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x|)
  have h1 := h n
  rw [abs_mul, Nat.abs_cast] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma part6 (c : ℝ) (a : ℝ × ℝ × ℝ)
    (h : ∀ s, GridWalk.interior s →
      0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) : a = (0, 0, 0) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨h0l, h0u⟩ := h (1, 1, 1) (by simp [GridWalk.interior])
  simp only [GridAffine.affine] at h0l h0u
  push_cast at h0l h0u
  have e1 : a1 = 0 := by
    apply zero_of_bdd
    intro n
    obtain ⟨hl, hu⟩ := h (n + 1, 1, 1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at hl hu
    push_cast at hl hu
    rw [abs_le]
    constructor <;> linarith
  have e2 : a2 = 0 := by
    apply zero_of_bdd
    intro n
    obtain ⟨hl, hu⟩ := h (1, n + 1, 1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at hl hu
    push_cast at hl hu
    rw [abs_le]
    constructor <;> linarith
  have e3 : a3 = 0 := by
    apply zero_of_bdd
    intro n
    obtain ⟨hl, hu⟩ := h (1, 1, n + 1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at hl hu
    push_cast at hl hu
    rw [abs_le]
    constructor <;> linarith
  rw [e1, e2, e3]

/-! ### Part 7 -/

lemma line_bound (a c l h : ℝ) (x T : ℕ) (hx1 : 1 ≤ x) (hxT : x ≤ T)
    (h1 : l ≤ c + a * 1 ∧ c + a * 1 ≤ h) (h2 : l ≤ c + a * T ∧ c + a * T ≤ h) :
    l ≤ c + a * x ∧ c + a * x ≤ h := by
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hxT' : (x : ℝ) ≤ T := by exact_mod_cast hxT
  obtain ⟨h1l, h1u⟩ := h1
  obtain ⟨h2l, h2u⟩ := h2
  rcases le_total 0 a with ha | ha
  · have m1 := mul_nonneg ha (sub_nonneg.2 hx1')
    have m2 := mul_nonneg ha (sub_nonneg.2 hxT')
    constructor <;> linarith
  · have m1 := mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hx1')
    have m2 := mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hxT')
    constructor <;> linarith

lemma part7 (top : Point) (ht : GridWalk.interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s →
      l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
    (∀ s, GridAffine.corner top s →
      l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  obtain ⟨T1, T2, T3⟩ := top
  obtain ⟨a1, a2, a3⟩ := a
  simp only [GridWalk.interior] at ht
  constructor
  · intro H s hs
    apply H
    obtain ⟨x, y, z⟩ := s
    simp only [GridAffine.corner] at hs
    simp only [GridAffine.inBox, GridWalk.interior]
    omega
  · intro H s hs
    obtain ⟨x, y, z⟩ := s
    simp only [GridAffine.inBox, GridWalk.interior] at hs
    have A : ∀ e2 e3 : ℕ, (e2 = 1 ∨ e2 = T2) → (e3 = 1 ∨ e3 = T3) →
        l ≤ GridAffine.affine c (a1, a2, a3) (x, e2, e3) ∧
        GridAffine.affine c (a1, a2, a3) (x, e2, e3) ≤ h := by
      intro e2 e3 h2 h3
      obtain ⟨c1l, c1u⟩ := H (1, e2, e3) (by unfold GridAffine.corner; exact ⟨Or.inl rfl, h2, h3⟩)
      obtain ⟨c2l, c2u⟩ := H (T1, e2, e3) (by unfold GridAffine.corner; exact ⟨Or.inr rfl, h2, h3⟩)
      simp only [GridAffine.affine] at c1l c1u c2l c2u ⊢
      push_cast at c1l c1u
      obtain ⟨r1, r2⟩ := line_bound a1 (c + a2 * e2 + a3 * e3) l h x T1 (by omega) (by omega)
        (by constructor <;> linarith) (by constructor <;> linarith)
      constructor <;> linarith
    have B : ∀ e3 : ℕ, (e3 = 1 ∨ e3 = T3) →
        l ≤ GridAffine.affine c (a1, a2, a3) (x, y, e3) ∧
        GridAffine.affine c (a1, a2, a3) (x, y, e3) ≤ h := by
      intro e3 h3
      obtain ⟨c1l, c1u⟩ := A 1 e3 (Or.inl rfl) h3
      obtain ⟨c2l, c2u⟩ := A T2 e3 (Or.inr rfl) h3
      simp only [GridAffine.affine] at c1l c1u c2l c2u ⊢
      push_cast at c1l c1u
      obtain ⟨r1, r2⟩ := line_bound a2 (c + a1 * x + a3 * e3) l h y T2 (by omega) (by omega)
        (by constructor <;> linarith) (by constructor <;> linarith)
      constructor <;> linarith
    obtain ⟨c1l, c1u⟩ := B 1 (Or.inl rfl)
    obtain ⟨c2l, c2u⟩ := B T3 (Or.inr rfl)
    simp only [GridAffine.affine] at c1l c1u c2l c2u ⊢
    push_cast at c1l c1u
    obtain ⟨r1, r2⟩ := line_bound a3 (c + a1 * x + a2 * y) l h z T3 (by omega) (by omega)
      (by constructor <;> linarith) (by constructor <;> linarith)
    constructor <;> linarith

end OMA.P126796

theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨OMA.P126796.part1, ?_, ?_, ?_, OMA.P126796.part5, OMA.P126796.part6,
    OMA.P126796.part7⟩
  · intro p b f hf s
    have h1 : f s = ∑ w : Fin (OMA.S_mo_126796.GridWalk.height s) → OMA.S_mo_126796.GridWalk.Move,
        OMA.S_mo_126796.GridWalk.weight p (OMA.S_mo_126796.GridWalk.height s) s w *
          b (OMA.S_mo_126796.GridWalk.endpoint (OMA.S_mo_126796.GridWalk.height s) s w) := by
      rw [← OMA.P126796.value_eq_sum p b _ s]
      exact OMA.P126796.eq_value p b f hf _ s le_rfl
    refine ⟨h1, ?_, OMA.P126796.matrix_part p b f hf s⟩
    rw [OMA.P126796.sum_exits]
    exact h1
  · intro p hp hp1 s
    refine ⟨OMA.P126796.hit_nonneg p hp s, OMA.P126796.sum_hit p hp1 s,
      OMA.P126796.exits_not_interior s, fun b hb => ?_⟩
    exact OMA.P126796.value_bounds p hp hp1 b hb _ s le_rfl
  · intro p b f hf s hs
    exact OMA.P126796.part4_aux p b f hf _ s le_rfl hs
