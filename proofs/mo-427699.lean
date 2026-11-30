import OMAStatements.S_mo_427699
import Mathlib

namespace OMA.MO427699
open Set Filter Topology

/-- A two-dimensional norm (in the absolute values of its arguments) whose unit ball is a square with
rounded corners: it equals `|a|` when `2|b| ≤ |a|` and `|b|` when `2|a| ≤ |b|`. -/
noncomputable def M (a b : ℝ) : ℝ :=
  if 2 * |b| ≤ |a| then |a| else if 2 * |a| ≤ |b| then |b|
  else 2 * (|a| + |b|) - 2 * Real.sqrt (2 * |a| * |b|)

/-- Linear minorants of `M`. -/
noncomputable def L (t a b : ℝ) : ℝ := (2 - 2 * t) * a + (2 - 1 / t) * b

lemma L_le_M (a b t : ℝ) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1) : L t |a| |b| ≤ M a b := by
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have ht0 : 0 < t := by linarith
  have hinv : 1 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  have hinv1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
  have htinv : t * (1 / t) = 1 := by field_simp
  unfold M L
  split_ifs with h1 h2
  · -- (2 - 1/t) b ≤ (2t - 1) a
    nlinarith [mul_nonneg (sub_nonneg.2 hinv) (sub_nonneg.2 h1), mul_nonneg hA (sub_nonneg.2 ht)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h2), mul_nonneg hB (sub_nonneg.2 hinv1),
      mul_nonneg hA (sub_nonneg.2 ht1)]
  · have hs : Real.sqrt (2 * |a| * |b|) ≤ (2 * t * |a| + |b| / t) / 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have e : (2 * t * |a|) * (|b| / t) = 2 * |a| * |b| := by field_simp
        nlinarith [sq_nonneg (2 * t * |a| - |b| / t)]
    have e2 : |b| / t = (1 / t) * |b| := by ring
    rw [e2] at hs
    linarith

lemma exists_L_eq_M (a b : ℝ) : ∃ t, 1 / 2 ≤ t ∧ t ≤ 1 ∧ M a b = L t |a| |b| := by
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  unfold M L
  split_ifs with h1 h2
  · exact ⟨1 / 2, le_rfl, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, le_rfl, by norm_num⟩
  · push Not at h1 h2
    have hA0 : 0 < |a| := by linarith
    have hB0 : 0 < |b| := by linarith
    set s := Real.sqrt (2 * |a| * |b|) with hs
    have hs2 : s ^ 2 = 2 * |a| * |b| := Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    refine ⟨s / (2 * |a|), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have e1 : 1 / (s / (2 * |a|)) * |b| = s := by
        field_simp
        nlinarith
      have e2 : 2 * (s / (2 * |a|)) * |a| = s := by field_simp
      linear_combination e1 + e2

lemma M_congr {a b a' b' : ℝ} (ha : |a| = |a'|) (hb : |b| = |b'|) : M a b = M a' b' := by
  unfold M; rw [ha, hb]

lemma M_mono {a b a' b' : ℝ} (ha : |a| ≤ |a'|) (hb : |b| ≤ |b'|) : M a b ≤ M a' b' := by
  obtain ⟨t, ht, ht1, e⟩ := exists_L_eq_M a b
  have ht0 : 0 < t := by linarith
  have hinv : 1 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  rw [e]
  refine le_trans ?_ (L_le_M a' b' t ht ht1)
  unfold L
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : (0:ℝ) ≤ 2 - 2 * t),
    mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ 2 - 1 / t)]

lemma M_add (a b a' b' : ℝ) : M (a + a') (b + b') ≤ M a b + M a' b' := by
  obtain ⟨t, ht, ht1, e⟩ := exists_L_eq_M (a + a') (b + b')
  have ht0 : 0 < t := by linarith
  have hinv : 1 / t ≤ 2 := by rw [div_le_iff₀ ht0]; linarith
  rw [e]
  have h1 := L_le_M a b t ht ht1
  have h2 := L_le_M a' b' t ht ht1
  unfold L at *
  nlinarith [mul_le_mul_of_nonneg_left (abs_add_le a a') (by linarith : (0:ℝ) ≤ 2 - 2 * t),
    mul_le_mul_of_nonneg_left (abs_add_le b b') (by linarith : (0:ℝ) ≤ 2 - 1 / t)]

lemma M_smul (c a b : ℝ) : M (c * a) (c * b) = |c| * M a b := by
  apply le_antisymm
  · obtain ⟨t, ht, ht1, e⟩ := exists_L_eq_M (c * a) (c * b)
    rw [e]
    have h1 := L_le_M a b t ht ht1
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    unfold L at *
    rw [abs_mul, abs_mul]
    linarith
  · obtain ⟨t, ht, ht1, e⟩ := exists_L_eq_M a b
    rw [e]
    have h1 := L_le_M (c * a) (c * b) t ht ht1
    unfold L at *
    rw [abs_mul, abs_mul] at h1
    linarith

lemma M_symm (a b : ℝ) : M a b = M b a := by
  have key : ∀ a b : ℝ, M a b ≤ M b a := by
    intro a b
    obtain ⟨t, ht, ht1, e⟩ := exists_L_eq_M a b
    have ht0 : 0 < t := by linarith
    rw [e]
    have h1 := L_le_M b a (1 / (2 * t)) (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [div_le_iff₀ (by positivity)]; linarith)
    have e1 : 2 * (1 / (2 * t)) = 1 / t := by field_simp
    have e2 : 1 / (1 / (2 * t)) = 2 * t := by field_simp
    unfold L at *
    rw [e1, e2] at h1
    linarith
  exact le_antisymm (key a b) (key b a)

lemma M_left {a b : ℝ} (h : 2 * |b| ≤ |a|) : M a b = |a| := by
  unfold M; rw [if_pos h]

lemma M_right {a b : ℝ} (h : 2 * |a| ≤ |b|) : M a b = |b| := by
  rw [M_symm, M_left h]

lemma le_M_left (a b : ℝ) : |a| ≤ M a b := by
  have h := L_le_M a b (1 / 2) le_rfl (by norm_num)
  unfold L at h; norm_num at h; linarith

lemma le_M_right (a b : ℝ) : |b| ≤ M a b := by
  rw [M_symm]; exact le_M_left b a

lemma M_nonneg (a b : ℝ) : 0 ≤ M a b := (abs_nonneg a).trans (le_M_left a b)

lemma M_le (a b : ℝ) : M a b ≤ max |a| (2 * |b|) := by
  have h1 : M a b ≤ M (max |a| (2 * |b|)) b := by
    apply M_mono _ le_rfl
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg a))]
    exact le_max_left _ _
  have h2 : M (max |a| (2 * |b|)) b = |max |a| (2 * |b|)| := by
    apply M_left
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg a))]
    exact le_max_right _ _
  rw [h2, abs_of_nonneg (le_max_of_le_left (abs_nonneg a))] at h1
  exact h1

lemma M_formula {a b : ℝ} (h : |b| < 2 * |a|) :
    M a b = |a| + (max 0 (Real.sqrt (2 * |b|) - Real.sqrt |a|)) ^ 2 := by
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  unfold M
  split_ifs with h1 h2
  · have : Real.sqrt (2 * |b|) ≤ Real.sqrt |a| := Real.sqrt_le_sqrt h1
    rw [max_eq_left (by linarith)]; ring
  · linarith
  · push Not at h1
    have hlt : Real.sqrt |a| < Real.sqrt (2 * |b|) := Real.sqrt_lt_sqrt hA h1
    rw [max_eq_right (by linarith)]
    have e1 : Real.sqrt (2 * |b|) ^ 2 = 2 * |b| := Real.sq_sqrt (by positivity)
    have e2 : Real.sqrt |a| ^ 2 = |a| := Real.sq_sqrt hA
    have e3 : Real.sqrt (2 * |a| * |b|) = Real.sqrt (2 * |b|) * Real.sqrt |a| := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [e3]
    nlinarith

lemma differentiable_sqpos : Differentiable ℝ (fun t : ℝ => (max 0 t) ^ 2) := by
  intro t
  rcases lt_trichotomy t 0 with h | h | h
  · have : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with u hu
      rw [max_eq_left hu.le]; ring
    exact (differentiableAt_const _).congr_of_eventuallyEq this
  · subst h
    have hO : (fun t : ℝ => (max 0 t) ^ 2) =O[𝓝 0] fun x => ‖x - 0‖ ^ 2 := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with u
      simp only [sub_zero, Real.norm_eq_abs, one_mul, abs_pow, abs_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu]
      · rw [max_eq_left hu]; simp
    exact (hO.hasFDerivAt (by norm_num)).differentiableAt
  · have : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 t] fun u => u ^ 2 := by
      filter_upwards [lt_mem_nhds h] with u hu
      rw [max_eq_right hu.le]
    exact (differentiableAt_pow 2).congr_of_eventuallyEq this

lemma M_diff_aux {a b : ℝ} (h : |b| < 2 * |a|) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => M p.1 p.2) (a, b) := by
  have ha : a ≠ 0 := by
    rintro rfl; simp at h; linarith [abs_nonneg b]
  by_cases hb : b = 0
  · subst hb
    have hev : (fun p : ℝ × ℝ => M p.1 p.2) =ᶠ[𝓝 (a, 0)] fun p => |p.1| := by
      have hopen : IsOpen {p : ℝ × ℝ | 2 * |p.2| < |p.1|} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [hopen.mem_nhds (by simpa using ha)] with p hp
      exact M_left (le_of_lt hp)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have dfst : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1) (a, (0:ℝ)) := by fun_prop
    exact dfst.abs (by simpa using ha)
  · have hev : (fun p : ℝ × ℝ => M p.1 p.2) =ᶠ[𝓝 (a, b)]
        fun p => |p.1| + (max 0 (Real.sqrt (2 * |p.2|) - Real.sqrt |p.1|)) ^ 2 := by
      have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 2 * |p.1|} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [hopen.mem_nhds h] with p hp
      exact M_formula hp
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have dfst : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1) (a, b) := by fun_prop
    have dsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2) (a, b) := by fun_prop
    have d1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => |p.1|) (a, b) := dfst.abs (by simpa using ha)
    have d2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => |p.2|) (a, b) := dsnd.abs (by simpa using hb)
    have d3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.sqrt |p.1|) (a, b) :=
      d1.sqrt (by simpa using ha)
    have d4 : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.sqrt (2 * |p.2|)) (a, b) :=
      (d2.const_mul 2).sqrt (by simpa using hb)
    have d5 : DifferentiableAt ℝ
        (fun p : ℝ × ℝ => (max 0 (Real.sqrt (2 * |p.2|) - Real.sqrt |p.1|)) ^ 2) (a, b) :=
      (differentiable_sqpos _).comp (a, b) (d4.sub d3)
    exact d1.add d5

lemma M_diff {a b : ℝ} (h : (a, b) ≠ (0, 0)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => M p.1 p.2) (a, b) := by
  by_cases h1 : |b| < 2 * |a|
  · exact M_diff_aux h1
  · have h2 : |a| < 2 * |b| := by
      by_contra h3
      push Not at h1 h3
      have ha0 : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
      have hb0 : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
      exact h (by rw [abs_eq_zero.1 ha0, abs_eq_zero.1 hb0])
    have e : (fun p : ℝ × ℝ => M p.1 p.2) =
        (fun q : ℝ × ℝ => M q.1 q.2) ∘ (fun p : ℝ × ℝ => (p.2, p.1)) := by
      funext p; simp [M_symm p.1 p.2]
    rw [e]
    have dsw : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.2, p.1)) (a, b) := by fun_prop
    exact DifferentiableAt.comp (a, b) (M_diff_aux (a := b) (b := a) h2) dsw

/-- The space `c₀` of real sequences tending to zero, with the supremum norm. -/
abbrev E : Type := ZeroAtInftyContinuousMap ℕ ℝ

lemma abs_apply_le (x : E) (n : ℕ) : |x n| ≤ ‖x‖ := by
  have h := BoundedContinuousFunction.norm_coe_le_norm x.toBCF n
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h
  simpa using h

lemma norm_le_of_forall (x : E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |x n| ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  intro n
  simpa using h n

/-- Evaluation at a coordinate as a continuous linear functional. -/
noncomputable def evL (n : ℕ) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp } 1
    (fun x => by simpa using abs_apply_le x n)

@[simp] lemma evL_apply (n : ℕ) (x : E) : evL n x = x n := rfl

/-- The nested norms on the first `k` coordinates. -/
noncomputable def Nk : ℕ → E → ℝ
  | 0, _ => 0
  | k + 1, x => M (Nk k x) (x k)

lemma Nk_nonneg (k : ℕ) (x : E) : 0 ≤ Nk k x := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact M_nonneg _ _

lemma Nk_le (k : ℕ) (x : E) : Nk k x ≤ 2 * ‖x‖ := by
  induction k with
  | zero => simp [Nk]
  | succ k ih =>
    refine (M_le _ _).trans (max_le ?_ ?_)
    · rw [abs_of_nonneg (Nk_nonneg k x)]; exact ih
    · linarith [abs_apply_le x k]

lemma Nk_succ_le (k : ℕ) (x : E) : Nk k x ≤ Nk (k + 1) x := by
  have h := le_M_left (Nk k x) (x k)
  rw [abs_of_nonneg (Nk_nonneg k x)] at h
  exact h

lemma Nk_mono (x : E) : Monotone (fun k => Nk k x) :=
  monotone_nat_of_le_succ (fun k => Nk_succ_le k x)

lemma coord_le_Nk (x : E) {j k : ℕ} (h : j < k) : |x j| ≤ Nk k x :=
  (le_M_right (Nk j x) (x j)).trans (Nk_mono x h)

lemma Nk_add (k : ℕ) (x y : E) : Nk k (x + y) ≤ Nk k x + Nk k y := by
  induction k with
  | zero => simp [Nk]
  | succ k ih =>
    have h1 : M (Nk k (x + y)) ((x + y) k) ≤ M (Nk k x + Nk k y) (x k + y k) := by
      apply M_mono
      · rw [abs_of_nonneg (Nk_nonneg k _),
          abs_of_nonneg (add_nonneg (Nk_nonneg k x) (Nk_nonneg k y))]
        exact ih
      · simp
    exact h1.trans (M_add _ _ _ _)

lemma Nk_smul (k : ℕ) (c : ℝ) (x : E) : Nk k (c • x) = |c| * Nk k x := by
  induction k with
  | zero => simp [Nk]
  | succ k ih =>
    show M (Nk k (c • x)) ((c • x) k) = |c| * M (Nk k x) (x k)
    rw [ih, ← M_smul]
    apply M_congr
    · rw [abs_mul, abs_mul, abs_abs]
    · simp

lemma Nk_neg (k : ℕ) (x : E) : Nk k (-x) = Nk k x := by
  rw [← neg_one_smul ℝ x, Nk_smul]; simp

lemma Nk_sub_le (k : ℕ) (x y : E) : |Nk k x - Nk k y| ≤ 2 * ‖x - y‖ := by
  rw [abs_le]
  constructor
  · have h := Nk_add k (y - x) x
    have h2 := Nk_le k (y - x)
    rw [sub_add_cancel] at h
    rw [← norm_neg, neg_sub]
    linarith
  · have h := Nk_add k (x - y) y
    have h2 := Nk_le k (x - y)
    rw [sub_add_cancel] at h
    linarith

lemma Nk_continuous (k : ℕ) : Continuous (Nk k) := by
  have hl : LipschitzWith 2 (Nk k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, dist_eq_norm]
    simpa using Nk_sub_le k x y
  exact hl.continuous

/-- The new norm on `c₀`. -/
noncomputable def N (x : E) : ℝ := ⨆ k, Nk k x

lemma N_bdd (x : E) : BddAbove (Set.range (fun k => Nk k x)) :=
  ⟨2 * ‖x‖, by rintro _ ⟨k, rfl⟩; exact Nk_le k x⟩

lemma Nk_le_N (k : ℕ) (x : E) : Nk k x ≤ N x := le_ciSup (N_bdd x) k

lemma N_le (x : E) : N x ≤ 2 * ‖x‖ := ciSup_le (fun k => Nk_le k x)

lemma norm_le_N (x : E) : ‖x‖ ≤ N x :=
  norm_le_of_forall x ((Nk_nonneg 0 x).trans (Nk_le_N 0 x))
    (fun n => (coord_le_Nk x (Nat.lt_succ_self n)).trans (Nk_le_N _ x))

lemma N_add (x y : E) : N (x + y) ≤ N x + N y :=
  ciSup_le (fun k => (Nk_add k x y).trans (add_le_add (Nk_le_N k x) (Nk_le_N k y)))

lemma N_smul (c : ℝ) (x : E) : N (c • x) = |c| * N x := by
  unfold N
  rw [Real.mul_iSup_of_nonneg (abs_nonneg c)]
  congr 1
  funext k
  exact Nk_smul k c x

lemma Nk_diff (k : ℕ) (x : E) (h : Nk k x ≠ 0) : DifferentiableAt ℝ (Nk k) x := by
  induction k with
  | zero => exact absurd rfl h
  | succ k ih =>
    by_cases h0 : Nk k x = 0
    · have hxk : x k ≠ 0 := by
        intro hx
        apply h
        show M (Nk k x) (x k) = 0
        rw [h0, hx]
        simp [M]
      have hev : Nk (k + 1) =ᶠ[𝓝 x] fun y => |evL k y| := by
        have hopen : IsOpen {y : E | 2 * |Nk k y| < |evL k y|} :=
          isOpen_lt (continuous_const.mul (Nk_continuous k).abs) (evL k).continuous.abs
        have hmem : x ∈ {y : E | 2 * |Nk k y| < |evL k y|} := by
          show 2 * |Nk k x| < |x k|
          rw [h0]; simpa using hxk
        filter_upwards [hopen.mem_nhds hmem] with y hy
        exact M_right (le_of_lt hy)
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (evL k).differentiableAt.abs (by simpa using hxk)
    · have d1 : DifferentiableAt ℝ (fun y : E => (Nk k y, evL k y)) x :=
        (ih h0).prodMk (evL k).differentiableAt
      have d2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => M p.1 p.2) (Nk k x, evL k x) :=
        M_diff (by
          intro he
          exact h0 (Prod.mk.inj he).1)
      exact DifferentiableAt.comp x d2 d1

lemma N_diff (x : E) (hx : x ≠ 0) : DifferentiableAt ℝ N x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (ZeroAtInftyContinuousMap.ext (by simpa using hall))
  set c : ℝ := |x j| / 2 with hc
  have hc0 : 0 < c := by positivity
  have htend : Tendsto (fun n => x n) atTop (𝓝 0) := by
    have h := x.zero_at_infty'
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
    exact h
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htend.abs).2 (c / 4) (by simpa using (by positivity : 0 < c / 4)))
  set K := max K0 (j + 1) with hK
  have hstab : ∀ y : E, ‖y - x‖ < c / 4 → ∀ k, K ≤ k → Nk k y = Nk K y := by
    intro y hy k hk
    have hyj : c < |y j| := by
      have h1 := abs_apply_le (y - x) j
      have h2 : |x j| - |y j| ≤ |(y - x) j| := by
        have := abs_sub_abs_le_abs_sub (x j) (y j)
        rw [abs_sub_comm] at this
        simpa using this
      have h3 : |x j| = 2 * c := by rw [hc]; ring
      linarith
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hyk : |y k| < c / 2 := by
        have h1 := abs_apply_le (y - x) k
        have h2 : |y k| - |x k| ≤ |(y - x) k| := by
          have := abs_sub_abs_le_abs_sub (y k) (x k)
          simpa using this
        have h3 := hK0 k ((le_max_left _ _).trans hk)
        linarith
      have hNk : c < Nk k y :=
        hyj.trans_le (coord_le_Nk y (lt_of_lt_of_le (Nat.lt_succ_self j)
          ((le_max_right _ _).trans hk)))
      have e : Nk (k + 1) y = Nk k y := by
        show M (Nk k y) (y k) = Nk k y
        rw [M_left (by rw [abs_of_nonneg (Nk_nonneg k y)]; linarith),
          abs_of_nonneg (Nk_nonneg k y)]
      rw [e, ih]
  have hev : N =ᶠ[𝓝 x] Nk K := by
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < c / 4)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    apply le_antisymm
    · apply ciSup_le
      intro k
      rcases le_total k K with hk | hk
      · exact Nk_mono y hk
      · exact (hstab y hy k hk).le
    · exact Nk_le_N K y
  refine DifferentiableAt.congr_of_eventuallyEq (Nk_diff K x ?_) hev
  have h1 : |x j| ≤ Nk K x := coord_le_Nk x (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
  have h2 : 0 < |x j| := abs_pos.2 hj
  linarith

/-- The standard unit vectors of `c₀`. -/
noncomputable def eb (n : ℕ) : E :=
  ⟨⟨fun m => if m = n then 1 else 0, continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    simp [hm.ne']⟩

@[simp] lemma eb_apply (n m : ℕ) : eb n m = if m = n then 1 else 0 := rfl

lemma sum_abs_le (f : StrongDual ℝ E) (s : Finset ℕ) : ∑ n ∈ s, |f (eb n)| ≤ ‖f‖ := by
  set σ : ℕ → ℝ := fun n => if 0 ≤ f (eb n) then 1 else -1 with hσ
  set v : E := ∑ n ∈ s, σ n • eb n with hv
  have hfv : f v = ∑ n ∈ s, |f (eb n)| := by
    rw [hv, map_sum]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [map_smul, smul_eq_mul, hσ]
    by_cases h : 0 ≤ f (eb n)
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hv1 : ‖v‖ ≤ 1 := by
    apply norm_le_of_forall v zero_le_one
    intro m
    have e : v m = if m ∈ s then σ m else 0 := by
      have e1 : v m = evL m v := rfl
      rw [e1, hv, map_sum]
      simp [Finset.sum_ite_eq]
    rw [e]
    by_cases hm : m ∈ s
    · rw [if_pos hm, hσ]
      by_cases h : 0 ≤ f (eb m) <;> simp [h]
    · rw [if_neg hm]; simp
  have h1 : f v ≤ ‖f‖ * ‖v‖ := (le_abs_self _).trans (f.le_opNorm v)
  rw [← hfv]
  nlinarith [norm_nonneg f]

lemma summable_abs (f : StrongDual ℝ E) : Summable (fun n => |f (eb n)|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_le f)

/-- Summing the values on the unit vectors, as a linear map on the dual of `c₀`. -/
noncomputable def PhiLin : StrongDual ℝ E →ₗ[ℝ] ℝ where
  toFun := fun f => ∑' n, f (eb n)
  map_add' := fun f g => by
    have e : (fun n => (f + g) (eb n)) = fun n => f (eb n) + g (eb n) := by
      funext n; rfl
    rw [e]
    exact (summable_abs f).of_abs.tsum_add (summable_abs g).of_abs
  map_smul' := fun c f => by
    have e : (fun n => (c • f) (eb n)) = fun n => c * f (eb n) := by
      funext n; rfl
    rw [e, RingHom.id_apply, smul_eq_mul]
    exact tsum_mul_left

lemma PhiLin_apply (f : StrongDual ℝ E) : PhiLin f = ∑' n, f (eb n) := rfl

lemma PhiLin_bound (f : StrongDual ℝ E) : ‖PhiLin f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, PhiLin_apply]
  have hsum : Summable (fun n => ‖f (eb n)‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs f
  have h1 : ‖∑' n, f (eb n)‖ ≤ ∑' n, ‖f (eb n)‖ := norm_tsum_le_tsum_norm hsum
  refine h1.trans ?_
  refine Real.tsum_le_of_sum_le (fun n => norm_nonneg _) (fun s => ?_)
  simpa only [Real.norm_eq_abs] using sum_abs_le f s

/-- The functional on the dual of `c₀` given by summing the values on the unit vectors. -/
noncomputable def Phi : StrongDual ℝ E →L[ℝ] ℝ :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := StrongDual ℝ E) (F := ℝ) PhiLin 1 PhiLin_bound

lemma Phi_apply (f : StrongDual ℝ E) : Phi f = ∑' n, f (eb n) := rfl

lemma E_nonrefl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro hs
  obtain ⟨x, hx⟩ := hs Phi
  have hone : ∀ k, x k = 1 := by
    intro k
    have h := congrArg (fun F : StrongDual ℝ (StrongDual ℝ E) => F (evL k)) hx
    simp only [NormedSpace.dual_def, evL_apply] at h
    rw [h, Phi_apply]
    simp
  have htend : Tendsto (fun n => x n) atTop (𝓝 0) := by
    have h := x.zero_at_infty'
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
    exact h
  have h1 : Tendsto (fun n => x n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n => (hone n).symm)
  exact zero_ne_one (tendsto_nhds_unique htend h1)

/-- `c₀` with the norm `N`. -/
def Xsp : Type := E

noncomputable instance : AddCommGroup Xsp := inferInstanceAs (AddCommGroup E)
noncomputable instance : Module ℝ Xsp := inferInstanceAs (Module ℝ E)

/-- The identity map from the renormed space to `c₀`. -/
noncomputable def toE : Xsp →ₗ[ℝ] E := LinearMap.id

/-- The identity map from `c₀` to the renormed space. -/
noncomputable def ofE : E →ₗ[ℝ] Xsp := LinearMap.id

/-- `N` as a group norm. -/
noncomputable def XNorm : AddGroupNorm Xsp where
  toFun x := N (toE x)
  map_zero' := by
    have h := N_smul 0 (0 : E)
    simpa using h
  add_le' x y := by rw [map_add]; exact N_add _ _
  neg' x := by
    rw [map_neg, ← neg_one_smul ℝ (toE x), N_smul]; simp
  eq_zero_of_map_eq_zero' x h := by
    have h1 := norm_le_N (toE x)
    have h2 : toE x = 0 := norm_le_zero_iff.1 (h1.trans h.le)
    exact h2

noncomputable instance : NormedAddCommGroup Xsp := XNorm.toNormedAddCommGroup

lemma norm_X (x : Xsp) : ‖x‖ = N (toE x) := rfl

noncomputable instance : NormedSpace ℝ Xsp :=
  ⟨fun c x => by rw [norm_X, norm_X, map_smul, N_smul, Real.norm_eq_abs]⟩

/-- The identity as a continuous linear map to `c₀`. -/
noncomputable def toEL : Xsp →L[ℝ] E :=
  toE.mkContinuous 1 (fun x => by rw [one_mul, norm_X]; exact norm_le_N _)

/-- The identity as a continuous linear map from `c₀`. -/
noncomputable def ofEL : E →L[ℝ] Xsp :=
  ofE.mkContinuous 2 (fun y => by rw [norm_X]; exact N_le y)

noncomputable instance : CompleteSpace Xsp := by
  have hanti : AntilipschitzWith 2 toEL := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [norm_X]
    exact N_le _
  have he : IsUniformEmbedding toEL := hanti.isUniformEmbedding toEL.uniformContinuous
  let e : Xsp ≃ E :=
    { toFun := toEL, invFun := ofEL, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact (completeSpace_congr (e := e) he).2 inferInstance

lemma X_diff (x : Xsp) (hx : x ≠ 0) : DifferentiableAt ℝ (fun y : Xsp => ‖y‖) x := by
  have h1 : DifferentiableAt ℝ N (toEL x) := N_diff (toEL x) hx
  exact h1.comp x toEL.differentiableAt

lemma X_nonrefl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Xsp) := by
  intro hs
  apply E_nonrefl
  intro Φ
  obtain ⟨x, hx⟩ := hs (Φ.comp ((ContinuousLinearMap.compL ℝ E Xsp ℝ).flip ofEL))
  refine ⟨toEL x, ?_⟩
  ext f
  have h := congrArg (fun F : StrongDual ℝ (StrongDual ℝ Xsp) => F (f.comp toEL)) hx
  simp only [NormedSpace.dual_def] at h
  rw [NormedSpace.dual_def]
  exact h

end OMA.MO427699

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427699.main) := by
  intro h
  exact OMA.MO427699.X_nonrefl (h OMA.MO427699.Xsp (fun x hx => OMA.MO427699.X_diff x hx))
