import OMAStatements.S_mo_252512

open Finset
open scoped BigOperators

namespace BinaryMartingaleStability

noncomputable section

theorem probability_range (a b x : ℝ) (ab : a<b) (x0 : a≤x) (x1 : x≤b) :
    0 ≤ probability a b x ∧ probability a b x ≤ 1 := by
  unfold probability
  have pos := sub_pos.mpr ab
  exact ⟨div_nonneg (sub_nonneg.mpr x0) pos.le, (div_le_one pos).2 (by linarith)⟩

theorem unique_barycenter (a b x p : ℝ) (ab : a<b) :
    (∑ r, mass p r * endpoint a b r) = x ↔ p = probability a b x := by
  rw [Fintype.sum_bool]
  simp [mass, endpoint]
  rw [probability, eq_div_iff (sub_ne_zero.mpr ab.ne')]
  constructor <;> intro h <;> linarith

theorem plan_nonnegative (p q : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) (u v : Bool) :
    0 ≤ monotonePlan p q u v := by
  cases u <;> cases v <;> simp only [monotonePlan, Bool.false_eq_true, if_false, if_true]
  · exact sub_nonneg.mpr (max_le p1 q1)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min p0 q0

theorem plan_left (p q : ℝ) (u : Bool) :
    (∑ v, monotonePlan p q u v) = mass p u := by
  rw [Fintype.sum_bool]
  cases u
  all_goals
    rcases le_total p q with h | h
    · simp [monotonePlan,mass,min_eq_left h,max_eq_right h,
        max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    · simp [monotonePlan,mass,min_eq_right h,max_eq_left h,
        max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]

theorem plan_right (p q : ℝ) (v : Bool) :
    (∑ u, monotonePlan p q u v) = mass q v := by
  rw [Fintype.sum_bool]
  cases v
  all_goals
    rcases le_total p q with h | h
    · simp [monotonePlan,mass,min_eq_left h,max_eq_right h,
        max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    · simp [monotonePlan,mass,min_eq_right h,max_eq_left h,
        max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]

theorem cost_off_diagonal (a b : ℝ) (ab : a≤b) (plan : Bool → Bool → ℝ) :
    twoPointCost a b plan = (b-a)*(plan true false + plan false true) := by
  unfold twoPointCost
  simp [endpoint, abs_of_nonneg (sub_nonneg.mpr ab),abs_of_nonpos (sub_nonpos.mpr ab)]
  ring

theorem monotone_cost (a b p q : ℝ) (ab : a≤b) :
    twoPointCost a b (monotonePlan p q) = (b-a)*|p-q| := by
  rw [cost_off_diagonal a b ab]
  rcases le_total p q with h | h
  · simp [monotonePlan,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
  · simp [monotonePlan,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]

theorem optimal_binary (a b p q : ℝ) (ab : a≤b) (plan : Bool → Bool → ℝ)
    (nonneg : ∀ u v, 0≤plan u v)
    (left : ∀ u, (∑ v, plan u v)=mass p u)
    (right : ∀ v, (∑ u, plan u v)=mass q v) :
    (b-a)*|p-q| ≤ twoPointCost a b plan := by
  rw [cost_off_diagonal a b ab]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ab)
  have l := left true
  have r := right true
  rw [Fintype.sum_bool] at l r
  simp only [mass, if_true] at l r
  rw [abs_le]
  exact ⟨by linarith [nonneg true false],by linarith [nonneg false true]⟩

theorem normalization_factor (a b x y : ℝ) (ab : a<b) :
    (b-a)*|probability a b x-probability a b y| = |x-y| := by
  have den : 0 < b-a := sub_pos.mpr ab
  unfold probability
  rw [← sub_div, abs_div, abs_of_pos den]
  have eq : x-a-(y-a) = x-y := by ring
  rw [eq]
  field_simp [den.ne']


end

end BinaryMartingaleStability

open Finset
open scoped BigOperators

namespace BinaryMartingaleStability

noncomputable section

theorem lift_nonnegative {I J : Type*} (a b : ℝ) (ab : a<b)
    (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, a≤x i ∧ x i≤b) (hy : ∀ j, a≤y j ∧ y j≤b)
    (source : I → J → ℝ) (hs : ∀ i j, 0≤source i j) :
    ∀ i j u v, 0 ≤ liftPlan a b x y source i j u v := by
  intro i j u v
  obtain ⟨p0,p1⟩ := probability_range a b _ ab (hx i).1 (hx i).2
  obtain ⟨q0,q1⟩ := probability_range a b _ ab (hy j).1 (hy j).2
  exact mul_nonneg (hs i j) (plan_nonnegative _ _ p0 p1 q0 q1 u v)

theorem lift_marginals {I J : Type*} [Fintype I] [Fintype J] (a b : ℝ)
    (x : I → ℝ) (y : J → ℝ) (source : I → J → ℝ) :
    (∀ i u, (∑ j, ∑ v, liftPlan a b x y source i j u v) =
      (∑ j, source i j) * mass (probability a b (x i)) u) ∧
    (∀ j v, (∑ i, ∑ u, liftPlan a b x y source i j u v) =
      (∑ i, source i j) * mass (probability a b (y j)) v) := by
  constructor
  · intro i u
    simp only [liftPlan, ← mul_sum, plan_left, sum_mul]
  · intro j v
    simp only [liftPlan, ← mul_sum, plan_right, sum_mul]

theorem plan_total (p q : ℝ) : (∑ u, ∑ v, monotonePlan p q u v)=1 := by
  simp_rw [plan_left]
  simp [mass]

theorem exact_lift_cost {I J : Type*} [Fintype I] [Fintype J] (a b : ℝ) (ab : a<b)
    (x : I → ℝ) (y : J → ℝ) (source : I → J → ℝ) :
    pairCost a b x y (liftPlan a b x y source) = 2*sourceCost x y source := by
  unfold pairCost sourceCost
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let p := probability a b (x i)
  let q := probability a b (y j)
  let d := |x i-y j|
  let K := monotonePlan p q
  have term :
      (∑ u, ∑ v, K u v * (d+|endpoint a b u-endpoint a b v|)) = d+d := by
    have first : (∑ u, ∑ v, K u v * d) = d := by
      simp only [← sum_mul, K, plan_total, one_mul]
    have second : (∑ u, ∑ v, K u v * |endpoint a b u-endpoint a b v|) = d := by
      change twoPointCost a b (monotonePlan p q) = _
      rw [monotone_cost a b p q ab.le]
      exact normalization_factor a b _ _ ab
    simp only [mul_add,sum_add_distrib,first,second]
  calc
    _ = source i j * (∑ u, ∑ v, K u v * (d+|endpoint a b u-endpoint a b v|)) := by
      simp only [liftPlan,K,p,q,d,mul_sum,mul_assoc]
    _ = _ := by rw [term]; dsimp [d]; ring


end

end BinaryMartingaleStability

open Finset
open scoped BigOperators

namespace BinaryMartingaleStability

noncomputable section

theorem destination_dual (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2) :
    (∑ row, ∑ terminal, inwardMass ε row terminal *
      |inwardEndpoint ε row - endpoint 0 1 terminal|) = 2*ε*(1-ε) := by
  have e1 : ε≤1 := by linarith
  norm_num [Fintype.sum_bool,inwardMass,mass,inwardEndpoint,endpoint,
    abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr e1)]
  have h : |ε-1| = 1-ε := by rw [abs_of_nonpos (sub_nonpos.mpr e1)]; ring
  rw [h]
  ring

theorem repair_lower (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2)
    (repair : Bool → Bool → Bool → ℝ) (nonnegative : ∀ old row term, 0≤repair old row term)
    (columns : ∀ row term, (∑ old, repair old row term) = inwardMass ε row term) :
    2*ε*(1-ε) ≤ repairCost ε repair := by
  have bound (old row term : Bool) :
      |inwardEndpoint ε row - endpoint 0 1 term| ≤
        |endpoint 0 1 old-inwardEndpoint ε row|+|endpoint 0 1 old-endpoint 0 1 term| := by
    have he : inwardEndpoint ε row - endpoint 0 1 term =
        -(endpoint 0 1 old-inwardEndpoint ε row)+(endpoint 0 1 old-endpoint 0 1 term) := by ring
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(endpoint 0 1 old-inwardEndpoint ε row))
      (endpoint 0 1 old-endpoint 0 1 term)
  calc
    _ = ∑ row, ∑ term, inwardMass ε row term * |inwardEndpoint ε row-endpoint 0 1 term| :=
      (destination_dual ε lo hi).symm
    _ = ∑ row, ∑ term, ∑ old, repair old row term * |inwardEndpoint ε row-endpoint 0 1 term| := by
      simp only [← sum_mul,columns]
    _ = ∑ row, ∑ old, ∑ term, repair old row term * |inwardEndpoint ε row-endpoint 0 1 term| := by
      exact sum_congr rfl fun row _ => sum_comm
    _ = ∑ old, ∑ row, ∑ term, repair old row term * |inwardEndpoint ε row-endpoint 0 1 term| := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro old _
      apply sum_le_sum
      intro row _
      apply sum_le_sum
      intro term _
      exact mul_le_mul_of_nonneg_left (bound old row term) (nonnegative old row term)

theorem diagonal_repair_feasible (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2) :
    (∀ old row term, 0≤diagonalRepair ε old row term) ∧
    (∀ row term, (∑ old, diagonalRepair ε old row term) = inwardMass ε row term) ∧
    (∀ old, (∑ row, ∑ term, diagonalRepair ε old row term) = 1/2) := by
  constructor
  · intro old row term
    have h : 0≤inwardMass ε row term := by
      cases row <;> cases term <;> simp [inwardMass,inwardEndpoint,mass] <;> linarith
    by_cases eq : old=term <;> simp [diagonalRepair,eq,h]
  · constructor
    · intro row term
      cases term <;> simp [diagonalRepair]
    · intro old
      cases old <;>
        norm_num [Fintype.sum_bool,diagonalRepair,inwardMass,inwardEndpoint,mass] <;> ring

theorem diagonal_repair_cost (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2) :
    repairCost ε (diagonalRepair ε) = 2*ε*(1-ε) := by
  unfold repairCost
  calc
    _ = ∑ row, ∑ old, ∑ term, diagonalRepair ε old row term *
          (|endpoint 0 1 old-inwardEndpoint ε row|+|endpoint 0 1 old-endpoint 0 1 term|) := sum_comm
    _ = ∑ row, ∑ term, ∑ old, diagonalRepair ε old row term *
          (|endpoint 0 1 old-inwardEndpoint ε row|+|endpoint 0 1 old-endpoint 0 1 term|) := by
      exact sum_congr rfl fun row _ => sum_comm
    _ = ∑ row, ∑ term, inwardMass ε row term*|inwardEndpoint ε row-endpoint 0 1 term| := by
      apply sum_congr rfl
      intro row _
      apply sum_congr rfl
      intro term _
      cases term <;>
        simp [diagonalRepair,abs_sub_comm]
    _ = _ := destination_dual ε lo hi

theorem source_sharp_cost (ε : ℝ) (lo : 0≤ε) (hi : ε≤1/2) :
    (∀ old row, ε≤|endpoint 0 1 old - inwardEndpoint ε row|) ∧
    (∀ old, |endpoint 0 1 old - inwardEndpoint ε old| = ε) := by
  constructor
  · intro old row
    cases old <;> cases row <;> simp [endpoint,inwardEndpoint,abs_of_nonneg lo] <;>
      first | linarith [le_abs_self (1-ε)] | linarith [neg_abs_le (ε-1)]
  · intro old
    cases old <;>
      simp [endpoint,inwardEndpoint,abs_of_nonneg lo, show 1-(1-ε)=ε by ring]


end

end BinaryMartingaleStability

open BinaryMartingaleStability in
theorem OMA.solution : type_of% @OMA.S_mo_252512.main :=
  ⟨unique_barycenter, optimal_binary,
    fun I J => @lift_nonnegative I J,
    fun I J _ _ => @lift_marginals I J _ _,
    fun I J _ _ => @exact_lift_cost I J _ _,
    source_sharp_cost, repair_lower, diagonal_repair_feasible, diagonal_repair_cost⟩
