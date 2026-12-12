import OMAStatements.S_mo_321637
import Mathlib

/-!
# A finite-grid method for the global optimum in MO 321637

For a fixed choice of switches, increasing an allocation can only increase
the reward. Round every coordinate up, clipping at the individual cap. This
preserves the threshold and costs at most n/r extra. A minimizer on the
threshold set in the box exists by compactness, even before imposing the
total budget. Comparing its cost to the budget gives the two alternatives.
-/

open OMA.S_mo_321637
namespace SigmoidGrid

variable {n : ℕ} {q d a b c t L : ℝ} {s : Fin n → ℝ} {binary : Bool}

private theorem compact_meets (hd : 0 < d) :
    IsCompact {x | meets q d a b c t L s binary x} := by
  have eq : {x | meets q d a b c t L s binary x} =
      Set.Icc (0 : Fin n → ℝ) (fun _ => L) ∩
        ⋃ π : Fin n → Bool, {x | t ≤ gain q d a b c s binary π x} := by
    ext x
    simp only [meets, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [eq]
  apply isCompact_Icc.inter_right
  apply isClosed_iUnion_of_finite
  intro π
  apply isClosed_le continuous_const
  unfold gain
  apply continuous_finsetSum
  intro i _
  by_cases h : (binary && !(π i)) = true
  · simp only [h, if_true]
    exact continuous_const
  · simp only [if_neg h]
    apply Continuous.sub _ continuous_const
    apply Continuous.div continuous_const
    · fun_prop
    · intro x
      positivity

private theorem gain_mono (hq : 0 < q) (hd : 0 < d) (ha : 0 < a)
    (hs : ∀ i, 0 < s i) (π : Fin n → Bool) {x y : Fin n → ℝ} (h : x ≤ y) :
    gain q d a b c s binary π x ≤ gain q d a b c s binary π y := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · apply sub_le_sub_right
    apply div_le_div_of_nonneg_left hq.le (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (h i) (mul_pos ha (hs i)).le) _)) hd.le)

private theorem round_up (hq : 0 < q) (hd : 0 < d) (ha : 0 < a)
    (hs : ∀ i, 0 < s i) {x : Fin n → ℝ} (hx : meets q d a b c t L s binary x)
    {r : ℕ} (hr : 0 < r) :
    ∃ k : Index n L r, meets q d a b c t L s binary (point L r k) ∧
        cost (point L r k) ≤ cost x + (n : ℝ) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨⟨lo, hi⟩, π, hπ⟩ := hx
  let k : Index n L r := fun i =>
    ⟨⌈(r : ℝ) * x i⌉₊, Nat.lt_succ_of_le (Nat.ceil_mono
      (mul_le_mul_of_nonneg_left (hi i) hr'.le))⟩
  have hxk : x ≤ point L r k := by
    intro i
    refine le_min (hi i) ((le_div_iff₀ hr').mpr ?_)
    rw [mul_comm]
    exact Nat.le_ceil _
  refine ⟨k, ⟨⟨lo.trans hxk, fun i => min_le_left _ _⟩,
    π, hπ.trans (gain_mono hq hd ha hs π hxk)⟩, ?_⟩
  calc
    cost (point L r k) ≤ ∑ i, (x i + 1 / (r : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (min_le_right _ _).trans
      rw [div_le_iff₀ hr', add_mul, div_mul_cancel₀ _ hr'.ne', mul_comm (x i)]
      exact (Nat.ceil_lt_add_one (mul_nonneg hr'.le (show 0 ≤ x i from lo i))).le
    _ = cost x + (n : ℝ) / r := by
      simp [cost, Finset.sum_add_distrib, div_eq_mul_inv]

end SigmoidGrid

open SigmoidGrid

theorem OMA.solution : type_of% @OMA.S_mo_321637.main := by
  classical
  intro n q d a b c t L s hq hd ha _hb _hc _ht _hL _hs hs binary
  let F := meets q d a b c t L s binary
  by_cases hne : Set.Nonempty {x | F x}
  · have cont : Continuous (cost (n := n)) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    obtain ⟨x, hx, hm⟩ := (compact_meets hd).exists_isMinOn hne cont.continuousOn
    have best : ∀ y, F y → cost x ≤ cost y := isMinOn_iff.mp hm
    by_cases hb : cost x ≤ L
    · right
      refine ⟨x, hx, hb, best, ?_⟩
      intro r hr
      obtain ⟨k,hk,hbound⟩ := round_up hq hd ha hs hx hr
      let candidates := Finset.univ.filter fun j : Index n L r => F (point L r j)
      have mem (j : Index n L r) : j ∈ candidates ↔ F (point L r j) := by
        simp [candidates]
      obtain ⟨j,hj,hjmin⟩ := Finset.exists_min_image candidates
        (fun u => cost (point L r u)) ⟨k,(mem k).mpr hk⟩
      have hj' := (mem j).mp hj
      exact ⟨j,hj',⟨best _ hj', (hjmin k ((mem k).mpr hk)).trans hbound⟩,
        fun u hu => hjmin u ((mem u).mpr hu)⟩
    · left
      refine ⟨fun ⟨y, hy, hyl⟩ => hb ((best y hy).trans hyl), ?_⟩
      have gap : 0 < cost x - L := sub_pos.mpr (lt_of_not_ge hb)
      obtain ⟨r, hr⟩ := exists_nat_gt ((n : ℝ) / (cost x - L))
      have hr' : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
      have near : (n : ℝ) / r < cost x - L := by
        rw [div_lt_iff₀ hr', mul_comm]
        exact (div_lt_iff₀ gap).mp hr
      refine ⟨r, Nat.cast_pos.mp hr', fun k hk => ?_⟩
      exact lt_of_lt_of_le (by linarith) (best _ hk)
  · left
    exact ⟨fun ⟨x,hx,_⟩ => hne ⟨x,hx⟩, 1, one_pos, fun k hk => (hne ⟨_,hk⟩).elim⟩
