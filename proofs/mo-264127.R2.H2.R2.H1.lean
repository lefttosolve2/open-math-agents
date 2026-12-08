import OMAReductions.R_mo_264127_R2_H2_R2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
The surviving states contain the source and omit the target. The direct contact
kills every such state. Removing it adds the identity to the transfer operator,
so the operator exponential gains a factor of exp(t). The proof uses the
chronological word definitions of MathOverflow 264127.
-/

open OMA.S_mo_264127
namespace DirectClock
noncomputable section
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev State (i j : V) := {A : Finset V // i ∈ A ∧ j ∉ A}

private def move (R : V → V → Prop) [DecidableRel R] {i j : V} (s : State i j)
    (e : V × V) : Option (State i j) :=
  if e.1 ∈ s.val ∧ R e.1 e.2 then
    if h : e.2 = j then none else
      some ⟨insert e.2 s.val, Finset.mem_insert_of_mem s.property.1,
        fun hj => (Finset.mem_insert.mp hj).elim (fun eq => h eq.symm) s.property.2⟩
  else some s

private def evalState {i j : V} (u : State i j → ℝ) (s : Option (State i j)) : ℝ :=
  s.elim 0 u

private def operator (R : V → V → Prop) [DecidableRel R] (i j : V) :
    (State i j → ℝ) →L[ℝ] (State i j → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u s => ∑ e : V × V, evalState u (move R s e)
    map_add' := by
      intro u v; funext s; change (∑ e : V × V, evalState (u + v) (move R s e)) = (∑ e : V × V, evalState u (move R s e)) + ∑ e : V × V, evalState v (move R s e)
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
      intro e _; cases move R s e <;> simp [evalState]
    map_smul' := by
      intro c u; funext s; change (∑ e : V × V, evalState (c • u) (move R s e)) = c * ∑ e : V × V, evalState u (move R s e)
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro e _; cases move R s e <;> simp [evalState]
  }

private theorem delete_operator (R : V → V → Prop) [DecidableRel R] (i j : V) (hR : R i j) :
    operator (fun x y => R x y ∧ (x,y) ≠ (i,j)) i j = operator R i j + 1 := by
  classical
  ext u s
  change (∑ e : V × V, evalState u (move _ s e)) = (∑ e : V × V, evalState u (move R s e)) + u s
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (i,j)), ← Finset.sum_erase_add _ _ (Finset.mem_univ (i,j))]
  have dirs : ∀ e ∈ (Finset.univ : Finset (V × V)).erase (i,j),
      evalState u (move (fun x y => R x y ∧ (x,y) ≠ (i,j)) s e) = evalState u (move R s e) := by
    intro e he
    obtain ⟨a,b⟩ := e
    have ne := (Finset.mem_erase.mp he).1
    unfold move
    split_ifs <;> first | rfl | grind
  have eq := Finset.sum_congr rfl dirs
  simpa [move, evalState, s.property.1, hR, eq] using congrArg (fun z => z + u s) eq

private def fail (R : V → V → Prop) (j : V) (A : Finset V) (k : ℕ) : ℝ := by
  classical
  exact ∑ w : Fin k → V × V, if ∃ v ∈ A, hit R v j k w then 0 else 1

omit [Fintype V] [DecidableEq V] in
private theorem stay (R : V → V → Prop) (j : V) (k) (w : Fin k → V × V) :
    hit R j j k w := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl (ih _)

omit [DecidableEq V] in
private theorem late (R : V → V → Prop) {j : V} {A : Finset V} (hj : j ∈ A) (k : ℕ) :
    fail R j A k = 0 := by
  classical
  unfold fail
  apply Finset.sum_eq_zero
  intro w _
  exact if_pos ⟨j,hj,stay R j k w⟩

private theorem step (R : V → V → Prop) [DecidableRel R] (j : V) (A : Finset V) (k : ℕ) :
    fail R j A (k+1) = ∑ e : V × V, fail R j (if e.1 ∈ A ∧ R e.1 e.2 then insert e.2 A else A) k := by
  classical
  unfold fail
  let E := Fin.consEquiv (fun _ : Fin (k+1) => V × V)
  rw [← E.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro w _
  change (if ∃ v ∈ A, hit R v j (k+1) (Fin.cons e w) then (0:ℝ) else 1) = _
  simp only [hit, Fin.cons_zero, Fin.tail_cons]
  by_cases hh : e.1 ∈ A ∧ R e.1 e.2
  · rw [if_pos hh]
    simp only [Finset.mem_insert]
    congr 1
    exact propext (by grind)
  · rw [if_neg hh]
    congr 1
    exact propext (by grind)

private theorem pow_fail (R : V → V → Prop) [DecidableRel R] (i j : V)
    (k : ℕ) (s : State i j) : ((operator R i j ^ k) 1) s = fail R j s.val k := by
  induction k generalizing s with
  | zero =>
    classical
    simp [fail, hit, s.property.2]
  | succ k ih =>
    classical
    rw [pow_succ', mul_apply_eq_comp, step]
    change (∑ e : V × V, evalState ((operator R i j ^ k) 1) (move R s e)) = _
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e.1 ∈ s.val ∧ R e.1 e.2
    · rw [if_pos h]
      by_cases he : e.2 = j
      · simp only [move, if_pos h, dif_pos he, evalState, Option.elim_none]
        exact (late R (Finset.mem_insert.mpr (Or.inl he.symm)) k).symm
      · simp only [move, if_pos h, dif_neg he, evalState, Option.elim_some]
        exact ih _
    · simp only [move, if_neg h, evalState, Option.elim_some]
      exact ih _

omit [DecidableEq V] in
private theorem from_singleton (R : V → V → Prop) (i j : V) (k : ℕ) :
    fail R j {i} k = ((Fintype.card V : ℝ)^2)^k - successes R i j k := by
  classical
  rw [eq_sub_iff_add_eq, fail, successes, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mem_singleton, exists_eq_left]
  have each (w : Fin k → V × V) :
      (if hit R i j k w then (0:ℝ) else 1) + (if hit R i j k w then 1 else 0) = 1 := by
    split_ifs <;> norm_num
  simp [each, Fintype.card_prod, sq]

private theorem eval_exp (R : V → V → Prop) [DecidableRel R] (i j : V) (s : State i j) (t : ℝ) :
    NormedSpace.exp (t • operator R i j) 1 s =
      ∑' k : ℕ, fail R j s.val k * t^k / k.factorial := by
  let K := operator R i j
  let φ := ContinuousLinearMap.apply ℝ (State i j → ℝ) (1 : State i j → ℝ)
  have h := Pi.hasSum.mp (φ.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • K))) s
  change φ (NormedSpace.exp (t • K)) s = _
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  simp only [φ, ContinuousLinearMap.apply_apply, smul_pow, smul_apply,
    Pi.smul_apply, smul_eq_mul, K, pow_fail]
  ring

private theorem prob_complement (R : V → V → Prop) [DecidableRel R] (i j : V)
    (ne : i ≠ j) {t : ℝ} (ht : 0 ≤ t) :
    1 - prob R i j t = Real.exp (-(Fintype.card V : ℝ)^2*t) *
      NormedSpace.exp (t • operator R i j) 1
        (⟨{i}, Finset.mem_singleton_self _, fun h => ne (Finset.mem_singleton.mp h).symm⟩ : State i j) := by
  classical
  rw [eval_exp]
  simp only [from_singleton, sub_mul, sub_div]
  let d := (Fintype.card V : ℝ)^2
  have h₁ : Summable (fun k : ℕ => d^k*t^k / k.factorial) := by
    simpa only [mul_pow] using Real.summable_pow_div_factorial (d*t)
  have h₂ : Summable (fun k : ℕ => (successes R i j k : ℝ)*t^k/k.factorial) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h₁
    gcongr
    dsimp only [d]
    norm_cast
    simpa [successes, Fintype.card_fun, Fintype.card_prod, sq] using
      Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R i j k w)
  change 1 - Real.exp (-d*t) * _ = Real.exp (-d*t) * (∑' k : ℕ, (d^k*t^k/k.factorial -
    (successes R i j k : ℝ)*t^k/k.factorial))
  rw [h₁.tsum_sub h₂]
  have ex : (∑' k : ℕ, d^k*t^k/k.factorial) = Real.exp (d*t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [mul_pow]
  rw [ex, mul_sub, ← Real.exp_add]
  rw [show -d*t + d*t = 0 by ring, Real.exp_zero]

omit [DecidableEq V] in
theorem direct_contact (R : V → V → Prop) (i j : V) (ne : i ≠ j) (adj : R i j)
    (t : ℝ) (ht : 0 ≤ t) :
    1 - prob R i j t = Real.exp (-t) *
      (1 - prob (fun x y => R x y ∧ (x,y) ≠ (i,j)) i j t) := by
  classical
  let E := State i j → ℝ
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  rw [prob_complement R i j ne ht, prob_complement _ i j ne ht, delete_operator R i j adj, smul_add, add_comm (t • operator R i j)]
  have scalar : t • (1 : E →L[ℝ] E) = algebraMap ℝ (E →L[ℝ] E) t := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [scalar, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
  simp only [smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]
  rw [Real.exp_neg]
  field_simp

end
end DirectClock

theorem OMA.solution : OMA.R_mo_264127_R2_H2_R2.H1 := by
  intro V _ R i j ne adj t ht
  exact DirectClock.direct_contact R i j ne adj t ht
