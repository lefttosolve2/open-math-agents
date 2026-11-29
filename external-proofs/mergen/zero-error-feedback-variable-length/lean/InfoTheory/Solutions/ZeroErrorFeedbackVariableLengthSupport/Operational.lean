import InfoTheory.Problems.ZeroErrorFeedbackVariableLength
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

open InfoTheory.Problems.ZeroErrorFeedbackVariableLength

structure Machine (α β σ ι : Type*) where
  input : σ → ι → α
  step : σ → β → σ
  done : σ → Bool

/-- Number of channel uses in the first `n` steps, in expectation for a fixed message. -/
noncomputable def truncCost {α β σ ι : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (A : Machine α β σ ι) (m : ι) : ℕ → σ → ℝ
  | 0, _ => 0
  | n + 1, s =>
    if A.done s then 0 else 1 + ∑ y : β, W.trans (A.input s m) y *
      truncCost W A m n (A.step s y)

section Paths

variable {α β σ ι : Type*}

/-- The state is a causal function of the observed prefix. -/
def Machine.run (A : Machine α β σ ι) : (t : ℕ) → σ → (Fin t → β) → σ
  | 0, s, _ => s
  | t + 1, s, y => A.run t (A.step s (y 0)) (Fin.tail y)

variable {M : ℕ}

def Machine.encoder (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (m : Fin M) (y : Fin t → β) : α :=
  A.input (A.run t s y) m

def Machine.stop (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (y : Fin t → β) : Bool :=
  A.done (A.run t s y)

def Machine.decoder (A : Machine α β σ (Fin M)) (s : σ) (read : σ → Fin M)
    (t : ℕ) (y : Fin t → β) : Fin M :=
  read (A.run t s y)

private theorem isStopPath_zero (A : Machine α β σ (Fin M)) (s : σ)
    (y : Fin 0 → β) : IsStopPath (A.stop s) 0 y ↔ A.done s = true := by
  simp [IsStopPath, Machine.stop, Machine.run]

private theorem isStopPath_succ (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (y : Fin (t + 1) → β) :
    IsStopPath (A.stop s) (t + 1) y ↔
      A.done s = false ∧ IsStopPath (A.stop (A.step s (y 0))) t (Fin.tail y) := by
  unfold IsStopPath
  constructor
  · rintro ⟨hfinal, hearly⟩
    exact ⟨hearly 0, hfinal, fun i => hearly i.succ⟩
  · rintro ⟨hinit, hfinal, hearly⟩
    refine ⟨hfinal, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hinit
    · exact hearly j

variable [Fintype α] [Fintype β]

private theorem pathProb_zero (W : DMC α β) (A : Machine α β σ (Fin M))
    (s : σ) (m : Fin M) (y : Fin 0 → β) :
    pathProb W (A.encoder s) m 0 y = 1 := by
  simp [pathProb]

private theorem pathProb_succ (W : DMC α β) (A : Machine α β σ (Fin M))
    (s : σ) (m : Fin M) (t : ℕ) (y : Fin (t + 1) → β) :
    pathProb W (A.encoder s) m (t + 1) y =
      W.trans (A.input s m) (y 0) *
        pathProb W (A.encoder (A.step s (y 0))) m t (Fin.tail y) := by
  rw [pathProb, Fin.prod_univ_succ, pathProb]
  congr 1

private theorem run_invariant (W : DMC α β) (A : Machine α β σ (Fin M))
    (I : Fin M → σ → Prop)
    (hstep : ∀ m s y, I m s → 0 < W.trans (A.input s m) y → I m (A.step s y))
    (m : Fin M) (t : ℕ) (s : σ) (y : Fin t → β)
    (hi : I m s) (hp : 0 < pathProb W (A.encoder s) m t y) :
    I m (A.run t s y) := by
  induction t generalizing s with
  | zero => exact hi
  | succ t ih =>
    rw [pathProb_succ] at hp
    rcases (mul_pos_iff.mp hp).resolve_right
      (fun hn => (not_lt_of_ge (W.nonneg _ _)) hn.1) with ⟨htrans, htail⟩
    exact ih _ _ (hstep _ _ _ hi htrans) htail

/-- Probability of a first stop after exactly the indicated number of channel uses. -/
private noncomputable def stopMass (W : DMC α β) (A : Machine α β σ ι) (m : ι) :
    ℕ → σ → ℝ
  | 0, s => if A.done s then 1 else 0
  | n + 1, s =>
    if A.done s then 0 else
      ∑ y : β, W.trans (A.input s m) y * stopMass W A m n (A.step s y)

open Classical in
private theorem stopMass_eq (W : DMC α β) (A : Machine α β σ (Fin M))
    (m : Fin M) (t : ℕ) (s : σ) :
    stopMass W A m t s = ∑ y : Fin t → β,
      if IsStopPath (A.stop s) t y then pathProb W (A.encoder s) m t y else 0 := by
  induction t generalizing s with
  | zero =>
    simp [stopMass, isStopPath_zero, pathProb_zero]
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => β)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, isStopPath_succ, pathProb_succ, Fin.cons_zero,
      Fin.tail_cons, stopMass]
    cases hd : A.done s with
    | true => simp
    | false =>
      simp only [true_and]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split <;> simp_all

end Paths

section Costs

variable {α β σ ι : Type*} [Fintype α] [Fintype β]

/-- Probability of still awaiting the stop after the indicated number of uses. -/
private noncomputable def survival (W : DMC α β) (A : Machine α β σ ι) (m : ι) :
    ℕ → σ → ℝ
  | 0, s => if A.done s then 0 else 1
  | n + 1, s =>
    if A.done s then 0 else
      ∑ y : β, W.trans (A.input s m) y * survival W A m n (A.step s y)

private theorem survival_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ survival W A m n s := by
  induction n generalizing s with
  | zero => simp only [survival]; split <;> norm_num
  | succ n ih =>
    simp only [survival]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _)

theorem truncCost_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ truncCost W A m n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [truncCost]
    split
    · exact le_rfl
    · exact add_nonneg zero_le_one
        (Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _))

private theorem truncCost_succ_eq_add_survival (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m (n + 1) s = truncCost W A m n s + survival W A m n s := by
  induction n generalizing s with
  | zero => cases h : A.done s <;> simp [truncCost, survival, h]
  | succ n ih =>
    cases h : A.done s with
    | true => simp [truncCost, survival, h]
    | false =>
      have hcost (k : ℕ) : truncCost W A m (k + 1) s =
          1 + ∑ y : β, W.trans (A.input s m) y * truncCost W A m k (A.step s y) := by
        simp only [truncCost, h, Bool.false_eq_true, ite_false]
      have hsurv : survival W A m (n + 1) s =
          ∑ y : β, W.trans (A.input s m) y * survival W A m n (A.step s y) := by
        simp only [survival, h, Bool.false_eq_true, ite_false]
      rw [hcost (n + 1), hcost n, hsurv]
      simp_rw [ih, mul_add, Finset.sum_add_distrib]
      ring

theorem truncCost_mono (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) : Monotone (fun n => truncCost W A m n s) :=
  monotone_nat_of_le_succ fun n => by
    rw [truncCost_succ_eq_add_survival]
    exact le_add_of_nonneg_right (survival_nonneg W A m n s)

private theorem truncCost_eq_sum_survival (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m n s = ∑ k ∈ Finset.range n, survival W A m k s := by
  induction n with
  | zero => simp [truncCost]
  | succ n ih => rw [truncCost_succ_eq_add_survival, Finset.sum_range_succ, ih]

private theorem stopMass_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ stopMass W A m n s := by
  induction n generalizing s with
  | zero => simp only [stopMass]; split <;> norm_num
  | succ n ih =>
    simp only [stopMass]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _)

private theorem stopMass_zero_eq_sub (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) : stopMass W A m 0 s = 1 - survival W A m 0 s := by
  cases h : A.done s <;> simp [stopMass, survival, h]

private theorem stopMass_succ_eq_sub (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    stopMass W A m (n + 1) s = survival W A m n s - survival W A m (n + 1) s := by
  induction n generalizing s with
  | zero =>
    cases h : A.done s with
    | true => simp [stopMass, survival, h]
    | false =>
      rw [stopMass, survival, survival]
      simp only [h, Bool.false_eq_true, ite_false]
      simp_rw [stopMass_zero_eq_sub, mul_sub, mul_one, Finset.sum_sub_distrib, W.sum_one]
  | succ n ih =>
    cases h : A.done s with
    | true => simp [stopMass, survival, h]
    | false =>
      have hsurv (k : ℕ) : survival W A m (k + 1) s =
          ∑ y : β, W.trans (A.input s m) y * survival W A m k (A.step s y) := by
        simp only [survival, h, Bool.false_eq_true, ite_false]
      rw [hsurv n, hsurv (n + 1), stopMass]
      simp only [h, Bool.false_eq_true, ite_false]
      simp_rw [ih, mul_sub, Finset.sum_sub_distrib]

private theorem sum_stopMass (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    (∑ k ∈ Finset.range (n + 1), stopMass W A m k s) = 1 - survival W A m n s := by
  induction n with
  | zero => simpa using stopMass_zero_eq_sub W A m s
  | succ n ih => rw [Finset.sum_range_succ, ih, stopMass_succ_eq_sub]; ring

private theorem truncCost_eq_weighted (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m n s =
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * stopMass W A m k s) +
        (n : ℝ) * survival W A m n s := by
  induction n with
  | zero => simp [truncCost]
  | succ n ih =>
    rw [truncCost_succ_eq_add_survival, ih,
      Finset.sum_range_succ _ (n + 1), stopMass_succ_eq_sub]
    push_cast
    ring

private theorem weighted_le_cost (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    (∑ k ∈ Finset.range n, (k : ℝ) * stopMass W A m k s) ≤ truncCost W A m n s := by
  rw [truncCost_eq_weighted, Finset.sum_range_succ]
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (survival_nonneg W A m n s)
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (stopMass_nonneg W A m n s)
  linarith

private theorem summable_stopMass (W : DMC α β) (A : Machine α β σ ι) (m : ι) (s : σ) :
    Summable (fun n => stopMass W A m n s) := by
  refine summable_of_sum_range_le (fun n => stopMass_nonneg W A m n s) (c := 1) ?_
  intro n
  cases n with
  | zero => simp
  | succ n => rw [sum_stopMass]; exact sub_le_self _ (survival_nonneg W A m n s)

private theorem tsum_stopMass (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) {K : ℝ} (h : ∀ n, truncCost W A m n s ≤ K) :
    ∑' n, stopMass W A m n s = 1 := by
  have hsurv : Summable (fun n => survival W A m n s) := by
    refine summable_of_sum_range_le (fun n => survival_nonneg W A m n s) (c := K) ?_
    intro n
    rw [← truncCost_eq_sum_survival]
    exact h n
  have hleft := (summable_stopMass W A m s).hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have hright : Filter.Tendsto
      (fun n => (∑ k ∈ Finset.range (n + 1), stopMass W A m k s))
      Filter.atTop (nhds 1) := by
    simp_rw [sum_stopMass]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurv.tendsto_atTop_zero
  exact tendsto_nhds_unique hleft hright

end Costs

/-- A uniform bound on truncated costs gives the catalogue's stopping-time guarantee. -/
theorem Machine.achieves {α β σ : Type*} [Fintype α] [Fintype β] {M : ℕ}
    (W : DMC α β) (A : Machine α β σ (Fin M)) (s : σ) (read : σ → Fin M)
    (I : Fin M → σ → Prop) (hinit : ∀ m, I m s)
    (hstep : ∀ m s y, I m s → 0 < W.trans (A.input s m) y → I m (A.step s y))
    (hread : ∀ m s, I m s → A.done s = true → read s = m)
    (hM : 0 < M) {K : ℝ}
    (hbound : ∀ n, ((1 : ℝ) / (M : ℝ)) * ∑ m, truncCost W A m n s ≤ K) :
    ∃ (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
      (stop : ∀ t : ℕ, (Fin t → β) → Bool)
      (dec : ∀ t : ℕ, (Fin t → β) → Fin M),
      IsZeroErrorVLFCode W M enc stop dec ∧ expectedStopTime W M enc stop ≤ K := by
  classical
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have htotal n : ∑ m, truncCost W A m n s ≤ K * (M : ℝ) := by
    apply (div_le_iff₀ hMreal).mp
    simpa [div_eq_mul_inv, mul_comm] using hbound n
  have hper m n : truncCost W A m n s ≤ K * (M : ℝ) :=
    (Finset.single_le_sum (fun q _ => truncCost_nonneg W A q n s)
      (Finset.mem_univ m)).trans (htotal n)
  let f (m : Fin M) (t : ℕ) : ℝ := (t : ℝ) * stopMass W A m t s
  have hf m n : 0 ≤ f m n := mul_nonneg (Nat.cast_nonneg _) (stopMass_nonneg W A m n s)
  have hfin m : Summable (f m) :=
    summable_of_sum_range_le (hf m) (fun n => (weighted_le_cost W A m n s).trans (hper m n))
  have hsum : (∑' n, ∑ m, f m n) ≤ K * (M : ℝ) := by
    apply Real.tsum_le_of_sum_range_le (fun n => Finset.sum_nonneg fun m _ => hf m n)
    intro n
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun m _ => weighted_le_cost W A m n s).trans (htotal n)
  have hswap : (∑' n, ∑ m, f m n) = ∑ m, ∑' n, f m n :=
    Summable.tsum_finsetSum (fun m _ => hfin m)
  refine ⟨A.encoder s, A.stop s, A.decoder s read, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    simp_rw [← stopMass_eq]
    exact summable_stopMass W A m s
  · intro m
    simp_rw [← stopMass_eq]
    exact tsum_stopMass W A m s (hper m)
  · intro m
    simp_rw [← stopMass_eq]
    exact hfin m
  · intro m t y hstop hprob
    exact hread m _ (run_invariant W A I hstep m t s y (hinit m) hprob) hstop.1
  · simp only [expectedStopTime, ← stopMass_eq]
    change ((1 : ℝ) / (M : ℝ)) * (∑ m, ∑' n, f m n) ≤ K
    rw [← hswap, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hMreal).mpr hsum

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
