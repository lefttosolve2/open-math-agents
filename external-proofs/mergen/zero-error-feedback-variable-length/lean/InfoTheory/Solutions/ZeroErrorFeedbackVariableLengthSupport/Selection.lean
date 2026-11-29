import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Operational
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

/-- A strategy that draws one fresh code column in designated states only. -/
structure ColumnMachine (α β σ ι V : Type*) where
  useColumn : σ → Bool
  input : Option V → σ → ι → α
  step : Option V → σ → β → σ
  done : σ → Bool

namespace ColumnMachine

variable {α β σ ι V : Type*} (A : ColumnMachine α β σ ι V)

/-- Realize the strategy as a deterministic machine once its code columns are fixed. -/
def fixed (c : ℕ → V) : Machine α β (ℕ × σ) ι where
  input z m := A.input (if A.useColumn z.2 then some (c z.1) else none) z.2 m
  step z y :=
    if A.useColumn z.2 then (z.1 + 1, A.step (some (c z.1)) z.2 y)
    else (z.1, A.step none z.2 y)
  done z := A.done z.2

@[simp] theorem fixed_done (c : ℕ → V) (i : ℕ) (s : σ) :
    (A.fixed c).done (i, s) = A.done s := rfl

theorem fixed_input_data (c : ℕ → V) (i : ℕ) (s : σ) (m : ι)
    (h : A.useColumn s = true) : (A.fixed c).input (i, s) m = A.input (some (c i)) s m := by
  simp [fixed, h]

theorem fixed_input_control (c : ℕ → V) (i : ℕ) (s : σ) (m : ι)
    (h : A.useColumn s ≠ true) : (A.fixed c).input (i, s) m = A.input none s m := by
  simp [fixed, h]

theorem fixed_step_data (c : ℕ → V) (i : ℕ) (s : σ) (y : β)
    (h : A.useColumn s = true) :
    (A.fixed c).step (i, s) y = (i + 1, A.step (some (c i)) s y) := by
  simp [fixed, h]

theorem fixed_step_control (c : ℕ → V) (i : ℕ) (s : σ) (y : β)
    (h : A.useColumn s ≠ true) : (A.fixed c).step (i, s) y = (i, A.step none s y) := by
  simp [fixed, h]

variable [Fintype α] [Fintype β] [Fintype V]
variable (W : DMC α β) (P : ProbDist V)

/-- Expectation after one use, including a fresh independent column at a data use. -/
noncomputable def nextMean (m : ι) (s : σ) (f : σ → ℝ) : ℝ :=
  if A.useColumn s then
    ∑ v : V, P.pmf v *
      ∑ y : β, W.trans (A.input (some v) s m) y * f (A.step (some v) s y)
  else
    ∑ y : β, W.trans (A.input none s m) y * f (A.step none s y)

/-- Expected bounded lifetime when the code columns are independently distributed as `P`. -/
noncomputable def meanCost (m : ι) : ℕ → σ → ℝ
  | 0, _ => 0
  | n + 1, s => if A.done s then 0 else 1 + A.nextMean W P m s (meanCost m n)

private theorem sum_weighted_le {T : Type*} [Fintype T] (w f g : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hfg : ∀ t, 0 < w t → f t ≤ g t) :
    (∑ t, w t * f t) ≤ ∑ t, w t * g t := by
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : 0 < w t
  · exact mul_le_mul_of_nonneg_left (hfg t ht) (hw t)
  · have hz : w t = 0 := le_antisymm (le_of_not_gt ht) (hw t)
    simp [hz]

/-- A nonnegative potential with expected decrease at least one bounds the
mean bounded lifetime on the invariant states. -/
theorem meanCost_le_potential (m : ι) (potential : σ → ℝ) (invariant : σ → Prop)
    (h0 : ∀ s, invariant s → 0 ≤ potential s)
    (hdata : ∀ s, invariant s → A.done s ≠ true → A.useColumn s = true →
      ∀ v y, 0 < P.pmf v → 0 < W.trans (A.input (some v) s m) y →
        invariant (A.step (some v) s y))
    (hcontrol : ∀ s, invariant s → A.done s ≠ true → A.useColumn s ≠ true →
      ∀ y, 0 < W.trans (A.input none s m) y → invariant (A.step none s y))
    (hdrift : ∀ s, invariant s → A.done s ≠ true →
      1 + A.nextMean W P m s potential ≤ potential s)
    (n : ℕ) (s : σ) (hs : invariant s) :
    A.meanCost W P m n s ≤ potential s := by
  induction n generalizing s with
  | zero => exact h0 s hs
  | succ n ih =>
    by_cases hd : A.done s = true
    · rw [meanCost, ite_eq_left hd]
      exact h0 s hs
    rw [meanCost, ite_eq_right hd]
    refine le_trans (add_le_add (le_refl (1 : ℝ)) ?_) (hdrift s hs hd)
    by_cases hu : A.useColumn s = true
    · simp only [nextMean, ite_eq_left hu]
      refine sum_weighted_le _ _ _ P.nonneg fun v hv => ?_
      exact sum_weighted_le _ _ _ (W.nonneg _) fun y hy =>
        ih _ (hdata s hs hd hu v y hv hy)
    · simp only [nextMean, ite_eq_right hu]
      exact sum_weighted_le _ _ _ (W.nonneg _) fun y hy =>
        ih _ (hcontrol s hs hd hu y hy)

omit [Fintype V] in
private theorem cost_agree (m : ι) (n : ℕ) (i j : ℕ) (s : σ)
    (c d : ℕ → V) (h : ∀ k < n, c (i + k) = d (j + k)) :
    truncCost W (A.fixed c) m n (i, s) = truncCost W (A.fixed d) m n (j, s) := by
  induction n generalizing i j s with
  | zero => simp [truncCost]
  | succ n ih =>
    have h0 : c i = d j := by simpa using h 0 (Nat.zero_lt_succ n)
    by_cases hd : A.done s = true
    · simp [truncCost, fixed, hd]
    by_cases hu : A.useColumn s = true
    · simp only [truncCost, fixed_done, ite_eq_right hd,
        A.fixed_input_data _ _ _ _ hu, A.fixed_step_data _ _ _ _ hu, h0]
      apply congrArg (fun z : ℝ => 1 + z)
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih (i + 1) (j + 1) _ (fun k hk => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega))]
    · simp only [truncCost, fixed_done, ite_eq_right hd,
        A.fixed_input_control _ _ _ _ hu, A.fixed_step_control _ _ _ _ hu]
      apply congrArg (fun z : ℝ => 1 + z)
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih i j _ (fun k hk => h k (by omega))]

private def extendCode (fallback : V) {L : ℕ} (c : Fin L → V) (i : ℕ) : V :=
  if h : i < L then c ⟨i, h⟩ else fallback

omit [Fintype V] in
private theorem extendCode_zero (fallback v : V) {L : ℕ} (c : Fin L → V) :
    extendCode fallback (Fin.cons v c) 0 = v := by
  simp [extendCode]

omit [Fintype V] in
private theorem extendCode_succ (fallback v : V) {L : ℕ} (c : Fin L → V) (i : ℕ) :
    extendCode fallback (Fin.cons v c) (i + 1) = extendCode fallback c i := by
  by_cases h : i < L
  · have hs : i + 1 < L + 1 := by omega
    rw [extendCode, dite_eq_left hs, extendCode, dite_eq_left h]
    exact Fin.cons_succ (α := fun _ : Fin (L + 1) => V) v c ⟨i, h⟩
  · simp [extendCode, h]

private theorem weight_sum (L : ℕ) : (∑ c : Fin L → V, ∏ i, P.pmf (c i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [P.sum_one]

private theorem sum_weighted_step {T : Type*} [Fintype T]
    (w : T → ℝ) (a : β → ℝ) (g : β → T → ℝ) (hw : ∑ u, w u = 1) :
    (∑ u, w u * (1 + ∑ y, a y * g y u)) = 1 + ∑ y, a y * ∑ u, w u * g y u := by
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm]

/-- Integrating the bounded cost over a long enough independent code prefix gives
the recursively defined cost of drawing a fresh column only at data steps. -/
private theorem average_eq_meanCost (fallback : V) (m : ι) (n L : ℕ) (hn : n ≤ L) (s : σ) :
    (∑ c : Fin L → V, (∏ i, P.pmf (c i)) *
      truncCost W (A.fixed (extendCode fallback c)) m n (0, s)) = A.meanCost W P m n s := by
  classical
  induction n generalizing L s with
  | zero => simp [truncCost, meanCost]
  | succ n ih =>
    by_cases hd : A.done s = true
    · simp [truncCost, meanCost, fixed, hd]
    rw [meanCost, ite_eq_right hd, nextMean]
    by_cases hu : A.useColumn s = true
    · obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      have hn' : n ≤ L := Nat.le_of_succ_le_succ hn
      rw [ite_eq_left hu, ← (Fin.consEquiv (fun _ : Fin (L + 1) => V)).sum_comp,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        truncCost, fixed_done, ite_eq_right hd, A.fixed_input_data _ _ _ _ hu,
        A.fixed_step_data _ _ _ _ hu, extendCode_zero, zero_add]
      calc
        _ = ∑ v : V, P.pmf v *
            (1 + ∑ y : β, W.trans (A.input (some v) s m) y *
              A.meanCost W P m n (A.step (some v) s y)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have htail (c : Fin L → V) (y : β) :
              truncCost W (A.fixed (extendCode fallback (Fin.cons v c))) m n
                  (1, A.step (some v) s y) =
                truncCost W (A.fixed (extendCode fallback c)) m n (0, A.step (some v) s y) := by
            apply A.cost_agree
            intro k _
            simpa only [zero_add, Nat.add_comm 1 k] using extendCode_succ fallback v c k
          calc
            _ = P.pmf v * ∑ c : Fin L → V, (∏ i, P.pmf (c i)) *
                (1 + ∑ y : β, W.trans (A.input (some v) s m) y *
                  truncCost W (A.fixed (extendCode fallback c)) m n (0, A.step (some v) s y)) := by
              rw [Finset.mul_sum]
              simp_rw [mul_assoc, htail]
            _ = _ := by
              rw [sum_weighted_step _ _ _ (weight_sum P L)]
              simp_rw [ih L hn']
        _ = _ := by simp_rw [mul_add, mul_one, Finset.sum_add_distrib, P.sum_one]
    · rw [ite_eq_right hu]
      simp only [truncCost, fixed_done, ite_eq_right hd, A.fixed_input_control _ _ _ _ hu,
        A.fixed_step_control _ _ _ _ hu]
      rw [sum_weighted_step _ _ _ (weight_sum P L)]
      simp_rw [ih L (by omega : n ≤ L)]

omit [Fintype V] in
private theorem continuous_fixed_cost [TopologicalSpace V] [DiscreteTopology V]
    (fallback : V) (m : ι) (n : ℕ) (s : σ) :
    Continuous (fun c : ℕ → V => truncCost W (A.fixed c) m n (0, s)) := by
  have heq : (fun c : ℕ → V => truncCost W (A.fixed c) m n (0, s)) =
      (fun p : Fin n → V => truncCost W (A.fixed (extendCode fallback p)) m n (0, s)) ∘
        (fun (c : ℕ → V) (i : Fin n) => c i) := by
    funext c
    apply A.cost_agree
    intro k hk
    simp [extendCode, hk]
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply (i : ℕ))

/-- A uniform horizon bound in the independent-column ensemble yields one fixed
codebook meeting that bound at every horizon simultaneously. -/
theorem exists_fixed_of_meanCost {M : ℕ} (A : ColumnMachine α β σ (Fin M) V)
    (s : σ) (K : ℝ)
    (h : ∀ n, (1 / (M : ℝ)) * ∑ m, A.meanCost W P m n s ≤ K) :
    ∃ c : ℕ → V, ∀ n, (1 / (M : ℝ)) *
      ∑ m, truncCost W (A.fixed c) m n (0, s) ≤ K := by
  classical
  have hV : Nonempty V := by
    by_contra hn
    have : IsEmpty V := not_nonempty_iff.mp hn
    simpa using P.sum_one
  let fallback := Classical.choice hV
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let f (n : ℕ) (c : ℕ → V) : ℝ :=
    (1 / (M : ℝ)) * ∑ m, truncCost W (A.fixed c) m n (0, s)
  let F (n : ℕ) : Set (ℕ → V) := {c | f n c ≤ K}
  have hclosed (n : ℕ) : IsClosed (F n) := by
    apply isClosed_le _ continuous_const
    exact continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin M)) fun m _ =>
      A.continuous_fixed_cost W fallback m n s)
  have hdecr (n : ℕ) : F (n + 1) ⊆ F n := by
    intro c hc
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
      truncCost_mono W (A.fixed c) m (0, s) (Nat.le_succ n)) (by positivity)) hc
  have hfeasible (n : ℕ) : (F n).Nonempty := by
    let w (c : Fin n → V) := ∏ i, P.pmf (c i)
    have hw : (∑ c, w c) = 1 := weight_sum P n
    have hw0 (c : Fin n → V) : 0 ≤ w c := Finset.prod_nonneg fun i _ => P.nonneg (c i)
    have hf : (∑ c, w c * f n (extendCode fallback c)) =
        (1 / (M : ℝ)) * ∑ m, A.meanCost W P m n s := by
      let g (c : Fin n → V) (m : Fin M) := truncCost W (A.fixed (extendCode fallback c)) m n (0, s)
      calc
        _ = (1 / (M : ℝ)) * ∑ c, ∑ m, w c * g c m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp [f]
          rw [← Finset.mul_sum]
          exact mul_left_comm _ _ _
        _ = (1 / (M : ℝ)) * ∑ m, ∑ c, w c * g c m := by rw [Finset.sum_comm]
        _ = _ := by
          apply congrArg (fun r : ℝ => (1 / (M : ℝ)) * r)
          refine Finset.sum_congr rfl fun m _ => ?_
          exact A.average_eq_meanCost W P fallback m n n le_rfl s
    obtain ⟨c, hc⟩ : ∃ c : Fin n → V, f n (extendCode fallback c) ≤ K := by
      by_contra! hn
      have hne : (∑ c, w c) ≠ 0 := by simp [hw]
      obtain ⟨c, hc, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hs : (∑ x, w x * K) < ∑ x, w x * f n (extendCode fallback x) :=
        Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hn x).le (hw0 x))
          ⟨c, hc, mul_lt_mul_of_pos_left (hn c) (lt_of_le_of_ne (hw0 c) (Ne.symm hc0))⟩
      rw [← Finset.sum_mul, hw, one_mul, hf] at hs
      exact not_lt_of_ge (h n) hs
    exact ⟨extendCode fallback c, hc⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hdecr hfeasible (hclosed 0).isCompact hclosed
  exact ⟨c, Set.mem_iInter.mp hc⟩

end ColumnMachine

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
