import InfoTheory.Solutions.FSC.Channel
import InfoTheory.Solutions.FSC.Renewal

/-! For a fixed control block, the expected number of revealed payload bits is
the sum of the one-step rewards computed from the physical state posterior.
The calculation starts from either state, or any mixture of the two. -/

noncomputable section
open scoped BigOperators

namespace InfoTheory.Solutions.FSC

/-- Number of revealed bits in the mask. -/
def revealCount (n : ℕ) (e : Fin n → Bool) : ℝ :=
  ∑ i, if e i then 1 else 0

@[simp] theorem revealCount_cons {n : ℕ} (b : Bool) (e : Fin n → Bool) :
    revealCount (n + 1) (Fin.cons b e) = (if b then 1 else 0) + revealCount n e := by
  simp only [revealCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Total reward inferred from the controls, starting with state-one probability `x`. -/
def rewardSum : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a =>
    Renewal.reward x (a 0) + rewardSum n (Renewal.next x (a 0)) (fun i => a i.succ)

private theorem sum_masks_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e, f e = ∑ b : Bool, ∑ t : Fin n → Bool, f (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

/-- The channel's mask law is normalized under each initial state. -/
@[simp] theorem maskTrans_sum (n : ℕ) (a : Fin n → Bool) (s : Fin 2) :
    ∑ e, maskTrans n a e s = 1 := by
  induction n generalizing s with
  | zero => simp [maskTrans]
  | succ n ih =>
    rw [sum_masks_cons, Fintype.sum_bool]
    simp only [maskTrans, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_two,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih, mul_one]
    cases ha : a 0 <;> fin_cases s <;> norm_num [stateWeight, revealWeight]

/-- The expected count evaluated directly using the physical channel. -/
def maskExpected (n : ℕ) (a : Fin n → Bool) (s : Fin 2) : ℝ :=
  ∑ e, maskTrans n a e s * revealCount n e

private theorem sum_weighted_count (n : ℕ) (a : Fin n → Bool) (s : Fin 2) (c d : ℝ) :
    (∑ e, (c * maskTrans n a e s) * (d + revealCount n e)) =
      c * (d + maskExpected n a s) := by
  calc
    _ = ∑ e, (c * d * maskTrans n a e s + c * (maskTrans n a e s * revealCount n e)) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, maskTrans_sum, mul_one, maskExpected]
      ring

private theorem maskExpected_succ (n : ℕ) (a : Fin (n + 1) → Bool) (s : Fin 2) :
    maskExpected (n + 1) a s = ∑ t, stateWeight (a 0) s t *
      (revealWeight t true + maskExpected n (fun i => a i.succ) t) := by
  change (∑ e, maskTrans (n + 1) a e s * revealCount (n + 1) e) = _
  rw [sum_masks_cons, Fintype.sum_bool]
  simp only [maskTrans, Fin.cons_zero, Fin.cons_succ, revealCount_cons, Fin.sum_univ_two,
    add_mul, Finset.sum_add_distrib, sum_weighted_count]
  norm_num [revealWeight]
  ring

/-- Mixing over initial states is equivalent to initializing the posterior
with their state-one probability. The affine identity holds for all real `x`. -/
theorem expected_reveals_mix (n : ℕ) (x : ℝ) (a : Fin n → Bool) :
    (1 - x) * maskExpected n a 0 + x * maskExpected n a 1 = rewardSum n x a := by
  induction n generalizing x with
  | zero => simp [maskExpected, revealCount, rewardSum]
  | succ n ih =>
    simp only [maskExpected_succ, rewardSum]
    rw [← ih (x := Renewal.next x (a 0)) (a := fun i => a i.succ)]
    cases ha : a 0 <;>
      norm_num [stateWeight, revealWeight, Fin.sum_univ_two, Renewal.reward, Renewal.next] <;>
      ring

/-- Expected payload bits in the physical channel from each deterministic initial state. -/
theorem expected_reveals (n : ℕ) (a : Fin n → Bool) (s : Fin 2) :
    (∑ e, maskTrans n a e s * revealCount n e) =
      rewardSum n (if s = 1 then 1 else 0) a := by
  fin_cases s
  · simpa [maskExpected] using (expected_reveals_mix n 0 a)
  · simpa [maskExpected] using (expected_reveals_mix n 1 a)

/-- Increasing the initial posterior can increase the total disclosure by at
most half the increase in the posterior, uniformly in the word's length. -/
private theorem rewardSum_bounds (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ rewardSum n y a - rewardSum n x a ∧
      rewardSum n y a - rewardSum n x a ≤ (y - x) / 2 := by
  induction n generalizing x y with
  | zero =>
    simp only [rewardSum, sub_self, le_refl, true_and]
    linarith
  | succ n ih =>
    cases ha : a 0 with
    | false =>
      have ht := ih (a := fun i => a i.succ) (x := x / 2) (y := y / 2) (by linarith)
      simp [rewardSum, ha, Renewal.reward, Renewal.next]
      constructor <;> linarith [ht.1, ht.2]
    | true =>
      simp only [rewardSum, ha, Renewal.reward, Renewal.next, ↓reduceIte, sub_self,
        le_refl, true_and]
      linarith

theorem rewardSum_mono (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    rewardSum n x a ≤ rewardSum n y a :=
  sub_nonneg.mp (rewardSum_bounds n a hxy).1

theorem rewardSum_sub_le (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    rewardSum n y a - rewardSum n x a ≤ (y - x) / 2 :=
  (rewardSum_bounds n a hxy).2

end InfoTheory.Solutions.FSC
