import OMAStatements.S_mo_288863

open scoped BigOperators
open Filter

namespace OMA.S_mo_288863

private noncomputable def copyKernel {A : Type} (x y : A) : ℝ := by
  classical
  exact if x = y then 1 else 0

private theorem copyOutput {A : Type} [Fintype A] (y : A) :
    outputMass (fun _ : A => uniformMass A) copyKernel y = uniformMass A := by
  classical
  simp [outputMass, copyKernel, mul_ite]

private theorem copyInfo (A : Type) [Fintype A] [Nonempty A] :
    mutualInfo (fun _ : A => uniformMass A) copyKernel = Real.log (Fintype.card A) := by
  classical
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have hterm (x y : A) :
      uniformMass A * copyKernel x y *
          Real.log (copyKernel x y /
            outputMass (fun _ : A => uniformMass A) copyKernel y) =
        if x = y then uniformMass A * Real.log (Fintype.card A) else 0 := by
    rw [copyOutput]
    by_cases h : x = y <;> simp [h, copyKernel, uniformMass]
  calc
    _ = ∑ _ : A, uniformMass A * Real.log (Fintype.card A) := by
      unfold mutualInfo
      simp only [hterm]
      simp
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformMass]
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

private theorem cardWord (n : ℕ) : Fintype.card (Word Bool n) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Word Bool n × Bool) = 2 ^ (n + 1)
    rw [Fintype.card_prod, ih, pow_succ]
    rfl

private instance wordNonempty (n : ℕ) : Nonempty (Word Bool n) := by
  induction n with
  | zero => exact ⟨()⟩
  | succ n ih =>
    obtain ⟨x⟩ := ih
    exact ⟨(x, false)⟩

private noncomputable def copySystem : TestChannel Bool where
  kernel _ := copyKernel
  nonnegative := by
    classical
    intro n x y
    by_cases h : x = y <;> simp [copyKernel, h]
  normalized := by
    classical
    intro n x
    simp [copyKernel]
  causal := by
    classical
    intro n x b y
    change (∑ a : Bool, @copyKernel (Word Bool n × Bool) (x, b) (y, a)) =
      copyKernel x y
    by_cases h : x = y
    · subst y
      cases b <;> simp [copyKernel, Prod.mk.injEq]
    · simp [copyKernel, Prod.mk.injEq, h]
  decode _ y := bit y.2

private theorem copyDistortion (n : ℕ) : copySystem.distortion n = 0 := by
  classical
  unfold TestChannel.distortion
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  change uniformMass (Word Bool (n + 1)) * copyKernel x y *
    (bit x.2 - bit y.2) ^ 2 = 0
  by_cases h : x = y
  · subst y
    simp
  · simp [copyKernel, h]

private theorem copyRate (n : ℕ) : copySystem.normalizedInfo n = Real.log 2 := by
  change mutualInfo (fun _ : Word Bool (n + 1) => uniformMass (Word Bool (n + 1)))
    copyKernel / (n + 1 : ℝ) = Real.log 2
  rw [copyInfo, cardWord, Nat.cast_pow, Real.log_pow]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem comparisonRate : rateDistortion (1 / 16) ≤ (Real.log 2 : EReal) := by
  change sInf _ ≤ _
  apply sInf_le
  refine ⟨Bool, inferInstance, copySystem, Real.log 2, rfl, ?_, ?_⟩
  · intro n
    rw [copyDistortion]
    norm_num
  · have h : copySystem.normalizedInfo = fun _ => Real.log 2 := funext copyRate
    rw [h]
    exact tendsto_const_nhds

private noncomputable def uniformInput (_ : Input) : ℝ := 1 / 16

private theorem erasureOutputNone : outputMass uniformInput erasureKernel none = 1 / 2 := by
  norm_num [outputMass, uniformInput, erasureKernel, Finset.sum_const, nsmul_eq_mul]

private theorem erasureOutputSome (x : Input) :
    outputMass uniformInput erasureKernel (some x) = 1 / 32 := by
  classical
  have h (a : Input) : uniformInput a * erasureKernel a (some x) =
      if a = x then (1 / 32 : ℝ) else 0 := by
    by_cases ha : a = x
    · subst a
      norm_num [uniformInput, erasureKernel]
    · have hx : x ≠ a := Ne.symm ha
      simp [uniformInput, erasureKernel, ha, hx]
  simp [outputMass, h]

private theorem erasureInfo : mutualInfo uniformInput erasureKernel = 2 * Real.log 2 := by
  classical
  have h (x y : Input) :
      uniformInput x * erasureKernel x (some y) *
          Real.log (erasureKernel x (some y) / outputMass uniformInput erasureKernel (some y)) =
        if y = x then (1 / 32 : ℝ) * Real.log 16 else 0 := by
    by_cases hy : y = x
    · subst y
      norm_num [uniformInput, erasureKernel, erasureOutputSome]
    · simp [uniformInput, erasureKernel, hy]
  have hnone (x : Input) :
      uniformInput x * erasureKernel x none *
        Real.log (erasureKernel x none / outputMass uniformInput erasureKernel none) = 0 := by
    norm_num [uniformInput, erasureKernel, erasureOutputNone]
  calc
    mutualInfo uniformInput erasureKernel = ∑ _ : Input, (1 / 32 : ℝ) * Real.log 16 := by
      unfold mutualInfo
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_option]
      simp [h, hnone]
    _ = 2 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num [Finset.sum_const, nsmul_eq_mul]
      ring

private theorem channelCapacity : (Real.log 2 : EReal) < capacity := by
  have hcap : ((2 * Real.log 2 : ℝ) : EReal) ≤ capacity := by
    unfold capacity
    apply le_sSup
    refine ⟨uniformInput, ?_, ?_, ?_⟩
    · intro x
      norm_num [uniformInput]
    · norm_num [uniformInput, Finset.sum_const, nsmul_eq_mul]
    · rw [erasureInfo]
  apply lt_of_lt_of_le _ hcap
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact_mod_cast (show Real.log 2 < 2 * Real.log 2 by linarith)

private theorem fairLower (n : ℕ) (f : Word Bool n → ℝ) (r : ℝ)
    (h : ∀ x, r ≤ f x) : r ≤ fairAverage n f := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    change r ≤ (fairAverage n (fun x => f (x, false)) +
      fairAverage n (fun x => f (x, true))) / 2
    have hfalse := ih (fun x => f (x, false)) (fun x => h (x, false))
    have htrue := ih (fun x => f (x, true)) (fun x => h (x, true))
    linarith

private theorem fourLossesLower (a b c : ℝ) : (1 / 8 : ℝ) ≤ fourLosses a b c := by
  unfold fourLosses
  nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (0 - b), sq_nonneg (1 - c)]

theorem answer :
    rateDistortion (1 / 16) ≤ (Real.log 2 : EReal) ∧
    (Real.log 2 : EReal) < capacity ∧
    ∀ (e : Encoder) (d : Decoder) (n : ℕ), (1 / 8 : ℝ) ≤ feedbackDistortion e d n := by
  refine ⟨comparisonRate, channelCapacity, ?_⟩
  intro e d n
  unfold feedbackDistortion
  exact fairLower n _ _ fun _ => fairLower n _ _ fun _ => fourLossesLower _ _ _

end OMA.S_mo_288863

theorem OMA.solution : type_of% @OMA.S_mo_288863.main :=
  OMA.S_mo_288863.answer
