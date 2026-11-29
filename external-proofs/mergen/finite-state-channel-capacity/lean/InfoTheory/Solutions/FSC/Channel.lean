import InfoTheory.Problems.FiniteStateChannelCapacity

/-! The rational two-state reset/erasure channel of Leonard MacEachern.
The channel discloses its control bit and discloses or erases its payload bit.
Its state transition and the reveal coin given the new state are factored so
that the erasure-mask law depends only on the controls. -/

open scoped BigOperators
open InfoTheory.Problems.FiniteStateChannelCapacity

namespace InfoTheory.Solutions.FSC

/-- The four input letters in the order `00`, `01`, `10`, `11`. -/
def input : Bool → Bool → Fin 4
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

def control (x : Fin 4) : Bool := decide (2 ≤ x.val)

def payload (x : Fin 4) : Bool := decide (x.val % 2 = 1)

@[simp] theorem control_input (a d : Bool) : control (input a d) = a := by
  cases a <;> cases d <;> rfl

@[simp] theorem payload_input (a d : Bool) : payload (input a d) = d := by
  cases a <;> cases d <;> rfl

@[simp] theorem input_control_payload (x : Fin 4) : input (control x) (payload x) = x := by
  fin_cases x <;> rfl

def inputEquiv : (Bool × Bool) ≃ Fin 4 where
  toFun ad := input ad.1 ad.2
  invFun x := (control x, payload x)
  left_inv := by intro ⟨a, d⟩; simp
  right_inv := input_control_payload

/-- For each control, the three output letters are erasure, zero, one. -/
def output : Bool → Option Bool → Fin 6
  | false, none => 0
  | false, some false => 1
  | false, some true => 2
  | true, none => 3
  | true, some false => 4
  | true, some true => 5

def outputControl (y : Fin 6) : Bool := decide (3 ≤ y.val)

def outputPayload (y : Fin 6) : Option Bool :=
  if y.val % 3 = 0 then none else some (decide (y.val % 3 = 2))

def outputMask (y : Fin 6) : Bool := (outputPayload y).isSome

@[simp] theorem outputControl_output (a : Bool) (z : Option Bool) : outputControl (output a z) = a := by
  cases z with
  | none => cases a <;> rfl
  | some d => cases a <;> cases d <;> rfl

@[simp] theorem outputPayload_output (a : Bool) (z : Option Bool) : outputPayload (output a z) = z := by
  cases z with
  | none => cases a <;> rfl
  | some d => cases a <;> cases d <;> rfl

@[simp] theorem outputMask_output (a : Bool) (z : Option Bool) : outputMask (output a z) = z.isSome := by
  simp [outputMask]

@[simp] theorem output_control_payload (y : Fin 6) : output (outputControl y) (outputPayload y) = y := by
  fin_cases y <;> rfl

def outputEquiv : (Bool × Option Bool) ≃ Fin 6 where
  toFun az := output az.1 az.2
  invFun y := (outputControl y, outputPayload y)
  left_inv := by intro ⟨a, z⟩; simp
  right_inv := output_control_payload

/-- `e = true` reveals the payload. -/
def maskSymbol (a d e : Bool) : Fin 6 := output a (if e then some d else none)

@[simp] theorem outputMask_maskSymbol (a d e : Bool) : outputMask (maskSymbol a d e) = e := by
  cases e <;> simp [maskSymbol]

@[simp] theorem outputControl_maskSymbol (a d e : Bool) : outputControl (maskSymbol a d e) = a := by
  simp [maskSymbol]

@[simp] theorem outputPayload_maskSymbol (a d e : Bool) :
    outputPayload (maskSymbol a d e) = (if e then some d else none) := by
  simp [maskSymbol]

theorem maskSymbol_injective (a d : Bool) : Function.Injective (maskSymbol a d) := by
  intro e f h
  simpa using congrArg outputMask h

/-- Transition mass of the next physical state `t` from `s`, given control `a`. -/
noncomputable def stateWeight (a : Bool) (s t : Fin 2) : ℝ :=
  if a then (if t = 1 then 1 else 0)
  else if s = 1 then 1 / 2 else if t = 0 then 1 else 0

/-- Conditional mass of a reveal flag `e` given the new physical state `t`. -/
noncomputable def revealWeight (t : Fin 2) (e : Bool) : ℝ :=
  if t = 1 then (if e then 1 else 0) else 1 / 2

theorem stateWeight_nonneg (a : Bool) (s t : Fin 2) : 0 ≤ stateWeight a s t := by
  cases a <;> fin_cases s <;> fin_cases t <;> norm_num [stateWeight]

theorem revealWeight_nonneg (t : Fin 2) (e : Bool) : 0 ≤ revealWeight t e := by
  fin_cases t <;> cases e <;> norm_num [revealWeight]

@[simp] theorem stateWeight_sum (a : Bool) (s : Fin 2) : ∑ t, stateWeight a s t = 1 := by
  cases a <;> fin_cases s <;> norm_num [Fin.sum_univ_two, stateWeight]

@[simp] theorem revealWeight_sum (t : Fin 2) : ∑ e, revealWeight t e = 1 := by
  fin_cases t <;> norm_num [Fintype.sum_bool, revealWeight]

/-- Conditional distribution of the output symbol given both input bits and the new state. -/
noncomputable def emissionWeight (a d : Bool) (t : Fin 2) (y : Fin 6) : ℝ :=
  ∑ e : Bool, if maskSymbol a d e = y then revealWeight t e else 0

theorem emissionWeight_nonneg (a d : Bool) (t : Fin 2) (y : Fin 6) : 0 ≤ emissionWeight a d t y := by
  exact Finset.sum_nonneg fun e _ => by split <;> first | exact revealWeight_nonneg t e | exact le_rfl

@[simp] theorem emissionWeight_sum (a d : Bool) (t : Fin 2) : ∑ y, emissionWeight a d t y = 1 := by
  unfold emissionWeight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, revealWeight_sum]

@[simp] theorem emissionWeight_maskSymbol (a d e : Bool) (t : Fin 2) :
    emissionWeight a d t (maskSymbol a d e) = revealWeight t e := by
  simp [emissionWeight, (maskSymbol_injective a d).eq_iff]

theorem emissionWeight_as_mask (a d : Bool) (t : Fin 2) (y : Fin 6) :
    emissionWeight a d t y = if maskSymbol a d (outputMask y) = y then revealWeight t (outputMask y) else 0 := by
  split
  · rename_i h
    conv_lhs => rw [← h]
    exact emissionWeight_maskSymbol a d (outputMask y) t
  · rename_i h
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    intro he
    have hmask : e = outputMask y := by simpa using congrArg outputMask he
    exact h (hmask ▸ he)

/-- The explicit catalogue channel, with input/output/state alphabets of size 4/6/2. -/
noncomputable def channel : FiniteStateChannel 4 6 2 where
  step x s := {
    pmf := fun yt => stateWeight (control x) s yt.2 * emissionWeight (control x) (payload x) yt.2 yt.1
    nonneg := fun yt => mul_nonneg (stateWeight_nonneg _ _ _) (emissionWeight_nonneg _ _ _ _)
    sum_one := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, emissionWeight_sum, mul_one]
      exact stateWeight_sum _ _ }

theorem step_as_mask (x : Fin 4) (s t : Fin 2) (y : Fin 6) :
    (channel.step x s).pmf (y, t) = if maskSymbol (control x) (payload x) (outputMask y) = y then
      stateWeight (control x) s t * revealWeight t (outputMask y) else 0 := by
  change _ * emissionWeight _ _ _ _ = _
  rw [emissionWeight_as_mask, mul_ite, mul_zero]

@[simp] theorem step_maskSymbol (a d e : Bool) (s t : Fin 2) :
    (channel.step (input a d) s).pmf (maskSymbol a d e, t) = stateWeight a s t * revealWeight t e := by
  simp [step_as_mask]

/-- The entries in the rational transition table on compatible output letters. -/
theorem step_table (a d e : Bool) (s t : Fin 2) :
    (channel.step (input a d) s).pmf (maskSymbol a d e, t) =
      if a then (if t = 1 ∧ e = true then 1 else 0)
      else if s = 0 then (if t = 0 then 1 / 2 else 0)
      else if t = 0 then 1 / 4 else if e then 1 / 2 else 0 := by
  rw [step_maskSymbol]
  cases a <;> cases e <;> fin_cases s <;> fin_cases t <;> norm_num [stateWeight, revealWeight]

@[simp] theorem step_stateMarginal (x : Fin 4) (s t : Fin 2) :
    (channel.step x s).snd.pmf t = stateWeight (control x) s t := by
  change ∑ y, stateWeight (control x) s t * emissionWeight _ _ t y = _
  rw [← Finset.mul_sum, emissionWeight_sum, mul_one]

@[simp] theorem stateReachProb_one (x : Fin 1 → Fin 4) (s t : Fin 2) :
    stateReachProb channel 1 x s t = stateWeight (control (x 0)) s t := by
  simp [stateReachProb, mul_ite]

theorem channel_indecomposable : IsIndecomposable channel := by
  refine ⟨1, by decide, ?_⟩
  intro x
  cases ha : control (x 0) with
  | false =>
    refine ⟨0, ?_⟩
    intro s
    fin_cases s <;> norm_num [ha, stateWeight]
  | true =>
    refine ⟨1, ?_⟩
    intro s
    simp [ha, stateWeight]

/-- Conditional probability of a complete reveal mask, given the controls and initial state. -/
noncomputable def maskTrans : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Fin 2 → ℝ
  | 0, _, _, _ => 1
  | n + 1, a, e, s =>
    ∑ t, stateWeight (a 0) s t * revealWeight t (e 0) * maskTrans n (fun i => a i.succ) (fun i => e i.succ) t

theorem maskTrans_nonneg (n : ℕ) (a e : Fin n → Bool) (s : Fin 2) : 0 ≤ maskTrans n a e s := by
  induction n generalizing s with
  | zero => simp [maskTrans]
  | succ n ih =>
    exact Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (stateWeight_nonneg _ _ _) (revealWeight_nonneg _ _)) (ih _ _ t)

/-- A compatible output has the probability of its reveal mask. Incompatible outputs have mass zero. -/
theorem blockTrans_as_mask (n : ℕ) (x : Fin n → Fin 4) (y : Fin n → Fin 6) (s : Fin 2) :
    blockTrans channel n x y s = if ∀ i, maskSymbol (control (x i)) (payload (x i)) (outputMask (y i)) = y i then
      maskTrans n (fun i => control (x i)) (fun i => outputMask (y i)) s else 0 := by
  classical
  induction n generalizing s with
  | zero => simp [blockTrans, maskTrans]
  | succ n ih =>
    simp only [Fin.forall_fin_succ]
    by_cases h : maskSymbol (control (x 0)) (payload (x 0)) (outputMask (y 0)) = y 0
    · by_cases ht : ∀ i : Fin n, maskSymbol (control (x i.succ)) (payload (x i.succ)) (outputMask (y i.succ)) = y i.succ
      · simp [blockTrans, step_as_mask, ih, maskTrans, h, ht]
      · simp [blockTrans, step_as_mask, ih, h, ht]
    · simp [blockTrans, step_as_mask, h]

/-- In particular, the payloads never enter the law of a specified mask. -/
theorem blockTrans_maskSymbol (n : ℕ) (a d e : Fin n → Bool) (s : Fin 2) :
    blockTrans channel n (fun i => input (a i) (d i)) (fun i => maskSymbol (a i) (d i) (e i)) s = maskTrans n a e s := by
  simp [blockTrans_as_mask]

end InfoTheory.Solutions.FSC
