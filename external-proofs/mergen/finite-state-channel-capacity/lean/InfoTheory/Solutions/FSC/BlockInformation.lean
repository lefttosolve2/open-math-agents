import InfoTheory.Solutions.FSC.DisclosureWords
import InfoTheory.Solutions.FSC.Entropy
import InfoTheory.Solutions.FSC.Reward

/-!
# Block mutual information of the reset/erasure channel

At fixed controls and reveal mask, the output specifies the payload on exactly the
revealed coordinates.  Summation on these fibres separates the information in
the controls from the entropy of the disclosed payload.  Taking all payloads
independently fair attains the cardinality bound on each fibre simultaneously.
-/

open scoped BigOperators
open InfoTheory.Problems.FiniteStateChannelCapacity

namespace InfoTheory.Solutions.FSC

variable {n : ℕ}

/-- The law of a block of controls after projecting out the payload bits. -/
noncomputable def inputControlLaw (P : ProbDist (Fin n → Fin 4)) : ProbDist (Bits n) :=
  P.map (fun x i => control (x i))

theorem inputControlLaw_pmf (P : ProbDist (Fin n → Fin 4)) (a : Bits n) :
    (inputControlLaw P).pmf a = ∑ d : Bits n, P.pmf (fun i => input (a i) (d i)) := by
  classical
  unfold inputControlLaw ProbDist.map
  dsimp only
  rw [sum_input_words]
  simp only [control_input]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

private theorem sum_fair_payload_mass (n : ℕ) (w : ℝ) :
    (∑ _d : Bits n, w / Fintype.card (Bits n)) = w := by
  classical
  have hc : (Fintype.card (Bits n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Attach an independent block of fair payload bits to the control distribution. -/
noncomputable def fairPayloadInput (A : ProbDist (Bits n)) : ProbDist (Fin n → Fin 4) where
  pmf x := A.pmf (fun i => control (x i)) / Fintype.card (Bits n)
  nonneg x := div_nonneg (A.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    classical
    rw [sum_input_words]
    simpa only [control_input, sum_fair_payload_mass] using A.sum_one

@[simp] theorem fairPayloadInput_pmf (A : ProbDist (Bits n)) (a d : Bits n) :
    (fairPayloadInput A).pmf (fun i => input (a i) (d i)) =
      A.pmf a / Fintype.card (Bits n) := by simp [fairPayloadInput]

@[simp] theorem inputControlLaw_fairPayloadInput (A : ProbDist (Bits n)) :
    inputControlLaw (fairPayloadInput A) = A := by
  classical
  have hpmf : (inputControlLaw (fairPayloadInput A)).pmf = A.pmf := by
    funext a
    rw [inputControlLaw_pmf]
    simp only [fairPayloadInput_pmf, sum_fair_payload_mass]
  have hext (P Q : ProbDist (Bits n)) (h : P.pmf = Q.pmf) : P = Q := by
    cases P with
    | mk p hp hs =>
      cases Q with
      | mk q hq ht =>
        change p = q at h
        subst q
        rfl
  exact hext _ _ hpmf

/-- Joint mass of a control block and a specified restriction of its payload. -/
private noncomputable def disclosedMass (P : ProbDist (Fin n → Fin 4))
    (a e : Bits n) (v : MaskValues e) : ℝ :=
  ∑ d : Bits n, if restrictWord e d = v then P.pmf (fun i => input (a i) (d i)) else 0

private theorem disclosedMass_nonneg (P : ProbDist (Fin n → Fin 4)) (a e : Bits n)
    (v : MaskValues e) : 0 ≤ disclosedMass P a e v :=
  Finset.sum_nonneg (fun d _ => by split_ifs <;> first | exact P.nonneg _ | exact le_rfl)

private theorem disclosedMass_sum (P : ProbDist (Fin n → Fin 4)) (a e : Bits n) :
    (∑ v : MaskValues e, disclosedMass P a e v) = (inputControlLaw P).pmf a := by
  classical
  unfold disclosedMass
  rw [Finset.sum_comm, inputControlLaw_pmf]
  simp

private theorem disclosedMass_fair (A : ProbDist (Bits n)) (a e : Bits n)
    (v : MaskValues e) :
    disclosedMass (fairPayloadInput A) a e v = A.pmf a / Fintype.card (MaskValues e) := by
  classical
  unfold disclosedMass
  simp_rw [fairPayloadInput_pmf]
  calc
    _ = ∑ d : Bits n, A.pmf a * (if restrictWord e d = v then
          (1 : ℝ) / Fintype.card (Bits n) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = _ := by rw [← Finset.mul_sum, sum_uniform_restrict]; ring

private theorem block_output_mass (P : ProbDist (Fin n → Fin 4)) (s : Fin 2)
    (a e : Bits n) (v : MaskValues e) :
    (∑ x, P.pmf x * blockTrans channel n x (encodeOutput a e v) s) =
      maskTrans n a e s * disclosedMass P a e v := by
  classical
  rw [sum_input_words]
  simp_rw [blockTrans_encode]
  rw [Finset.sum_eq_single a]
  · simp only
    unfold disclosedMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : restrictWord e d = v <;> simp [h, mul_comm]
  · intro b _ hba
    simp [hba]
  · simp

private theorem conditional_output_entropy (s : Fin 2) (a d : Bits n) :
    (∑ y, negPLogP (blockTrans channel n (fun i => input (a i) (d i)) y s)) =
      ∑ e, negPLogP (maskTrans n a e s) := by
  classical
  rw [sum_output_words]
  simp_rw [blockTrans_encode]
  rw [Finset.sum_eq_single a]
  · simp [apply_ite negPLogP, Bridge.negPLogP_zero]
  · intro b _ hba
    simp [Ne.symm hba, Bridge.negPLogP_zero]
  · simp

/-- Cancellation of the mask entropy.  Each inner entropy is that of the
unnormalized distribution of disclosed payloads at control block `a`. -/
private theorem blockMI_as_disclosed (P : ProbDist (Fin n → Fin 4)) (s : Fin 2) :
    fscBlockMI channel n s P =
      ∑ a : Bits n, ∑ e : Bits n, maskTrans n a e s *
        ∑ v : MaskValues e, negPLogP (disclosedMass P a e v) := by
  classical
  have hk (a e : Bits n) :
      (∑ v : MaskValues e, negPLogP (maskTrans n a e s * disclosedMass P a e v)) =
        maskTrans n a e s * (∑ v : MaskValues e, negPLogP (disclosedMass P a e v)) +
        (inputControlLaw P).pmf a * negPLogP (maskTrans n a e s) := by
    simp_rw [Bridge.negPLogP_mul (maskTrans_nonneg n a e s) (disclosedMass_nonneg P a e _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, disclosedMass_sum]
  unfold fscBlockMI
  dsimp only
  rw [sum_output_words, sum_input_words (fun x =>
      P.pmf x * ∑ y, negPLogP (blockTrans channel n x y s))]
  simp_rw [block_output_mass, conditional_output_entropy, hk, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← inputControlLaw_pmf]
  ring

private theorem log2_card_maskValues (e : Bits n) :
    log2 (Fintype.card (MaskValues e) : ℝ) = revealCount n e := by
  classical
  have hc : (Fintype.card {i : Fin n // e i = true} : ℝ) = revealCount n e := by
    rw [revealCount, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [card_maskValues, Nat.cast_pow, log2, Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  rw [mul_div_cancel_right₀ _ hlog]
  exact hc

private theorem sum_entropy_reward (A : ProbDist (Bits n)) (s : Fin 2) :
    (∑ a : Bits n, ∑ e : Bits n, maskTrans n a e s *
      (negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e) : ℝ))) =
      shannonEntropy A +
        ∑ a : Bits n, A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  have hs (a : Bits n) :
      (∑ e : Bits n, maskTrans n a e s *
        (negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e) : ℝ))) =
        negPLogP (A.pmf a) + A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
    calc
      _ = ∑ e : Bits n, (maskTrans n a e s * negPLogP (A.pmf a) +
          A.pmf a * (maskTrans n a e s * revealCount n e)) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [log2_card_maskValues]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          maskTrans_sum, one_mul, expected_reveals]
  simp_rw [hs, Finset.sum_add_distrib, shannonEntropy]

/-- Block information is bounded by control entropy plus expected payload reveals,
for every joint law of the controls and payloads and either physical initial state. -/
theorem fscBlockMI_le_entropy_reward (n : ℕ) (s : Fin 2) (P : ProbDist (Fin n → Fin 4)) :
    fscBlockMI channel n s P ≤ shannonEntropy (inputControlLaw P) +
      ∑ a : Bits n, (inputControlLaw P).pmf a *
        rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  rw [blockMI_as_disclosed, ← sum_entropy_reward]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (maskTrans_nonneg _ _ _ _)
  simpa only [disclosedMass_sum] using
    entropy_slice_le (disclosedMass P a e) (disclosedMass_nonneg P a e)

/-- For any control distribution, equiprobable independent payloads attain the
block bound for both physical initial states simultaneously. -/
theorem fscBlockMI_fairPayloadInput (n : ℕ) (s : Fin 2) (A : ProbDist (Bits n)) :
    fscBlockMI channel n s (fairPayloadInput A) = shannonEntropy A +
      ∑ a : Bits n, A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  rw [blockMI_as_disclosed, ← sum_entropy_reward]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e _
  rw [show (∑ v : MaskValues e, negPLogP (disclosedMass (fairPayloadInput A) a e v)) =
      negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e)) by
    simpa only [disclosedMass_fair] using
      entropy_slice_uniform (V := MaskValues e) (A.pmf a) (A.nonneg a)]

end InfoTheory.Solutions.FSC
