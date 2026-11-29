import InfoTheory.Solutions.FSC.Channel

/-! Finite words for the reset/erasure channel. An output word consists of its
control word, its reveal mask, and precisely the payload bits on that mask. -/

open scoped BigOperators
open InfoTheory.Problems.FiniteStateChannelCapacity

namespace InfoTheory.Solutions.FSC

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Payload assignments on the revealed positions of a fixed mask. -/
abbrev MaskValues {n : ℕ} (e : Bits n) := {i : Fin n // e i = true} → Bool

private abbrev HiddenValues {n : ℕ} (e : Bits n) := {i : Fin n // e i = false} → Bool

def restrictWord {n : ℕ} (e d : Bits n) : MaskValues e := fun i => d i.1

def inputWordEquiv (n : ℕ) : (Fin n → Fin 4) ≃ Bits n × Bits n where
  toFun x := (fun i => control (x i), fun i => payload (x i))
  invFun ad := fun i => input (ad.1 i) (ad.2 i)
  left_inv x := by funext i; simp
  right_inv := by intro ⟨a, d⟩; simp

theorem sum_input_words {n : ℕ} (f : (Fin n → Fin 4) → ℝ) :
    (∑ x, f x) = ∑ a : Bits n, ∑ d : Bits n, f (fun i => input (a i) (d i)) := by
  classical
  calc
    _ = ∑ p : Bits n × Bits n, f (fun i => input (p.1 i) (p.2 i)) :=
      (Fintype.sum_equiv (inputWordEquiv n).symm _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private def visibleAt {n : ℕ} (e : Bits n) (v : MaskValues e) (i : Fin n) : Option Bool :=
  if h : e i = true then some (v ⟨i, h⟩) else none

def encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) : Fin 6 :=
  output (a i) (visibleAt e v i)

@[simp] theorem outputControl_encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) :
    outputControl (encodeOutput a e v i) = a i := by simp [encodeOutput]

@[simp] theorem outputMask_encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) :
    outputMask (encodeOutput a e v i) = e i := by
  cases hi : e i <;> simp [encodeOutput, visibleAt, hi]

private theorem encodeOutput_bijective (n : ℕ) : Function.Bijective
    (fun w : Σ _ : Bits n, Σ e : Bits n, MaskValues e => encodeOutput w.1 w.2.1 w.2.2) := by
  constructor
  · intro ⟨a, e, v⟩ ⟨b, f, w⟩ h
    change encodeOutput a e v = encodeOutput b f w at h
    have hab : a = b := funext fun i => by
      simpa using congrArg outputControl (congrFun h i)
    subst b
    have hef : e = f := funext fun i => by
      simpa using congrArg outputMask (congrFun h i)
    subst f
    have hvw : v = w := funext fun i => by
      simpa [encodeOutput, visibleAt, i.property] using congrArg outputPayload (congrFun h i.1)
    subst w
    rfl
  · intro y
    refine ⟨⟨fun i => outputControl (y i), fun i => outputMask (y i),
      fun i => (outputPayload (y i.1)).getD false⟩, ?_⟩
    funext i
    refine Eq.trans ?_ (output_control_payload (y i))
    change output (outputControl (y i))
      (if _h : outputMask (y i) = true then some ((outputPayload (y i)).getD false) else none) = _
    congr 1
    cases hy : outputPayload (y i) <;> simp [outputMask, hy]

noncomputable def outputWordEquiv (n : ℕ) :
    (Fin n → Fin 6) ≃ (Σ _ : Bits n, Σ e : Bits n, MaskValues e) :=
  (Equiv.ofBijective _ (encodeOutput_bijective n)).symm

theorem sum_output_words {n : ℕ} (f : (Fin n → Fin 6) → ℝ) :
    (∑ y, f y) = ∑ a : Bits n, ∑ e : Bits n, ∑ v : MaskValues e, f (encodeOutput a e v) := by
  classical
  calc
    (∑ y, f y) =
        ∑ w : (Σ _ : Bits n, Σ e : Bits n, MaskValues e), f (encodeOutput w.1 w.2.1 w.2.2) :=
      (Fintype.sum_equiv (outputWordEquiv n).symm _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_sigma]

theorem blockTrans_encode {n : ℕ} (a' d a e : Bits n) (v : MaskValues e) (s : Fin 2) :
    blockTrans channel n (fun i => input (a' i) (d i)) (encodeOutput a e v) s =
      if a' = a then (if restrictWord e d = v then maskTrans n a e s else 0) else 0 := by
  classical
  have hm : (∀ i, maskSymbol (a' i) (d i) (e i) = encodeOutput a e v i) ↔
      a' = a ∧ restrictWord e d = v := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simpa using congrArg outputControl (h i)
      · simpa [encodeOutput, visibleAt, restrictWord, i.property] using congrArg outputPayload (h i.1)
    · rintro ⟨rfl, rfl⟩ i
      cases hi : e i <;> simp [maskSymbol, encodeOutput, visibleAt, restrictWord, hi]
  rw [blockTrans_as_mask]
  simp only [control_input, payload_input, outputMask_encodeOutput, hm]
  by_cases ha : a' = a <;> simp [ha]

theorem card_maskValues {n : ℕ} (e : Bits n) :
    Fintype.card (MaskValues e) = 2 ^ Fintype.card {i : Fin n // e i = true} := by
  simp [MaskValues]

private def splitPayload {n : ℕ} (e : Bits n) : Bits n ≃ MaskValues e × HiddenValues e where
  toFun d := (restrictWord e d, fun i => d i.1)
  invFun p i := if h : e i = true then p.1 ⟨i, h⟩ else p.2 ⟨i, by
    cases he : e i <;> simp_all⟩
  left_inv d := by
    funext i
    by_cases h : e i = true <;> simp [restrictWord, h]
  right_inv := by
    intro ⟨v, w⟩
    apply Prod.ext
    · funext i
      simp [restrictWord, i.property]
    · funext i
      simp [i.property]

/-- The restriction of independent fair bits to a fixed mask is uniform. -/
theorem sum_uniform_restrict {n : ℕ} (e : Bits n) (v : MaskValues e) :
    (∑ d : Bits n, if restrictWord e d = v then (1 : ℝ) / Fintype.card (Bits n) else 0) =
      1 / Fintype.card (MaskValues e) := by
  classical
  have hcard : Fintype.card (Bits n) = Fintype.card (MaskValues e) * Fintype.card (HiddenValues e) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr (splitPayload e)
  calc
    _ = ∑ p : MaskValues e × HiddenValues e, if p.1 = v then
        (1 : ℝ) / Fintype.card (Bits n) else 0 :=
      Fintype.sum_equiv (splitPayload e) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [hcard, Nat.cast_mul]
      have hv : (Fintype.card (MaskValues e) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hh : (Fintype.card (HiddenValues e) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp

end InfoTheory.Solutions.FSC

