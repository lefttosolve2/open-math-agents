import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Confirmation
import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.DataDrift

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

noncomputable section

namespace Scheme

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ}

private theorem nextMean_potential {m : Fin M} {s : State M}
    (hs : G.IsValid m s) (hd : G.protocol.done s ≠ true) :
    1 + G.protocol.nextMean G.W (columnLaw (Fin M) G.P) m s (G.potential m) ≤
      G.potential m s := by
  have ha : s.accepted = none := by
    cases h : s.accepted <;> simp_all [protocol]
  cases hp : pick s.score with
  | none =>
    simpa [ColumnMachine.nextMean, protocol, ha, hp] using G.data_potential_step hs ha hp
  | some j =>
    simpa [ColumnMachine.nextMean, protocol, ha, hp] using G.confirm_potential_step hs ha hp

private theorem meanCost_bound (hM : 2 ≤ M) (m : Fin M) (n : ℕ) :
    G.protocol.meanCost G.W (columnLaw (Fin M) G.P) m n (initial M) ≤
      log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p) := by
  apply le_trans _ (G.initial_potential_le hM m)
  apply G.protocol.meanCost_le_potential G.W (columnLaw (Fin M) G.P) m
    (G.potential m) (G.IsValid m)
  · exact fun _ hs => G.potential_nonneg hs
  · exact fun _ hs _ _ c y _ hy => G.valid_step hs (some c) y hy
  · exact fun _ hs _ _ y hy => G.valid_step hs none y hy
  · exact fun _ hs hd => G.nextMean_potential hs hd
  · exact G.valid_initial hM m

private theorem scheme_achieves (hM : 2 ≤ M) :
    ∃ (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
      (stop : ∀ t : ℕ, (Fin t → β) → Bool)
      (dec : ∀ t : ℕ, (Fin t → β) → Fin M),
      InfoTheory.Problems.ZeroErrorFeedbackVariableLength.IsZeroErrorVLFCode G.W M enc stop dec ∧
      InfoTheory.Problems.ZeroErrorFeedbackVariableLength.expectedStopTime G.W M enc stop ≤
        log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p) := by
  classical
  have hM' : 0 < M := by omega
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM'
  let K := log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p)
  let A : ColumnMachine α β (State M) (Fin M) (Fin M → α) := G.protocol
  obtain ⟨c, hc⟩ := A.exists_fixed_of_meanCost G.W (columnLaw (Fin M) G.P) (initial M) K
    (fun n => by
      calc
        _ ≤ (1 / (M : ℝ)) * ∑ _ : Fin M, K :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun m _ => G.meanCost_bound hM m n))
            (by positivity)
        _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            div_mul_cancel₀ _ hMreal.ne', one_mul])
  let read : ℕ × State M → Fin M := fun z => z.2.accepted.getD ⟨0, hM'⟩
  let I : Fin M → ℕ × State M → Prop := fun m z => G.IsValid m z.2
  apply Machine.achieves G.W (A.fixed c) (0, initial M) read I
  · exact G.valid_initial hM
  · rintro m ⟨i, s⟩ y hs hy
    change G.IsValid m ((A.fixed c).step (i, s) y).2
    by_cases hu : A.useColumn s = true
    · simpa [ColumnMachine.fixed, hu] using G.valid_step hs (some (c i)) y
        (by simpa [ColumnMachine.fixed, hu] using hy)
    · simpa [ColumnMachine.fixed, hu] using G.valid_step hs none y
        (by simpa [ColumnMachine.fixed, hu] using hy)
  · intro m z hz hd
    cases ha : z.2.accepted with
    | none => simp [A, protocol, ColumnMachine.fixed, ha] at hd
    | some j =>
      simpa [read, ha] using hz.2.2.2 j ha
  · exact hM'
  · exact hc

end Scheme

/-- A capacity-achieving likelihood protocol on every finite disprover DMC,
with a channel-dependent constant additive expected-length bound. -/
theorem proof : InfoTheory.Problems.ZeroErrorFeedbackVariableLength.Statement := by
  intro kX kY _ _ W hC hdisprover
  obtain ⟨xPlus, xZero, mark, hp, hzero⟩ := hdisprover
  let : Nonempty (Fin kX) := ⟨xPlus⟩
  obtain ⟨P, hP⟩ := exists_capacity_achieving W
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < P.pmf x := by
    by_contra! h
    have hzero' : ∀ x, P.pmf x = 0 := fun x => le_antisymm (h x) (P.nonneg x)
    have hsum := P.sum_one
    simp [hzero'] at hsum
  obtain ⟨B, hB, hinc⟩ := exists_logIncrement_bound W P
  let G : Scheme (Fin kX) (Fin kY) :=
    ⟨W, P, xPlus, xZero, mark, x₀, hp, hzero, hx₀, hC, hP, B, hB, hinc⟩
  refine ⟨B / W.capacity + 4 / W.trans xPlus mark, ?_⟩
  intro M hM
  exact G.scheme_achieves hM

end

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
