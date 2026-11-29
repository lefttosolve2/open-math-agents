import OMAStatements.S_oeis_a366412

namespace OMA.S_oeis_a366412

-- For a solution at k = 6, set t = b * 14^6 - 13 * c.
-- The cancellation equation gives (13 * a + b) * t = b^2 * 14^6.
-- The lower bound on a makes t small enough for a bounded check.
private theorem checked :
    ∀ (b : Fin 14) (t : Fin 183),
      let a := ((b.val * b.val * 7529536) / t.val - b.val) / 13
      let c := (b.val * 7529536 - t.val) / 13
      let a' := a / 14
      let c' := c % 537824
      IsSol 14 6 a b.val c →
        a = b.val * 579195 ∧ c = b.val * 579195 ∨
        IsSol 14 5 a' b.val c' ∧ a = a' * 14 + b.val ∧ c = b.val * 537824 + c' := by
  unfold IsSol
  decide +kernel

private theorem noNewSix : ¬ HasNew 14 6 := by
  rintro ⟨a, b, c, hs, hn, he⟩
  rcases hs with ⟨ha, ha', hb, hc, h⟩
  change 537824 ≤ a at ha
  change (a * 14 + b) * c = a * (b * 7529536 + c) at h
  have hcancel : (13 * a + b) * c = a * (b * 7529536) := by nlinarith only [h]
  have hpos : 0 < 13 * a + b := by omega
  have hbpos : 0 < b := by
    by_contra! hz
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by
      simpa [hb0, Nat.mul_eq_zero, show a ≠ 0 by omega] using hcancel
    exact hn.2.2.1 ⟨hb0, hc0⟩
  have hle : 13 * c ≤ b * 7529536 := by
    by_contra! hlt
    have hm := Nat.mul_lt_mul_of_pos_left hlt (show 0 < a by omega)
    nlinarith only [hm, hcancel, Nat.zero_le (b * c)]
  let t := b * 7529536 - 13 * c
  have ht : 13 * c + t = b * 7529536 := Nat.add_sub_of_le hle
  have hf : (13 * a + b) * t = b * b * 7529536 := by
    calc
      (13 * a + b) * t = (13 * a + b) * (13 * c + t) - 13 * ((13 * a + b) * c) := by
        rw [Nat.mul_add, ← Nat.mul_left_comm 13]
        omega
      _ = b * b * 7529536 := by rw [ht, hcancel]; ring_nf; omega
  have htpos : 0 < t := by
    by_contra! hz
    have ht0 : t = 0 := by omega
    have hp : b * b * 7529536 ≠ 0 := by positivity
    exact hp (by simpa [ht0] using hf.symm)
  have htlt : t < 183 := by
    by_contra! hz
    have hl := Nat.mul_le_mul (show 13 * 537824 ≤ 13 * a + b by omega) hz
    have hu := Nat.mul_le_mul_right 7529536 (Nat.mul_le_mul (show b ≤ 13 by omega) (show b ≤ 13 by omega))
    omega
  have hdiv : (b * b * 7529536) / t = 13 * a + b := by
    rw [← hf, Nat.mul_div_cancel _ htpos]
  have haeq : ((b * b * 7529536) / t - b) / 13 = a := by omega
  have hceq : (b * 7529536 - t) / 13 = c := by omega
  have hh := checked ⟨b, hb⟩ ⟨t, htlt⟩
  dsimp only at hh
  rw [haeq, hceq] at hh
  rcases hh ⟨ha, ha', hb, hc, h⟩ with heq | ⟨hs', h₁, h₂⟩
  · apply hn.2.2.2
    have hr : repunit 14 6 = 579195 := by decide
    simpa [AllDigitsEqual, hr] using heq
  · exact he ⟨a / 14, c % 537824, by decide, hs', h₁, h₂⟩

private theorem newSeven : HasNew 14 7 := by
  refine ⟨7665284, 11, 89196032, ?_, ?_, ?_⟩
  · unfold IsSol
    decide
  · unfold IsNontrivial AllDigitsEqual
    decide
  · rintro ⟨a', c', _, _, ha, _⟩
    omega

end OMA.S_oeis_a366412

open OMA.S_oeis_a366412 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a366412.main) := by
  intro h
  exact h 14 (by decide) (by decide) 6 (by decide) noNewSix newSeven
