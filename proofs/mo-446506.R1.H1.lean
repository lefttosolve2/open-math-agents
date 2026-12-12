import OMAReductions.R_mo_446506_R1

/-!
# Kernel-checked coverage of the first 2^20 indices for MathOverflow 446506
Credit: @Topgrace

A bit at position i represents the attainable index i. Start with bit 0,
then take unions over shifts by each possible summand. The first layer
for j(j+1) is shared across all three sums. Reading a set bit backwards
recovers witnesses without any appeal to external arithmetic.
-/

namespace QuarticCover446506

open OMA.R_mo_446506_R1

private def layer (f : ℕ → ℕ) (seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => layer f seed n ||| (seed <<< f n)

private theorem witness {f : ℕ → ℕ} {seed count i : ℕ}
    (h : (layer f seed count).testBit i = true) :
    ∃ j r : ℕ, i = r + f j ∧ seed.testBit r = true := by
  induction count with
  | zero => simp [layer] at h
  | succ n ih =>
    rw [layer, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · exact ih h
    · obtain ⟨hle, hbit⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨n, i - f n, (Nat.sub_add_cancel (of_decide_eq_true hle)).symm, hbit⟩

private def pronic (j : ℕ) := j * (j+1)
private def plus (k : ℕ) := k * (4*k+1)
private def minus (k : ℕ) := (k+1) * (4*k+3)
private def oddTerm (t : ℕ) := plus (pronic t / 2)

private def base := layer pronic 1 1024

private def oddMask := layer oddTerm (layer (fun k => k^2) base 1024) 32

private def evenMask :=
  layer (fun t => t^4) (layer plus base 512 ||| layer minus base 512) 32

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem full :
    (oddMask ||| evenMask) &&& (2^1048576-1) = 2^1048576-1 := by
  decide +kernel

private theorem first {r : ℕ} (h : base.testBit r = true) :
    ∃ j, r = pronic j := by
  obtain ⟨j, i, e, hi⟩ := witness (f := pronic) (seed := 1) (count := 1024) h
  change (2^1 - 1 : ℕ).testBit i = true at hi
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
  exact ⟨j, by omega⟩

theorem initial : OMA.R_mo_446506_R1.H1 := by
  intro a ha
  have h := congrArg (fun n : ℕ => n.testBit a) full
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true ha,
    Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · unfold oddMask at h
    obtain ⟨t, r, rfl, hr⟩ := witness h
    obtain ⟨k, s, rfl, hs⟩ := witness hr
    obtain ⟨j, rfl⟩ := first hs
    exact ⟨j, k, t, Or.inl rfl⟩
  · unfold evenMask at h
    obtain ⟨t, r, rfl, hr⟩ := witness h
    rw [Nat.testBit_or, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · obtain ⟨k, s, rfl, hs⟩ := witness hr
      obtain ⟨j, rfl⟩ := first hs
      exact ⟨j, k, t, Or.inr (Or.inl rfl)⟩
    · obtain ⟨k, s, rfl, hs⟩ := witness hr
      obtain ⟨j, rfl⟩ := first hs
      exact ⟨j, k, t, Or.inr (Or.inr rfl)⟩

/-- Unconditional initial range of the original problem. -/
theorem initial_segment (a : ℕ) (ha : a < 1048576) :
    ∃ x y z : ℕ, 16*a+5 = x^2+y^2+z^4 :=
  (equivalence a).mpr (initial a ha)

end QuarticCover446506

theorem OMA.solution : OMA.R_mo_446506_R1.H1 := QuarticCover446506.initial
