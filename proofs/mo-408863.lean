import OMAStatements.S_mo_408863
import Mathlib

set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_408863.main := by
  have hfinite : ∀ (t u w : ZMod 16),
      let q := u ^ 2 - t * w
      let d := q ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)
      (q.val % 2 = 1 → d.val % 4 = 1) ∧
      (q.val % 2 = 0 → d.val = 0 ∨ d.val = 4) ∧
      d.val ≠ 8 ∧ d.val ≠ 12 := by
    decide
  intro t u w
  let q : ℤ := u ^ 2 - t * w
  let d : ℤ := OMA.S_mo_408863.D t u w
  let q16 : ZMod 16 := (u : ZMod 16) ^ 2 - (t : ZMod 16) * (w : ZMod 16)
  let d16 : ZMod 16 := q16 ^ 2 - 4 * (u : ZMod 16) ^ 2 * ((u : ZMod 16) - (t : ZMod 16)) * ((u : ZMod 16) - (w : ZMod 16))
  have hq : (q : ZMod 16) = q16 := by
    dsimp [q, q16]
    push_cast
    ring
  have hd : (d : ZMod 16) = d16 := by
    dsimp [d, d16, q16, OMA.S_mo_408863.D]
    push_cast
    ring
  have hqval : (q16.val : ℤ) = q % 16 := by
    rw [← hq]
    exact ZMod.val_intCast q
  have hdval : (d16.val : ℤ) = d % 16 := by
    rw [← hd]
    exact ZMod.val_intCast d
  have hq2 : q % 2 = (q16.val : ℤ) % 2 := by
    rw [hqval]
    omega
  have hd4 : d % 4 = (d16.val : ℤ) % 4 := by
    rw [hdval]
    omega
  have hf := hfinite (t : ZMod 16) (u : ZMod 16) (w : ZMod 16)
  change (q16.val % 2 = 1 → d16.val % 4 = 1) ∧
    (q16.val % 2 = 0 → d16.val = 0 ∨ d16.val = 4) ∧
    d16.val ≠ 8 ∧ d16.val ≠ 12 at hf
  rcases hf with ⟨hodd, heven, h8, h12⟩
  change (q % 2 = 1 → d % 4 = 1) ∧
    (q % 2 = 0 → d % 16 = 0 ∨ d % 16 = 4) ∧
    d % 16 ≠ 8 ∧ d % 16 ≠ 12
  constructor
  · intro h
    have h' : q16.val % 2 = 1 := by omega
    have := hodd h'
    omega
  constructor
  · intro h
    have h' : q16.val % 2 = 0 := by omega
    rcases heven h' with h0 | h4
    · left; omega
    · right; omega
  constructor
  · intro h
    apply h8
    omega
  · intro h
    apply h12
    omega
