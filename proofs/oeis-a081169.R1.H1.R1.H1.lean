import OMAReductions.R_oeis_a081169_R1_H1_R1

open OMA.S_oeis_a081169

-- The pair (c, r) represents the value c * q + r, with q fixed.
private def advance (c r : ℕ) : ℕ × ℕ :=
  if r % 2 = 0 then (c / 2, r / 2) else (3 * c, 3 * r - 1)

private theorem tmap_affine (c r q : ℕ) (hc : c % 2 = 0) :
    tmap (c * q + r) = (advance c r).1 * q + (advance c r).2 := by
  have hParity : (c * q + r) % 2 = r % 2 := by
    rw [Nat.add_mod, Nat.mul_mod c q, hc]
    simp
  rw [tmap, hParity]
  by_cases hr : r % 2 = 0
  · simp only [advance, if_pos hr]
    have hc' : c = 2 * (c / 2) := by omega
    have hr' : r = 2 * (r / 2) := by omega
    have hDouble : c * q + r = 2 * (c / 2 * q + r / 2) := by
      calc
        c * q + r = (2 * (c / 2)) * q + 2 * (r / 2) :=
          congrArg₂ (· + ·) (congrArg (· * q) hc') hr'
        _ = 2 * (c / 2 * q + r / 2) := by ring
    omega
  · simp only [advance, if_neg hr]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_sub_assoc (by omega : 1 ≤ 3 * r)]

-- Each step is independent of the quotient once the coefficient is even.
private def trace : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, state => some state
  | k + 1, (c, r) => if c % 2 = 0 then trace k (advance c r) else none

private theorem trace_sound (k : ℕ) (state result : ℕ × ℕ) (q : ℕ)
    (h : trace k state = some result) :
    (tmap^[k]) (state.1 * q + state.2) = result.1 * q + result.2 := by
  induction k generalizing state with
  | zero =>
      have hState : state = result := Option.some.inj h
      subst result
      rfl
  | succ k ih =>
      obtain ⟨c, r⟩ := state
      by_cases hc : c % 2 = 0
      · simp only [trace, if_pos hc] at h
        rw [Function.iterate_succ_apply, tmap_affine c r q hc]
        exact ih (advance c r) h
      · simp [trace, hc] at h

private def residues : List ℕ :=
  [25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065,
   2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333,
   3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641,
   4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433,
   6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961]

private def test (r : ℕ) (k : Fin 22) : Bool :=
  match trace k.val (8192, r) with
  | none => false
  | some (c, s) => decide (c ≤ 8192 ∧ s < r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ r ∈ residues, ∃ k : Fin 22, test r k = true := by
  have h : residues.all (fun r => decide (∃ k : Fin 22, test r k = true)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h) r hr)

theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1.H1 := by
  intro y _ _ _ hr
  change y % 8192 ∈ residues at hr
  obtain ⟨k, hk⟩ := checked (y % 8192) hr
  cases hTrace : trace k.val (8192, y % 8192) with
  | none => simp [test, hTrace] at hk
  | some result =>
      obtain ⟨c, s⟩ := result
      have hDescent : c ≤ 8192 ∧ s < y % 8192 := by
        simpa [test, hTrace] using hk
      have hIter := trace_sound k.val (8192, y % 8192) (c, s) (y / 8192) hTrace
      have hStart : 8192 * (y / 8192) + y % 8192 = y := by omega
      change (tmap^[k.val]) (8192 * (y / 8192) + y % 8192) = c * (y / 8192) + s at hIter
      have hCoeff := Nat.mul_le_mul_right (y / 8192) hDescent.1
      refine ⟨k.val, ?_⟩
      rw [← hStart, hIter]
      exact Nat.add_lt_add_of_le_of_lt hCoeff hDescent.2
