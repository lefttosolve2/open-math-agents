import OMAReductions.R_oeis_a081169_R1_H3_R1

namespace A081169Descent

open OMA.S_oeis_a081169

/-- Evaluate one step on `a*t + c` only when its parity is independent of `t`. -/
private def affineStep (ac : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if ac.1 % 2 = 0 then
    if ac.2 % 2 = 0 then some (ac.1 / 2, ac.2 / 2) else some (3 * ac.1, 3 * ac.2 - 1)
  else none

private def trace : ℕ → (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, ac => some ac
  | k + 1, ac => (affineStep ac).bind (trace k)

private theorem affineStep_spec {ac next : ℕ × ℕ} (h : affineStep ac = some next) (t : ℕ) :
    tmap (ac.1 * t + ac.2) = next.1 * t + next.2 := by
  obtain ⟨a, c⟩ := ac
  simp only [affineStep] at h
  split at h
  next ha =>
    have hp : (a * t + c) % 2 = c % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    unfold tmap
    rw [hp]
    split at h
    next hc =>
      obtain rfl : (a / 2, c / 2) = next := Option.some.inj h
      rw [if_pos hc]
      change (a * t + c) / 2 = (a / 2) * t + c / 2
      have haa : a = 2 * (a / 2) := by omega
      have hcc : c = 2 * (c / 2) := by omega
      have hh : a * t + c = 2 * ((a / 2) * t + c / 2) := by
        calc
          a * t + c = (2 * (a / 2)) * t + 2 * (c / 2) := congrArg₂ (fun x y : ℕ => x * t + y) haa hcc
          _ = _ := by ring
      rw [hh]
      omega
    next hc =>
      obtain rfl : (3 * a, 3 * c - 1) = next := Option.some.inj h
      rw [if_neg hc]
      change 3 * (a * t + c) - 1 = (3 * a) * t + (3 * c - 1)
      have hc' : 1 ≤ 3 * c := by omega
      have hsum : 3 * (a * t + c) = (3 * a) * t + 3 * c := by ring
      rw [hsum]
      omega
  next => contradiction

private theorem trace_spec {k : ℕ} {ac out : ℕ × ℕ}
    (h : trace k ac = some out) (t : ℕ) :
    (tmap^[k]) (ac.1 * t + ac.2) = out.1 * t + out.2 := by
  induction k generalizing ac with
  | zero =>
      have he : ac = out := Option.some.inj h
      simp [he]
  | succ k ih =>
      cases hs : affineStep ac with
      | none => simp [trace, hs] at h
      | some mid =>
          have htail : trace k mid = some out := by simpa [trace, hs] using h
          rw [Function.iterate_succ_apply, affineStep_spec hs t]
          exact ih htail

private def certifies (r k : ℕ) : Bool :=
  match trace k (8192, r) with
  | none => false
  | some (a, c) => decide (a ≤ 8192 ∧ c < r)

private theorem certifies_spec {r k t : ℕ} (h : certifies r k = true) :
    (tmap^[k]) (8192 * t + r) < 8192 * t + r := by
  cases ht : trace k (8192, r) with
  | none => simp [certifies, ht] at h
  | some ac =>
      obtain ⟨a, c⟩ := ac
      have hc : a ≤ 8192 ∧ c < r := of_decide_eq_true (by simpa only [certifies, ht] using h)
      rw [trace_spec ht t]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hc.1) hc.2

private def residues : List ℕ :=
  [145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701,
   1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729,
   3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529,
   5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825,
   7845]

/-- The selected classes descend in one of 16, 19 or 21 steps. -/
private theorem checked :
    residues.all (fun r => certifies r 16 || (certifies r 19 || certifies r 21)) = true := by
  decide +kernel

end A081169Descent

open A081169Descent
open OMA.S_oeis_a081169

theorem OMA.solution : OMA.R_oeis_a081169_R1_H3_R1.H1 := by
  intro y _ _ _ hy
  have hm : y % 8192 ∈ residues := hy
  have h := List.all_eq_true.mp checked (y % 8192) hm
  simp only [Bool.or_eq_true] at h
  have hyEq : 8192 * (y / 8192) + y % 8192 = y := by
    simpa only [Nat.add_comm] using Nat.mod_add_div y 8192
  rcases h with h₁ | h₂ | h₃
  · exact ⟨16, hyEq ▸ certifies_spec (t := y / 8192) h₁⟩
  · exact ⟨19, hyEq ▸ certifies_spec (t := y / 8192) h₂⟩
  · exact ⟨21, hyEq ▸ certifies_spec (t := y / 8192) h₃⟩
