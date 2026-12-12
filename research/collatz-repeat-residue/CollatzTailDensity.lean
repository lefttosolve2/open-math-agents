import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

namespace CollatzTailDensity

open Function

def ordinary (x : ℕ) : ℕ := if Even x then x / 2 else 3 * x + 1

def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount t (shortcut x)

def evenCount (m x : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => ordinary^[i] x % 2 = 0)).card

/-- A fixed positive rational slack below 17/27 at arbitrarily large times.
The denominator b scales the slack in the parity score to 1/b. -/
def DensitySlack (x : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    b * (27 * oddCount t x) + t ≤ b * (17 * t)

theorem count_add (x a b : ℕ) :
    evenCount (a + b) x = evenCount a x + evenCount b (ordinary^[a] x) := by
  simp only [evenCount, Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a, Function.iterate_add_apply]

theorem count_one (x : ℕ) :
    evenCount 1 x = (if x % 2 = 0 then 1 else 0) := by
  rw [evenCount, Finset.card_filter, Finset.sum_range_one, Function.iterate_zero_apply]

theorem even_step (x : ℕ) (h : x % 2 = 0) : ordinary x = x / 2 :=
  if_pos (Nat.even_iff.mpr h)

theorem odd_step (x : ℕ) (h : x % 2 ≠ 0) : ordinary x = 3 * x + 1 :=
  if_neg (fun he => h (Nat.even_iff.mp he))

theorem shortcut_prefix (t x : ℕ) :
    ordinary^[t + oddCount t x] x = shortcut^[t] x ∧
      evenCount (t + oddCount t x) x = t := by
  induction t generalizing x with
  | zero => simp [oddCount, evenCount]
  | succ t ih =>
    by_cases hx : x % 2 = 0
    · have hs : ordinary x = shortcut x := by simp [shortcut, hx, even_step x hx]
      obtain ⟨hsuffix, hc⟩ := ih (shortcut x)
      have hm : t + 1 + oddCount (t + 1) x = 1 + (t + oddCount t (shortcut x)) := by
        simp only [oddCount, hx, if_true, Nat.zero_add]
        omega
      rw [hm]
      constructor
      · rw [Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one, hs, hsuffix,
          Function.iterate_succ_apply]
      · rw [count_add, count_one, Function.iterate_one, hs, hc, if_pos hx]
        omega
    · have he : (3 * x + 1) % 2 = 0 := by omega
      have hs : ordinary^[2] x = shortcut x := by
        rw [show 2 = 1 + 1 by decide, Function.iterate_add_apply, Function.iterate_one,
          odd_step x hx, even_step _ he]
        simp [shortcut, hx]
      have hc2 : evenCount 2 x = 1 := by
        rw [show 2 = 1 + 1 by decide, count_add, count_one, count_one, Function.iterate_one,
          odd_step x hx, if_neg hx, if_pos he]
      obtain ⟨hsuffix, hc⟩ := ih (shortcut x)
      have hm : t + 1 + oddCount (t + 1) x = 2 + (t + oddCount t (shortcut x)) := by
        simp only [oddCount, hx, if_false]
        omega
      rw [hm]
      constructor
      · rw [Nat.add_comm 2, Function.iterate_add_apply, hs, hsuffix, Function.iterate_succ_apply]
      · rw [count_add, hc2, hs, hc]
        omega

theorem densitySlack_pays (x D : ℕ) (h : DensitySlack x) :
    ∃ m, 27 * m + D ≤ 44 * evenCount m x := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨t, ht, hs⟩ := h (b * D)
  have scaled : b * (27 * oddCount t x + D) ≤ b * (17 * t) := by
    rw [Nat.mul_add]
    omega
  have unscaled : 27 * oddCount t x + D ≤ 17 * t :=
    Nat.le_of_mul_le_mul_left scaled hb
  refine ⟨t + oddCount t x, ?_⟩
  rw [(shortcut_prefix t x).2]
  omega

theorem residue27_residual (v k e : ℕ) (h : DensitySlack v) :
    ∃ m, 27 * m + 39 + 10 * k ≤ 44 * evenCount m v + 17 * e := by
  obtain ⟨m, hm⟩ := densitySlack_pays v (39 + 10 * k - 17 * e) h
  exact ⟨m, by omega⟩

end CollatzTailDensity

#print axioms CollatzTailDensity.shortcut_prefix
#print axioms CollatzTailDensity.densitySlack_pays
#print axioms CollatzTailDensity.residue27_residual
