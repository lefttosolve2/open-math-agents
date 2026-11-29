import OMAReductions.R_oeis_a390380_R1
import Mathlib

/-!
In `x^2 + y^2 - z^2 = 6563` with `x^2, y^2 ≤ 6563` we have `|x|, |y| ≤ 81`; the kernel checks that
`a^2 + b^2 - 6563` is never a perfect square for `0 ≤ a, b ≤ 81`.
-/

namespace A390380Member

private def hit (a b : ℕ) : Bool :=
  decide (6563 ≤ a * a + b * b) &&
    (Nat.sqrt (a * a + b * b - 6563) * Nat.sqrt (a * a + b * b - 6563) == a * a + b * b - 6563)

private def bad : Bool :=
  (List.range 82).any fun a => (List.range 82).any fun b => hit a b

set_option maxRecDepth 100000 in
private theorem bad_false : bad = false := by decide +kernel

private theorem natAbs_lt (x : ℤ) (h : x ^ 2 ≤ 6563) : x.natAbs < 82 := by
  by_contra hge
  have h1 : (82 : ℤ) ≤ |x| := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.le_of_not_lt hge
  have h2 : (82 : ℤ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [sq_abs] at h2
  omega

theorem none (x y z : ℤ) (hx : x ^ 2 ≤ 6563) (hy : y ^ 2 ≤ 6563)
    (h : x ^ 2 + y ^ 2 - z ^ 2 = 6563) : False := by
  have ha := natAbs_lt x hx
  have hb := natAbs_lt y hy
  have hn : x.natAbs * x.natAbs + y.natAbs * y.natAbs = 6563 + z.natAbs * z.natAbs := by
    zify
    rw [abs_mul_abs_self, abs_mul_abs_self, abs_mul_abs_self]
    have h' := h
    simp only [sq] at h'
    linarith
  have hb' : bad = true := by
    unfold bad
    rw [List.any_eq_true]
    refine ⟨x.natAbs, List.mem_range.2 ha, ?_⟩
    rw [List.any_eq_true]
    refine ⟨y.natAbs, List.mem_range.2 hb, ?_⟩
    have hd : x.natAbs * x.natAbs + y.natAbs * y.natAbs - 6563 = z.natAbs * z.natAbs := by omega
    simp only [hit, hd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.sqrt_eq]
    exact ⟨by omega, trivial⟩
  rw [bad_false] at hb'
  exact Bool.noConfusion hb'

end A390380Member

theorem OMA.solution : OMA.R_oeis_a390380_R1.H1 := by
  change ¬ ∃ x y z : ℤ, x ^ 2 ≤ (6563 : ℤ) ∧ y ^ 2 ≤ (6563 : ℤ) ∧ z ^ 2 ≤ (6563 : ℤ) ∧
    x ^ 2 + y ^ 2 - z ^ 2 = (6563 : ℤ)
  rintro ⟨x, y, z, hx, hy, -, h⟩
  exact A390380Member.none x y z hx hy h
