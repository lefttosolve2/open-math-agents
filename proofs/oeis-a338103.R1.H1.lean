import OMAReductions.R_oeis_a338103_R1
import Mathlib

/-!
`4627 = 8 * 578 + 3`. In a representation `4627 = x^2 + y^2 + z^2 + w^2` all variables are at
most 68, so `x + 2 y + 3 z ≤ 408` and `4^k` is one of `4, 16, 64, 256`. For each such value and
each `y, z ≤ 68` the kernel checks that `4627 - x^2 - y^2 - z^2` (with `x` forced) is not a square.
-/

namespace A338103Member

/-- Is there `w` with `4627 = x^2 + y^2 + z^2 + w^2`, where `x = s - 2 y - 3 z`? -/
private def hit (s y z : ℕ) : Bool :=
  decide (2 * y + 3 * z ≤ s) &&
    decide ((s - 2 * y - 3 * z) ^ 2 + y ^ 2 + z ^ 2 ≤ 4627) &&
    (Nat.sqrt (4627 - ((s - 2 * y - 3 * z) ^ 2 + y ^ 2 + z ^ 2)) ^ 2 ==
      4627 - ((s - 2 * y - 3 * z) ^ 2 + y ^ 2 + z ^ 2))

private def bad : Bool :=
  (List.range 69).any fun y => (List.range 69).any fun z =>
    [4, 16, 64, 256].any fun s => hit s y z

set_option maxRecDepth 100000 in
private theorem bad_false : bad = false := by decide +kernel

theorem none (x y z w k : ℕ) (hk : 1 ≤ k) (h : 4627 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
    (hs : x + 2 * y + 3 * z = 4 ^ k) : False := by
  have hx : x < 69 := by nlinarith
  have hy : y < 69 := by nlinarith
  have hz : z < 69 := by nlinarith
  have hk5 : k < 5 := by
    by_contra hge
    have : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have hmem : 4 ^ k ∈ ([4, 16, 64, 256] : List ℕ) := by
    interval_cases k <;> simp
  have hb : bad = true := by
    unfold bad
    rw [List.any_eq_true]
    refine ⟨y, List.mem_range.2 hy, ?_⟩
    rw [List.any_eq_true]
    refine ⟨z, List.mem_range.2 hz, ?_⟩
    rw [List.any_eq_true]
    refine ⟨4 ^ k, hmem, ?_⟩
    have hxe : 4 ^ k - 2 * y - 3 * z = x := by omega
    have hw : 4627 - (x ^ 2 + y ^ 2 + z ^ 2) = w ^ 2 := by omega
    simp only [hit, hxe, hw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [sq w, Nat.sqrt_eq, sq]
  rw [bad_false] at hb
  exact Bool.noConfusion hb

end A338103Member

theorem OMA.solution : OMA.R_oeis_a338103_R1.H1 := by
  change 0 < 4627 ∧ 4627 % 8 ≠ 0 ∧ 4627 % 8 ≠ 2 ∧ ¬ ∃ x y z w k : ℕ, 1 ≤ k ∧
    4627 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y + 3 * z = 4 ^ k
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, y, z, w, k, hk, h, hs⟩
  exact A338103Member.none x y z w k hk h hs
