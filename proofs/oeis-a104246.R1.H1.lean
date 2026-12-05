import OMAReductions.R_oeis_a104246_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Pollock's tetrahedral bound through 300

The checked bit of a sumset represents an exact sum of a prescribed number of
terms. We use tetrahedral numbers with indices from 0 through 11.
-/

-- Credit: @Ho2ru

namespace A104246Finite

private def tetrahedral (k : ℕ) : ℕ := k * (k + 1) * (k + 2) / 6

private def tetrahedrals : List ℕ := (List.range 12).map tetrahedral

private def shiftMask (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (mask <<< x) ||| shiftMask mask xs

private theorem shiftMask_testBit (mask : ℕ) (xs : List ℕ) (n : ℕ) :
    (shiftMask mask xs).testBit n = true ↔
      ∃ x ∈ xs, x ≤ n ∧ mask.testBit (n - x) = true := by
  induction xs with
  | nil => simp [shiftMask]
  | cons a xs ih =>
    rw [shiftMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hle, hbit⟩ | ⟨x, hx, hle, hbit⟩)
      · exact ⟨a, List.mem_cons_self, hle, hbit⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hle, hbit⟩
    · rintro ⟨x, hx, hle, hbit⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨x, hx, hle, hbit⟩

private def sumMask : ℕ → ℕ
  | 0 => 1
  | m + 1 => shiftMask (sumMask m) tetrahedrals

private theorem sumMask_witness (m n : ℕ) (hn : (sumMask m).testBit n = true) :
    ∃ x : Fin m → ℕ, ∑ i, tetrahedral (x i) = n := by
  induction m generalizing n with
  | zero =>
    change (2 ^ 0 : ℕ).testBit n = true at hn
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hn
    exact ⟨Fin.elim0, by simpa using hn⟩
  | succ m ih =>
    rw [sumMask] at hn
    obtain ⟨v, hv, hle, hbit⟩ := (shiftMask_testBit _ _ _).mp hn
    change v ∈ (List.range 12).map tetrahedral at hv
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hv
    obtain ⟨x, hx⟩ := ih _ hbit
    refine ⟨Fin.cons k x, ?_⟩
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, hx, hk] using Nat.add_sub_of_le hle

private def maskTwo : ℕ :=
  0x100000000000000004000000000000080100000000400002000400000050040200050104e01000008201004130001100020183600800100413810100493010441380219841304d37

private def maskFour : ℕ :=
  0x100000000000000004000000000000080100000000400002004400000050040280150104e0140100a2014041380711402281d3704e0194451ba171dc5b38955557e1f9fe53fe6fbfc5f8fc77dcdf37cff1fcee79fe7fdff7716dfb7dff5ffff7fffffbffffffffffdff3ffff3ff6ffbff7fdff7f5fffffffffffffbfdfffdfffffff77ffff3fdffffeffffdf7fdffff

private theorem maskTwo_eq : maskTwo = sumMask 2 := by decide +kernel

private theorem maskFour_checked :
    maskFour = shiftMask (shiftMask maskTwo tetrahedrals) tetrahedrals := by
  decide +kernel

private theorem maskFour_eq : maskFour = sumMask 4 := by
  change maskFour = shiftMask (shiftMask (sumMask 2) tetrahedrals) tetrahedrals
  simpa only [maskTwo_eq] using maskFour_checked

private def required : ℕ := 2 ^ 301 - 1

private theorem checked_coverage : (shiftMask maskFour tetrahedrals &&& required) = required := by
  decide +kernel

/-- All integers through 300 have a representation with five tetrahedral terms. -/
theorem bounded_witness (n : ℕ) (hn : n ≤ 300) :
    ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
  have hrequired : required.testBit n = true := by
    rw [required, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.lt_succ_of_le hn)
  have hbit : (shiftMask maskFour tetrahedrals).testBit n = true := by
    simpa only [Nat.testBit_and, hrequired, Bool.and_true] using
      congrArg (fun mask : ℕ => mask.testBit n) checked_coverage
  rw [maskFour_eq] at hbit
  exact sumMask_witness 5 n hbit

end A104246Finite

theorem OMA.solution : OMA.R_oeis_a104246_R1.H1 := by
  intro n hn _
  exact A104246Finite.bounded_witness n hn
