import OMAStatements.S_mo_103383
import Mathlib

/-!
# Proof of `mo-103383` (Dirichlet Simultaneous Approximation Theorem)

For any dimension `d : ℕ`, vector `x : Fin d → ℝ`, and positive integer `N : ℕ`, we show that there
exists an integer `q ∈ [1, N ^ d]` such that `|(q : ℝ) * x i - round ((q : ℝ) * x i)| < 1 / (N : ℝ)`
for all `i : Fin d`.

The proof applies the pigeonhole principle to the map `Fin (N ^ d + 1) → (Fin d → Fin N)` sending
`q` to the tuple of subintervals `⌊N * fract (q * x i)⌋₊`. Two distinct values `a < b` land in the
same cell, and their difference `q = b - a` satisfies the desired simultaneous bound.
-/

open OMA.S_mo_103383

private lemma abs_sub_round_le_abs_sub (y : ℝ) (m : ℤ) :
    |y - (round y : ℝ)| ≤ |y - (m : ℝ)| := by
  by_cases h : m = round y
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round y : ℝ) - (m : ℝ)| := by
      have hne : round y - m ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hge : (1 : ℤ) ≤ |round y - m| := Int.one_le_abs hne
      have hcast : (1 : ℝ) ≤ ((|round y - m| : ℤ) : ℝ) := by exact_mod_cast hge
      simpa only [Int.cast_abs, Int.cast_sub] using hcast
    have htri : |(round y : ℝ) - (m : ℝ)| ≤ |y - (round y : ℝ)| + |y - (m : ℝ)| := by
      calc |(round y : ℝ) - (m : ℝ)|
          = |((round y : ℝ) - y) + (y - (m : ℝ))| := by ring_nf
        _ ≤ |(round y : ℝ) - y| + |y - (m : ℝ)| := abs_add_le _ _
        _ = |y - (round y : ℝ)| + |y - (m : ℝ)| := by rw [abs_sub_comm]
    have hhalf : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let f : Fin (N ^ d + 1) → (Fin d → Fin N) := fun q i =>
    ⟨⌊(N : ℝ) * Int.fract ((q.val : ℝ) * x i)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))]
      calc (N : ℝ) * Int.fract ((q.val : ℝ) * x i)
          < (N : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos
        _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin d → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    simp
  obtain ⟨q₁, q₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne_val : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
  obtain ⟨a, b, hab, hfab⟩ : ∃ a b : Fin (N ^ d + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact ⟨q₁, q₂, h, hfeq⟩
    · exact ⟨q₂, q₁, h, hfeq.symm⟩
  refine ⟨b.val - a.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  intro i
  have hval : (f a i).val = (f b i).val := congrArg Fin.val (congrFun hfab i)
  set k : ℕ := ⌊(N : ℝ) * Int.fract ((a.val : ℝ) * x i)⌋₊
  have ha_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((a.val : ℝ) * x i) :=
    Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
  have ha_hi : (N : ℝ) * Int.fract ((a.val : ℝ) * x i) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb_eq : ⌊(N : ℝ) * Int.fract ((b.val : ℝ) * x i)⌋₊ = k := hval.symm
  have hb_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((b.val : ℝ) * x i) := by
    rw [← hb_eq]
    exact Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
  have hb_hi : (N : ℝ) * Int.fract ((b.val : ℝ) * x i) < (k : ℝ) + 1 := by
    rw [← hb_eq]
    exact Nat.lt_floor_add_one _
  have hdiff_mul :
      |(N : ℝ) * (Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i))| < 1 := by
    rw [mul_sub, abs_sub_lt_iff]
    constructor <;> linarith
  have hdiff : |Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i)| < 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hN_pos] at hdiff_mul
    rw [lt_div_iff₀ hN_pos, mul_comm]
    exact hdiff_mul
  set m : ℤ := ⌊(b.val : ℝ) * x i⌋ - ⌊(a.val : ℝ) * x i⌋
  have hsub_eq :
      ((b.val - a.val : ℕ) : ℝ) * x i - (m : ℝ) =
        Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i) := by
    rw [Nat.cast_sub hab.le]
    simp only [m, Int.cast_sub, Int.fract]
    ring
  calc |((b.val - a.val : ℕ) : ℝ) * x i - (round (((b.val - a.val : ℕ) : ℝ) * x i) : ℝ)|
      ≤ |((b.val - a.val : ℕ) : ℝ) * x i - (m : ℝ)| := abs_sub_round_le_abs_sub _ m
    _ = |Int.fract ((b.val : ℝ) * x i) - Int.fract ((a.val : ℝ) * x i)| := by rw [hsub_eq]
    _ < 1 / (N : ℝ) := hdiff
