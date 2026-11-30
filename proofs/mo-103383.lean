import OMAStatements.S_mo_103383
import Mathlib

open OMA.S_mo_103383

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let y (a : Fin (N ^ d + 1)) (i : Fin d) := (N : ℝ) * Int.fract ((a.val : ℝ) * x i)
  have hy0 a i : 0 ≤ y a i := mul_nonneg hN'.le (Int.fract_nonneg _)
  have hyN a i : y a i < N := by
    simpa [y] using mul_lt_mul_of_pos_left (Int.fract_lt_one ((a.val : ℝ) * x i)) hN'
  let f (a : Fin (N ^ d + 1)) (i : Fin d) : Fin N :=
    ⟨⌊y a i⌋₊, (Nat.floor_lt (hy0 a i)).2 (hyN a i)⟩
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨a, b, hab, hf⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hf⟩
    · exact ⟨b, a, h, hf.symm⟩
  let q := b.val - a.val
  have hab' : a.val < b.val := hab
  have hq : 0 < q := by dsimp [q]; omega
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, ?_⟩, ?_⟩⟩
  · have := b.isLt
    dsimp [q]
    omega
  · intro i
    have hfloor : ⌊y a i⌋₊ = ⌊y b i⌋₊ :=
      congrArg Fin.val (congrFun hf i)
    have h₁ := Nat.floor_le (hy0 a i)
    have h₂ := Nat.floor_le (hy0 b i)
    have h₃ := Nat.lt_floor_add_one (y a i)
    have h₄ := Nat.lt_floor_add_one (y b i)
    rw [hfloor] at h₁ h₃
    let z : ℤ := ⌊(b.val : ℝ) * x i⌋ - ⌊(a.val : ℝ) * x i⌋
    apply (round_le _ z).trans_lt
    apply (lt_div_iff₀ hN').mpr
    have heq : ((q : ℝ) * x i - z) * N = y b i - y a i := by
      dsimp only [q, z, y, Int.fract]
      rw [Nat.cast_sub hab'.le, Int.cast_sub]
      ring
    rw [← abs_of_pos hN', ← abs_mul, heq, abs_lt]
    constructor <;> linarith
