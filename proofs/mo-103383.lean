import OMAStatements.S_mo_103383
import Mathlib

namespace B3Dir

lemma key (N : ℕ) (hN : 0 < N) (a b : ℝ)
    (h : ⌊Int.fract a * N⌋₊ = ⌊Int.fract b * N⌋₊) :
    |Int.fract a - Int.fract b| < 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg a) hNr.le)
  have h2 := Nat.lt_floor_add_one (Int.fract a * N)
  have h3 := Nat.floor_le (mul_nonneg (Int.fract_nonneg b) hNr.le)
  have h4 := Nat.lt_floor_add_one (Int.fract b * N)
  rw [h] at h1 h2
  have hu : |Int.fract a * N - Int.fract b * N| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have e : Int.fract a - Int.fract b = (Int.fract a * N - Int.fract b * N) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hNr, div_lt_div_iff_of_pos_right hNr]
  exact hu

end B3Dir

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let f : Fin (N ^ d + 1) → (Fin d → Fin N) := fun j i =>
    ⟨⌊Int.fract ((j : ℕ) * x i) * N⌋₊, by
      have : Int.fract ((j : ℕ) * x i) * N < N := by
        have := Int.fract_lt_one ((j : ℕ) * x i)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hNr.le)).2 (by exact_mod_cast this)⟩
  have hcard : Fintype.card (Fin d → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    simp
  obtain ⟨j, j', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have main : ∀ j j' : Fin (N ^ d + 1), (j : ℕ) < j' → f j = f j' →
      ((j' : ℕ) - j) ∈ OMA.S_mo_103383.denominators d x N := by
    intro j j' hlt hf
    unfold OMA.S_mo_103383.denominators
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun i => ?_⟩
    have hi : ⌊Int.fract ((j : ℕ) * x i) * N⌋₊ = ⌊Int.fract ((j' : ℕ) * x i) * N⌋₊ := by
      have := congrFun hf i
      exact congrArg Fin.val this
    have hk := B3Dir.key N hN _ _ hi
    have hcast : (((j' : ℕ) - j : ℕ) : ℝ) = (j' : ℕ) - (j : ℕ) := by
      rw [Nat.cast_sub hlt.le]
    rw [hcast]
    refine lt_of_le_of_lt (round_le _ (⌊(j' : ℕ) * x i⌋ - ⌊(j : ℕ) * x i⌋)) ?_
    have : ((j' : ℕ) - (j : ℕ) : ℝ) * x i - ((⌊(j' : ℕ) * x i⌋ - ⌊(j : ℕ) * x i⌋ : ℤ) : ℝ)
        = Int.fract ((j' : ℕ) * x i) - Int.fract ((j : ℕ) * x i) := by
      unfold Int.fract; push_cast; ring
    rw [this, abs_sub_comm]
    exact hk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact ⟨_, main j j' h heq⟩
  · exact ⟨_, main j' j h heq.symm⟩
