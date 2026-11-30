import OMAReductions.R_oeis_a018888_R1
import Mathlib.Tactic
-- Step oeis-a018888.R1.H1: hypothesis H1 of reduction oeis-a018888.R1
-- Credit: @ehsanmok
-- The k-fold sumset of the cubes 0, 1, ..., 343 is tracked as a bitmask: mask (k+1) is the OR of
-- mask k shifted by each cube. A testBit lemma identifies the mask with the sumset, and the 455
-- membership bits are then read off by decide +kernel.

open scoped Pointwise

namespace OMA.Aoeis_a018888Tab

def cubes : List ℕ := [0, 1, 8, 27, 64, 125, 216, 343]

def step (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => (x <<< c) ||| step x cs

def mask : ℕ → ℕ
  | 0 => 1
  | k + 1 => step (mask k) cubes

theorem testBit_step (x m : ℕ) (cs : List ℕ) :
    (step x cs).testBit m = true ↔ ∃ c ∈ cs, c ≤ m ∧ x.testBit (m - c) = true := by
  induction cs with
  | nil => simp [step]
  | cons c cs ih =>
    simp only [step, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨d, hd, h3, h4⟩)
      · exact ⟨c, Or.inl rfl, h1, h2⟩
      · exact ⟨d, Or.inr hd, h3, h4⟩
    · rintro ⟨d, (rfl | hd), h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
      · exact Or.inr ⟨d, hd, h3, h4⟩

theorem cubeSet_eq : ((Finset.range 8).image fun i : ℕ => i ^ 3) = cubes.toFinset := by decide

theorem mem_iff (k m : ℕ) :
    m ∈ (k : ℕ) • ((Finset.range 8).image fun i : ℕ => i ^ 3) ↔ (mask k).testBit m = true := by
  rw [cubeSet_eq]
  induction k generalizing m with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero, mask]
    constructor
    · rintro rfl; rfl
    · intro h
      cases m with
      | zero => rfl
      | succ j => simp [Nat.testBit_succ] at h
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add, mask, testBit_step]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨y, List.mem_toFinset.mp hy, by omega, ?_⟩
      rw [show x + y - y = x by omega]
      exact (ih x).mp hx
    · rintro ⟨c, hc, hcm, hb⟩
      exact ⟨m - c, (ih _).mpr hb, c, List.mem_toFinset.mpr hc, by omega⟩

def rhs : Finset ℕ := {15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454}

theorem check : (List.range 455).all (fun m => (!(mask 7).testBit m) == decide (m ∈ rhs)) = true := by
  decide +kernel

end OMA.Aoeis_a018888Tab

open OMA.Aoeis_a018888Tab

theorem OMA.solution : OMA.R_oeis_a018888_R1.H1 := by
  unfold OMA.R_oeis_a018888_R1.H1
  ext m
  rw [Finset.mem_sdiff, Finset.mem_range, mem_iff]
  change _ ↔ m ∈ rhs
  by_cases hm : m < 455
  · have h := List.all_eq_true.mp check m (List.mem_range.mpr hm)
    simp only [beq_iff_eq] at h
    cases hb : (mask 7).testBit m <;> simp_all
  · have : m ∉ rhs := by
      intro h
      simp only [rhs, Finset.mem_insert, Finset.mem_singleton] at h
      omega
    simp [hm, this]
