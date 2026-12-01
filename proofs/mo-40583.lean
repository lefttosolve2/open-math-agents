import OMAStatements.S_mo_40583
import Mathlib

namespace OMA.P40583

open OMA.S_mo_40583

def bnd (d n N₁ N₂ : ℕ) (c : Cell d) : ℕ :=
  min n (min (if 0 < c.val.1.val then N₁ / c.val.1.val else n)
    (if 0 < c.val.2.val then N₂ / c.val.2.val else n))

def box (d n N₁ N₂ : ℕ) : Finset (Cell d → ℕ) :=
  (Fintype.piFinset fun c => Finset.range (bnd d n N₁ N₂ c + 1)).filter fun α =>
    ∑ c, c.val.1.val * α c = N₁ ∧ ∑ c, c.val.2.val * α c = N₂ ∧ ∑ c, α c = n

theorem sol_eq (d n N₁ N₂ : ℕ) : Sol d n N₁ N₂ = ↑(box d n N₁ N₂) := by
  ext α
  simp only [Sol, box, Set.mem_setOf_eq, Finset.coe_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    intro c
    have e3 : α c ≤ ∑ c, α c :=
      Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have e1 : c.val.1.val * α c ≤ ∑ c, c.val.1.val * α c :=
      Finset.single_le_sum (f := fun c => c.val.1.val * α c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    have e2 : c.val.2.val * α c ≤ ∑ c, c.val.2.val * α c :=
      Finset.single_le_sum (f := fun c => c.val.2.val * α c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    have b1 : α c ≤ (if 0 < c.val.1.val then N₁ / c.val.1.val else n) := by
      split_ifs with hp
      · rw [Nat.le_div_iff_mul_le hp]
        rw [mul_comm]
        omega
      · omega
    have b2 : α c ≤ (if 0 < c.val.2.val then N₂ / c.val.2.val else n) := by
      split_ifs with hp
      · rw [Nat.le_div_iff_mul_le hp]
        rw [mul_comm]
        omega
      · omega
    unfold bnd
    have : α c ≤ min n (min (if 0 < c.val.1.val then N₁ / c.val.1.val else n)
        (if 0 < c.val.2.val then N₂ / c.val.2.val else n)) :=
      le_min (by omega) (le_min b1 b2)
    omega
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

theorem c1 : (box 2 3 2 2).card = 5 := by decide +kernel

theorem c2 : (box 3 2 2 2).card = 4 := by decide +kernel

end OMA.P40583

theorem OMA.solution : type_of% @OMA.S_mo_40583.main := by
  intro h
  have e := h 2 3 2 2
  unfold OMA.S_mo_40583.omega at e
  rw [OMA.P40583.sol_eq, OMA.P40583.sol_eq, Set.ncard_coe_finset, Set.ncard_coe_finset,
    OMA.P40583.c1, OMA.P40583.c2] at e
  omega
