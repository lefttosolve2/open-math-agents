import OMAStatements.S_mo_410490
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  intro F _ _
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let Xr : RatFunc F := algebraMap F[X] (RatFunc F) X
  have hden : ∀ m : ℕ, 1 ≤ m → Xr ^ (q ^ m) - Xr ≠ 0 := by
    intro m hm h
    have hN : 2 ≤ q ^ m := le_trans hq2 (Nat.le_self_pow (by omega) q)
    have : (X ^ (q ^ m) - X : F[X]) = 0 := by
      apply IsFractionRing.injective F[X] (RatFunc F)
      simp only [map_sub, map_pow, map_zero]; exact h
    have h2 := congrArg (fun p : F[X] => p.coeff (q ^ m)) this
    simp only [coeff_sub, coeff_X_pow_self, coeff_X, coeff_zero] at h2
    rw [if_neg (by omega)] at h2
    simp at h2
  let d : ℕ → RatFunc F := fun k => Nat.rec 1 (fun k dk => dk ^ (q ^ 2) / (Xr ^ (q ^ (2 * k + 2)) - Xr)) k
  have hd0 : d 0 = 1 := rfl
  have hds : ∀ k, d (k + 1) = d k ^ (q ^ 2) / (Xr ^ (q ^ (2 * k + 2)) - Xr) := fun k => rfl
  let c : ℕ → RatFunc F := fun n => if n % 2 = 0 then d (n / 2) else 0
  let g : ℕ → F[X] := fun i => if i = 2 then 1 else 0
  refine ⟨2, g, c, ⟨by norm_num, rfl, by simp [g], fun i hi => by simp [g]; omega⟩, ⟨by simp [c, hd0], fun n => ?_⟩, ?_⟩
  · have hsum : ∑ i ∈ (Finset.range (n + 1)).erase 0,
        algebraMap F[X] (RatFunc F) (g i) * c (n - i) ^ (q ^ i) =
        if 2 ≤ n then c (n - 2) ^ (q ^ 2) else 0 := by
      split_ifs with hn
      · rw [Finset.sum_eq_single 2]
        · simp [g]
        · intro i _ hi; simp [g, hi]
        · intro h; exfalso; apply h; simp; omega
      · apply Finset.sum_eq_zero
        intro i hi
        have : i ≠ 2 := by simp at hi; omega
        simp [g, this]
    rw [hsum]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k
      · simp [c, hd0, Xr]
      · have e1 : (k + 1 + (k + 1)) % 2 = 0 := by omega
        have e2 : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
        have e3 : (k + 1 + (k + 1) - 2) % 2 = 0 := by omega
        have e4 : (k + 1 + (k + 1) - 2) / 2 = k := by omega
        simp only [c, e1, e2, e3, e4, if_true, if_pos (by omega : 2 ≤ k + 1 + (k + 1)), hds]
        have hD := hden (k + 1 + (k + 1)) (by omega)
        rw [show 2 * k + 2 = k + 1 + (k + 1) by ring]
        field_simp
        ring
    · have hc1 : c (2 * k + 1) = 0 := by
        show (if (2 * k + 1) % 2 = 0 then d ((2 * k + 1) / 2) else 0) = 0
        rw [if_neg (by omega)]
      have hc2 : 2 ≤ 2 * k + 1 → c (2 * k + 1 - 2) = 0 := fun h => by
        show (if (2 * k + 1 - 2) % 2 = 0 then d ((2 * k + 1 - 2) / 2) else 0) = 0
        rw [if_neg (by omega)]
      rw [hc1, zero_mul, mul_zero, zero_add]
      split_ifs with h
      · rw [hc2 h, zero_pow (by positivity)]
      · rfl
  · apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
    · intro a b h; simp at h; omega
    · intro k
      show (if (2 * k + 1) % 2 = 0 then d ((2 * k + 1) / 2) else 0) = 0
      rw [if_neg (by omega)]
