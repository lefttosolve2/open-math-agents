import OMAReductions.R_oeis_a257339_R1
import Mathlib

/-!
# A257339, prime powers occur

If `q^e` never occurred, it would be eligible only at finitely many cells (an eligible cell gets a
value below `q^e`, and the spiral is injective). A cell holding a multiple of `q` has only
neighbours coprime to `q`, so `q^e` is eligible there too: all multiples of `q` sit in the first
`N` cells. Every later cell must then touch one of those first `N` cells, but the spiral corner
`position ((2k+1)^2) = (k+1, k)` leaves every bounded box.
-/

open OMA.S_oeis_a257339

namespace A257339PrimePowers

theorem pos_succ (n : ℕ) : position (n + 1) = nextPosition (position n).1 (position n).2 := rfl

theorem sideA (k m : ℕ) (h : position m = ((k : ℤ) + 1, (k : ℤ))) :
    ∀ t ≤ 2 * k + 1, position (m + t) = ((k : ℤ) + 1, (k : ℤ) - t) := by
  intro t
  induction t with
  | zero => intro _; simpa using h
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, pos_succ, ih (by omega)]
    unfold nextPosition
    rw [if_pos ⟨by omega, by omega, by omega⟩]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega

theorem sideB (k m : ℕ) (h : position m = ((k : ℤ) + 1, -(k : ℤ) - 1)) :
    ∀ s ≤ 2 * k + 2, position (m + s) = ((k : ℤ) + 1 - s, -(k : ℤ) - 1) := by
  intro s
  induction s with
  | zero => intro _; simpa using h
  | succ s ih =>
    intro hs
    rw [← Nat.add_assoc, pos_succ, ih (by omega)]
    unfold nextPosition
    rw [if_neg (by rintro ⟨-, h1, -⟩; omega), if_pos ⟨by omega, by omega, by omega⟩]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega

theorem sideC (k m : ℕ) (h : position m = (-(k : ℤ) - 1, -(k : ℤ) - 1)) :
    ∀ r ≤ 2 * k + 2, position (m + r) = (-(k : ℤ) - 1, -(k : ℤ) - 1 + r) := by
  intro r
  induction r with
  | zero => intro _; simpa using h
  | succ r ih =>
    intro hr
    rw [← Nat.add_assoc, pos_succ, ih (by omega)]
    unfold nextPosition
    rw [if_neg (by rintro ⟨h1, -, -⟩; omega), if_neg (by rintro ⟨-, h1, -⟩; omega),
      if_pos ⟨by omega, by omega, by omega⟩]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega

theorem sideD (k m : ℕ) (h : position m = (-(k : ℤ) - 1, (k : ℤ) + 1)) :
    ∀ u ≤ 2 * k + 3, position (m + u) = (-(k : ℤ) - 1 + u, (k : ℤ) + 1) := by
  intro u
  induction u with
  | zero => intro _; simpa using h
  | succ u ih =>
    intro hu
    rw [← Nat.add_assoc, pos_succ, ih (by omega)]
    unfold nextPosition
    rw [if_neg (by rintro ⟨-, -, h1⟩; omega), if_neg (by rintro ⟨h1, -, -⟩; omega),
      if_neg (by rintro ⟨-, -, h1⟩; omega)]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega

/-- The corner of the spiral after the `k`-th ring. -/
theorem corner (k : ℕ) : position ((2 * k + 1) ^ 2) = ((k : ℤ) + 1, (k : ℤ)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hA := sideA k _ ih (2 * k + 1) le_rfl
    have hA' : position ((2 * k + 1) ^ 2 + (2 * k + 1)) = ((k : ℤ) + 1, -(k : ℤ) - 1) := by
      rw [hA]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega
    have hB := sideB k _ hA' (2 * k + 2) le_rfl
    have hB' : position ((2 * k + 1) ^ 2 + (2 * k + 1) + (2 * k + 2)) =
        (-(k : ℤ) - 1, -(k : ℤ) - 1) := by
      rw [hB]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega
    have hC := sideC k _ hB' (2 * k + 2) le_rfl
    have hC' : position ((2 * k + 1) ^ 2 + (2 * k + 1) + (2 * k + 2) + (2 * k + 2)) =
        (-(k : ℤ) - 1, (k : ℤ) + 1) := by
      rw [hC]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega
    have hD := sideD k _ hC' (2 * k + 3) le_rfl
    have hidx : (2 * (k + 1) + 1) ^ 2 =
        (2 * k + 1) ^ 2 + (2 * k + 1) + (2 * k + 2) + (2 * k + 2) + (2 * k + 3) := by ring
    rw [hidx, hD]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> push_cast <;> omega

/-- Sup norm of a lattice point. -/
def nrm (p : ℤ × ℤ) : ℤ := max |p.1| |p.2|

theorem adj_nrm {u v : ℤ × ℤ} (h : Adjacent u v) : nrm v ≤ nrm u + 1 := by
  unfold Adjacent at h
  have h1 : (u.1 - v.1).natAbs ≤ 1 := h ▸ le_max_left _ _
  have h2 : (u.2 - v.2).natAbs ≤ 1 := h ▸ le_max_right _ _
  have h1' : |u.1 - v.1| ≤ 1 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h1
  have h2' : |u.2 - v.2| ≤ 1 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h2
  have a1 : |v.1| ≤ |u.1| + 1 := by
    have := abs_sub_abs_le_abs_sub v.1 u.1
    rw [abs_sub_comm] at this; linarith
  have a2 : |v.2| ≤ |u.2| + 1 := by
    have := abs_sub_abs_le_abs_sub v.2 u.2
    rw [abs_sub_comm] at this; linarith
  unfold nrm
  exact max_le (a1.trans (by linarith [le_max_left |u.1| |u.2|]))
    (a2.trans (by linarith [le_max_right |u.1| |u.2|]))

theorem bounded_prefix (N : ℕ) : ∃ B : ℤ, ∀ j < N, nrm (position j) ≤ B := by
  induction N with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (nrm (position N)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (hB j hj).trans (le_max_left _ _)
    · exact le_max_right _ _

end A257339PrimePowers

open A257339PrimePowers in
theorem OMA.solution : OMA.R_oeis_a257339_R1.H2 := by
  intro a ha0 hg q e hq he
  by_contra hne
  push_neg at hne
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hg j (by omega)).1.2.1 i h hij
    · exact (hg i (by omega)).1.2.1 j h hij.symm
  -- only finitely many cells carry values below `q ^ e`
  have hfin : {n : ℕ | a n < q ^ e}.Finite :=
    Set.Finite.preimage (Set.injOn_of_injective hinj) (Set.finite_lt_nat (q ^ e))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have small : ∀ n, a n < q ^ e → n ≤ M := fun n hn => hM hn
  have hqpos : 0 < q ^ e := pow_pos hq.pos e
  -- if `q ^ e` is eligible at a positive cell, that cell is among the first `M + 1`
  have elig_small : ∀ n, 0 < n → Eligible a n (q ^ e) → n ≤ M := by
    intro n hn hel
    have hle : a n ≤ q ^ e := (hg n hn).2 hel
    exact small n (lt_of_le_of_ne hle (hne n))
  -- multiples of `q` sit only in the first `M + 1` cells
  have mult_small : ∀ j, q ∣ a j → j ≤ M := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [ha0] at hj; exact absurd (Nat.le_of_dvd one_pos hj) (by have := hq.two_le; omega)
    · apply elig_small j hjpos
      refine ⟨hqpos, fun i _ => hne i, fun i hi hadj => ?_⟩
      have hc : Nat.Coprime (a j) (a i) := (hg j hjpos).1.2.2 i hi hadj
      exact Nat.Coprime.pow_left e (Nat.Coprime.coprime_dvd_left hj hc)
  obtain ⟨B, hB⟩ := bounded_prefix (M + 1)
  set k : ℕ := B.toNat + 1 with hk
  have hpos := corner k
  set n := (2 * k + 1) ^ 2 with hn
  have hnrm : nrm (position n) = (k : ℤ) + 1 := by
    rw [hpos]; unfold nrm
    have h1 : |((k : ℤ) + 1)| = (k : ℤ) + 1 := abs_of_nonneg (by positivity)
    have h2 : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (by positivity)
    simp only [h1, h2]; exact max_eq_left (by linarith)
  have hkB : B + 1 ≤ (k : ℤ) := by
    rw [hk]; push_cast; have := Int.self_le_toNat B; linarith
  have hnM : M < n := by
    by_contra hle; push_neg at hle
    have := hB n (by omega)
    linarith
  have hnpos : 0 < n := by positivity
  -- `q ^ e` is not eligible at `n`, so some earlier neighbour carries a multiple of `q`
  have hnot : ¬ Eligible a n (q ^ e) := fun hel => by
    have := elig_small n hnpos hel; omega
  have : ∃ j < n, Adjacent (position j) (position n) ∧ ¬ Nat.Coprime (q ^ e) (a j) := by
    by_contra hall
    push_neg at hall
    exact hnot ⟨hqpos, fun i _ => hne i, fun j hj hadj => hall j hj hadj⟩
  obtain ⟨j, hj, hadj, hnc⟩ := this
  have hqj : q ∣ a j := by
    by_contra hnd
    exact hnc (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd))
  have hjM := mult_small j hqj
  have h1 := hB j (by omega)
  have h2 := adj_nrm hadj
  linarith
