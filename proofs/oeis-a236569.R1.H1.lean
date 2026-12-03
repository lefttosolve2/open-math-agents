import OMAReductions.R_oeis_a236569_R1
import Mathlib

/-! Finite certificate, independently generated.
Reduction from main: @goldjoshua81-dev. Apache-2.0.
-/

namespace Proof236569
open OMA.S_oeis_a236569

private def wheel : ℕ := 0x165f6380a9d915f0d624d4e6f045a3b79b5fdd9013a5e85fff7c56efb192e6ebc5ee3acb088634706e3a13f25daf3aaa5fb81f8bb87db13b8d35cb7b9ad80a480e46986ef00000000000000000000000000000

set_option maxRecDepth 10000 in
private theorem wheel_eq : wheel = Nat.factorial 120 := by decide

private abbrev fp (n : ℕ) : Prop :=
  2 ≤ n ∧ n.Coprime (if n ≤ 120 then (n - 1).factorial else wheel)

private theorem fp_iff (n : ℕ) (hn : n ≤ 14400) : fp n ↔ n.Prime := by
  have he : (if n ≤ 120 then (n - 1).factorial else wheel) =
      (min 120 (n - 1)).factorial := by
    by_cases h : n ≤ 120
    · rw [if_pos h, min_eq_right (by omega : n - 1 ≤ 120)]
    · rw [if_neg h, wheel_eq, min_eq_left (by omega : 120 ≤ n - 1)]
  unfold fp
  rw [he]
  constructor
  · rintro ⟨h2, hc⟩
    by_contra hnp
    have hl := (Nat.not_prime_iff_minFac_lt h2).mp hnp
    have hs : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 120 := by
      by_contra! h
      have h' : 121 ≤ n.minFac := by omega
      have hm := Nat.mul_le_mul h' h'
      omega
    have hmin := le_min hb (show n.minFac ≤ n - 1 by omega)
    have hc' := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    omega
  · intro hp
    have h2 := hp.two_le
    exact ⟨h2, hp.coprime_factorial_of_lt
      (lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))⟩

private theorem count_eq (r : ℕ) (hr : r ≤ 14400) :
    Nat.count Nat.Prime r = Nat.count fp r := by
  simp only [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (fp_iff x (by omega)).mpr hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (fp_iff x (by omega)).mp hp⟩

private abbrev entryOK (lo c : ℕ) (x : ℕ × ℕ) : Prop :=
  lo ≤ x.2 ∧ x.1 ≤ 14400 ∧ x.2 + 2 ≤ 14400 ∧
    fp x.1 ∧ fp (x.2 + 2) ∧ fp x.2 ∧
    c + Nat.count (fun t => fp (lo + t)) (x.2 - lo) = x.1 + 1

private def rankOK (lo c : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: xs => entryOK lo c x ∧ rankOK x.2 (x.1 + 1) xs

private theorem rankStep {lo c : ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)}
    (h : entryOK lo c x) (ht : rankOK x.2 (x.1 + 1) xs) :
    rankOK lo c (x :: xs) := ⟨h, ht⟩

private theorem rankSound (xs : List (ℕ × ℕ)) (lo c : ℕ)
    (hc : Nat.count fp lo = c) (h : rankOK lo c xs) :
    ∀ y ∈ xs, y.1.Prime ∧ (Nat.nth Nat.Prime (y.1 + 1) + 2).Prime := by
  induction xs generalizing lo c with
  | nil => simp
  | cons x xs ih =>
    change entryOK lo c x ∧ rankOK x.2 (x.1 + 1) xs at h
    rcases h with ⟨⟨hlo, hb, hr, hpp, hpr, hprime, hcnt⟩, ht⟩
    have he : lo + (x.2 - lo) = x.2 := by omega
    have hc' : Nat.count fp x.2 = x.1 + 1 := by
      calc
        Nat.count fp x.2 = Nat.count fp (lo + (x.2 - lo)) :=
          congrArg (Nat.count fp) he.symm
        _ = c + Nat.count (fun t => fp (lo + t)) (x.2 - lo) := by
          rw [Nat.count_add, hc]
        _ = x.1 + 1 := hcnt
    intro y hy
    rcases List.mem_cons.mp hy with heq | hy
    · subst y
      have hcp := (count_eq x.2 (by omega)).trans hc'
      have hh := Nat.nth_count (p := Nat.Prime) ((fp_iff x.2 (by omega)).mp hprime)
      rw [hcp] at hh
      refine ⟨(fp_iff x.1 hb).mp hpp, ?_⟩
      rw [hh]
      exact (fp_iff (x.2 + 2) hr).mp hpr
    · exact ih x.2 (x.1 + 1) hc' ht y hy

private def pairs : List (ℕ × ℕ) := [
  (3, 11), (5, 17), (11, 41), (31, 137), (41, 191), (43, 197), (47, 227),
  (67, 347), (79, 419), (107, 599), (199, 1229), (223, 1427), (251, 1607), (263, 1697),
  (311, 2081), (313, 2087), (461, 3299), (467, 3329), (499, 3581), (577, 4229), (599, 4421),
  (727, 5519), (743, 5657), (919, 7211), (1429, 11939), (1447, 12107), (1621, 13721)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem pairs_checked : rankOK 0 0 pairs := by
  unfold pairs
  repeat'
    first
    | apply rankStep
      · decide
    | exact True.intro

private theorem pairSound (x : ℕ × ℕ) (hx : x ∈ pairs) :
    x.1.Prime ∧ (Nat.nth Nat.Prime (x.1 + 1) + 2).Prime :=
  rankSound pairs 0 0 (by simp) pairs_checked x hx

private abbrev cover (n : ℕ) : Prop :=
  2 < n → n ≤ 3000 →
    pairs.any (fun x => decide (x.1 < 2 * n ∧ fp (2 * n - x.1))) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem coverBlocks (j : Fin 31) :
    (List.range 100).all (fun i => decide (cover (100 * j.val + i))) = true := by
  fin_cases j <;> decide

private theorem coverSound (n : ℕ) (hn : 2 < n) (hu : n ≤ 3000) :
    cover n := by
  let j : Fin 31 := ⟨n / 100, by omega⟩
  have h0 := (List.all_eq_true.mp (coverBlocks j)) (n % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h1 : cover (100 * j.val + n % 100) := of_decide_eq_true h0
  have he : 100 * j.val + n % 100 = n := by dsimp [j]; omega
  rw [he] at h1
  exact h1

private theorem positiveHead {l : List ℕ} {p : ℕ}
    (hp : p ∈ l) (hz : 0 ∉ l) :
    0 < l.head?.getD 0 := by
  cases l with
  | nil =>
    simp at hp
  | cons y ys =>
    have hy : y ≠ 0 := by
      intro he
      apply hz
      exact List.mem_cons.mpr (Or.inl he.symm)
    change 0 < y
    omega

private theorem inA_of_prime (p : ℕ) (hp : p.Prime)
    (hi : (Nat.nth Nat.Prime (p + 1) + 2).Prime) :
    InA236568 p := by
  have hi' : (Nat.nth Nat.Prime (p + 2 - 1) + 2).Prime := by
    rw [show p + 2 - 1 = p + 1 by omega]
    exact hi
  unfold InA236568
  exact ⟨hp, hi'⟩

private theorem zero_not_inA : ¬ InA236568 0 := by
  intro h
  unfold InA236568 at h
  exact Nat.not_prime_zero h.1

theorem solve : OMA.R_oeis_a236569_R1.H1 := by
  intro n hn hu
  obtain ⟨x, hx, hdata⟩ :=
    List.any_eq_true.mp (coverSound n hn hu hn hu)
  have hd : x.1 < 2 * n ∧ fp (2 * n - x.1) :=
    of_decide_eq_true hdata
  rcases hd with ⟨hlt, hq0⟩
  obtain ⟨hp, hi⟩ := pairSound x hx
  have hq : Nat.Prime (2 * n - x.1) :=
    (fp_iff (2 * n - x.1) (by omega)).mp hq0
  have hin : InA236568 x.1 :=
    inA_of_prime x.1 hp hi
  unfold a
  apply positiveHead (p := x.1)
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨hin, hq⟩
  · intro hz
    have htest := (List.mem_filter.mp hz).2
    simp only [decide_eq_true_eq] at htest
    exact zero_not_inA htest.1

end Proof236569

theorem OMA.solution : OMA.R_oeis_a236569_R1.H1 := by
  exact Proof236569.solve
