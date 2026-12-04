import OMAStatements.S_oeis_a225551
import Mathlib

/-!
Reduction of OEIS A225551. For `n > 8` the length is `L(n) = 2n - 3 - ⌊n/2⌋`.
Two chess facts determine it, and this file proves the comparison.

* `H1`: the quiet start white king `(0,0)`, queen `(1,0)`, black king
  `(⌊(n+1)/2⌋, ⌊(n+1)/2⌋)` has least mate length exactly `L(n)`.
* `H2`: on every quiet start, a forced win is available within the slack
  `c + e + ⌈n/2⌉ - 1`, and within one less when `c + e = n - 1`,
  where `c` is the king-to-king Chebyshev distance and `e` is the black king's
  distance to the edge.

Proved here: that start is legal; `c + e ≤ n - 1` for any two squares, so both
slack numbers are at most `L(n)`; `Win` is monotone; therefore `a n = L(n)`.
-/

namespace OMA.R_oeis_a225551_R1

open OMA.S_oeis_a225551

/-- The corner-diagonal start mates in `L(n)` and not sooner. -/
def H1 : Prop := ∀ n : ℕ, 8 < n →
  Win n (2 * n - 3 - n / 2) (0, 0) (1, 0)
      (((n + 1) / 2 : ℤ), ((n + 1) / 2 : ℤ)) ∧
  ¬ Win n (2 * n - 3 - n / 2 - 1) (0, 0) (1, 0)
      (((n + 1) / 2 : ℤ), ((n + 1) / 2 : ℤ))

/-- Forced wins from quiet starts obey the Chebyshev-edge slack bound. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → ∀ (wk q bk : ℤ × ℤ) (k : ℕ),
  Start n wk q bk → Win n k wk q bk →
  Win n (max (Int.natAbs (wk.1 - bk.1)) (Int.natAbs (wk.2 - bk.2)) +
      min (min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1)))
        (min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2))) +
      (n + 1) / 2 - 1) wk q bk ∧
  (max (Int.natAbs (wk.1 - bk.1)) (Int.natAbs (wk.2 - bk.2)) +
      min (min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1)))
        (min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2))) = n - 1 →
    Win n (max (Int.natAbs (wk.1 - bk.1)) (Int.natAbs (wk.2 - bk.2)) +
      min (min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1)))
        (min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2))) +
      (n + 1) / 2 - 2) wk q bk)

/-- One coordinate of Chebyshev distance, plus that coordinate's edge room, is at most `n - 1`. -/
lemma coord_room {n : ℕ} {p s : ℤ} (_hn : 0 < n)
    (hp : 0 ≤ p ∧ p < (n : ℤ)) (hs : 0 ≤ s ∧ s < (n : ℤ)) :
    (Int.natAbs (p - s) : ℤ) + min s ((n : ℤ) - 1 - s) ≤ (n : ℤ) - 1 := by
  have hs' : s ≤ (n : ℤ) - 1 := by omega
  have hp' : p ≤ (n : ℤ) - 1 := by omega
  by_cases hps : s ≤ p
  · have hnn : 0 ≤ p - s := by omega
    have habs : (Int.natAbs (p - s) : ℤ) = p - s := by
      rw [Int.natCast_natAbs, abs_of_nonneg hnn]
    by_cases hmin : s ≤ (n : ℤ) - 1 - s
    · rw [habs, min_eq_left hmin]; omega
    · have hmin' : (n : ℤ) - 1 - s ≤ s := by omega
      rw [habs, min_eq_right hmin']; omega
  · have hnn : 0 ≤ s - p := by omega
    have habs : (Int.natAbs (p - s) : ℤ) = s - p := by
      have hneg : p - s = -(s - p) := by ring
      rw [hneg, Int.natAbs_neg, Int.natCast_natAbs, abs_of_nonneg hnn]
    by_cases hmin : s ≤ (n : ℤ) - 1 - s
    · rw [habs, min_eq_left hmin]; omega
    · have hmin' : (n : ℤ) - 1 - s ≤ s := by omega
      rw [habs, min_eq_right hmin']; omega

lemma cast_toNat_edge {n : ℕ} {s : ℤ} (_hn : 0 < n) (hs0 : 0 ≤ s) (_hsn : s < (n : ℤ)) :
    ((min (Int.toNat s) (Int.toNat ((n : ℤ) - 1 - s)) : ℕ) : ℤ) = min s ((n : ℤ) - 1 - s) := by
  have hroom : 0 ≤ (n : ℤ) - 1 - s := by omega
  by_cases h : Int.toNat s ≤ Int.toNat ((n : ℤ) - 1 - s)
  · have hInt : s ≤ (n : ℤ) - 1 - s := by
      calc
        s = (Int.toNat s : ℤ) := (Int.toNat_of_nonneg hs0).symm
        _ ≤ (Int.toNat ((n : ℤ) - 1 - s) : ℤ) := by exact_mod_cast h
        _ = (n : ℤ) - 1 - s := Int.toNat_of_nonneg hroom
    rw [min_eq_left h, Int.toNat_of_nonneg hs0, min_eq_left hInt]
  · have h' : Int.toNat ((n : ℤ) - 1 - s) ≤ Int.toNat s := by omega
    have hInt : (n : ℤ) - 1 - s ≤ s := by
      calc
        (n : ℤ) - 1 - s = (Int.toNat ((n : ℤ) - 1 - s) : ℤ) := (Int.toNat_of_nonneg hroom).symm
        _ ≤ (Int.toNat s : ℤ) := by exact_mod_cast h'
        _ = s := Int.toNat_of_nonneg hs0
    rw [min_eq_right h', Int.toNat_of_nonneg hroom, min_eq_right hInt]

/-- King Chebyshev distance plus black's edge distance is at most `n - 1`. -/
lemma cheb_edge_le {n : ℕ} {wk bk : ℤ × ℤ} (hn : 0 < n)
    (hw : OnBoard n wk) (hb : OnBoard n bk) :
    max (Int.natAbs (wk.1 - bk.1)) (Int.natAbs (wk.2 - bk.2)) +
      min (min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1)))
        (min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2))) ≤ n - 1 := by
  have hnx : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  let dx := Int.natAbs (wk.1 - bk.1)
  let dy := Int.natAbs (wk.2 - bk.2)
  let ex := min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1))
  let ey := min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2))
  have hx : (dx : ℤ) + min bk.1 ((n : ℤ) - 1 - bk.1) ≤ (n : ℤ) - 1 :=
    coord_room hn ⟨hw.1, hw.2.1⟩ ⟨hb.1, hb.2.1⟩
  have hy : (dy : ℤ) + min bk.2 ((n : ℤ) - 1 - bk.2) ≤ (n : ℤ) - 1 :=
    coord_room hn ⟨hw.2.2.1, hw.2.2.2⟩ ⟨hb.2.2.1, hb.2.2.2⟩
  have hex : (ex : ℤ) = min bk.1 ((n : ℤ) - 1 - bk.1) :=
    cast_toNat_edge hn hb.1 hb.2.1
  have hey : (ey : ℤ) = min bk.2 ((n : ℤ) - 1 - bk.2) :=
    cast_toNat_edge hn hb.2.2.1 hb.2.2.2
  have hdx : dx + ex ≤ n - 1 := by
    have : ((dx + ex : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, hex, hnx]; exact hx
    exact Nat.cast_le.mp this
  have hdy : dy + ey ≤ n - 1 := by
    have : ((dy + ey : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, hey, hnx]; exact hy
    exact Nat.cast_le.mp this
  have hsum : max dx dy + min ex ey ≤ n - 1 := by
    by_cases hxy : ex ≤ ey
    · rw [min_eq_left hxy]
      have hsplit : max dx dy + ex = max (dx + ex) (dy + ex) := by
        cases le_total dx dy with
        | inl hle => rw [max_eq_right hle, max_eq_right (Nat.add_le_add_right hle ex)]
        | inr hle => rw [max_eq_left hle, max_eq_left (Nat.add_le_add_right hle ex)]
      rw [hsplit]
      exact max_le hdx (le_trans (Nat.add_le_add_left hxy dy) hdy)
    · have hxy' : ey ≤ ex := by omega
      rw [min_eq_right hxy']
      have hsplit : max dx dy + ey = max (dx + ey) (dy + ey) := by
        cases le_total dx dy with
        | inl hle => rw [max_eq_right hle, max_eq_right (Nat.add_le_add_right hle ey)]
        | inr hle => rw [max_eq_left hle, max_eq_left (Nat.add_le_add_right hle ey)]
      rw [hsplit]
      exact max_le (le_trans (Nat.add_le_add_left hxy' dx) hdx) hdy
  exact hsum

lemma loose_le {n s : ℕ} (hn : 8 < n) (hs : s ≤ n - 2) :
    s + (n + 1) / 2 - 1 ≤ 2 * n - 3 - n / 2 := by omega

lemma tight_le {n s : ℕ} (hn : 8 < n) (hs : s = n - 1) :
    s + (n + 1) / 2 - 2 ≤ 2 * n - 3 - n / 2 := by omega

lemma win_mono {n k1 k2 : ℕ} {wk q bk : ℤ × ℤ} (h : k1 ≤ k2) :
    Win n k1 wk q bk → Win n k2 wk q bk := by
  induction k1 generalizing k2 wk q bk with
  | zero => intro hw; exact False.elim hw
  | succ k ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro ⟨wk', q', hm, hns, hrep⟩
      refine ⟨wk', q', hm, hns, fun b hb => ?_⟩
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨hne, ih (by omega) hw⟩

lemma not_attacked_witness {n : ℕ} (hn : 8 < n) :
    ¬ Attacked (0, 0) (1, 0) (((n + 1) / 2 : ℤ), ((n + 1) / 2 : ℤ)) := by
  intro h
  rcases h with ⟨d, hd, k, hk, heq, _⟩
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hm : (5 : ℤ) ≤ ((n + 1) / 2 : ℤ) := by
    have : (5 : ℕ) ≤ (n + 1) / 2 := by omega
    exact_mod_cast this
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp at hx hy
    omega

lemma witness_start {n : ℕ} (hn : 8 < n) :
    Start n (0, 0) (1, 0) (((n + 1) / 2 : ℤ), ((n + 1) / 2 : ℤ)) := by
  have hmlo : (5 : ℕ) ≤ (n + 1) / 2 := by omega
  have hmhi : (n + 1) / 2 < n := by omega
  have hmInt : (5 : ℤ) ≤ ((n + 1) / 2 : ℤ) := by exact_mod_cast hmlo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, not_attacked_witness hn⟩
  · exact ⟨by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega, by omega⟩
  · change 0 ≤ ((n + 1) / 2 : ℤ) ∧ ((n + 1) / 2 : ℤ) < n ∧
      0 ≤ ((n + 1) / 2 : ℤ) ∧ ((n + 1) / 2 : ℤ) < n
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hmhi, Int.natCast_nonneg _, by exact_mod_cast hmhi⟩
  · intro h
    have h1 := congrArg Prod.fst h
    dsimp at h1
    omega
  · intro h
    have h2 := congrArg Prod.snd h
    dsimp at h2
    omega
  · intro h
    have h1 := congrArg Prod.fst h
    dsimp at h1
    omega
  · intro h
    have hx := h.2.1
    rw [abs_le] at hx
    dsimp at hx
    omega

lemma bound_cast (n : ℕ) (hn : 8 < n) :
    ((2 * n - 3 - n / 2 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 - ((n / 2 : ℕ) : ℤ) := by
  have h3 : 3 ≤ 2 * n := by omega
  have hdiv : n / 2 ≤ 2 * n - 3 := by omega
  rw [Nat.cast_sub hdiv, Nat.cast_sub h3]
  push_cast
  rfl

/-- Quiet starts that are wins at all are wins within `L(n)`. -/
lemma within_L {n k : ℕ} {wk q bk : ℤ × ℤ} (h2 : H2) (hn : 8 < n)
    (hs : Start n wk q bk) (hk : Win n k wk q bk) :
    Win n (2 * n - 3 - n / 2) wk q bk := by
  let s := max (Int.natAbs (wk.1 - bk.1)) (Int.natAbs (wk.2 - bk.2)) +
    min (min (Int.toNat bk.1) (Int.toNat ((n : ℤ) - 1 - bk.1)))
      (min (Int.toNat bk.2) (Int.toNat ((n : ℤ) - 1 - bk.2)))
  have hsle : s ≤ n - 1 := cheb_edge_le (by omega) hs.1 hs.2.2.1
  obtain ⟨hloose, htight⟩ := h2 n hn wk q bk k hs hk
  by_cases ht : s = n - 1
  · exact win_mono (tight_le hn ht) (htight ht)
  · have hlt : s ≤ n - 2 := by
      have hsle' := hsle
      omega
    exact win_mono (loose_le hn hlt) hloose

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225551.main := by
  intro h1 h2 n hn
  let L : ℕ := 2 * n - 3 - n / 2
  have hL : (L : ℤ) = 2 * (n : ℤ) - 3 - ((n / 2 : ℕ) : ℤ) := bound_cast n hn
  obtain ⟨hw0, hnw0⟩ := h1 n hn
  have hs0 := witness_start hn
  let S : Set ℕ := {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}
  have hmem : L ∈ S := by
    refine ⟨(0, 0), (1, 0), (((n + 1) / 2 : ℤ), ((n + 1) / 2 : ℤ)), hs0, hw0, ?_⟩
    intro j hj
    by_contra hlt
    have hjLe : j ≤ L - 1 := by
      have hLpos : 1 ≤ L := by omega
      omega
    exact hnw0 (win_mono hjLe hj)
  have hbdd : ∀ k ∈ S, k ≤ L := by
    rintro k ⟨wk, q, bk, hs, hwk, hmin⟩
    exact hmin (within_L h2 hn hs hwk)
  have hsup : sSup S = L :=
    le_antisymm (csSup_le ⟨L, hmem⟩ hbdd) (le_csSup ⟨L, hbdd⟩ hmem)
  have ha : a n = L := by
    unfold a
    exact hsup
  rw [ha]
  exact hL

end OMA.R_oeis_a225551_R1
