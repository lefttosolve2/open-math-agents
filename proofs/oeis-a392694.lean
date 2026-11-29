import OMAStatements.S_oeis_a392694
import Mathlib

/-!
Proof of OEIS A392694: for every `n : ℕ`, the number of reversed integer partitions of `n`
(sorted weakly increasing) whose 0-based partial alternating sums are weakly increasing
equals the number of partitions of `n` into distinct parts.

We establish an explicit bijection with `Nat.Partition.odds n` (partitions of `n` into odd
parts) via weakly increasing lists of positive integers `a = [a₁, ..., aₖ]`, and conclude
by Euler's theorem `Nat.Partition.card_odds_eq_card_distincts`.
-/

namespace OMA.A392694Proof

open OMA.S_oeis_a392694

/-- Reconstruct a partition's sorted part list from its 0-based partial alternating sums:
`reconstructAux prev [a₁, a₂, ...] = [a₁ + prev, a₂ + a₁, ...]`. -/
def reconstructAux (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + prev) :: reconstructAux a as

def reconstruct (a : List ℕ) : List ℕ :=
  reconstructAux 0 a

lemma pas0Aux_reconstructAux (prev : ℕ) :
    ∀ a : List ℕ, pas0Aux (prev : ℤ) (reconstructAux prev a) = a.map (fun x : ℕ => (x : ℤ))
  | [] => rfl
  | x :: xs => by
    simp only [reconstructAux, pas0Aux, List.map_cons]
    have h : ((x + prev : ℕ) : ℤ) - (prev : ℤ) = (x : ℤ) := by omega
    rw [h, pas0Aux_reconstructAux x xs]

lemma reconstructAux_pas0Aux_toNat (prev : ℕ) :
    ∀ q : List ℕ, (∀ z ∈ pas0Aux (prev : ℤ) q, 0 ≤ z) →
      reconstructAux prev ((pas0Aux (prev : ℤ) q).map Int.toNat) = q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [pas0Aux, List.map_cons, reconstructAux] at h ⊢
    have h0 : 0 ≤ (x : ℤ) - (prev : ℤ) := h _ List.mem_cons_self
    have htail : ∀ z ∈ pas0Aux ((x : ℤ) - (prev : ℤ)) xs, 0 ≤ z :=
      fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hnat : ((x : ℤ) - (prev : ℤ)).toNat + prev = x := by omega
    have hcoe : ((((x : ℤ) - (prev : ℤ)).toNat : ℕ) : ℤ) = (x : ℤ) - (prev : ℤ) := by omega
    rw [hnat]
    congr 1
    rw [← hcoe] at htail ⊢
    exact reconstructAux_pas0Aux_toNat _ xs htail

lemma pas0_reconstruct (a : List ℕ) :
    pas0 (reconstruct a) = a.map (fun x : ℕ => (x : ℤ)) :=
  pas0Aux_reconstructAux 0 a

lemma reconstruct_pas0_toNat (q : List ℕ) (h : ∀ z ∈ pas0 q, 0 ≤ z) :
    reconstruct ((pas0 q).map Int.toNat) = q :=
  reconstructAux_pas0Aux_toNat 0 q h

lemma reconstructAux_lower_bound (m : ℕ) :
    ∀ (b : ℕ) (l : List ℕ), m ≤ b → (∀ u ∈ l, m ≤ u) →
      ∀ w ∈ reconstructAux b l, m + m ≤ w
  | _, [], _, _, _, hw => by simp [reconstructAux] at hw
  | b, y :: ys, hmb, hl, w, hw => by
    simp only [reconstructAux, List.mem_cons] at hw
    have hmy : m ≤ y := hl y List.mem_cons_self
    rcases hw with rfl | hw
    · omega
    · exact reconstructAux_lower_bound m y ys hmy (fun u hu => hl u (List.mem_cons_of_mem _ hu)) w hw

lemma pairwise_reconstructAux :
    ∀ (prev : ℕ) (a : List ℕ), (prev :: a).Pairwise (· ≤ ·) →
      (reconstructAux prev a).Pairwise (· ≤ ·)
  | _, [], _ => List.Pairwise.nil
  | prev, x :: xs, h => by
    rw [List.pairwise_cons] at h
    rcases h with ⟨hprev, hxxs⟩
    rw [List.pairwise_cons] at hxxs
    rcases hxxs with ⟨hxs_ge, hxs_pw⟩
    simp only [reconstructAux, List.pairwise_cons]
    refine ⟨?_, pairwise_reconstructAux x xs (List.pairwise_cons.mpr ⟨hxs_ge, hxs_pw⟩)⟩
    intro w hw
    have hpx : prev ≤ x := hprev x List.mem_cons_self
    have hxx : x + x ≤ w := reconstructAux_lower_bound x x xs le_rfl hxs_ge w hw
    omega

lemma reconstructAux_pos :
    ∀ (prev : ℕ) (a : List ℕ), (∀ u ∈ a, 0 < u) → ∀ w ∈ reconstructAux prev a, 0 < w
  | _, [], _, _, hw => by simp [reconstructAux] at hw
  | prev, x :: xs, h, w, hw => by
    simp only [reconstructAux, List.mem_cons] at hw
    rcases hw with rfl | hw
    · have := h x List.mem_cons_self; omega
    · exact reconstructAux_pos x xs (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw

/-- Map a weakly increasing list `a = [a₁, ..., aₖ]` to the multiset of odd parts
with `a₁ - prev` copies of `2k - 1`, `a₂ - a₁` copies of `2k - 3`, etc. -/
def toOddMultisetAux (prev : ℕ) : List ℕ → Multiset ℕ
  | [] => 0
  | x :: xs => Multiset.replicate (x - prev) (2 * xs.length + 1) + toOddMultisetAux x xs

def toOddMultiset (a : List ℕ) : Multiset ℕ :=
  toOddMultisetAux 0 a

lemma toOddMultisetAux_odd :
    ∀ (prev : ℕ) (a : List ℕ) (z : ℕ), z ∈ toOddMultisetAux prev a → Odd z
  | _, [], _, hz => by simp [toOddMultisetAux] at hz
  | prev, x :: xs, z, hz => by
    simp only [toOddMultisetAux, Multiset.mem_add, Multiset.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | hz
    · exact ⟨xs.length, rfl⟩
    · exact toOddMultisetAux_odd x xs z hz

lemma toOddMultisetAux_lt :
    ∀ (prev : ℕ) (a : List ℕ) (z : ℕ), z ∈ toOddMultisetAux prev a → z < 2 * a.length + 1
  | _, [], _, hz => by simp [toOddMultisetAux] at hz
  | prev, x :: xs, z, hz => by
    simp only [toOddMultisetAux, Multiset.mem_add, Multiset.mem_replicate, List.length_cons] at hz ⊢
    rcases hz with ⟨_, rfl⟩ | hz
    · omega
    · have := toOddMultisetAux_lt x xs z hz; omega

lemma toOddMultisetAux_sum :
    ∀ (prev x : ℕ) (xs : List ℕ), (prev :: x :: xs).Pairwise (· ≤ ·) →
      (toOddMultisetAux prev (x :: xs)).sum + (2 * xs.length + 1) * prev =
        (reconstruct (x :: xs)).sum
  | prev, x, [], h => by
    rw [List.pairwise_cons] at h
    have hpx : prev ≤ x := h.1 x List.mem_cons_self
    simp only [toOddMultisetAux, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_zero,
      List.length_nil, smul_eq_mul, reconstruct, reconstructAux, List.sum_cons, List.sum_nil]
    omega
  | prev, x, y :: ys, h => by
    rw [List.pairwise_cons] at h
    have hpx : prev ≤ x := h.1 x List.mem_cons_self
    have ih := toOddMultisetAux_sum x y ys h.2
    simp only [toOddMultisetAux, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      List.length_cons, reconstruct, reconstructAux, List.sum_cons] at ih ⊢
    have hmul : (x - prev) * (2 * (ys.length + 1) + 1) + (2 * (ys.length + 1) + 1) * prev =
        2 * x + (2 * ys.length + 1) * x := by
      have : (x - prev) * (2 * ys.length + 3) + (2 * ys.length + 3) * prev =
          x * (2 * ys.length + 3) := by
        rw [mul_comm (2 * ys.length + 3) prev, ← Nat.add_mul, Nat.sub_add_cancel hpx]
      linarith
    linarith

lemma toOddMultiset_sum (a : List ℕ) (h : a.Pairwise (· ≤ ·)) :
    (toOddMultiset a).sum = (reconstruct a).sum := by
  cases a with
  | nil => rfl
  | cons x xs =>
    have h0 : (0 :: x :: xs).Pairwise (· ≤ ·) :=
      List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, h⟩
    have := toOddMultisetAux_sum 0 x xs h0
    simpa [toOddMultiset] using this

/-- Maximum `r + 1` such that `2 * r + 1 ∈ m` (0 if `m = 0`). -/
def maxOddIdx (m : Multiset ℕ) : ℕ :=
  (m.map (fun x => x / 2 + 1)).fold max 0

lemma le_fold_max_of_mem {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ s.fold max 0 := by
  induction s using Multiset.induction with
  | empty => simp at ha
  | cons b t ih =>
    rw [Multiset.fold_cons_left]
    rw [Multiset.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih ha) (le_max_right _ _)

lemma le_maxOddIdx_of_mem {m : Multiset ℕ} {x : ℕ} (hx : x ∈ m) :
    x / 2 + 1 ≤ maxOddIdx m :=
  le_fold_max_of_mem (Multiset.mem_map_of_mem _ hx)

lemma maxOddIdx_le {m : Multiset ℕ} {k : ℕ} (hk : ∀ x ∈ m, x / 2 + 1 ≤ k) :
    maxOddIdx m ≤ k := by
  unfold maxOddIdx
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.fold_cons_left]
    exact max_le (hk a (Multiset.mem_cons_self _ _))
      (ih (fun x hx => hk x (Multiset.mem_cons_of_mem hx)))

lemma exists_mem_maxOddIdx {m : Multiset ℕ} (hpos : 0 < maxOddIdx m) :
    ∃ x ∈ m, x / 2 + 1 = maxOddIdx m := by
  unfold maxOddIdx at hpos ⊢
  induction m using Multiset.induction with
  | empty => simp at hpos
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.fold_cons_left] at hpos ⊢
    by_cases hle : (t.map (fun x => x / 2 + 1)).fold max 0 ≤ a / 2 + 1
    · rw [max_eq_left hle]
      exact ⟨a, Multiset.mem_cons_self _ _, rfl⟩
    · push Not at hle
      rw [max_eq_right (le_of_lt hle)]
      have htpos : 0 < (t.map (fun x => x / 2 + 1)).fold max 0 := by omega
      rcases ih htpos with ⟨x, hx, hxeq⟩
      exact ⟨x, Multiset.mem_cons_of_mem hx, hxeq⟩

lemma maxOddIdx_toOddMultiset (a : List ℕ) (hpos : ∀ x ∈ a, 0 < x) :
    maxOddIdx (toOddMultiset a) = a.length := by
  cases a with
  | nil => simp [toOddMultiset, toOddMultisetAux, maxOddIdx]
  | cons x xs =>
    apply le_antisymm
    · apply maxOddIdx_le
      intro z hz
      have hlt := toOddMultisetAux_lt 0 (x :: xs) z hz
      rcases toOddMultisetAux_odd 0 (x :: xs) z hz with ⟨t, rfl⟩
      simp only [List.length_cons] at hlt ⊢
      omega
    · have hx : 0 < x := hpos x List.mem_cons_self
      have hmem : 2 * xs.length + 1 ∈ toOddMultiset (x :: xs) := by
        simp only [toOddMultiset, toOddMultisetAux, Multiset.mem_add, Multiset.mem_replicate]
        left
        exact ⟨by omega, trivial⟩
      have hle := le_maxOddIdx_of_mem hmem
      simp only [List.length_cons]
      omega

/-- Inverse of `toOddMultiset`: builds `[c_{k-1}, ..., c_0]` where `c_r` is the number of
elements of `m` that are `≥ 2 * r + 1`. -/
def fromOddAux (m : Multiset ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (m.filter (2 * k + 1 ≤ ·)).card :: fromOddAux m k

def fromOddMultiset (m : Multiset ℕ) : List ℕ :=
  fromOddAux m (maxOddIdx m)

lemma fromOddAux_length (m : Multiset ℕ) : ∀ k, (fromOddAux m k).length = k
  | 0 => rfl
  | k + 1 => by simp [fromOddAux, fromOddAux_length m k]

lemma fromOddAux_mem (m : Multiset ℕ) :
    ∀ (k x : ℕ), x ∈ fromOddAux m k ↔ ∃ r < k, x = (m.filter (2 * r + 1 ≤ ·)).card
  | 0, x => by simp [fromOddAux]
  | k + 1, x => by
    simp only [fromOddAux, List.mem_cons, fromOddAux_mem m k]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · exact Or.inr ⟨r, hr, rfl⟩
      · exact Or.inl rfl

lemma fromOddAux_pairwise (m : Multiset ℕ) : ∀ k, (fromOddAux m k).Pairwise (· ≤ ·)
  | 0 => List.Pairwise.nil
  | k + 1 => by
    rw [fromOddAux, List.pairwise_cons]
    refine ⟨?_, fromOddAux_pairwise m k⟩
    intro y hy
    rw [fromOddAux_mem] at hy
    rcases hy with ⟨r, hr, rfl⟩
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

lemma fromOddMultiset_pos (m : Multiset ℕ) (hodd : ∀ x ∈ m, Odd x) :
    ∀ u ∈ fromOddMultiset m, 0 < u := by
  intro u hu
  rw [fromOddMultiset, fromOddAux_mem] at hu
  rcases hu with ⟨r, hr, rfl⟩
  have hpos : 0 < maxOddIdx m := Nat.zero_lt_of_lt hr
  rcases exists_mem_maxOddIdx hpos with ⟨y, hy, hyeq⟩
  rcases hodd y hy with ⟨t, rfl⟩
  have hge : 2 * r + 1 ≤ 2 * t + 1 := by omega
  have hmem : 2 * t + 1 ∈ m.filter (2 * r + 1 ≤ ·) :=
    Multiset.mem_filter.mpr ⟨hy, hge⟩
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem⟩

lemma fromOddAux_add_replicate (d : ℕ) (m : Multiset ℕ) :
    ∀ k j, k ≤ j →
      fromOddAux (Multiset.replicate d (2 * j + 1) + m) k = (fromOddAux m k).map (· + d)
  | 0, _, _ => rfl
  | k + 1, j, hkj => by
    simp only [fromOddAux, List.map_cons, Multiset.filter_add, Multiset.card_add]
    have hrep : ((Multiset.replicate d (2 * j + 1)).filter (2 * k + 1 ≤ ·)).card = d := by
      rw [Multiset.filter_eq_self.mpr]
      · exact Multiset.card_replicate d _
      · intro z hz
        rw [Multiset.mem_replicate] at hz
        omega
    rw [hrep, add_comm d, fromOddAux_add_replicate d m k j (by omega)]

lemma fromOddAux_toOddMultisetAux :
    ∀ (prev : ℕ) (a : List ℕ), (prev :: a).Pairwise (· ≤ ·) →
      fromOddAux (toOddMultisetAux prev a) a.length = a.map (· - prev)
  | _, [], _ => rfl
  | prev, x :: xs, h => by
    rw [List.pairwise_cons] at h
    rcases h with ⟨hprev, hxxs⟩
    have hpx : prev ≤ x := hprev x List.mem_cons_self
    simp only [toOddMultisetAux, List.length_cons, fromOddAux, List.map_cons]
    congr 1
    · rw [Multiset.filter_add, Multiset.card_add]
      have h1 : ((Multiset.replicate (x - prev) (2 * xs.length + 1)).filter
          (2 * xs.length + 1 ≤ ·)).card = x - prev := by
        rw [Multiset.filter_eq_self.mpr]
        · exact Multiset.card_replicate _ _
        · intro z hz; rw [Multiset.mem_replicate] at hz; omega
      have h2 : ((toOddMultisetAux x xs).filter (2 * xs.length + 1 ≤ ·)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro z hz
        have := toOddMultisetAux_lt x xs z hz
        omega
      rw [h1, h2, add_zero]
    · rw [fromOddAux_add_replicate (x - prev) (toOddMultisetAux x xs) xs.length xs.length le_rfl]
      rw [fromOddAux_toOddMultisetAux x xs hxxs, List.map_map]
      apply List.map_congr_left
      intro y hy
      have hxy : x ≤ y := (List.pairwise_cons.mp hxxs).1 y hy
      simp only [Function.comp_apply]
      omega

lemma fromOddMultiset_toOddMultiset (a : List ℕ) (hpw : a.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ a, 0 < x) :
    fromOddMultiset (toOddMultiset a) = a := by
  rw [fromOddMultiset, maxOddIdx_toOddMultiset a hpos]
  have h0 : (0 :: a).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hpw⟩
  simpa [toOddMultiset] using fromOddAux_toOddMultisetAux 0 a h0

lemma card_filter_sub_card_filter_eq_count (m : Multiset ℕ) (hodd : ∀ x ∈ m, Odd x) (k : ℕ) :
    (m.filter (2 * k + 1 ≤ ·)).card - (m.filter (2 * (k + 1) + 1 ≤ ·)).card =
      m.count (2 * k + 1) := by
  have hsplit : m.filter (2 * k + 1 ≤ ·) =
      Multiset.replicate (m.count (2 * k + 1)) (2 * k + 1) + m.filter (2 * (k + 1) + 1 ≤ ·) := by
    ext z
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_replicate]
    by_cases hz : z = 2 * k + 1
    · subst hz; simp
    · by_cases hm : z ∈ m
      · rcases hodd z hm with ⟨t, rfl⟩
        have hne : t ≠ k := fun h => hz (by omega)
        split_ifs <;> omega
      · rw [Multiset.count_eq_zero.mpr hm]
        simp [Ne.symm hz]
  have hcard := congr_arg Multiset.card hsplit
  simp only [Multiset.card_add, Multiset.card_replicate] at hcard
  omega

lemma toOddMultisetAux_fromOddAux (m : Multiset ℕ) (hodd : ∀ x ∈ m, Odd x) :
    ∀ k, toOddMultisetAux (m.filter (2 * k + 1 ≤ ·)).card (fromOddAux m k) =
      m.filter (· < 2 * k + 1)
  | 0 => by
    simp only [fromOddAux, toOddMultisetAux]
    symm
    rw [Multiset.filter_eq_nil]
    intro z hz
    rcases hodd z hz with ⟨t, rfl⟩
    omega
  | k + 1 => by
    simp only [fromOddAux, toOddMultisetAux, fromOddAux_length]
    rw [card_filter_sub_card_filter_eq_count m hodd k, toOddMultisetAux_fromOddAux m hodd k]
    ext z
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, Multiset.count_filter]
    by_cases hz : z = 2 * k + 1
    · subst hz; simp
    · by_cases hm : z ∈ m
      · rcases hodd z hm with ⟨t, rfl⟩
        have hne : t ≠ k := fun h => hz (by omega)
        split_ifs <;> omega
      · rw [Multiset.count_eq_zero.mpr hm]
        simp [Ne.symm hz]

lemma toOddMultiset_fromOddMultiset (m : Multiset ℕ) (hodd : ∀ x ∈ m, Odd x) :
    toOddMultiset (fromOddMultiset m) = m := by
  have hlt : ∀ z ∈ m, z < 2 * maxOddIdx m + 1 := by
    intro z hz
    have hle := le_maxOddIdx_of_mem hz
    rcases hodd z hz with ⟨t, rfl⟩
    omega
  have h0 : (m.filter (2 * maxOddIdx m + 1 ≤ ·)).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro z hz
    have := hlt z hz
    omega
  rw [toOddMultiset, fromOddMultiset, ← h0, toOddMultisetAux_fromOddAux m hodd (maxOddIdx m)]
  exact Multiset.filter_eq_self.mpr hlt

lemma sort_of_pairwise (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (l : Multiset ℕ).sort (· ≤ ·) = l := by
  have hperm : ((l : Multiset ℕ).sort (· ≤ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort (l : Multiset ℕ) (· ≤ ·)) h

lemma mem_odds_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.odds n ↔ ∀ z ∈ p.parts, Odd z := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.not_even_iff_odd]

/-- Explicit bijection between partitions of `n` counted by A392694 and partitions of `n`
into odd parts. -/
def equivOdds (n : ℕ) :
    { p : Nat.Partition n // (0 :: pas0 (p.parts.sort (· ≤ ·))).Pairwise (· ≤ ·) } ≃
      { p : Nat.Partition n // p ∈ Nat.Partition.odds n } where
  toFun p :=
    let q := p.1.parts.sort (· ≤ ·)
    let a := (pas0 q).map Int.toNat
    have hpw0 : (0 :: pas0 q).Pairwise (· ≤ ·) := p.2
    have hnonneg : ∀ z ∈ pas0 q, 0 ≤ z := (List.pairwise_cons.mp hpw0).1
    have hpw_pas : (pas0 q).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw0).2
    have hpw_a : a.Pairwise (· ≤ ·) := hpw_pas.map Int.toNat (fun _ _ h => Int.toNat_le_toNat h)
    have hrec : reconstruct a = q := reconstruct_pas0_toNat q hnonneg
    have hsum : (toOddMultiset a).sum = n := by
      rw [toOddMultiset_sum a hpw_a, hrec]
      have hcoe : (q : Multiset ℕ) = p.1.parts := Multiset.sort_eq p.1.parts (· ≤ ·)
      rw [← Multiset.sum_coe, hcoe, p.1.parts_sum]
    have hodd : ∀ z ∈ toOddMultiset a, Odd z := toOddMultisetAux_odd 0 a
    ⟨⟨toOddMultiset a, fun {i} hi => by
        rcases hodd i hi with ⟨t, rfl⟩
        omega, hsum⟩,
      mem_odds_iff.mpr hodd⟩
  invFun p :=
    have hodd : ∀ z ∈ p.1.parts, Odd z := mem_odds_iff.mp p.2
    let a := fromOddMultiset p.1.parts
    have hpw_a : a.Pairwise (· ≤ ·) := fromOddAux_pairwise p.1.parts (maxOddIdx p.1.parts)
    have hpos_a : ∀ u ∈ a, 0 < u := fromOddMultiset_pos p.1.parts hodd
    let q := reconstruct a
    have hpw_q : q.Pairwise (· ≤ ·) :=
      pairwise_reconstructAux 0 a (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hpw_a⟩)
    have hsum_q : (q : Multiset ℕ).sum = n := by
      rw [Multiset.sum_coe, ← toOddMultiset_sum a hpw_a,
        toOddMultiset_fromOddMultiset p.1.parts hodd, p.1.parts_sum]
    have hpos_q : ∀ {i : ℕ}, i ∈ (q : Multiset ℕ) → 0 < i := fun {i} hi =>
      reconstructAux_pos 0 a hpos_a i (Multiset.mem_coe.mp hi)
    ⟨⟨(q : Multiset ℕ), hpos_q, hsum_q⟩, by
      change (0 :: pas0 ((q : Multiset ℕ).sort (· ≤ ·))).Pairwise (· ≤ ·)
      rw [sort_of_pairwise q hpw_q, pas0_reconstruct a, List.pairwise_cons]
      refine ⟨fun z hz => ?_, hpw_a.map (fun x : ℕ => (x : ℤ)) (fun _ _ h => Int.ofNat_le.mpr h)⟩
      rw [List.mem_map] at hz
      rcases hz with ⟨u, _, rfl⟩
      exact Int.natCast_nonneg u⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp only
    set q := p.1.parts.sort (· ≤ ·) with hq_def
    set a := (pas0 q).map Int.toNat
    have hpw0 : (0 :: pas0 q).Pairwise (· ≤ ·) := p.2
    have hnonneg : ∀ z ∈ pas0 q, 0 ≤ z := (List.pairwise_cons.mp hpw0).1
    have hpw_pas : (pas0 q).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw0).2
    have hpw_a : a.Pairwise (· ≤ ·) := hpw_pas.map Int.toNat (fun _ _ h => Int.toNat_le_toNat h)
    have hpos_a : ∀ u ∈ a, 0 < u := by
      cases hq : q with
      | nil => simp [a, hq, pas0, pas0Aux]
      | cons q1 qs =>
        have hq1_pos : 0 < q1 := p.1.parts_pos (by
          rw [← Multiset.mem_sort (· ≤ ·), ← hq_def, hq]
          exact List.mem_cons_self)
        have ha : a = q1 :: (pas0Aux (q1 : ℤ) qs).map Int.toNat := by
          simp [a, hq, pas0, pas0Aux]
        intro u hu
        rw [ha] at hu hpw_a
        rw [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hq1_pos
        · have := (List.pairwise_cons.mp hpw_a).1 u hu
          omega
    rw [fromOddMultiset_toOddMultiset a hpw_a hpos_a, reconstruct_pas0_toNat q hnonneg]
    exact Multiset.sort_eq p.1.parts (· ≤ ·)
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp only
    have hodd : ∀ z ∈ p.1.parts, Odd z := mem_odds_iff.mp p.2
    set a := fromOddMultiset p.1.parts
    have hpw_a : a.Pairwise (· ≤ ·) := fromOddAux_pairwise p.1.parts (maxOddIdx p.1.parts)
    have hpw_q : (reconstruct a).Pairwise (· ≤ ·) :=
      pairwise_reconstructAux 0 a (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hpw_a⟩)
    rw [sort_of_pairwise (reconstruct a) hpw_q, pas0_reconstruct a, List.map_map]
    have hmap : List.map (Int.toNat ∘ fun x : ℕ => (x : ℤ)) a = a := by
      simp [Function.comp_def]
    rw [hmap]
    exact toOddMultiset_fromOddMultiset p.1.parts hodd

theorem main_proof : ∀ n : ℕ, a392694Count n = (Nat.Partition.distincts n).card := by
  intro n
  unfold a392694Count
  rw [Nat.card_congr (equivOdds n), Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.Partition.card_odds_eq_card_distincts]

end OMA.A392694Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a392694.main :=
  OMA.A392694Proof.main_proof
