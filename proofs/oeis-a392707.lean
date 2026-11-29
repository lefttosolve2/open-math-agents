import OMAStatements.S_oeis_a392707
import Mathlib

/-!
# Proof of OEIS A392707 = A053251

We establish a direct bijection between the partitions counted by `a392707Count n` and those
counted by `a053251Count n` via positive integer lists `d` of weighted sum `oddWeight d = n`:

1. From `d = [d₁, ..., dₖ]` with all `dᵢ > 0`, taking prefix sums `a = prefSums 0 d` gives a
   strictly increasing positive list `0 < a₁ < ... < aₖ`, and taking adjacent sums
   `q = pairSums 0 a` gives a strictly increasing positive list with `pas0 q = a` and
   `q.sum = oddWeight d = n`.
2. From the same list `d`, placing `dᵢ` copies of the odd part `2 * (k - i) + 1` produces a
   partition of `n` into odd parts such that all smaller positive odd numbers also occur.

Composing the two equivalences and applying `Nat.card_congr` yields the theorem.
-/

namespace OMA.A392707Proof

open OMA.S_oeis_a392707

/-- Prefix sums starting from `acc`: `prefSums acc [d₁, d₂, ...] = [acc + d₁, acc + d₁ + d₂, ...]`. -/
def prefSums (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (acc + x) :: prefSums (acc + x) xs

/-- Adjacent differences starting from `prev`: `diffs prev [a₁, a₂, ...] = [a₁ - prev, a₂ - a₁, ...]`. -/
def diffs (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - prev) :: diffs x xs

/-- Adjacent sums starting from `prev`: `pairSums prev [a₁, a₂, ...] = [prev + a₁, a₁ + a₂, ...]`. -/
def pairSums (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (prev + x) :: pairSums x xs

/-- Odd-weighted sum `∑ dᵢ * (2 * (k - i) + 1)`. -/
def oddWeight : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * (2 * xs.length + 1) + oddWeight xs

/-- Multiset with `dᵢ` copies of `2 * (k - i) + 1`. -/
def oddMultiset : List ℕ → Multiset ℕ
  | [] => 0
  | x :: xs => Multiset.replicate x (2 * xs.length + 1) + oddMultiset xs

/-- Recover the list of multiplicities of `2 * k - 1, ..., 3, 1` from a multiset `s`. -/
def fromOddMultiset (s : Multiset ℕ) : List ℕ :=
  (List.range s.toFinset.card).reverse.map fun j => s.count (2 * j + 1)

lemma prefSums_add (acc δ : ℕ) (d : List ℕ) :
    prefSums (acc + δ) d = (prefSums acc d).map (· + δ) := by
  induction d generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [prefSums, List.map_cons]
    have h : acc + δ + x = acc + x + δ := by omega
    rw [h, ih (acc + x)]

lemma pairSums_map_add (prev δ : ℕ) (a : List ℕ) :
    pairSums (prev + δ) (a.map (· + δ)) = (pairSums prev a).map (· + 2 * δ) := by
  induction a generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, pairSums]
    have h : prev + δ + (x + δ) = prev + x + 2 * δ := by omega
    rw [h, ih x]

lemma prefSums_length (acc : ℕ) (d : List ℕ) : (prefSums acc d).length = d.length := by
  induction d generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [prefSums, ih]

lemma pairSums_length (prev : ℕ) (a : List ℕ) : (pairSums prev a).length = a.length := by
  induction a generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [pairSums, ih]

lemma sum_map_add (l : List ℕ) (c : ℕ) : (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

lemma sum_pairSums_prefSums (d : List ℕ) : (pairSums 0 (prefSums 0 d)).sum = oddWeight d := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp only [prefSums, pairSums, oddWeight, List.sum_cons, zero_add]
    have h1 : prefSums x xs = (prefSums 0 xs).map (· + x) := by
      simpa using prefSums_add 0 x xs
    have h2 : pairSums x ((prefSums 0 xs).map (· + x)) =
        (pairSums 0 (prefSums 0 xs)).map (· + 2 * x) := by
      simpa using pairSums_map_add 0 x (prefSums 0 xs)
    rw [h1, h2, sum_map_add, ih, pairSums_length, prefSums_length]
    ring

lemma diffs_prefSums (prev : ℕ) (d : List ℕ) : diffs prev (prefSums prev d) = d := by
  induction d generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [prefSums, diffs, ih]

lemma prefSums_diffs {prev : ℕ} {a : List ℕ} (ha : (prev :: a).Pairwise (· < ·)) :
    prefSums prev (diffs prev a) = a := by
  induction a generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at ha
    have hlt : prev < x := ha.1 x (List.mem_cons_self ..)
    simp only [diffs, prefSums, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [ih ha.2]

lemma diffs_pos {prev : ℕ} {a : List ℕ} (ha : (prev :: a).Pairwise (· < ·)) :
    ∀ x ∈ diffs prev a, 0 < x := by
  induction a generalizing prev with
  | nil => simp [diffs]
  | cons x xs ih =>
    rw [List.pairwise_cons] at ha
    have hlt : prev < x := ha.1 x (List.mem_cons_self ..)
    intro y hy
    simp only [diffs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · exact ih ha.2 y hy

lemma pairwise_prefSums {prev : ℕ} {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) :
    (prev :: prefSums prev d).Pairwise (· < ·) := by
  induction d generalizing prev with
  | nil => simp [prefSums]
  | cons x xs ih =>
    have hx : 0 < x := hd x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hd y (List.mem_cons_of_mem _ hy)
    have htail := ih (prev := prev + x) hxs
    rw [prefSums, List.pairwise_cons]
    refine ⟨?_, htail⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have h1 := (List.pairwise_cons.mp htail).1 y hy
      omega

lemma lt_of_mem_pairSums {b prev : ℕ} {a : List ℕ} (hb : b ≤ prev)
    (ha : (prev :: a).Pairwise (· < ·)) :
    ∀ y ∈ pairSums prev a, b + prev < y := by
  induction a generalizing b prev with
  | nil => simp [pairSums]
  | cons x xs ih =>
    rw [List.pairwise_cons] at ha
    have hlt : prev < x := ha.1 x (List.mem_cons_self ..)
    intro y hy
    simp only [pairSums, List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · have h1 := ih (le_of_lt hlt) ha.2 y hy
      omega

lemma pairwise_pairSums {prev : ℕ} {a : List ℕ} (ha : (prev :: a).Pairwise (· < ·)) :
    (pairSums prev a).Pairwise (· ≤ ·) := by
  induction a generalizing prev with
  | nil => simp [pairSums]
  | cons x xs ih =>
    rw [List.pairwise_cons] at ha
    have hlt : prev < x := ha.1 x (List.mem_cons_self ..)
    rw [pairSums, List.pairwise_cons]
    exact ⟨fun y hy => le_of_lt (lt_of_mem_pairSums (le_of_lt hlt) ha.2 y hy), ih ha.2⟩

lemma pos_of_mem_pairSums {prev : ℕ} {a : List ℕ} (ha : (prev :: a).Pairwise (· < ·)) :
    ∀ y ∈ pairSums prev a, 0 < y := by
  intro y hy
  have h := lt_of_mem_pairSums (b := 0) (Nat.zero_le prev) ha y hy
  omega

lemma pas0Aux_pairSums (prev : ℕ) (a : List ℕ) :
    pas0Aux (prev : ℤ) (pairSums prev a) = a.map (Nat.cast : ℕ → ℤ) := by
  induction a generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairSums, pas0Aux, List.map_cons]
    have h : ((prev + x : ℕ) : ℤ) - (prev : ℤ) = (x : ℤ) := by push_cast; ring
    rw [h, ih x]

lemma pairSums_pas0Aux {acc : ℕ} {q : List ℕ}
    (hq : ((acc : ℤ) :: pas0Aux (acc : ℤ) q).Pairwise (· < ·)) :
    pairSums acc ((pas0Aux (acc : ℤ) q).map Int.toNat) = q ∧
      (acc :: (pas0Aux (acc : ℤ) q).map Int.toNat).Pairwise (· < ·) := by
  induction q generalizing acc with
  | nil => simp [pas0Aux, pairSums]
  | cons h t ih =>
    simp only [pas0Aux] at hq ⊢
    rw [List.pairwise_cons] at hq
    have hlt : (acc : ℤ) < (h : ℤ) - (acc : ℤ) := hq.1 _ (List.mem_cons_self ..)
    set x : ℕ := ((h : ℤ) - (acc : ℤ)).toNat
    have hx_cast : (x : ℤ) = (h : ℤ) - (acc : ℤ) := Int.toNat_of_nonneg (by omega)
    have hq' : ((x : ℤ) :: pas0Aux (x : ℤ) t).Pairwise (· < ·) := by
      simpa only [hx_cast] using hq.2
    obtain ⟨ih1, ih2⟩ := ih hq'
    constructor
    · simp only [List.map_cons, pairSums]
      have hadd : acc + x = h := by omega
      rw [show ((h : ℤ) - (acc : ℤ)).toNat = x from rfl, hadd, ← hx_cast, ih1]
    · simp only [List.map_cons, ← hx_cast]
      rw [List.pairwise_cons]
      refine ⟨?_, ih2⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have h1 := (List.pairwise_cons.mp ih2).1 y hy
        omega

lemma pas0_pairSums (a : List ℕ) : pas0 (pairSums 0 a) = a.map (Nat.cast : ℕ → ℤ) := by
  simpa [pas0] using pas0Aux_pairSums 0 a

lemma pairSums_pas0 {q : List ℕ} (hq : (0 :: pas0 q).Pairwise (· < ·)) :
    pairSums 0 ((pas0 q).map Int.toNat) = q ∧ (0 :: (pas0 q).map Int.toNat).Pairwise (· < ·) := by
  simpa [pas0] using pairSums_pas0Aux (acc := 0) (by simpa [pas0] using hq)

lemma oddMultiset_sum (d : List ℕ) : (oddMultiset d).sum = oddWeight d := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp [oddMultiset, oddWeight, ih]

lemma oddMultiset_mem_lt {d : List ℕ} {y : ℕ} (hy : y ∈ oddMultiset d) :
    Odd y ∧ y < 2 * d.length := by
  induction d with
  | nil => simp [oddMultiset] at hy
  | cons x xs ih =>
    simp only [oddMultiset, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | hy
    · exact ⟨⟨xs.length, rfl⟩, by simp; omega⟩
    · obtain ⟨ho, hlt⟩ := ih hy
      exact ⟨ho, by simp; omega⟩

lemma oddMultiset_mem_iff {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) (y : ℕ) :
    y ∈ oddMultiset d ↔ ∃ j < d.length, y = 2 * j + 1 := by
  induction d with
  | nil => simp [oddMultiset]
  | cons x xs ih =>
    have hx : 0 < x := hd x (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, 0 < z := fun z hz => hd z (List.mem_cons_of_mem _ hz)
    simp only [oddMultiset, Multiset.mem_add, Multiset.mem_replicate, ih hxs, List.length_cons]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨xs.length, Nat.lt_succ_self _, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl ⟨Nat.ne_of_gt hx, rfl⟩

lemma oddMultiset_toFinset {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) :
    (oddMultiset d).toFinset = (Finset.range d.length).image (fun j => 2 * j + 1) := by
  ext y
  simp [oddMultiset_mem_iff hd, eq_comm]

lemma oddMultiset_toFinset_card {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) :
    (oddMultiset d).toFinset.card = d.length := by
  rw [oddMultiset_toFinset hd, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

lemma count_oddMultiset_cons_self (x : ℕ) (xs : List ℕ) :
    (oddMultiset (x :: xs)).count (2 * xs.length + 1) = x := by
  simp only [oddMultiset, Multiset.count_add, Multiset.count_replicate_self]
  have hnot : 2 * xs.length + 1 ∉ oddMultiset xs := by
    intro h
    have := (oddMultiset_mem_lt h).2
    omega
  rw [Multiset.count_eq_zero.mpr hnot, add_zero]

lemma count_oddMultiset_cons_of_lt (x : ℕ) (xs : List ℕ) {j : ℕ} (hj : j < xs.length) :
    (oddMultiset (x :: xs)).count (2 * j + 1) = (oddMultiset xs).count (2 * j + 1) := by
  simp only [oddMultiset, Multiset.count_add]
  have hne : 2 * xs.length + 1 ≠ 2 * j + 1 := by omega
  rw [Multiset.count_replicate, if_neg hne, zero_add]

lemma fromOddMultiset_oddMultiset {d : List ℕ} (hd : ∀ x ∈ d, 0 < x) :
    fromOddMultiset (oddMultiset d) = d := by
  induction d with
  | nil => simp [fromOddMultiset, oddMultiset]
  | cons x xs ih =>
    have hxs : ∀ z ∈ xs, 0 < z := fun z hz => hd z (List.mem_cons_of_mem _ hz)
    simp only [fromOddMultiset, oddMultiset_toFinset_card hd, List.length_cons,
      List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, count_oddMultiset_cons_self]
    congr 1
    have hmap : (List.range xs.length).reverse.map
        (fun j => (oddMultiset (x :: xs)).count (2 * j + 1)) =
      (List.range xs.length).reverse.map (fun j => (oddMultiset xs).count (2 * j + 1)) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_reverse, List.mem_range] at hj
      exact count_oddMultiset_cons_of_lt x xs hj
    rw [hmap]
    simpa only [fromOddMultiset, oddMultiset_toFinset_card hxs] using ih hxs

lemma count_oddMultiset_range_reverse (f : ℕ → ℕ) (k m : ℕ) :
    (oddMultiset ((List.range k).reverse.map f)).count m =
      if ∃ j < k, m = 2 * j + 1 then f (m / 2) else 0 := by
  induction k with
  | zero => simp [oddMultiset]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, oddMultiset, List.length_map, List.length_reverse, List.length_range,
      Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hm : m = 2 * k + 1
    · subst hm
      have h1 : ¬ ∃ j < k, 2 * k + 1 = 2 * j + 1 := by rintro ⟨j, hj, h⟩; omega
      have h2 : ∃ j < k + 1, 2 * k + 1 = 2 * j + 1 := ⟨k, Nat.lt_succ_self _, rfl⟩
      rw [if_pos rfl, if_neg h1, if_pos h2, add_zero]
      congr 1
      omega
    · have h2 : (∃ j < k + 1, m = 2 * j + 1) ↔ (∃ j < k, m = 2 * j + 1) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ⟨j, hlt, rfl⟩
          · exact absurd rfl hm
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      rw [if_neg (Ne.symm hm), zero_add]
      exact if_congr h2.symm rfl rfl

lemma finset_eq_range_of_downward_closed (A : Finset ℕ) (hA : ∀ x ∈ A, ∀ y ≤ x, y ∈ A) :
    A = Finset.range A.card := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro x hx
  have hsub : Finset.range (x + 1) ⊆ A := by
    intro y hy
    exact hA x hx y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
  have hle : x + 1 ≤ A.card := by
    simpa using Finset.card_le_card hsub
  exact Finset.mem_range.mpr (Nat.lt_of_succ_le hle)

lemma odd_downward_toFinset {s : Multiset ℕ}
    (hs1 : ∀ x ∈ s, Odd x) (hs2 : ∀ x ∈ s, ∀ y : ℕ, Odd y → y ≤ x → y ∈ s) :
    s.toFinset = (Finset.range s.toFinset.card).image (fun j => 2 * j + 1) := by
  let A : Finset ℕ := s.toFinset.image (· / 2)
  have himg : A.image (fun j => 2 * j + 1) = s.toFinset := by
    ext x
    simp only [A, Finset.mem_image, Multiset.mem_toFinset]
    constructor
    · rintro ⟨j, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨k, rfl⟩ := hs1 y hy
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]
      exact hy
    · intro hx
      obtain ⟨k, rfl⟩ := hs1 x hx
      refine ⟨k, ⟨2 * k + 1, hx, by omega⟩, rfl⟩
  have hcard : A.card = s.toFinset.card := by
    rw [← himg]
    exact (Finset.card_image_of_injective A (fun a b h => by omega)).symm
  have hA : ∀ x ∈ A, ∀ y ≤ x, y ∈ A := by
    intro x hx y hyx
    simp only [A, Finset.mem_image, Multiset.mem_toFinset] at hx ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hs1 z hz
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at hyx
    refine ⟨2 * y + 1, hs2 (2 * k + 1) hz (2 * y + 1) ⟨y, rfl⟩ (by omega), by omega⟩
  have hAr : A = Finset.range A.card := finset_eq_range_of_downward_closed A hA
  calc
    s.toFinset = A.image (fun j => 2 * j + 1) := himg.symm
    _ = (Finset.range A.card).image (fun j => 2 * j + 1) :=
      congrArg (Finset.image (fun j => 2 * j + 1)) hAr
    _ = (Finset.range s.toFinset.card).image (fun j => 2 * j + 1) := by rw [hcard]

lemma oddMultiset_fromOddMultiset {s : Multiset ℕ}
    (hs1 : ∀ x ∈ s, Odd x) (hs2 : ∀ x ∈ s, ∀ y : ℕ, Odd y → y ≤ x → y ∈ s) :
    oddMultiset (fromOddMultiset s) = s := by
  have hfin := odd_downward_toFinset hs1 hs2
  ext m
  rw [fromOddMultiset, count_oddMultiset_range_reverse]
  by_cases h : ∃ j < s.toFinset.card, m = 2 * j + 1
  · rw [if_pos h]
    obtain ⟨j, _, rfl⟩ := h
    have : (2 * j + 1) / 2 = j := by omega
    rw [this]
  · rw [if_neg h]
    have hnot : m ∉ s.toFinset := by
      rw [hfin, Finset.mem_image]
      rintro ⟨j, hj, rfl⟩
      exact h ⟨j, Finset.mem_range.mp hj, rfl⟩
    rw [Multiset.mem_toFinset] at hnot
    exact (Multiset.count_eq_zero.mpr hnot).symm

lemma fromOddMultiset_pos {s : Multiset ℕ}
    (hs1 : ∀ x ∈ s, Odd x) (hs2 : ∀ x ∈ s, ∀ y : ℕ, Odd y → y ≤ x → y ∈ s) :
    ∀ x ∈ fromOddMultiset s, 0 < x := by
  have hfin := odd_downward_toFinset hs1 hs2
  intro x hx
  simp only [fromOddMultiset, List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hmem : 2 * j + 1 ∈ s.toFinset := by
    rw [hfin]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hmem)

lemma sort_coe_of_pairwise {q : List ℕ} (hq : q.Pairwise (· ≤ ·)) :
    (q : Multiset ℕ).sort (· ≤ ·) = q := by
  have hperm : ((q : Multiset ℕ).sort (· ≤ ·)).Perm q :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (q : Multiset ℕ) (· ≤ ·))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort (q : Multiset ℕ) (· ≤ ·)) hq

/-- Intermediate type: positive lists `d` with odd-weighted sum `n`. -/
abbrev OddList (n : ℕ) := { d : List ℕ // (∀ x ∈ d, 0 < x) ∧ oddWeight d = n }

/-- Equivalence between `A392707` partitions of `n` and `OddList n`. -/
def equivA392707 (n : ℕ) :
    { p : Nat.Partition n // (0 :: pas0 (p.parts.sort (· ≤ ·))).Pairwise (· < ·) } ≃ OddList n where
  toFun := fun ⟨p, hp⟩ =>
    let q := p.parts.sort (· ≤ ·)
    let a := (pas0 q).map Int.toNat
    let hpair := pairSums_pas0 hp
    ⟨diffs 0 a, diffs_pos hpair.2, by
      rw [← sum_pairSums_prefSums, prefSums_diffs hpair.2, hpair.1]
      have hsum : q.sum = p.parts.sum := by
        rw [← Multiset.sum_coe, Multiset.sort_eq]
      rw [hsum, p.parts_sum]⟩
  invFun := fun ⟨d, hd, hsum⟩ =>
    let a := prefSums 0 d
    let q := pairSums 0 a
    have ha : (0 :: a).Pairwise (· < ·) := pairwise_prefSums hd
    have hq_sorted : q.Pairwise (· ≤ ·) := pairwise_pairSums ha
    ⟨⟨(q : Multiset ℕ), fun hmem => pos_of_mem_pairSums ha _ hmem,
        by simpa [q, a] using (sum_pairSums_prefSums d).trans hsum⟩, by
      change (0 :: pas0 ((q : Multiset ℕ).sort (· ≤ ·))).Pairwise (· < ·)
      rw [sort_coe_of_pairwise hq_sorted, pas0_pairSums]
      simpa only [List.map_cons, Nat.cast_zero] using
        ha.map (Nat.cast : ℕ → ℤ) (fun _ _ h => by exact_mod_cast h)⟩
  left_inv := fun ⟨p, hp⟩ => by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    have hpair := pairSums_pas0 hp
    rw [prefSums_diffs hpair.2, hpair.1]
    exact Multiset.sort_eq p.parts (· ≤ ·)
  right_inv := fun ⟨d, hd, hsum⟩ => by
    apply Subtype.ext
    dsimp only
    have ha : (0 :: prefSums 0 d).Pairwise (· < ·) := pairwise_prefSums hd
    have hq_sorted : (pairSums 0 (prefSums 0 d)).Pairwise (· ≤ ·) := pairwise_pairSums ha
    rw [sort_coe_of_pairwise hq_sorted, pas0_pairSums, List.map_map]
    have hcomp : (Int.toNat ∘ (Nat.cast : ℕ → ℤ)) = id := funext Int.toNat_natCast
    rw [hcomp, List.map_id, diffs_prefSums]

/-- Equivalence between `OddList n` and `A053251` partitions of `n`. -/
def equivA053251 (n : ℕ) :
    OddList n ≃
      { r : Nat.Partition n //
        (∀ x ∈ r.parts, Odd x) ∧ (∀ x ∈ r.parts, ∀ y : ℕ, Odd y → y ≤ x → y ∈ r.parts) } where
  toFun := fun ⟨d, hd, hsum⟩ =>
    ⟨⟨oddMultiset d,
        fun hmem => (oddMultiset_mem_lt hmem).1.pos,
        (oddMultiset_sum d).trans hsum⟩,
      fun x hx => (oddMultiset_mem_lt hx).1,
      fun x hx y hy hyx => by
        rw [oddMultiset_mem_iff hd] at hx ⊢
        obtain ⟨j, hj, rfl⟩ := hx
        obtain ⟨k, rfl⟩ := hy
        exact ⟨k, by omega, rfl⟩⟩
  invFun := fun ⟨r, hr1, hr2⟩ =>
    ⟨fromOddMultiset r.parts,
      fromOddMultiset_pos hr1 hr2,
      by rw [← oddMultiset_sum, oddMultiset_fromOddMultiset hr1 hr2, r.parts_sum]⟩
  left_inv := fun ⟨d, hd, _⟩ => by
    apply Subtype.ext
    exact fromOddMultiset_oddMultiset hd
  right_inv := fun ⟨r, hr1, hr2⟩ => by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact oddMultiset_fromOddMultiset hr1 hr2

end OMA.A392707Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a392707.main := by
  intro n _
  unfold OMA.S_oeis_a392707.a392707Count OMA.S_oeis_a392707.a053251Count
  exact Nat.card_congr ((OMA.A392707Proof.equivA392707 n).trans (OMA.A392707Proof.equivA053251 n))
