import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Distinct subset means on seven and eight points

Credit: @Valdemar1703
Source: https://oeis.org/A259544

The two finite searches below need only test configurations that survive
deletion of *any* one point. Thus a collision certificate must use every
point in the union of its two subsets. We also prune by distinct distances,
the span bound from the preceding size and reflection about the midpoint.
The second search uses the conclusion of the first for its span bound.

We establish existence for the infimum independently, for all sizes. A
sufficiently large new element forces the size of any subset containing
it to be recoverable from the mean.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a259544

private lemma extend (s : Finset ℕ) (hs : hasDistinctMeans s) (x : ℕ)
    (hx : (∑ z ∈ s, z) * (s.card + 1) < x) (hxs : x ∉ s) :
    hasDistinctMeans (insert x s) := by
  have bound (u v : Finset ℕ) (hu : u ⊆ insert x s) (hv : v ⊆ insert x s) :
      (∑ z ∈ u.erase x, z) * v.card < x := by
    have hsub : u.erase x ⊆ s := by
      intro z hz
      exact (mem_insert.mp (hu (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    exact lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum_of_subset hsub)
      ((card_le_card hv).trans_eq (card_insert_of_notMem hxs))) hx
  have sizes (u v : Finset ℕ) (hu : u ⊆ insert x s) (hv : v ⊆ insert x s)
      (hv0 : v.Nonempty) (hxU : x ∈ u)
      (he : (∑ z ∈ u, z) * v.card = (∑ z ∈ v, z) * u.card) :
      x ∈ v ∧ v.card ≤ u.card := by
    have hle : x * v.card ≤ (∑ z ∈ v, z) * u.card := by
      rw [← he]
      exact Nat.mul_le_mul_right _ (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxU)
    have small := bound v u hv hu
    by_cases h : x ∈ v
    · refine ⟨h, ?_⟩
      rw [← add_sum_erase v _ h, add_mul] at hle
      by_contra! hlt
      have hh := Nat.mul_le_mul_left x hlt
      rw [Nat.mul_succ] at hh
      omega
    · rw [erase_eq_of_notMem h] at small
      have hh := Nat.mul_le_mul_left x (card_pos.mpr hv0)
      rw [Nat.mul_one] at hh
      omega
  intro u v hu hv hu0 hv0 he
  by_cases hxU : x ∈ u
  · obtain ⟨hxV, hvu⟩ := sizes u v hu hv hv0 hxU he
    have huv := (sizes v u hv hu hu0 hxV he.symm).2
    have hc := le_antisymm huv hvu
    rw [hc] at he
    have he' := Nat.eq_of_mul_eq_mul_right (card_pos.mpr hv0) he
    rw [← add_sum_erase u _ hxU, ← add_sum_erase v _ hxV] at he'
    have hcu := card_erase_of_mem hxU
    have hcv := card_erase_of_mem hxV
    have same : u.erase x = v.erase x := by
      by_cases hn : (u.erase x).Nonempty
      · have hn' := card_pos.mpr hn
        apply hs
        · exact fun z hz => (mem_insert.mp (hu (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
        · exact fun z hz => (mem_insert.mp (hv (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
        · exact hn
        · exact card_pos.mp (by omega)
        · rw [Nat.add_left_cancel he', hcu, hcv, hc]
      · have hz := not_nonempty_iff_eq_empty.mp hn
        have := card_eq_zero.mpr hz
        exact hz.trans (card_eq_zero.mp (by omega)).symm
    rw [← insert_erase hxU, ← insert_erase hxV, same]
  · have hxV : x ∉ v := fun h => hxU (sizes v u hv hu hu0 h he.symm).1
    exact hs u v (fun z hz => (mem_insert.mp (hu hz)).resolve_left
      (fun heq => hxU (heq ▸ hz))) (fun z hz => (mem_insert.mp (hv hz)).resolve_left
      (fun heq => hxV (heq ▸ hz))) hu0 hv0 he

theorem witnesses (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ z ∈ s, 0 < z) ∧ hasDistinctMeans s := by
  induction n with
  | zero =>
    refine ⟨∅, rfl, by simp, ?_⟩
    intro u v hu hv
    simp [subset_empty.mp hu, subset_empty.mp hv]
  | succ n ih =>
    obtain ⟨s, hc, hp, hs⟩ := ih
    let x := (∑ z ∈ s, z) * (s.card + 1) + 1
    have hx : (∑ z ∈ s, z) * (s.card + 1) < x := Nat.lt_succ_self _
    have hxs : x ∉ s := by
      intro h
      have hle : x ≤ ∑ z ∈ s, z := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h
      rw [Nat.mul_succ] at hx
      omega
    refine ⟨insert x s, by rw [card_insert_of_notMem hxs, hc], ?_, extend s hs x hx hxs⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · omega
    · exact hp z hz

private lemma flip (s : Finset ℕ) (c : ℕ) (h : ∀ x ∈ s, x ≤ c) :
    let t := s.image (fun x => c - x)
    t.card = s.card ∧ (∑ x ∈ t, x) + (∑ x ∈ s, x) = s.card * c ∧
      (hasDistinctMeans s → hasDistinctMeans t) := by
  let f := fun x => c - x
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy he
    have := h x hx
    have := h y hy
    dsimp [f] at he
    omega
  have calcSum (u : Finset ℕ) (hu : u ⊆ s) :
      (∑ x ∈ u.image f, x) + (∑ x ∈ u, x) = u.card * c := by
    rw [sum_image (inj.mono (show (↑u : Set ℕ) ⊆ ↑s from hu)), ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ u, c := sum_congr rfl fun x hx => Nat.sub_add_cancel (h x (hu hx))
      _ = _ := by simp
  refine ⟨card_image_of_injOn inj, calcSum s Subset.rfl, ?_⟩
  intro hs u v hu hv hu0 hv0 he
  obtain ⟨a, ha, rfl⟩ := subset_image_iff.mp hu
  obtain ⟨b, hb, rfl⟩ := subset_image_iff.mp hv
  rw [card_image_of_injOn (inj.mono (show (↑a : Set ℕ) ⊆ ↑s from ha)),
      card_image_of_injOn (inj.mono (show (↑b : Set ℕ) ⊆ ↑s from hb))] at he
  have ea := congrArg (fun z => z * b.card) (calcSum a ha)
  have eb := congrArg (fun z => z * a.card) (calcSum b hb)
  change (∑ x ∈ a.image f, x) * b.card = (∑ x ∈ b.image f, x) * a.card at he
  have eq : a = b := by
    apply hs a b ha hb (image_nonempty.mp hu0) (image_nonempty.mp hv0)
    rw [add_mul, he] at ea
    rw [add_mul, show b.card * c * a.card = a.card * c * b.card by ring] at eb
    exact Nat.add_left_cancel (ea.trans eb.symm)
  rw [eq]

private lemma heritable {s t : Finset ℕ} (hs : hasDistinctMeans s) (ht : t ⊆ s) :
    hasDistinctMeans t :=
  fun u v hu hv => hs u v (hu.trans ht) (hv.trans ht)

/-- Every positive distance occurs just once, including pairs sharing an endpoint. -/
theorem ruler {s : Finset ℕ} (hs : hasDistinctMeans s)
    (a b c d : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hcd : c < d) (he : b - a = d - c) : a = c := by
  have pair (x y : ℕ) :
      (∑ i ∈ ({x,y} : Finset ℕ), i) * 2 = (x+y) * ({x,y} : Finset ℕ).card := by
    by_cases h : x = y
    · subst y; simp [mul_two]
    · simp [h]
  have eq : ({a,d} : Finset ℕ) = {c,b} := by
    apply hs
    · exact insert_subset ha (singleton_subset_iff.mpr hd)
    · exact insert_subset hc (singleton_subset_iff.mpr hb)
    · simp
    · simp
    have hsum : a + d = c + b := by omega
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
    rw [mul_right_comm _ _ 2, pair, mul_right_comm (∑ i ∈ ({c,b} : Finset ℕ), i) _ 2,
        pair, hsum, mul_right_comm]
  have h : a ∈ ({c,b} : Finset ℕ) := eq ▸ (show a ∈ ({a,d} : Finset ℕ) by simp)
  exact (mem_insert.mp h).resolve_right (by simp [hab.ne])

/-- Translate a configuration to the origin by reflecting it twice. -/
private lemma toOrigin (s : Finset ℕ) (hs : hasDistinctMeans s)
    (l m : ℕ) (hl : l ∈ s) (hm : m ∈ s) (hb : ∀ x ∈ s, l ≤ x ∧ x ≤ m) :
    ∃ t : Finset ℕ, t.card = s.card ∧ 0 ∈ t ∧ m-l ∈ t ∧
      (∀ x ∈ t, x ≤ m-l) ∧ hasDistinctMeans t := by
  let u := s.image (fun x => m-x)
  obtain ⟨h1, _, h2⟩ := flip s m (fun x hx => (hb x hx).2)
  have hu : ∀ y ∈ u, y ≤ m-l := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Nat.sub_le_sub_left (hb x hx).1 _
  obtain ⟨h3, _, h4⟩ := flip u (m-l) hu
  refine ⟨_, h3.trans h1, ?_, ?_, ?_, h4 (h2 hs)⟩
  · exact mem_image.mpr ⟨m-l, mem_image_of_mem _ hl, Nat.sub_self _⟩
  · exact mem_image.mpr ⟨0, mem_image.mpr ⟨m, hm, Nat.sub_self _⟩, Nat.sub_zero _⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact Nat.sub_le _ _

private lemma orient (s : Finset ℕ) (d : ℕ) (hs : hasDistinctMeans s)
    (hz : 0 ∈ s) (hd : d ∈ s) (hb : ∀ x ∈ s, x ≤ d) (hn : 2 < s.card) :
    ∃ t : Finset ℕ, t.card = s.card ∧ 0 ∈ t ∧ d ∈ t ∧ (∀ x ∈ t, x ≤ d) ∧
      2 * (∑ x ∈ t, x) < t.card * d ∧ hasDistinctMeans t := by
  have hd0 : d ≠ 0 := by
    intro h
    have hsub : s ⊆ {0} := fun x hx => mem_singleton.mpr (by have := hb x hx; omega)
    have := card_le_card hsub
    simp at this
    omega
  have ne : 2 * (∑ x ∈ s, x) ≠ s.card * d := by
    intro he
    have eq : s = {0,d} := by
      apply hs s _ Subset.rfl (insert_subset hz (singleton_subset_iff.mpr hd)) ⟨0,hz⟩ (by simp)
      simpa [Ne.symm hd0, mul_comm] using he
    rw [eq] at hn
    simp [Ne.symm hd0] at hn
  rcases ne.lt_or_gt with h | h
  · exact ⟨s, rfl, hz, hd, hb, h, hs⟩
  obtain ⟨hc, he, hf⟩ := flip s d hb
  refine ⟨_, hc, mem_image.mpr ⟨d,hd,Nat.sub_self _⟩,
    mem_image.mpr ⟨0,hz,Nat.sub_zero _⟩, ?_, ?_, hf hs⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact Nat.sub_le _ _
  · rw [hc]
    omega

/-- Transfer a lower bound for the minimum largest entry to any translated
copy. In particular it applies after deleting either endpoint. -/
theorem spread (s : Finset ℕ) (hs : hasDistinctMeans s) (hn : s.Nonempty) :
    ∃ l ∈ s, ∃ m ∈ s, a s.card ≤ m - l + 1 := by
  let l := s.min' hn
  let m := s.max' hn
  have hb (x : ℕ) (hx : x ∈ s) : l ≤ x ∧ x ≤ m :=
    ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  obtain ⟨hc, _, hf⟩ := flip s (m+1) (fun x hx => (hb x hx).2.trans (Nat.le_succ m))
  refine ⟨l, min'_mem _ _, m, max'_mem _ _, Nat.sInf_le ⟨_, hc, ?_, hf hs⟩⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have := hb x hx
  omega

/-- All tests on a candidate can use strict subsets, up to the final
comparison of two subsets whose union is the entire candidate.
Seven points, after imposing the six-point diameter bound. -/
def H1 : Prop :=
  ∀ s ∈ (range 63).powersetCard 7, 0 ∈ s →
    ∀ d ∈ s, (∀ x ∈ s, x ≤ d) → 2 * (∑ x ∈ s, x) < 7 * d →
    (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ e ∈ s, a < b → c < e → b-a = e-c → a = c) →
    (∀ x ∈ s, ∃ l ∈ s.erase x, ∃ m ∈ s.erase x, 31 ≤ m-l) →
    (∀ x ∈ s, hasDistinctMeans (s.erase x)) →
    ∃ u v : Finset ℕ, u ∪ v = s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card

/-- Eight points, after imposing the seven-point diameter bound. -/
def H2 : Prop :=
  ∀ s ∈ (range 127).powersetCard 8, 0 ∈ s →
    ∀ d ∈ s, (∀ x ∈ s, x ≤ d) → 2 * (∑ x ∈ s, x) < 8 * d →
    (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ e ∈ s, a < b → c < e → b-a = e-c → a = c) →
    (∀ x ∈ s, ∃ l ∈ s.erase x, ∃ m ∈ s.erase x, 63 ≤ m-l) →
    (∀ x ∈ s, hasDistinctMeans (s.erase x)) →
    ∃ u v : Finset ℕ, u ∪ v = s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card

theorem lower (n floor cap : ℕ) (hn : 2 < n) (hp : floor + 1 ≤ a (n - 1))
    (check :
      ∀ s ∈ (range (cap + 1)).powersetCard n, 0 ∈ s →
        ∀ d ∈ s, (∀ x ∈ s, x ≤ d) → 2 * (∑ x ∈ s, x) < n * d →
        (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ e ∈ s, a < b → c < e → b-a = e-c → a = c) →
        (∀ x ∈ s, ∃ l ∈ s.erase x, ∃ m ∈ s.erase x, floor ≤ m-l) →
        (∀ x ∈ s, hasDistinctMeans (s.erase x)) →
        ∃ u v : Finset ℕ, u ∪ v = s ∧ u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
          (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card) : cap + 2 ≤ a n := by
  unfold a
  obtain ⟨w, hw, hpos, hgood⟩ := witnesses n
  have hw0 : w.Nonempty := card_pos.mp (by omega)
  refine le_csInf ⟨w.max' hw0, w, hw, fun x hx => ⟨hpos x hx, le_max' _ _ hx⟩, hgood⟩ ?_
  rintro M ⟨s, hc, hb, hs⟩
  by_contra! hsmall
  have hn0 : s.Nonempty := card_pos.mp (by omega)
  let l := s.min' hn0
  let m := s.max' hn0
  have hl : l ∈ s := min'_mem _ _
  have hm : m ∈ s := max'_mem _ _
  have hd : m-l ≤ cap := by
    have := (hb l hl).1
    have := (hb m hm).2
    omega
  obtain ⟨u, huc, hu0, hud, hub, hu⟩ :=
    toOrigin s hs l m hl hm (fun x hx => ⟨min'_le _ _ hx, le_max' _ _ hx⟩)
  obtain ⟨t, htc, ht0, htd, htb, hsum, ht⟩ :=
    orient u (m-l) hu hu0 hud hub (by omega)
  have he : t.card = n := htc.trans (huc.trans hc)
  have hmem : t ∈ (range (cap + 1)).powersetCard n :=
    mem_powersetCard.mpr ⟨fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((htb x hx).trans hd)), he⟩
  have eraseGood (x : ℕ) (_hx : x ∈ t) := heritable ht (erase_subset x t)
  have wide (x : ℕ) (hx : x ∈ t) :
      ∃ i ∈ t.erase x, ∃ j ∈ t.erase x, floor ≤ j-i := by
    have hc' : (t.erase x).card = n-1 := by rw [card_erase_of_mem hx, he]
    obtain ⟨i, hi, j, hj, hj'⟩ :=
      spread _ (eraseGood x hx) (card_pos.mp (by omega))
    rw [hc'] at hj'
    exact ⟨i, hi, j, hj, by omega⟩
  rw [he] at hsum
  obtain ⟨v, w', heq, hv, hw', hne, hcross⟩ :=
    check t hmem ht0 (m-l) htd htb hsum
      (fun a ha b hb c hc e he => ruler ht a b c e ha hb hc he) wide eraseGood
  exact hne (ht v w' (heq ▸ subset_union_left) (heq ▸ subset_union_right) hv hw' hcross)

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  have h7 : 64 ≤ a 7 := lower 7 31 62 (by decide)
    (by change 32 ≤ a 6; rw [SixGapCertificate.a_six]) h1
  rcases (show n = 7 ∨ n = 8 by omega) with rfl | rfl
  · exact h7
  · exact lower 8 63 126 (by decide) h7 h2

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1
