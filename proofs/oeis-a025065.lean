import OMAStatements.S_oeis_a025065
import Mathlib

/-!
# Proof of OEIS A025065

We prove that for every `n ≥ 2` and every `m ≥ n + 2`, the length of the longest common
prefix of `row n` and `row m` equals `palCount n`.

The proof proceeds in three steps:
1. Show that `parts fuel total cap` is independent of `fuel` when `total ≤ fuel`,
   independent of `cap` when `total ≤ cap`, duplicate-free, and characterizes all
   nonincreasing lists of positive integers bounded by `cap` summing to `total`.
2. Decompose `row n` and `row m` by their first part `N - k` for `k = 0, ..., N - 1`.
   For `0 ≤ k ≤ n / 2`, the `k`-th block is independent of `N` and equals the lengths
   of `parts k k k` shifted by `1`. At `k = n / 2 + 1`, `row m` starts with `2`, while
   `row n` either terminates (for `n = 2`) or starts with an element `≥ 3` (for `n ≥ 3`).
   Hence `common (row n) (row m) = ∑ k ∈ Finset.range (n / 2 + 1), (parts k k k).length`.
3. Establish a bijection between palindromic partitions of `n` and pairs `(k, Q)` with
   `k ≤ n / 2` and `Q` a partition of `k`, by taking floor-halves of multiplicities
   and inverting via doubling plus an optional odd part `n - 2 * k`.
-/

namespace OMA.A025065Proof

open OMA.S_oeis_a025065

/-! ### Part 1: Properties of `parts` and `common` -/

lemma parts_zero_total (fuel cap : ℕ) : parts fuel 0 cap = [[]] := by
  cases fuel <;> simp [parts]

lemma parts_fuel_eq : ∀ fuel₁ fuel₂ total cap : ℕ,
    total ≤ fuel₁ → total ≤ fuel₂ → parts fuel₁ total cap = parts fuel₂ total cap
  | 0, fuel₂, total, cap, h1, _ => by
    have ht : total = 0 := Nat.eq_zero_of_le_zero h1
    subst ht
    simp [parts_zero_total]
  | fuel₁ + 1, fuel₂, total, cap, h1, h2 => by
    by_cases ht : total = 0
    · subst ht; simp [parts_zero_total]
    · obtain ⟨fuel₂', rfl⟩ : ∃ f, fuel₂ = f + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      simp only [parts, ht, ↓reduceIte]
      congr 1
      funext j
      congr 1
      exact parts_fuel_eq fuel₁ fuel₂' (total - (j + 1)) (j + 1) (by omega) (by omega)

lemma parts_cap_eq (fuel total cap : ℕ) (h : total ≤ cap) :
    parts fuel total cap = parts fuel total total := by
  cases fuel with
  | zero => rfl
  | succ f =>
    by_cases ht : total = 0
    · simp [parts, ht]
    · simp [parts, ht, Nat.min_eq_left h]

lemma mem_parts_iff : ∀ fuel total cap (xs : List ℕ),
    xs ∈ parts fuel total cap ↔
      xs.sum = total ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ cap) ∧ xs.Pairwise (· ≥ ·) ∧ xs.length ≤ fuel
  | 0, total, cap, xs => by
    by_cases ht : total = 0
    · subst ht
      simp only [parts, ↓reduceIte, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, _, _, h⟩; exact h
    · simp only [parts, ht, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro hsum _ _ hlen
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      simp at hsum
      exact ht hsum.symm
  | fuel + 1, total, cap, xs => by
    by_cases ht : total = 0
    · subst ht
      simp only [parts, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hsum, hpos, _, _⟩
        cases xs with
        | nil => rfl
        | cons a tl =>
          have ha : 0 < a := (hpos a (by simp)).1
          simp only [List.sum_cons] at hsum
          omega
    · simp only [parts, ht, ↓reduceIte, List.mem_flatMap, List.mem_reverse, List.mem_range,
        List.mem_map]
      constructor
      · rintro ⟨j, hj, tail, htail, rfl⟩
        rw [mem_parts_iff] at htail
        rcases htail with ⟨hsum, hpos, hpw, hlen⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons]
          have : j + 1 ≤ total := by omega
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨by omega, by omega⟩
          · have ⟨hp, hle⟩ := hpos x hx'
            exact ⟨hp, by omega⟩
        · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
          intro y hy
          exact (hpos y hy).2
        · simp only [List.length_cons]
          omega
      · rintro ⟨hsum, hpos, hpw, hlen⟩
        cases xs with
        | nil =>
          simp at hsum
          exact absurd hsum.symm ht
        | cons a tl =>
          have ha := hpos a (by simp)
          have hpw' := List.pairwise_cons.mp hpw
          simp only [List.sum_cons] at hsum
          simp only [List.length_cons] at hlen
          refine ⟨a - 1, ?_, tl, ?_, ?_⟩
          · omega
          · rw [mem_parts_iff]
            have ha1 : a - 1 + 1 = a := by omega
            rw [ha1]
            refine ⟨by omega, ?_, hpw'.2, by omega⟩
            intro y hy
            exact ⟨(hpos y (by simp [hy])).1, hpw'.1 y hy⟩
          · congr 1; omega

lemma length_le_sum_of_pos : ∀ {xs : List ℕ}, (∀ x ∈ xs, 0 < x) → xs.length ≤ xs.sum
  | [], _ => by simp
  | a :: tl, h => by
    have ha : 0 < a := h a (by simp)
    have htl : tl.length ≤ tl.sum := length_le_sum_of_pos (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma mem_parts_self_iff (n : ℕ) (xs : List ℕ) :
    xs ∈ parts n n n ↔ xs.sum = n ∧ (∀ x ∈ xs, 0 < x) ∧ xs.Pairwise (· ≥ ·) := by
  rw [mem_parts_iff]
  constructor
  · rintro ⟨hsum, hpos, hpw, _⟩
    exact ⟨hsum, fun x hx => (hpos x hx).1, hpw⟩
  · rintro ⟨hsum, hpos, hpw⟩
    refine ⟨hsum, ?_, hpw, ?_⟩
    · intro x hx
      refine ⟨hpos x hx, ?_⟩
      calc x ≤ xs.sum := List.le_sum_of_mem hx
        _ = n := hsum
    · calc xs.length ≤ xs.sum := length_le_sum_of_pos hpos
        _ = n := hsum

lemma parts_nodup : ∀ fuel total cap : ℕ, (parts fuel total cap).Nodup
  | 0, total, cap => by
    by_cases ht : total = 0 <;> simp [parts, ht]
  | fuel + 1, total, cap => by
    by_cases ht : total = 0
    · simp [parts, ht]
    · simp only [parts, ht, ↓reduceIte]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro j _
        exact (parts_nodup fuel (total - (j + 1)) (j + 1)).map (fun _ _ h => (List.cons.inj h).2)
      · refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ (List.nodup_reverse.mpr List.nodup_range)
        intro j₁ j₂ _ _ hne xs hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨t₁, _, rfl⟩
        rcases hx₂ with ⟨t₂, _, h⟩
        have := (List.cons.inj h).1
        omega

lemma common_append_left (p xs ys : List ℕ) :
    common (p ++ xs) (p ++ ys) = p.length + common xs ys := by
  induction p with
  | nil => simp
  | cons a tl ih =>
    simp [common, ih, Nat.add_assoc, Nat.add_left_comm]

lemma common_nil_left (ys : List ℕ) : common [] ys = 0 := by
  cases ys <;> rfl

/-! ### Part 2: Exact prefix decomposition of `row n` and `row m` -/

lemma range_reverse_eq_map (N : ℕ) :
    (List.range N).reverse = (List.range N).map (fun k => N - 1 - k) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_reverse, List.length_range] at hi₁
    simp [List.getElem_reverse]

lemma row_eq_flatMap (N : ℕ) (hN : 1 ≤ N) :
    row N = (List.range N).flatMap fun k =>
      (parts (N - 1) k (N - k)).map (fun tail => tail.length + 1) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := Nat.exists_eq_succ_of_ne_zero hN0
  unfold row
  simp only [parts, Nat.succ_ne_zero, ↓reduceIte, min_self, Nat.add_sub_cancel]
  rw [List.map_flatMap, range_reverse_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [List.map_map]
  have h1 : N' + 1 - 1 - k + 1 = N' + 1 - k := by omega
  have h2 : N' + 1 - (N' + 1 - k) = k := by omega
  rw [h1, h2]
  rfl

def prefixList (r : ℕ) : List ℕ :=
  (List.range r).flatMap fun k => (parts k k k).map (fun tail => tail.length + 1)

lemma prefixList_length (r : ℕ) :
    (prefixList r).length = ∑ k ∈ Finset.range r, (parts k k k).length := by
  induction r with
  | zero => simp [prefixList]
  | succ r ih =>
    simp [prefixList, List.range_succ, Finset.sum_range_succ, ← ih]

lemma row_split (N r : ℕ) (hN : 2 ≤ N) (hr : r ≤ N) (hr2 : ∀ k < r, k ≤ N - k) :
    row N = prefixList r ++ (List.range (N - r)).flatMap fun i =>
      (parts (N - 1) (r + i) (N - (r + i))).map (fun tail => tail.length + 1) := by
  rw [row_eq_flatMap N (by omega)]
  have hrange : List.range N = List.range r ++ (List.range (N - r)).map (fun i => r + i) := by
    have hadd : N = r + (N - r) := (Nat.add_sub_of_le hr).symm
    conv_lhs => rw [hadd]
    rw [List.range_add]
  rw [hrange, List.flatMap_append, List.flatMap_map]
  congr 1
  unfold prefixList
  refine List.flatMap_congr fun k hk => ?_
  rw [List.mem_range] at hk
  have hk1 : k ≤ N - 1 := by omega
  have hk2 : k ≤ N - k := hr2 k hk
  rw [parts_fuel_eq (N - 1) k k (N - k) hk1 le_rfl, parts_cap_eq k k (N - k) hk2]

lemma parts_head_single (t : ℕ) :
    ∃ rest, parts (t + 1) (t + 1) (t + 1) = [t + 1] :: rest := by
  simp only [parts, Nat.succ_ne_zero, ↓reduceIte, min_self]
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.flatMap_cons]
  simp [parts_zero_total]

lemma common_row_eq (n m : ℕ) (hn : 2 ≤ n) (hm : n + 2 ≤ m) :
    common (row n) (row m) = ∑ k ∈ Finset.range (n / 2 + 1), (parts k k k).length := by
  set r := n / 2 + 1
  have hr_n : r ≤ n := by omega
  have hr_m : r ≤ m := by omega
  have hr2_n : ∀ k < r, k ≤ n - k := fun k hk => by omega
  have hr2_m : ∀ k < r, k ≤ m - k := fun k hk => by omega
  rw [row_split n r hn hr_n hr2_n, row_split m r (by omega) hr_m hr2_m,
    common_append_left, prefixList_length]
  suffices h0 :
      common
        ((List.range (n - r)).flatMap fun i =>
          (parts (n - 1) (r + i) (n - (r + i))).map (fun tail => tail.length + 1))
        ((List.range (m - r)).flatMap fun i =>
          (parts (m - 1) (r + i) (m - (r + i))).map (fun tail => tail.length + 1)) = 0 by
    omega
  by_cases hn2 : n = 2
  · have hnr : n - r = 0 := by omega
    rw [hnr]
    simp [common_nil_left]
  · have hnr : 1 ≤ n - r := by omega
    have hmr : 1 ≤ m - r := by omega
    obtain ⟨dn, hdn⟩ : ∃ dn, n - r = dn + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨dm, hdm⟩ : ∃ dm, m - r = dm + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hdn, hdm, List.range_succ_eq_map, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_cons]
    simp only [Nat.add_zero]
    -- Show the m-side starts with 2
    have hrm_fuel : r ≤ m - 1 := by omega
    have hrm_cap : r ≤ m - r := by omega
    rw [parts_fuel_eq (m - 1) r r (m - r) hrm_fuel le_rfl, parts_cap_eq r r (m - r) hrm_cap]
    obtain ⟨rest_m, hrest_m⟩ := parts_head_single (n / 2)
    change common
      (((parts (n - 1) r (n - r)).map fun tail => tail.length + 1) ++ _)
      (((parts (n / 2 + 1) (n / 2 + 1) (n / 2 + 1)).map fun tail => tail.length + 1) ++ _) = 0
    rw [hrest_m, List.map_cons, List.cons_append]
    -- Show the n-side is nonempty and its first element is ≠ 2
    have hne_n : parts (n - 1) r (n - r) ≠ [] := by
      intro hemp
      have hmem : List.replicate r 1 ∈ parts (n - 1) r (n - r) := by
        rw [mem_parts_iff]
        refine ⟨by simp, ?_, ?_, by simp; omega⟩
        · intro x hx
          rw [List.mem_replicate] at hx
          omega
        · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      rw [hemp] at hmem
      simp at hmem
    obtain ⟨hd_n, tl_n, hhd_n⟩ := List.exists_cons_of_ne_nil hne_n
    rw [hhd_n, List.map_cons, List.cons_append]
    have hmem_hd : hd_n ∈ parts (n - 1) r (n - r) := by rw [hhd_n]; simp
    rw [mem_parts_iff] at hmem_hd
    have hne1 : hd_n.length ≠ 1 := by
      intro hlen1
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rcases hmem_hd with ⟨hsum, hpos, _, _⟩
      simp only [List.sum_singleton] at hsum
      have hxle := (hpos x (by simp)).2
      omega
    simp [common, hne1]

/-! ### Part 3: Bijection for `palCount n` -/

def oddSet (s : Multiset ℕ) : Finset ℕ :=
  s.toFinset.filter fun d => s.count d % 2 = 1

def halfMS (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.sum fun d => Multiset.replicate (s.count d / 2) d

def doubleAddMS (n : ℕ) (t : Multiset ℕ) : Multiset ℕ :=
  if 2 * t.sum = n then t + t else (n - 2 * t.sum) ::ₘ (t + t)

lemma count_halfMS (s : Multiset ℕ) (x : ℕ) :
    (halfMS s).count x = s.count x / 2 := by
  unfold halfMS
  rw [Multiset.count_sum']
  have : ∀ d ∈ s.toFinset,
      Multiset.count x (Multiset.replicate (s.count d / 2) d) =
        if d = x then s.count d / 2 else 0 := by
    intro d _
    rw [Multiset.count_replicate]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  by_cases hx : x ∈ s.toFinset
  · rw [if_pos hx]
  · rw [if_neg hx]
    rw [Multiset.mem_toFinset] at hx
    rw [Multiset.count_eq_zero.mpr hx]
    rfl

lemma mem_oddSet_iff (s : Multiset ℕ) (x : ℕ) :
    x ∈ oddSet s ↔ s.count x % 2 = 1 := by
  unfold oddSet
  rw [Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hx
    rw [Multiset.count_eq_zero.mpr hx] at h
    omega

lemma multiset_decomp (s : Multiset ℕ) :
    s = halfMS s + halfMS s + (oddSet s).val := by
  ext x
  rw [Multiset.count_add, Multiset.count_add, count_halfMS]
  have hodd : (oddSet s).val.count x = if s.count x % 2 = 1 then 1 else 0 := by
    rw [Multiset.count_eq_of_nodup (oddSet s).nodup]
    simp only [Finset.mem_val]
    by_cases hx : x ∈ oddSet s
    · rw [if_pos hx, if_pos ((mem_oddSet_iff s x).mp hx)]
    · rw [if_neg hx, if_neg (mt (mem_oddSet_iff s x).mpr hx)]
  rw [hodd]
  split_ifs <;> omega

lemma halfMS_pos {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) :
    ∀ x ∈ halfMS s, 0 < x := by
  intro x hx
  have hc : 0 < (halfMS s).count x := Multiset.count_pos.mpr hx
  rw [count_halfMS] at hc
  have hxs : x ∈ s := Multiset.count_pos.mp (by omega)
  exact hpos x hxs

lemma halfMS_sum_le (s : Multiset ℕ) (hsum : s.sum = n) :
    (halfMS s).sum ≤ n / 2 := by
  have hd := congrArg Multiset.sum (multiset_decomp s)
  simp only [Multiset.sum_add] at hd
  omega

lemma doubleAddMS_halfMS {n : ℕ} {s : Multiset ℕ}
    (hsum : s.sum = n) (hpos : ∀ x ∈ s, 0 < x) (hpal : (oddSet s).card ≤ 1) :
    doubleAddMS n (halfMS s) = s := by
  have hd := multiset_decomp s
  have hdsum := congrArg Multiset.sum hd
  simp only [Multiset.sum_add] at hdsum
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpal with h0 | h1
  · have hemp : oddSet s = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp] at hd hdsum
    simp only [Finset.empty_val, Multiset.add_zero, Multiset.sum_zero] at hd hdsum
    unfold doubleAddMS
    rw [if_pos (by omega)]
    exact hd.symm
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hcmem : c ∈ s := by
      have : c ∈ oddSet s := by rw [hc]; simp
      rw [mem_oddSet_iff] at this
      exact Multiset.count_pos.mp (by omega)
    have hcpos : 0 < c := hpos c hcmem
    rw [hc] at hd hdsum
    simp only [Finset.singleton_val, Multiset.sum_singleton] at hd hdsum
    unfold doubleAddMS
    rw [if_neg (by omega)]
    have hceq : n - 2 * (halfMS s).sum = c := by omega
    rw [hceq]
    simpa [Multiset.add_comm] using hd.symm

lemma halfMS_doubleAddMS {n : ℕ} {t : Multiset ℕ} :
    halfMS (doubleAddMS n t) = t := by
  ext x
  rw [count_halfMS]
  unfold doubleAddMS
  split_ifs with h
  · rw [Multiset.count_add]
    omega
  · rw [Multiset.count_cons, Multiset.count_add]
    split_ifs <;> omega

lemma doubleAddMS_sum {n : ℕ} {t : Multiset ℕ} (hle : t.sum ≤ n / 2) :
    (doubleAddMS n t).sum = n := by
  unfold doubleAddMS
  split_ifs with h
  · rw [Multiset.sum_add]; omega
  · rw [Multiset.sum_cons, Multiset.sum_add]; omega

lemma doubleAddMS_pos {n : ℕ} {t : Multiset ℕ} (hle : t.sum ≤ n / 2)
    (hpos : ∀ x ∈ t, 0 < x) :
    ∀ x ∈ doubleAddMS n t, 0 < x := by
  unfold doubleAddMS
  split_ifs with h
  · intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx <;> exact hpos x hx
  · intro x hx
    rw [Multiset.mem_cons, Multiset.mem_add] at hx
    rcases hx with rfl | hx | hx
    · omega
    · exact hpos x hx
    · exact hpos x hx

lemma doubleAddMS_oddSet_card_le_one {n : ℕ} {t : Multiset ℕ} :
    (oddSet (doubleAddMS n t)).card ≤ 1 := by
  unfold doubleAddMS
  split_ifs with h
  · suffices oddSet (t + t) = ∅ by rw [this]; simp
    ext x
    simp only [mem_oddSet_iff, Multiset.count_add, Finset.notMem_empty, iff_false]
    omega
  · have hsub : oddSet ((n - 2 * t.sum) ::ₘ (t + t)) ⊆ {n - 2 * t.sum} := by
      intro x hx
      rw [mem_oddSet_iff, Multiset.count_cons, Multiset.count_add] at hx
      rw [Finset.mem_singleton]
      by_contra hne
      rw [if_neg hne] at hx
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

lemma list_sort_of_pairwise {xs : List ℕ} (hpw : xs.Pairwise (· ≥ ·)) :
    (xs : Multiset ℕ).sort (· ≥ ·) = xs := by
  have hperm : ((xs : Multiset ℕ).sort (· ≥ ·)).Perm xs :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (xs : Multiset ℕ) (· ≥ ·))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort (xs : Multiset ℕ) (· ≥ ·)) hpw

lemma eraseDupsBy_loop_nodup : ∀ (l acc : List ℕ), acc.Nodup →
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup
  | [], acc, hacc => List.nodup_reverse.mpr hacc
  | a :: tl, acc, hacc => by
    simp only [List.eraseDupsBy.loop]
    cases h : acc.any (fun x2 => a == x2)
    · refine eraseDupsBy_loop_nodup tl (a :: acc) (List.nodup_cons.mpr ⟨?_, hacc⟩)
      intro ha
      have htrue : acc.any (fun x2 => a == x2) = true :=
        List.any_iff_exists_prop.mpr ⟨a, ha, by simp⟩
      rw [h] at htrue
      exact Bool.false_ne_true htrue
    · exact eraseDupsBy_loop_nodup tl acc hacc

lemma eraseDups_nodup (xs : List ℕ) : xs.eraseDups.Nodup :=
  eraseDupsBy_loop_nodup xs [] List.nodup_nil

lemma isPal_iff_oddSet_card (xs : List ℕ) :
    ((xs.eraseDups.filter fun d => xs.count d % 2 == 1).length ≤ 1) ↔
      (oddSet (xs : Multiset ℕ)).card ≤ 1 := by
  have hnodup : (xs.eraseDups.filter fun d => xs.count d % 2 == 1).Nodup :=
    (eraseDups_nodup xs).filter _
  have hlen : (xs.eraseDups.filter fun d => xs.count d % 2 == 1).length =
      (xs.eraseDups.filter fun d => xs.count d % 2 == 1).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [hlen]
  suffices hset : (xs.eraseDups.filter fun d => xs.count d % 2 == 1).toFinset =
      oddSet (xs : Multiset ℕ) by
    rw [hset]
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_eraseDups, beq_iff_eq,
    mem_oddSet_iff, Multiset.coe_count]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hd
    rw [List.count_eq_zero_of_not_mem hd] at h
    omega

lemma palCount_eq_sum (n : ℕ) :
    palCount n = ∑ k ∈ Finset.range (n / 2 + 1), (parts k k k).length := by
  unfold palCount
  have hnodup_pal : ((parts n n n).filter fun xs =>
      (xs.eraseDups.filter fun d => xs.count d % 2 == 1).length ≤ 1).Nodup :=
    (parts_nodup n n n).filter _
  rw [← List.toFinset_card_of_nodup hnodup_pal]
  have hrhs : ∑ k ∈ Finset.range (n / 2 + 1), (parts k k k).length =
      ((Finset.range (n / 2 + 1)).sigma fun k => (parts k k k).toFinset).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (List.toFinset_card_of_nodup (parts_nodup k k k)).symm
  rw [hrhs]
  refine Finset.card_bij
    (fun xs _ => ⟨(halfMS (xs : Multiset ℕ)).sum, (halfMS (xs : Multiset ℕ)).sort (· ≥ ·)⟩)
    ?_ ?_ ?_
  · intro xs hxs
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hxs
    rcases hxs with ⟨hmem, hpal⟩
    rw [mem_parts_self_iff] at hmem
    rcases hmem with ⟨hsum, hpos, _⟩
    have hsum_ms : (xs : Multiset ℕ).sum = n := by simpa using hsum
    have hpos_ms : ∀ x ∈ (xs : Multiset ℕ), 0 < x := by simpa using hpos
    simp only [Finset.mem_sigma, Finset.mem_range, List.mem_toFinset]
    refine ⟨Nat.lt_succ_of_le (halfMS_sum_le (xs : Multiset ℕ) hsum_ms), ?_⟩
    rw [mem_parts_self_iff]
    refine ⟨?_, ?_, Multiset.pairwise_sort _ _⟩
    · rw [← Multiset.sum_coe, Multiset.sort_eq]
    · intro x hx
      have hx' : x ∈ halfMS (xs : Multiset ℕ) := by
        rwa [← Multiset.mem_sort (· ≥ ·)]
      exact halfMS_pos hpos_ms x hx'
  · intro xs₁ hxs₁ xs₂ hxs₂ heq
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hxs₁ hxs₂
    rcases hxs₁ with ⟨hmem₁, hpal₁⟩
    rcases hxs₂ with ⟨hmem₂, hpal₂⟩
    rw [mem_parts_self_iff] at hmem₁ hmem₂
    rw [isPal_iff_oddSet_card] at hpal₁ hpal₂
    have hsort_eq : (halfMS (xs₁ : Multiset ℕ)).sort (· ≥ ·) =
        (halfMS (xs₂ : Multiset ℕ)).sort (· ≥ ·) := by
      have := congrArg Sigma.snd heq
      simpa using this
    have hhalf_eq : halfMS (xs₁ : Multiset ℕ) = halfMS (xs₂ : Multiset ℕ) := by
      have h1 := Multiset.sort_eq (halfMS (xs₁ : Multiset ℕ)) (· ≥ ·)
      have h2 := Multiset.sort_eq (halfMS (xs₂ : Multiset ℕ)) (· ≥ ·)
      rw [← h1, ← h2, hsort_eq]
    have hms_eq : (xs₁ : Multiset ℕ) = (xs₂ : Multiset ℕ) := by
      rw [← doubleAddMS_halfMS (by simpa using hmem₁.1) (by simpa using hmem₁.2.1) hpal₁,
        ← doubleAddMS_halfMS (by simpa using hmem₂.1) (by simpa using hmem₂.2.1) hpal₂,
        hhalf_eq]
    rw [← list_sort_of_pairwise hmem₁.2.2, ← list_sort_of_pairwise hmem₂.2.2, hms_eq]
  · intro ⟨k, ys⟩ hky
    simp only [Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hky
    rcases hky with ⟨hk, hys⟩
    rw [mem_parts_self_iff] at hys
    rcases hys with ⟨hsum, hpos, hpw⟩
    have hsum_ms : (ys : Multiset ℕ).sum = k := by simpa using hsum
    have hpos_ms : ∀ x ∈ (ys : Multiset ℕ), 0 < x := by simpa using hpos
    have hkle : (ys : Multiset ℕ).sum ≤ n / 2 := by omega
    refine ⟨(doubleAddMS n (ys : Multiset ℕ)).sort (· ≥ ·), ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [mem_parts_self_iff]
        refine ⟨?_, ?_, Multiset.pairwise_sort _ _⟩
        · rw [← Multiset.sum_coe, Multiset.sort_eq, doubleAddMS_sum hkle]
        · intro x hx
          have hx' : x ∈ doubleAddMS n (ys : Multiset ℕ) := by
            rwa [← Multiset.mem_sort (· ≥ ·)]
          exact doubleAddMS_pos hkle hpos_ms x hx'
      · rw [isPal_iff_oddSet_card, Multiset.sort_eq]
        exact doubleAddMS_oddSet_card_le_one
    · have hcoe := Multiset.sort_eq (doubleAddMS n (ys : Multiset ℕ)) (· ≥ ·)
      have hhalf : halfMS (((doubleAddMS n (ys : Multiset ℕ)).sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
          (ys : Multiset ℕ) := by
        rw [hcoe]
        exact halfMS_doubleAddMS
      ext
      · simp only [hhalf, hsum_ms]
      · simp only [heq_eq_eq, hhalf]
        exact list_sort_of_pairwise hpw

end OMA.A025065Proof

open OMA.A025065Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a025065.main := by
  intro n hn
  refine ⟨n + 2, fun m hm => ?_⟩
  rw [common_row_eq n m hn hm, palCount_eq_sum n]
