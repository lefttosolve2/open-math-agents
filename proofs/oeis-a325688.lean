import OMAStatements.S_oeis_a325688

namespace OMA.S_oeis_a325688

open Finset

private abbrev Triple := ℕ × ℕ × ℕ

private def comp (n : ℕ) : Finset Triple :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter
    (fun t : Triple => t.1 + t.2.1 + t.2.2 = n)

private theorem mem_comp (n x y z : ℕ) :
    (x, y, z) ∈ comp n ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n := by
  simp only [comp, mem_filter, mem_product, mem_Icc]
  omega

private def firstBad (n : ℕ) : Finset Triple :=
  (comp n).filter (fun t => t.1 = t.2.1 + t.2.2)

private def lastBad (n : ℕ) : Finset Triple :=
  (comp n).filter (fun t => t.2.2 = t.1 + t.2.1)

private def mirror (n : ℕ) : Finset Triple :=
  (comp n).filter (fun t => t.1 = t.2.2)

private def constant (n : ℕ) : Finset Triple :=
  (mirror n).filter (fun t => t.1 = t.2.1)

private theorem distinct_sums {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∀ u ∈ consecutive x y z, ∀ v ∈ consecutive x y z, u.sum = v.sum → u = v) ↔
      x ≠ y + z ∧ z ≠ x + y ∧ (x = z → x = y) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hsum
      have he := h [x] (by simp [consecutive]) [y, z] (by simp [consecutive])
        (by simpa using hsum)
      simp at he
    · intro hsum
      have he := h [z] (by simp [consecutive]) [x, y] (by simp [consecutive])
        (by simpa using hsum)
      simp at he
    · intro he
      have hsum : ([x, y] : List ℕ).sum = [y, z].sum := by simp; omega
      have hl := h [x, y] (by simp [consecutive]) [y, z] (by simp [consecutive]) hsum
      simpa using congrArg List.head? hl
  · rintro ⟨hfirst, hlast, hmirror⟩ u hu v hv hsum
    simp only [consecutive, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum <;>
      first
      | rfl
      | simp only [List.cons.injEq, reduceCtorEq, and_true, true_and]; omega

private theorem card_comp (n : ℕ) : (comp n).card = (n - 1).choose 2 := by
  let s := Ioo 0 n
  have hs : s.card = n - 1 := by simp [s]
  rw [← hs, ← card_powersetCard]
  refine card_bij (fun t _ => {t.1, t.1 + t.2.1}) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    obtain ⟨hx, hy, hz, he⟩ := (mem_comp n x y z).mp ht
    rw [mem_powersetCard]
    refine ⟨?_, card_eq_two.mpr ⟨x, x + y, by omega, rfl⟩⟩
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    change v ∈ Ioo 0 n
    rw [mem_Ioo]
    omega
  · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he
    obtain ⟨hx, hy, hz, hs⟩ := (mem_comp n x y z).mp ht
    obtain ⟨hx', hy', hz', hs'⟩ := (mem_comp n x' y' z').mp ht'
    change ({x, x + y} : Finset ℕ) = {x', x' + y'} at he
    have h₁ : x = x' ∨ x = x' + y' := by
      have hm : x ∈ ({x, x + y} : Finset ℕ) := by simp
      rw [he] at hm
      simpa using hm
    have h₂ : x' = x ∨ x' = x + y := by
      have hm : x' ∈ ({x', x' + y'} : Finset ℕ) := by simp
      rw [← he] at hm
      simpa using hm
    have h₃ : x + y = x' ∨ x + y = x' + y' := by
      have hm : x + y ∈ ({x, x + y} : Finset ℕ) := by simp
      rw [he] at hm
      simpa using hm
    exact Prod.ext (show x = x' by omega)
      (Prod.ext (show y = y' by omega) (show z = z' by omega))
  · intro v hv
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hv
    obtain ⟨x, u, hne, rfl⟩ := card_eq_two.mp hcard
    have hx := mem_Ioo.mp (hsub (show x ∈ ({x, u} : Finset ℕ) by simp))
    have hu := mem_Ioo.mp (hsub (show u ∈ ({x, u} : Finset ℕ) by simp))
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(x, u - x, n - u), (mem_comp n _ _ _).mpr ?_, ?_⟩
      · omega
      · change ({x, x + (u - x)} : Finset ℕ) = {x, u}
        rw [show x + (u - x) = u by omega]
    · refine ⟨(u, x - u, n - x), (mem_comp n _ _ _).mpr ?_, ?_⟩
      · omega
      · change ({u, u + (x - u)} : Finset ℕ) = {x, u}
        rw [show u + (x - u) = x by omega, Finset.pair_comm]

private theorem card_first (n : ℕ) :
    (firstBad n).card = if n % 2 = 0 then n / 2 - 1 else 0 := by
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have hs : (Ioo 0 (n / 2)).card = n / 2 - 1 := by simp
    rw [← hs]
    refine card_bij (fun t _ => t.2.1) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      obtain ⟨hx, hy, hz, hs⟩ := (mem_comp n x y z).mp ht
      rw [mem_Ioo]
      change x = y + z at he
      change 0 < y ∧ y < n / 2
      omega
    · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he
      obtain ⟨ht, h⟩ := mem_filter.mp ht
      obtain ⟨ht', h'⟩ := mem_filter.mp ht'
      have hs := ((mem_comp n x y z).mp ht).2.2.2
      have hs' := ((mem_comp n x' y' z').mp ht').2.2.2
      change x = y + z at h
      change x' = y' + z' at h'
      change y = y' at he
      exact Prod.ext (show x = x' by omega) (Prod.ext he (show z = z' by omega))
    · intro y hy
      rw [mem_Ioo] at hy
      refine ⟨(n / 2, y, n / 2 - y), mem_filter.mpr ⟨(mem_comp n _ _ _).mpr ?_, ?_⟩, rfl⟩
      · omega
      · change n / 2 = y + (n / 2 - y)
        omega
  · rw [if_neg hn, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    have hs := ((mem_comp n x y z).mp ht).2.2.2
    change x = y + z at he
    omega

private theorem card_last (n : ℕ) : (lastBad n).card = (firstBad n).card := by
  refine card_bij (fun t _ => (t.2.2, t.2.1, t.1)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨hx, hy, hz, hs⟩ := (mem_comp n x y z).mp ht
    change z = x + y at he
    exact mem_filter.mpr ⟨(mem_comp n z y x).mpr ⟨hz, hy, hx, by omega⟩, by
      change z = y + x
      omega⟩
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ he
    obtain ⟨hz, hy, hx⟩ := (by simpa only [Prod.mk.injEq] using he :
      z = z' ∧ y = y' ∧ x = x')
    exact Prod.ext hx (Prod.ext hy hz)
  · rintro ⟨x, y, z⟩ ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨hx, hy, hz, hs⟩ := (mem_comp n x y z).mp ht
    change x = y + z at he
    refine ⟨(z, y, x), mem_filter.mpr ⟨(mem_comp n z y x).mpr
      ⟨hz, hy, hx, by omega⟩, ?_⟩, rfl⟩
    change x = z + y
    omega

private theorem card_mirror (n : ℕ) : (mirror n).card = (n - 1) / 2 := by
  have hs : (Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by simp
  rw [← hs]
  refine card_bij (fun t _ => t.1) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨hx, hy, hz, hs⟩ := (mem_comp n x y z).mp ht
    change x = z at he
    rw [mem_Icc]
    omega
  · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' he
    obtain ⟨ht, h⟩ := mem_filter.mp ht
    obtain ⟨ht', h'⟩ := mem_filter.mp ht'
    have hs := ((mem_comp n x y z).mp ht).2.2.2
    have hs' := ((mem_comp n x' y' z').mp ht').2.2.2
    change x = z at h
    change x' = z' at h'
    change x = x' at he
    exact Prod.ext he (Prod.ext (show y = y' by omega) (show z = z' by omega))
  · intro x hx
    rw [mem_Icc] at hx
    refine ⟨(x, n - 2 * x, x), mem_filter.mpr ⟨(mem_comp n _ _ _).mpr ?_, rfl⟩, rfl⟩
    omega

private theorem card_constant (n : ℕ) (hn : 0 < n) :
    (constant n).card = if n % 3 = 0 then 1 else 0 := by
  have positive (x y z : ℕ) (ht : (x, y, z) ∈ constant n) :
      x = y ∧ x = z ∧ 0 < x ∧ x + y + z = n := by
    obtain ⟨ht, hxy⟩ := mem_filter.mp ht
    obtain ⟨ht, hxz⟩ := mem_filter.mp ht
    obtain ⟨hx, _, _, hs⟩ := (mem_comp n x y z).mp ht
    exact ⟨hxy, hxz, hx, hs⟩
  by_cases he : n % 3 = 0
  · rw [if_pos he]
    have hs : constant n = {(n / 3, n / 3, n / 3)} := by
      ext t
      obtain ⟨x, y, z⟩ := t
      rw [mem_singleton]
      constructor
      · intro ht
        obtain ⟨hxy, hxz, hx, hs⟩ := positive x y z ht
        exact Prod.ext (show x = n / 3 by omega)
          (Prod.ext (show y = n / 3 by omega) (show z = n / 3 by omega))
      · intro ht
        rw [ht]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_comp n _ _ _).mpr
          ⟨by omega, by omega, by omega, by omega⟩, rfl⟩, rfl⟩
    rw [hs, card_singleton]
  · rw [if_neg he, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ ht
    obtain ⟨hxy, hxz, hx, hs⟩ := positive x y z ht
    omega

private theorem total_card (n : ℕ) :
    a n + ((firstBad n).card + (lastBad n).card +
      ((mirror n).card - (constant n).card)) = (comp n).card := by
  let mid := mirror n \ constant n
  let bad := firstBad n ∪ lastBad n ∪ mid
  have ht : bad ⊆ comp n := by
    intro t ht
    simp only [bad, mid, mem_union, mem_sdiff, firstBad, lastBad, mirror, mem_filter] at ht
    tauto
  have hfl : Disjoint (firstBad n) (lastBad n) := by
    rw [disjoint_left]
    rintro ⟨x, y, z⟩ hf hl
    obtain ⟨ht, hf⟩ := mem_filter.mp hf
    have hy := ((mem_comp n x y z).mp ht).2.1
    have hl := (mem_filter.mp hl).2
    change x = y + z at hf
    change z = x + y at hl
    omega
  have hmid : Disjoint (firstBad n ∪ lastBad n) mid := by
    rw [disjoint_left]
    rintro ⟨x, y, z⟩ ht hm
    have hm' : (x, y, z) ∈ mirror n := (mem_sdiff.mp hm).1
    obtain ⟨hc, he⟩ := mem_filter.mp hm'
    have hy := ((mem_comp n x y z).mp hc).2.1
    change x = z at he
    rcases mem_union.mp ht with h | h
    · have hf := (mem_filter.mp h).2
      change x = y + z at hf
      omega
    · have hl := (mem_filter.mp h).2
      change z = x + y at hl
      omega
  have ha : (comp n \ bad).card = a n := by
    unfold a
    congr 1
    ext t
    obtain ⟨x, y, z⟩ := t
    simp only [bad, mid, mem_sdiff, mem_union, firstBad, lastBad, constant, mirror,
      mem_filter, mem_comp, mem_product, mem_Icc]
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> by_cases hz : 0 < z <;>
      by_cases hs : x + y + z = n
    all_goals first
      | rw [distinct_sums hx hy hz]; omega
      | omega
  have hsub : constant n ⊆ mirror n := filter_subset _ _
  have hb : bad.card =
      (firstBad n).card + (lastBad n).card + ((mirror n).card - (constant n).card) := by
    change ((firstBad n ∪ lastBad n) ∪ mid).card = _
    rw [card_union_of_disjoint hmid, card_union_of_disjoint hfl]
    exact congrArg _ (card_sdiff_of_subset hsub)
  simpa only [ha, hb] using card_sdiff_add_card_eq_card ht

private theorem twice_choose (k : ℕ) :
    2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith only [ih]

private theorem twice_a (n : ℕ) (hn : 0 < n) :
    2 * (a n : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) - ((n : ℤ) - 1) +
      (if n % 2 = 0 then 5 - 2 * (n : ℤ) else 0) + (if n % 3 = 0 then 2 else 0) := by
  by_cases hn2 : 2 ≤ n
  · have h := total_card n
    rw [card_comp, card_last, card_first, card_mirror, card_constant n hn] at h
    have hm : (constant n).card ≤ (mirror n).card := card_le_card (filter_subset _ _)
    rw [card_mirror, card_constant n hn] at hm
    have hc := twice_choose (n - 1)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hc
    have heq : (a n : ℤ) +
        (if n % 2 = 0 then ((n / 2 - 1 : ℕ) : ℤ) else 0) +
        (if n % 2 = 0 then ((n / 2 - 1 : ℕ) : ℤ) else 0) +
        (((n - 1) / 2 : ℕ) : ℤ) - (if n % 3 = 0 then 1 else 0) =
        ((n - 1).choose 2 : ℤ) := by
      by_cases h2 : n % 2 = 0 <;> by_cases h3 : n % 3 = 0 <;>
        simp [h2, h3] at h hm ⊢ <;> omega
    by_cases h2 : n % 2 = 0 <;> by_cases h3 : n % 3 = 0 <;>
      simp [h2, h3] at heq ⊢
    all_goals
      have hl : ((n : ℤ) - 1) * ((n : ℤ) - 2) = 2 * ((n - 1).choose 2 : ℤ) := by
        nlinarith only [hc]
      rw [hl]
      omega
  · have he : n = 1 := by omega
    subst n
    decide +kernel

open OMA.S_oeis_a325688

private theorem shifted_twice_a (n k : ℕ) (hn : 7 < n) (hk : k ≤ 7) :
    2 * (a (n - k) : ℤ) =
      ((n : ℤ) - k - 1) * ((n : ℤ) - k - 2) - ((n : ℤ) - k - 1) +
        (if (n % 6 + 12 - k) % 2 = 0 then 5 - 2 * ((n : ℤ) - k) else 0) +
        (if (n % 6 + 12 - k) % 3 = 0 then 2 else 0) := by
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
  have hmod2 : (n - k) % 2 = (n % 6 + 12 - k) % 2 := by omega
  have hmod3 : (n - k) % 3 = (n % 6 + 12 - k) % 3 := by omega
  rw [twice_a (n - k) (by omega), hcast, hmod2, hmod3]

private theorem barker_recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) +
      a (n - 7) := by
  have h0 := shifted_twice_a n 0 hn (by decide)
  have h2 := shifted_twice_a n 2 hn (by decide)
  have h3 := shifted_twice_a n 3 hn (by decide)
  have h4 := shifted_twice_a n 4 hn (by decide)
  have h5 := shifted_twice_a n 5 hn (by decide)
  have h7 := shifted_twice_a n 7 hn (by decide)
  have hBound := Nat.mod_lt n (by decide : 0 < 6)
  have hCases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨
      n % 6 = 5 := by omega
  have hDoubled : 2 * (a n : ℤ) =
      2 * (2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7)) := by
    rcases hCases with h | h | h | h | h | h
    all_goals
      norm_num [h] at h0 h2 h3 h4 h5 h7
      linear_combination h0 - 2 * h2 - h3 + h4 + 2 * h5 - h7
  exact mul_left_cancel₀ (by norm_num) hDoubled

private theorem barker_series :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X : PowerSeries ℤ) ^ 3 *
        (1 + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + 5 * PowerSeries.X ^ 4)) := by
  let F : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)
  let X : PowerSeries ℤ := PowerSeries.X
  let C : ℤ →+* PowerSeries ℤ := PowerSeries.C
  change F * ((1 - X)^3 * (1 + X)^2 * (1 + X + X^2)) =
    X^3 * (1 + 2 * X^2 + 4 * X^3 + 5 * X^4)
  have hDen : F * ((1 - X)^3 * (1 + X)^2 * (1 + X + X^2)) =
      F - C 2 * (F * X^2) - F * X^3 + F * X^4 + C 2 * (F * X^5) - F * X^7 := by
    simp only [map_ofNat]
    ring
  have hNum : X^3 * (1 + 2 * X^2 + 4 * X^3 + 5 * X^4) =
      X^3 + C 2 * X^5 + C 4 * X^6 + C 5 * X^7 := by
    simp only [map_ofNat]
    ring
  rw [hDen, hNum]
  apply PowerSeries.ext
  intro n
  have hNumerator :
      PowerSeries.coeff n (X^3 + C 2 * X^5 + C 4 * X^6 + C 5 * X^7) =
        (if n = 3 then (1 : ℤ) else 0) + (if n = 5 then 2 else 0) +
          (if n = 6 then 4 else 0) + (if n = 7 then 5 else 0) := by
    simp only [C, X, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow]
  rw [hNumerator]
  simp only [C, X, F, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hn : n ≤ 7
  · have h0 : a 0 = 0 := by decide
    have h1 : a 1 = 0 := by have h := twice_a 1 (by decide); norm_num at h; omega
    have h2 : a 2 = 0 := by have h := twice_a 2 (by decide); norm_num at h; omega
    have h3 : a 3 = 1 := by have h := twice_a 3 (by decide); norm_num at h; omega
    have h4 : a 4 = 0 := by have h := twice_a 4 (by decide); norm_num at h; omega
    have h5 : a 5 = 4 := by have h := twice_a 5 (by decide); norm_num at h; omega
    have h6 : a 6 = 5 := by have h := twice_a 6 (by decide); norm_num at h; omega
    have h7 : a 7 = 12 := by have h := twice_a 7 (by decide); norm_num at h; omega
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7]
  · have hrec := barker_recurrence n (by omega)
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_pos (show 7 ≤ n by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega), mul_zero, add_zero]
    linarith only [hrec]

end OMA.S_oeis_a325688

theorem OMA.solution : type_of% @OMA.S_oeis_a325688.main :=
  ⟨OMA.S_oeis_a325688.barker_series, OMA.S_oeis_a325688.barker_recurrence⟩
