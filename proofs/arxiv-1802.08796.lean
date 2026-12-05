import OMAStatements.S_arxiv_1802_08796

open scoped BigOperators

open OMA.S_arxiv_1802_08796

namespace OMA.CycleCutBasis
noncomputable section
open Classical

private theorem path_eq {n : ℕ} {x y : Path n}
    (h : ∀ k, x.valueAt k = y.valueAt k) : x = y := by
  cases x; cases y
  congr
  funext k
  exact h k

private theorem path_bounded {n : ℕ} (x : Path n) (k : ℕ) :
    0 ≤ x.valueAt k ∧ x.valueAt k ≤ k := by
  induction k with
  | zero => simp [x.start]
  | succ k ih =>
    by_cases hk : k < n
    · have hs := x.step k hk
      omega
    · rw [x.tail (k+1) (by omega), ← x.tail k (by omega)]
      omega

def OrderedPair {n : ℕ} (x y : Path n) : Prop :=
  (∀ k ≤ n, 0 ≤ x.valueAt k - y.valueAt k ∧ x.valueAt k - y.valueAt k ≤ 2) ∧
  (∀ k j, k ≤ j → j ≤ n → x.valueAt k - y.valueAt k = 2 → x.valueAt j - y.valueAt j = 2)

def bitDiff {n : ℕ} (x y : Path n) (k : ℕ) : ℤ := x.valueAt k - y.valueAt k
def pairTotal {n : ℕ} (x y : Path n) (k : ℕ) : ℤ := x.valueAt k + y.valueAt k

private theorem constant_tail_exists {n : ℕ} (x y : Path n) :
    ∃ k, ∀ j, k ≤ j → j ≤ n → bitDiff x y j = bitDiff x y n := by
  use n
  intro j h₁ h₂
  have heq : j = n := by omega
  rw [heq]

-- Beyond the last unequal bit, both paths have identical increments.
private def lastDiff {n : ℕ} (x y : Path n) : ℕ :=
  Nat.find (constant_tail_exists x y)

private theorem lastDiff_le {n : ℕ} (x y : Path n) : lastDiff x y ≤ n := by
  apply Nat.find_min'
  intro j h₁ h₂
  have heq : j = n := by omega
  rw [heq]

private theorem diff_constant {n : ℕ} {x y : Path n} {j : ℕ}
    (h₁ : lastDiff x y ≤ j) (h₂ : j ≤ n) : bitDiff x y j = bitDiff x y n :=
  Nat.find_spec (constant_tail_exists x y) j h₁ h₂

private theorem lastDiff_odd_step {n : ℕ} (x y : Path n) {k : ℕ}
    (h : lastDiff x y = k + 1) :
    pairTotal x y (k+1) = pairTotal x y k + 1 := by
  have hk : k < n := by have := lastDiff_le x y; omega
  have hne : bitDiff x y k ≠ bitDiff x y (k+1) := by
    intro heq
    have hmin : lastDiff x y ≤ k := by
      apply Nat.find_min'
      intro j hj hjn
      by_cases hjk : j = k
      · subst j
        rw [heq, diff_constant (by omega) (by omega)]
      · exact diff_constant (by omega) hjn
    omega
  have hx := x.step k hk
  have hy := y.step k hk
  unfold bitDiff at hne
  unfold pairTotal
  omega

-- Keep the prefix gap as small as parity permits. When the two end counts
-- must differ by two, place the final change at the last unequal bit.
private def adjustedDiff {n : ℕ} (x y : Path n) (k : ℕ) : ℤ :=
  if lastDiff x y ≤ k ∧ pairTotal x y n % 4 = 2 then 2 else pairTotal x y k % 2

private theorem adjustedDiff_start {n : ℕ} (x y : Path n) :
    adjustedDiff x y 0 = 0 := by
  have hstart : pairTotal x y 0 = 0 := by simp [pairTotal, x.start, y.start]
  unfold adjustedDiff
  rw [hstart]
  split_ifs with h
  · have hd := diff_constant (x := x) (y := y) (j := 0) h.1 (Nat.zero_le _)
    have hex := x.evenEnd
    have hey := y.evenEnd
    simp [bitDiff, x.start, y.start] at hd
    unfold pairTotal at h
    omega
  · simp

private theorem adjustedDiff_end {n : ℕ} (x y : Path n) :
    adjustedDiff x y n = pairTotal x y n % 4 := by
  have hex := x.evenEnd
  have hey := y.evenEnd
  unfold adjustedDiff pairTotal
  have hle := lastDiff_le x y
  split_ifs <;> omega

private theorem adjustedDiff_parity {n : ℕ} (x y : Path n) (k : ℕ) (hk : k ≤ n) :
    adjustedDiff x y k % 2 = pairTotal x y k % 2 := by
  unfold adjustedDiff
  split_ifs with h
  · have hd := diff_constant (x := x) h.1 hk
    have hx := x.evenEnd
    have hy := y.evenEnd
    unfold pairTotal at *
    unfold bitDiff at hd
    omega
  · omega

private theorem adjustedDiff_step {n : ℕ} (x y : Path n) (k : ℕ) (hk : k < n) :
    let s := pairTotal x y (k+1) - pairTotal x y k
    let d := adjustedDiff x y (k+1) - adjustedDiff x y k
    0 ≤ s+d ∧ s+d ≤ 2 ∧ 0 ≤ s-d ∧ s-d ≤ 2 := by
  dsimp
  have hx := x.step k hk
  have hy := y.step k hk
  unfold adjustedDiff
  by_cases hcross : lastDiff x y = k + 1
  · have hs := lastDiff_odd_step x y hcross
    have hd := diff_constant (x := x) (y := y) (j := k+1) (by omega) (by omega)
    have he := x.evenEnd
    have hf := y.evenEnd
    unfold pairTotal at *
    unfold bitDiff at hd
    split_ifs <;> omega
  · unfold pairTotal
    split_ifs <;> omega

private def adjust {n : ℕ} (x y : Path n) (upper : Bool) : Path n where
  valueAt k := let j := min k n
    (pairTotal x y j + (if upper then 1 else -1) * adjustedDiff x y j) / 2
  start := by simp [adjustedDiff_start, pairTotal, x.start, y.start]
  step := by
    intro k hk
    have hs := adjustedDiff_step x y k hk
    dsimp at hs
    have h₁ := adjustedDiff_parity x y k (by omega)
    have h₂ := adjustedDiff_parity x y (k+1) (by omega)
    simp only [Nat.min_eq_left (show k ≤ n by omega),
      Nat.min_eq_left (show k+1 ≤ n by omega)]
    cases upper <;> simp <;> omega
  tail := by intro k hk; simp [Nat.min_eq_right hk]
  evenEnd := by
    have he := adjustedDiff_end x y
    have hx := x.evenEnd
    have hy := y.evenEnd
    unfold pairTotal at he ⊢
    cases upper <;> simp [he] <;> omega

private theorem adjust_values {n : ℕ} (x y : Path n) {k : ℕ} (hk : k ≤ n) :
    (adjust x y true).valueAt k + (adjust x y false).valueAt k = pairTotal x y k ∧
    (adjust x y true).valueAt k - (adjust x y false).valueAt k = adjustedDiff x y k := by
  have h := adjustedDiff_parity x y k hk
  simp [adjust, Nat.min_eq_left hk]
  omega

private theorem adjust_ordered {n : ℕ} (x y : Path n) :
    OrderedPair (adjust x y true) (adjust x y false) := by
  constructor
  · intro k hk
    rw [(adjust_values x y hk).2]
    unfold adjustedDiff
    split_ifs <;> omega
  · intro k j hkj hj h
    rw [(adjust_values x y (by omega)).2] at h
    rw [(adjust_values x y hj).2]
    unfold adjustedDiff at h ⊢
    split_ifs at h ⊢ <;> omega

private theorem adjustedDiff_le_abs {n : ℕ} (x y : Path n) {k : ℕ} (hk : k ≤ n) :
    adjustedDiff x y k ≤ |bitDiff x y k| := by
  unfold adjustedDiff
  split_ifs with h
  · have hd := diff_constant (x := x) h.1 hk
    have hx := x.evenEnd
    have hy := y.evenEnd
    unfold pairTotal at *
    unfold bitDiff at *
    rw [abs_eq_max_neg]
    apply le_max_iff.mpr
    omega
  · unfold bitDiff pairTotal
    rw [abs_eq_max_neg]
    apply le_max_iff.mpr
    omega


private def aggregate {n : ℕ} (x : Path n) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), x.valueAt k

private def energy {n : ℕ} (x : Path n) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), x.valueAt k ^ 2

private def bound (n : ℕ) : ℤ := ((n + 1 : ℤ) * n) ^ 2

-- The first term minimizes the sum of the squared prefix counts. The second
-- and third terms favor keeping the sign of the prefix difference consistent
-- when the first term ties.
private def score {n : ℕ} (x : Path n) : ℤ :=
  (2 * bound n + 1) * energy x + bound n - aggregate x ^ 2

private theorem aggregate_sq_le {n : ℕ} (x : Path n) : aggregate x ^ 2 ≤ bound n := by
  have hl : 0 ≤ aggregate x := Finset.sum_nonneg fun k _ => (path_bounded x k).1
  have hu : aggregate x ≤ (n + 1 : ℤ) * n := by
    calc
      aggregate x ≤ ∑ _k ∈ Finset.range (n+1), (n : ℤ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hx := (path_bounded x k).2
        exact le_trans hx (by exact_mod_cast (show k ≤ n by omega))
      _ = _ := by
        simp
  unfold bound
  exact pow_le_pow_left₀ hl hu 2

private theorem score_nonneg {n : ℕ} (x : Path n) : 0 ≤ score x := by
  have he : 0 ≤ energy x := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hb : 0 ≤ bound n := sq_nonneg _
  have hm := mul_nonneg (show 0 ≤ 2 * bound n + 1 by omega) he
  have hs := aggregate_sq_le x
  unfold score
  omega

private theorem adjust_decreases {n : ℕ} {x y : Path n}
    (h : ¬OrderedPair x y ∧ ¬OrderedPair y x) :
    score (adjust x y true) + score (adjust x y false) < score x + score y := by
  let a := adjust x y true
  let b := adjust x y false
  have hd (k : ℕ) (hk : k ≤ n) :
      0 ≤ a.valueAt k - b.valueAt k ∧ a.valueAt k - b.valueAt k ≤ |x.valueAt k - y.valueAt k| := by
    change _ ∧ _ ≤ |bitDiff x y k|
    rw [(adjust_values x y hk).2]
    exact ⟨by have := ((adjust_ordered x y).1 k hk).1; rwa [(adjust_values x y hk).2] at this,
      adjustedDiff_le_abs x y hk⟩
  have hs (k : ℕ) (hk : k ≤ n) : a.valueAt k + b.valueAt k = x.valueAt k + y.valueAt k :=
    (adjust_values x y hk).1
  have heb (k : ℕ) (hk : k ≤ n) :
      a.valueAt k ^ 2 + b.valueAt k ^ 2 ≤ x.valueAt k ^ 2 + y.valueAt k ^ 2 := by
    have hsq := pow_le_pow_left₀ (hd k hk).1 (hd k hk).2 2
    rw [sq_abs] at hsq
    nlinarith only [hsq, congrArg (fun z : ℤ => z ^ 2) (hs k hk)]
  have he : energy a + energy b ≤ energy x + energy y := by
    unfold energy
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk => heb k (by simpa using hk)
  rcases lt_or_eq_of_le he with hlt | heq
  · have ha := aggregate_sq_le a
    have hb := aggregate_sq_le b
    have hx := aggregate_sq_le x
    have hy := aggregate_sq_le y
    have hbound : 0 ≤ bound n := sq_nonneg _
    have hgap : 1 ≤ energy x + energy y - (energy a + energy b) := by omega
    have hmul := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * bound n + 1 by omega)
    change score a + score b < score x + score y
    unfold score
    nlinarith only [hmul, hx, hy, sq_nonneg (aggregate a), sq_nonneg (aggregate b)]
  · have hpoint (k : ℕ) (hk : k ≤ n) :
        a.valueAt k - b.valueAt k = |x.valueAt k - y.valueAt k| := by
      have hsum := heq
      unfold energy at hsum
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hsum
      have hterm := (Finset.sum_eq_sum_iff_of_le
        (fun j hj => heb j (by simpa using hj))).mp hsum k (by simpa using hk)
      have hsquares : (a.valueAt k - b.valueAt k) ^ 2 = |x.valueAt k - y.valueAt k| ^ 2 := by
        rw [sq_abs]
        nlinarith only [hterm, congrArg (fun z : ℤ => z ^ 2) (hs k hk)]
      exact (pow_left_inj₀ (hd k hk).1 (abs_nonneg _) (by decide : 2 ≠ 0)).mp hsquares
    have hpos : ∃ k ≤ n, y.valueAt k < x.valueAt k := by
      by_contra! hn
      apply h.2
      constructor
      · intro k hk
        have hdle := (adjust_ordered x y).1 k hk
        rw [hpoint k hk, abs_of_nonpos (sub_nonpos.mpr (hn k hk)), neg_sub] at hdle
        exact hdle
      · intro k j hkj hj htwo
        have hk : k ≤ n := by omega
        have hk' := hpoint k hk
        have hj' := hpoint j hj
        rw [abs_of_nonpos (sub_nonpos.mpr (hn k hk)), neg_sub, htwo] at hk'
        rw [abs_of_nonpos (sub_nonpos.mpr (hn j hj)), neg_sub] at hj'
        rw [← hj']
        exact (adjust_ordered x y).2 k j hkj hj hk'
    have hneg : ∃ k ≤ n, x.valueAt k < y.valueAt k := by
      by_contra! hn
      apply h.1
      constructor
      · intro k hk
        have hdle := (adjust_ordered x y).1 k hk
        rw [hpoint k hk, abs_of_nonneg (sub_nonneg.mpr (hn k hk))] at hdle
        exact hdle
      · intro k j hkj hj htwo
        have hk : k ≤ n := by omega
        have hk' := hpoint k hk
        have hj' := hpoint j hj
        rw [abs_of_nonneg (sub_nonneg.mpr (hn k hk)), htwo] at hk'
        rw [abs_of_nonneg (sub_nonneg.mpr (hn j hj))] at hj'
        rw [← hj']
        exact (adjust_ordered x y).2 k j hkj hj hk'
    have ht : aggregate a + aggregate b = aggregate x + aggregate y := by
      unfold aggregate
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => hs k (by simpa using hk)
    have hdiff : |aggregate x - aggregate y| < aggregate a - aggregate b := by
      rw [abs_eq_max_neg, max_lt_iff]
      unfold aggregate
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      constructor
      · obtain ⟨k,hk,hlt⟩ := hneg
        refine Finset.sum_lt_sum (fun j hj => ?_) ⟨k, by simpa using hk, ?_⟩
        · rw [hpoint j (by simpa using hj)]
          exact le_abs_self _
        · rw [hpoint k hk, abs_of_neg (sub_neg.mpr hlt)]
          omega
      · obtain ⟨k,hk,hlt⟩ := hpos
        refine Finset.sum_lt_sum (fun j hj => ?_) ⟨k, by simpa using hk, ?_⟩
        · rw [hpoint j (by simpa using hj)]
          exact neg_le_abs _
        · rw [hpoint k hk, abs_of_pos (sub_pos.mpr hlt)]
          omega
    have hsquares := pow_lt_pow_left₀ hdiff (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hsquares
    change score a + score b < score x + score y
    unfold score
    nlinarith only [hsquares, congrArg (fun z : ℤ => z ^ 2) ht,
      congrArg (fun z : ℤ => (2 * bound n + 1) * z) heq]


private theorem crossing {d : ℕ} {f g : Fin d → ℤ} (h : ∑ i, f i = ∑ i, g i)
    {i : Fin d} (hi : f i < g i) : ∃ j, g j < f j := by
  by_contra! hn
  have hlt := Finset.sum_lt_sum (fun j _ => hn j) ⟨i, Finset.mem_univ i, hi⟩
  omega

private def OrderedFamily {n d : ℕ} (f : Fin d → Path n) : Prop :=
  ∀ i j, i < j → OrderedPair (f i) (f j)

private theorem ordered_terminal {n d : ℕ} {f g : Fin d → Path n}
    (hf : OrderedFamily f) (hg : OrderedFamily g)
    (h : ∑ i, (f i).valueAt n = ∑ i, (g i).valueAt n) :
    ∀ i, (f i).valueAt n = (g i).valueAt n := by
  have deny {a b : Fin d → Path n} (ha : OrderedFamily a) (hb : OrderedFamily b)
      {i j : Fin d} (hi : (a i).valueAt n < (b i).valueAt n)
      (hj : (b j).valueAt n < (a j).valueAt n) : False := by
    have hai := (a i).evenEnd
    have haj := (a j).evenEnd
    have hbi := (b i).evenEnd
    have hbj := (b j).evenEnd
    rcases lt_trichotomy i j with hij | heq | hji
    · have h₁ := (ha _ _ hij).1 n le_rfl
      have h₂ := (hb _ _ hij).1 n le_rfl
      omega
    · subst j
      omega
    · have h₁ := (ha _ _ hji).1 n le_rfl
      have h₂ := (hb _ _ hji).1 n le_rfl
      omega
  intro i
  rcases lt_trichotomy ((f i).valueAt n) ((g i).valueAt n) with hi | hi | hi
  · obtain ⟨j,hj⟩ := crossing h hi
    exact (deny hf hg hi hj).elim
  · exact hi
  · obtain ⟨j,hj⟩ := crossing h.symm hi
    exact (deny hg hf hi hj).elim

-- A gap of two is permanent in an ordered pair. Consequently a fixed
-- prefix-count column and fixed preceding sum determine the preceding column.
private theorem reverse_uniqueness {n d : ℕ} {f g : Fin d → Path n}
    (hf : OrderedFamily f) (hg : OrderedFamily g)
    {k : ℕ} (hk : k < n) (hsum : ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k)
    (hnext : ∀ i, (f i).valueAt (k+1) = (g i).valueAt (k+1)) :
    ∀ i, (f i).valueAt k = (g i).valueAt k := by
  have deny {a b : Fin d → Path n} (ha : OrderedFamily a) (hb : OrderedFamily b)
      (hn : ∀ i, (a i).valueAt (k+1) = (b i).valueAt (k+1))
      {i j : Fin d} (hi : (a i).valueAt k < (b i).valueAt k)
      (hj : (b j).valueAt k < (a j).valueAt k) : False := by
    have hstepai := (a i).step k hk
    have hstepaj := (a j).step k hk
    have hstepbi := (b i).step k hk
    have hstepbj := (b j).step k hk
    have hni := hn i
    have hnj := hn j
    have hk' : k + 1 ≤ n := by omega
    rcases lt_trichotomy i j with hij | heq | hji
    · have hprevA := (ha _ _ hij).1 k (by omega)
      have hprevB := (hb _ _ hij).1 k (by omega)
      have hnextA := (ha _ _ hij).1 (k+1) hk'
      have hpersistB := (hb _ _ hij).2 k (k+1) (by omega) hk'
      omega
    · subst j
      omega
    · have hprevA := (ha _ _ hji).1 k (by omega)
      have hprevB := (hb _ _ hji).1 k (by omega)
      have hnextB := (hb _ _ hji).1 (k+1) hk'
      have hpersistA := (ha _ _ hji).2 k (k+1) (by omega) hk'
      omega
  intro i
  rcases lt_trichotomy ((f i).valueAt k) ((g i).valueAt k) with hi | hi | hi
  · obtain ⟨j,hj⟩ := crossing hsum hi
    exact (deny hf hg hnext hi hj).elim
  · exact hi
  · obtain ⟨j,hj⟩ := crossing hsum.symm hi
    exact (deny hg hf (fun j => (hnext j).symm) hi hj).elim

private theorem family_uniqueness {n d : ℕ} {f g : Fin d → Path n}
    (hf : OrderedFamily f) (hg : OrderedFamily g)
    (hsum : ∀ k ≤ n, ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k) :
    f = g := by
  have h (t : ℕ) : t ≤ n → ∀ i, (f i).valueAt (n-t) = (g i).valueAt (n-t) := by
    induction t with
    | zero =>
      intro _
      simpa using ordered_terminal hf hg (hsum n le_rfl)
    | succ t ih =>
      intro ht
      apply reverse_uniqueness hf hg (by omega) (hsum _ (by omega))
      have heq : n - (t + 1) + 1 = n - t := by omega
      rw [heq]
      exact ih (by omega)
  funext i
  apply path_eq
  intro k
  by_cases hk : k ≤ n
  · simpa [Nat.sub_sub_self hk] using h (n-k) (by omega) i
  · rw [(f i).tail k (by omega), (g i).tail k (by omega)]
    simpa using h 0 (Nat.zero_le _) i


def Fiber {n : ℕ} (m m' : Multiset (Path n)) : Prop :=
  m.card = m'.card ∧
    ∀ k ≤ n, (m.map (fun x => x.valueAt k)).sum = (m'.map (fun x => x.valueAt k)).sum

private def Normal {n : ℕ} (m : Multiset (Path n)) : Prop :=
  ∀ x ∈ m, ∀ y ∈ m, OrderedPair x y ∨ OrderedPair y x

private theorem aggregate_lt {n : ℕ} {x y : Path n} (h : OrderedPair x y)
    (hne : x ≠ y) : aggregate y < aggregate x := by
  have hle k (hk : k ∈ Finset.range (n+1)) : y.valueAt k ≤ x.valueAt k :=
    sub_nonneg.mp (h.1 k (by simpa using hk)).1
  have hwt : ∃ k ∈ Finset.range (n+1), y.valueAt k < x.valueAt k := by
    by_contra! hn
    apply hne
    apply path_eq
    intro k
    by_cases hk : k ≤ n
    · exact le_antisymm (hn k (by simpa using hk)) (hle k (by simpa using hk))
    · rw [x.tail k (by omega), y.tail k (by omega)]
      exact le_antisymm (hn n (by simp)) (hle n (by simp))
  exact Finset.sum_lt_sum hle hwt

private def sortedList {n : ℕ} (m : Multiset (Path n)) : List (Path n) :=
  m.toList.mergeSort (fun x y => decide (aggregate y ≤ aggregate x))

private theorem sortedList_eq {n : ℕ} (m : Multiset (Path n)) :
    (sortedList m : Multiset (Path n)) = m :=
  (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList m)

private theorem sorted_ordered {n : ℕ} {m : Multiset (Path n)} (h : Normal m) :
    OrderedFamily (sortedList m).get := by
  have hs := List.pairwise_mergeSort
    (le := fun (x y : Path n) => decide (aggregate y ≤ aggregate x))
    (by intro a b c; simp; omega)
    (by intro a b; simp; omega) m.toList
  intro i j hij
  have hle := List.pairwise_iff_getElem.mp hs i j i.isLt j.isLt hij
  simp only [decide_eq_true_eq] at hle
  change aggregate ((sortedList m).get j) ≤ aggregate ((sortedList m).get i) at hle
  have hi : (sortedList m).get i ∈ m := by
    exact (congrArg (fun t : Multiset (Path n) => (sortedList m).get i ∈ t)
      (sortedList_eq m)).mp (List.getElem_mem i.isLt)
  have hj : (sortedList m).get j ∈ m := by
    exact (congrArg (fun t : Multiset (Path n) => (sortedList m).get j ∈ t)
      (sortedList_eq m)).mp (List.getElem_mem j.isLt)
  rcases h _ hi _ hj with hp | hp
  · exact hp
  · by_cases heq : (sortedList m).get i = (sortedList m).get j
    · rw [heq] at hp ⊢
      exact hp
    · exact (not_lt_of_ge hle (aggregate_lt hp (Ne.symm heq))).elim

private theorem normal_unique {n : ℕ} {m m' : Multiset (Path n)}
    (h : Fiber m m') (hm : Normal m) (hm' : Normal m') : m = m' := by
  let l := sortedList m
  let l' := sortedList m'
  have hl : (l : Multiset (Path n)) = m := sortedList_eq m
  have hl' : (l' : Multiset (Path n)) = m' := sortedList_eq m'
  have hlen : l.length = l'.length := by
    rw [← hl, ← hl'] at h
    exact h.1
  let f := l.get
  let g : Fin l.length → Path n := fun i => l'.get (Fin.cast hlen i)
  have hf : OrderedFamily f := sorted_ordered hm
  have hg : OrderedFamily g := by
    intro i j hij
    exact sorted_ordered hm' _ _ hij
  have hsum (k : ℕ) (hk : k ≤ n) :
      ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k := by
    change ∑ i, (l.get i).valueAt k = ∑ i, (l'.get (Fin.cast hlen i)).valueAt k
    have eqsum (r : List (Path n)) :
        ∑ i, (r.get i).valueAt k = (r.map (fun x => x.valueAt k)).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun x : Path n => x.valueAt k) ∘ r.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
    rw [eqsum l]
    have hcast := Equiv.sum_comp (Fin.castOrderIso hlen).toEquiv
      (fun j => (l'.get j).valueAt k)
    change (∑ i : Fin l.length, (l'.get (Fin.cast hlen i)).valueAt k) =
      (∑ j : Fin l'.length, (l'.get j).valueAt k) at hcast
    rw [hcast, eqsum l']
    have ht := h.2 k hk
    rw [← hl, ← hl'] at ht
    exact ht
  have heq := family_uniqueness hf hg hsum
  have hll : l = l' := by
    apply List.ext_get hlen
    intro j hj hj'
    exact congrFun heq ⟨j,hj⟩
  rw [← hl, ← hl', hll]

private def weight {n : ℕ} (x : Path n) : ℕ := (score x).toNat

private theorem weight_pair_lt {n : ℕ} {x y : Path n}
    (h : ¬OrderedPair x y ∧ ¬OrderedPair y x) :
    weight (adjust x y true) + weight (adjust x y false) < weight x + weight y := by
  have hh := adjust_decreases h
  exact_mod_cast (show (↑(weight (adjust x y true)) : ℤ) + ↑(weight (adjust x y false)) <
      ↑(weight x) + ↑(weight y) by
    simpa only [weight, Int.toNat_of_nonneg (score_nonneg _)] using hh)

private theorem reducible {n : ℕ} {m : Multiset (Path n)} (hm : ¬Normal m) :
    ∃ (x y a b : Path n) (u : Multiset (Path n)),
      m = x ::ₘ y ::ₘ u ∧ Fiber (x ::ₘ y ::ₘ 0) (a ::ₘ b ::ₘ 0) ∧
        weight a + weight b < weight x + weight y := by
  unfold Normal at hm
  push Not at hm
  obtain ⟨x,hx,y,hy,hxy,hyx⟩ := hm
  have hne : x ≠ y := by
    rintro rfl
    apply hxy
    simp [OrderedPair]
  have hle : x ::ₘ y ::ₘ 0 ≤ m := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases hz : z = x
    · subst z
      simpa [hne] using (Nat.succ_le_of_lt (Multiset.count_pos.mpr hx))
    by_cases hz' : z = y
    · subst z
      simpa [hne.symm] using (Nat.succ_le_of_lt (Multiset.count_pos.mpr hy))
    simp [hz, hz']
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp hle
  refine ⟨x,y,adjust x y true,adjust x y false,u,by simpa using hu,?_,weight_pair_lt ⟨hxy,hyx⟩⟩
  constructor
  · simp
  · intro k hk
    simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
      add_zero, pairTotal] using (adjust_values x y hk).1.symm

private theorem normal_reduction {n : ℕ} (m : Multiset (Path n)) :
    ∃ a, Fiber m a ∧ Normal a ∧ MonomialWeight weight a ≤ MonomialWeight weight m := by
  induction hm : MonomialWeight weight m using Nat.strong_induction_on generalizing m with
  | h t ih =>
    by_cases h : Normal m
    · exact ⟨m,⟨rfl,fun _ _ => rfl⟩,h,hm.le⟩
    obtain ⟨x,y,a,b,u,rfl,hfiber,hlt⟩ := reducible h
    let m' := a ::ₘ b ::ₘ u
    have hstep : MonomialWeight weight m' < MonomialWeight weight (x ::ₘ y ::ₘ u) := by
      simp only [MonomialWeight, m', Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
      omega
    obtain ⟨q,hq,hn,hqw⟩ := ih (MonomialWeight weight m') (by omega) m' rfl
    refine ⟨q,⟨by simpa [m'] using hq.1, fun k hk => ?_⟩,hn,le_trans hqw (hstep.le.trans hm.le)⟩
    have hv := hfiber.2 k hk
    have hw := hq.2 k hk
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
      add_zero] at hv
    simp only [m', Multiset.map_cons, Multiset.sum_cons, ← add_assoc] at hw ⊢
    linarith

private theorem quadratic_reduction {n : ℕ} :
    ∃ w : Path n → ℕ, ∀ m m' : Multiset (Path n), Fiber m m' → m ≠ m' →
      MonomialWeight w m' ≤ MonomialWeight w m →
      ∃ (x y a b : Path n) (u : Multiset (Path n)),
        m = x ::ₘ y ::ₘ u ∧ Fiber (x ::ₘ y ::ₘ 0) (a ::ₘ b ::ₘ 0) ∧
          w a + w b < w x + w y := by
  refine ⟨weight,fun m m' h hm hw => reducible ?_⟩
  intro hn
  obtain ⟨q,hq,hnq,hqw⟩ := normal_reduction m'
  have hsame : m = q := normal_unique
    ⟨h.1.trans hq.1, fun k hk => (h.2 k hk).trans (hq.2 k hk)⟩ hn hnq
  by_cases hnm' : Normal m'
  · exact hm (normal_unique h hn hnm')
  · obtain ⟨x,y,a,b,u,rfl,hxy,hab⟩ := reducible hnm'
    let m'' := a ::ₘ b ::ₘ u
    have hf : Fiber (x ::ₘ y ::ₘ u) m'' := by
      refine ⟨by simp [m''],fun k hk => ?_⟩
      have hh := hxy.2 k hk
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
        add_zero] at hh
      simp only [m'', Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
      linarith
    have hstep : MonomialWeight weight m'' < MonomialWeight weight (x ::ₘ y ::ₘ u) := by
      simp only [MonomialWeight,m'',Multiset.map_cons,Multiset.sum_cons, ← add_assoc]
      omega
    obtain ⟨r,hr,hnr,hrw⟩ := normal_reduction m''
    have hmr : m = r := normal_unique
      ⟨(h.1.trans hf.1).trans hr.1,fun k hk =>
        ((h.2 k hk).trans (hf.2 k hk)).trans (hr.2 k hk)⟩ hn hnr
    rw [← hmr] at hrw
    omega


private theorem edgeBit_cast {n : ℕ} (p : Path n) (i : Fin n) :
    (edgeBit p i : ℤ) = p.valueAt (i.val+1) - p.valueAt i.val :=
  Int.toNat_of_nonneg (p.step i.val i.isLt).1

private theorem edgeBit_le_one {n : ℕ} (p : Path n) (i : Fin n) : edgeBit p i ≤ 1 := by
  have h := edgeBit_cast p i
  have hs := (p.step i.val i.isLt).2
  omega

private theorem cutDegree_sum {n : ℕ} (m : Multiset (Path n)) (i : Fin n) :
    cutDegree n m (i,true) + cutDegree n m (i,false) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons p m ih =>
    have hs : cutDegree n (p ::ₘ m) (i,true) = edgeBit p i + cutDegree n m (i,true) := by
      simp [cutDegree]
    have ht : cutDegree n (p ::ₘ m) (i,false) = 1 - edgeBit p i + cutDegree n m (i,false) := by
      simp [cutDegree]
    rw [hs,ht,Multiset.card_cons]
    have hp := edgeBit_le_one p i
    omega

private theorem prefixSum_zero {n : ℕ} (m : Multiset (Path n)) :
    (m.map (fun p => p.valueAt 0)).sum = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons p m ih => simp [p.start,ih]

private theorem prefixSum_step {n : ℕ} (m : Multiset (Path n)) (i : Fin n) :
    (cutDegree n m (i,true) : ℤ) =
      (m.map (fun p => p.valueAt (i.val+1))).sum - (m.map (fun p => p.valueAt i.val)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons p m ih =>
    have hs : cutDegree n (p ::ₘ m) (i,true) = edgeBit p i + cutDegree n m (i,true) := by
      simp [cutDegree]
    simp only [hs, Nat.cast_add, Multiset.map_cons, Multiset.sum_cons, edgeBit_cast, ih]
    ring

private theorem sameFiber {n : ℕ} (hn : 0 < n) {m m' : Multiset (Path n)} :
    cutDegree n m = cutDegree n m' ↔ Fiber m m' := by
  constructor
  · intro h
    have hd := cutDegree_sum m ⟨0,hn⟩
    rw [h,cutDegree_sum] at hd
    refine ⟨hd.symm,?_⟩
    intro k
    induction k with
    | zero => simp [prefixSum_zero]
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k,by omega⟩
      have ht := prefixSum_step m i
      rw [h,prefixSum_step] at ht
      have he := ih (by omega)
      dsimp [i] at ht
      omega
  · intro h
    funext coord
    obtain ⟨i,b⟩ := coord
    have hh : cutDegree n m (i,true) = cutDegree n m' (i,true) := by
      have he₁ := h.2 i.val i.isLt.le
      have he₂ := h.2 (i.val + 1) (by omega)
      have hm := prefixSum_step m i
      have hm' := prefixSum_step m' i
      omega
    cases b
    · have hm := cutDegree_sum m i
      have hm' := cutDegree_sum m' i
      have hcard := h.1
      omega
    · exact hh

private theorem support_fiber_collision {K : Type} [Field K] {n : ℕ}
    {f : CutPolynomial K n} (hf : cutMap K n f = 0)
    {m : Multiset (Path n)} (hm : m ∈ f.coeff.support) :
    ∃ m' ∈ f.coeff.support, m' ≠ m ∧ cutDegree n m' = cutDegree n m := by
  by_contra! h
  have hz := congrArg (fun p => AddMonoidAlgebra.coeff p (cutDegree n m)) hf
  unfold cutMap at hz
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain] at hz
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
  unfold Finsupp.mapDomain Finsupp.sum at hz
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hz
  rw [Finset.sum_eq_single m] at hz
  · exact (Finsupp.mem_support_iff.mp hm) (by simpa using hz)
  · intro u hu hne
    simp [h u hu hne]
  · exact fun hnm => (hnm hm).elim

theorem hasQuadraticCutGB (K : Type) [Field K] {n : ℕ} (hn : 3 ≤ n) :
    HasQuadraticCutGB K n := by
  obtain ⟨w,hw⟩ := @quadratic_reduction n
  refine ⟨w,?_⟩
  intro f hf m hm hmax
  obtain ⟨m',hm',hne,heq⟩ := support_fiber_collision hf hm
  have hpos : 0 < n := by omega
  obtain ⟨x,y,a,b,r,hr,hfib,hwt⟩ :=
    hw m m' ((sameFiber hpos).mp heq.symm) hne.symm (hmax m' hm')
  refine ⟨x ::ₘ y ::ₘ 0,a ::ₘ b ::ₘ 0,by simp,by simp,?_,(sameFiber hpos).mpr hfib,?_⟩
  · rw [hr]
    exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (zero_le))
  · simpa [MonomialWeight] using hwt

end
end OMA.CycleCutBasis

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08796.main :=
  fun K _ n hn => OMA.CycleCutBasis.hasQuadraticCutGB K (n := n) hn
