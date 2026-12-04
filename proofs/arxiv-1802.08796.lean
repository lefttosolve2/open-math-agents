import OMAStatements.S_arxiv_1802_08796

namespace OMA.X_arxiv_1802_08796

open OMA.S_arxiv_1802_08796 Finset

variable {n : ℕ}

lemma path_ext {p q : Path n} (h : p.valueAt = q.valueAt) : p = q := by
  cases p
  cases q
  cases h
  rfl

lemma path_bounds (p : Path n) (k : ℕ) : 0 ≤ p.valueAt k ∧ p.valueAt k ≤ k := by
  induction k with
  | zero => simp [p.start]
  | succ k ih =>
    by_cases hk : k < n
    · have hs := p.step k hk
      omega
    · have h₀ := p.tail k (by omega)
      have h₁ := p.tail (k + 1) (by omega)
      omega

def pairSum (p q : Path n) (k : ℕ) : ℤ := p.valueAt k + q.valueAt k

def pairDiff (p q : Path n) (k : ℕ) : ℤ := p.valueAt k - q.valueAt k

def lock (p q : Path n) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → j < n → pairDiff p q (j + 1) = pairDiff p q j

lemma lock_stable {p q : Path n} {k : ℕ} (h : lock p q k) {j : ℕ} (hj : k ≤ j) :
    pairDiff p q j = pairDiff p q k := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih]
    by_cases hjn : j < n
    · exact h j hj hjn
    · simp [pairDiff, p.tail j (by omega), p.tail (j+1) (by omega),
        q.tail j (by omega), q.tail (j+1) (by omega)]

lemma lock_succ {p q : Path n} {k : ℕ}
    (hs : pairDiff p q (k + 1) = pairDiff p q k) :
    lock p q (k + 1) ↔ lock p q k := by
  constructor
  · intro h j hj hjn
    by_cases hEq : j = k
    · exact hEq ▸ hs
    · exact h j (by omega) hjn
  · intro h j hj hjn
    exact h j (by omega) hjn

lemma terminal_mod (p q : Path n) : pairSum p q n % 4 = 0 ∨ pairSum p q n % 4 = 2 := by
  have hp := p.evenEnd
  have hq := q.evenEnd
  unfold pairSum
  omega

lemma locked_parity {p q : Path n} {k : ℕ} (h : lock p q k) : pairSum p q k % 2 = 0 := by
  have hd : pairDiff p q k = pairDiff p q n := by
    by_cases hk : k ≤ n
    · exact (lock_stable h hk).symm
    · simp [pairDiff, p.tail k (by omega), q.tail k (by omega)]
  have hp := p.evenEnd
  have hq := q.evenEnd
  unfold pairSum pairDiff at *
  omega

noncomputable def canonicalDiff (p q : Path n) (k : ℕ) : ℤ := by
  classical
  exact if pairSum p q n % 4 = 2 ∧ lock p q k then 2 else pairSum p q k % 2

lemma canonical_bounds (p q : Path n) (k : ℕ) :
    0 ≤ canonicalDiff p q k ∧ canonicalDiff p q k ≤ 2 ∧
      (pairSum p q k - canonicalDiff p q k) % 2 = 0 ∧
      canonicalDiff p q k ≤ |pairDiff p q k| := by
  classical
  unfold canonicalDiff
  by_cases hs : pairSum p q n % 4 = 2 ∧ lock p q k
  · rw [if_pos hs]
    have hp := p.evenEnd
    have hq := q.evenEnd
    have hke := locked_parity hs.2
    have hd : pairDiff p q k = pairDiff p q n := by
      by_cases hk : k ≤ n
      · exact (lock_stable hs.2 hk).symm
      · simp [pairDiff, p.tail k (by omega), q.tail k (by omega)]
    have hn := hs.1
    rw [hd]
    rcases le_total 0 (pairDiff p q n) with hpq | hpq
    · rw [abs_of_nonneg hpq]
      unfold pairSum pairDiff at *
      omega
    · rw [abs_of_nonpos hpq]
      unfold pairSum pairDiff at *
      omega
  · rw [if_neg hs]
    rcases le_total 0 (pairDiff p q k) with hpq | hpq
    · rw [abs_of_nonneg hpq]
      unfold pairSum pairDiff at *
      omega
    · rw [abs_of_nonpos hpq]
      unfold pairSum pairDiff at *
      omega

lemma canonical_freeze (p q : Path n) {k j : ℕ} (hkj : k ≤ j)
    (h : canonicalDiff p q k = 2) : canonicalDiff p q j = 2 := by
  classical
  unfold canonicalDiff at h ⊢
  split at h
  · next h₀ =>
    exact if_pos ⟨h₀.1, fun t ht htn => h₀.2 t (hkj.trans ht) htn⟩
  · omega

lemma canonical_transition (p q : Path n) {k : ℕ} (hk : k < n) :
    let s := pairSum p q (k + 1) - pairSum p q k
    let d := canonicalDiff p q (k + 1) - canonicalDiff p q k
    (0 ≤ s + d ∧ s + d ≤ 2 ∧ 0 ≤ s - d ∧ s - d ≤ 2) := by
  dsimp only
  have h1 := p.step k hk
  have h2 := q.step k hk
  classical
  by_cases hs : pairDiff p q (k + 1) = pairDiff p q k
  · have hcd : canonicalDiff p q (k + 1) = canonicalDiff p q k := by
      unfold canonicalDiff
      rw [lock_succ hs]
      split
      · rfl
      · unfold pairSum pairDiff at *
        omega
    unfold pairSum pairDiff at *
    omega
  · have hnot : ¬ lock p q k := fun h => hs (h k le_rfl hk)
    have hkcd : canonicalDiff p q k = pairSum p q k % 2 := by
      simp [canonicalDiff, hnot]
    have hsum : pairSum p q (k + 1) = pairSum p q k + 1 := by
      unfold pairSum pairDiff at *
      omega
    rw [hsum, hkcd]
    unfold canonicalDiff
    split
    · next h =>
      have he := locked_parity h.2
      omega
    · rw [hsum]
      omega

lemma canonical_terminal (p q : Path n) :
    (pairSum p q n + canonicalDiff p q n) / 2 % 2 = 0 ∧
      (pairSum p q n - canonicalDiff p q n) / 2 % 2 = 0 := by
  classical
  have ht : lock p q n := by intro j hj hlt; omega
  rcases terminal_mod p q with hm | hm
  · have h₂ : pairSum p q n % 2 = 0 := by omega
    simp [canonicalDiff, hm, h₂]
    omega
  · simp [canonicalDiff, hm, ht]
    omega

lemma canonical_tail (p q : Path n) {k : ℕ} (hk : n ≤ k) :
    canonicalDiff p q k = canonicalDiff p q n := by
  classical
  have h₀ : lock p q k := by intro j hj hlt; omega
  have h₁ : lock p q n := by intro j hj hlt; omega
  simp [canonicalDiff, h₀, h₁, pairSum, p.tail k hk, q.tail k hk]

noncomputable def rotatePath (p q : Path n) (sign : ℤ) (hsg : sign = 1 ∨ sign = -1) : Path n where
  valueAt k := (pairSum p q k + sign * canonicalDiff p q k) / 2
  start := by
    have h := (canonical_bounds p q 0).2.2.2
    simp [pairDiff, p.start, q.start] at h
    have hz : canonicalDiff p q 0 = 0 := le_antisymm h (canonical_bounds p q 0).1
    simp [hz, pairSum, p.start, q.start]
  step k hk := by
    have hs := canonical_transition p q hk
    have hpar := (canonical_bounds p q k).2.2.1
    have hpar' := (canonical_bounds p q (k + 1)).2.2.1
    rcases hsg with rfl | rfl
    · simp only [one_mul]
      omega
    · simp only [neg_mul, one_mul]
      omega
  tail k hk := by simp [canonical_tail p q hk, pairSum, p.tail k hk, q.tail k hk]
  evenEnd := by
    rcases hsg with rfl | rfl
    · simpa using (canonical_terminal p q).1
    · simpa [sub_eq_add_neg] using (canonical_terminal p q).2

noncomputable def upperPath (p q : Path n) := rotatePath p q 1 (Or.inl rfl)

noncomputable def lowerPath (p q : Path n) := rotatePath p q (-1) (Or.inr rfl)

lemma canonical_pair_sum (p q : Path n) (k : ℕ) :
    pairSum (upperPath p q) (lowerPath p q) k = pairSum p q k := by
  have hp := (canonical_bounds p q k).2.2.1
  change (pairSum p q k + 1 * canonicalDiff p q k) / 2 +
      (pairSum p q k + (-1) * canonicalDiff p q k) / 2 = pairSum p q k
  omega

lemma canonical_pair_diff (p q : Path n) (k : ℕ) :
    pairDiff (upperPath p q) (lowerPath p q) k = canonicalDiff p q k := by
  have hp := (canonical_bounds p q k).2.2.1
  change (pairSum p q k + 1 * canonicalDiff p q k) / 2 -
      (pairSum p q k + (-1) * canonicalDiff p q k) / 2 = canonicalDiff p q k
  omega

end OMA.X_arxiv_1802_08796

namespace OMA.X_arxiv_1802_08796

open OMA.S_arxiv_1802_08796 Finset

variable {n : ℕ}

def linearScore (p : Path n) : ℤ := ∑ k ∈ range (n+1), p.valueAt k
def squareScore (p : Path n) : ℤ := ∑ k ∈ range (n+1), p.valueAt k ^ 2
def scoreBound (n : ℕ) : ℤ := (n : ℤ) * (n+1)
def bigWeight (n : ℕ) : ℤ := 2 * scoreBound n ^ 2 + 1

def intWeight (p : Path n) : ℤ :=
  bigWeight n * squareScore p + (scoreBound n ^ 2 - linearScore p ^ 2)

def weight (p : Path n) : ℕ := (intWeight p).toNat

lemma linearScore_bounds (p : Path n) : 0 ≤ linearScore p ∧ linearScore p ≤ scoreBound n := by
  constructor
  · exact sum_nonneg fun k hk => (path_bounds p k).1
  · unfold linearScore scoreBound
    calc
      _ ≤ ∑ k ∈ range (n+1), (n : ℤ) := sum_le_sum fun k hk => by
        have h := mem_range.mp hk
        have hp := (path_bounds p k).2
        omega
      _ = _ := by simp [mul_comm]

lemma linearScore_sq_bound (p : Path n) : linearScore p ^ 2 ≤ scoreBound n ^ 2 := by
  rcases linearScore_bounds p with ⟨h₀, h₁⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ scoreBound n + linearScore p by linarith)]

lemma intWeight_nonneg (p : Path n) : 0 ≤ intWeight p := by
  unfold intWeight
  exact add_nonneg
    (mul_nonneg (by unfold bigWeight; positivity) (sum_nonneg fun _ _ => sq_nonneg _))
    (sub_nonneg.mpr (linearScore_sq_bound p))

lemma weight_cast (p : Path n) : (weight p : ℤ) = intWeight p :=
  Int.toNat_of_nonneg (intWeight_nonneg p)

lemma weight_strict {p q r s : Path n} (h : intWeight r + intWeight s < intWeight p + intWeight q) :
    weight r + weight s < weight p + weight q := by
  exact_mod_cast (show (weight r : ℤ) + weight s < (weight p : ℤ) + weight q by
    simpa only [weight_cast] using h)

lemma canonical_tail_all (p q : Path n) (k : ℕ) (hk : n ≤ k) :
    pairDiff p q k = pairDiff p q n ∧ canonicalDiff p q k = canonicalDiff p q n :=
  ⟨by simp [pairDiff, p.tail k hk, q.tail k hk], canonical_tail p q hk⟩

lemma local_square_le (p q : Path n) (k : ℕ) :
    (upperPath p q).valueAt k ^ 2 + (lowerPath p q).valueAt k ^ 2 ≤
      p.valueAt k ^ 2 + q.valueAt k ^ 2 := by
  have hsum := canonical_pair_sum p q k
  have hdiff := canonical_pair_diff p q k
  have h₀ := (canonical_bounds p q k).1
  have h₂ := (canonical_bounds p q k).2.2.2
  have H : (canonicalDiff p q k)^2 ≤ |pairDiff p q k|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (add_nonneg (abs_nonneg (pairDiff p q k)) h₀)]
  rw [sq_abs, ← hdiff] at H
  have Heq := congrArg (fun x : ℤ => x ^ 2) hsum
  simp only [pairSum, pairDiff] at Heq H
  nlinarith only [Heq, H]

lemma local_square_lt (p q : Path n) (k : ℕ) (h : canonicalDiff p q k < |pairDiff p q k|) :
    (upperPath p q).valueAt k ^ 2 + (lowerPath p q).valueAt k ^ 2 <
      p.valueAt k ^ 2 + q.valueAt k ^ 2 := by
  have hsum := canonical_pair_sum p q k
  have hdiff := canonical_pair_diff p q k
  have h₀ := (canonical_bounds p q k).1
  have H : (canonicalDiff p q k)^2 < |pairDiff p q k|^2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < |pairDiff p q k| + canonicalDiff p q k by linarith)]
  rw [sq_abs, ← hdiff] at H
  have Heq := congrArg (fun x : ℤ => x ^ 2) hsum
  simp only [pairSum, pairDiff] at Heq H
  nlinarith only [Heq, H]

lemma square_reduction (p q : Path n)
    (h : ∃ k ∈ range (n+1), canonicalDiff p q k < |pairDiff p q k|) :
    weight (upperPath p q) + weight (lowerPath p q) < weight p + weight q := by
  have hs : squareScore (upperPath p q) + squareScore (lowerPath p q) <
      squareScore p + squareScore q := by
    simp only [squareScore, ← sum_add_distrib]
    exact sum_lt_sum (fun k _ => local_square_le p q k) (by
      obtain ⟨k, hk, hd⟩ := h
      exact ⟨k, hk, local_square_lt p q k hd⟩)
  have hgap : 1 ≤ (squareScore p + squareScore q) -
      (squareScore (upperPath p q) + squareScore (lowerPath p q)) := by omega
  have hBig : 0 ≤ bigWeight n := by unfold bigWeight; positivity
  have hmul := mul_le_mul_of_nonneg_left hgap hBig
  unfold bigWeight at hmul
  apply weight_strict
  simp only [intWeight, bigWeight]
  nlinarith [linearScore_sq_bound p, linearScore_sq_bound q,
    sq_nonneg (linearScore (upperPath p q)), sq_nonneg (linearScore (lowerPath p q))]

lemma linear_reduction (p q : Path n)
    (hEq : ∀ k ∈ range (n+1), canonicalDiff p q k = |pairDiff p q k|)
    (hPos : ∃ k ∈ range (n+1), 0 < pairDiff p q k)
    (hNeg : ∃ k ∈ range (n+1), pairDiff p q k < 0) :
    weight (upperPath p q) + weight (lowerPath p q) < weight p + weight q := by
  let a := upperPath p q
  let b := lowerPath p q
  have hs : squareScore a + squareScore b = squareScore p + squareScore q := by
    simp only [squareScore, ← sum_add_distrib]
    refine sum_congr rfl (fun k hk => ?_)
    have hsum := congrArg (fun x : ℤ => x ^ 2) (canonical_pair_sum p q k)
    have hdiff := congrArg (fun x : ℤ => x ^ 2) (canonical_pair_diff p q k)
    rw [hEq k hk, sq_abs] at hdiff
    simp only [pairSum, pairDiff] at hsum hdiff
    change (upperPath p q).valueAt k ^ 2 + (lowerPath p q).valueAt k ^ 2 = _
    nlinarith only [hsum, hdiff]
  have hsum : linearScore a + linearScore b = linearScore p + linearScore q := by
    simp only [linearScore, ← sum_add_distrib]
    apply sum_congr rfl
    exact fun k hk => canonical_pair_sum p q k
  have hab : linearScore a - linearScore b = ∑ k ∈ range (n+1), canonicalDiff p q k := by
    simp only [linearScore, ← sum_sub_distrib]
    apply sum_congr rfl
    exact fun k hk => canonical_pair_diff p q k
  have hpq : linearScore p - linearScore q = ∑ k ∈ range (n+1), pairDiff p q k := by
    simp only [linearScore, pairDiff, sum_sub_distrib]
  have hPos' : linearScore p - linearScore q < linearScore a - linearScore b := by
    rw [hpq, hab]
    refine sum_lt_sum (fun k hk => (le_abs_self _).trans_eq (hEq k hk).symm) ?_
    obtain ⟨k, hk, hd⟩ := hNeg
    refine ⟨k, hk, ?_⟩
    rw [hEq k hk, abs_of_neg hd]
    omega
  have hNeg' : -(linearScore p - linearScore q) < linearScore a - linearScore b := by
    rw [hpq, hab, ← sum_neg_distrib]
    refine sum_lt_sum (fun k hk => (neg_le_abs _).trans_eq (hEq k hk).symm) ?_
    obtain ⟨k, hk, hd⟩ := hPos
    refine ⟨k, hk, ?_⟩
    rw [hEq k hk, abs_of_pos hd]
    omega
  have hd2 : linearScore p ^ 2 + linearScore q ^ 2 < linearScore a ^ 2 + linearScore b ^ 2 := by
    have hsum₂ := congrArg (fun x : ℤ => x ^ 2) hsum
    have hm := mul_pos (sub_pos.mpr hPos') (show
      0 < (linearScore a - linearScore b) + (linearScore p - linearScore q) by linarith)
    nlinarith only [hsum₂, hm]
  apply weight_strict
  change intWeight a + intWeight b < intWeight p + intWeight q
  unfold intWeight
  have H := congrArg (bigWeight n * ·) hs
  rw [mul_add, mul_add] at H
  linarith

def Ordered (p q : Path n) : Prop :=
  (∀ k, 0 ≤ pairDiff p q k ∧ pairDiff p q k ≤ 2) ∧
    (∀ k j, k ≤ j → pairDiff p q k = 2 → pairDiff p q j = 2)

lemma pair_or_improve (p q : Path n) :
    Ordered p q ∨ Ordered q p ∨
      weight (upperPath p q) + weight (lowerPath p q) < weight p + weight q := by
  classical
  by_cases hs : ∃ k ∈ range (n+1), canonicalDiff p q k < |pairDiff p q k|
  · exact Or.inr (Or.inr (square_reduction p q hs))
  have hEq : ∀ k ∈ range (n+1), canonicalDiff p q k = |pairDiff p q k| := by
    intro k hk
    exact le_antisymm (canonical_bounds p q k).2.2.2 (le_of_not_gt (fun h => hs ⟨k, hk, h⟩))
  have hEq' (k : ℕ) : canonicalDiff p q k = |pairDiff p q k| := by
    by_cases hk : k ≤ n
    · exact hEq k (mem_range.mpr (by omega))
    · rw [(canonical_tail_all p q k (by omega)).1, (canonical_tail_all p q k (by omega)).2]
      exact hEq n (mem_range.mpr (by omega))
  have htransfer {r s : Path n} (hr : ∀ k, pairDiff r s k = canonicalDiff p q k) :
      Ordered r s := by
    constructor
    · intro k
      rw [hr]
      exact ⟨(canonical_bounds p q k).1, (canonical_bounds p q k).2.1⟩
    · intro k j hkj he
      rw [hr] at he ⊢
      exact canonical_freeze p q hkj he
  by_cases hPos : ∃ k ∈ range (n+1), 0 < pairDiff p q k
  · by_cases hNeg : ∃ k ∈ range (n+1), pairDiff p q k < 0
    · exact Or.inr (Or.inr (linear_reduction p q hEq hPos hNeg))
    · apply Or.inl (htransfer ?_)
      intro k
      have hd : 0 ≤ pairDiff p q k := by
        by_cases hk : k ≤ n
        · exact le_of_not_gt (fun h => hNeg ⟨k, mem_range.mpr (by omega), h⟩)
        · rw [(canonical_tail_all p q k (by omega)).1]
          exact le_of_not_gt (fun h => hNeg ⟨n, mem_range.mpr (by omega), h⟩)
      rw [hEq', abs_of_nonneg hd]
  · apply Or.inr (Or.inl (htransfer ?_))
    intro k
    have hd : pairDiff p q k ≤ 0 := by
      by_cases hk : k ≤ n
      · exact le_of_not_gt (fun h => hPos ⟨k, mem_range.mpr (by omega), h⟩)
      · rw [(canonical_tail_all p q k (by omega)).1]
        exact le_of_not_gt (fun h => hPos ⟨n, mem_range.mpr (by omega), h⟩)
    rw [hEq', abs_of_nonpos hd]
    unfold pairDiff
    ring

lemma edgeBit_cast (p : Path n) (i : Fin n) :
    (edgeBit p i : ℤ) = p.valueAt (i.val+1) - p.valueAt i.val :=
  Int.toNat_of_nonneg (p.step i.val i.isLt).1

lemma edgeBit_le (p : Path n) (i : Fin n) : edgeBit p i ≤ 1 := by
  have h := edgeBit_cast p i
  have h' := (p.step i.val i.isLt).2
  omega

lemma pair_degree (p q : Path n) :
    cutDegree n ({upperPath p q, lowerPath p q} : Multiset (Path n)) =
      cutDegree n ({p, q} : Multiset (Path n)) := by
  ext i
  obtain ⟨i, b⟩ := i
  have hs1 := canonical_pair_sum p q i.val
  have hs2 := canonical_pair_sum p q (i.val+1)
  unfold pairSum at hs1 hs2
  have hcast₁ := edgeBit_cast (upperPath p q) i
  have hcast₂ := edgeBit_cast (lowerPath p q) i
  have hcast₃ := edgeBit_cast p i
  have hcast₄ := edgeBit_cast q i
  have H : edgeBit (upperPath p q) i + edgeBit (lowerPath p q) i = edgeBit p i + edgeBit q i := by
    omega
  have hb₁ := edgeBit_le (upperPath p q) i
  have hb₂ := edgeBit_le (lowerPath p q) i
  have hb₃ := edgeBit_le p i
  have hb₄ := edgeBit_le q i
  cases b
  · change 1-edgeBit (upperPath p q) i + (1-edgeBit (lowerPath p q) i) =
      1-edgeBit p i + (1-edgeBit q i)
    omega
  · exact H

end OMA.X_arxiv_1802_08796

namespace OMA.X_arxiv_1802_08796

open OMA.S_arxiv_1802_08796 Finset

variable {n r : ℕ}

lemma finite_eq_of_sum {ι : Type*} [Fintype ι] (f g : ι → ℤ)
    (hsum : ∑ i, f i = ∑ i, g i)
    (hno : ∀ i j, f i < g i → g j < f j → False) :
    ∀ i, f i = g i := by
  intro i
  rcases lt_trichotomy (f i) (g i) with h | h | h
  · have hle (j) : f j ≤ g j := le_of_not_gt (hno i j h)
    have hs := sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, h⟩
    omega
  · exact h
  · have hle (j) : g j ≤ f j := le_of_not_gt (fun hj => hno j i hj h)
    have hs := sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, h⟩
    omega

lemma terminal_eq (f g : Fin r → Path n)
    (hf : ∀ i j, i < j → Ordered (f i) (f j))
    (hg : ∀ i j, i < j → Ordered (g i) (g j))
    (hsum : ∑ i, (f i).valueAt n = ∑ i, (g i).valueAt n) :
    ∀ i, (f i).valueAt n = (g i).valueAt n := by
  apply finite_eq_of_sum _ _ hsum
  intro i j hi hj
  have hfi := (f i).evenEnd
  have hgi := (g i).evenEnd
  have hfj := (f j).evenEnd
  have hgj := (g j).evenEnd
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hf' := (hf i j hij).1 n
    have hg' := (hg i j hij).1 n
    unfold pairDiff at *
    omega
  · omega
  · have hf' := (hf j i hij).1 n
    have hg' := (hg j i hij).1 n
    unfold pairDiff at *
    omega

lemma step_order {p q : Path n} (h : Ordered p q) (k : ℕ) :
    (p.valueAt (k+1) = q.valueAt (k+1) →
      p.valueAt (k+1) - p.valueAt k ≤ q.valueAt (k+1) - q.valueAt k) ∧
    (p.valueAt (k+1) ≠ q.valueAt (k+1) →
      q.valueAt (k+1) - q.valueAt k ≤ p.valueAt (k+1) - p.valueAt k) := by
  have h₁ := h.1 k
  have h₂ := h.1 (k+1)
  have h₃ := h.2 k (k+1) (by omega)
  unfold pairDiff at *
  omega

lemma stack_step_eq (f g : Fin r → Path n)
    (hf : ∀ i j, i < j → Ordered (f i) (f j))
    (hg : ∀ i j, i < j → Ordered (g i) (g j))
    {k : ℕ} (hk : k < n)
    (hsum : ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k)
    (hnew : ∀ i, (f i).valueAt (k+1) = (g i).valueAt (k+1)) :
    ∀ i, (f i).valueAt k = (g i).valueAt k := by
  let df (i : Fin r) := (f i).valueAt (k+1) - (f i).valueAt k
  let dg (i : Fin r) := (g i).valueAt (k+1) - (g i).valueAt k
  have hΔ : ∑ i, df i = ∑ i, dg i := by
    simp only [df, dg, sum_sub_distrib, hsum, hnew]
  have hbits (x : Fin r) : df x = dg x := by
    apply finite_eq_of_sum _ _ hΔ _ x
    intro i j hi hj
    have hfi : 0 ≤ df i ∧ df i ≤ 1 := (f i).step k hk
    have hgi : 0 ≤ dg i ∧ dg i ≤ 1 := (g i).step k hk
    have hfj : 0 ≤ df j ∧ df j ≤ 1 := (f j).step k hk
    have hgj : 0 ≤ dg j ∧ dg j ≤ 1 := (g j).step k hk
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hfa := step_order (hf i j hij) k
      have hga := step_order (hg i j hij) k
      change (((f i).valueAt (k+1) = (f j).valueAt (k+1)) → df i ≤ df j) ∧
        (((f i).valueAt (k+1) ≠ (f j).valueAt (k+1)) → df j ≤ df i) at hfa
      change (((g i).valueAt (k+1) = (g j).valueAt (k+1)) → dg i ≤ dg j) ∧
        (((g i).valueAt (k+1) ≠ (g j).valueAt (k+1)) → dg j ≤ dg i) at hga
      by_cases he : (f i).valueAt (k+1) = (f j).valueAt (k+1)
      · have H := hga.1 (by rwa [← hnew i, ← hnew j])
        omega
      · have H := hfa.2 he
        omega
    · omega
    · have hfa := step_order (hf j i hij) k
      have hga := step_order (hg j i hij) k
      change (((f j).valueAt (k+1) = (f i).valueAt (k+1)) → df j ≤ df i) ∧
        (((f j).valueAt (k+1) ≠ (f i).valueAt (k+1)) → df i ≤ df j) at hfa
      change (((g j).valueAt (k+1) = (g i).valueAt (k+1)) → dg j ≤ dg i) ∧
        (((g j).valueAt (k+1) ≠ (g i).valueAt (k+1)) → dg i ≤ dg j) at hga
      by_cases he : (f j).valueAt (k+1) = (f i).valueAt (k+1)
      · have H := hfa.1 he
        omega
      · have H := hga.2 (by rwa [← hnew i, ← hnew j])
        omega
  intro i
  have h := hbits i
  dsimp only [df, dg] at h
  linarith [hnew i]

lemma stack_eq (f g : Fin r → Path n)
    (hf : ∀ i j, i < j → Ordered (f i) (f j))
    (hg : ∀ i j, i < j → Ordered (g i) (g j))
    (hsum : ∀ k, ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k) :
    f = g := by
  have hn : ∀ i, (f i).valueAt n = (g i).valueAt n := terminal_eq f g hf hg (hsum n)
  have h (k : ℕ) (hk : k ≤ n) : ∀ i, (f i).valueAt k = (g i).valueAt k :=
    Nat.decreasingInduction
      (motive := fun k _ => ∀ i, (f i).valueAt k = (g i).valueAt k)
      (fun k hkn ih => stack_step_eq f g hf hg hkn (hsum k) ih) hn hk
  funext i
  apply path_ext
  funext k
  by_cases hk : k ≤ n
  · exact h k hk i
  · rw [(f i).tail k (by omega), (g i).tail k (by omega), hn i]

end OMA.X_arxiv_1802_08796

namespace OMA.X_arxiv_1802_08796

open OMA.S_arxiv_1802_08796 Finset

variable {n : ℕ}

abbrev Monomial (n : ℕ) := Multiset (Path n)

def Normal (m : Monomial n) : Prop :=
  ∀ p ∈ m, ∀ q ∈ m, Ordered p q ∨ Ordered q p

lemma ordered_self (p : Path n) : Ordered p p := by simp [Ordered, pairDiff]

lemma ordered_reverse (p q : Path n) (ho : Ordered q p)
    (hw : linearScore q ≤ linearScore p) : Ordered p q := by
  suffices p = q by subst q; exact ordered_self p
  apply path_ext
  funext k
  have hEq (j : ℕ) (hj : j ∈ range (n+1)) : p.valueAt j = q.valueAt j := by
    have hle (i : ℕ) : p.valueAt i ≤ q.valueAt i := sub_nonneg.mp (ho.1 i).1
    by_contra hne
    have hs := sum_lt_sum (fun i (_ : i ∈ range (n+1)) => hle i)
      ⟨j, hj, lt_of_le_of_ne (hle j) hne⟩
    exact (not_lt_of_ge hw) hs
  by_cases hk : k ≤ n
  · exact hEq k (mem_range.mpr (by omega))
  · rw [p.tail k (by omega), q.tail k (by omega)]
    exact hEq n (mem_range.mpr (by omega))

def precedes (p q : Path n) : Prop := linearScore q ≤ linearScore p

instance precedesDecidable : DecidableRel (@precedes n) :=
  fun p q => inferInstanceAs (Decidable (linearScore q ≤ linearScore p))

instance precedesTrans : IsTrans (Path n) (@precedes n) :=
  ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩

instance precedesTotal : Std.Total (@precedes n) :=
  ⟨fun p q => le_total (linearScore q) (linearScore p)⟩

noncomputable def arranged (m : Monomial n) : List (Path n) :=
  m.toList.mergeSort (fun p q => decide (precedes p q))

lemma arranged_coe (m : Monomial n) : (arranged m : Monomial n) = m := by
  unfold arranged
  exact (Quot.sound (List.mergeSort_perm _ _)).trans (Multiset.coe_toList m)

lemma arranged_order {m : Monomial n} (hm : Normal m) :
    (arranged m).Pairwise Ordered := by
  have hs : (arranged m).Pairwise precedes := List.pairwise_mergeSort' precedes _
  rw [List.pairwise_iff_get] at hs ⊢
  intro i j hij
  have hi : (arranged m).get i ∈ m := by
    have H : (arranged m).get i ∈ (arranged m : Monomial n) :=
      Multiset.mem_coe.mpr (List.get_mem _ _)
    rwa [arranged_coe m] at H
  have hj : (arranged m).get j ∈ m := by
    have H : (arranged m).get j ∈ (arranged m : Monomial n) :=
      Multiset.mem_coe.mpr (List.get_mem _ _)
    rwa [arranged_coe m] at H
  exact (hm _ hi _ hj).elim id (fun ho => ordered_reverse _ _ ho (hs i j hij))

def prefixTotal (m : Monomial n) (k : ℕ) : ℤ := (m.map fun p => p.valueAt k).sum

lemma cut_cons (p : Path n) (m : Monomial n) (i : Fin n) (b : Bool) :
    cutDegree n (p ::ₘ m) (i,b) =
      (if b then edgeBit p i else 1-edgeBit p i) + cutDegree n m (i,b) := by
  change ((p ::ₘ m).map (fun t => if b then edgeBit t i else 1-edgeBit t i)).sum = _
  rw [Multiset.map_cons, Multiset.sum_cons]
  rfl

lemma cut_card (m : Monomial n) (i : Fin n) :
    cutDegree n m (i, false) + cutDegree n m (i, true) = m.card := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons p m ih =>
    have hp := edgeBit_le p i
    simp only [cut_cons, Bool.false_eq_true, ↓reduceIte, Multiset.card_cons]
    omega

lemma cut_increment (m : Monomial n) (i : Fin n) :
    (cutDegree n m (i, true) : ℤ) = prefixTotal m (i.val+1) - prefixTotal m i.val := by
  induction m using Multiset.induction_on with
  | empty => simp [cutDegree, prefixTotal]
  | cons p m ih =>
    rw [cut_cons, if_pos rfl, Nat.cast_add, ih, edgeBit_cast]
    simp only [prefixTotal, Multiset.map_cons, Multiset.sum_cons]
    ring

lemma cut_prefix {m m' : Monomial n} (h : cutDegree n m = cutDegree n m') (k : ℕ) :
    prefixTotal m k = prefixTotal m' k := by
  induction k with
  | zero => simp [prefixTotal, Path.start]
  | succ k ih =>
    by_cases hk : k < n
    · have he := congrArg (fun d => ((d ((⟨k,hk⟩ : Fin n), true) : ℕ) : ℤ)) h
      rw [cut_increment, cut_increment] at he
      simp only at he
      linarith
    · have htail (M : Monomial n) : prefixTotal M (k+1) = prefixTotal M k := by
        unfold prefixTotal
        congr 1
        apply congrArg (fun f => M.map f)
        funext p
        rw [p.tail (k+1) (by omega), p.tail k (by omega)]
      rw [htail, htail, ih]

lemma list_prefix (l : List (Path n)) (k : ℕ) :
    (∑ i : Fin l.length, (l.get i).valueAt k) = prefixTotal (l : Monomial n) k := by
  induction l with
  | nil => simp [prefixTotal]
  | cons p l ih =>
    change (∑ i : Fin (l.length+1), ((p :: l).get i).valueAt k) = _
    rw [Fin.sum_univ_succ]
    simpa [prefixTotal] using congrArg (p.valueAt k + ·) ih

lemma normal_unique {m m' : Monomial n} (hn : 0 < n) (hm : Normal m) (hm' : Normal m')
    (h : cutDegree n m = cutDegree n m') : m = m' := by
  let l := arranged m
  let l' := arranged m'
  have hlcoe : (l : Monomial n) = m := arranged_coe m
  have hl'coe : (l' : Monomial n) = m' := arranged_coe m'
  have hCard : m.card = m'.card := by
    rw [← cut_card m ⟨0,hn⟩, ← cut_card m' ⟨0,hn⟩, h]
  have hlen : l.length = l'.length := by
    rw [← Multiset.coe_card, ← Multiset.coe_card, hlcoe, hl'coe, hCard]
  let f (i : Fin l.length) := l.get i
  let g (i : Fin l.length) := l'.get (Fin.cast hlen i)
  have hf (i j : Fin l.length) (hij : i < j) : Ordered (f i) (f j) :=
    List.pairwise_iff_get.mp (arranged_order hm) i j hij
  have hg (i j : Fin l.length) (hij : i < j) : Ordered (g i) (g j) :=
    List.pairwise_iff_get.mp (arranged_order hm') (Fin.cast hlen i) (Fin.cast hlen j) hij
  have hs (k : ℕ) : ∑ i, (f i).valueAt k = ∑ i, (g i).valueAt k := by
    change ∑ i : Fin l.length, (l.get i).valueAt k = _
    rw [list_prefix, hlcoe]
    calc
      prefixTotal m k = prefixTotal m' k := cut_prefix h k
      _ = ∑ i : Fin l'.length, (l'.get i).valueAt k := by rw [list_prefix, hl'coe]
      _ = ∑ i : Fin l.length, (g i).valueAt k :=
        (Fintype.sum_equiv (finCongr hlen) _ _ (fun i => rfl)).symm
  have heq := stack_eq f g hf hg hs
  have hl : l = l' := by
    apply List.ext_getElem hlen
    intro k hk hk'
    exact congrFun heq ⟨k,hk⟩
  rw [← hlcoe, ← hl'coe, hl]

lemma pair_le {p q : Path n} {m : Monomial n} (hp : p ∈ m) (hq : q ∈ m) (hne : p ≠ q) :
    ({p,q} : Monomial n) ≤ m := by
  classical
  rw [Multiset.le_iff_count]
  intro v
  by_cases hvp : v = p
  · subst v
    simpa [hne] using (Nat.succ_le_of_lt (Multiset.count_pos.mpr hp))
  · by_cases hvq : v = q
    · subst v
      simpa [hne, Ne.symm hne] using (Nat.succ_le_of_lt (Multiset.count_pos.mpr hq))
    · simp [hvp, hvq]

lemma monomialWeight_add (m t : Monomial n) :
    MonomialWeight weight (m+t) = MonomialWeight weight m + MonomialWeight weight t := by
  simp [MonomialWeight]

lemma improve {m : Monomial n} (hm : ¬ Normal m) :
    ∃ q q' : Monomial n, q.card = 2 ∧ q'.card = 2 ∧ q ≤ m ∧
      cutDegree n q = cutDegree n q' ∧ MonomialWeight weight q' < MonomialWeight weight q := by
  classical
  unfold Normal at hm
  push Not at hm
  obtain ⟨p, hp, q, hq, h₁, h₂⟩ := hm
  have hne : p ≠ q := fun he => h₁ (he ▸ ordered_self p)
  refine ⟨{p,q}, {upperPath p q, lowerPath p q}, rfl, rfl, pair_le hp hq hne,
    (pair_degree p q).symm, ?_⟩
  have H := (pair_or_improve p q).resolve_left h₁ |>.resolve_left h₂
  simpa [MonomialWeight] using H

lemma normal_form (m : Monomial n) :
    ∃ t : Monomial n, Normal t ∧ cutDegree n t = cutDegree n m ∧
      MonomialWeight weight t ≤ MonomialWeight weight m := by
  classical
  induction h : MonomialWeight weight m using Nat.strong_induction_on generalizing m with
  | h w ih =>
    by_cases hm : Normal m
    · exact ⟨m, hm, rfl, h.le⟩
    obtain ⟨q, q', h₁, h₂, hq, hd, hw⟩ := improve hm
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hq
    have hdec : MonomialWeight weight (q' + u) < w := by
      rw [← h, monomialWeight_add, monomialWeight_add]
      exact Nat.add_lt_add_right hw _
    obtain ⟨t, ht, htd, htw⟩ := ih _ hdec (q'+u) rfl
    rw [map_add, ← hd, ← map_add] at htd
    exact ⟨t, ht, htd, htw.trans hdec.le⟩

lemma normal_minimal {m t : Monomial n} (hn : 0 < n) (hm : Normal m) (hne : t ≠ m)
    (hd : cutDegree n t = cutDegree n m) :
      MonomialWeight weight m < MonomialWeight weight t := by
  classical
  have ht : ¬Normal t := fun ht => hne (normal_unique hn ht hm hd)
  obtain ⟨q, q', h₁, h₂, hq, hqd, hqw⟩ := improve ht
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hq
  obtain ⟨v, hv, hvd, hvw⟩ := normal_form (q'+u)
  have hvm : v = m := normal_unique hn hv hm (by
    rw [hvd, map_add, ← hqd, ← map_add, hd])
  rw [hvm] at hvw
  rw [monomialWeight_add] at hvw ⊢
  exact hvw.trans_lt (Nat.add_lt_add_right hqw _)

lemma other_in_fiber {K : Type} [Field K] {f : CutPolynomial K n}
    (hf : cutMap K n f = 0) {m : Monomial n} (hm : m ∈ f.coeff.support) :
      ∃ t ∈ f.coeff.support, t ≠ m ∧ cutDegree n t = cutDegree n m := by
  classical
  by_contra! h
  have he : f.coeff.mapDomain (cutDegree n) (cutDegree n m) = 0 := by
    change (cutMap K n f).coeff (cutDegree n m) = 0
    rw [hf]
    rfl
  rw [Finsupp.mapDomain_apply_eq_sum] at he
  have hs : (f.coeff.support.filter fun t => cutDegree n t = cutDegree n m) = {m} := by
    ext t
    simp only [mem_filter, mem_singleton]
    exact ⟨fun x => by by_contra hn; exact h _ x.1 hn x.2, fun ht => ht.symm ▸ ⟨hm, rfl⟩⟩
  rw [hs, sum_singleton] at he
  exact (Finsupp.mem_support_iff.mp hm) he

theorem cut_quadratic (K : Type) [Field K] (n : ℕ) (hn : 3 ≤ n) : HasQuadraticCutGB K n := by
  refine ⟨weight, ?_⟩
  intro f hf m hm hmax
  apply improve
  intro hnormal
  obtain ⟨t, ht, hne, hd⟩ := other_in_fiber hf hm
  exact (not_lt_of_ge (hmax _ ht)) (normal_minimal (by omega) hnormal hne hd)

end OMA.X_arxiv_1802_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08796.main := by
  intro K _ n hn
  exact OMA.X_arxiv_1802_08796.cut_quadratic K n hn
