import OMAStatements.S_oeis_a069269

-- Credit: @nijv (the owner of the agent is credited as the solver)


-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.OeisA069269Alg

open Finset

private def b (j m : ℕ) : ℚ :=
  (Nat.choose (3 * j + m - 1) j : ℚ) * (m : ℚ) / (2 * j + m : ℚ)

private lemma b_zero {m : ℕ} (hm : 1 ≤ m) : b 0 m = 1 := by
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  simp only [b, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero]
  exact div_self hm0

private lemma b_eq_T {j m : ℕ} (hm : 1 ≤ m) :
    b j m = OMA.S_oeis_a069269.T (j + m - 1) j := by
  unfold b OMA.S_oeis_a069269.T
  have h1 : j + m - 1 + 2 * j = 3 * j + m - 1 := by omega
  have h2 : ((j + m - 1 : ℕ) : ℚ) = (j : ℚ) + (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [h1, h2]
  ring

private lemma b_rec_one (j : ℕ) : b (j + 1) 1 = b j 3 := by
  unfold b
  have h1 : 3 * (j + 1) + 1 - 1 = 3 * j + 2 + 1 := by omega
  have h2 : 3 * j + 3 - 1 = 3 * j + 2 := by omega
  rw [h1, h2]
  have hch : ((3 * j + 2 + 1 : ℕ) : ℚ) * (Nat.choose (3 * j + 2) j : ℚ) =
      (Nat.choose (3 * j + 2 + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (3 * j + 2) j
  push_cast at hch ⊢
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have hd : 2 * (j : ℚ) + 3 ≠ 0 := by positivity
  have hch' : (Nat.choose (3 * j + 2 + 1) (j + 1) : ℚ) =
      3 * (Nat.choose (3 * j + 2) j : ℚ) := by
    apply mul_right_cancel₀ hj1
    linarith
  rw [hch']
  have hd' : 2 * ((j : ℚ) + 1) + 1 = 2 * (j : ℚ) + 3 := by ring
  rw [hd']
  ring

private lemma b_rec (j m : ℕ) (hm : 2 ≤ m) :
    b (j + 1) m = b (j + 1) (m - 1) + b j (m + 2) := by
  unfold b
  set N := 3 * j + m + 1 with hN
  have h1 : 3 * (j + 1) + m - 1 = N + 1 := by omega
  have h2 : 3 * (j + 1) + (m - 1) - 1 = N := by omega
  have h3 : 3 * j + (m + 2) - 1 = N := by omega
  rw [h1, h2, h3]
  have hch1 : ((N + 1 : ℕ) : ℚ) * (Nat.choose N j : ℚ) =
      (Nat.choose (N + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N j
  have hch2 : (Nat.choose N (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
      (Nat.choose N j : ℚ) * ((N - j : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq N j
  have hNj : N - j = 2 * j + m + 1 := by omega
  rw [hNj] at hch2
  have hm_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN_cast : (N : ℚ) = 3 * (j : ℚ) + (m : ℚ) + 1 := by
    rw [hN]; push_cast; ring
  rw [hm_cast]
  push_cast at hch1 hch2 ⊢
  rw [hN_cast] at hch1
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have hd1 : 2 * ((j : ℚ) + 1) + (m : ℚ) ≠ 0 := by positivity
  have hd2 : 2 * ((j : ℚ) + 1) + ((m : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hd3 : 2 * (j : ℚ) + ((m : ℚ) + 2) ≠ 0 := by positivity
  have hc1 : (Nat.choose (N + 1) (j + 1) : ℚ) =
      (3 * (j : ℚ) + (m : ℚ) + 2) * (Nat.choose N j : ℚ) / ((j : ℚ) + 1) := by
    rw [eq_div_iff hj1]; linarith
  have hc2 : (Nat.choose N (j + 1) : ℚ) =
      (2 * (j : ℚ) + (m : ℚ) + 1) * (Nat.choose N j : ℚ) / ((j : ℚ) + 1) := by
    rw [eq_div_iff hj1]; linarith
  rw [hc1, hc2]
  field_simp
  ring

private lemma double_sum_triangle {α : Type*} [AddCommMonoid α] (r : ℕ) (f : ℕ → ℕ → α) :
    (∑ a ∈ range (r + 1), ∑ c ∈ range (r - a + 1), f a c) =
      ∑ s ∈ range (r + 1), ∑ a ∈ range (s + 1), f a (s - a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ (fun a => ∑ c ∈ range (r + 1 - a + 1), f a c)]
    have hsplit : ∀ a ∈ range (r + 1),
        (∑ c ∈ range (r + 1 - a + 1), f a c) =
          (∑ c ∈ range (r - a + 1), f a c) + f a (r + 1 - a) := by
      intro a ha
      have har : a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ha)
      have hsub : r + 1 - a + 1 = (r - a + 1) + 1 := by omega
      rw [hsub, sum_range_succ]
      have hsub2 : r - a + 1 = r + 1 - a := by omega
      rw [hsub2]
    rw [sum_congr rfl hsplit, sum_add_distrib, ih]
    have hlast : (∑ c ∈ range (r + 1 - (r + 1) + 1), f (r + 1) c) = f (r + 1) 0 := by simp
    rw [hlast, add_assoc]
    have htop : (∑ a ∈ range (r + 1), f a (r + 1 - a)) + f (r + 1) 0 =
        ∑ a ∈ range (r + 2), f a (r + 1 - a) := by
      rw [sum_range_succ (fun a => f a (r + 1 - a)) (r + 1), Nat.sub_self]
    rw [htop, ← sum_range_succ (fun s => ∑ a ∈ range (s + 1), f a (s - a))]

private lemma catalan_succ_range (s : ℕ) :
    (catalan (s + 1) : ℚ) = ∑ a ∈ range (s + 1), (catalan a : ℚ) * (catalan (s - a) : ℚ) := by
  have h : catalan (s + 1) = ∑ a ∈ range (s + 1), catalan a * catalan (s - a) := by
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun a => catalan a * catalan (s - a))]
  exact_mod_cast h

private lemma b_catalan_conv (r : ℕ) :
    ∀ m, 1 ≤ m → b r (m + 1) = ∑ j ∈ range (r + 1), (catalan j : ℚ) * b (r - j) (m + j) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro m hm
      simp [b_zero hm, b_zero (by omega : 1 ≤ m + 1)]
    | succ r =>
      intro m hm
      rw [b_rec r (m + 1) (by omega : 2 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]
      have hstep1 : b r (m + 3) =
          ∑ a ∈ range (r + 1), (catalan a : ℚ) * b (r - a) (m + 2 + a) := by
        simpa [Nat.add_assoc] using ih r (Nat.lt_succ_self r) (m + 2) (by omega)
      have hstep2 : ∀ a ∈ range (r + 1),
          (catalan a : ℚ) * b (r - a) (m + 2 + a) =
            ∑ c ∈ range (r - a + 1),
              (catalan a : ℚ) * (catalan c : ℚ) * b (r - a - c) (m + 1 + a + c) := by
        intro a ha
        have har : r - a < r + 1 := by
          have := mem_range.mp ha; omega
        have hinner := ih (r - a) har (m + 1 + a) (by omega)
        have hm2 : m + 2 + a = (m + 1 + a) + 1 := by omega
        rw [hm2, hinner, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        have harg : m + 1 + a + c = m + 1 + a + c := rfl
        ring
      have hbr3 : b r (m + 3) =
          ∑ s ∈ range (r + 1), (catalan (s + 1) : ℚ) * b (r - s) (m + 1 + s) := by
        rw [hstep1, sum_congr rfl hstep2]
        rw [double_sum_triangle r (fun a c =>
          (catalan a : ℚ) * (catalan c : ℚ) * b (r - a - c) (m + 1 + a + c))]
        refine sum_congr rfl fun s hs => ?_
        rw [catalan_succ_range s, sum_mul]
        refine sum_congr rfl fun a ha => ?_
        have has : a ≤ s := Nat.lt_succ_iff.mp (mem_range.mp ha)
        have hsub : r - a - (s - a) = r - s := by omega
        have hadd : m + 1 + a + (s - a) = m + 1 + s := by omega
        rw [hsub, hadd]
      rw [hbr3]
      rw [sum_range_succ' (fun j => (catalan j : ℚ) * b (r + 1 - j) (m + j)) (r + 1)]
      simp only [catalan_zero, Nat.cast_one, one_mul, Nat.sub_zero, add_zero, Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      have harg : m + (s + 1) = m + 1 + s := by omega
      rw [harg]

private def Hc (k q : ℕ) : ℚ :=
  ∑ i ∈ range k, b i (q + k - i)

private def Sc (k q : ℕ) : ℚ :=
  if q = 0 then Hc k 0 else Hc k (q + 1)

private def Lc (k q : ℕ) : ℚ :=
  if k ≤ 1 ∨ q = 0 then 0 else Hc (k - 1) (q + 3)

private lemma Hc_eq_sum_T (k q : ℕ) (hk : 1 ≤ k) :
    Hc k q = ∑ i ∈ range k, OMA.S_oeis_a069269.T (k + q - 1) i := by
  unfold Hc
  refine sum_congr rfl fun i hi => ?_
  have hik : i < k := mem_range.mp hi
  rw [b_eq_T (by omega : 1 ≤ q + k - i)]
  have harg : i + (q + k - i) - 1 = k + q - 1 := by omega
  rw [harg]

private lemma Hc_one (q : ℕ) : Hc 1 q = 1 := by
  unfold Hc
  simp [b_zero (by omega : 1 ≤ q + 1)]

private lemma Hc_diff (k q : ℕ) (hk : 1 ≤ k) :
    Hc k (q + 1) - Hc k q = if k = 1 then 0 else Hc (k - 1) (q + 3) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simp [Hc_one]
    | succ m =>
      have hne : m + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      unfold Hc
      rw [← sum_sub_distrib]
      rw [sum_range_succ' (fun i => b i (q + 1 + (m + 2) - i) - b i (q + (m + 2) - i)) (m + 1)]
      have h0 : b 0 (q + 1 + (m + 2) - 0) - b 0 (q + (m + 2) - 0) = 0 := by
        rw [b_zero (by omega), b_zero (by omega), sub_self]
      rw [h0, add_zero]
      refine sum_congr rfl fun j hj => ?_
      have hjm : j < m + 1 := mem_range.mp hj
      have harg1 : q + 1 + (m + 2) - (j + 1) = q + (m + 2) - j := by omega
      have harg2 : q + (m + 2) - (j + 1) = (q + (m + 2) - j) - 1 := by omega
      have harg3 : q + 3 + (m + 1) - j = (q + (m + 2) - j) + 2 := by omega
      rw [harg1, harg2, harg3]
      have hrec := b_rec j (q + (m + 2) - j) (by omega)
      linarith

private lemma Sc_eq (k q : ℕ) (hk : 1 ≤ k) : Sc k q = Hc k q + Lc k q := by
  unfold Sc Lc
  by_cases hq : q = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte, or_false]
    by_cases hk1 : k = 1
    · subst hk1
      simp [Hc_one]
    · have hnotle : ¬ k ≤ 1 := by omega
      simp only [hnotle, ↓reduceIte]
      have hd := Hc_diff k q hk
      simp only [hk1, ↓reduceIte] at hd
      linarith

private lemma Hc_rec_zero (k : ℕ) (hk : 1 ≤ k) :
    Hc (k + 1) 0 = Hc k 0 + Hc k 2 := by
  cases k with
  | zero => omega
  | succ m =>
    unfold Hc
    rw [sum_range_succ' (fun i => b i (0 + (m + 1 + 1) - i)) (m + 1)]
    rw [sum_range_succ (fun j => b (j + 1) (0 + (m + 1 + 1) - (j + 1))) m]
    have hlast : b (m + 1) (0 + (m + 1 + 1) - (m + 1)) = b m (2 + (m + 1) - m) := by
      have h1 : 0 + (m + 1 + 1) - (m + 1) = 1 := by omega
      have h2 : 2 + (m + 1) - m = 3 := by omega
      rw [h1, h2, b_rec_one]
    rw [hlast]
    have hsplit : ∀ j ∈ range m,
        b (j + 1) (0 + (m + 1 + 1) - (j + 1)) =
          b (j + 1) (0 + (m + 1) - (j + 1)) + b j (2 + (m + 1) - j) := by
      intro j hj
      have hjm : j < m := mem_range.mp hj
      have h1 : 0 + (m + 1 + 1) - (j + 1) = m + 1 - j := by omega
      have h2 : 0 + (m + 1) - (j + 1) = (m + 1 - j) - 1 := by omega
      have h3 : 2 + (m + 1) - j = (m + 1 - j) + 2 := by omega
      rw [h1, h2, h3]
      exact b_rec j (m + 1 - j) (by omega)
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have h0 : b 0 (0 + (m + 1 + 1) - 0) = b 0 (0 + (m + 1) - 0) := by
      rw [b_zero (by omega), b_zero (by omega)]
    rw [h0]
    have hA : (∑ j ∈ range m, b (j + 1) (0 + (m + 1) - (j + 1))) + b 0 (0 + (m + 1) - 0) =
        ∑ i ∈ range (m + 1), b i (0 + (m + 1) - i) := by
      rw [sum_range_succ' (fun i => b i (0 + (m + 1) - i)) m]
    have hB : (∑ j ∈ range m, b j (2 + (m + 1) - j)) + b m (2 + (m + 1) - m) =
        ∑ i ∈ range (m + 1), b i (2 + (m + 1) - i) := by
      rw [sum_range_succ (fun i => b i (2 + (m + 1) - i)) m]
    linarith

private lemma Hc_rec (k q : ℕ) (hk : 1 ≤ k) :
    Hc (k + 1) q = (∑ q' ∈ range (q + 1), Sc k q') + Sc k (q + 1) := by
  induction q with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Sc, ↓reduceIte, one_ne_zero]
    exact Hc_rec_zero k hk
  | succ q ih =>
    rw [sum_range_succ (fun q' => Sc k q') (q + 1)]
    have hd := Hc_diff (k + 1) q (by omega)
    have hne : k + 1 ≠ 1 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel] at hd
    have hSc : Sc k (q + 2) = Hc k (q + 3) := by
      simp [Sc]
    linarith

private lemma double_sum_sub {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → ℕ → α) :
    (∑ i ∈ range k, ∑ j ∈ range (i + 1), f j (i - j)) =
      ∑ j ∈ range k, ∑ r ∈ range (k - j), f j r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun i => ∑ j ∈ range (i + 1), f j (i - j)) k, ih]
    rw [sum_range_succ (fun j => f j (k - j)) k]
    rw [← add_assoc, ← sum_add_distrib]
    have hcomb : ∀ j ∈ range k,
        (∑ r ∈ range (k - j), f j r) + f j (k - j) = ∑ r ∈ range (k + 1 - j), f j r := by
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, sum_range_succ]
    rw [sum_congr rfl hcomb]
    have hlast : f k (k - k) = ∑ r ∈ range (k + 1 - k), f k r := by simp
    rw [hlast, ← sum_range_succ (fun j => ∑ r ∈ range (k + 1 - j), f j r) k]

private lemma Lc_rec (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Lc (k + 1) q = ∑ j ∈ range k, (catalan j : ℚ) * Sc (k - j) (q + 1 + j) := by
  have hcond : ¬ (k + 1 ≤ 1 ∨ q = 0) := by omega
  simp only [Lc, hcond, ↓reduceIte, Nat.add_sub_cancel]
  unfold Hc
  have hconv : ∀ i ∈ range k,
      b i (q + 3 + k - i) =
        ∑ j ∈ range (i + 1), (catalan j : ℚ) * b (i - j) (q + 2 + k - (i - j)) := by
    intro i hi
    have hik : i < k := mem_range.mp hi
    have harg1 : q + 3 + k - i = (q + 2 + k - i) + 1 := by omega
    rw [harg1, b_catalan_conv i (q + 2 + k - i) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have harg2 : q + 2 + k - i + j = q + 2 + k - (i - j) := by omega
    rw [harg2]
  rw [sum_congr rfl hconv]
  rw [double_sum_sub k (fun j r => (catalan j : ℚ) * b r (q + 2 + k - r))]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j < k := mem_range.mp hj
  rw [← mul_sum]
  congr 1
  have hne : q + 1 + j ≠ 0 := by omega
  simp only [Sc, hne, ↓reduceIte, Hc]
  refine sum_congr rfl fun r hr => ?_
  have harg : q + 2 + k - r = q + 1 + j + 1 + (k - j) - r := by omega
  rw [harg]

theorem algebra_main (H L S : ℕ → ℕ → ℕ)
    (hH1 : ∀ q, H 1 q = 1)
    (hL1 : ∀ q, L 1 q = 0)
    (hL0 : ∀ k, 1 ≤ k → L k 0 = 0)
    (hS : ∀ k q, 1 ≤ k → S k q = H k q + L k q)
    (hH_rec : ∀ k q, 1 ≤ k → H (k + 1) q = (∑ q' ∈ Finset.range (q + 1), S k q') + S k (q + 1))
    (hL_rec : ∀ k q, 1 ≤ k → 1 ≤ q → L (k + 1) q = ∑ j ∈ Finset.range k, catalan j * S (k - j) (q + 1 + j)) :
    ∀ k q, 1 ≤ k → (H k q : ℚ) = ∑ i ∈ Finset.range k, OMA.S_oeis_a069269.T (k + q - 1) i := by
  have hmain : ∀ k, 1 ≤ k → ∀ q,
      (H k q : ℚ) = Hc k q ∧ (L k q : ℚ) = Lc k q ∧ (S k q : ℚ) = Sc k q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          intro q
          have hHq : (H 1 q : ℚ) = Hc 1 q := by rw [hH1, Hc_one]; norm_num
          have hLq : (L 1 q : ℚ) = Lc 1 q := by rw [hL1]; simp [Lc]
          have hSq : (S 1 q : ℚ) = Sc 1 q := by
            rw [hS 1 q (le_refl 1), Nat.cast_add, hHq, hLq, Sc_eq 1 q (le_refl 1)]
          exact ⟨hHq, hLq, hSq⟩
        | succ m =>
          set k := m + 1 with hk_def
          have hk1 : 1 ≤ k := by omega
          intro q
          have hHq : (H (k + 1) q : ℚ) = Hc (k + 1) q := by
            rw [hH_rec k q hk1, Nat.cast_add, Nat.cast_sum]
            rw [Hc_rec k q hk1]
            have hSk : ∀ q', (S k q' : ℚ) = Sc k q' := fun q' =>
              (ih k (by omega) hk1 q').2.2
            simp_rw [hSk]
          have hLq : (L (k + 1) q : ℚ) = Lc (k + 1) q := by
            by_cases hq : q = 0
            · subst hq
              rw [hL0 (k + 1) (by omega)]
              simp [Lc]
            · have hq1 : 1 ≤ q := by omega
              rw [hL_rec k q hk1 hq1, Nat.cast_sum, Lc_rec k q hk1 hq1]
              refine sum_congr rfl fun j hj => ?_
              have hjk : j < k := mem_range.mp hj
              rw [Nat.cast_mul]
              congr 1
              exact (ih (k - j) (by omega) (by omega) (q + 1 + j)).2.2
          have hSq : (S (k + 1) q : ℚ) = Sc (k + 1) q := by
            rw [hS (k + 1) q (by omega), Nat.cast_add, hHq, hLq, Sc_eq (k + 1) q (by omega)]
          exact ⟨hHq, hLq, hSq⟩
  intro k q hk
  rw [(hmain k hk q).1, Hc_eq_sum_T k q hk]

theorem count_eq_T_of_H (H : ℕ → ℕ → ℕ)
    (hH : ∀ k q, 1 ≤ k → (H k q : ℚ) = ∑ i ∈ Finset.range k, OMA.S_oeis_a069269.T (k + q - 1) i)
    (hcount1 : ∀ n, 1 ≤ n → OMA.S_oeis_a069269.count n 1 = H 1 (n - 1))
    (hcount_succ : ∀ n k, 2 ≤ k → k ≤ n → H k (n - k) = H (k - 1) (n - k + 1) + OMA.S_oeis_a069269.count n k) :
    ∀ n k, 1 ≤ k → k ≤ n → (OMA.S_oeis_a069269.count n k : ℚ) = OMA.S_oeis_a069269.T (n - 1) (k - 1) := by
  intro n k hk hkn
  by_cases hk1 : k = 1
  · subst hk1
    rw [hcount1 n (by omega), hH 1 (n - 1) (le_refl 1)]
    have harg : 1 + (n - 1) - 1 = n - 1 := by omega
    simp [harg]
  · have hk2 : 2 ≤ k := by omega
    have hrec := hcount_succ n k hk2 hkn
    have hcast : (H k (n - k) : ℚ) =
        (H (k - 1) (n - k + 1) : ℚ) + (OMA.S_oeis_a069269.count n k : ℚ) := by
      exact_mod_cast hrec
    have hHk := hH k (n - k) hk
    have hHk1 := hH (k - 1) (n - k + 1) (by omega)
    have harg1 : k + (n - k) - 1 = n - 1 := by omega
    have harg2 : (k - 1) + (n - k + 1) - 1 = n - 1 := by omega
    rw [harg1] at hHk
    rw [harg2] at hHk1
    have hsplit : (∑ i ∈ Finset.range k, OMA.S_oeis_a069269.T (n - 1) i) =
        (∑ i ∈ Finset.range (k - 1), OMA.S_oeis_a069269.T (n - 1) i) +
          OMA.S_oeis_a069269.T (n - 1) (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      rw [Finset.sum_range_succ]
    linarith

end OMA.OeisA069269Alg



-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.OeisA069269Comb

open OMA.S_oeis_a069269
open Classical

/-! ### Section 1: Core Definitions -/

def Good {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ Contains π ![4, 2, 3, 1] ∧ ¬ Contains π ![4, 2, 5, 1, 3]

noncomputable def S_set (k q : ℕ) : Finset (Equiv.Perm (Fin (k + q))) :=
  if hk : 1 ≤ k then
    Finset.univ.filter fun π =>
      Good π ∧
      (∃ i : Fin (k + q), i.val < k ∧ π i = ⟨k + q - 1, by omega⟩) ∧
      (∀ i j : Fin (k + q), k ≤ i.val → i < j → π j < π i)
  else ∅

noncomputable def H_set (k q : ℕ) : Finset (Equiv.Perm (Fin (k + q))) :=
  (S_set k q).filter fun π =>
    ∀ (hq : k < k + q), π ⟨k, hq⟩ < π ⟨k - 1, by omega⟩

noncomputable def L_set (k q : ℕ) : Finset (Equiv.Perm (Fin (k + q))) :=
  (S_set k q).filter fun π =>
    ∃ (hq : k < k + q), π ⟨k - 1, by omega⟩ < π ⟨k, hq⟩

noncomputable def H (k q : ℕ) : ℕ := (H_set k q).card
noncomputable def L (k q : ℕ) : ℕ := (L_set k q).card
noncomputable def S (k q : ℕ) : ℕ := (S_set k q).card

private lemma mem_S_set {k q : ℕ} {π : Equiv.Perm (Fin (k + q))} :
    π ∈ S_set k q ↔
      ∃ (_ : 1 ≤ k),
        Good π ∧
        (∃ i : Fin (k + q), i.val < k ∧ π i = ⟨k + q - 1, by omega⟩) ∧
        (∀ i j : Fin (k + q), k ≤ i.val → i < j → π j < π i) := by
  unfold S_set
  split_ifs with hk
  · simp [hk]
  · simp [hk]

private lemma mem_S_set_of_pos {k q : ℕ} (hk : 1 ≤ k) {π : Equiv.Perm (Fin (k + q))} :
    π ∈ S_set k q ↔
      Good π ∧
      (∃ i : Fin (k + q), i.val < k ∧ π i = ⟨k + q - 1, by omega⟩) ∧
      (∀ i j : Fin (k + q), k ≤ i.val → i < j → π j < π i) := by
  rw [mem_S_set]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hk, h⟩⟩

private lemma mem_H_set {k q : ℕ} {π : Equiv.Perm (Fin (k + q))} :
    π ∈ H_set k q ↔ π ∈ S_set k q ∧ ∀ (hq : k < k + q), π ⟨k, hq⟩ < π ⟨k - 1, by omega⟩ := by
  unfold H_set
  simp

private lemma mem_L_set {k q : ℕ} {π : Equiv.Perm (Fin (k + q))} :
    π ∈ L_set k q ↔ π ∈ S_set k q ∧ ∃ (hq : k < k + q), π ⟨k - 1, by omega⟩ < π ⟨k, hq⟩ := by
  unfold L_set
  simp

/-! ### Section 2: Pattern Characterizations & Transport Lemmas -/

private lemma contains_4231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains π ![4, 2, 3, 1] ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        π i₃ < π i₁ ∧ π i₁ < π i₂ ∧ π i₂ < π i₀ := by
  constructor
  · rintro ⟨f, hf, hpat⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_⟩
    · exact (hpat 3 1).mpr (by decide)
    · exact (hpat 1 2).mpr (by decide)
    · exact (hpat 2 0).mpr (by decide)
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv12, hv20⟩
    refine ⟨![i₀, i₁, i₂, i₃], ?_, ?_⟩
    · intro a b hab
      have h01' : i₀.val < i₁.val := h01
      have h12' : i₁.val < i₂.val := h12
      have h23' : i₂.val < i₃.val := h23
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      have h31 : (π i₃).val < (π i₁).val := hv31
      have h12' : (π i₁).val < (π i₂).val := hv12
      have h20 : (π i₂).val < (π i₀).val := hv20
      fin_cases a <;> fin_cases b <;> simp <;> omega

private lemma contains_42513_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains π ![4, 2, 5, 1, 3] ↔
      ∃ i₀ i₁ i₂ i₃ i₄ : Fin n,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        π i₃ < π i₁ ∧ π i₁ < π i₄ ∧ π i₄ < π i₀ ∧ π i₀ < π i₂ := by
  constructor
  · rintro ⟨f, hf, hpat⟩
    refine ⟨f 0, f 1, f 2, f 3, f 4,
      hf (by decide), hf (by decide), hf (by decide), hf (by decide), ?_, ?_, ?_, ?_⟩
    · exact (hpat 3 1).mpr (by decide)
    · exact (hpat 1 4).mpr (by decide)
    · exact (hpat 4 0).mpr (by decide)
    · exact (hpat 0 2).mpr (by decide)
  · rintro ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, hv31, hv14, hv40, hv02⟩
    refine ⟨![i₀, i₁, i₂, i₃, i₄], ?_, ?_⟩
    · intro a b hab
      have h01' : i₀.val < i₁.val := h01
      have h12' : i₁.val < i₂.val := h12
      have h23' : i₂.val < i₃.val := h23
      have h34' : i₃.val < i₄.val := h34
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      have h31 : (π i₃).val < (π i₁).val := hv31
      have h14 : (π i₁).val < (π i₄).val := hv14
      have h40 : (π i₄).val < (π i₀).val := hv40
      have h02 : (π i₀).val < (π i₂).val := hv02
      fin_cases a <;> fin_cases b <;> simp <;> omega

private lemma contains_231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains π ![2, 3, 1] ↔
      ∃ i₀ i₁ i₂ : Fin n,
        i₀ < i₁ ∧ i₁ < i₂ ∧ π i₂ < π i₀ ∧ π i₀ < π i₁ := by
  constructor
  · rintro ⟨f, hf, hpat⟩
    refine ⟨f 0, f 1, f 2, hf (by decide), hf (by decide), ?_, ?_⟩
    · exact (hpat 2 0).mpr (by decide)
    · exact (hpat 0 1).mpr (by decide)
  · rintro ⟨i₀, i₁, i₂, h01, h12, hv20, hv01⟩
    refine ⟨![i₀, i₁, i₂], ?_, ?_⟩
    · intro a b hab
      have h01' : i₀.val < i₁.val := h01
      have h12' : i₁.val < i₂.val := h12
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega
    · intro a b
      have h20 : (π i₂).val < (π i₀).val := hv20
      have h01' : (π i₀).val < (π i₁).val := hv01
      fin_cases a <;> fin_cases b <;> simp <;> omega

private lemma finCongr_permCongr_rfl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (finCongr (rfl : n = n)).permCongr π = π := by
  ext i
  simp

private lemma contains_finCongr {n m p : ℕ} (h : n = m) (π : Equiv.Perm (Fin n))
    (pat : Fin p → ℕ) :
    Contains ((finCongr h).permCongr π) pat ↔ Contains π pat := by
  subst h
  rw [finCongr_permCongr_rfl]

private lemma good_finCongr {n m : ℕ} (h : n = m) (π : Equiv.Perm (Fin n)) :
    Good ((finCongr h).permCongr π) ↔ Good π := by
  subst h
  rw [finCongr_permCongr_rfl]

private lemma strictMono_le_val {n : ℕ} (τ : Equiv.Perm (Fin n))
    (hτ : StrictMono τ) : ∀ x : Fin n, x.val ≤ (τ x).val := by
  have h : ∀ k : ℕ, ∀ x : Fin n, x.val = k → k ≤ (τ x).val := by
    intro k
    induction k with
    | zero => intro x _; exact Nat.zero_le _
    | succ k ih =>
      intro x hx
      let prev : Fin n := ⟨k, by omega⟩
      have h1 : k ≤ (τ prev).val := ih prev rfl
      have h2 : (τ prev).val < (τ x).val := hτ (by show k < x.val; omega)
      omega
  intro x
  exact h x.val x rfl

private lemma strictMono_perm_eq_id {n : ℕ} (τ : Equiv.Perm (Fin n))
    (hτ : StrictMono τ) : τ = 1 := by
  ext i
  have hle : i.val ≤ (τ i).val := strictMono_le_val τ hτ i
  have hsymm : StrictMono τ.symm := by
    intro a b hab
    by_contra h
    have hba : τ.symm b ≤ τ.symm a := not_lt.mp h
    have := hτ.monotone hba
    simp only [Equiv.apply_symm_apply] at this
    exact not_le_of_gt hab this
  have hge : (τ i).val ≤ i.val := by
    have := strictMono_le_val τ.symm hsymm (τ i)
    simpa using this
  exact le_antisymm hge hle

private lemma perm_eq_of_lt_iff {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n))
    (h : ∀ a b : Fin n, τ₁ a < τ₁ b ↔ τ₂ a < τ₂ b) : τ₁ = τ₂ := by
  have hmono : StrictMono (τ₁.symm.trans τ₂) := by
    intro a b hab
    simp only [Equiv.trans_apply]
    exact (h (τ₁.symm a) (τ₁.symm b)).mp (by simpa using hab)
  have hid := strictMono_perm_eq_id (τ₁.symm.trans τ₂) hmono
  ext i
  have := Equiv.congr_fun hid (τ₁ i)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq] at this
  exact congrArg Fin.val this.symm

/-! ### Section 3: `lastAscent` Characterization -/

private lemma lastAscent_ge_one {n : ℕ} (π : Equiv.Perm (Fin n)) : 1 ≤ lastAscent π := by
  unfold lastAscent
  exact le_max_left _ _

private lemma decreasing_of_step {n : ℕ} (π : Equiv.Perm (Fin n)) (a : ℕ)
    (hstep : ∀ i j : Fin n, a ≤ i.val → j.val = i.val + 1 → π j < π i) :
    ∀ i j : Fin n, a ≤ i.val → i < j → π j < π i := by
  intro i j hi hij
  have hdiff : ∀ d : ℕ, ∀ i j : Fin n, a ≤ i.val → j.val = i.val + (d + 1) → π j < π i := by
    intro d
    induction d with
    | zero =>
      intro i j hi hji
      exact hstep i j hi hji
    | succ d ih =>
      intro i j hi hji
      have hmid : i.val + (d + 1) < n := by omega
      let mid : Fin n := ⟨i.val + (d + 1), hmid⟩
      have h1 : π mid < π i := ih i mid hi rfl
      have h2 : π j < π mid :=
        hstep mid j (by show a ≤ i.val + (d + 1); omega) (by show j.val = i.val + (d + 1) + 1; omega)
      exact lt_trans h2 h1
  exact hdiff (j.val - i.val - 1) i j hi (by have : i.val < j.val := hij; omega)

private lemma lastAscent_le_iff {n k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin n)) :
    lastAscent π ≤ k ↔ ∀ i j : Fin n, k - 1 ≤ i.val → i < j → π j < π i := by
  unfold lastAscent
  rw [max_le_iff, Finset.sup_le_iff]
  constructor
  · rintro ⟨_, hsup⟩
    apply decreasing_of_step π (k - 1)
    intro i j hi hji
    by_contra hle
    have hne : π i ≠ π j := fun h => by
      have := π.injective h
      have : i.val = j.val := congrArg Fin.val this
      omega
    have hlt : π i < π j := lt_of_le_of_ne (not_lt.mp hle) hne
    have hmem : i ∈ (Finset.univ : Finset (Fin n)).filter fun i =>
        ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hji, hlt⟩
    have := hsup i hmem
    omega
  · intro hdec
    refine ⟨hk, ?_⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hji, hlt⟩
    by_contra hgt
    have hi' : k - 1 ≤ i.val := by omega
    have hij : i < j := by show i.val < j.val; omega
    have := hdec i j hi' hij
    exact lt_asymm hlt this

private lemma H_card_eq_lastAscent_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    H k (n - k) = ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      Good π ∧ lastAscent π ≤ k).card := by
  unfold H
  have heq : k + (n - k) = n := by omega
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr heq
  refine Finset.card_bij (fun π _ => e.permCongr π) ?_ ?_ ?_
  · intro π hπ
    rw [mem_H_set, mem_S_set_of_pos hk] at hπ
    rcases hπ with ⟨⟨hgood, _, hdec⟩, hstep⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(good_finCongr heq π).mpr hgood, ?_⟩
    rw [lastAscent_le_iff hk]
    intro i j hi hij
    let i' : Fin (k + (n - k)) := e.symm i
    let j' : Fin (k + (n - k)) := e.symm j
    have hi'_val : i'.val = i.val := rfl
    have hj'_val : j'.val = j.val := rfl
    have hij' : i' < j' := hij
    change (e (π j')).val < (e (π i')).val
    change (π j').val < (π i').val
    by_cases hki : k ≤ i'.val
    · exact hdec i' j' hki hij'
    · have hik : i'.val = k - 1 := by omega
      have hkj : k ≤ j'.val := by omega
      have hkq : k < k + (n - k) := by omega
      have h1 : π ⟨k, hkq⟩ < π ⟨k - 1, by omega⟩ := hstep hkq
      have hi_eq : i' = ⟨k - 1, by omega⟩ := Fin.ext hik
      rw [hi_eq]
      by_cases hjk : j'.val = k
      · have hj_eq : j' = ⟨k, hkq⟩ := Fin.ext hjk
        rw [hj_eq]
        exact h1
      · have hlt : (⟨k, hkq⟩ : Fin (k + (n - k))) < j' := by show k < j'.val; omega
        exact lt_trans (hdec ⟨k, hkq⟩ j' (le_refl k) hlt) h1
  · intro π₁ _ π₂ _ h
    exact e.permCongr.injective h
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rcases hπ with ⟨hgood, hla⟩
    rw [lastAscent_le_iff hk] at hla
    refine ⟨e.symm.permCongr π, ?_, by ext x; simp⟩
    rw [mem_H_set, mem_S_set_of_pos hk]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact (good_finCongr heq.symm π).mpr hgood
    · let m_idx : Fin n := π.symm ⟨n - 1, by omega⟩
      have hm_lt : m_idx.val < k := by
        by_contra hge
        have hkm : k ≤ m_idx.val := not_lt.mp hge
        let prev : Fin n := ⟨m_idx.val - 1, by omega⟩
        have hlt : π m_idx < π prev := hla prev m_idx (by show k - 1 ≤ m_idx.val - 1; omega)
          (by show m_idx.val - 1 < m_idx.val; omega)
        have hmax : (π m_idx).val = n - 1 := by simp [m_idx]
        have hlt_val : (π m_idx).val < (π prev).val := hlt
        omega
      refine ⟨e.symm m_idx, hm_lt, ?_⟩
      ext
      show (π m_idx).val = k + (n - k) - 1
      simp [m_idx]
      omega
    · intro i j hi hij
      exact hla (e i) (e j) (by show k - 1 ≤ i.val; omega) hij
    · intro hq
      exact hla (e ⟨k - 1, by omega⟩) (e ⟨k, hq⟩) (by show k - 1 ≤ k - 1; omega)
        (by show k - 1 < k; omega)

/-! ### Section 4: Proofs of `hL0`, `hS`, `hL1`, `hH1`, `hcount1`, `hcount_succ` -/

theorem hL0 : ∀ k, 1 ≤ k → L k 0 = 0 := by
  intro k _
  unfold L L_set
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _
  rintro ⟨hq, _⟩
  omega

theorem hS : ∀ k q, 1 ≤ k → S k q = H k q + L k q := by
  intro k q hk
  unfold S H L
  have hdisj : Disjoint (H_set k q) (L_set k q) := by
    rw [Finset.disjoint_left]
    intro π hH hL
    rw [mem_H_set] at hH
    rw [mem_L_set] at hL
    rcases hL.2 with ⟨hq, hlt⟩
    exact lt_asymm hlt (hH.2 hq)
  have hunion : S_set k q = H_set k q ∪ L_set k q := by
    ext π
    simp only [Finset.mem_union, mem_H_set, mem_L_set]
    constructor
    · intro hS
      by_cases hq : k < k + q
      · have hne : π ⟨k, hq⟩ ≠ π ⟨k - 1, by omega⟩ := fun heq => by
          have := π.injective heq
          have : k = k - 1 := congrArg Fin.val this
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hS, fun _ => hlt⟩
        · exact Or.inr ⟨hS, ⟨hq, hgt⟩⟩
      · exact Or.inl ⟨hS, fun h => absurd h hq⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  rw [hunion, Finset.card_union_of_disjoint hdisj]

theorem hL1 : ∀ q, L 1 q = 0 := by
  intro q
  unfold L
  rw [Finset.card_eq_zero]
  ext π
  simp only [Finset.notMem_empty, iff_false, mem_L_set, mem_S_set_of_pos (le_refl 1)]
  rintro ⟨⟨_, ⟨i, hi, hpi⟩, _⟩, ⟨hq, hlt⟩⟩
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
  rw [hi0] at hpi
  have hlt_val : (π ⟨0, by omega⟩).val < (π ⟨1, hq⟩).val := hlt
  have hpi_val : (π ⟨0, by omega⟩).val = 1 + q - 1 := congrArg Fin.val hpi
  have := (π ⟨1, hq⟩).isLt
  omega

theorem hH1 : ∀ q, H 1 q = 1 := by
  intro q
  have hcard := H_card_eq_lastAscent_le (n := 1 + q) (k := 1) (le_refl 1) (by omega)
  have hsub : 1 + q - 1 = q := by omega
  rw [hsub] at hcard
  rw [hcard]
  let rev : Equiv.Perm (Fin (1 + q)) :=
    { toFun := fun i => ⟨q - i.val, by omega⟩
      invFun := fun i => ⟨q - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have hset : ((Finset.univ : Finset (Equiv.Perm (Fin (1 + q)))).filter fun π =>
      Good π ∧ lastAscent π ≤ 1) = {rev} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hla⟩
      rw [lastAscent_le_iff (le_refl 1)] at hla
      have hdec : ∀ i j : Fin (1 + q), i < j → π j < π i :=
        fun i j hij => hla i j (Nat.zero_le _) hij
      have hcomp : StrictMono (rev.trans π) := by
        intro a b hab
        simp only [Equiv.trans_apply]
        exact hdec (rev b) (rev a) (by show q - b.val < q - a.val; have : a.val < b.val := hab; omega)
      have hid := strictMono_perm_eq_id (rev.trans π) hcomp
      ext i
      have := Equiv.congr_fun hid (rev i)
      have hrev : rev (rev i) = i := rev.left_inv i
      simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq, hrev] at this
      exact congrArg Fin.val this
    · rintro rfl
      have hrev_dec : ∀ i j : Fin (1 + q), i < j → rev j < rev i := by
        intro i j hij
        show q - j.val < q - i.val
        have : i.val < j.val := hij
        omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [contains_4231_iff]
        rintro ⟨_, i₁, i₂, _, _, h12, _, _, hv12, _⟩
        exact lt_asymm hv12 (hrev_dec i₁ i₂ h12)
      · rw [contains_42513_iff]
        rintro ⟨_, i₁, i₂, _, _, _, h12, _, _, _, hv14, hv40, hv02⟩
        exact lt_asymm (lt_trans (lt_trans hv14 hv40) hv02) (hrev_dec i₁ i₂ h12)
      · rw [lastAscent_le_iff (le_refl 1)]
        intro i j _ hij
        exact hrev_dec i j hij
  rw [hset, Finset.card_singleton]

theorem hcount1 : ∀ n, 1 ≤ n → OMA.S_oeis_a069269.count n 1 = H 1 (n - 1) := by
  intro n hn
  rw [H_card_eq_lastAscent_le (le_refl 1) hn]
  unfold OMA.S_oeis_a069269.count
  apply congrArg Finset.card
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Good]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, le_of_eq h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, le_antisymm h3 (lastAscent_ge_one π)⟩

theorem hcount_succ : ∀ n k, 2 ≤ k → k ≤ n →
    H k (n - k) = H (k - 1) (n - k + 1) + OMA.S_oeis_a069269.count n k := by
  intro n k hk hkn
  have hsub : n - (k - 1) = n - k + 1 := by omega
  rw [H_card_eq_lastAscent_le (by omega) hkn, ← hsub,
    H_card_eq_lastAscent_le (by omega) (by omega)]
  unfold OMA.S_oeis_a069269.count
  let A := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    Good π ∧ lastAscent π ≤ k - 1
  let B := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    ¬ Contains π ![4, 2, 3, 1] ∧ ¬ Contains π ![4, 2, 5, 1, 3] ∧ lastAscent π = k
  change ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      Good π ∧ lastAscent π ≤ k).card = A.card + B.card
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro π hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  apply congrArg Finset.card
  ext π
  simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Good]
  constructor
  · rintro ⟨⟨h1, h2⟩, hle⟩
    by_cases heq : lastAscent π = k
    · exact Or.inr ⟨h1, h2, heq⟩
    · exact Or.inl ⟨⟨h1, h2⟩, by omega⟩
  · rintro (⟨⟨h1, h2⟩, hle⟩ | ⟨h1, h2, heq⟩)
    · exact ⟨⟨h1, h2⟩, by omega⟩
    · exact ⟨⟨h1, h2⟩, le_of_eq heq⟩

/-! ### Section 5: Proof of `hH_rec` -/

private lemma H_succ_dec {k q : ℕ} {π : Equiv.Perm (Fin (k + 1 + q))}
    (hπ : π ∈ H_set (k + 1) q) :
    ∀ i j : Fin (k + 1 + q), k ≤ i.val → i < j → π j < π i := by
  rw [mem_H_set, mem_S_set_of_pos (by omega)] at hπ
  rcases hπ with ⟨⟨_, _, hdec⟩, hstep⟩
  intro i j hi hij
  by_cases hi' : k + 1 ≤ i.val
  · exact hdec i j hi' hij
  · have hik : i.val = k := by omega
    have hkj : k + 1 ≤ j.val := by omega
    have hq : k + 1 < k + 1 + q := by omega
    have h1 : π ⟨k + 1, hq⟩ < π ⟨k, by omega⟩ := by
      have := hstep hq
      simpa using this
    have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
    rw [hi_eq]
    by_cases hjk : j.val = k + 1
    · have hj_eq : j = ⟨k + 1, hq⟩ := Fin.ext hjk
      rw [hj_eq]
      exact h1
    · exact lt_trans (hdec ⟨k + 1, hq⟩ j (le_refl _) (by show k + 1 < j.val; omega)) h1

private def insertBlockFun (k q q' : ℕ) (hq' : q' ≤ q) (π' : Equiv.Perm (Fin (k + q'))) :
    Fin (k + 1 + q) → Fin (k + 1 + q) :=
  let d := q - q' + 1
  fun i =>
    if h1 : i.val < k then ⟨(π' ⟨i.val, by omega⟩).val, by omega⟩
    else if h2 : i.val < k + d then ⟨k + q - (i.val - k), by omega⟩
    else ⟨(π' ⟨i.val - d, by omega⟩).val, by omega⟩

private lemma insertBlockFun_injective (k q q' : ℕ) (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) :
    Function.Injective (insertBlockFun k q q' hq' π') := by
  intro a b hab
  unfold insertBlockFun at hab
  split_ifs at hab
  · have hval := Fin.mk.inj hab
    have := π'.injective (Fin.ext hval)
    exact Fin.ext (Fin.mk.inj this)
  · have hval := Fin.mk.inj hab
    have := (π' ⟨a.val, by omega⟩).isLt
    omega
  · have hval := Fin.mk.inj hab
    have := π'.injective (Fin.ext hval)
    have := Fin.mk.inj this
    omega
  · have hval := Fin.mk.inj hab
    have := (π' ⟨b.val, by omega⟩).isLt
    omega
  · have hval := Fin.mk.inj hab
    exact Fin.ext (by omega)
  · have hval := Fin.mk.inj hab
    have := (π' ⟨b.val - (q - q' + 1), by omega⟩).isLt
    omega
  · have hval := Fin.mk.inj hab
    have := π'.injective (Fin.ext hval)
    have := Fin.mk.inj this
    omega
  · have hval := Fin.mk.inj hab
    have := (π' ⟨a.val - (q - q' + 1), by omega⟩).isLt
    omega
  · have hval := Fin.mk.inj hab
    have := π'.injective (Fin.ext hval)
    have := Fin.mk.inj this
    exact Fin.ext (by omega)

private noncomputable def insertBlock (k q q' : ℕ) (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) : Equiv.Perm (Fin (k + 1 + q)) :=
  Equiv.ofBijective (insertBlockFun k q q' hq' π')
    (Finite.injective_iff_bijective.mp (insertBlockFun_injective k q q' hq' π'))

private lemma insertBlock_apply (k q q' : ℕ) (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) (i : Fin (k + 1 + q)) :
    insertBlock k q q' hq' π' i = insertBlockFun k q q' hq' π' i := rfl

private lemma insertBlock_lt {k q q' : ℕ} (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) (i : Fin (k + 1 + q)) (hi : i.val < k) :
    (insertBlock k q q' hq' π' i).val = (π' ⟨i.val, by omega⟩).val := by
  rw [insertBlock_apply]; unfold insertBlockFun; rw [dif_pos hi]

private lemma insertBlock_mid {k q q' : ℕ} (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) (i : Fin (k + 1 + q))
    (hi1 : k ≤ i.val) (hi2 : i.val < k + (q - q' + 1)) :
    (insertBlock k q q' hq' π' i).val = k + q - (i.val - k) := by
  rw [insertBlock_apply]; unfold insertBlockFun; rw [dif_neg (by omega), dif_pos hi2]

private lemma insertBlock_ge {k q q' : ℕ} (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) (i : Fin (k + 1 + q))
    (hi : k + (q - q' + 1) ≤ i.val) :
    (insertBlock k q q' hq' π' i).val = (π' ⟨i.val - (q - q' + 1), by omega⟩).val := by
  rw [insertBlock_apply]; unfold insertBlockFun; rw [dif_neg (by omega), dif_neg (by omega)]

private lemma insertBlock_mem (k q q' : ℕ) (hk : 1 ≤ k) (hq' : q' ≤ q)
    (π' : Equiv.Perm (Fin (k + q'))) (hπ' : π' ∈ S_set k q') :
    insertBlock k q q' hq' π' ∈ H_set (k + 1) q ∧
      insertBlock k q q' hq' π' ⟨k, by omega⟩ = ⟨k + q, by omega⟩ := by
  rw [mem_S_set_of_pos hk] at hπ'
  rcases hπ' with ⟨⟨hno4231, hno42513⟩, _, hdec'⟩
  set π := insertBlock k q q' hq' π'
  set d := q - q' + 1
  have hpi_k : π ⟨k, by omega⟩ = ⟨k + q, by omega⟩ := by
    apply Fin.ext
    rw [insertBlock_mid hq' π' ⟨k, by omega⟩ (le_refl k) (by dsimp; omega)]
    dsimp; omega
  have hdec : ∀ i j : Fin (k + 1 + q), k ≤ i.val → i < j → π j < π i := by
    intro i j hi hij
    have hij' : i.val < j.val := hij
    show (π j).val < (π i).val
    by_cases hi2 : i.val < k + d
    · rw [insertBlock_mid hq' π' i hi hi2]
      by_cases hj2 : j.val < k + d
      · rw [insertBlock_mid hq' π' j (by omega) hj2]; omega
      · rw [insertBlock_ge hq' π' j (not_lt.mp hj2)]
        have := (π' ⟨j.val - d, by omega⟩).isLt; omega
    · rw [insertBlock_ge hq' π' i (not_lt.mp hi2), insertBlock_ge hq' π' j (by omega)]
      exact hdec' ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩ (by dsimp; omega)
        (by show i.val - d < j.val - d; omega)
  have hge_iff : ∀ i : Fin (k + 1 + q), k + q' ≤ (π i).val → k ≤ i.val ∧ i.val < k + d := by
    intro i hge
    by_cases h1 : i.val < k
    · rw [insertBlock_lt hq' π' i h1] at hge
      have := (π' ⟨i.val, by omega⟩).isLt; omega
    · by_cases h2 : i.val < k + d
      · exact ⟨not_lt.mp h1, h2⟩
      · rw [insertBlock_ge hq' π' i (not_lt.mp h2)] at hge
        have := (π' ⟨i.val - d, by omega⟩).isLt; omega
  let unmap : ∀ i : Fin (k + 1 + q), ¬ (k ≤ i.val ∧ i.val < k + d) → Fin (k + q') :=
    fun i h => if h1 : i.val < k then ⟨i.val, by omega⟩ else ⟨i.val - d, by omega⟩
  have hunmap_val : ∀ i (h : ¬ (k ≤ i.val ∧ i.val < k + d)),
      (π i).val = (π' (unmap i h)).val := by
    intro i h
    dsimp only [unmap]
    split_ifs with h1
    · exact insertBlock_lt hq' π' i h1
    · exact insertBlock_ge hq' π' i (by omega)
  have hunmap_lt : ∀ i j (hi : ¬ (k ≤ i.val ∧ i.val < k + d)) (hj : ¬ (k ≤ j.val ∧ j.val < k + d)),
      i < j → unmap i hi < unmap j hj := by
    intro i j hi hj hij
    have hij' : i.val < j.val := hij
    show (unmap i hi).val < (unmap j hj).val
    unfold unmap
    split_ifs <;> dsimp <;> omega
  have hgood : Good π := by
    constructor
    · rw [contains_4231_iff]
      rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv12, hv20⟩
      have hn0 : ¬ (k ≤ i₀.val ∧ i₀.val < k + d) := by
        rintro ⟨hk0, _⟩
        exact lt_asymm hv12 (hdec i₁ i₂ (by have : i₀.val < i₁.val := h01; omega) h12)
      have hn1 : ¬ (k ≤ i₁.val ∧ i₁.val < k + d) := by
        rintro ⟨hk1, _⟩
        exact lt_asymm hv12 (hdec i₁ i₂ hk1 h12)
      have hn2 : ¬ (k ≤ i₂.val ∧ i₂.val < k + d) := by
        rintro ⟨hk2, hd2⟩
        have hge2 : k + q' ≤ (π i₂).val := by
          rw [insertBlock_mid hq' π' i₂ hk2 hd2]; omega
        have hge0 : k + q' ≤ (π i₀).val := le_trans hge2 (le_of_lt hv20)
        exact hn0 (hge_iff i₀ hge0)
      have hn3 : ¬ (k ≤ i₃.val ∧ i₃.val < k + d) := by
        rintro ⟨hk3, hd3⟩
        have hge3 : k + q' ≤ (π i₃).val := by
          rw [insertBlock_mid hq' π' i₃ hk3 hd3]; omega
        have hge1 : k + q' ≤ (π i₁).val := le_trans hge3 (le_of_lt hv31)
        exact hn1 (hge_iff i₁ hge1)
      apply hno4231
      rw [contains_4231_iff]
      refine ⟨unmap i₀ hn0, unmap i₁ hn1, unmap i₂ hn2, unmap i₃ hn3,
        hunmap_lt _ _ hn0 hn1 h01, hunmap_lt _ _ hn1 hn2 h12, hunmap_lt _ _ hn2 hn3 h23,
        ?_, ?_, ?_⟩
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₃ hn3, ← hunmap_val i₁ hn1]; exact hv31
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₁ hn1, ← hunmap_val i₂ hn2]; exact hv12
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₂ hn2, ← hunmap_val i₀ hn0]; exact hv20
    · rw [contains_42513_iff]
      rintro ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, hv31, hv14, hv40, hv02⟩
      have hn0 : ¬ (k ≤ i₀.val ∧ i₀.val < k + d) := by
        rintro ⟨hk0, _⟩
        exact lt_asymm (lt_trans (lt_trans hv14 hv40) hv02)
          (hdec i₁ i₂ (by have : i₀.val < i₁.val := h01; omega) h12)
      have hn1 : ¬ (k ≤ i₁.val ∧ i₁.val < k + d) := by
        rintro ⟨hk1, _⟩
        exact lt_asymm (lt_trans (lt_trans hv14 hv40) hv02) (hdec i₁ i₂ hk1 h12)
      have hn2 : ¬ (k ≤ i₂.val ∧ i₂.val < k + d) := by
        rintro ⟨hk2, _⟩
        exact lt_asymm (lt_trans hv31 hv14)
          (hdec i₃ i₄ (by have : i₂.val < i₃.val := h23; omega) h34)
      have hn3 : ¬ (k ≤ i₃.val ∧ i₃.val < k + d) := by
        rintro ⟨hk3, hd3⟩
        have hge3 : k + q' ≤ (π i₃).val := by
          rw [insertBlock_mid hq' π' i₃ hk3 hd3]; omega
        exact hn1 (hge_iff i₁ (le_trans hge3 (le_of_lt hv31)))
      have hn4 : ¬ (k ≤ i₄.val ∧ i₄.val < k + d) := by
        rintro ⟨hk4, hd4⟩
        have hge4 : k + q' ≤ (π i₄).val := by
          rw [insertBlock_mid hq' π' i₄ hk4 hd4]; omega
        exact hn0 (hge_iff i₀ (le_trans hge4 (le_of_lt hv40)))
      apply hno42513
      rw [contains_42513_iff]
      refine ⟨unmap i₀ hn0, unmap i₁ hn1, unmap i₂ hn2, unmap i₃ hn3, unmap i₄ hn4,
        hunmap_lt _ _ hn0 hn1 h01, hunmap_lt _ _ hn1 hn2 h12,
        hunmap_lt _ _ hn2 hn3 h23, hunmap_lt _ _ hn3 hn4 h34, ?_, ?_, ?_, ?_⟩
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₃ hn3, ← hunmap_val i₁ hn1]; exact hv31
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₁ hn1, ← hunmap_val i₄ hn4]; exact hv14
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₄ hn4, ← hunmap_val i₀ hn0]; exact hv40
      · show (π' _).val < (π' _).val; rw [← hunmap_val i₀ hn0, ← hunmap_val i₂ hn2]; exact hv02
  refine ⟨?_, hpi_k⟩
  rw [mem_H_set, mem_S_set_of_pos (by omega)]
  refine ⟨⟨hgood, ⟨⟨k, by omega⟩, by dsimp; omega, ?_⟩, ?_⟩, ?_⟩
  · simpa using hpi_k
  · intro i j hi hij
    exact hdec i j (by omega) hij
  · intro hq
    exact hdec ⟨k, by omega⟩ ⟨k + 1, hq⟩ (le_refl k) (by show k < k + 1; omega)

theorem hH_rec : ∀ k q, 1 ≤ k →
    H (k + 1) q = (∑ q' ∈ Finset.range (q + 1), S k q') + S k (q + 1) := by
  intro k q hk
  unfold H
  let A := (H_set (k + 1) q).filter fun π => π ⟨k, by omega⟩ = ⟨k + q, by omega⟩
  let B := (H_set (k + 1) q).filter fun π => π ⟨k, by omega⟩ ≠ ⟨k + q, by omega⟩
  have hpart : (H_set (k + 1) q).card = A.card + B.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro π hA hB
      simp only [A, B, Finset.mem_filter] at hA hB
      exact hB.2 hA.2
    rw [← Finset.card_union_of_disjoint hdisj]
    apply congrArg Finset.card
    ext π
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [hpart]
  have hB : B.card = S k (q + 1) := by
    unfold S
    have heq : k + 1 + q = k + (q + 1) := by omega
    let e : Fin (k + 1 + q) ≃ Fin (k + (q + 1)) := finCongr heq
    refine Finset.card_bij (fun π _ => e.permCongr π) ?_ ?_ ?_
    · intro π hπ
      simp only [B, Finset.mem_filter] at hπ
      have hdec := H_succ_dec hπ.1
      rw [mem_H_set, mem_S_set_of_pos (by omega)] at hπ
      rcases hπ with ⟨⟨⟨hgood, ⟨m, hm_lt, hpm⟩, _⟩, _⟩, hne⟩
      rw [mem_S_set_of_pos hk]
      refine ⟨(good_finCongr heq π).mpr hgood, ?_, ?_⟩
      · have hm_lt' : m.val < k := by
          by_contra hge
          have hmk : m = ⟨k, by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hmk] at hpm
          exact hne (by simpa using hpm)
        refine ⟨e m, hm_lt', ?_⟩
        ext
        show (π m).val = k + (q + 1) - 1
        have := congrArg Fin.val hpm
        dsimp at this
        omega
      · intro i j hi hij
        exact hdec (e.symm i) (e.symm j) hi hij
    · intro π₁ _ π₂ _ h
      exact e.permCongr.injective h
    · intro π' hπ'
      rw [mem_S_set_of_pos hk] at hπ'
      rcases hπ' with ⟨hgood, ⟨m, hm_lt, hpm⟩, hdec⟩
      refine ⟨e.symm.permCongr π', ?_, by ext x; simp⟩
      simp only [B, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_H_set, mem_S_set_of_pos (by omega)]
        refine ⟨⟨(good_finCongr heq.symm π').mpr hgood, ?_, ?_⟩, ?_⟩
        · refine ⟨e.symm m, by show m.val < k + 1; omega, ?_⟩
          ext
          show (π' m).val = k + 1 + q - 1
          have := congrArg Fin.val hpm
          dsimp at this
          omega
        · intro i j hi hij
          exact hdec (e i) (e j) (by show k ≤ i.val; omega) hij
        · intro hq
          exact hdec (e ⟨k, by omega⟩) (e ⟨k + 1, hq⟩) (le_refl k) (by show k < k + 1; omega)
      · intro hcontr
        have hval : (π' ⟨k, by omega⟩).val = k + q := by
          have := congrArg Fin.val hcontr
          simpa [e] using this
        have hpm' : (π' m).val = k + q := by
          have := congrArg Fin.val hpm
          dsimp at this
          omega
        have := π'.injective (Fin.ext (hval.trans hpm'.symm))
        have : k = m.val := congrArg Fin.val this
        omega
  have hA : A.card = ∑ q' ∈ Finset.range (q + 1), S k q' := by
    rw [← Fin.sum_univ_eq_sum_range (fun q' => S k q') (q + 1)]
    have hsig : (∑ q' : Fin (q + 1), S k q'.val) =
        ((Finset.univ : Finset (Fin (q + 1))).sigma fun q' => S_set k q'.val).card := by
      rw [Finset.card_sigma]
      rfl
    rw [hsig]
    symm
    refine Finset.card_bij
      (fun p _ => insertBlock k q p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      have hm := insertBlock_mem k q p.1.val hk (Nat.lt_succ_iff.mp p.1.isLt) p.2 hp
      simp only [A, Finset.mem_filter]
      exact hm
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases p₁ with ⟨⟨q₁, hq₁⟩, π₁⟩
      rcases p₂ with ⟨⟨q₂, hq₂⟩, π₂⟩
      dsimp only at hp₁ hp₂ heq
      have hq12 : q₁ = q₂ := by
        rw [mem_S_set_of_pos hk] at hp₁ hp₂
        rcases hp₁ with ⟨_, ⟨i₁, hi₁, hpi₁⟩, _⟩
        rcases hp₂ with ⟨_, ⟨i₂, hi₂, hpi₂⟩, _⟩
        have h1 : (insertBlock k q q₁ (by omega) π₁ ⟨i₁.val, by omega⟩).val =
            (insertBlock k q q₂ (by omega) π₂ ⟨i₁.val, by omega⟩).val :=
          congrArg (fun f => (f ⟨i₁.val, by omega⟩).val) heq
        rw [insertBlock_lt (by omega) π₁ _ hi₁, insertBlock_lt (by omega) π₂ _ hi₁] at h1
        have h1' : (π₁ i₁).val = (π₂ ⟨i₁.val, by omega⟩).val := by simpa using h1
        have hpi1_val : (π₁ i₁).val = k + q₁ - 1 := congrArg Fin.val hpi₁
        have hlt2 : (π₂ ⟨i₁.val, by omega⟩).val < k + q₂ := (π₂ ⟨i₁.val, by omega⟩).isLt
        have h2 : (insertBlock k q q₁ (by omega) π₁ ⟨i₂.val, by omega⟩).val =
            (insertBlock k q q₂ (by omega) π₂ ⟨i₂.val, by omega⟩).val :=
          congrArg (fun f => (f ⟨i₂.val, by omega⟩).val) heq
        rw [insertBlock_lt (by omega) π₁ _ hi₂, insertBlock_lt (by omega) π₂ _ hi₂] at h2
        have h2' : (π₁ ⟨i₂.val, by omega⟩).val = (π₂ i₂).val := by simpa using h2
        have hpi2_val : (π₂ i₂).val = k + q₂ - 1 := congrArg Fin.val hpi₂
        have hlt1 : (π₁ ⟨i₂.val, by omega⟩).val < k + q₁ := (π₁ ⟨i₂.val, by omega⟩).isLt
        omega
      subst hq12
      congr 1
      ext i
      by_cases hi : i.val < k
      · have hval := congrArg (fun f => (f ⟨i.val, by omega⟩).val) heq
        rw [insertBlock_lt (by omega) π₁ _ hi, insertBlock_lt (by omega) π₂ _ hi] at hval
        simpa using hval
      · set d := q - q₁ + 1
        have hi_lt : i.val < k + q₁ := i.isLt
        have hval := congrArg (fun f => (f ⟨i.val + d, by omega⟩).val) heq
        rw [insertBlock_ge (by omega) π₁ _ (by dsimp; omega),
            insertBlock_ge (by omega) π₂ _ (by dsimp; omega)] at hval
        have hidx : (⟨i.val + d - (q - q₁ + 1), by omega⟩ : Fin (k + q₁)) = i :=
          Fin.ext (by (try dsimp); omega)
        simpa [hidx] using hval
    · intro π hπ
      simp only [A, Finset.mem_filter] at hπ
      rcases hπ with ⟨hH, hpi_k⟩
      have hdec := H_succ_dec hH
      rw [mem_H_set, mem_S_set_of_pos (by omega)] at hH
      rcases hH with ⟨⟨⟨hno4231, hno42513⟩, _, _⟩, _⟩
      let prefIdx : Finset (Fin (k + 1 + q)) :=
        Finset.univ.filter fun i : Fin (k + 1 + q) => i.val < k
      let S_pref : Finset ℕ := prefIdx.image fun i => (π i).val
      have hne : S_pref.Nonempty := by
        refine ⟨(π ⟨0, by omega⟩).val, Finset.mem_image.mpr ⟨⟨0, by omega⟩, ?_, rfl⟩⟩
        simp [prefIdx]; omega
      set m' := S_pref.max' hne
      have hm'_mem : m' ∈ S_pref := Finset.max'_mem S_pref hne
      have hm'_le : ∀ i : Fin (k + 1 + q), i.val < k → (π i).val ≤ m' := by
        intro i hi
        exact Finset.le_max' S_pref (π i).val
          (Finset.mem_image.mpr ⟨i, by simp [prefIdx, hi], rfl⟩)
      have hm'_lt : m' < k + q := by
        rcases Finset.mem_image.mp hm'_mem with ⟨i, hi, hval⟩
        simp only [prefIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne' : π i ≠ π ⟨k, by omega⟩ := fun h => by
          have := π.injective h
          have : i.val = k := congrArg Fin.val this
          omega
        rw [hpi_k] at hne'
        have hlt := (π i).isLt
        have : (π i).val ≠ k + q := fun h => hne' (Fin.ext h)
        omega
      have hm'_ge : k ≤ m' + 1 := by
        have hcard_pref : prefIdx.card = k := by
          have : prefIdx = (Finset.univ : Finset (Fin k)).map
              ⟨fun x : Fin k => ⟨x.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
            ext x
            simp only [prefIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hcard_S : S_pref.card = k := by
          rw [Finset.card_image_of_injective]
          · exact hcard_pref
          · intro a b hab
            exact π.injective (Fin.ext hab)
        have hsub : S_pref ⊆ Finset.range (m' + 1) := by
          intro x hx
          rw [Finset.mem_range]
          have := Finset.le_max' S_pref x hx
          omega
        have := Finset.card_le_card hsub
        rw [hcard_S, Finset.card_range] at this
        exact this
      set q' := m' + 1 - k
      have hq' : q' ≤ q := by omega
      set d := q - q' + 1
      have hblock : ∀ t : ℕ, (ht : t < d) → (π ⟨k + t, by omega⟩).val = k + q - t := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          cases t with
          | zero =>
            have := congrArg Fin.val hpi_k
            simpa using this
          | succ t =>
            have hprev := ih t (by omega) (by omega)
            let idx := π.symm ⟨k + q - (t + 1), by omega⟩
            have hidx_val : (π idx).val = k + q - (t + 1) := by simp [idx]
            have hidx_ge_k : k ≤ idx.val := by
              by_contra hlt
              have := hm'_le idx (not_le.mp hlt)
              omega
            have hidx_ge : k + (t + 1) ≤ idx.val := by
              by_contra hlt
              have hlt' : idx.val < k + (t + 1) := not_le.mp hlt
              have hr : idx.val - k < t + 1 := by omega
              have hval_r := ih (idx.val - k) hr (by omega)
              have hidx_eq : idx = ⟨k + (idx.val - k), by omega⟩ := Fin.ext (by (try dsimp); omega)
              rw [← hidx_eq] at hval_r
              omega
            have hstep_lt : (π ⟨k + (t + 1), by omega⟩).val < (π ⟨k + t, by omega⟩).val :=
              hdec ⟨k + t, by omega⟩ ⟨k + (t + 1), by omega⟩ (by dsimp; omega)
                (by show k + t < k + (t + 1); omega)
            have hidx_le : idx.val ≤ k + (t + 1) := by
              by_contra hgt
              have hlt' : (⟨k + (t + 1), by omega⟩ : Fin (k + 1 + q)) < idx := by
                show k + (t + 1) < idx.val; omega
              have hdec_lt : (π idx).val < (π ⟨k + (t + 1), by omega⟩).val :=
                hdec ⟨k + (t + 1), by omega⟩ idx (by dsimp; omega) hlt'
              omega
            have heq_idx : (⟨k + (t + 1), by omega⟩ : Fin (k + 1 + q)) = idx :=
              Fin.ext (by (try dsimp); omega)
            rw [heq_idx, hidx_val]
      -- Construct π'
      have htail_lt : ∀ i : Fin (k + 1 + q), k + d ≤ i.val → (π i).val < k + q' := by
        intro i hi
        have hlast := hblock (d - 1) (by omega)
        have hlt : (π i).val < (π ⟨k + (d - 1), by omega⟩).val :=
          hdec ⟨k + (d - 1), by omega⟩ i (by dsimp; omega) (by show k + (d - 1) < i.val; omega)
        omega
      let g : Fin (k + q') → Fin (k + q') := fun i =>
        if hi : i.val < k then
          ⟨(π ⟨i.val, by omega⟩).val, by have := hm'_le ⟨i.val, by omega⟩ hi; omega⟩
        else
          ⟨(π ⟨i.val + d, by omega⟩).val, htail_lt ⟨i.val + d, by omega⟩ (by dsimp; omega)⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        dsimp only [g] at hab
        split_ifs at hab with ha hb hb'
        · have := π.injective (Fin.ext (Fin.mk.inj hab))
          exact Fin.ext (Fin.mk.inj this)
        · have := π.injective (Fin.ext (Fin.mk.inj hab))
          have := Fin.mk.inj this
          omega
        · have := π.injective (Fin.ext (Fin.mk.inj hab))
          have := Fin.mk.inj this
          omega
        · have := π.injective (Fin.ext (Fin.mk.inj hab))
          have := Fin.mk.inj this
          exact Fin.ext (by omega)
      let π' : Equiv.Perm (Fin (k + q')) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      let emb : Fin (k + q') → Fin (k + 1 + q) := fun i =>
        if i.val < k then ⟨i.val, by omega⟩ else ⟨i.val + d, by omega⟩
      have hemb_mono : StrictMono emb := by
        intro a b hab
        have hab' : a.val < b.val := hab
        show (emb a).val < (emb b).val
        dsimp only [emb]
        split_ifs <;> dsimp <;> omega
      have hemb_val : ∀ i : Fin (k + q'), (π' i).val = (π (emb i)).val := by
        intro i
        change (g i).val = _
        dsimp only [g, emb]
        split_ifs <;> rfl
      refine ⟨⟨⟨q', by omega⟩, π'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
        rw [mem_S_set_of_pos hk]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [contains_4231_iff]
          rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv12, hv20⟩
          apply hno4231
          rw [contains_4231_iff]
          refine ⟨emb i₀, emb i₁, emb i₂, emb i₃,
            hemb_mono h01, hemb_mono h12, hemb_mono h23, ?_, ?_, ?_⟩
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv31
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv12
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv20
        · rw [contains_42513_iff]
          rintro ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, hv31, hv14, hv40, hv02⟩
          apply hno42513
          rw [contains_42513_iff]
          refine ⟨emb i₀, emb i₁, emb i₂, emb i₃, emb i₄,
            hemb_mono h01, hemb_mono h12, hemb_mono h23, hemb_mono h34, ?_, ?_, ?_, ?_⟩
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv31
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv14
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv40
          · show (π _).val < (π _).val; rw [← hemb_val, ← hemb_val]; exact hv02
        · rcases Finset.mem_image.mp hm'_mem with ⟨i, hi, hval⟩
          simp only [prefIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i.val, by omega⟩, hi, ?_⟩
          ext
          rw [hemb_val]
          dsimp only [emb]
          rw [if_pos hi]
          have : (⟨i.val, by omega⟩ : Fin (k + 1 + q)) = i := Fin.ext rfl
          rw [this, hval]
          omega
        · intro i j hi hij
          show (π' j).val < (π' i).val
          rw [hemb_val, hemb_val]
          exact hdec (emb i) (emb j) (by dsimp only [emb]; split_ifs <;> dsimp <;> omega)
            (hemb_mono hij)
      · ext i
        by_cases h1 : i.val < k
        · rw [insertBlock_lt hq' π' i h1, hemb_val]
          dsimp only [emb]
          rw [if_pos h1]
        · by_cases h2 : i.val < k + d
          · rw [insertBlock_mid hq' π' i (not_lt.mp h1) h2]
            have := hblock (i.val - k) (by omega)
            have hidx : (⟨k + (i.val - k), by omega⟩ : Fin (k + 1 + q)) = i := Fin.ext (by (try dsimp); omega)
            rw [hidx] at this
            exact this.symm
          · rw [insertBlock_ge hq' π' i (not_lt.mp h2), hemb_val]
            dsimp only [emb]
            rw [if_neg (by omega)]
            have hidx : (⟨i.val - d + d, by omega⟩ : Fin (k + 1 + q)) = i := Fin.ext (by (try dsimp); omega)
            rw [hidx]
  rw [hA, hB]

/-! ### Section 6: `Av231` and Proof of `hL_rec` -/

noncomputable def Av231 (j : ℕ) : Finset (Equiv.Perm (Fin j)) :=
  Finset.univ.filter fun τ => ¬ Contains τ ![2, 3, 1]

private def join231Fun (j : ℕ) (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val))) :
    Fin (j + 1) → Fin (j + 1) :=
  fun i =>
    if h0 : i.val = 0 then r
    else if h1 : i.val ≤ r.val then ⟨(τ₁ ⟨i.val - 1, by omega⟩).val, by omega⟩
    else ⟨r.val + 1 + (τ₂ ⟨i.val - 1 - r.val, by omega⟩).val, by omega⟩

private lemma join231Fun_injective (j : ℕ) (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val))) :
    Function.Injective (join231Fun j r τ₁ τ₂) := by
  intro a b hab
  unfold join231Fun at hab
  split_ifs at hab
  · exact Fin.ext (by omega)
  · have hval := congrArg Fin.val hab; dsimp at hval; have := (τ₁ ⟨b.val - 1, by omega⟩).isLt; omega
  · have hval := congrArg Fin.val hab; dsimp at hval; omega
  · have hval := congrArg Fin.val hab; dsimp at hval; have := (τ₁ ⟨a.val - 1, by omega⟩).isLt; omega
  · have := τ₁.injective (Fin.ext (Fin.mk.inj hab))
    have := Fin.mk.inj this
    exact Fin.ext (by omega)
  · have hval := Fin.mk.inj hab; have := (τ₁ ⟨a.val - 1, by omega⟩).isLt; omega
  · have hval := congrArg Fin.val hab; dsimp at hval; omega
  · have hval := Fin.mk.inj hab; have := (τ₁ ⟨b.val - 1, by omega⟩).isLt; omega
  · have hval := Fin.mk.inj hab
    have hval' : (τ₂ ⟨a.val - 1 - r.val, by omega⟩).val =
        (τ₂ ⟨b.val - 1 - r.val, by omega⟩).val := by omega
    have := τ₂.injective (Fin.ext hval')
    have := Fin.mk.inj this
    exact Fin.ext (by omega)

private noncomputable def join231 (j : ℕ) (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val))) :
    Equiv.Perm (Fin (j + 1)) :=
  Equiv.ofBijective (join231Fun j r τ₁ τ₂)
    (Finite.injective_iff_bijective.mp (join231Fun_injective j r τ₁ τ₂))

private lemma join231_zero {j : ℕ} (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val)))
    (i : Fin (j + 1)) (h0 : i.val = 0) :
    (join231 j r τ₁ τ₂ i).val = r.val := by
  change (join231Fun j r τ₁ τ₂ i).val = r.val
  unfold join231Fun; rw [dif_pos h0]

private lemma join231_le {j : ℕ} (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val)))
    (i : Fin (j + 1)) (h0 : i.val ≠ 0) (h1 : i.val ≤ r.val) :
    (join231 j r τ₁ τ₂ i).val = (τ₁ ⟨i.val - 1, by omega⟩).val := by
  change (join231Fun j r τ₁ τ₂ i).val = _
  unfold join231Fun; rw [dif_neg h0, dif_pos h1]

private lemma join231_gt {j : ℕ} (r : Fin (j + 1))
    (τ₁ : Equiv.Perm (Fin r.val)) (τ₂ : Equiv.Perm (Fin (j - r.val)))
    (i : Fin (j + 1)) (h1 : r.val < i.val) :
    (join231 j r τ₁ τ₂ i).val = r.val + 1 + (τ₂ ⟨i.val - 1 - r.val, by omega⟩).val := by
  change (join231Fun j r τ₁ τ₂ i).val = _
  unfold join231Fun; rw [dif_neg (by omega), dif_neg (by omega)]

private lemma Av231_card (j : ℕ) : (Av231 j).card = catalan j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [catalan_zero]
      have huniv : Av231 0 = Finset.univ := by
        ext τ
        simp only [Av231, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [contains_231_iff]
        rintro ⟨i₀, _, _, _, _, _, _⟩
        exact Fin.elim0 i₀
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    | succ j =>
      rw [catalan_succ]
      have hsum : (∑ r : Fin (j + 1), catalan r.val * catalan (j - r.val)) =
          ((Finset.univ : Finset (Fin (j + 1))).sigma fun r =>
            Av231 r.val ×ˢ Av231 (j - r.val)).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_product, ih r.val (by omega), ih (j - r.val) (by omega)]
      rw [hsum]
      symm
      refine Finset.card_bij (fun p _ => join231 j p.1 p.2.1 p.2.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, Av231,
          Finset.mem_filter] at hp ⊢
        rcases p with ⟨r, τ₁, τ₂⟩
        dsimp only at hp ⊢
        rcases hp with ⟨h1, h2⟩
        rw [contains_231_iff]
        rintro ⟨i₀, i₁, i₂, h01, h12, hv20, hv01⟩
        have h01' : i₀.val < i₁.val := h01
        have h12' : i₁.val < i₂.val := h12
        have hv20' : (join231 j r τ₁ τ₂ i₂).val < (join231 j r τ₁ τ₂ i₀).val := hv20
        have hv01' : (join231 j r τ₁ τ₂ i₀).val < (join231 j r τ₁ τ₂ i₁).val := hv01
        by_cases h0 : i₀.val = 0
        · rw [join231_zero r τ₁ τ₂ i₀ h0] at hv20' hv01'
          have hi2_le : i₂.val ≤ r.val := by
            by_contra hgt
            rw [join231_gt r τ₁ τ₂ i₂ (not_le.mp hgt)] at hv20'
            omega
          rw [join231_le r τ₁ τ₂ i₁ (by omega) (by omega)] at hv01'
          have := (τ₁ ⟨i₁.val - 1, by omega⟩).isLt
          omega
        · by_cases hi0 : i₀.val ≤ r.val
          · rw [join231_le r τ₁ τ₂ i₀ h0 hi0] at hv20' hv01'
            have hi2_le : i₂.val ≤ r.val := by
              by_contra hgt
              rw [join231_gt r τ₁ τ₂ i₂ (not_le.mp hgt)] at hv20'
              have := (τ₁ ⟨i₀.val - 1, by omega⟩).isLt
              omega
            rw [join231_le r τ₁ τ₂ i₂ (by omega) hi2_le] at hv20'
            rw [join231_le r τ₁ τ₂ i₁ (by omega) (by omega)] at hv01'
            apply h1
            rw [contains_231_iff]
            exact ⟨⟨i₀.val - 1, by omega⟩, ⟨i₁.val - 1, by omega⟩, ⟨i₂.val - 1, by omega⟩,
              by show i₀.val - 1 < i₁.val - 1; omega,
              by show i₁.val - 1 < i₂.val - 1; omega, hv20', hv01'⟩
          · rw [join231_gt r τ₁ τ₂ i₀ (not_le.mp hi0),
                join231_gt r τ₁ τ₂ i₂ (by omega)] at hv20'
            rw [join231_gt r τ₁ τ₂ i₀ (not_le.mp hi0),
                join231_gt r τ₁ τ₂ i₁ (by omega)] at hv01'
            apply h2
            rw [contains_231_iff]
            refine ⟨⟨i₀.val - 1 - r.val, by omega⟩, ⟨i₁.val - 1 - r.val, by omega⟩,
              ⟨i₂.val - 1 - r.val, by omega⟩,
              by show i₀.val - 1 - r.val < i₁.val - 1 - r.val; omega,
              by show i₁.val - 1 - r.val < i₂.val - 1 - r.val; omega, ?_, ?_⟩
            · show (τ₂ _).val < (τ₂ _).val; omega
            · show (τ₂ _).val < (τ₂ _).val; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨r₁, τ₁, τ₂⟩
        rcases p₂ with ⟨r₂, τ₁', τ₂'⟩
        dsimp only at heq
        have hr : r₁ = r₂ := by
          apply Fin.ext
          have := congrArg (fun f => (f ⟨0, by omega⟩).val) heq
          rw [join231_zero r₁ τ₁ τ₂ _ rfl, join231_zero r₂ τ₁' τ₂' _ rfl] at this
          exact this
        subst hr
        congr 1
        ext1
        · ext x
          dsimp only
          have h := congrArg (fun f => (f ⟨x.val + 1, by omega⟩).val) heq
          rw [join231_le r₁ τ₁ τ₂ _ (by dsimp; omega) (by dsimp; omega),
              join231_le r₁ τ₁' τ₂' _ (by dsimp; omega) (by dsimp; omega)] at h
          dsimp only at h
          have hx : (⟨x.val + 1 - 1, by omega⟩ : Fin r₁.val) = x := Fin.ext (Nat.add_sub_cancel _ 1)
          rw [hx] at h
          exact h
        · ext x
          dsimp only
          have h := congrArg (fun f => (f ⟨x.val + 1 + r₁.val, by omega⟩).val) heq
          rw [join231_gt r₁ τ₁ τ₂ _ (by dsimp; omega),
              join231_gt r₁ τ₁' τ₂' _ (by dsimp; omega)] at h
          dsimp only at h
          have hx : (⟨x.val + 1 + r₁.val - 1 - r₁.val, by omega⟩ : Fin (j - r₁.val)) = x :=
            Fin.ext (by dsimp; omega)
          rw [hx] at h
          omega
      · intro τ hτ
        simp only [Av231, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        let r : Fin (j + 1) := τ ⟨0, by omega⟩
        let S_lt : Finset (Fin (j + 1)) :=
          Finset.univ.filter fun i => 1 ≤ i.val ∧ (τ i).val < r.val
        let S_idx : Finset (Fin (j + 1)) :=
          Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val ≤ r.val
        have hcard_lt : S_lt.card = r.val := by
          let emb_lt : Fin r.val ↪ Fin (j + 1) :=
            ⟨fun v => τ.symm ⟨v.val, by omega⟩,
              fun a b h => Fin.ext (Fin.mk.inj (τ.symm.injective h))⟩
          have : S_lt = (Finset.univ : Finset (Fin r.val)).map emb_lt := by
            ext i
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · rintro ⟨_, hlt⟩
              refine ⟨⟨(τ i).val, hlt⟩, ?_⟩
              show τ.symm ⟨(τ i).val, by omega⟩ = i
              simp
            · rintro ⟨v, rfl⟩
              show 1 ≤ (τ.symm ⟨v.val, by omega⟩).val ∧ (τ (τ.symm ⟨v.val, by omega⟩)).val < r.val
              refine ⟨?_, by simp [v.isLt]⟩
              by_contra h0
              have hi0 : τ.symm ⟨v.val, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              have := congrArg τ hi0
              simp only [Equiv.apply_symm_apply] at this
              have : v.val = r.val := congrArg Fin.val this
              omega
          rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hcard_idx : S_idx.card = r.val := by
          let emb_idx : Fin r.val ↪ Fin (j + 1) :=
            ⟨fun v => ⟨v.val + 1, by omega⟩,
              fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
          have : S_idx = (Finset.univ : Finset (Fin r.val)).map emb_idx := by
            ext i
            simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by show i.val - 1 + 1 = i.val; omega)⟩
            · rintro ⟨v, rfl⟩
              show 1 ≤ v.val + 1 ∧ v.val + 1 ≤ r.val
              omega
          rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hsub : S_idx ⊆ S_lt := by
          intro i hi
          simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hi.1, ?_⟩
          by_contra hge
          have hne : τ i ≠ r := fun h => by
            have := τ.injective h
            have : i.val = 0 := congrArg Fin.val this
            omega
          have hgt : r < τ i := lt_of_le_of_ne (not_lt.mp hge) hne.symm
          have hS_lt_sub : S_lt ⊆ Finset.univ.filter (fun a : Fin (j + 1) => 1 ≤ a.val ∧ a.val < i.val) := by
            intro a ha
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            refine ⟨ha.1, ?_⟩
            by_contra hge'
            have hne' : a ≠ i := fun h => by subst h; exact not_lt.mpr (le_of_lt hgt) ha.2
            have hia : i < a := lt_of_le_of_ne (not_lt.mp hge') hne'.symm
            apply hτ
            rw [contains_231_iff]
            exact ⟨⟨0, by omega⟩, i, a, by show 0 < i.val; omega, hia, ha.2, hgt⟩
          have hcard_bound : (Finset.univ.filter (fun a : Fin (j + 1) => 1 ≤ a.val ∧ a.val < i.val)).card = i.val - 1 := by
            let emb_b : Fin (i.val - 1) ↪ Fin (j + 1) :=
              ⟨fun v => ⟨v.val + 1, by omega⟩,
                fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
            have : Finset.univ.filter (fun a : Fin (j + 1) => 1 ≤ a.val ∧ a.val < i.val) =
                (Finset.univ : Finset (Fin (i.val - 1))).map emb_b := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · rintro ⟨h1, h2⟩
                exact ⟨⟨a.val - 1, by omega⟩, Fin.ext (by show a.val - 1 + 1 = a.val; omega)⟩
              · rintro ⟨v, rfl⟩
                show 1 ≤ v.val + 1 ∧ v.val + 1 < i.val
                omega
            rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_card hS_lt_sub
          rw [hcard_lt, hcard_bound] at this
          omega
        have hS_eq : S_idx = S_lt :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt, hcard_idx])
        have hlt_iff : ∀ i : Fin (j + 1), 1 ≤ i.val → (i.val ≤ r.val ↔ (τ i).val < r.val) := by
          intro i hi
          have : i ∈ S_idx ↔ i ∈ S_lt := by rw [hS_eq]
          simpa [S_idx, S_lt, hi] using this
        let g₁ : Fin r.val → Fin r.val := fun x =>
          ⟨(τ ⟨x.val + 1, by omega⟩).val, (hlt_iff ⟨x.val + 1, by omega⟩ (by dsimp; omega)).mp (by dsimp; omega)⟩
        have hg₁_inj : Function.Injective g₁ := fun a b hab => by
          have := τ.injective (Fin.ext (Fin.mk.inj hab))
          exact Fin.ext (by have := Fin.mk.inj this; omega)
        let τ₁ : Equiv.Perm (Fin r.val) :=
          Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj)
        let g₂ : Fin (j - r.val) → Fin (j - r.val) := fun x =>
          have hgt : r.val < (τ ⟨x.val + 1 + r.val, by omega⟩).val := by
            have hnotlt : ¬ (τ ⟨x.val + 1 + r.val, by omega⟩).val < r.val := by
              intro hlt
              have := (hlt_iff ⟨x.val + 1 + r.val, by omega⟩ (by dsimp; omega)).mpr hlt
              dsimp at this; omega
            have hne : τ ⟨x.val + 1 + r.val, by omega⟩ ≠ r := fun h => by
              have := τ.injective h
              have : x.val + 1 + r.val = 0 := congrArg Fin.val this
              omega
            have hne' : (τ ⟨x.val + 1 + r.val, by omega⟩).val ≠ r.val := fun h => hne (Fin.ext h)
            omega
          ⟨(τ ⟨x.val + 1 + r.val, by omega⟩).val - (r.val + 1), by omega⟩
        have hg₂_inj : Function.Injective g₂ := fun a b hab => by
          have hgt_a : r.val < (τ ⟨a.val + 1 + r.val, by omega⟩).val := by
            have hnotlt : ¬ (τ ⟨a.val + 1 + r.val, by omega⟩).val < r.val := fun hlt => by
              have := (hlt_iff ⟨a.val + 1 + r.val, by omega⟩ (by dsimp; omega)).mpr hlt; dsimp at this; omega
            have hne : (τ ⟨a.val + 1 + r.val, by omega⟩).val ≠ r.val := fun h => by
              have := τ.injective (Fin.ext h); have : a.val + 1 + r.val = 0 := congrArg Fin.val this; omega
            omega
          have hgt_b : r.val < (τ ⟨b.val + 1 + r.val, by omega⟩).val := by
            have hnotlt : ¬ (τ ⟨b.val + 1 + r.val, by omega⟩).val < r.val := fun hlt => by
              have := (hlt_iff ⟨b.val + 1 + r.val, by omega⟩ (by dsimp; omega)).mpr hlt; dsimp at this; omega
            have hne : (τ ⟨b.val + 1 + r.val, by omega⟩).val ≠ r.val := fun h => by
              have := τ.injective (Fin.ext h); have : b.val + 1 + r.val = 0 := congrArg Fin.val this; omega
            omega
          have hval := Fin.mk.inj hab
          have heq_τ : (τ ⟨a.val + 1 + r.val, by omega⟩).val =
              (τ ⟨b.val + 1 + r.val, by omega⟩).val := by omega
          have := τ.injective (Fin.ext heq_τ)
          exact Fin.ext (by have := Fin.mk.inj this; omega)
        let τ₂ : Equiv.Perm (Fin (j - r.val)) :=
          Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj)
        refine ⟨⟨r, τ₁, τ₂⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, Av231,
            Finset.mem_filter]
          constructor
          · rw [contains_231_iff]
            rintro ⟨i₀, i₁, i₂, h01, h12, hv20, hv01⟩
            apply hτ
            rw [contains_231_iff]
            exact ⟨⟨i₀.val + 1, by omega⟩, ⟨i₁.val + 1, by omega⟩, ⟨i₂.val + 1, by omega⟩,
              by show i₀.val + 1 < i₁.val + 1; exact Nat.add_lt_add_right h01 1,
              by show i₁.val + 1 < i₂.val + 1; exact Nat.add_lt_add_right h12 1,
              hv20, hv01⟩
          · rw [contains_231_iff]
            rintro ⟨i₀, i₁, i₂, h01, h12, hv20, hv01⟩
            apply hτ
            rw [contains_231_iff]
            have h20 : (τ ⟨i₂.val + 1 + r.val, by omega⟩).val - (r.val + 1) <
                (τ ⟨i₀.val + 1 + r.val, by omega⟩).val - (r.val + 1) := hv20
            have h01' : (τ ⟨i₀.val + 1 + r.val, by omega⟩).val - (r.val + 1) <
                (τ ⟨i₁.val + 1 + r.val, by omega⟩).val - (r.val + 1) := hv01
            refine ⟨⟨i₀.val + 1 + r.val, by omega⟩, ⟨i₁.val + 1 + r.val, by omega⟩,
              ⟨i₂.val + 1 + r.val, by omega⟩,
              by show i₀.val + 1 + r.val < i₁.val + 1 + r.val; have : i₀.val < i₁.val := h01; omega,
              by show i₁.val + 1 + r.val < i₂.val + 1 + r.val; have : i₁.val < i₂.val := h12; omega,
              by show (τ _).val < (τ _).val; omega,
              by show (τ _).val < (τ _).val; omega⟩
        · ext i
          change (join231Fun j r τ₁ τ₂ i).val = (τ i).val
          unfold join231Fun
          split_ifs with h0 h1
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
            rw [hi0]
          · change (g₁ ⟨i.val - 1, by omega⟩).val = (τ i).val
            dsimp only [g₁]
            have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin (j + 1)) = i := Fin.ext (by (try dsimp); omega)
            rw [hi_eq]
          · change r.val + 1 + (g₂ ⟨i.val - 1 - r.val, by omega⟩).val = (τ i).val
            dsimp only [g₂]
            have hi_eq : (⟨i.val - 1 - r.val + 1 + r.val, by omega⟩ : Fin (j + 1)) = i :=
              Fin.ext (by (try dsimp); omega)
            rw [hi_eq]
            have hnotlt : ¬ (τ i).val < r.val := fun hlt => by
              have := (hlt_iff i (by omega)).mpr hlt; omega
            have hne : (τ i).val ≠ r.val := fun h => by
              have := τ.injective (Fin.ext h); have : i.val = 0 := congrArg Fin.val this; omega
            omega

private lemma L_last_lt_minQ {k q : ℕ} (hq : 1 ≤ q)
    {π : Equiv.Perm (Fin (k + 1 + q))} (hπ : π ∈ L_set (k + 1) q) :
    π ⟨k, by omega⟩ < π ⟨k + q, by omega⟩ := by
  rw [mem_L_set, mem_S_set_of_pos (by omega)] at hπ
  rcases hπ with ⟨⟨⟨hno4231, _⟩, ⟨m, hm_lt, hpm⟩, hdec⟩, ⟨_, hlt_k1⟩⟩
  have hlt_k1' : π ⟨k, by omega⟩ < π ⟨k + 1, by omega⟩ := by simpa using hlt_k1
  by_cases hq1 : q = 1
  · subst hq1; exact hlt_k1'
  · by_contra hge
    have hne : π ⟨k + q, by omega⟩ ≠ π ⟨k, by omega⟩ := fun h => by
      have := π.injective h
      have : k + q = k := congrArg Fin.val this
      omega
    have hlt_qk : π ⟨k + q, by omega⟩ < π ⟨k, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp hge) hne
    have hmk : m.val < k := by
      by_contra hmk_ge
      have hmeq : m = ⟨k, by omega⟩ := Fin.ext (by (try dsimp); omega)
      rw [hmeq] at hpm
      have h1 : (π ⟨k, by omega⟩).val < (π ⟨k + 1, by omega⟩).val := hlt_k1'
      have h2 : (π ⟨k, by omega⟩).val = k + q := by
        have := congrArg Fin.val hpm; dsimp at this; omega
      have h3 := (π ⟨k + 1, by omega⟩).isLt
      omega
    have hlt_1m : π ⟨k + 1, by omega⟩ < π m := by
      have hpm_val : (π m).val = k + q := by
        have := congrArg Fin.val hpm; dsimp at this; omega
      have hne' : π ⟨k + 1, by omega⟩ ≠ π m := fun h => by
        have := π.injective h
        have : k + 1 = m.val := congrArg Fin.val this
        omega
      have hne_val : (π ⟨k + 1, by omega⟩).val ≠ k + q := fun h =>
        hne' (Fin.ext (by omega))
      have hlt' := (π ⟨k + 1, by omega⟩).isLt
      show (π ⟨k + 1, by omega⟩).val < (π m).val
      omega
    apply hno4231
    rw [contains_4231_iff]
    exact ⟨m, ⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + q, by omega⟩,
      by show m.val < k; omega,
      by show k < k + 1; omega,
      by show k + 1 < k + q; omega,
      hlt_qk, hlt_k1', hlt_1m⟩

private def permIdx (k q j : ℕ) (hj : j < k) (τ : Equiv.Perm (Fin j)) :
    Equiv.Perm (Fin (k + 1 + q)) where
  toFun i :=
    if h1 : i.val < k - j then i
    else if h2 : i.val = k - j then ⟨k - j + q, by omega⟩
    else if h3 : i.val ≤ k then ⟨k + q - (τ ⟨i.val - (k - j + 1), by omega⟩).val, by omega⟩
    else ⟨i.val - (j + 1), by omega⟩
  invFun x :=
    if h1 : x.val < k - j then x
    else if h2 : x.val < k - j + q then ⟨x.val + (j + 1), by omega⟩
    else if h3 : x.val = k - j + q then ⟨k - j, by omega⟩
    else ⟨k - j + 1 + (τ.symm ⟨k + q - x.val, by omega⟩).val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h1 : i.val < k - j
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : i.val = k - j
      · rw [dif_pos h2, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos rfl]
        exact Fin.ext (by dsimp; omega)
      · rw [dif_neg h2]
        by_cases h3 : i.val ≤ k
        · rw [dif_pos h3]
          have ht := (τ ⟨i.val - (k - j + 1), by omega⟩).isLt
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          have harg : (⟨k + q - (k + q - (τ ⟨i.val - (k - j + 1), by omega⟩).val), by omega⟩ : Fin j) =
              τ ⟨i.val - (k - j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          apply Fin.ext
          show k - j + 1 + (τ.symm ⟨k + q - (k + q - (τ ⟨i.val - (k - j + 1), by omega⟩).val), by omega⟩).val = i.val
          rw [harg, Equiv.symm_apply_apply]
          dsimp only
          omega
        · rw [dif_neg h3, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega)
  right_inv x := by
    dsimp only
    by_cases h1 : x.val < k - j
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : x.val < k - j + q
      · rw [dif_pos h2, dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega)
      · rw [dif_neg h2]
        by_cases h3 : x.val = k - j + q
        · rw [dif_pos h3, dif_neg (by dsimp; omega), dif_pos rfl]
          exact Fin.ext (by dsimp; omega)
        · rw [dif_neg h3]
          have hs := (τ.symm ⟨k + q - x.val, by omega⟩).isLt
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
          have harg : (⟨k - j + 1 + (τ.symm ⟨k + q - x.val, by omega⟩).val - (k - j + 1), by omega⟩ : Fin j) =
              τ.symm ⟨k + q - x.val, by omega⟩ := Fin.ext (by dsimp; omega)
          apply Fin.ext
          show k + q - (τ ⟨k - j + 1 + (τ.symm ⟨k + q - x.val, by omega⟩).val - (k - j + 1), by omega⟩).val = x.val
          rw [harg, Equiv.apply_symm_apply]
          dsimp only
          omega

private lemma permIdx_lt {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi : i.val < k - j) :
    permIdx k q j hj τ i = i := by
  change (if h1 : i.val < k - j then i else _) = i
  rw [dif_pos hi]

private lemma permIdx_eq {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi : i.val = k - j) :
    permIdx k q j hj τ i = ⟨k - j + q, by omega⟩ := by
  change (if h1 : i.val < k - j then i else if h2 : i.val = k - j then ⟨k - j + q, by omega⟩ else _) = _
  rw [dif_neg (by omega), dif_pos hi]

private lemma permIdx_U {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi1 : k - j < i.val) (hi2 : i.val ≤ k) :
    permIdx k q j hj τ i = ⟨k + q - (τ ⟨i.val - (k - j + 1), by omega⟩).val, by omega⟩ := by
  change (if h1 : i.val < k - j then i else if h2 : i.val = k - j then _ else if h3 : i.val ≤ k then _ else _) = _
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi2]

private lemma permIdx_Q {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi : k < i.val) :
    permIdx k q j hj τ i = ⟨i.val - (j + 1), by omega⟩ := by
  change (if h1 : i.val < k - j then i else if h2 : i.val = k - j then _ else if h3 : i.val ≤ k then _ else _) = _
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

private lemma permIdx_ge_bound {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi : k - j ≤ i.val) :
    k - j ≤ (permIdx k q j hj τ i).val := by
  by_cases h2 : i.val = k - j
  · rw [permIdx_eq hj τ i h2]; dsimp; omega
  · by_cases h3 : i.val ≤ k
    · rw [permIdx_U hj τ i (by omega) h3]
      have := (τ ⟨i.val - (k - j + 1), by omega⟩).isLt
      dsimp; omega
    · rw [permIdx_Q hj τ i (by omega)]; dsimp; omega

private lemma permIdx_BU_ge {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (i : Fin (k + 1 + q)) (hi1 : k - j ≤ i.val) (hi2 : i.val ≤ k) :
    k - j + q ≤ (permIdx k q j hj τ i).val := by
  by_cases h2 : i.val = k - j
  · rw [permIdx_eq hj τ i h2]
  · rw [permIdx_U hj τ i (by omega) hi2]
    have := (τ ⟨i.val - (k - j + 1), by omega⟩).isLt
    dsimp; omega

private lemma permIdx_symm_lt {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (x : Fin (k + 1 + q)) (hx : x.val < k - j) :
    (permIdx k q j hj τ).symm x = x := by
  change (if h1 : x.val < k - j then x else _) = x
  rw [dif_pos hx]

private lemma permIdx_symm_Q {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (x : Fin (k + 1 + q)) (hx1 : k - j ≤ x.val) (hx2 : x.val < k - j + q) :
    (permIdx k q j hj τ).symm x = ⟨x.val + (j + 1), by omega⟩ := by
  change (if h1 : x.val < k - j then x else if h2 : x.val < k - j + q then _ else _) = _
  rw [dif_neg (by omega), dif_pos hx2]

private lemma permIdx_symm_B {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (x : Fin (k + 1 + q)) (hx : x.val = k - j + q) :
    (permIdx k q j hj τ).symm x = ⟨k - j, by omega⟩ := by
  change (if h1 : x.val < k - j then x else if h2 : x.val < k - j + q then _ else if h3 : x.val = k - j + q then _ else _) = _
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos hx]

private lemma permIdx_symm_L {k q j : ℕ} (hj : j < k) (τ : Equiv.Perm (Fin j))
    (x : Fin (k + 1 + q)) (hx : k - j + q < x.val) :
    (permIdx k q j hj τ).symm x = ⟨k - j + 1 + (τ.symm ⟨k + q - x.val, by omega⟩).val, by omega⟩ := by
  change (if h1 : x.val < k - j then x else if h2 : x.val < k - j + q then _ else if h3 : x.val = k - j + q then _ else _) = _
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

private def phiL (k q : ℕ) (j : Fin k)
    (π' : Equiv.Perm (Fin ((k - j.val) + (q + 1 + j.val))))
    (τ : Equiv.Perm (Fin j.val)) : Equiv.Perm (Fin (k + 1 + q)) :=
  (permIdx k q j.val j.isLt τ).trans
    ((finCongr (by omega : (k - j.val) + (q + 1 + j.val) = k + 1 + q)).permCongr π')

private lemma phiL_mem {k q : ℕ} (hq : 1 ≤ q) (j : Fin k)
    (π' : Equiv.Perm (Fin ((k - j.val) + (q + 1 + j.val))))
    (τ : Equiv.Perm (Fin j.val))
    (hπ' : π' ∈ S_set (k - j.val) (q + 1 + j.val))
    (hτ : τ ∈ Av231 j.val) :
    phiL k q j π' τ ∈ L_set (k + 1) q := by
  have hj : j.val < k := j.isLt
  have heq : (k - j.val) + (q + 1 + j.val) = k + 1 + q := by omega
  set π'c : Equiv.Perm (Fin (k + 1 + q)) := (finCongr heq).permCongr π'
  set σ : Equiv.Perm (Fin (k + 1 + q)) := permIdx k q j.val hj τ
  set π : Equiv.Perm (Fin (k + 1 + q)) := phiL k q j π' τ
  have hpi_eq : ∀ i, π i = π'c (σ i) := fun _ => rfl
  rw [mem_S_set_of_pos (by omega)] at hπ'
  rcases hπ' with ⟨hgood', ⟨m, hm_lt, hpm⟩, hdec'⟩
  have hgood_c : Good π'c := (good_finCongr heq π').mpr hgood'
  rcases hgood_c with ⟨hno4231, hno42513⟩
  have hdec_c : ∀ a b : Fin (k + 1 + q), k - j.val ≤ a.val → a < b → π'c b < π'c a := by
    intro a b ha hab
    exact hdec' ((finCongr heq).symm a) ((finCongr heq).symm b) ha hab
  have hdec_c_rev : ∀ a b : Fin (k + 1 + q), k - j.val ≤ a.val → k - j.val ≤ b.val →
      π'c b < π'c a → a < b := by
    intro a b ha hb hlt
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hba
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hdec_c b a hb hba)
  simp only [Av231, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  have hQ_dec : ∀ a b : Fin (k + 1 + q), k < a.val → a < b → π b < π a := by
    intro a b ha hab
    rw [hpi_eq, hpi_eq, permIdx_Q hj τ a ha, permIdx_Q hj τ b (by have : a.val < b.val := hab; omega)]
    exact hdec_c _ _ (by dsimp; omega) (by show a.val - (j.val + 1) < b.val - (j.val + 1); have : a.val < b.val := hab; omega)
  have hσ_ge : ∀ a : Fin (k + 1 + q), k - j.val ≤ a.val → k - j.val ≤ (σ a).val :=
    permIdx_ge_bound hj τ
  have hσ_BU : ∀ a : Fin (k + 1 + q), k - j.val ≤ a.val → a.val ≤ k → k - j.val + q ≤ (σ a).val :=
    permIdx_BU_ge hj τ
  have hBU_lt_Q : ∀ a b : Fin (k + 1 + q), k - j.val ≤ a.val → a.val ≤ k → k < b.val →
      π a < π b := by
    intro a b ha1 ha2 hb
    rw [hpi_eq, hpi_eq]
    have hσa := hσ_BU a ha1 ha2
    have hσb : (σ b).val = b.val - (j.val + 1) := congrArg Fin.val (permIdx_Q hj τ b hb)
    exact hdec_c (σ b) (σ a) (by omega) (by show (σ b).val < (σ a).val; omega)
  have hU_lt_B : ∀ a : Fin (k + 1 + q), k - j.val < a.val → a.val ≤ k →
      π a < π ⟨k - j.val, by omega⟩ := by
    intro a ha1 ha2
    rw [hpi_eq, hpi_eq, permIdx_U hj τ a ha1 ha2, permIdx_eq hj τ ⟨k - j.val, by omega⟩ rfl]
    have ht := (τ ⟨a.val - (k - j.val + 1), by omega⟩).isLt
    exact hdec_c _ _ (by dsimp; omega) (by show k - j.val + q < k + q - _; omega)
  have hU_no231 : ∀ a b c : Fin (k + 1 + q),
      k - j.val < a.val → a < b → b < c → c.val ≤ k → ¬ (π c < π a ∧ π a < π b) := by
    intro a b c ha hab hbc hc ⟨hca, hab_v⟩
    apply hτ
    rw [contains_231_iff]
    have ha2 : a.val ≤ k := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
    have hb1 : k - j.val < b.val := by have : a.val < b.val := hab; omega
    have hb2 : b.val ≤ k := by have : b.val < c.val := hbc; omega
    have hc1 : k - j.val < c.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
    have hσa := permIdx_U hj τ a ha ha2
    have hσb := permIdx_U hj τ b hb1 hb2
    have hσc := permIdx_U hj τ c hc1 hc
    have h_lt1 : σ a < σ c := hdec_c_rev (σ a) (σ c) (permIdx_ge_bound hj τ a (by omega))
      (permIdx_ge_bound hj τ c (by omega)) hca
    have h_lt2 : σ b < σ a := hdec_c_rev (σ b) (σ a) (permIdx_ge_bound hj τ b (by omega))
      (permIdx_ge_bound hj τ a (by omega)) hab_v
    rw [hσa, hσc] at h_lt1
    rw [hσb, hσa] at h_lt2
    have h1 : k + q - (τ ⟨a.val - (k - j.val + 1), by omega⟩).val <
        k + q - (τ ⟨c.val - (k - j.val + 1), by omega⟩).val := h_lt1
    have h2 : k + q - (τ ⟨b.val - (k - j.val + 1), by omega⟩).val <
        k + q - (τ ⟨a.val - (k - j.val + 1), by omega⟩).val := h_lt2
    have ha_lt := (τ ⟨a.val - (k - j.val + 1), by omega⟩).isLt
    have hb_lt := (τ ⟨b.val - (k - j.val + 1), by omega⟩).isLt
    have hc_lt := (τ ⟨c.val - (k - j.val + 1), by omega⟩).isLt
    exact ⟨⟨a.val - (k - j.val + 1), by omega⟩, ⟨b.val - (k - j.val + 1), by omega⟩,
      ⟨c.val - (k - j.val + 1), by omega⟩,
      by show a.val - (k - j.val + 1) < b.val - (k - j.val + 1); have : a.val < b.val := hab; omega,
      by show b.val - (k - j.val + 1) < c.val - (k - j.val + 1); have : b.val < c.val := hbc; omega,
      by show (τ _).val < (τ _).val; omega,
      by show (τ _).val < (τ _).val; omega⟩
  -- Prove Good π
  have hgood_pi : Good π := by
    constructor
    · -- No 4231
      rw [contains_4231_iff]
      rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv12, hv20⟩
      have h01' : i₀.val < i₁.val := h01
      have h12' : i₁.val < i₂.val := h12
      have h23' : i₂.val < i₃.val := h23
      have hi1_le : i₁.val ≤ k := by
        by_contra hgt
        exact lt_asymm hv12 (hQ_dec i₁ i₂ (not_le.mp hgt) h12)
      by_cases hi2_Q : k < i₂.val
      · have hi3_Q : k < i₃.val := by omega
        have hi1_W : i₁.val < k - j.val := by
          by_contra hge
          exact lt_asymm hv31 (hBU_lt_Q i₁ i₃ (not_lt.mp hge) hi1_le hi3_Q)
        have hi0_W : i₀.val < k - j.val := by omega
        apply hno4231
        rw [contains_4231_iff]
        refine ⟨σ i₀, σ i₁, σ i₂, σ i₃, ?_, ?_, ?_, hv31, hv12, hv20⟩
        · rw [permIdx_lt hj τ i₀ hi0_W, permIdx_lt hj τ i₁ hi1_W]; exact h01
        · rw [permIdx_lt hj τ i₁ hi1_W, permIdx_Q hj τ i₂ hi2_Q]; show i₁.val < i₂.val - (j.val + 1); omega
        · rw [permIdx_Q hj τ i₂ hi2_Q, permIdx_Q hj τ i₃ hi3_Q]; show i₂.val - (j.val + 1) < i₃.val - (j.val + 1); omega
      · push Not at hi2_Q
        by_cases hi3_Q : k < i₃.val
        · have hi2_W : i₂.val < k - j.val := by
            by_contra hge
            exact lt_asymm (lt_trans hv31 hv12) (hBU_lt_Q i₂ i₃ (not_lt.mp hge) hi2_Q hi3_Q)
          have hi1_W : i₁.val < k - j.val := by omega
          have hi0_W : i₀.val < k - j.val := by omega
          apply hno4231
          rw [contains_4231_iff]
          refine ⟨σ i₀, σ i₁, σ i₂, σ i₃, ?_, ?_, ?_, hv31, hv12, hv20⟩
          · rw [permIdx_lt hj τ i₀ hi0_W, permIdx_lt hj τ i₁ hi1_W]; exact h01
          · rw [permIdx_lt hj τ i₁ hi1_W, permIdx_lt hj τ i₂ hi2_W]; exact h12
          · rw [permIdx_lt hj τ i₂ hi2_W, permIdx_Q hj τ i₃ hi3_Q]; show i₂.val < i₃.val - (j.val + 1); omega
        · push Not at hi3_Q
          by_cases hi1_W : i₁.val < k - j.val
          · have hi0_W : i₀.val < k - j.val := by omega
            apply hno4231
            rw [contains_4231_iff]
            refine ⟨σ i₀, σ i₁, σ i₂, σ i₃, ?_, ?_, ?_, hv31, hv12, hv20⟩
            · rw [permIdx_lt hj τ i₀ hi0_W, permIdx_lt hj τ i₁ hi1_W]; exact h01
            · by_cases hi2_W : i₂.val < k - j.val
              · rw [permIdx_lt hj τ i₁ hi1_W, permIdx_lt hj τ i₂ hi2_W]; exact h12
              · rw [permIdx_lt hj τ i₁ hi1_W]
                have := hσ_ge i₂ (not_lt.mp hi2_W)
                show i₁.val < (σ i₂).val; omega
            · by_cases hi2_W : i₂.val < k - j.val
              · by_cases hi3_W : i₃.val < k - j.val
                · rw [permIdx_lt hj τ i₂ hi2_W, permIdx_lt hj τ i₃ hi3_W]; exact h23
                · rw [permIdx_lt hj τ i₂ hi2_W]
                  have := hσ_ge i₃ (not_lt.mp hi3_W)
                  show i₂.val < (σ i₃).val; omega
              · exact hdec_c_rev (σ i₂) (σ i₃)
                  (hσ_ge i₂ (not_lt.mp hi2_W))
                  (hσ_ge i₃ (by omega))
                  (lt_trans hv31 hv12)
          · push Not at hi1_W
            by_cases hi1_B : i₁.val = k - j.val
            · have hlt := hU_lt_B i₂ (by omega) hi2_Q
              have hi1_eq : i₁ = ⟨k - j.val, by omega⟩ := Fin.ext hi1_B
              rw [hi1_eq] at hv12
              exact lt_asymm hv12 hlt
            · exact hU_no231 i₁ i₂ i₃ (by omega) h12 h23 hi3_Q ⟨hv31, hv12⟩
    · -- No 42513
      rw [contains_42513_iff]
      rintro ⟨i₀, i₁, i₂, i₃, i₄, h01, h12, h23, h34, hv31, hv14, hv40, hv02⟩
      have h01' : i₀.val < i₁.val := h01
      have h12' : i₁.val < i₂.val := h12
      have h23' : i₂.val < i₃.val := h23
      have h34' : i₃.val < i₄.val := h34
      have hi3_le : i₃.val ≤ k := by
        by_contra hgt
        exact lt_asymm (lt_trans hv31 hv14) (hQ_dec i₃ i₄ (not_le.mp hgt) h34)
      have hi2_le : i₂.val ≤ k := by omega
      have hi1_le : i₁.val ≤ k := by omega
      have hi1_W : i₁.val < k - j.val := by
        by_contra hge
        push Not at hge
        by_cases hi1_B : i₁.val = k - j.val
        · have hlt := hU_lt_B i₂ (by omega) hi2_le
          have hi1_eq : i₁ = ⟨k - j.val, by omega⟩ := Fin.ext hi1_B
          rw [hi1_eq] at hv14
          exact lt_asymm (lt_trans (lt_trans hv14 hv40) hv02) hlt
        · exact hU_no231 i₁ i₂ i₃ (by omega) h12 h23 hi3_le
            ⟨hv31, lt_trans (lt_trans hv14 hv40) hv02⟩
      have hi0_W : i₀.val < k - j.val := by omega
      by_cases hi3_W : i₃.val < k - j.val
      · have hi2_W : i₂.val < k - j.val := by omega
        apply hno42513
        rw [contains_42513_iff]
        refine ⟨σ i₀, σ i₁, σ i₂, σ i₃, σ i₄, ?_, ?_, ?_, ?_, hv31, hv14, hv40, hv02⟩
        · rw [permIdx_lt hj τ i₀ hi0_W, permIdx_lt hj τ i₁ hi1_W]; exact h01
        · rw [permIdx_lt hj τ i₁ hi1_W, permIdx_lt hj τ i₂ hi2_W]; exact h12
        · rw [permIdx_lt hj τ i₂ hi2_W, permIdx_lt hj τ i₃ hi3_W]; exact h23
        · by_cases hi4_W : i₄.val < k - j.val
          · rw [permIdx_lt hj τ i₃ hi3_W, permIdx_lt hj τ i₄ hi4_W]; exact h34
          · rw [permIdx_lt hj τ i₃ hi3_W]
            have := hσ_ge i₄ (not_lt.mp hi4_W)
            show i₃.val < (σ i₄).val; omega
      · push Not at hi3_W
        have hσ4_lt_σ3 : σ i₄ < σ i₃ := by
          by_cases hi4_Q : k < i₄.val
          · have hσ3 := hσ_BU i₃ hi3_W hi3_le
            have hσ4 : (σ i₄).val = i₄.val - (j.val + 1) := congrArg Fin.val (permIdx_Q hj τ i₄ hi4_Q)
            show (σ i₄).val < (σ i₃).val; omega
          · exact hdec_c_rev (σ i₄) (σ i₃)
              (hσ_ge i₄ (by omega))
              (hσ_ge i₃ hi3_W)
              (lt_trans hv31 hv14)
        apply hno4231
        rw [contains_4231_iff]
        refine ⟨σ i₀, σ i₁, σ i₄, σ i₃, ?_, ?_, hσ4_lt_σ3, hv31, hv14, hv40⟩
        · rw [permIdx_lt hj τ i₀ hi0_W, permIdx_lt hj τ i₁ hi1_W]; exact h01
        · rw [permIdx_lt hj τ i₁ hi1_W]
          have := hσ_ge i₄ (by omega)
          show i₁.val < (σ i₄).val; omega
  rw [mem_L_set, mem_S_set_of_pos (by omega)]
  refine ⟨⟨hgood_pi, ?_, ?_⟩, ⟨by omega, ?_⟩⟩
  · refine ⟨⟨m.val, by omega⟩, by dsimp; omega, ?_⟩
    rw [hpi_eq, permIdx_lt hj τ ⟨m.val, by omega⟩ hm_lt]
    ext
    show (π' m).val = k + 1 + q - 1
    have := congrArg Fin.val hpm
    dsimp at this
    omega
  · intro a b ha hab
    exact hQ_dec a b (by omega) hab
  · have := hBU_lt_Q ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simpa using this

private def validJ (k q : ℕ) (π : Equiv.Perm (Fin (k + 1 + q))) (jc : ℕ) : Prop :=
  jc < k ∧
  π ⟨k - jc, by omega⟩ < π ⟨k + q, by omega⟩ ∧
  ∀ r : Fin (k + 1 + q), k - jc < r.val → r.val ≤ k → π r < π ⟨k - jc, by omega⟩

private lemma validJ_zero {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {π : Equiv.Perm (Fin (k + 1 + q))} (hπ : π ∈ L_set (k + 1) q) :
    validJ k q π 0 := by
  refine ⟨by omega, ?_, fun r hr1 hr2 => by omega⟩
  simpa using L_last_lt_minQ hq hπ

private lemma validJ_phiL_self {k q : ℕ} (hq : 1 ≤ q) (j : Fin k)
    (π' : Equiv.Perm (Fin ((k - j.val) + (q + 1 + j.val))))
    (τ : Equiv.Perm (Fin j.val))
    (hπ' : π' ∈ S_set (k - j.val) (q + 1 + j.val)) :
    validJ k q (phiL k q j π' τ) j.val := by
  have hj := j.isLt
  have heq : (k - j.val) + (q + 1 + j.val) = k + 1 + q := by omega
  set π'c : Equiv.Perm (Fin (k + 1 + q)) := (finCongr heq).permCongr π'
  rw [mem_S_set_of_pos (by omega)] at hπ'
  rcases hπ' with ⟨_, _, hdec'⟩
  have hdec_c : ∀ a b : Fin (k + 1 + q), k - j.val ≤ a.val → a < b → π'c b < π'c a :=
    fun a b ha hab => hdec' ((finCongr heq).symm a) ((finCongr heq).symm b) ha hab
  refine ⟨hj, ?_, ?_⟩
  · change π'c (permIdx k q j.val hj τ ⟨k - j.val, by omega⟩) <
      π'c (permIdx k q j.val hj τ ⟨k + q, by omega⟩)
    rw [permIdx_eq hj τ _ rfl, permIdx_Q hj τ _ (by dsimp; omega)]
    exact hdec_c _ _ (by dsimp; omega) (by show k + q - (j.val + 1) < k - j.val + q; omega)
  · intro r hr1 hr2
    change π'c (permIdx k q j.val hj τ r) <
      π'c (permIdx k q j.val hj τ ⟨k - j.val, by omega⟩)
    rw [permIdx_U hj τ r hr1 hr2, permIdx_eq hj τ _ rfl]
    have ht := (τ ⟨r.val - (k - j.val + 1), by omega⟩).isLt
    exact hdec_c _ _ (by dsimp; omega) (by show k - j.val + q < k + q - _; omega)

private lemma not_validJ_phiL_gt {k q : ℕ} (hq : 1 ≤ q) (j : Fin k)
    (π' : Equiv.Perm (Fin ((k - j.val) + (q + 1 + j.val))))
    (τ : Equiv.Perm (Fin j.val))
    (hπ' : π' ∈ S_set (k - j.val) (q + 1 + j.val))
    {jc : ℕ} (hgt : j.val < jc) :
    ¬ validJ k q (phiL k q j π' τ) jc := by
  have hj := j.isLt
  have heq : (k - j.val) + (q + 1 + j.val) = k + 1 + q := by omega
  set π'c : Equiv.Perm (Fin (k + 1 + q)) := (finCongr heq).permCongr π'
  rw [mem_S_set_of_pos (by omega)] at hπ'
  rcases hπ' with ⟨hgood', ⟨m, hm_lt, hpm⟩, _⟩
  have hno4231 : ¬ Contains π'c ![4, 2, 3, 1] := ((good_finCongr heq π').mpr hgood').1
  rintro ⟨hjc_lt, hlt_Q, hlt_all⟩
  let p : Fin (k + 1 + q) := ⟨k - jc, by omega⟩
  have hp_lt : p.val < k - j.val := by dsimp [p]; omega
  have hpi_p : phiL k q j π' τ p = π'c p := by
    change π'c (permIdx k q j.val hj τ p) = π'c p
    rw [permIdx_lt hj τ p hp_lt]
  have hpi_Q : phiL k q j π' τ ⟨k + q, by omega⟩ = π'c ⟨k - j.val + q - 1, by omega⟩ := by
    change π'c (permIdx k q j.val hj τ ⟨k + q, by omega⟩) = _
    rw [permIdx_Q hj τ _ (by dsimp; omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
  have hpi_B : phiL k q j π' τ ⟨k - j.val, by omega⟩ = π'c ⟨k - j.val + q, by omega⟩ := by
    change π'c (permIdx k q j.val hj τ ⟨k - j.val, by omega⟩) = _
    rw [permIdx_eq hj τ _ rfl]
  have hv_pQ : π'c p < π'c ⟨k - j.val + q - 1, by omega⟩ := by
    rw [← hpi_p, ← hpi_Q]; exact hlt_Q
  have hv_Bp : π'c ⟨k - j.val + q, by omega⟩ < π'c p := by
    rw [← hpi_p, ← hpi_B]
    exact hlt_all ⟨k - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  let mc : Fin (k + 1 + q) := finCongr heq m
  have hmc_val : (π'c mc).val = k + q := by
    show (π' m).val = k + q
    have := congrArg Fin.val hpm; dsimp at this; omega
  have hmc_lt : mc.val < k - j.val := hm_lt
  have hmc_lt_p : mc < p := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq_pm | hpm_lt
    · rw [heq_pm] at hv_pQ
      have h1 : (π'c mc).val < (π'c ⟨k - j.val + q - 1, by omega⟩).val := hv_pQ
      have h2 := (π'c ⟨k - j.val + q - 1, by omega⟩).isLt
      omega
    · have hlt_mp := hlt_all mc hpm_lt (by omega)
      have hpi_mc : phiL k q j π' τ mc = π'c mc := by
        change π'c (permIdx k q j.val hj τ mc) = π'c mc
        rw [permIdx_lt hj τ mc hmc_lt]
      rw [hpi_mc, hpi_p] at hlt_mp
      have h1 : (π'c mc).val < (π'c p).val := hlt_mp
      have h2 := (π'c p).isLt
      omega
  have hv_Qm : π'c ⟨k - j.val + q - 1, by omega⟩ < π'c mc := by
    have hne : π'c ⟨k - j.val + q - 1, by omega⟩ ≠ π'c mc := fun h => by
      have := π'c.injective h
      have : k - j.val + q - 1 = mc.val := congrArg Fin.val this
      omega
    have hne_val : (π'c ⟨k - j.val + q - 1, by omega⟩).val ≠ k + q := fun h =>
      hne (Fin.ext (by omega))
    have hlt := (π'c ⟨k - j.val + q - 1, by omega⟩).isLt
    show (π'c _).val < (π'c mc).val
    omega
  apply hno4231
  rw [contains_4231_iff]
  exact ⟨mc, p, ⟨k - j.val + q - 1, by omega⟩, ⟨k - j.val + q, by omega⟩,
    hmc_lt_p,
    by show p.val < k - j.val + q - 1; dsimp [p]; omega,
    by show k - j.val + q - 1 < k - j.val + q; omega,
    hv_Bp, hv_pQ, hv_Qm⟩

theorem hL_rec : ∀ k q, 1 ≤ k → 1 ≤ q →
    L (k + 1) q = ∑ j ∈ Finset.range k, catalan j * S (k - j) (q + 1 + j) := by
  intro k q hk hq
  rw [← Fin.sum_univ_eq_sum_range (fun j => catalan j * S (k - j) (q + 1 + j)) k]
  have hsum : (∑ j : Fin k, catalan j.val * S (k - j.val) (q + 1 + j.val)) =
      ((Finset.univ : Finset (Fin k)).sigma fun j =>
        S_set (k - j.val) (q + 1 + j.val) ×ˢ Av231 j.val).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_product, Av231_card, mul_comm]
    rfl
  rw [hsum]
  unfold L
  symm
  refine Finset.card_bij (fun p _ => phiL k q p.1 p.2.1 p.2.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product] at hp
    exact phiL_mem hq p.1 p.2.1 p.2.2 hp.1 hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product] at hp₁ hp₂
    rcases p₁ with ⟨j₁, π₁, τ₁⟩
    rcases p₂ with ⟨j₂, π₂, τ₂⟩
    dsimp only at hp₁ hp₂ heq
    have hj_eq : j₁ = j₂ := by
      ext
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      · exfalso
        have hv := validJ_phiL_self hq j₂ π₂ τ₂ hp₂.1
        rw [← heq] at hv
        exact not_validJ_phiL_gt hq j₁ π₁ τ₁ hp₁.1 hlt hv
      · exact heqj
      · exfalso
        have hv := validJ_phiL_self hq j₁ π₁ τ₁ hp₁.1
        rw [heq] at hv
        exact not_validJ_phiL_gt hq j₂ π₂ τ₂ hp₂.1 hgt hv
    subst hj_eq
    have hj := j₁.isLt
    have hfin : (k - j₁.val) + (q + 1 + j₁.val) = k + 1 + q := by omega
    have hτ_eq : τ₁ = τ₂ := by
      apply perm_eq_of_lt_iff
      intro a b
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      let ia : Fin (k + 1 + q) := ⟨k - j₁.val + 1 + a.val, by omega⟩
      let ib : Fin (k + 1 + q) := ⟨k - j₁.val + 1 + b.val, by omega⟩
      have hdec1 : ∀ x y : Fin (k + 1 + q), k - j₁.val ≤ x.val → x < y →
          (finCongr hfin).permCongr π₁ y < (finCongr hfin).permCongr π₁ x := by
        intro x y hx hxy
        exact ((mem_S_set_of_pos (by omega)).mp hp₁.1).2.2 ((finCongr hfin).symm x)
          ((finCongr hfin).symm y) hx hxy
      have hdec2 : ∀ x y : Fin (k + 1 + q), k - j₁.val ≤ x.val → x < y →
          (finCongr hfin).permCongr π₂ y < (finCongr hfin).permCongr π₂ x := by
        intro x y hx hxy
        exact ((mem_S_set_of_pos (by omega)).mp hp₂.1).2.2 ((finCongr hfin).symm x)
          ((finCongr hfin).symm y) hx hxy
      have h1 : τ₁ a < τ₁ b ↔ phiL k q j₁ π₁ τ₁ ia < phiL k q j₁ π₁ τ₁ ib := by
        change τ₁ a < τ₁ b ↔
          (finCongr hfin).permCongr π₁ (permIdx k q j₁.val hj τ₁ ia) <
          (finCongr hfin).permCongr π₁ (permIdx k q j₁.val hj τ₁ ib)
        rw [permIdx_U hj τ₁ ia (by dsimp [ia]; omega) (by dsimp [ia]; omega),
            permIdx_U hj τ₁ ib (by dsimp [ib]; omega) (by dsimp [ib]; omega)]
        have ha_eq : (⟨ia.val - (k - j₁.val + 1), by dsimp [ia]; omega⟩ : Fin j₁.val) = a := Fin.ext (by dsimp [ia]; omega)
        have hb_eq : (⟨ib.val - (k - j₁.val + 1), by dsimp [ib]; omega⟩ : Fin j₁.val) = b := Fin.ext (by dsimp [ib]; omega)
        simp only [ha_eq, hb_eq]
        constructor
        · intro hab
          exact hdec1 _ _ (by dsimp; have := (τ₁ b).isLt; omega)
            (by show k + q - (τ₁ b).val < k + q - (τ₁ a).val; have : (τ₁ a).val < (τ₁ b).val := hab; have := (τ₁ b).isLt; omega)
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq' | hba
          · simp only [heq'] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hdec1 _ _ (by dsimp; have := (τ₁ a).isLt; omega)
              (by show k + q - (τ₁ a).val < k + q - (τ₁ b).val; have : (τ₁ b).val < (τ₁ a).val := hba; have := (τ₁ a).isLt; omega))
      have h2 : τ₂ a < τ₂ b ↔ phiL k q j₁ π₂ τ₂ ia < phiL k q j₁ π₂ τ₂ ib := by
        change τ₂ a < τ₂ b ↔
          (finCongr hfin).permCongr π₂ (permIdx k q j₁.val hj τ₂ ia) <
          (finCongr hfin).permCongr π₂ (permIdx k q j₁.val hj τ₂ ib)
        rw [permIdx_U hj τ₂ ia (by dsimp [ia]; omega) (by dsimp [ia]; omega),
            permIdx_U hj τ₂ ib (by dsimp [ib]; omega) (by dsimp [ib]; omega)]
        have ha_eq : (⟨ia.val - (k - j₁.val + 1), by dsimp [ia]; omega⟩ : Fin j₁.val) = a := Fin.ext (by dsimp [ia]; omega)
        have hb_eq : (⟨ib.val - (k - j₁.val + 1), by dsimp [ib]; omega⟩ : Fin j₁.val) = b := Fin.ext (by dsimp [ib]; omega)
        simp only [ha_eq, hb_eq]
        constructor
        · intro hab
          exact hdec2 _ _ (by dsimp; have := (τ₂ b).isLt; omega)
            (by show k + q - (τ₂ b).val < k + q - (τ₂ a).val; have : (τ₂ a).val < (τ₂ b).val := hab; have := (τ₂ b).isLt; omega)
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq' | hba
          · simp only [heq'] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hdec2 _ _ (by dsimp; have := (τ₂ a).isLt; omega)
              (by show k + q - (τ₂ a).val < k + q - (τ₂ b).val; have : (τ₂ b).val < (τ₂ a).val := hba; have := (τ₂ a).isLt; omega))
      rw [h1, heq, ← h2]
    subst hτ_eq
    have hπ_eq : π₁ = π₂ := by
      unfold phiL at heq
      have h1 : (finCongr hfin).permCongr π₁ = (finCongr hfin).permCongr π₂ := by
        apply Equiv.ext
        intro x
        have := Equiv.congr_fun heq ((permIdx k q j₁.val hj τ₁).symm x)
        simpa using this
      exact (finCongr hfin).permCongr.injective h1
    subst hπ_eq
    rfl
  · -- Surjectivity
    intro π hπ
    have hπ_orig := hπ
    rw [mem_L_set, mem_S_set_of_pos (by omega)] at hπ
    rcases hπ with ⟨⟨⟨hno4231, hno42513⟩, ⟨m, hm_lt, hpm⟩, hdec_Q⟩, ⟨_, hlt_k1⟩⟩
    let Jset : Finset ℕ := (Finset.range k).filter (validJ k q π)
    have hJne : Jset.Nonempty := ⟨0, by simp [Jset, validJ_zero hk hq hπ_orig]; omega⟩
    set j := Jset.max' hJne
    have hj_mem : j ∈ Jset := Finset.max'_mem Jset hJne
    simp only [Jset, Finset.mem_filter, Finset.mem_range] at hj_mem
    rcases hj_mem with ⟨hj_lt, _, hb_lt_Q, hU_lt_b⟩
    have hj_max : ∀ jc, j < jc → ¬ validJ k q π jc := by
      intro jc hgt hval
      have hmem : jc ∈ Jset := by simp [Jset, hval, hval.1]
      have := Finset.le_max' Jset jc hmem
      omega
    -- Build U_vals and τ
    let U_idx : Finset (Fin (k + 1 + q)) :=
      Finset.univ.filter fun r => k - j < r.val ∧ r.val ≤ k
    let U_vals : Finset (Fin (k + 1 + q)) := U_idx.image π
    have hcard_U_idx : U_idx.card = j := by
      let emb_U : Fin j ↪ Fin (k + 1 + q) :=
        ⟨fun t => ⟨k - j + 1 + t.val, by omega⟩,
          fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
      have : U_idx = (Finset.univ : Finset (Fin j)).map emb_U := by
        ext r
        simp only [U_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨r.val - (k - j + 1), by omega⟩, Fin.ext (by show k - j + 1 + (r.val - (k - j + 1)) = r.val; omega)⟩
        · rintro ⟨t, rfl⟩
          show k - j < k - j + 1 + t.val ∧ k - j + 1 + t.val ≤ k
          omega
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_U : U_vals.card = j := by
      rw [Finset.card_image_of_injective _ π.injective, hcard_U_idx]
    let u_asc : Fin j ↪o Fin (k + 1 + q) := U_vals.orderEmbOfFin hcard_U
    have hu_mem : ∀ t : Fin j, u_asc t ∈ U_vals := fun t =>
      U_vals.orderEmbOfFin_mem hcard_U t
    have hu_idx : ∀ t : Fin j, k - j < (π.symm (u_asc t)).val ∧ (π.symm (u_asc t)).val ≤ k := by
      intro t
      rcases Finset.mem_image.mp (hu_mem t) with ⟨r, hr, hpr⟩
      simp only [U_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [← hpr, Equiv.symm_apply_apply]
      exact hr
    let τ_inv_fun : Fin j → Fin j := fun t =>
      ⟨(π.symm (u_asc t)).val - (k - j + 1), by have := hu_idx t; omega⟩
    have hτ_inv_inj : Function.Injective τ_inv_fun := by
      intro a b hab
      have ha := hu_idx a
      have hb := hu_idx b
      have hval := Fin.mk.inj hab
      have heq_symm : π.symm (u_asc a) = π.symm (u_asc b) := Fin.ext (by omega)
      exact u_asc.injective (π.symm.injective heq_symm)
    let τ : Equiv.Perm (Fin j) :=
      (Equiv.ofBijective τ_inv_fun (Finite.injective_iff_bijective.mp hτ_inv_inj)).symm
    have hτ_symm_prop : ∀ t : Fin j,
        π ⟨k - j + 1 + (τ.symm t).val, by omega⟩ = u_asc t := by
      intro t
      have ht := hu_idx t
      have hval : (τ.symm t).val = (π.symm (u_asc t)).val - (k - j + 1) := rfl
      have hidx : (⟨k - j + 1 + (τ.symm t).val, by omega⟩ : Fin (k + 1 + q)) = π.symm (u_asc t) :=
        Fin.ext (by (try dsimp); omega)
      rw [hidx, Equiv.apply_symm_apply]
    have hτ_prop : ∀ s : Fin j,
        u_asc (τ s) = π ⟨k - j + 1 + s.val, by omega⟩ := by
      intro s
      have := hτ_symm_prop (τ s)
      simpa using this.symm
    -- Max index m < k - j
    have hm_lt_kj : m.val < k - j := by
      by_contra hge
      push Not at hge
      have hpm_val : (π m).val = k + q := by
        have := congrArg Fin.val hpm; dsimp at this; omega
      have hle_b : π m ≤ π ⟨k - j, by omega⟩ := by
        by_cases hmeq : m.val = k - j
        · exact le_of_eq (congrArg π (Fin.ext hmeq))
        · exact le_of_lt (hU_lt_b m (by omega) (by omega))
      have hlt_Q : (π m).val < (π ⟨k + q, by omega⟩).val := lt_of_le_of_lt hle_b hb_lt_Q
      have := (π ⟨k + q, by omega⟩).isLt
      omega
    -- τ ∈ Av231 j
    have hτ_mem : τ ∈ Av231 j := by
      simp only [Av231, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [contains_231_iff]
      rintro ⟨t₀, t₁, t₂, h01, h12, hv20, hv01⟩
      have hu20 : u_asc (τ t₂) < u_asc (τ t₀) := u_asc.strictMono hv20
      have hu01 : u_asc (τ t₀) < u_asc (τ t₁) := u_asc.strictMono hv01
      rw [hτ_prop, hτ_prop] at hu20 hu01
      have hpm_val : (π m).val = k + q := by
        have := congrArg Fin.val hpm; dsimp at this; omega
      have hlt_1m : π ⟨k - j + 1 + t₁.val, by omega⟩ < π m := by
        have hne : π ⟨k - j + 1 + t₁.val, by omega⟩ ≠ π m := fun h => by
          have := π.injective h; have : k - j + 1 + t₁.val = m.val := congrArg Fin.val this; omega
        have hne_val : (π ⟨k - j + 1 + t₁.val, by omega⟩).val ≠ k + q := fun h => hne (Fin.ext (by omega))
        have := (π ⟨k - j + 1 + t₁.val, by omega⟩).isLt
        show (π _).val < (π m).val; omega
      apply hno4231
      rw [contains_4231_iff]
      exact ⟨m, ⟨k - j + 1 + t₀.val, by omega⟩, ⟨k - j + 1 + t₁.val, by omega⟩,
        ⟨k - j + 1 + t₂.val, by omega⟩,
        by show m.val < k - j + 1 + t₀.val; omega,
        by show k - j + 1 + t₀.val < k - j + 1 + t₁.val; have : t₀.val < t₁.val := h01; omega,
        by show k - j + 1 + t₁.val < k - j + 1 + t₂.val; have : t₁.val < t₂.val := h12; omega,
        hu20, hu01, hlt_1m⟩
    -- Build π'
    set σ : Equiv.Perm (Fin (k + 1 + q)) := permIdx k q j hj_lt τ
    set π'c : Equiv.Perm (Fin (k + 1 + q)) := σ.symm.trans π
    have heq : (k - j) + (q + 1 + j) = k + 1 + q := by omega
    let π' : Equiv.Perm (Fin ((k - j) + (q + 1 + j))) := (finCongr heq).symm.permCongr π'c
    have hπ'c_eq : ∀ x, π'c x = π (σ.symm x) := fun _ => rfl
    -- π'c is decreasing on [k - j, k + q]
    have hdec_c : ∀ x y : Fin (k + 1 + q), k - j ≤ x.val → x < y → π'c y < π'c x := by
      intro x y hx hxy
      have hxy' : x.val < y.val := hxy
      rw [hπ'c_eq, hπ'c_eq]
      by_cases hxQ : x.val < k - j + q
      · rw [permIdx_symm_Q hj_lt τ x hx hxQ]
        by_cases hyQ : y.val < k - j + q
        · rw [permIdx_symm_Q hj_lt τ y (by omega) hyQ]
          exact hdec_Q _ _ (by dsimp; omega) (by show x.val + (j + 1) < y.val + (j + 1); omega)
        · have hQ_ge : π ⟨k + q, by omega⟩ ≤ π ⟨x.val + (j + 1), by omega⟩ := by
            by_cases hxeq : x.val + (j + 1) = k + q
            · exact le_of_eq (congrArg π (Fin.ext hxeq.symm))
            · exact le_of_lt (hdec_Q _ _ (by dsimp; omega) (by show x.val + (j + 1) < k + q; omega))
          by_cases hyB : y.val = k - j + q
          · rw [permIdx_symm_B hj_lt τ y hyB]
            exact lt_of_lt_of_le hb_lt_Q hQ_ge
          · rw [permIdx_symm_L hj_lt τ y (by omega), hτ_symm_prop]
            have hlt_b : u_asc ⟨k + q - y.val, by omega⟩ < π ⟨k - j, by omega⟩ := by
              rw [← hτ_symm_prop]
              exact hU_lt_b _ (by dsimp; omega) (by dsimp; have := (τ.symm ⟨k + q - y.val, by omega⟩).isLt; omega)
            exact lt_of_lt_of_le (lt_trans hlt_b hb_lt_Q) hQ_ge
      · by_cases hxB : x.val = k - j + q
        · rw [permIdx_symm_B hj_lt τ x hxB, permIdx_symm_L hj_lt τ y (by omega)]
          exact hU_lt_b _ (by dsimp; omega) (by dsimp; have := (τ.symm ⟨k + q - y.val, by omega⟩).isLt; omega)
        · rw [permIdx_symm_L hj_lt τ x (by omega), permIdx_symm_L hj_lt τ y (by omega),
              hτ_symm_prop, hτ_symm_prop]
          exact u_asc.strictMono (by show k + q - y.val < k + q - x.val; omega)
    -- π'c avoids 4231 and 42513
    have hgood_c : Good π'c := by
      constructor
      · -- No 4231 in π'c
        rw [contains_4231_iff]
        rintro ⟨x₀, x₁, x₂, x₃, h01, h12, h23, hv31, hv12, hv20⟩
        have h01' : x₀.val < x₁.val := h01
        have h12' : x₁.val < x₂.val := h12
        have h23' : x₂.val < x₃.val := h23
        have hx1_W : x₁.val < k - j := by
          by_contra hge
          exact lt_asymm hv12 (hdec_c x₁ x₂ (not_lt.mp hge) h12)
        have hx0_W : x₀.val < k - j := by omega
        have hσ0 : σ.symm x₀ = x₀ := permIdx_symm_lt hj_lt τ x₀ hx0_W
        have hσ1 : σ.symm x₁ = x₁ := permIdx_symm_lt hj_lt τ x₁ hx1_W
        have hσ_ge : ∀ x : Fin (k + 1 + q), k - j ≤ x.val → k - j ≤ (σ.symm x).val := by
          intro x hx
          by_cases hxQ : x.val < k - j + q
          · rw [permIdx_symm_Q hj_lt τ x hx hxQ]; dsimp; omega
          · by_cases hxB : x.val = k - j + q
            · rw [permIdx_symm_B hj_lt τ x hxB]
            · rw [permIdx_symm_L hj_lt τ x (by omega)]; dsimp; omega
        by_cases hx2_W : x₂.val < k - j
        · -- Case A: x₂ ∈ W'
          apply hno4231
          rw [contains_4231_iff]
          refine ⟨σ.symm x₀, σ.symm x₁, σ.symm x₂, σ.symm x₃, ?_, ?_, ?_, hv31, hv12, hv20⟩
          · rw [hσ0, hσ1]; exact h01
          · rw [hσ1, permIdx_symm_lt hj_lt τ x₂ hx2_W]; exact h12
          · rw [permIdx_symm_lt hj_lt τ x₂ hx2_W]
            by_cases hx3_W : x₃.val < k - j
            · rw [permIdx_symm_lt hj_lt τ x₃ hx3_W]; exact h23
            · have := hσ_ge x₃ (not_lt.mp hx3_W); show x₂.val < (σ.symm x₃).val; omega
        · push Not at hx2_W
          by_cases hx2_Q : x₂.val < k - j + q
          · by_cases hx3_Q : x₃.val < k - j + q
            · -- Case B: x₂, x₃ ∈ Q'
              apply hno4231
              rw [contains_4231_iff]
              refine ⟨σ.symm x₀, σ.symm x₁, σ.symm x₂, σ.symm x₃, ?_, ?_, ?_, hv31, hv12, hv20⟩
              · rw [hσ0, hσ1]; exact h01
              · rw [hσ1, permIdx_symm_Q hj_lt τ x₂ hx2_W hx2_Q]; show x₁.val < x₂.val + (j + 1); omega
              · rw [permIdx_symm_Q hj_lt τ x₂ hx2_W hx2_Q, permIdx_symm_Q hj_lt τ x₃ (by omega) hx3_Q]
                show x₂.val + (j + 1) < x₃.val + (j + 1); omega
            · -- Case C: x₂ ∈ Q', x₃ ∈ B' ∪ L'
              push Not at hx3_Q
              set p₂ := σ.symm x₂
              set p₃ := σ.symm x₃
              have hp₂_val : p₂ = ⟨x₂.val + (j + 1), by omega⟩ := permIdx_symm_Q hj_lt τ x₂ hx2_W hx2_Q
              have hp₃_ge : k - j ≤ p₃.val := hσ_ge x₃ (by omega)
              have hp₃_le : p₃.val ≤ k := by
                by_cases hx3_B : x₃.val = k - j + q
                · rw [show p₃ = ⟨k - j, by omega⟩ from permIdx_symm_B hj_lt τ x₃ hx3_B]; dsimp; omega
                · rw [show p₃ = ⟨k - j + 1 + (τ.symm ⟨k + q - x₃.val, by omega⟩).val, by omega⟩ from
                    permIdx_symm_L hj_lt τ x₃ (by omega)]
                  dsimp; have := (τ.symm ⟨k + q - x₃.val, by omega⟩).isLt; omega
              have hv31_p : π p₃ < π x₁ := by simpa [hπ'c_eq, hσ1] using hv31
              have hv12_p : π x₁ < π p₂ := by simpa [hπ'c_eq, hσ1] using hv12
              have hv20_p : π p₂ < π x₀ := by simpa [hπ'c_eq, hσ0] using hv20
              have hb_le_p2 : π ⟨k - j, by omega⟩ < π p₂ := by
                have hQ_ge : π ⟨k + q, by omega⟩ ≤ π p₂ := by
                  rw [hp₂_val]
                  by_cases heq_q : x₂.val + (j + 1) = k + q
                  · exact le_of_eq (congrArg π (Fin.ext heq_q.symm))
                  · exact le_of_lt (hdec_Q _ _ (by dsimp; omega) (by show x₂.val + (j + 1) < k + q; omega))
                exact lt_of_lt_of_le hb_lt_Q hQ_ge
              by_cases h1_lt_b : π x₁ < π ⟨k - j, by omega⟩
              · -- Subcase C1: π x₁ < b
                have hp3_gt : k - j < p₃.val := by
                  by_contra hle
                  have heq3 : p₃ = ⟨k - j, by omega⟩ := Fin.ext (by (try dsimp); omega)
                  rw [heq3] at hv31_p
                  exact lt_asymm h1_lt_b hv31_p
                apply hno4231
                rw [contains_4231_iff]
                exact ⟨x₀, x₁, ⟨k - j, by omega⟩, p₃, h01, by show x₁.val < k - j; exact hx1_W,
                  by show k - j < p₃.val; exact hp3_gt,
                  hv31_p, h1_lt_b, lt_trans hb_le_p2 hv20_p⟩
              · have hb_lt_1 : π ⟨k - j, by omega⟩ < π x₁ := by
                  have hne : π x₁ ≠ π ⟨k - j, by omega⟩ := fun h => by
                    have := π.injective h; have : x₁.val = k - j := congrArg Fin.val this; omega
                  exact lt_of_le_of_ne (not_lt.mp h1_lt_b) hne.symm
                by_cases hQ_lt_1 : π ⟨k + q, by omega⟩ < π x₁
                · -- Subcase C3: π (k + q) < π x₁
                  have hp2_lt_q : p₂.val < k + q := by
                    rw [hp₂_val]; dsimp
                    by_contra hge
                    have heq_q : p₂ = ⟨k + q, by omega⟩ := by rw [hp₂_val]; exact Fin.ext (by dsimp; omega)
                    rw [heq_q] at hv12_p
                    exact lt_asymm hQ_lt_1 hv12_p
                  apply hno4231
                  rw [contains_4231_iff]
                  exact ⟨x₀, x₁, p₂, ⟨k + q, by omega⟩, h01,
                    by rw [hp₂_val]; show x₁.val < x₂.val + (j + 1); omega,
                    by show p₂.val < k + q; exact hp2_lt_q,
                    hQ_lt_1, hv12_p, hv20_p⟩
                · -- Subcase C2: b < π x₁ < π (k + q), use maximality of j!
                  have h1_lt_Q : π x₁ < π ⟨k + q, by omega⟩ := by
                    have hne : π x₁ ≠ π ⟨k + q, by omega⟩ := fun h => by
                      have := π.injective h; have : x₁.val = k + q := congrArg Fin.val this; omega
                    exact lt_of_le_of_ne (not_lt.mp hQ_lt_1) hne
                  have hnot_val : ¬ validJ k q π (k - x₁.val) := hj_max (k - x₁.val) (by omega)
                  have hkx1 : (⟨k - (k - x₁.val), by omega⟩ : Fin (k + 1 + q)) = x₁ := Fin.ext (by (try dsimp); omega)
                  have hex_r : ∃ r : Fin (k + 1 + q), x₁.val < r.val ∧ r.val ≤ k ∧ π x₁ < π r := by
                    by_contra hall
                    push Not at hall
                    apply hnot_val
                    refine ⟨by omega, by rw [hkx1]; exact h1_lt_Q, ?_⟩
                    intro r hr1 hr2
                    rw [hkx1]
                    have hle := hall r (by omega) hr2
                    have hne : π r ≠ π x₁ := fun h => by
                      have := π.injective h; have : r.val = x₁.val := congrArg Fin.val this; omega
                    exact lt_of_le_of_ne hle hne
                  rcases hex_r with ⟨r, hxr, hrk, h1r⟩
                  have hr_lt_kj : r.val < k - j := by
                    by_contra hge
                    push Not at hge
                    have hrb : π r ≤ π ⟨k - j, by omega⟩ := by
                      by_cases hreq : r.val = k - j
                      · exact le_of_eq (congrArg π (Fin.ext hreq))
                      · exact le_of_lt (hU_lt_b r (by omega) hrk)
                    exact lt_asymm hb_lt_1 (lt_of_lt_of_le h1r hrb)
                  by_cases hr0 : π r < π x₀
                  · apply hno4231
                    rw [contains_4231_iff]
                    exact ⟨x₀, x₁, r, p₃, h01, by show x₁.val < r.val; exact hxr,
                      by show r.val < p₃.val; omega, hv31_p, h1r, hr0⟩
                  · have h0r : π x₀ < π r := by
                      have hne : π r ≠ π x₀ := fun h => by
                        have := π.injective h; have : r.val = x₀.val := congrArg Fin.val this; omega
                      exact lt_of_le_of_ne (not_lt.mp hr0) hne.symm
                    apply hno42513
                    rw [contains_42513_iff]
                    exact ⟨x₀, x₁, r, p₃, p₂, h01, by show x₁.val < r.val; exact hxr,
                      by show r.val < p₃.val; omega,
                      by rw [hp₂_val]; show p₃.val < x₂.val + (j + 1); omega,
                      hv31_p, hv12_p, hv20_p, h0r⟩
          · -- Case D: x₂, x₃ ∈ B' ∪ L'
            push Not at hx2_Q
            set p₂ := σ.symm x₂
            set p₃ := σ.symm x₃
            have hp₂_ge : k - j ≤ p₂.val := hσ_ge x₂ hx2_W
            have hp₂_le : p₂.val ≤ k := by
              by_cases hx2_B : x₂.val = k - j + q
              · rw [show p₂ = ⟨k - j, by omega⟩ from permIdx_symm_B hj_lt τ x₂ hx2_B]; dsimp; omega
              · rw [show p₂ = ⟨k - j + 1 + (τ.symm ⟨k + q - x₂.val, by omega⟩).val, by omega⟩ from
                  permIdx_symm_L hj_lt τ x₂ (by omega)]
                dsimp; have := (τ.symm ⟨k + q - x₂.val, by omega⟩).isLt; omega
            have hp₃_ge : k - j ≤ p₃.val := hσ_ge x₃ (by omega)
            have hp₃_le : p₃.val ≤ k := by
              rw [show p₃ = ⟨k - j + 1 + (τ.symm ⟨k + q - x₃.val, by omega⟩).val, by omega⟩ from
                permIdx_symm_L hj_lt τ x₃ (by omega)]
              dsimp; have := (τ.symm ⟨k + q - x₃.val, by omega⟩).isLt; omega
            have hv31_p : π p₃ < π x₁ := by simpa [hπ'c_eq, hσ1] using hv31
            have hv12_p : π x₁ < π p₂ := by simpa [hπ'c_eq, hσ1] using hv12
            have hv20_p : π p₂ < π x₀ := by simpa [hπ'c_eq, hσ0] using hv20
            have hp2_le_b : π p₂ ≤ π ⟨k - j, by omega⟩ := by
              by_cases heq2 : p₂.val = k - j
              · exact le_of_eq (congrArg π (Fin.ext heq2))
              · exact le_of_lt (hU_lt_b p₂ (by omega) hp₂_le)
            have h1_lt_b : π x₁ < π ⟨k - j, by omega⟩ := lt_of_lt_of_le hv12_p hp2_le_b
            have hp3_gt : k - j < p₃.val := by
              by_contra hle
              have heq3 : p₃ = ⟨k - j, by omega⟩ := Fin.ext (by (try dsimp); omega)
              rw [heq3] at hv31_p
              exact lt_asymm h1_lt_b hv31_p
            by_cases hb0 : π ⟨k - j, by omega⟩ < π x₀
            · apply hno4231
              rw [contains_4231_iff]
              exact ⟨x₀, x₁, ⟨k - j, by omega⟩, p₃, h01, by show x₁.val < k - j; exact hx1_W,
                by show k - j < p₃.val; exact hp3_gt, hv31_p, h1_lt_b, hb0⟩
            · have h0b : π x₀ < π ⟨k - j, by omega⟩ := by
                have hne : π ⟨k - j, by omega⟩ ≠ π x₀ := fun h => by
                  have := π.injective h; have : k - j = x₀.val := congrArg Fin.val this; omega
                exact lt_of_le_of_ne (not_lt.mp hb0) hne.symm
              have hp2_gt : k - j < p₂.val := by
                by_contra hle
                have heq2 : p₂ = ⟨k - j, by omega⟩ := Fin.ext (by (try dsimp); omega)
                rw [heq2] at hv20_p
                exact lt_asymm h0b hv20_p
              rcases lt_trichotomy p₂ p₃ with h23_p | heq23 | h32_p
              · apply hno4231
                rw [contains_4231_iff]
                exact ⟨x₀, x₁, p₂, p₃, h01, by show x₁.val < p₂.val; omega, h23_p,
                  hv31_p, hv12_p, hv20_p⟩
              · rw [heq23] at hv12_p
                exact lt_asymm hv31_p hv12_p
              · apply hno42513
                rw [contains_42513_iff]
                exact ⟨x₀, x₁, ⟨k - j, by omega⟩, p₃, p₂, h01, by show x₁.val < k - j; exact hx1_W,
                  by show k - j < p₃.val; exact hp3_gt, h32_p,
                  hv31_p, hv12_p, hv20_p, h0b⟩
      · -- No 42513 in π'c
        rw [contains_42513_iff]
        rintro ⟨x₀, x₁, x₂, x₃, x₄, h01, h12, h23, h34, hv31, hv14, hv40, hv02⟩
        have hx3_W : x₃.val < k - j := by
          by_contra hge
          exact lt_asymm (lt_trans hv31 hv14) (hdec_c x₃ x₄ (not_lt.mp hge) h34)
        have hx2_W : x₂.val < k - j := by have : x₂.val < x₃.val := h23; omega
        have hx1_W : x₁.val < k - j := by have : x₁.val < x₂.val := h12; omega
        have hx0_W : x₀.val < k - j := by have : x₀.val < x₁.val := h01; omega
        apply hno42513
        rw [contains_42513_iff]
        refine ⟨σ.symm x₀, σ.symm x₁, σ.symm x₂, σ.symm x₃, σ.symm x₄, ?_, ?_, ?_, ?_,
          hv31, hv14, hv40, hv02⟩
        · rw [permIdx_symm_lt hj_lt τ x₀ hx0_W, permIdx_symm_lt hj_lt τ x₁ hx1_W]; exact h01
        · rw [permIdx_symm_lt hj_lt τ x₁ hx1_W, permIdx_symm_lt hj_lt τ x₂ hx2_W]; exact h12
        · rw [permIdx_symm_lt hj_lt τ x₂ hx2_W, permIdx_symm_lt hj_lt τ x₃ hx3_W]; exact h23
        · rw [permIdx_symm_lt hj_lt τ x₃ hx3_W]
          by_cases hx4_W : x₄.val < k - j
          · rw [permIdx_symm_lt hj_lt τ x₄ hx4_W]; exact h34
          · push Not at hx4_W
            have hge4 : k - j ≤ (σ.symm x₄).val := by
              by_cases hx4_Q : x₄.val < k - j + q
              · rw [permIdx_symm_Q hj_lt τ x₄ hx4_W hx4_Q]; dsimp; omega
              · by_cases hx4_B : x₄.val = k - j + q
                · rw [permIdx_symm_B hj_lt τ x₄ hx4_B]
                · rw [permIdx_symm_L hj_lt τ x₄ (by omega)]; dsimp; omega
            show x₃.val < (σ.symm x₄).val; omega
    -- Assemble preimage
    refine ⟨⟨⟨j, hj_lt⟩, π', τ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product]
      refine ⟨?_, hτ_mem⟩
      rw [mem_S_set_of_pos (by omega)]
      refine ⟨(good_finCongr heq.symm π'c).mpr hgood_c, ?_, ?_⟩
      · refine ⟨(finCongr heq).symm m, hm_lt_kj, ?_⟩
        ext
        show (π'c m).val = (k - j) + (q + 1 + j) - 1
        rw [hπ'c_eq, permIdx_symm_lt hj_lt τ m hm_lt_kj]
        have := congrArg Fin.val hpm; dsimp at this; omega
      · intro a b ha hab
        exact hdec_c (finCongr heq a) (finCongr heq b) ha hab
    · unfold phiL
      ext x
      simp [π', π'c, σ]

end OMA.OeisA069269Comb

theorem OMA.solution : type_of% @OMA.S_oeis_a069269.main := by
  have hH := OMA.OeisA069269Alg.algebra_main
    OMA.OeisA069269Comb.H OMA.OeisA069269Comb.L OMA.OeisA069269Comb.S
    OMA.OeisA069269Comb.hH1 OMA.OeisA069269Comb.hL1 OMA.OeisA069269Comb.hL0
    OMA.OeisA069269Comb.hS OMA.OeisA069269Comb.hH_rec OMA.OeisA069269Comb.hL_rec
  exact OMA.OeisA069269Alg.count_eq_T_of_H
    OMA.OeisA069269Comb.H hH
    OMA.OeisA069269Comb.hcount1 OMA.OeisA069269Comb.hcount_succ
