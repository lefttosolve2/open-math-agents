import OMAStatements.S_oeis_a244474

/-!
# Proof of OEIS A244474

We prove Jean-François Alcover's conjectured generating function for OEIS A244474, the 4th-largest
distinct term `a(n)` in row `n` of Stern's diatomic triangle (`n ≥ 3`):
`(∑_{k ≥ 0} a(k + 3) X^k) * (-1 + X + X^2) = -2 - 2X - 4X^2 - 3X^3 - 2X^4 - X^5 - 3X^6 - 2X^7 - X^8 - X^9 - X^10`.

Method:
1. Represent adjacent Stern pairs `(stern k, stern (k + 1))` for `2^n ≤ k < 2^(n + 1)` as leaves of
   the binary Calkin-Wilf pair tree starting at `(1, 1)` under `L(a, b) = (a, a + b)` and
   `R(a, b) = (a + b, b)`.
2. Order each pair as `(untouched, newly_summed)` so that alternating moves act by the Fibonacci
   matrix `M(u, v) = (v, u + v)` and repeated moves act by `K(u, v) = (u, u + v)`, preserving
   `u ≤ v` and componentwise monotonicity `K(u, v) ≤ M(u, v)`.
3. For all `n ≥ 12`, classify every word of length `n - 1` by its number of repeats `K`:
   - `0` repeats gives `F(n + 2)`.
   - `1` repeat at `(r, s)` with `r + s = n - 1` gives `F(n + 2) - F(r) * F(s)`, whose top three
     values are `F(n + 2) - F(n - 3)`, `F(n + 2) - 3 * F(n - 5)`, and `F(n + 2) - 8 * F(n - 7)`,
     with all other `(r, s)` strictly smaller via `F(6 + a) * F(s) = 8 * F(a + s) + F(a) * F(s - 6)`.
   - `≥ 2` repeats reduces by monotonicity to two `K`s, whose penalty is `≥ F(n - 2) > 8 * F(n - 7)`.
   - Previous-row values are `≤ F(n + 1) < F(n + 2) - 8 * F(n - 7)`.
   Hence `a(n) = F(n + 2) - 8 * F(n - 7)` for all `n ≥ 12`, giving `a(n + 2) = a(n + 1) + a(n)`.
4. Small rows `n = 3..11` are certified via a fast binary-tree upper-bound checker and explicit
   4-element witnesses, closing the `PowerSeries ℚ` identity coefficient-by-coefficient.
-/

namespace OMA.P_oeis_a244474

open OMA.S_oeis_a244474

/-! ### Section 1: Elementary Stern recurrences and pair-tree bridge -/

private lemma stern_zero : stern 0 = 0 := by
  simp [stern]

private lemma stern_one : stern 1 = 1 := by
  simp [stern]

private lemma stern_two : stern 2 = 1 := by
  simp [stern]

private lemma stern_two_mul (k : ℕ) : stern (2 * k) = stern k := by
  cases k with
  | zero => simp [stern]
  | succ k =>
    have hge : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [hge, stern]
    have hev : (2 * k + 2) % 2 = 0 := by omega
    rw [dif_pos hev]
    congr 1
    omega

private lemma stern_two_mul_add_one (k : ℕ) : stern (2 * k + 1) = stern k + stern (k + 1) := by
  cases k with
  | zero => simp [stern]
  | succ k =>
    have hge : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hge, stern]
    have hodd : ¬ (2 * k + 1 + 2) % 2 = 0 := by omega
    rw [dif_neg hodd]
    have hd : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [hd]

private def step (b : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if b then (p.1 + p.2, p.2) else (p.1, p.1 + p.2)

private def evalWord (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun p b => step b p) (1, 1)

private def idxWord (w : List Bool) : ℕ :=
  w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) 1

private lemma idxWord_bounds (w : List Bool) :
    2 ^ w.length ≤ idxWord w ∧ idxWord w < 2 ^ (w.length + 1) := by
  suffices ∀ (w : List Bool) (k n : ℕ), 2 ^ n ≤ k → k < 2 ^ (n + 1) →
      2 ^ (n + w.length) ≤ w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) k ∧
      w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) k < 2 ^ (n + w.length + 1) by
    simpa [idxWord] using this w 1 0 (by norm_num) (by norm_num)
  intro w
  induction w with
  | nil => intro k n h1 h2; simpa using ⟨h1, h2⟩
  | cons b bs ih =>
    intro k n h1 h2
    simp only [List.foldl_cons, List.length_cons]
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    have hsub := ih (if b then 2 * k + 1 else 2 * k) (n + 1)
      (by cases b <;> simp <;> omega) (by cases b <;> simp <;> omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub

private lemma stern_idxWord (w : List Bool) :
    (stern (idxWord w), stern (idxWord w + 1)) = evalWord w := by
  suffices ∀ (w : List Bool) (k : ℕ),
      (stern (w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) k),
       stern (w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) k + 1)) =
      w.foldl (fun p b => step b p) (stern k, stern (k + 1)) by
    simpa [idxWord, evalWord, stern_one, stern_two] using this w 1
  intro w
  induction w with
  | nil => intro k; rfl
  | cons b bs ih =>
    intro k
    simp only [List.foldl_cons]
    rw [ih]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step]
      rw [stern_two_mul, stern_two_mul_add_one]
    | true =>
      simp only [↓reduceIte, step]
      rw [stern_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, stern_two_mul]

private lemma exists_word_of_idx (n k : ℕ) (h1 : 2 ^ n ≤ k) (h2 : k < 2 ^ (n + 1)) :
    ∃ w : List Bool, w.length = n ∧ idxWord w = k := by
  induction n generalizing k with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp [idxWord]
    omega
  | succ n ih =>
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    obtain ⟨w, hlen, hidx⟩ := ih (k / 2) (by omega) (by omega)
    refine ⟨w ++ [decide (k % 2 = 1)], by simp [hlen], ?_⟩
    simp only [idxWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show w.foldl (fun k b => if b then 2 * k + 1 else 2 * k) 1 = k / 2 from hidx]
    by_cases hmod : k % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

private lemma mem_rowValues_of_word_fst (w : List Bool) :
    (evalWord w).1 ∈ rowValues w.length := by
  have hb := idxWord_bounds w
  have hs := congrArg Prod.fst (stern_idxWord w)
  simp only [rowValues, Finset.mem_image, Finset.mem_Icc]
  exact ⟨idxWord w, ⟨hb.1, by omega⟩, hs⟩

private lemma mem_rowValues_of_word_snd (w : List Bool) :
    (evalWord w).2 ∈ rowValues w.length := by
  have hb := idxWord_bounds w
  have hs := congrArg Prod.snd (stern_idxWord w)
  simp only [rowValues, Finset.mem_image, Finset.mem_Icc]
  exact ⟨idxWord w + 1, ⟨by omega, by omega⟩, hs⟩

private lemma mem_rowValues_sum_of_word (w : List Bool) :
    (evalWord w).1 + (evalWord w).2 ∈ rowValues (w.length + 1) := by
  have h := mem_rowValues_of_word_snd (w ++ [false])
  simpa [evalWord, List.foldl_append, step] using h

private lemma rowValues_succ_cases {n x : ℕ} (hx : x ∈ rowValues (n + 1)) :
    x ∈ rowValues n ∨ ∃ w : List Bool, w.length = n ∧ x = (evalWord w).1 + (evalWord w).2 := by
  simp only [rowValues, Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  by_cases hev : k % 2 = 0
  · left
    simp only [rowValues, Finset.mem_image, Finset.mem_Icc]
    refine ⟨k / 2, ⟨by omega, by omega⟩, ?_⟩
    rw [← stern_two_mul (k / 2), show 2 * (k / 2) = k by omega]
  · right
    have hklt : k / 2 < 2 ^ (n + 1) := by omega
    obtain ⟨w, hlen, hidx⟩ := exists_word_of_idx n (k / 2) (by omega) hklt
    refine ⟨w, hlen, ?_⟩
    have hs := stern_idxWord w
    rw [hidx] at hs
    rw [show k = 2 * (k / 2) + 1 by omega, stern_two_mul_add_one,
      ← congrArg Prod.fst hs, ← congrArg Prod.snd hs]

/-! ### Section 2: Ordered-pair `M / K` representation and monotonicity -/

private def mkStep (isK : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if isK then (p.1, p.1 + p.2) else (p.2, p.1 + p.2)

private def mkEval (cs : List Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  cs.foldl (fun q b => mkStep b q) p

private def ordPair (p : ℕ × ℕ) (last : Bool) : ℕ × ℕ :=
  if last then (p.2, p.1) else (p.1, p.2)

private def toMK (last : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => decide (b = last) :: toMK b bs

private lemma toMK_length (last : Bool) (bs : List Bool) :
    (toMK last bs).length = bs.length := by
  induction bs generalizing last with
  | nil => rfl
  | cons b bs ih => simp [toMK, ih]

private lemma ordPair_foldl (last : Bool) (bs : List Bool) (p : ℕ × ℕ) :
    ordPair (bs.foldl (fun q b => step b q) p) (bs.foldl (fun _ b => b) last) =
      mkEval (toMK last bs) (ordPair p last) := by
  induction bs generalizing last p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, toMK, mkEval]
    rw [ih]
    congr 1
    cases last <;> cases b <;> simp [ordPair, step, mkStep, Nat.add_comm]

private lemma ordPair_sum (p : ℕ × ℕ) (last : Bool) :
    (ordPair p last).1 + (ordPair p last).2 = p.1 + p.2 := by
  cases last <;> simp [ordPair, Nat.add_comm]

private lemma evalWord_sum_eq_mkEval (b0 : Bool) (bs : List Bool) :
    (evalWord (b0 :: bs)).1 + (evalWord (b0 :: bs)).2 =
      (mkEval (false :: toMK b0 bs) (1, 1)).1 + (mkEval (false :: toMK b0 bs) (1, 1)).2 := by
  have h := ordPair_foldl b0 bs (step b0 (1, 1))
  have hsum := congrArg (fun q : ℕ × ℕ => q.1 + q.2) h
  rw [ordPair_sum] at hsum
  have hinit : ordPair (step b0 (1, 1)) b0 = (1, 2) := by
    cases b0 <;> rfl
  rw [hinit] at hsum
  simpa [evalWord, mkEval, mkStep] using hsum

private def fromMK (last : Bool) : List Bool → List Bool
  | [] => []
  | isK :: cs =>
    let b := if isK then last else !last
    b :: fromMK b cs

private lemma fromMK_length (last : Bool) (cs : List Bool) :
    (fromMK last cs).length = cs.length := by
  induction cs generalizing last with
  | nil => rfl
  | cons isK cs ih => simp [fromMK, ih]

private lemma toMK_fromMK (last : Bool) (cs : List Bool) :
    toMK last (fromMK last cs) = cs := by
  induction cs generalizing last with
  | nil => rfl
  | cons isK cs ih =>
    cases last <;> cases isK <;> simp [fromMK, toMK, ih]

private lemma mem_rowValues_of_mkEval (cs : List Bool) :
    (mkEval (false :: cs) (1, 1)).1 + (mkEval (false :: cs) (1, 1)).2 ∈
      rowValues (cs.length + 2) := by
  let w := false :: fromMK false cs
  have hwlen : w.length = cs.length + 1 := by simp [w, fromMK_length]
  have hmem := mem_rowValues_sum_of_word w
  rw [hwlen] at hmem
  have hsum := evalWord_sum_eq_mkEval false (fromMK false cs)
  rw [toMK_fromMK] at hsum
  rwa [hsum] at hmem

private lemma mkStep_ordered {isK : Bool} {p : ℕ × ℕ} (_h : p.1 ≤ p.2) :
    (mkStep isK p).1 ≤ (mkStep isK p).2 := by
  cases isK <;> simp [mkStep]

private lemma mkEval_ordered (cs : List Bool) {p : ℕ × ℕ} (h : p.1 ≤ p.2) :
    (mkEval cs p).1 ≤ (mkEval cs p).2 := by
  induction cs generalizing p with
  | nil => exact h
  | cons b bs ih => exact ih (mkStep_ordered h)

private lemma mkStep_mono {isK : Bool} {p q : ℕ × ℕ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    (mkStep isK p).1 ≤ (mkStep isK q).1 ∧ (mkStep isK p).2 ≤ (mkStep isK q).2 := by
  cases isK <;> simp [mkStep] <;> omega

private lemma mkEval_mono (cs : List Bool) {p q : ℕ × ℕ} (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    (mkEval cs p).1 ≤ (mkEval cs q).1 ∧ (mkEval cs p).2 ≤ (mkEval cs q).2 := by
  induction cs generalizing p q with
  | nil => exact ⟨h1, h2⟩
  | cons b bs ih =>
    have hs := mkStep_mono (isK := b) h1 h2
    exact ih hs.1 hs.2

private lemma mkStep_le_false {isK : Bool} {p : ℕ × ℕ} (h : p.1 ≤ p.2) :
    (mkStep isK p).1 ≤ (mkStep false p).1 ∧ (mkStep isK p).2 ≤ (mkStep false p).2 := by
  cases isK <;> simp [mkStep, h]

private lemma mkEval_le_replicate_false (cs : List Bool) {p : ℕ × ℕ} (hp : p.1 ≤ p.2) :
    (mkEval cs p).1 ≤ (mkEval (List.replicate cs.length false) p).1 ∧
    (mkEval cs p).2 ≤ (mkEval (List.replicate cs.length false) p).2 := by
  induction cs generalizing p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, mkEval, List.foldl_cons]
    have h1 := mkStep_le_false (isK := b) hp
    have h2 := ih (mkStep_ordered (isK := b) hp)
    have h3 := mkEval_mono (List.replicate bs.length false) h1.1 h1.2
    exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩

private lemma mkEval_append (cs1 cs2 : List Bool) (p : ℕ × ℕ) :
    mkEval (cs1 ++ cs2) p = mkEval cs2 (mkEval cs1 p) := by
  simp [mkEval, List.foldl_append]

/-! ### Section 3: Exact Fibonacci formulas for `0`, `1`, and `2` repeats -/

private lemma fib_add_one_eq (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega, ih (b + 1),
      Nat.fib_add_two (n := a), Nat.fib_add_two (n := b)]
    ring

private lemma fib_mul_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.fib (a + b - 2) ≤ Nat.fib a * Nat.fib b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  rw [show a' + 2 + (b' + 2) - 2 = a' + (b' + 1) + 1 by omega, fib_add_one_eq a' (b' + 1),
    Nat.fib_add_two (n := a')]
  have hle : Nat.fib (b' + 1) ≤ Nat.fib (b' + 2) := Nat.fib_mono (by omega)
  nlinarith

private lemma fib_prod_ge_min {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hsum : r + s = N) :
    Nat.fib (N - 2) ≤ Nat.fib r * Nat.fib s := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [Nat.fib_one, one_mul]
    exact Nat.fib_mono (by omega)
  · by_cases hs1 : s = 1
    · subst hs1
      rw [Nat.fib_one, mul_one]
      exact Nat.fib_mono (by omega)
    · rw [← hsum]
      exact fib_mul_ge (by omega) (by omega)

private lemma mkEval_rep_false_pair (j a b : ℕ) :
    mkEval (List.replicate (j + 1) false) (a, b) =
      (a * Nat.fib j + b * Nat.fib (j + 1), a * Nat.fib (j + 1) + b * Nat.fib (j + 2)) := by
  induction j generalizing a b with
  | zero => simp [mkEval, mkStep]
  | succ j ih =>
    rw [List.replicate_succ, mkEval, List.foldl_cons]
    change mkEval (List.replicate (j + 1) false) (b, a + b) = _
    rw [ih b (a + b), show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]
    have h2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have h3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    ext <;> dsimp only <;> simp only [h3, h2] <;> ring

private lemma mkEval_rep_false_sum (j a b : ℕ) :
    (mkEval (List.replicate j false) (a, b)).1 + (mkEval (List.replicate j false) (a, b)).2 =
      a * Nat.fib (j + 1) + b * Nat.fib (j + 2) := by
  cases j with
  | zero => simp [mkEval]
  | succ j =>
    rw [mkEval_rep_false_pair, show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega]
    have h2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have h3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    dsimp only
    simp only [h3, h2]
    ring

private lemma mkEval_rep_false_one_one (i : ℕ) :
    mkEval (List.replicate i false) (1, 1) = (Nat.fib (i + 1), Nat.fib (i + 2)) := by
  induction i with
  | zero => simp [mkEval]
  | succ i ih =>
    rw [List.replicate_succ', mkEval_append, ih]
    simp [mkEval, mkStep, Nat.fib_add_two]

private lemma mkEval_one_K (r j : ℕ) :
    let p := mkEval (List.replicate r false ++ [true] ++ List.replicate j false) (1, 1)
    p.1 + p.2 + Nat.fib r * Nat.fib (j + 1) = Nat.fib (r + j + 4) := by
  dsimp only
  rw [mkEval_append, mkEval_append, mkEval_rep_false_one_one]
  simp only [mkEval, List.foldl_cons, List.foldl_nil, mkStep, ↓reduceIte]
  change (mkEval (List.replicate j false) (Nat.fib (r + 1), Nat.fib (r + 1) + Nat.fib (r + 2))).1 +
    (mkEval (List.replicate j false) (Nat.fib (r + 1), Nat.fib (r + 1) + Nat.fib (r + 2))).2 +
    Nat.fib r * Nat.fib (j + 1) = Nat.fib (r + j + 4)
  rw [mkEval_rep_false_sum, ← Nat.fib_add_two (n := r + 1),
    show r + j + 4 = (r + 2) + (j + 1) + 1 by omega, fib_add_one_eq (r + 2) (j + 1),
    Nat.fib_add_two (n := r)]
  ring

private lemma mkEval_two_K_zero (r j : ℕ) :
    let p := mkEval (List.replicate r false ++ [true, true] ++ List.replicate j false) (1, 1)
    p.1 + p.2 + Nat.fib (r + 2) * Nat.fib (j + 1) + Nat.fib r * Nat.fib (j + 2) =
      Nat.fib (r + j + 5) := by
  dsimp only
  rw [mkEval_append, mkEval_append, mkEval_rep_false_one_one]
  simp only [mkEval, List.foldl_cons, List.foldl_nil, mkStep, ↓reduceIte]
  change (mkEval (List.replicate j false)
      (Nat.fib (r + 1), Nat.fib (r + 1) + (Nat.fib (r + 1) + Nat.fib (r + 2)))).1 +
    (mkEval (List.replicate j false)
      (Nat.fib (r + 1), Nat.fib (r + 1) + (Nat.fib (r + 1) + Nat.fib (r + 2)))).2 +
    Nat.fib (r + 2) * Nat.fib (j + 1) + Nat.fib r * Nat.fib (j + 2) = Nat.fib (r + j + 5)
  rw [mkEval_rep_false_sum, show r + j + 5 = (r + 3) + (j + 1) + 1 by omega,
    fib_add_one_eq (r + 3) (j + 1)]
  have hr2 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
  have hr3 : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
  have hr4 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
  nlinarith

private lemma mkEval_two_K_succ (r c' j : ℕ) :
    let p := mkEval (List.replicate r false ++ [true] ++
      List.replicate (c' + 1) false ++ [true] ++ List.replicate j false) (1, 1)
    p.1 + p.2 + Nat.fib (r + c' + 2) * Nat.fib (j + 1)
      + Nat.fib r * Nat.fib c' * Nat.fib (j + 1)
      + Nat.fib r * Nat.fib (c' + 2) * Nat.fib (j + 2) =
      Nat.fib (r + c' + j + 6) := by
  dsimp only
  rw [mkEval_append, mkEval_append, mkEval_append, mkEval_append, mkEval_rep_false_one_one]
  have hK1 : mkEval [true] (Nat.fib (r + 1), Nat.fib (r + 2)) =
      (Nat.fib (r + 1), Nat.fib (r + 3)) := by
    simp [mkEval, mkStep, Nat.fib_add_two]
  rw [hK1, mkEval_rep_false_pair]
  set a := Nat.fib (r + 1) * Nat.fib c' + Nat.fib (r + 3) * Nat.fib (c' + 1)
  set b := Nat.fib (r + 1) * Nat.fib (c' + 1) + Nat.fib (r + 3) * Nat.fib (c' + 2)
  have hK2 : mkEval [true] (a, b) = (a, a + b) := by simp [mkEval, mkStep]
  rw [hK2, mkEval_rep_false_sum]
  have ha : a + Nat.fib r * Nat.fib c' = Nat.fib (r + c' + 3) := by
    dsimp only [a]
    rw [show r + c' + 3 = (r + 2) + c' + 1 by omega, fib_add_one_eq (r + 2) c',
      Nat.fib_add_two (n := r)]
    ring
  have hab : a + b + Nat.fib r * Nat.fib (c' + 2) = Nat.fib (r + c' + 5) := by
    dsimp only [a, b]
    rw [show r + c' + 5 = (r + 2) + (c' + 2) + 1 by omega, fib_add_one_eq (r + 2) (c' + 2)]
    have hr2 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
    have hc2 : Nat.fib (c' + 2) = Nat.fib c' + Nat.fib (c' + 1) := Nat.fib_add_two
    have hc3 : Nat.fib (c' + 3) = Nat.fib (c' + 1) + Nat.fib (c' + 2) := Nat.fib_add_two
    nlinarith
  have htot : Nat.fib (r + c' + j + 6) =
      Nat.fib (r + c' + 4) * Nat.fib (j + 1) + Nat.fib (r + c' + 5) * Nat.fib (j + 2) := by
    rw [show r + c' + j + 6 = (r + c' + 4) + (j + 1) + 1 by omega,
      fib_add_one_eq (r + c' + 4) (j + 1)]
  have hsplit : Nat.fib (r + c' + 4) = Nat.fib (r + c' + 2) + Nat.fib (r + c' + 3) :=
    Nat.fib_add_two
  rw [htot, hsplit, ← ha, ← hab]
  ring

/-! ### Section 4: Sharp top-4 characterization for all `n ≥ 12` -/

private lemma fib_five_mul_sub_eight (s : ℕ) (hs : 6 ≤ s) :
    5 * Nat.fib s = 8 * Nat.fib (s - 1) + Nat.fib (s - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 6 := ⟨s - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 6 = k by omega]
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  omega

private lemma fib_exp_step (k : ℕ) :
    Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) ∧
    Nat.fib (k + 3) = Nat.fib k + 2 * Nat.fib (k + 1) ∧
    Nat.fib (k + 4) = 2 * Nat.fib k + 3 * Nat.fib (k + 1) ∧
    Nat.fib (k + 5) = 3 * Nat.fib k + 5 * Nat.fib (k + 1) ∧
    Nat.fib (k + 6) = 5 * Nat.fib k + 8 * Nat.fib (k + 1) ∧
    Nat.fib (k + 7) = 8 * Nat.fib k + 13 * Nat.fib (k + 1) ∧
    Nat.fib (k + 8) = 13 * Nat.fib k + 21 * Nat.fib (k + 1) ∧
    Nat.fib (k + 9) = 21 * Nat.fib k + 34 * Nat.fib (k + 1) := by
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have h8 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have h9 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
  omega

private lemma fib_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Nat.fib k := by
  have h1 : Nat.fib 1 = 1 := Nat.fib_one
  have hle : Nat.fib 1 ≤ Nat.fib k := Nat.fib_mono hk
  omega

private lemma single_K_rank_bound {n r s : ℕ} (hn : 12 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsum : r + s = n - 1) :
    Nat.fib r * Nat.fib s = Nat.fib (n - 3) ∨
    Nat.fib r * Nat.fib s = 3 * Nat.fib (n - 5) ∨
    Nat.fib r * Nat.fib s = 8 * Nat.fib (n - 7) ∨
    8 * Nat.fib (n - 7) < Nat.fib r * Nat.fib s := by
  wlog hle : r ≤ s generalizing r s
  · rw [mul_comm]
    exact this hs hr (by omega) (by omega)
  have he := fib_exp_step (n - 8)
  have hpos : 0 < Nat.fib (n - 8) := fib_pos_of_pos (by omega)
  have hpos10 : 0 < Nat.fib (n - 10) := fib_pos_of_pos (by omega)
  have hn7 : n - 7 = (n - 8) + 1 := by omega
  have hn6 : n - 6 = (n - 8) + 2 := by omega
  have hn5 : n - 5 = (n - 8) + 3 := by omega
  have hn4 : n - 4 = (n - 8) + 4 := by omega
  have hn3 : n - 3 = (n - 8) + 5 := by omega
  have hn2 : n - 2 = (n - 8) + 6 := by omega
  by_cases hr1 : r = 1
  · subst hr1
    right; right; right
    have hs' : s = n - 2 := by omega
    rw [hs', Nat.fib_one, one_mul, hn2, hn7]
    omega
  by_cases hr2 : r = 2
  · subst hr2
    left
    have hs' : s = n - 3 := by omega
    rw [hs', Nat.fib_two, one_mul]
  by_cases hr3 : r = 3
  · subst hr3
    right; right; right
    have hs' : s = n - 4 := by omega
    rw [hs', show Nat.fib 3 = 2 by decide, hn4, hn7]
    have h8 : Nat.fib (n - 8) = Nat.fib (n - 10) + Nat.fib (n - 9) := by
      rw [show n - 8 = (n - 10) + 2 by omega, show n - 9 = (n - 10) + 1 by omega]
      exact Nat.fib_add_two
    have h9 : Nat.fib (n - 8 + 1) = Nat.fib (n - 9) + Nat.fib (n - 8) := by
      rw [show n - 8 + 1 = (n - 9) + 2 by omega, show n - 8 = (n - 9) + 1 by omega]
      exact Nat.fib_add_two
    omega
  by_cases hr4 : r = 4
  · subst hr4
    right; left
    have hs' : s = n - 5 := by omega
    rw [hs', show Nat.fib 4 = 3 by decide]
  by_cases hr5 : r = 5
  · subst hr5
    have hs' : s = n - 6 := by omega
    by_cases hn12 : n = 12
    · subst hn12
      right; right; left
      rw [hs']
      decide
    · right; right; right
      rw [hs', show Nat.fib 5 = 5 by decide]
      have h58 := fib_five_mul_sub_eight (n - 6) (by omega)
      rw [show n - 6 - 1 = n - 7 by omega, show n - 6 - 6 = n - 12 by omega] at h58
      have hp12 : 0 < Nat.fib (n - 12) := fib_pos_of_pos (by omega)
      omega
  by_cases hr6 : r = 6
  · subst hr6
    right; right; left
    have hs' : s = n - 7 := by omega
    rw [hs', show Nat.fib 6 = 8 by decide]
  · -- r ≥ 7 and s ≥ r ≥ 7
    right; right; right
    obtain ⟨a, rfl⟩ : ∃ a, r = a + 6 := ⟨r - 6, by omega⟩
    have ha : 1 ≤ a := by omega
    have hs7 : 7 ≤ s := by omega
    have hfr : Nat.fib (a + 6) = 5 * Nat.fib a + 8 * Nat.fib (a + 1) := by
      have := (fib_exp_step a).2.2.2.2.1
      simpa [Nat.add_comm] using this
    have hfn7 : Nat.fib (n - 7) = Nat.fib a * Nat.fib (s - 1) + Nat.fib (a + 1) * Nat.fib s := by
      rw [show n - 7 = a + (s - 1) + 1 by omega, fib_add_one_eq a (s - 1),
        show s - 1 + 1 = s by omega]
    have h58 := fib_five_mul_sub_eight s (by omega)
    have hpa : 0 < Nat.fib a := fib_pos_of_pos ha
    have hps : 0 < Nat.fib (s - 6) := fib_pos_of_pos (by omega)
    have hid : Nat.fib (a + 6) * Nat.fib s =
        8 * Nat.fib (n - 7) + Nat.fib a * Nat.fib (s - 6) := by
      rw [hfr, hfn7]
      calc (5 * Nat.fib a + 8 * Nat.fib (a + 1)) * Nat.fib s
          = Nat.fib a * (5 * Nat.fib s) + 8 * Nat.fib (a + 1) * Nat.fib s := by ring
        _ = Nat.fib a * (8 * Nat.fib (s - 1) + Nat.fib (s - 6)) +
            8 * Nat.fib (a + 1) * Nat.fib s := by rw [h58]
        _ = 8 * (Nat.fib a * Nat.fib (s - 1) + Nat.fib (a + 1) * Nat.fib s) +
            Nat.fib a * Nat.fib (s - 6) := by ring
    have hmul : 0 < Nat.fib a * Nat.fib (s - 6) := Nat.mul_pos hpa hps
    omega

private lemma list_split_count_true (cs : List Bool) :
    cs = List.replicate cs.length false ∨
    (∃ i j : ℕ, i + j + 1 = cs.length ∧
      cs = List.replicate i false ++ [true] ++ List.replicate j false) ∨
    (∃ p1 p2 p3 : List Bool, cs = p1 ++ [true] ++ p2 ++ [true] ++ p3) := by
  induction cs with
  | nil => left; rfl
  | cons b bs ih =>
    cases b with
    | false =>
      rcases ih with h0 | ⟨i, j, hij, h1⟩ | ⟨p1, p2, p3, h2⟩
      · left
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) h0
      · right; left
        refine ⟨i + 1, j, by simp [← hij]; omega, ?_⟩
        simp only [List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) h1
      · right; right
        refine ⟨false :: p1, p2, p3, ?_⟩
        rw [h2]; simp only [List.cons_append]
    | true =>
      rcases ih with h0 | ⟨i, j, hij, h1⟩ | ⟨p1, p2, p3, h2⟩
      · right; left
        refine ⟨0, bs.length, by simp, ?_⟩
        rw [h0]; simp
      · right; right
        refine ⟨[], List.replicate i false, List.replicate j false, ?_⟩
        rw [h1]; simp
      · right; right
        refine ⟨[], p1, p2 ++ [true] ++ p3, ?_⟩
        rw [h2]; simp [List.append_assoc]

private lemma rowValues_le_fib (n : ℕ) : ∀ x ∈ rowValues n, x ≤ Nat.fib (n + 2) := by
  induction n with
  | zero =>
    intro x hx
    simp only [rowValues, pow_zero, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · rw [stern_one]; decide
    · rw [stern_two]; decide
  | succ n ih =>
    intro x hx
    rcases rowValues_succ_cases hx with hprev | ⟨w, hlen, rfl⟩
    · exact (ih x hprev).trans (Nat.fib_mono (by omega))
    · cases w with
      | nil =>
        have : n = 0 := by simpa using hlen.symm
        subst this
        decide
      | cons b0 bs =>
        rw [evalWord_sum_eq_mkEval]
        have hle := mkEval_le_replicate_false (false :: toMK b0 bs) (p := (1, 1)) le_rfl
        have hlen' : (false :: toMK b0 bs).length = n := by
          simp [toMK_length] at hlen ⊢; omega
        rw [hlen', mkEval_rep_false_one_one] at hle
        have hadd : Nat.fib (n + 1) + Nat.fib (n + 2) = Nat.fib (n + 1 + 2) := by
          rw [show n + 1 + 2 = (n + 1) + 2 by omega]
          exact (Nat.fib_add_two).symm
        omega

private lemma mkEval_all_le_or_top3 {n : ℕ} (hn : 12 ≤ n) (cs : List Bool)
    (hlen : cs.length = n - 2) :
    let v := (mkEval (false :: cs) (1, 1)).1 + (mkEval (false :: cs) (1, 1)).2
    v ≤ Nat.fib (n + 2) - 8 * Nat.fib (n - 7) ∨
    v = Nat.fib (n + 2) ∨
    v = Nat.fib (n + 2) - Nat.fib (n - 3) ∨
    v = Nat.fib (n + 2) - 3 * Nat.fib (n - 5) := by
  dsimp only
  rcases list_split_count_true cs with h0 | ⟨i, j, hij, h1⟩ | ⟨p1, p2, p3, h2⟩
  · right; left
    rw [h0, hlen, show false :: List.replicate (n - 2) false = List.replicate (n - 1) false by
      rw [← List.replicate_succ]; congr 1; omega, mkEval_rep_false_one_one]
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, ← Nat.fib_add_two]
  · rw [h1]
    have hform : false :: (List.replicate i false ++ [true] ++ List.replicate j false) =
        List.replicate (i + 1) false ++ [true] ++ List.replicate j false := by
      simp [List.replicate_succ]
    rw [hform]
    have hEq := mkEval_one_K (i + 1) j
    dsimp only at hEq
    rw [show i + 1 + j + 4 = n + 2 by omega] at hEq
    rcases single_K_rank_bound hn (r := i + 1) (s := j + 1) (by omega) (by omega) (by omega) with
      h2' | h3' | h4' | hgt
    · right; right; left; omega
    · right; right; right; omega
    · left; omega
    · left; omega
  · left
    -- Replace all trues in p1, p2, p3 by false (monotone increase!)
    have hlen_sum : p1.length + p2.length + p3.length + 2 = n - 2 := by
      have := congrArg List.length h2
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hmono1 := mkEval_le_replicate_false (false :: p1) (p := (1, 1)) le_rfl
    have hord1 : (mkEval (false :: p1) (1, 1)).1 ≤ (mkEval (false :: p1) (1, 1)).2 :=
      mkEval_ordered _ le_rfl
    have hmonoK1 := mkStep_mono (isK := true) hmono1.1 hmono1.2
    have hordK1 := mkStep_ordered (isK := true) hord1
    have hmono2a := mkEval_le_replicate_false p2 hordK1
    have hmono2b := mkEval_mono (List.replicate p2.length false) hmonoK1.1 hmonoK1.2
    have hmono2 : (mkEval p2 (mkStep true (mkEval (false :: p1) (1, 1)))).1 ≤
        (mkEval (List.replicate p2.length false)
          (mkStep true (mkEval (List.replicate (false :: p1).length false) (1, 1)))).1 ∧
        (mkEval p2 (mkStep true (mkEval (false :: p1) (1, 1)))).2 ≤
        (mkEval (List.replicate p2.length false)
          (mkStep true (mkEval (List.replicate (false :: p1).length false) (1, 1)))).2 :=
      ⟨hmono2a.1.trans hmono2b.1, hmono2a.2.trans hmono2b.2⟩
    have hord2 := mkEval_ordered p2 hordK1
    have hmonoK2 := mkStep_mono (isK := true) hmono2.1 hmono2.2
    have hordK2 := mkStep_ordered (isK := true) hord2
    have hmono3a := mkEval_le_replicate_false p3 hordK2
    have hmono3b := mkEval_mono (List.replicate p3.length false) hmonoK2.1 hmonoK2.2
    have hle_2K :
        (mkEval (false :: cs) (1, 1)).1 + (mkEval (false :: cs) (1, 1)).2 ≤
        (mkEval (List.replicate (p1.length + 1) false ++ [true] ++
          List.replicate p2.length false ++ [true] ++ List.replicate p3.length false) (1, 1)).1 +
        (mkEval (List.replicate (p1.length + 1) false ++ [true] ++
          List.replicate p2.length false ++ [true] ++ List.replicate p3.length false) (1, 1)).2 := by
      have hrewrite : false :: cs = (false :: p1) ++ [true] ++ p2 ++ [true] ++ p3 := by
        rw [h2]; simp [List.cons_append]
      rw [hrewrite]
      simp only [mkEval_append, show (false :: p1).length = p1.length + 1 by rfl] at hmono3a hmono3b ⊢
      have hK_eq : ∀ q, mkEval [true] q = mkStep true q := fun _ => rfl
      simp only [hK_eq]
      omega
    -- Now bound the 2-K word using mkEval_two_K_zero / mkEval_two_K_succ!
    have h8lt : 8 * Nat.fib (n - 7) < Nat.fib (n - 2) := by
      have he := fib_exp_step (n - 8)
      have hpos : 0 < Nat.fib (n - 8) := fib_pos_of_pos (by omega)
      rw [show n - 2 = (n - 8) + 6 by omega, show n - 7 = (n - 8) + 1 by omega]
      omega
    cases hc : p2.length with
    | zero =>
      have h2eq := mkEval_two_K_zero (p1.length + 1) p3.length
      dsimp only at h2eq
      rw [show p1.length + 1 + p3.length + 5 = n + 2 by omega] at h2eq
      have hpen : Nat.fib (n - 2) ≤ Nat.fib (p1.length + 1 + 2) * Nat.fib (p3.length + 1) :=
        fib_prod_ge_min (N := n) (by omega) (by omega) (by omega)
      have hlist : List.replicate (p1.length + 1) false ++ [true] ++
          List.replicate 0 false ++ [true] ++ List.replicate p3.length false =
          List.replicate (p1.length + 1) false ++ [true, true] ++ List.replicate p3.length false := by
        simp
      rw [hc, hlist] at hle_2K
      omega
    | succ c' =>
      have h2eq := mkEval_two_K_succ (p1.length + 1) c' p3.length
      dsimp only at h2eq
      rw [show p1.length + 1 + c' + p3.length + 6 = n + 2 by omega] at h2eq
      have hpen1 : Nat.fib (n - 3) ≤ Nat.fib (p1.length + 1 + c' + 2) * Nat.fib (p3.length + 1) :=
        fib_prod_ge_min (N := n - 1) (by omega) (by omega) (by omega)
      have hpen2a : Nat.fib (c' + p3.length + 2) ≤ Nat.fib (c' + 2) * Nat.fib (p3.length + 2) := by
        have := fib_mul_ge (a := c' + 2) (b := p3.length + 2) (by omega) (by omega)
        simpa [show c' + 2 + (p3.length + 2) - 2 = c' + p3.length + 2 by omega] using this
      have hpen2b : Nat.fib (n - 4) ≤ Nat.fib (p1.length + 1) * Nat.fib (c' + p3.length + 2) :=
        fib_prod_ge_min (N := n - 2) (by omega) (by omega) (by omega)
      have hpen2 : Nat.fib (n - 4) ≤
          Nat.fib (p1.length + 1) * Nat.fib (c' + 2) * Nat.fib (p3.length + 2) := by
        calc Nat.fib (n - 4)
            ≤ Nat.fib (p1.length + 1) * Nat.fib (c' + p3.length + 2) := hpen2b
          _ ≤ Nat.fib (p1.length + 1) * (Nat.fib (c' + 2) * Nat.fib (p3.length + 2)) :=
              Nat.mul_le_mul_left _ hpen2a
          _ = Nat.fib (p1.length + 1) * Nat.fib (c' + 2) * Nat.fib (p3.length + 2) := by ring
      have hfn2 : Nat.fib (n - 2) = Nat.fib (n - 4) + Nat.fib (n - 3) := by
        rw [show n - 2 = (n - 4) + 2 by omega, show n - 3 = (n - 4) + 1 by omega]
        exact Nat.fib_add_two
      rw [hc] at hle_2K
      omega

/-! ### Section 5: Generic 4th-largest extraction lemma -/

private lemma a_eq_of_top4 {n v1 v2 v3 v4 : ℕ}
    (h1 : v1 ∈ rowValues n) (h2 : v2 ∈ rowValues n)
    (h3 : v3 ∈ rowValues n) (h4 : v4 ∈ rowValues n)
    (hlt1 : v2 < v1) (hlt2 : v3 < v2) (hlt3 : v4 < v3)
    (hall : ∀ x ∈ rowValues n, x ≤ v4 ∨ x = v1 ∨ x = v2 ∨ x = v3) :
    a n = v4 := by
  unfold a
  set L := ((rowValues n).sort (· ≤ ·)).reverse with hLdef
  have hmem : ∀ x, x ∈ L ↔ x ∈ rowValues n := fun x => by
    simp [L]
  have hpw : L.Pairwise (· > ·) := by
    rw [hLdef, List.pairwise_reverse]
    have hle : ((rowValues n).sort (· ≤ ·)).Pairwise (· ≤ ·) := (rowValues n).pairwise_sort (· ≤ ·)
    have hnd : ((rowValues n).sort (· ≤ ·)).Nodup := (rowValues n).sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ => lt_of_le_of_ne hab hne
  have hcard : 4 ≤ L.length := by
    have hsub : ({v1, v2, v3, v4} : Finset ℕ) ⊆ rowValues n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({v1, v2, v3, v4} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
    have hlen : L.length = (rowValues n).card := by simp [L]
    have := Finset.card_le_card hsub
    omega
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · simp at hcard
  · simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [List.pairwise_cons] at hpw
    obtain ⟨h0gt, hpw1⟩ := hpw
    rw [List.pairwise_cons] at hpw1
    obtain ⟨h1gt, hpw2⟩ := hpw1
    rw [List.pairwise_cons] at hpw2
    obtain ⟨h2gt, hpw3⟩ := hpw2
    rw [List.pairwise_cons] at hpw3
    obtain ⟨h3gt, _⟩ := hpw3
    have hx01 : x1 < x0 := h0gt x1 (by simp)
    have hx12 : x2 < x1 := h1gt x2 (by simp)
    have hx23 : x3 < x2 := h2gt x3 (by simp)
    have hx0S : x0 ∈ rowValues n := (hmem x0).mp (by simp)
    have hx1S : x1 ∈ rowValues n := (hmem x1).mp (by simp)
    have hx2S : x2 ∈ rowValues n := (hmem x2).mp (by simp)
    have hx3S : x3 ∈ rowValues n := (hmem x3).mp (by simp)
    have hv1L : v1 ∈ x0 :: x1 :: x2 :: x3 :: rest := (hmem v1).mpr h1
    have hv2L : v2 ∈ x0 :: x1 :: x2 :: x3 :: rest := (hmem v2).mpr h2
    have hv3L : v3 ∈ x0 :: x1 :: x2 :: x3 :: rest := (hmem v3).mpr h3
    have hv4L : v4 ∈ x0 :: x1 :: x2 :: x3 :: rest := (hmem v4).mpr h4
    have hle_head : ∀ {y z : ℕ} {zs : List ℕ}, (∀ u ∈ zs, u < y) → z ∈ y :: zs → z ≤ y := by
      intro y z zs hgt hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact le_of_lt (hgt z hz')
    have hx0_eq : x0 = v1 := by
      have hge := hle_head h0gt hv1L
      rcases hall x0 hx0S with h | h | h | h <;> omega
    have hx1_eq : x1 = v2 := by
      have hv2' : v2 ∈ x1 :: x2 :: x3 :: rest := by
        rcases List.mem_cons.mp hv2L with rfl | h
        · omega
        · exact h
      have hge := hle_head h1gt hv2'
      rcases hall x1 hx1S with h | h | h | h <;> omega
    have hx2_eq : x2 = v3 := by
      have hv3' : v3 ∈ x2 :: x3 :: rest := by
        rcases List.mem_cons.mp hv3L with rfl | h
        · omega
        · rcases List.mem_cons.mp h with rfl | h'
          · omega
          · exact h'
      have hge := hle_head h2gt hv3'
      rcases hall x2 hx2S with h | h | h | h <;> omega
    have hv4' : v4 ∈ x3 :: rest := by
      rcases List.mem_cons.mp hv4L with rfl | h
      · omega
      · rcases List.mem_cons.mp h with rfl | h'
        · omega
        · rcases List.mem_cons.mp h' with rfl | h''
          · omega
          · exact h''
    have hge := hle_head h3gt hv4'
    rcases hall x3 hx3S with h | h | h | h <;> omega

private lemma fib_ord_bounds {n : ℕ} (hn : 12 ≤ n) :
    0 < Nat.fib (n - 3) ∧
    Nat.fib (n - 3) < 3 * Nat.fib (n - 5) ∧
    3 * Nat.fib (n - 5) < 8 * Nat.fib (n - 7) ∧
    8 * Nat.fib (n - 7) < Nat.fib n ∧
    Nat.fib (n + 1) + Nat.fib n = Nat.fib (n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
  have h1 : 0 < Nat.fib (k + 1) := fib_pos_of_pos (by omega)
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have h8 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  have h9 : Nat.fib (k + 9) = Nat.fib (k + 7) + Nat.fib (k + 8) := Nat.fib_add_two
  have h10 : Nat.fib (k + 10) = Nat.fib (k + 8) + Nat.fib (k + 9) := Nat.fib_add_two
  have h11 : Nat.fib (k + 11) = Nat.fib (k + 9) + Nat.fib (k + 10) := Nat.fib_add_two
  have h12 : Nat.fib (k + 12) = Nat.fib (k + 10) + Nat.fib (k + 11) := Nat.fib_add_two
  have h14 : Nat.fib (k + 14) = Nat.fib (k + 12) + Nat.fib (k + 13) := Nat.fib_add_two
  rw [show k + 12 - 3 = k + 9 by omega, show k + 12 - 5 = k + 7 by omega,
    show k + 12 - 7 = k + 5 by omega, show k + 12 + 1 = k + 13 by omega,
    show k + 12 + 2 = k + 14 by omega]
  omega

private lemma a_eq_general {n : ℕ} (hn : 12 ≤ n) :
    a n = Nat.fib (n + 2) - 8 * Nat.fib (n - 7) := by
  have hlt_ord := fib_ord_bounds hn
  -- Witness 1: F(n + 2)
  have hw1 : Nat.fib (n + 2) ∈ rowValues n := by
    have hm := mem_rowValues_of_mkEval (List.replicate (n - 2) false)
    rw [List.length_replicate, show n - 2 + 2 = n by omega,
      show false :: List.replicate (n - 2) false = List.replicate (n - 1) false by
        rw [← List.replicate_succ]; congr 1; omega,
      mkEval_rep_false_one_one, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
      ← Nat.fib_add_two] at hm
    exact hm
  -- Witness 2: F(n + 2) - F(n - 3)  (r = 2, j = n - 4)
  have hw2 : Nat.fib (n + 2) - Nat.fib (n - 3) ∈ rowValues n := by
    let cs := List.replicate 1 false ++ [true] ++ List.replicate (n - 4) false
    have hm := mem_rowValues_of_mkEval cs
    have hcl : cs.length + 2 = n := by simp [cs]; omega
    rw [hcl] at hm
    have heq := mkEval_one_K 2 (n - 4)
    dsimp only at heq
    rw [show 2 + (n - 4) + 4 = n + 2 by omega, show n - 4 + 1 = n - 3 by omega,
      Nat.fib_two, one_mul] at heq
    have hcs : false :: cs = List.replicate 2 false ++ [true] ++ List.replicate (n - 4) false := by
      simp [cs]
    rw [hcs] at hm
    rwa [show (mkEval (List.replicate 2 false ++ [true] ++ List.replicate (n - 4) false) (1, 1)).1 +
        (mkEval (List.replicate 2 false ++ [true] ++ List.replicate (n - 4) false) (1, 1)).2 =
        Nat.fib (n + 2) - Nat.fib (n - 3) by omega] at hm
  -- Witness 3: F(n + 2) - 3 * F(n - 5)  (r = 4, j = n - 6)
  have hw3 : Nat.fib (n + 2) - 3 * Nat.fib (n - 5) ∈ rowValues n := by
    let cs := List.replicate 3 false ++ [true] ++ List.replicate (n - 6) false
    have hm := mem_rowValues_of_mkEval cs
    have hcl : cs.length + 2 = n := by simp [cs]; omega
    rw [hcl] at hm
    have heq := mkEval_one_K 4 (n - 6)
    dsimp only at heq
    rw [show 4 + (n - 6) + 4 = n + 2 by omega, show n - 6 + 1 = n - 5 by omega,
      show Nat.fib 4 = 3 by decide] at heq
    have hcs : false :: cs = List.replicate 4 false ++ [true] ++ List.replicate (n - 6) false := by
      simp [cs]
    rw [hcs] at hm
    rwa [show (mkEval (List.replicate 4 false ++ [true] ++ List.replicate (n - 6) false) (1, 1)).1 +
        (mkEval (List.replicate 4 false ++ [true] ++ List.replicate (n - 6) false) (1, 1)).2 =
        Nat.fib (n + 2) - 3 * Nat.fib (n - 5) by omega] at hm
  -- Witness 4: F(n + 2) - 8 * F(n - 7)  (r = 6, j = n - 8)
  have hw4 : Nat.fib (n + 2) - 8 * Nat.fib (n - 7) ∈ rowValues n := by
    let cs := List.replicate 5 false ++ [true] ++ List.replicate (n - 8) false
    have hm := mem_rowValues_of_mkEval cs
    have hcl : cs.length + 2 = n := by simp [cs]; omega
    rw [hcl] at hm
    have heq := mkEval_one_K 6 (n - 8)
    dsimp only at heq
    rw [show 6 + (n - 8) + 4 = n + 2 by omega, show n - 8 + 1 = n - 7 by omega,
      show Nat.fib 6 = 8 by decide] at heq
    have hcs : false :: cs = List.replicate 6 false ++ [true] ++ List.replicate (n - 8) false := by
      simp [cs]
    rw [hcs] at hm
    rwa [show (mkEval (List.replicate 6 false ++ [true] ++ List.replicate (n - 8) false) (1, 1)).1 +
        (mkEval (List.replicate 6 false ++ [true] ++ List.replicate (n - 8) false) (1, 1)).2 =
        Nat.fib (n + 2) - 8 * Nat.fib (n - 7) by omega] at hm
  apply a_eq_of_top4 hw1 hw2 hw3 hw4 (by omega) (by omega) (by omega)
  intro x hx
  have hns : n = (n - 1) + 1 := by omega
  rw [hns] at hx
  rcases rowValues_succ_cases hx with hprev | ⟨w, hlen, rfl⟩
  · left
    have hle := rowValues_le_fib (n - 1) x hprev
    rw [show n - 1 + 2 = n + 1 by omega] at hle
    omega
  · cases w with
    | nil => simp at hlen; omega
    | cons b0 bs =>
      rw [evalWord_sum_eq_mkEval]
      exact mkEval_all_le_or_top3 hn (toMK b0 bs) (by rw [toMK_length]; simp at hlen; omega)

/-! ### Section 6: Fast binary-tree certificate for `n = 3..11` -/

private def allLeOrIn (v1 v2 v3 v4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b =>
    (a ≤ v4 || a == v1 || a == v2 || a == v3) && (b ≤ v4 || b == v1 || b == v2 || b == v3)
  | d + 1, a, b =>
    allLeOrIn v1 v2 v3 v4 d a (a + b) && allLeOrIn v1 v2 v3 v4 d (a + b) b

private lemma allLeOrIn_sound (v1 v2 v3 v4 : ℕ) (w : List Bool) (a b : ℕ)
    (h : allLeOrIn v1 v2 v3 v4 w.length a b = true) :
    let p := w.foldl (fun q c => step c q) (a, b)
    (p.1 ≤ v4 ∨ p.1 = v1 ∨ p.1 = v2 ∨ p.1 = v3) ∧
    (p.2 ≤ v4 ∨ p.2 = v1 ∨ p.2 = v2 ∨ p.2 = v3) := by
  induction w generalizing a b with
  | nil =>
    simp only [List.length_nil, allLeOrIn, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    simpa [or_assoc] using h
  | cons c cs ih =>
    simp only [List.length_cons, allLeOrIn, Bool.and_eq_true] at h
    cases c with
    | false => simpa [List.foldl_cons, step] using ih a (a + b) h.1
    | true => simpa [List.foldl_cons, step] using ih (a + b) b h.2

private lemma rowValues_all_of_allLeOrIn (n v1 v2 v3 v4 : ℕ)
    (h : allLeOrIn v1 v2 v3 v4 n 1 1 = true) :
    ∀ x ∈ rowValues n, x ≤ v4 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by
  intro x hx
  simp only [rowValues, Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
  by_cases htop : k = 2 ^ (n + 1)
  · subst htop
    have hk' : 2 ^ n ≤ 2 ^ (n + 1) - 1 ∧ 2 ^ (n + 1) - 1 < 2 ^ (n + 1) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    obtain ⟨w, hlen, hidx⟩ := exists_word_of_idx n (2 ^ (n + 1) - 1) hk'.1 hk'.2
    have hs := congrArg Prod.snd (stern_idxWord w)
    dsimp only at hs
    rw [hidx, show 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) by
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega] at hs
    rw [hs]
    exact (allLeOrIn_sound v1 v2 v3 v4 w 1 1 (hlen.symm ▸ h)).2
  · obtain ⟨w, hlen, hidx⟩ := exists_word_of_idx n k hk1 (by omega)
    have hs := congrArg Prod.fst (stern_idxWord w)
    dsimp only at hs
    rw [hidx] at hs
    rw [hs]
    exact (allLeOrIn_sound v1 v2 v3 v4 w 1 1 (hlen.symm ▸ h)).1

private lemma a_eq_cert (n v1 v2 v3 v4 : ℕ)
    (w1 w2 w3 w4 : List Bool) (s1 s2 s3 s4 : Bool)
    (hl1 : w1.length = n) (hl2 : w2.length = n) (hl3 : w3.length = n) (hl4 : w4.length = n)
    (hv1 : (if s1 then (evalWord w1).2 else (evalWord w1).1) = v1)
    (hv2 : (if s2 then (evalWord w2).2 else (evalWord w2).1) = v2)
    (hv3 : (if s3 then (evalWord w3).2 else (evalWord w3).1) = v3)
    (hv4 : (if s4 then (evalWord w4).2 else (evalWord w4).1) = v4)
    (ho1 : v2 < v1) (ho2 : v3 < v2) (ho3 : v4 < v3)
    (hall : allLeOrIn v1 v2 v3 v4 n 1 1 = true) :
    a n = v4 := by
  have mkMem : ∀ (w : List Bool) (s : Bool) (v : ℕ), w.length = n →
      (if s then (evalWord w).2 else (evalWord w).1) = v → v ∈ rowValues n := by
    intro w s v hl hv
    subst hl; subst hv
    cases s
    · exact mem_rowValues_of_word_fst w
    · exact mem_rowValues_of_word_snd w
  exact a_eq_of_top4 (mkMem w1 s1 v1 hl1 hv1) (mkMem w2 s2 v2 hl2 hv2)
    (mkMem w3 s3 v3 hl3 hv3) (mkMem w4 s4 v4 hl4 hv4)
    ho1 ho2 ho3 (rowValues_all_of_allLeOrIn n v1 v2 v3 v4 hall)

private lemma a_3 : a 3 = 2 :=
  a_eq_cert 3 5 4 3 2
    [true, false, false] [false, false, false] [false, true, false] [true, false, false]
    true true false false
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_4 : a 4 = 4 :=
  a_eq_cert 4 8 7 5 4
    [false, true, false, false] [true, false, false, false]
    [false, false, false, false] [false, false, true, false]
    true true true false
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_5 : a 5 = 10 :=
  a_eq_cert 5 13 12 11 10
    [true, false, true, false, false] [false, true, true, false, false]
    [false, true, false, false, false] [true, true, false, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_6 : a 6 = 17 :=
  a_eq_cert 6 21 19 18 17
    [false, true, false, true, false, false] [true, false, false, true, false, false]
    [true, false, true, false, false, false] [false, true, true, false, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_7 : a 7 = 29 :=
  a_eq_cert 7 34 31 30 29
    [true, false, true, false, true, false, false]
    [false, true, true, false, true, false, false]
    [false, true, false, false, true, false, false]
    [false, true, false, true, false, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_8 : a 8 = 47 :=
  a_eq_cert 8 55 50 49 47
    [false, true, false, true, false, true, false, false]
    [true, false, false, true, false, true, false, false]
    [true, false, true, false, false, true, false, false]
    [true, false, true, false, true, false, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_9 : a 9 = 79 :=
  a_eq_cert 9 89 81 80 79
    [true, false, true, false, true, false, true, false, false]
    [false, true, true, false, true, false, true, false, false]
    [false, true, false, true, true, false, true, false, false]
    [false, true, false, true, false, false, true, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_10 : a 10 = 128 :=
  a_eq_cert 10 144 131 129 128
    [false, true, false, true, false, true, false, true, false, false]
    [true, false, false, true, false, true, false, true, false, false]
    [true, false, true, false, false, true, false, true, false, false]
    [true, false, true, false, true, false, false, true, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_11 : a 11 = 208 :=
  a_eq_cert 11 233 212 209 208
    [true, false, true, false, true, false, true, false, true, false, false]
    [false, true, true, false, true, false, true, false, true, false, false]
    [false, true, false, true, true, false, true, false, true, false, false]
    [false, true, false, true, false, false, true, false, true, false, false]
    true true true true
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)

private lemma a_12 : a 12 = 337 := by
  rw [a_eq_general (by omega)]
  decide

private lemma a_13 : a 13 = 546 := by
  rw [a_eq_general (by omega)]
  decide

private lemma a_rec {k : ℕ} (hk : 11 ≤ k) : a (k + 3) = a (k + 2) + a (k + 1) := by
  rw [a_eq_general (by omega), a_eq_general (by omega), a_eq_general (by omega)]
  have h1 : Nat.fib (k + 3 + 2) = Nat.fib (k + 1 + 2) + Nat.fib (k + 2 + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 3 - 7) = Nat.fib (k + 1 - 7) + Nat.fib (k + 2 - 7) := by
    rw [show k + 3 - 7 = (k + 1 - 7) + 2 by omega, show k + 2 - 7 = (k + 1 - 7) + 1 by omega]
    exact Nat.fib_add_two
  have hb1 : 8 * Nat.fib (k + 1 - 7) ≤ Nat.fib (k + 1 + 2) := by
    have he := fib_exp_step (k + 1 - 7)
    rw [show k + 1 + 2 = (k + 1 - 7) + 9 by omega]
    omega
  have hb2 : 8 * Nat.fib (k + 2 - 7) ≤ Nat.fib (k + 2 + 2) := by
    have he := fib_exp_step (k + 2 - 7)
    rw [show k + 2 + 2 = (k + 2 - 7) + 9 by omega]
    omega
  omega

/-! ### Section 7: Formal `PowerSeries ℚ` identity -/

open PowerSeries

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (X * f) = 0 := by
  simp [PowerSeries.coeff_mul]

private lemma coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_sq_mul_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (X ^ 2 * f) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_one (f : PowerSeries ℚ) :
    PowerSeries.coeff 1 (X ^ 2 * f) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_add_two (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 2) (X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ]

private lemma coeff_lit (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c) = if k = 0 then c else 0 := by
  cases k <;> simp

private lemma coeff_c_mul_X_pow (c : ℚ) (d k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c * (X : PowerSeries ℚ) ^ d) = if k = d then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma main_proof :
    (PowerSeries.mk fun k => (a (k + 3) : ℚ)) * (-1 + X + X ^ 2) =
      -2 - 2 * X - 4 * X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - 3 * X ^ 6 - 2 * X ^ 7 - X ^ 8 -
        X ^ 9 - X ^ 10 := by
  set f : PowerSeries ℚ := PowerSeries.mk fun k => (a (k + 3) : ℚ)
  have hf : ∀ k, PowerSeries.coeff k f = (a (k + 3) : ℚ) := fun k => PowerSeries.coeff_mk k _
  have hmul : f * (-1 + X + X ^ 2) = -f + X * f + X ^ 2 * f := by ring
  have hrhs :
      (-2 - 2 * X - 4 * X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - 3 * X ^ 6 - 2 * X ^ 7 - X ^ 8 -
        X ^ 9 - X ^ 10 : PowerSeries ℚ) =
      PowerSeries.C (-2) + PowerSeries.C (-2) * X ^ 1 + PowerSeries.C (-4) * X ^ 2
        + PowerSeries.C (-3) * X ^ 3 + PowerSeries.C (-2) * X ^ 4 + PowerSeries.C (-1) * X ^ 5
        + PowerSeries.C (-3) * X ^ 6 + PowerSeries.C (-2) * X ^ 7 + PowerSeries.C (-1) * X ^ 8
        + PowerSeries.C (-1) * X ^ 9 + PowerSeries.C (-1) * X ^ 10 := by
    simp only [map_neg, map_ofNat, map_one, pow_one]
    ring
  rw [hmul, hrhs]
  ext k
  simp only [map_add, coeff_lit, coeff_c_mul_X_pow]
  rw [map_neg]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · rw [coeff_X_mul_zero, coeff_X_sq_mul_zero, hf]; norm_num [a_3]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_one, hf, hf]; norm_num [a_3, a_4]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_3, a_4, a_5]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_4, a_5, a_6]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_5, a_6, a_7]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_6, a_7, a_8]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_7, a_8, a_9]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_8, a_9, a_10]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_9, a_10, a_11]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_10, a_11, a_12]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]; norm_num [a_11, a_12, a_13]
  · rw [coeff_X_mul_succ, coeff_X_sq_mul_add_two, hf, hf, hf]
    have hrec : a (m + 11 + 3) = a (m + 11 + 2) + a (m + 11 + 1) := a_rec (k := m + 11) (by omega)
    have hrecQ : (a (m + 11 + 3) : ℚ) = (a (m + 11 + 2) : ℚ) + (a (m + 11 + 1) : ℚ) := by
      exact_mod_cast hrec
    have hn0 : ¬ m + 11 = 0 := by omega
    have hn1 : ¬ m + 11 = 1 := by omega
    have hn2 : ¬ m + 11 = 2 := by omega
    have hn3 : ¬ m + 11 = 3 := by omega
    have hn4 : ¬ m + 11 = 4 := by omega
    have hn5 : ¬ m + 11 = 5 := by omega
    have hn6 : ¬ m + 11 = 6 := by omega
    have hn7 : ¬ m + 11 = 7 := by omega
    have hn8 : ¬ m + 11 = 8 := by omega
    have hn9 : ¬ m + 11 = 9 := by omega
    have hn10 : ¬ m + 11 = 10 := by omega
    simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, ↓reduceIte]
    have e1 : m + 10 + 3 = m + 11 + 2 := by omega
    have e2 : m + 9 + 3 = m + 11 + 1 := by omega
    rw [e1, e2, hrecQ]
    ring

end OMA.P_oeis_a244474

theorem OMA.solution : type_of% @OMA.S_oeis_a244474.main :=
  OMA.P_oeis_a244474.main_proof
