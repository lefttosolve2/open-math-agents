import OMAStatements.S_oeis_a235063

/-!
# Proof of OEIS A235063

We prove Ralf Stephan's conjectured recurrence for the simple continued fraction partial quotients
of `α = ∑' i : ℕ, 1 / 2^(2^i + 1)`:
1. Define `v : ℕ → List ℕ` by `v 0 = [2, 4]` and `v (k + 1) = v k ++ [4, 6] ++ (v k).reverse`.
   Using the 2×2 symplectic matrix identity `M([4, 6]) = [5, 1]ᵀ [5, 1] + J` (`J = [[0, -1], [1, 0]]`)
   and `M * J * Mᵀ = J` for `det M = 1`, we prove by induction that
   `[0; 1, 4, v k, 5] = ∑_{i=0}^{k+3} 1 / 2^(2^i)` with exact denominator `2^(2^(k+3))`.
2. Halving via `scaleHalf` (multiplying odd positions by 2 and dividing even positions by 2) yields
   `[0; pref k, 10] = ∑_{i=0}^{k+3} 1 / 2^(2^i + 1) = S_{k+3}`, where `pref k` has length `2^(k+2)`
   and strictly positive integer entries.
3. Since `S_{k+3} < α < S_{k+3} + 1 / 2^(2^(k+4)) < [0; pref k, 1]`, we write `α = [0; pref k, r]`
   with `1 < r < 10`, which implies via `GenContFract.IntFractPair.stream` that `a (i + 1) = (pref k)[i]`
   for all `i < 2^(k+2)`.
4. Identifying `(1 :: 4 :: v k)[s]` with the folded sequence `bSeq s` (`bSeq M = 4`, `bSeq (M+1) = 6`,
   `bSeq s = bSeq (2M + 1 - s)` for `M + 2 ≤ s < 2M`, `M = 2^j ≥ 4`), all modular values mod 8, 16, 32
   and the self-similarity `bSeq (8n) = bSeq (4n) ∧ bSeq (8n+1) = bSeq (4n+1)` follow immediately by
   strong induction on `s`.
-/

namespace OMA.S_oeis_a235063

/-! ### Part 1: 2×2 integer matrices and continued fraction tails -/

private structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

private def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

private def Mat2.trans (X : Mat2) : Mat2 :=
  ⟨X.a, X.c, X.b, X.d⟩

private def Mat2.det (X : Mat2) : ℤ :=
  X.a * X.d - X.b * X.c

private def Mat2.step (x : ℕ) : Mat2 :=
  ⟨(x : ℤ), 1, 1, 0⟩

private def Mat2.ofList : List ℕ → Mat2
  | [] => Mat2.one
  | x :: xs => Mat2.mul (Mat2.step x) (Mat2.ofList xs)

private lemma Mat2.mul_one (X : Mat2) : Mat2.mul X Mat2.one = X := by
  cases X; simp [Mat2.mul, Mat2.one]

private lemma Mat2.one_mul (X : Mat2) : Mat2.mul Mat2.one X = X := by
  cases X; simp [Mat2.mul, Mat2.one]

private lemma Mat2.mul_assoc (X Y Z : Mat2) :
    Mat2.mul (Mat2.mul X Y) Z = Mat2.mul X (Mat2.mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [Mat2.mul, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.trans_mul (X Y : Mat2) :
    (Mat2.mul X Y).trans = Mat2.mul Y.trans X.trans := by
  cases X; cases Y
  simp only [Mat2.mul, Mat2.trans, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.det_mul (X Y : Mat2) : (Mat2.mul X Y).det = X.det * Y.det := by
  cases X; cases Y; simp only [Mat2.mul, Mat2.det]; ring

private lemma Mat2.ofList_append (l₁ l₂ : List ℕ) :
    Mat2.ofList (l₁ ++ l₂) = Mat2.mul (Mat2.ofList l₁) (Mat2.ofList l₂) := by
  induction l₁ with
  | nil => simp [Mat2.ofList, Mat2.one_mul]
  | cons x xs ih =>
    simp only [List.cons_append, Mat2.ofList, ih, Mat2.mul_assoc]

private lemma Mat2.ofList_reverse (l : List ℕ) :
    Mat2.ofList l.reverse = (Mat2.ofList l).trans := by
  induction l with
  | nil => simp [Mat2.ofList, Mat2.one, Mat2.trans]
  | cons x xs ih =>
    rw [List.reverse_cons, Mat2.ofList_append, ih]
    simp only [Mat2.ofList, Mat2.mul_one]
    rw [Mat2.trans_mul]
    have hstep : (Mat2.step x).trans = Mat2.step x := by simp [Mat2.step, Mat2.trans]
    rw [hstep]

private lemma Mat2.det_ofList (l : List ℕ) :
    (Mat2.ofList l).det = (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [Mat2.ofList, Mat2.one, Mat2.det]
  | cons x xs ih =>
    simp only [Mat2.ofList, Mat2.det_mul, ih, List.length_cons, pow_succ']
    have hstep : (Mat2.step x).det = -1 := by simp [Mat2.step, Mat2.det]
    rw [hstep]

private lemma Mat2.ofList_nonneg (l : List ℕ) :
    0 ≤ (Mat2.ofList l).a ∧ 0 ≤ (Mat2.ofList l).b ∧
    0 ≤ (Mat2.ofList l).c ∧ 0 ≤ (Mat2.ofList l).d := by
  induction l with
  | nil => simp [Mat2.ofList, Mat2.one]
  | cons x xs ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    simp only [Mat2.ofList, Mat2.mul, Mat2.step, zero_mul, add_zero]
    refine ⟨by positivity, by positivity, by linarith, by linarith⟩

private lemma Mat2.ofList_a_pos (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ (Mat2.ofList l).a := by
  induction l with
  | nil => simp [Mat2.ofList, Mat2.one]
  | cons x xs ih =>
    have hx : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hl x (by simp)
    have hxs := ih (fun y hy => hl y (by simp [hy]))
    have hnn := Mat2.ofList_nonneg xs
    simp only [Mat2.ofList, Mat2.mul, Mat2.step, zero_mul, add_zero]
    nlinarith

private lemma Mat2.ofList_pos_le (l : List ℕ) (hne : l ≠ []) (hl : ∀ x ∈ l, 1 ≤ x) :
    (Mat2.ofList l).b ≤ (Mat2.ofList l).a ∧
    (Mat2.ofList l).d ≤ (Mat2.ofList l).c := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hx : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hl x (by simp)
    cases xs with
    | nil =>
      simp only [Mat2.ofList, Mat2.one, Mat2.mul, Mat2.step]
      omega
    | cons y ys =>
      have hxs := ih (List.cons_ne_nil y ys) (fun z hz => hl z (by simp [hz]))
      change (Mat2.mul (Mat2.step x) (Mat2.ofList (y :: ys))).b ≤
          (Mat2.mul (Mat2.step x) (Mat2.ofList (y :: ys))).a ∧
        (Mat2.mul (Mat2.step x) (Mat2.ofList (y :: ys))).d ≤
          (Mat2.mul (Mat2.step x) (Mat2.ofList (y :: ys))).c
      simp only [Mat2.mul, Mat2.step, zero_mul, add_zero]
      refine ⟨by nlinarith, by linarith⟩

private lemma Mat2.ofList_zero_cons_bounds (l : List ℕ) (hne : l ≠ []) (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ (Mat2.ofList (0 :: l)).c ∧
    0 ≤ (Mat2.ofList (0 :: l)).d ∧
    (Mat2.ofList (0 :: l)).d ≤ (Mat2.ofList (0 :: l)).c := by
  have ha := Mat2.ofList_a_pos l hl
  have h1 := Mat2.ofList_pos_le l hne hl
  have h2 := Mat2.ofList_nonneg l
  simp only [Mat2.ofList, Mat2.mul, Mat2.step, Nat.cast_zero, zero_mul, zero_add, add_zero]
  exact ⟨by linarith, by linarith [h2.2.1], by linarith [h1.1]⟩

private noncomputable def cfTail : List ℕ → ℝ → ℝ
  | [], r => r
  | x :: xs, r => (x : ℝ) + (cfTail xs r)⁻¹

private lemma cfTail_pos_of_pos (l : List ℕ) (r : ℝ) (hr : 0 < r) :
    (∀ x ∈ l, 1 ≤ x) → 0 < cfTail l r := by
  induction l with
  | nil => intro _; exact hr
  | cons x xs ih =>
    intro h
    have hx : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h x (by simp)
    have hxs : 0 < cfTail xs r := ih (fun y hy => h y (by simp [hy]))
    unfold cfTail
    positivity

private lemma cfTail_gt_one_of_pos (l : List ℕ) (r : ℝ) (hr : 1 < r) (h : ∀ x ∈ l, 1 ≤ x) :
    1 < cfTail l r := by
  cases l with
  | nil => exact hr
  | cons x xs =>
    have hx : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h x (by simp)
    have hxs : 0 < cfTail xs r := cfTail_pos_of_pos xs r (by linarith) (fun y hy => h y (by simp [hy]))
    unfold cfTail
    have hinv : 0 < (cfTail xs r)⁻¹ := inv_pos.mpr hxs
    linarith

private lemma cfTail_eq_mat (l : List ℕ) (r : ℝ) (hr : 0 < r) (hl : ∀ x ∈ l.tail, 1 ≤ x) :
    cfTail l r =
      (((Mat2.ofList l).a : ℝ) * r + ((Mat2.ofList l).b : ℝ)) /
      (((Mat2.ofList l).c : ℝ) * r + ((Mat2.ofList l).d : ℝ)) := by
  cases l with
  | nil =>
    simp [cfTail, Mat2.ofList, Mat2.one]
  | cons x0 xs =>
    have hxs : ∀ y ∈ xs, 1 ≤ y := hl
    have hstep : ∀ (ys : List ℕ), (∀ y ∈ ys, 1 ≤ y) →
        cfTail ys r =
          (((Mat2.ofList ys).a : ℝ) * r + ((Mat2.ofList ys).b : ℝ)) /
          (((Mat2.ofList ys).c : ℝ) * r + ((Mat2.ofList ys).d : ℝ)) := by
      intro ys
      induction ys with
      | nil => intro _; simp [cfTail, Mat2.ofList, Mat2.one]
      | cons y zs ih =>
        intro hyz
        have hzs := ih (fun z hz => hyz z (by simp [hz]))
        have hpos : 0 < cfTail zs r := cfTail_pos_of_pos zs r hr (fun z hz => hyz z (by simp [hz]))
        have hnn := Mat2.ofList_nonneg zs
        have hle := Mat2.ofList_a_pos zs (fun z hz => hyz z (by simp [hz]))
        have ha : (1 : ℝ) ≤ ((Mat2.ofList zs).a : ℝ) := by exact_mod_cast hle
        have hb : (0 : ℝ) ≤ ((Mat2.ofList zs).b : ℝ) := by exact_mod_cast hnn.2.1
        have hc : (0 : ℝ) ≤ ((Mat2.ofList zs).c : ℝ) := by exact_mod_cast hnn.2.2.1
        have hd : (0 : ℝ) ≤ ((Mat2.ofList zs).d : ℝ) := by exact_mod_cast hnn.2.2.2
        have hnum : 0 < ((Mat2.ofList zs).a : ℝ) * r + ((Mat2.ofList zs).b : ℝ) := by nlinarith
        have hden : 0 < ((Mat2.ofList zs).c : ℝ) * r + ((Mat2.ofList zs).d : ℝ) := by
          rw [hzs] at hpos
          by_contra hle0
          push Not at hle0
          have heq0 : ((Mat2.ofList zs).c : ℝ) * r + ((Mat2.ofList zs).d : ℝ) = 0 := by nlinarith
          rw [heq0, div_zero] at hpos
          exact lt_irrefl 0 hpos
        simp only [cfTail, Mat2.ofList, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero]
        rw [hzs, inv_div]
        push_cast
        field_simp [ne_of_gt hnum, ne_of_gt hden]
        ring
    have hxs_eq := hstep xs hxs
    have hpos : 0 < cfTail xs r := cfTail_pos_of_pos xs r hr hxs
    have hnn := Mat2.ofList_nonneg xs
    have hle := Mat2.ofList_a_pos xs hxs
    have ha : (1 : ℝ) ≤ ((Mat2.ofList xs).a : ℝ) := by exact_mod_cast hle
    have hb : (0 : ℝ) ≤ ((Mat2.ofList xs).b : ℝ) := by exact_mod_cast hnn.2.1
    have hnum : 0 < ((Mat2.ofList xs).a : ℝ) * r + ((Mat2.ofList xs).b : ℝ) := by nlinarith
    simp only [cfTail, Mat2.ofList, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero]
    rw [hxs_eq, inv_div]
    push_cast
    field_simp [ne_of_gt hnum]
    ring

private lemma cfTail_eq_mat_append (l : List ℕ) (t : ℕ) (ht : 1 ≤ t) (hl : ∀ x ∈ l.tail, 1 ≤ x) :
    cfTail l (t : ℝ) =
      ((Mat2.ofList (l ++ [t])).a : ℝ) / ((Mat2.ofList (l ++ [t])).c : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rw [cfTail_eq_mat l (t : ℝ) ht_pos hl, Mat2.ofList_append]
  simp only [Mat2.ofList, Mat2.one, Mat2.mul, Mat2.step]
  push_cast
  ring

private lemma stream_cfTail (l : List ℕ) (r : ℝ) (hr : 1 < r) (hl : ∀ x ∈ l.tail, 1 ≤ x) :
    ∀ i (hi : i < l.length),
      ∃ fr : ℝ, GenContFract.IntFractPair.stream (cfTail l r) i = some ⟨(l[i] : ℤ), fr⟩ := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    have hxs : ∀ y ∈ xs, 1 ≤ y := hl
    have hgt1 : 1 < cfTail xs r := cfTail_gt_one_of_pos xs r hr hxs
    have hinv_pos : 0 < (cfTail xs r)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt1 : (cfTail xs r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    have hfl : ⌊(x : ℝ) + (cfTail xs r)⁻¹⌋ = (x : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract ((x : ℝ) + (cfTail xs r)⁻¹) = (cfTail xs r)⁻¹ := by
      rw [Int.fract, hfl]
      push_cast
      ring
    cases i with
    | zero =>
      refine ⟨(cfTail xs r)⁻¹, ?_⟩
      simp only [cfTail, GenContFract.IntFractPair.stream_zero, GenContFract.IntFractPair.of,
        List.getElem_cons_zero]
      rw [hfl, hfr]
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hne : Int.fract ((x : ℝ) + (cfTail xs r)⁻¹) ≠ 0 := by rw [hfr]; exact ne_of_gt hinv_pos
      simp only [cfTail, List.getElem_cons_succ]
      rw [GenContFract.IntFractPair.stream_succ hne, hfr, inv_inv]
      exact ih (fun y hy => hxs y (List.mem_of_mem_tail hy)) j hj

/-! ### Part 2: Symplectic folding for `T_{k+3} = ∑_{i=0}^{k+3} 1 / 2^(2^i)` -/

private def vList : ℕ → List ℕ
  | 0 => [2, 4]
  | k + 1 => vList k ++ [4, 6] ++ (vList k).reverse

private lemma vList_length (k : ℕ) : (vList k).length = 2 ^ (k + 2) - 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [vList, List.length_append, List.length_reverse, List.length_cons, List.length_nil, ih]
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    omega

private lemma vList_length_even (k : ℕ) : Even (vList k).length := by
  rw [vList_length]
  refine ⟨2 ^ (k + 1) - 1, ?_⟩
  have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
  omega

private lemma vList_mem_even_pos (k : ℕ) : ∀ x ∈ vList k, 2 ∣ x ∧ 2 ≤ x := by
  induction k with
  | zero =>
    intro x hx
    simp only [vList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  | succ k ih =>
    intro x hx
    simp only [vList, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | (rfl | rfl)) | h
    · exact ih x h
    · omega
    · omega
    · exact ih x h

private lemma mat_vList_det (k : ℕ) : (Mat2.ofList (vList k)).det = 1 := by
  rw [Mat2.det_ofList]
  exact Even.neg_one_pow (vList_length_even k)

private def Pmat (k : ℕ) : Mat2 :=
  Mat2.ofList ([0, 1, 4] ++ vList k ++ [5])

private lemma Pmat_zero : (Pmat 0).a = 209 ∧ (Pmat 0).c = 256 := by
  decide

private lemma Pmat_step (k : ℕ) :
    (Pmat (k + 1)).a = (Pmat k).a * (Pmat k).c + 1 ∧
    (Pmat (k + 1)).c = (Pmat k).c * (Pmat k).c := by
  have hdet : (Mat2.ofList (vList k)).det = 1 := mat_vList_det k
  set M := Mat2.ofList (vList k)
  have hMdet : M.a * M.d - M.b * M.c = 1 := hdet
  have hPk : Pmat k = Mat2.mul (Mat2.mul (Mat2.ofList [0, 1, 4]) M) (Mat2.ofList [5]) := by
    unfold Pmat
    rw [Mat2.ofList_append, Mat2.ofList_append]
  have hPk1 : Pmat (k + 1) =
      Mat2.mul (Mat2.mul (Mat2.ofList [0, 1, 4])
        (Mat2.mul (Mat2.mul M (Mat2.ofList [4, 6])) M.trans)) (Mat2.ofList [5]) := by
    unfold Pmat vList
    rw [Mat2.ofList_append, Mat2.ofList_append, Mat2.ofList_append, Mat2.ofList_append,
      Mat2.ofList_reverse]
  have hA0 : Mat2.ofList [0, 1, 4] = ⟨4, 1, 5, 1⟩ := by decide
  have hC0 : Mat2.ofList [4, 6] = ⟨25, 4, 6, 1⟩ := by decide
  have hB0 : Mat2.ofList [5] = ⟨5, 1, 1, 0⟩ := by decide
  rw [hPk, hPk1, hA0, hC0, hB0]
  have hMdet' : M.a * M.d - M.b * M.c = 1 := hMdet
  generalize hM_eq : M = M0 at hMdet' ⊢
  cases M0 with
  | mk ma mb mc md =>
    dsimp only [Mat2.mul, Mat2.trans] at hMdet' ⊢
    constructor
    · linear_combination hMdet'
    · ring

private lemma Pmat_formula (k : ℕ) :
    (Pmat k).c = (2 : ℤ) ^ (2 ^ (k + 3)) ∧
    ((Pmat k).a : ℝ) / ((Pmat k).c : ℝ) =
      ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i) := by
  induction k with
  | zero =>
    have h0 := Pmat_zero
    refine ⟨by rw [h0.2]; norm_num, ?_⟩
    rw [h0.1, h0.2]
    simp [Finset.sum_range_succ]
    norm_num
  | succ k ih =>
    have hst := Pmat_step k
    have hc : (Pmat (k + 1)).c = (2 : ℤ) ^ (2 ^ (k + 1 + 3)) := by
      rw [hst.2, ih.1, ← pow_add]
      congr 1
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; ring
    refine ⟨hc, ?_⟩
    rw [Finset.sum_range_succ, ← ih.2, hst.1, hst.2]
    have hc_ne : ((Pmat k).c : ℝ) ≠ 0 := by
      rw [ih.1]; push_cast; positivity
    push_cast
    rw [ih.1]
    have hpow : ((2 : ℝ) ^ (2 ^ (k + 3))) * ((2 : ℝ) ^ (2 ^ (k + 3))) =
        (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [← pow_add]; congr 1
      rw [show k + 4 = (k + 3) + 1 by omega, pow_succ']; ring
    push_cast at hc_ne ⊢
    have hpow' : ((2 : ℝ) ^ (2 ^ (k + 3))) ^ 2 = (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [sq, hpow]
    calc (((Pmat k).a : ℝ) * (2 : ℝ) ^ 2 ^ (k + 3) + 1) /
          ((2 : ℝ) ^ 2 ^ (k + 3) * (2 : ℝ) ^ 2 ^ (k + 3))
        = ((Pmat k).a : ℝ) / (2 : ℝ) ^ 2 ^ (k + 3) +
          1 / ((2 : ℝ) ^ 2 ^ (k + 3) * (2 : ℝ) ^ 2 ^ (k + 3)) := by
          field_simp [hc_ne]
      _ = ((Pmat k).a : ℝ) / (2 : ℝ) ^ 2 ^ (k + 3) + 1 / (2 : ℝ) ^ 2 ^ (k + 4) := by
          rw [hpow]

/-! ### Part 3: Halving via `scaleHalf` and prefix stabilization for `alpha` -/

private def scaleHalf : Bool → List ℕ → List ℕ
  | _, [] => []
  | true, x :: xs => (2 * x) :: scaleHalf false xs
  | false, x :: xs => (x / 2) :: scaleHalf true xs

private lemma scaleHalf_length (b : Bool) (l : List ℕ) : (scaleHalf b l).length = l.length := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp [scaleHalf, ih]

-- Clean two-step induction on pairs of elements!
private lemma cfTail_scaleHalf_even_len :
    ∀ (l : List ℕ) (r : ℝ),
      0 < r →
      Even l.length →
      (∀ x ∈ l, 1 ≤ x) →
      (∀ i (hi : 2 * i + 1 < l.length), 2 ∣ l[2 * i + 1]) →
      cfTail (scaleHalf true l) (2 * r) = 2 * cfTail l r := by
  intro l
  match l with
  | [] =>
    intro r _ _ _ _; simp [scaleHalf, cfTail]
  | [_] =>
    intro r _ hev _ _
    rcases hev with ⟨m, hm⟩
    simp at hm
    omega
  | x :: y :: xs =>
    intro r hr hev hpos hdvd
    have hev' : Even xs.length := by
      rcases hev with ⟨m, hm⟩
      simp only [List.length_cons] at hm
      exact ⟨m - 1, by omega⟩
    have hpos' : ∀ z ∈ xs, 1 ≤ z := fun z hz => hpos z (by simp [hz])
    have hdvd' : ∀ i (hi : 2 * i + 1 < xs.length), 2 ∣ xs[2 * i + 1] := by
      intro i hi
      have hi' : 2 * (i + 1) + 1 < (x :: y :: xs).length := by simp; omega
      simpa [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega] using hdvd (i + 1) hi'
    have hy_even : 2 ∣ y := by
      have h0 : 2 * 0 + 1 < (x :: y :: xs).length := by simp
      simpa using hdvd 0 h0
    have hy_real : ((y / 2 : ℕ) : ℝ) = (y : ℝ) / 2 := by
      rcases hy_even with ⟨m, rfl⟩
      simp
    have ih := cfTail_scaleHalf_even_len xs r hr hev' hpos' hdvd'
    have hxs_pos : 0 < cfTail xs r := cfTail_pos_of_pos xs r hr hpos'
    have hy_pos : (0 : ℝ) < (y : ℝ) := by
      have : 1 ≤ y := hpos y (by simp)
      exact_mod_cast (by omega : 0 < y)
    have hdenom : 0 < (y : ℝ) + (cfTail xs r)⁻¹ := by positivity
    simp only [scaleHalf, cfTail]
    rw [ih, hy_real]
    push_cast
    field_simp [ne_of_gt hxs_pos, ne_of_gt hdenom]

private def pref (k : ℕ) : List ℕ :=
  scaleHalf true (1 :: 4 :: vList k)

private lemma pref_length (k : ℕ) : (pref k).length = 2 ^ (k + 2) := by
  unfold pref
  rw [scaleHalf_length]
  simp only [List.length_cons, vList_length]
  have h4 : 4 ≤ 2 ^ (k + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

private lemma pref_all_pos (k : ℕ) : ∀ x ∈ pref k, 1 ≤ x := by
  have hv := vList_mem_even_pos k
  have haux : ∀ (b : Bool) (l : List ℕ),
      (∀ x ∈ l, (b = true → 1 ≤ x) ∧ (b = false → 2 ≤ x)) →
      (∀ x ∈ l, 1 ≤ x) →
      (∀ x ∈ l.tail, 2 ≤ x) →
      ∀ y ∈ scaleHalf b l, 1 ≤ y := by
    intro b l
    induction l generalizing b with
    | nil => intro _ _ _ y hy; cases b <;> simp [scaleHalf] at hy
    | cons x xs ih =>
      intro h1 h2 h3 y hy
      cases b
      · simp only [scaleHalf, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have hx2 : 2 ≤ x := (h1 x (by simp)).2 rfl
          omega
        · refine ih true ?_ (fun z hz => h2 z (by simp [hz])) ?_ y hy'
          · intro z hz
            exact ⟨fun _ => h2 z (by simp [hz]), fun hc => Bool.noConfusion hc⟩
          · intro z hz
            exact h3 z (List.mem_of_mem_tail hz)
      · simp only [scaleHalf, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have hx1 : 1 ≤ x := h2 x (by simp)
          omega
        · refine ih false ?_ (fun z hz => h2 z (by simp [hz])) ?_ y hy'
          · intro z hz
            exact ⟨fun hc => Bool.noConfusion hc, fun _ => h3 z hz⟩
          · intro z hz
            exact h3 z (List.mem_of_mem_tail hz)
  refine haux true (1 :: 4 :: vList k) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨fun _ => by omega, fun hc => Bool.noConfusion hc⟩
    · exact ⟨fun _ => by omega, fun hc => Bool.noConfusion hc⟩
    · exact ⟨fun _ => by have := (hv x hx).2; omega, fun hc => Bool.noConfusion hc⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := (hv x hx).2; omega
  · intro x hx
    simp only [List.tail_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact (hv x hx).2

private lemma cfTail_pref_ten (k : ℕ) :
    cfTail (0 :: pref k) 10 =
      ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1) := by
  have hev : Even (1 :: 4 :: vList k).length := by
    simp only [List.length_cons, vList_length]
    refine ⟨2 ^ (k + 1), ?_⟩
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
    omega
  have hpos : ∀ x ∈ (1 :: 4 :: vList k), 1 ≤ x := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := (vList_mem_even_pos k x hx).2; omega
  have hdvd : ∀ i (hi : 2 * i + 1 < (1 :: 4 :: vList k).length),
      2 ∣ (1 :: 4 :: vList k)[2 * i + 1] := by
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : 2 * j + 1 < (vList k).length := by simp at hi; omega
      have hmem : (vList k)[2 * j + 1] ∈ vList k := List.getElem_mem hj
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using (vList_mem_even_pos k _ hmem).1
  have hhalf := cfTail_scaleHalf_even_len (1 :: 4 :: vList k) 5 (by norm_num) hev hpos hdvd
  have hten : (10 : ℝ) = 2 * 5 := by norm_num
  have htail_pos : 0 < cfTail (1 :: 4 :: vList k) 5 := cfTail_pos_of_pos _ 5 (by norm_num) hpos
  have hcf0 : cfTail (0 :: pref k) 10 = cfTail (0 :: 1 :: 4 :: vList k) 5 / 2 := by
    rw [show cfTail (0 :: pref k) 10 = ((0 : ℕ) : ℝ) + (cfTail (pref k) 10)⁻¹ from rfl,
      show cfTail (0 :: 1 :: 4 :: vList k) 5 = ((0 : ℕ) : ℝ) + (cfTail (1 :: 4 :: vList k) 5)⁻¹ from rfl]
    unfold pref
    rw [hten, hhalf, Nat.cast_zero, zero_add, zero_add, mul_inv]
    ring
  rw [hcf0]
  have hmat := cfTail_eq_mat_append (0 :: 1 :: 4 :: vList k) 5 (by omega) hpos
  have hlist_eq : (0 :: 1 :: 4 :: vList k) ++ [5] = [0, 1, 4] ++ vList k ++ [5] := rfl
  rw [hlist_eq] at hmat
  have hform := (Pmat_formula k).2
  unfold Pmat at hform
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h5] at hmat
  rw [hmat, hform, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_div, ← pow_succ]

private lemma summable_alpha : Summable (fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (summable_geometric_two)
  rw [one_div, one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
  have hi : i ≤ 2 ^ i + 1 := by
    have := Nat.lt_two_pow_self (n := i); omega
  exact pow_le_pow_right₀ (by norm_num) hi

private lemma alpha_bounds (k : ℕ) :
    ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1) < alpha ∧
    alpha < (∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)) +
      (1 : ℝ) / (2 : ℝ) ^ (2 ^ (k + 4)) := by
  have hsplit := summable_alpha.sum_add_tsum_nat_add (k + 4)
  change (∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)) +
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (j + (k + 4)) + 1) = alpha at hsplit
  have htail_summ : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ (j + (k + 4)) + 1)) :=
    (summable_nat_add_iff (f := fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1)) (k + 4)).mpr summable_alpha
  refine ⟨?_, ?_⟩
  · rw [← hsplit]
    have h0 : 0 < (1 : ℝ) / (2 : ℝ) ^ (2 ^ (0 + (k + 4)) + 1) := by positivity
    have hle : (1 : ℝ) / (2 : ℝ) ^ (2 ^ (0 + (k + 4)) + 1) ≤
        ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (j + (k + 4)) + 1) :=
      htail_summ.le_tsum 0 (fun j _ => by positivity)
    linarith
  · rw [← hsplit]
    suffices hlt : ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (j + (k + 4)) + 1) <
        (1 : ℝ) / (2 : ℝ) ^ (2 ^ (k + 4)) by linarith
    set c : ℝ := (1 : ℝ) / (2 : ℝ) ^ (2 ^ (k + 4) + 1)
    have hgeom_summ : Summable (fun j : ℕ => c * (1 / 2 : ℝ) ^ j) :=
      summable_geometric_two.mul_left c
    have hgeom_val : ∑' j : ℕ, c * (1 / 2 : ℝ) ^ j = (1 : ℝ) / (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [tsum_mul_left, tsum_geometric_two]
      dsimp only [c]
      rw [pow_succ]
      ring
    rw [← hgeom_val]
    refine htail_summ.tsum_lt_tsum (i := 1) (fun j => ?_) ?_ hgeom_summ
    · dsimp only [c]
      rw [show (1 / 2 : ℝ) ^ j = (1 : ℝ) / (2 : ℝ) ^ j by simp [one_div],
        div_mul_div_comm, mul_one, ← pow_add, one_div, one_div,
        inv_le_inv₀ (by positivity) (by positivity)]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hj : j ≤ 2 ^ j - 1 := by
        have := Nat.lt_two_pow_self (n := j); omega
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ (k + 4) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (j + (k + 4)) = 2 ^ j * 2 ^ (k + 4) := pow_add 2 j (k + 4)
      have hmul : 2 ^ (k + 4) + j ≤ 2 ^ j * 2 ^ (k + 4) := by
        have : 1 * 2 ^ (k + 4) + (2 ^ j - 1) * 1 ≤ 1 * 2 ^ (k + 4) + (2 ^ j - 1) * 2 ^ (k + 4) := by
          gcongr
        have heq : 1 * 2 ^ (k + 4) + (2 ^ j - 1) * 2 ^ (k + 4) = 2 ^ j * 2 ^ (k + 4) := by
          rw [← add_mul]; congr 1; omega
        omega
      omega
    · dsimp only [c]
      rw [pow_one, div_mul_div_comm, mul_one, ← pow_succ, one_div, one_div,
        inv_lt_inv₀ (by positivity) (by positivity)]
      refine pow_lt_pow_right₀ (by norm_num) ?_
      have h16 : 16 ≤ 2 ^ (k + 4) := by
        have : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpow : 2 ^ (1 + (k + 4)) = 2 * 2 ^ (k + 4) := by rw [pow_add, pow_one]
      omega

private lemma a_eq_pref (k : ℕ) :
    ∀ i (hi : i < 2 ^ (k + 2)), a (i + 1) = (pref k)[i]'(by rw [pref_length]; exact hi) := by
  set M := Mat2.ofList (0 :: pref k)
  have hpos := pref_all_pos k
  have hlen : (0 :: pref k).length = 2 ^ (k + 2) + 1 := by
    simp [pref_length]
  have hdet : M.b * M.c - M.a * M.d = 1 := by
    have hd := Mat2.det_ofList (0 :: pref k)
    change M.a * M.d - M.b * M.c = (-1 : ℤ) ^ (0 :: pref k).length at hd
    rw [hlen] at hd
    have hev : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring⟩
    rw [pow_succ, Even.neg_one_pow hev] at hd
    linarith
  have hpref_ne : pref k ≠ [] := by
    intro hnil
    have hlen0 := pref_length k
    rw [hnil] at hlen0
    have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    simp at hlen0; omega
  have hcd := Mat2.ofList_zero_cons_bounds (pref k) hpref_ne hpos
  have hnn := Mat2.ofList_nonneg (0 :: pref k)
  -- Show 10 * M.c + M.d ≤ 2 ^ (2 ^ (k + 3) + 1) by coprimality
  have hden_le : (10 * M.c + M.d : ℤ) ≤ (2 : ℤ) ^ (2 ^ (k + 3) + 1) := by
    have hf10_mat : cfTail (0 :: pref k) 10 =
        ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) :=
      cfTail_eq_mat (0 :: pref k) 10 (by norm_num) hpos
    have hf10_sum := cfTail_pref_ten k
    -- Also S_{k+3} = (Pmat k).a / (2 * (Pmat k).c)
    have hP := Pmat_formula k
    have hS_eq : ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1) =
        ((Pmat k).a : ℝ) / ((2 : ℝ) ^ (2 ^ (k + 3) + 1)) := by
      have h1 := hP.2
      rw [hP.1] at h1
      push_cast at h1
      have h2 : (∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i)) / 2 =
          ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [div_div, ← pow_succ]
      rw [← h2, ← h1, div_div, ← pow_succ]
    have hrat : ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) =
        ((Pmat k).a : ℝ) / ((2 : ℝ) ^ (2 ^ (k + 3) + 1)) := by
      rw [← hf10_mat, hf10_sum, hS_eq]
    have hden_pos : (0 : ℝ) < (M.c : ℝ) * 10 + (M.d : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (M.c : ℝ) := by exact_mod_cast hcd.1
      have hd0 : (0 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast hcd.2.1
      linarith
    have hcross_real : ((M.a : ℝ) * 10 + (M.b : ℝ)) * (2 : ℝ) ^ (2 ^ (k + 3) + 1) =
        ((Pmat k).a : ℝ) * ((M.c : ℝ) * 10 + (M.d : ℝ)) := by
      rw [div_eq_div_iff (ne_of_gt hden_pos) (by positivity)] at hrat
      exact hrat
    have hcross : (10 * M.a + M.b) * (2 : ℤ) ^ (2 ^ (k + 3) + 1) =
        (Pmat k).a * (10 * M.c + M.d) := by
      have : (((10 * M.a + M.b) * (2 : ℤ) ^ (2 ^ (k + 3) + 1) : ℤ) : ℝ) =
          (((Pmat k).a * (10 * M.c + M.d) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hbez : (10 * M.a + M.b) * M.c - (10 * M.c + M.d) * M.a = 1 := by linarith
    have hdvd : (10 * M.c + M.d) ∣ (2 : ℤ) ^ (2 ^ (k + 3) + 1) := by
      refine ⟨M.c * (Pmat k).a - M.a * (2 : ℤ) ^ (2 ^ (k + 3) + 1), ?_⟩
      linear_combination -(2 : ℤ) ^ (2 ^ (k + 3) + 1) * hbez + M.c * hcross
    have hpos_pow : (0 : ℤ) < (2 : ℤ) ^ (2 ^ (k + 3) + 1) := by positivity
    exact Int.le_of_dvd hpos_pow hdvd
  -- Show f(10) < alpha < f(1)
  have hMc_pos : (1 : ℝ) ≤ (M.c : ℝ) := by exact_mod_cast hcd.1
  have hMd_nonneg : (0 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast hcd.2.1
  have hMd_le : (M.d : ℝ) ≤ (M.c : ℝ) := by exact_mod_cast hcd.2.2
  have hdet_r : (M.b : ℝ) * (M.c : ℝ) - (M.a : ℝ) * (M.d : ℝ) = 1 := by exact_mod_cast hdet
  have hden_le_r : (10 * (M.c : ℝ) + (M.d : ℝ)) ≤ (2 : ℝ) ^ (2 ^ (k + 3) + 1) := by
    exact_mod_cast hden_le
  have hbd := alpha_bounds k
  have hf10 : ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) < alpha := by
    rw [← cfTail_eq_mat (0 :: pref k) 10 (by norm_num) hpos, cfTail_pref_ten]
    exact hbd.1
  have hf1_sub_f10 :
      ((M.a : ℝ) * 1 + (M.b : ℝ)) / ((M.c : ℝ) * 1 + (M.d : ℝ)) -
        ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) =
      9 / (((M.c : ℝ) + (M.d : ℝ)) * (10 * (M.c : ℝ) + (M.d : ℝ))) := by
    have h1 : (M.c : ℝ) * 1 + (M.d : ℝ) ≠ 0 := by linarith
    have h2 : (M.c : ℝ) * 10 + (M.d : ℝ) ≠ 0 := by linarith
    field_simp [h1, h2]
    linear_combination 9 * hdet_r
  have hgap : (1 : ℝ) / (2 : ℝ) ^ (2 ^ (k + 4)) <
      ((M.a : ℝ) * 1 + (M.b : ℝ)) / ((M.c : ℝ) * 1 + (M.d : ℝ)) -
        ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) := by
    rw [hf1_sub_f10]
    have hden1 : 0 < ((M.c : ℝ) + (M.d : ℝ)) * (10 * (M.c : ℝ) + (M.d : ℝ)) := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) hden1]
    have hpow4 : ((2 : ℝ) ^ (2 ^ (k + 3) + 1)) ^ 2 = 4 * (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [sq, ← pow_add]
      have hexp : 2 ^ (k + 3) + 1 + (2 ^ (k + 3) + 1) = 2 ^ (k + 4) + 2 := by
        rw [show k + 4 = (k + 3) + 1 by omega, pow_succ']; ring
      rw [hexp, pow_add]; ring
    have hsq_le : (10 * (M.c : ℝ) + (M.d : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [← hpow4]
      exact pow_le_pow_left₀ (by linarith) hden_le_r 2
    have hcd_le : 5 * ((M.c : ℝ) + (M.d : ℝ)) ≤ 10 * (M.c : ℝ) + (M.d : ℝ) := by linarith
    nlinarith
  have halpha_lt_f1 : alpha < ((M.a : ℝ) * 1 + (M.b : ℝ)) / ((M.c : ℝ) * 1 + (M.d : ℝ)) := by
    have hf10_eq : ((M.a : ℝ) * 10 + (M.b : ℝ)) / ((M.c : ℝ) * 10 + (M.d : ℝ)) =
        ∑ i ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ i + 1) := by
      rw [← cfTail_eq_mat (0 :: pref k) 10 (by norm_num) hpos, cfTail_pref_ten]
    linarith [hbd.2]
  -- Solve f(r) = alpha and show 1 < r
  have hden_r_pos : 0 < alpha * (M.c : ℝ) - (M.a : ℝ) := by
    have h1 : (M.a : ℝ) * 10 + (M.b : ℝ) < alpha * ((M.c : ℝ) * 10 + (M.d : ℝ)) :=
      (div_lt_iff₀ (by linarith)).mp hf10
    have h2 : alpha * ((M.c : ℝ) * 1 + (M.d : ℝ)) < (M.a : ℝ) * 1 + (M.b : ℝ) :=
      (lt_div_iff₀ (by linarith)).mp halpha_lt_f1
    -- Subtract: 9 * (alpha * M.c - M.a) > 0!
    linarith
  set r : ℝ := ((M.b : ℝ) - alpha * (M.d : ℝ)) / (alpha * (M.c : ℝ) - (M.a : ℝ))
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div hden_r_pos]
    have h2 : alpha * ((M.c : ℝ) * 1 + (M.d : ℝ)) < (M.a : ℝ) * 1 + (M.b : ℝ) :=
      (lt_div_iff₀ (by linarith)).mp halpha_lt_f1
    linarith
  have halpha_eq : cfTail (0 :: pref k) r = alpha := by
    rw [cfTail_eq_mat (0 :: pref k) r (by linarith) hpos]
    change ((M.a : ℝ) * r + (M.b : ℝ)) / ((M.c : ℝ) * r + (M.d : ℝ)) = alpha
    dsimp only [r]
    have hden_ne : alpha * (M.c : ℝ) - (M.a : ℝ) ≠ 0 := ne_of_gt hden_r_pos
    have hdenom_eq : (M.c : ℝ) * (((M.b : ℝ) - alpha * (M.d : ℝ)) / (alpha * (M.c : ℝ) - (M.a : ℝ))) + (M.d : ℝ) =
        1 / (alpha * (M.c : ℝ) - (M.a : ℝ)) := by
      rw [eq_div_iff hden_ne, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne]
      linear_combination hdet_r
    have hnum_eq : (M.a : ℝ) * (((M.b : ℝ) - alpha * (M.d : ℝ)) / (alpha * (M.c : ℝ) - (M.a : ℝ))) + (M.b : ℝ) =
        alpha / (alpha * (M.c : ℝ) - (M.a : ℝ)) := by
      field_simp [hden_ne]
      linear_combination alpha * hdet_r
    rw [hnum_eq, hdenom_eq]
    field_simp [hden_ne]
  -- Extract i+1-th entry from stream_cfTail
  intro i hi
  have hi' : i + 1 < (0 :: pref k).length := by rw [hlen]; omega
  obtain ⟨fr, hfr⟩ := stream_cfTail (0 :: pref k) r hr_gt1 hpos (i + 1) hi'
  rw [halpha_eq] at hfr
  unfold a
  rw [hfr]
  simp

/-! ### Part 4: Folded sequence `bSeq` and proof of all 13 recurrence laws -/

private def bSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 4
  | s + 4 =>
    if s + 4 = 2 ^ Nat.log 2 (s + 4) then 4
    else if s + 4 = 2 ^ Nat.log 2 (s + 4) + 1 then 6
    else bSeq (2 * 2 ^ Nat.log 2 (s + 4) + 1 - (s + 4))
termination_by n => n
decreasing_by
  have hm_le : 2 ^ Nat.log 2 (s + 4) ≤ s + 4 := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : s + 4 < 2 ^ (Nat.log 2 (s + 4) + 1) := Nat.lt_pow_succ_log_self (by omega) (s + 4)
  have _hpow : 2 ^ (Nat.log 2 (s + 4) + 1) = 2 * 2 ^ Nat.log 2 (s + 4) := by rw [pow_succ']
  omega

private lemma bSeq_0 : bSeq 0 = 1 := by rw [bSeq.eq_def]
private lemma bSeq_1 : bSeq 1 = 4 := by rw [bSeq.eq_def]
private lemma bSeq_2 : bSeq 2 = 2 := by rw [bSeq.eq_def]
private lemma bSeq_3 : bSeq 3 = 4 := by rw [bSeq.eq_def]

private lemma bSeq_step (k : ℕ) :
    let M := 2 ^ (k + 2)
    bSeq M = 4 ∧ bSeq (M + 1) = 6 ∧
    ∀ s, M + 2 ≤ s → s < 2 * M → bSeq s = bSeq (2 * M + 1 - s) := by
  intro M
  have hM4 : 4 ≤ M := by
    have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlog : ∀ s, M ≤ s → s < 2 * M → Nat.log 2 s = k + 2 := by
    intro s hs1 hs2
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
    refine ⟨hs1, ?_⟩
    rw [pow_succ']; exact hs2
  refine ⟨?_, ?_, ?_⟩
  · have hM_eq : M = (M - 4) + 4 := by omega
    conv_lhs => rw [hM_eq, bSeq.eq_def]
    have hlogM : Nat.log 2 M = k + 2 := hlog M le_rfl (by omega)
    simp only [show M - 4 + 4 = M by omega, hlogM]
    rw [if_pos rfl]
  · have hM1_eq : M + 1 = (M - 3) + 4 := by omega
    conv_lhs => rw [hM1_eq, bSeq.eq_def]
    have hlogM1 : Nat.log 2 (M + 1) = k + 2 := hlog (M + 1) (by omega) (by omega)
    simp only [show M - 3 + 4 = M + 1 by omega, hlogM1]
    rw [if_neg (by omega), if_pos rfl]
  · intro s hs1 hs2
    have hs_eq : s = (s - 4) + 4 := by omega
    conv_lhs => rw [hs_eq, bSeq.eq_def]
    have hlogs : Nat.log 2 s = k + 2 := hlog s (by omega) hs2
    simp only [show s - 4 + 4 = s by omega, hlogs]
    rw [if_neg (by omega), if_neg (by omega)]

private lemma bSeq_4 : bSeq 4 = 4 := (bSeq_step 0).1
private lemma bSeq_5 : bSeq 5 = 6 := (bSeq_step 0).2.1
private lemma bSeq_6 : bSeq 6 = 4 := by
  have := (bSeq_step 0).2.2 6 (by norm_num) (by norm_num)
  simpa [bSeq_3] using this
private lemma bSeq_7 : bSeq 7 = 2 := by
  have := (bSeq_step 0).2.2 7 (by norm_num) (by norm_num)
  simpa [bSeq_2] using this
private lemma bSeq_8 : bSeq 8 = 4 := (bSeq_step 1).1
private lemma bSeq_9 : bSeq 9 = 6 := (bSeq_step 1).2.1
private lemma bSeq_12 : bSeq 12 = 6 := by
  have := (bSeq_step 1).2.2 12 (by norm_num) (by norm_num)
  simpa [bSeq_5] using this
private lemma bSeq_13 : bSeq 13 = 4 := by
  have := (bSeq_step 1).2.2 13 (by norm_num) (by norm_num)
  simpa [bSeq_4] using this
private lemma bSeq_24 : bSeq 24 = 6 := by
  have := (bSeq_step 2).2.2 24 (by norm_num) (by norm_num)
  simpa [bSeq_9] using this
private lemma bSeq_25 : bSeq 25 = 4 := by
  have := (bSeq_step 2).2.2 25 (by norm_num) (by norm_num)
  simpa [bSeq_8] using this

private lemma vList_getElem_eq_bSeq (k : ℕ) :
    ∀ j (hj : j < (vList k).length), (vList k)[j] = bSeq (j + 2) := by
  induction k with
  | zero =>
    intro j hj
    have hj2 : j = 0 ∨ j = 1 := by simp [vList] at hj; omega
    rcases hj2 with rfl | rfl
    · simp [vList, bSeq_2]
    · simp [vList, bSeq_3]
  | succ k ih =>
    intro j hj
    set M := 2 ^ (k + 2)
    have hM4 : 4 ≤ M := by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlen_k : (vList k).length = M - 2 := vList_length k
    have hst := bSeq_step k
    dsimp only at hst
    simp only [vList]
    by_cases h1 : j < M - 2
    · rw [List.getElem_append_left (by simp [hlen_k]; omega),
        List.getElem_append_left (by rw [hlen_k]; exact h1)]
      exact ih j (by rw [hlen_k]; exact h1)
    · by_cases h2 : j = M - 2
      · subst h2
        rw [List.getElem_append_left (by simp [hlen_k]),
          List.getElem_append_right (by rw [hlen_k])]
        simp only [hlen_k, Nat.sub_self, List.getElem_cons_zero]
        rw [show M - 2 + 2 = M by omega, hst.1]
      · by_cases h3 : j = M - 1
        · subst h3
          rw [List.getElem_append_left (by simp [hlen_k]; omega),
            List.getElem_append_right (by rw [hlen_k]; omega)]
          simp only [hlen_k, show M - 1 - (M - 2) = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero]
          rw [show M - 1 + 2 = M + 1 by omega, hst.2.1]
        · have hj_ge : M ≤ j := by omega
          have hj_lt : j < 2 * M - 2 := by
            rw [vList_length] at hj
            have hpow : 2 ^ (k + 1 + 2) = 2 * M := by
              rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
            omega
          rw [List.getElem_append_right (by simp [hlen_k]; omega), List.getElem_reverse]
          have hidx : (vList k).length - 1 - (j - (vList k ++ [4, 6]).length) = 2 * M - 3 - j := by
            simp only [List.length_append, List.length_cons, List.length_nil, hlen_k]; omega
          simp only [hidx]
          rw [ih (2 * M - 3 - j) (by rw [hlen_k]; omega)]
          have hsym := hst.2.2 (j + 2) (by omega) (by omega)
          rw [hsym]
          congr 1
          omega

private lemma scaleHalf_getElem (b : Bool) (l : List ℕ) :
    ∀ i (hi : i < l.length),
      (scaleHalf b l)[i]'(by rw [scaleHalf_length]; exact hi) =
        if (b && (i % 2 == 0)) || (!b && (i % 2 == 1)) then 2 * l[i] else l[i] / 2 := by
  induction l generalizing b with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      cases b <;> simp [scaleHalf]
    | succ j =>
      cases b <;> {
        simp only [scaleHalf, List.getElem_cons_succ]
        rw [ih _ j (by simpa using hi)]
        by_cases hj : j % 2 = 0
        · have hj1 : (j + 1) % 2 = 1 := by omega
          simp [hj, hj1]
        · have hj1 : j % 2 = 1 := by omega
          have hj2 : (j + 1) % 2 = 0 := by omega
          simp [hj1, hj2]
      }

private lemma a_eq_bSeq (m : ℕ) (hm : 1 ≤ m) :
    a m = if m % 2 = 1 then 2 * bSeq (m - 1) else bSeq (m - 1) / 2 := by
  have hlt : m - 1 < 2 ^ (m + 2) := by
    have := Nat.lt_two_pow_self (n := m + 2); omega
  have ha := a_eq_pref m (m - 1) hlt
  rw [show m - 1 + 1 = m by omega] at ha
  rw [ha]
  unfold pref
  have hlen : m - 1 < (1 :: 4 :: vList m).length := by
    simp only [List.length_cons, vList_length]
    have h4 : 4 ≤ 2 ^ (m + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  rw [scaleHalf_getElem true (1 :: 4 :: vList m) (m - 1) hlen]
  have hval : ∀ idx (hidx : idx < (1 :: 4 :: vList m).length),
      (1 :: 4 :: vList m)[idx] = bSeq idx := by
    intro idx hidx
    match idx with
    | 0 => simp [bSeq_0]
    | 1 => simp [bSeq_1]
    | j + 2 =>
      simp only [List.getElem_cons_succ]
      exact vList_getElem_eq_bSeq m j (by simp only [List.length_cons] at hidx; omega)
  rw [hval (m - 1) hlen]
  by_cases hodd : m % 2 = 1
  · have h0 : (m - 1) % 2 = 0 := by omega
    simp [hodd, h0]
  · have h1 : (m - 1) % 2 = 1 := by omega
    simp [hodd, h1]

private lemma bSeq_mod8 (s : ℕ) (hs : 2 ≤ s) :
    ((s % 8 = 2 ∨ s % 8 = 7) → bSeq s = 2) ∧
    ((s % 8 = 3 ∨ s % 8 = 6) → bSeq s = 4) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlt : s < 8
    · interval_cases s <;> simp [bSeq_2, bSeq_3, bSeq_6, bSeq_7]
    · set k := Nat.log 2 s - 2
      have hlog : 3 ≤ Nat.log 2 s := by
        have : Nat.log 2 8 ≤ Nat.log 2 s := Nat.log_mono_right (by omega)
        have h8 : Nat.log 2 8 = 3 := by decide
        omega
      set M := 2 ^ (k + 2)
      have hM_eq : M = 2 ^ Nat.log 2 s := by dsimp only [M, k]; congr 1; omega
      have hM8 : 8 ∣ M := by
        rw [hM_eq]
        have : Nat.log 2 s = (Nat.log 2 s - 3) + 3 := by omega
        rw [this, pow_add]
        exact dvd_mul_left 8 _
      have hM_le : M ≤ s := by rw [hM_eq]; exact Nat.pow_log_le_self 2 (by omega)
      have hs_lt : s < 2 * M := by
        rw [hM_eq, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) s
      have hst := bSeq_step k
      rcases hM8 with ⟨q, hq⟩
      constructor
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        have hs' : 2 ≤ 2 * M + 1 - s := by omega
        have hlt' : 2 * M + 1 - s < s := by omega
        exact (ih (2 * M + 1 - s) hlt' hs').1 (by omega)
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        have hs' : 2 ≤ 2 * M + 1 - s := by omega
        have hlt' : 2 * M + 1 - s < s := by omega
        exact (ih (2 * M + 1 - s) hlt' hs').2 (by omega)

private lemma bSeq_mod16 (s : ℕ) (hs : 2 ≤ s) :
    ((s % 16 = 4 ∨ s % 16 = 13) → bSeq s = 4) ∧
    ((s % 16 = 5 ∨ s % 16 = 12) → bSeq s = 6) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlt : s < 16
    · interval_cases s <;> simp [bSeq_4, bSeq_5, bSeq_12, bSeq_13]
    · set k := Nat.log 2 s - 2
      have hlog : 4 ≤ Nat.log 2 s := by
        have : Nat.log 2 16 ≤ Nat.log 2 s := Nat.log_mono_right (by omega)
        have h16 : Nat.log 2 16 = 4 := by decide
        omega
      set M := 2 ^ (k + 2)
      have hM_eq : M = 2 ^ Nat.log 2 s := by dsimp only [M, k]; congr 1; omega
      have hM16 : 16 ∣ M := by
        rw [hM_eq]
        have : Nat.log 2 s = (Nat.log 2 s - 4) + 4 := by omega
        rw [this, pow_add]
        exact dvd_mul_left 16 _
      have hM_le : M ≤ s := by rw [hM_eq]; exact Nat.pow_log_le_self 2 (by omega)
      have hs_lt : s < 2 * M := by
        rw [hM_eq, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) s
      have hst := bSeq_step k
      rcases hM16 with ⟨q, hq⟩
      constructor
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        exact (ih (2 * M + 1 - s) (by omega) (by omega)).1 (by omega)
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        exact (ih (2 * M + 1 - s) (by omega) (by omega)).2 (by omega)

private lemma bSeq_mod32 (s : ℕ) (hs : 2 ≤ s) :
    ((s % 32 = 8 ∨ s % 32 = 25) → bSeq s = 4) ∧
    ((s % 32 = 9 ∨ s % 32 = 24) → bSeq s = 6) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlt : s < 32
    · interval_cases s <;> simp [bSeq_8, bSeq_9, bSeq_24, bSeq_25]
    · set k := Nat.log 2 s - 2
      have hlog : 5 ≤ Nat.log 2 s := by
        have : Nat.log 2 32 ≤ Nat.log 2 s := Nat.log_mono_right (by omega)
        have h32 : Nat.log 2 32 = 5 := by decide
        omega
      set M := 2 ^ (k + 2)
      have hM_eq : M = 2 ^ Nat.log 2 s := by dsimp only [M, k]; congr 1; omega
      have hM32 : 32 ∣ M := by
        rw [hM_eq]
        have : Nat.log 2 s = (Nat.log 2 s - 5) + 5 := by omega
        rw [this, pow_add]
        exact dvd_mul_left 32 _
      have hM_le : M ≤ s := by rw [hM_eq]; exact Nat.pow_log_le_self 2 (by omega)
      have hs_lt : s < 2 * M := by
        rw [hM_eq, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) s
      have hst := bSeq_step k
      rcases hM32 with ⟨q, hq⟩
      constructor
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        exact (ih (2 * M + 1 - s) (by omega) (by omega)).1 (by omega)
      · intro hmod
        have hge2 : M + 2 ≤ s := by omega
        rw [hst.2.2 s hge2 hs_lt]
        exact (ih (2 * M + 1 - s) (by omega) (by omega)).2 (by omega)

private lemma bSeq_self_sim (n : ℕ) (hn : 1 ≤ n) :
    bSeq (8 * n) = bSeq (4 * n) ∧ bSeq (8 * n + 1) = bSeq (4 * n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hlog : 3 ≤ Nat.log 2 (8 * n) := by
      have : Nat.log 2 8 ≤ Nat.log 2 (8 * n) := Nat.log_mono_right (by omega)
      have h8 : Nat.log 2 8 = 3 := by decide
      omega
    set L := Nat.log 2 (8 * n)
    set M := 2 ^ L
    have hM_le : M ≤ 8 * n := Nat.pow_log_le_self 2 (by omega)
    have hlt_2M : 8 * n < 2 * M := by
      dsimp only [M]; rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) (8 * n)
    have hM8 : 8 ∣ M := by
      dsimp only [M]
      have : L = (L - 3) + 3 := by omega
      rw [this, pow_add]
      exact dvd_mul_left 8 _
    rcases hM8 with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      have : 8 ≤ M := by
        dsimp only [M]
        have : 2 ^ 3 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hlog
        omega
      omega
    have hM_half : 2 ^ (L - 3 + 2) = 4 * q := by
      have : 2 * 2 ^ (L - 3 + 2) = M := by
        dsimp only [M]
        rw [← pow_succ']
        congr 1; omega
      omega
    have hst_M := bSeq_step (L - 2)
    have hM_eq : 2 ^ (L - 2 + 2) = M := by dsimp only [M]; congr 1; omega
    rw [hM_eq] at hst_M
    have hst_half := bSeq_step (L - 3)
    rw [hM_half] at hst_half
    by_cases heq : 8 * n = M
    · have h4n : 4 * n = 4 * q := by omega
      rw [heq, h4n, hst_M.1, hst_M.2.1, hst_half.1, hst_half.2.1]
      exact ⟨rfl, rfl⟩
    · have hlt_n : q < n := by omega
      have hn_lt : n < 2 * q := by omega
      set n' := 2 * q - n
      have hn'_pos : 1 ≤ n' := by omega
      have hn'_lt : n' < n := by omega
      have hih := ih n' hn'_lt hn'_pos
      have h1 : bSeq (8 * n) = bSeq (8 * n' + 1) := by
        rw [hst_M.2.2 (8 * n) (by omega) (by omega)]
        congr 1; omega
      have h2 : bSeq (4 * n) = bSeq (4 * n' + 1) := by
        rw [hst_half.2.2 (4 * n) (by omega) (by omega)]
        congr 1; omega
      have h3 : bSeq (8 * n + 1) = bSeq (8 * n') := by
        rw [hst_M.2.2 (8 * n + 1) (by omega) (by omega)]
        congr 1; omega
      have h4 : bSeq (4 * n + 1) = bSeq (4 * n') := by
        rw [hst_half.2.2 (4 * n + 1) (by omega) (by omega)]
        congr 1; omega
      exact ⟨by rw [h1, h2, hih.2], by rw [h3, h4, hih.1]⟩

private lemma main_proof :
    a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 4 ∧
    (∀ n : ℕ, 1 ≤ n → a (8 * n) = 1) ∧
    (∀ n : ℕ, a (8 * n + 4) = 2 ∧ a (16 * n + 14) = 2 ∧ a (32 * n + 26) = 2) ∧
    (∀ n : ℕ, a (16 * n + 6) = 3 ∧ a (32 * n + 10) = 3) ∧
    (∀ n : ℕ, a (8 * n + 3) = 4) ∧
    (∀ n : ℕ, a (8 * n + 7) = 8 ∧ a (16 * n + 5) = 8 ∧ a (32 * n + 9) = 8) ∧
    (∀ n : ℕ, a (16 * n + 13) = 12 ∧ a (32 * n + 25) = 12) ∧
    (∀ n : ℕ, a (8 * n + 1) = a (4 * n + 1) ∧ a (8 * n + 2) = a (4 * n + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq_bSeq 1 (by omega)]; simp [bSeq_0]
  · rw [a_eq_bSeq 2 (by omega)]; simp [bSeq_1]
  · rw [a_eq_bSeq 3 (by omega)]; simp [bSeq_2]
  · intro n hn
    rw [a_eq_bSeq (8 * n) (by omega)]
    have h0 : (8 * n) % 2 = 0 := by omega
    rw [if_neg (by omega), (bSeq_mod8 (8 * n - 1) (by omega)).1 (Or.inr (by omega))]
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · rw [a_eq_bSeq (8 * n + 4) (by omega)]
      rw [if_neg (by omega), show 8 * n + 4 - 1 = 8 * n + 3 by omega,
        (bSeq_mod8 (8 * n + 3) (by omega)).2 (Or.inl (by omega))]
    · rw [a_eq_bSeq (16 * n + 14) (by omega)]
      rw [if_neg (by omega), show 16 * n + 14 - 1 = 16 * n + 13 by omega,
        (bSeq_mod16 (16 * n + 13) (by omega)).1 (Or.inr (by omega))]
    · rw [a_eq_bSeq (32 * n + 26) (by omega)]
      rw [if_neg (by omega), show 32 * n + 26 - 1 = 32 * n + 25 by omega,
        (bSeq_mod32 (32 * n + 25) (by omega)).1 (Or.inr (by omega))]
  · intro n
    refine ⟨?_, ?_⟩
    · rw [a_eq_bSeq (16 * n + 6) (by omega)]
      rw [if_neg (by omega), show 16 * n + 6 - 1 = 16 * n + 5 by omega,
        (bSeq_mod16 (16 * n + 5) (by omega)).2 (Or.inl (by omega))]
    · rw [a_eq_bSeq (32 * n + 10) (by omega)]
      rw [if_neg (by omega), show 32 * n + 10 - 1 = 32 * n + 9 by omega,
        (bSeq_mod32 (32 * n + 9) (by omega)).2 (Or.inl (by omega))]
  · intro n
    rw [a_eq_bSeq (8 * n + 3) (by omega)]
    rw [if_pos (by omega), show 8 * n + 3 - 1 = 8 * n + 2 by omega,
      (bSeq_mod8 (8 * n + 2) (by omega)).1 (Or.inl (by omega))]
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · rw [a_eq_bSeq (8 * n + 7) (by omega)]
      rw [if_pos (by omega), show 8 * n + 7 - 1 = 8 * n + 6 by omega,
        (bSeq_mod8 (8 * n + 6) (by omega)).2 (Or.inr (by omega))]
    · rw [a_eq_bSeq (16 * n + 5) (by omega)]
      rw [if_pos (by omega), show 16 * n + 5 - 1 = 16 * n + 4 by omega,
        (bSeq_mod16 (16 * n + 4) (by omega)).1 (Or.inl (by omega))]
    · rw [a_eq_bSeq (32 * n + 9) (by omega)]
      rw [if_pos (by omega), show 32 * n + 9 - 1 = 32 * n + 8 by omega,
        (bSeq_mod32 (32 * n + 8) (by omega)).1 (Or.inl (by omega))]
  · intro n
    refine ⟨?_, ?_⟩
    · rw [a_eq_bSeq (16 * n + 13) (by omega)]
      rw [if_pos (by omega), show 16 * n + 13 - 1 = 16 * n + 12 by omega,
        (bSeq_mod16 (16 * n + 12) (by omega)).2 (Or.inr (by omega))]
    · rw [a_eq_bSeq (32 * n + 25) (by omega)]
      rw [if_pos (by omega), show 32 * n + 25 - 1 = 32 * n + 24 by omega,
        (bSeq_mod32 (32 * n + 24) (by omega)).2 (Or.inr (by omega))]
  · intro n
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have hss := bSeq_self_sim (m + 1) (by omega)
      refine ⟨?_, ?_⟩
      · rw [a_eq_bSeq (8 * (m + 1) + 1) (by omega), a_eq_bSeq (4 * (m + 1) + 1) (by omega)]
        rw [if_pos (by omega), if_pos (by omega)]
        simp only [Nat.add_sub_cancel, hss.1]
      · rw [a_eq_bSeq (8 * (m + 1) + 2) (by omega), a_eq_bSeq (4 * (m + 1) + 2) (by omega)]
        rw [if_neg (by omega), if_neg (by omega)]
        simp only [show 8 * (m + 1) + 2 - 1 = 8 * (m + 1) + 1 by omega,
          show 4 * (m + 1) + 2 - 1 = 4 * (m + 1) + 1 by omega, hss.2]

end OMA.S_oeis_a235063

theorem OMA.solution : type_of% @OMA.S_oeis_a235063.main :=
  OMA.S_oeis_a235063.main_proof
