import OMAStatements.S_mo_452066

open OMA.S_mo_452066

namespace OMA.P_mo_452066

/-! ## Helper lemmas for `foldl`, `qInt`, and `ℚ[x]` -/

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ)
    (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hf a (by simp), add_zero]
    exact ih init (fun x hx => hf x (by simp [hx]))

private lemma foldl_add_shift {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init =
      init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), add_assoc]

private lemma foldl_add_congr {α : Type*} (l : List α) (f g : α → ℚ) (init : ℚ)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (by simp)]
    exact ih _ (fun x hx => h x (by simp [hx]))

private lemma foldl_add_add {α : Type*} (l : List α) (f g : α → ℚ) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    ring

private lemma foldl_add_mul_left {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    l.foldl (fun acc x => acc + c * f x) 0 =
      c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t (fun x => c * f x), foldl_add_shift t f, ih]
    ring

private lemma foldl_add_single (n i₀ : ℕ) (f : ℕ → ℚ) (hi₀ : i₀ < n)
    (hf : ∀ i < n, i ≠ i₀ → f i = 0) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = f i₀ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : i₀ = m
    · subst h
      have h0 : (List.range i₀).foldl (fun acc i => acc + f i) 0 = 0 :=
        foldl_add_const _ _ _ (fun i hi => by
          rw [List.mem_range] at hi
          exact hf i (by omega) (by omega))
      rw [h0, zero_add]
    · rw [hf m (by omega) (Ne.symm h), add_zero]
      exact ih (by omega) (fun i hi hne => hf i (by omega) hne)

private lemma foldl_range_succ_zero (n : ℕ) (f : ℕ → ℚ) :
    (List.range (n + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.range n).foldl (fun acc j => acc + f (j + 1)) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    nth_rw 1 [List.range_succ]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    ring

private lemma qInt_zero (q : ℚ) : qInt q 0 = 0 := rfl

private lemma qInt_succ (q : ℚ) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  unfold qInt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma qInt_mul_sub (q : ℚ) (n : ℕ) : (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [qInt_zero]
  | succ m ih =>
    rw [qInt_succ, mul_add, ih]
    ring

private lemma qInt_one (n : ℕ) : qInt 1 n = (n : ℚ) := by
  induction n with
  | zero => simp [qInt_zero]
  | succ m ih =>
    rw [qInt_succ, ih, one_pow]
    push_cast
    ring

private lemma qInt_neg_one_even (k : ℕ) : qInt (-1) (2 * k) = 0 := by
  induction k with
  | zero => simp [qInt_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, qInt_succ, qInt_succ, ih]
    ring

private lemma rat_pow_pos {q : ℚ} (hq : 0 < q) (n : ℕ) : 0 < q ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ m ih =>
    rw [pow_succ]
    exact Rat.mul_pos ih hq

private lemma qInt_pos {q : ℚ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) : 0 < qInt q n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [qInt_succ, qInt_zero, zero_add, pow_zero]
      exact zero_lt_one
    | succ r =>
      rw [qInt_succ]
      exact add_pos (ih (by omega)) (rat_pow_pos hq _)

private lemma qInt_add (q : ℚ) (a b : ℕ) :
    qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction b with
  | zero => simp [qInt_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, qInt_succ, qInt_succ, ih, pow_add]
    ring

private lemma polyMul_monom_left (n : ℕ) (c : ℚ) (g : ℕ → ℚ) (k : ℕ) :
    polyMul (polyMonom n c) g k = if n ≤ k then c * g (k - n) else 0 := by
  unfold polyMul
  split_ifs with h
  · rw [foldl_add_single (k + 1) n _ (by omega)]
    · simp [polyMonom]
    · intro i _ hne
      simp [polyMonom, hne]
  · exact foldl_add_const _ _ _ (fun i hi => by
      rw [List.mem_range] at hi
      have hne : i ≠ n := by omega
      simp [polyMonom, hne])

private lemma polyMul_monom_right (f : ℕ → ℚ) (n : ℕ) (c : ℚ) (k : ℕ) :
    polyMul f (polyMonom n c) k = if n ≤ k then f (k - n) * c else 0 := by
  unfold polyMul
  split_ifs with h
  · rw [foldl_add_single (k + 1) (k - n) _ (by omega)]
    · have hsub : k - (k - n) = n := by omega
      simp [polyMonom, hsub]
    · intro i hi hne
      have hsub : k - i ≠ n := by omega
      simp [polyMonom, hsub]
  · exact foldl_add_const _ _ _ (fun i hi => by
      rw [List.mem_range] at hi
      have hsub : k - i ≠ n := by omega
      simp [polyMonom, hsub])

private lemma polyMul_zero_left (g : ℕ → ℚ) (k : ℕ) :
    polyMul (polyMonom 0 0) g k = 0 := by
  rw [polyMul_monom_left]
  simp

private lemma polyMul_zero_right (f : ℕ → ℚ) (k : ℕ) :
    polyMul f (polyMonom 0 0) k = 0 := by
  rw [polyMul_monom_right]
  simp

private lemma getD_qOpAdd (P Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpAdd P Q).getD j (polyMonom 0 0) k =
      P.getD j (polyMonom 0 0) k + Q.getD j (polyMonom 0 0) k := by
  induction P generalizing Q j with
  | nil => simp [qOpAdd, polyMonom]
  | cons a P ih =>
    cases Q with
    | nil => simp [qOpAdd, polyMonom]
    | cons b Q =>
      cases j with
      | zero => simp [qOpAdd, polyAdd]
      | succ j' => simpa [qOpAdd] using ih Q j'

private lemma getD_qOpScale (c : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpScale c Q).getD j (polyMonom 0 0) k =
      polyMul c (Q.getD j (polyMonom 0 0)) k := by
  induction Q generalizing j with
  | nil => simp [qOpScale, polyMul_zero_right, polyMonom]
  | cons b Q ih =>
    cases j with
    | zero => simp [qOpScale]
    | succ j' => simpa [qOpScale] using ih j'

private lemma getD_map_qDeriv (q : ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (Q.map (qDeriv q)).getD j (polyMonom 0 0) k =
      qDeriv q (Q.getD j (polyMonom 0 0)) k := by
  induction Q generalizing j with
  | nil => simp [qDeriv, polyMonom]
  | cons b Q ih =>
    cases j with
    | zero => simp
    | succ j' => simpa using ih j'

private lemma getD_map_qDilate (q : ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (Q.map (qDilate q)).getD j (polyMonom 0 0) k =
      qDilate q (Q.getD j (polyMonom 0 0)) k := by
  induction Q generalizing j with
  | nil => simp [qDilate, polyMonom]
  | cons b Q ih =>
    cases j with
    | zero => simp
    | succ j' => simpa using ih j'

private lemma getD_qOpLeftD (q : ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpLeftD q Q).getD j (polyMonom 0 0) k =
      qDeriv q (Q.getD j (polyMonom 0 0)) k +
        if j = 0 then 0 else qDilate q (Q.getD (j - 1) (polyMonom 0 0)) k := by
  unfold qOpLeftD
  rw [getD_qOpAdd, getD_map_qDeriv]
  cases j with
  | zero => simp [polyMonom]
  | succ j' =>
    simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [getD_map_qDilate]

private lemma qOpMul_one_entry (q : ℚ) (a : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpMul q [a] Q).getD j (polyMonom 0 0) k =
      polyMul a (Q.getD j (polyMonom 0 0)) k := by
  simp only [qOpMul]
  rw [getD_qOpAdd, getD_qOpScale]
  simp [polyMonom]

private lemma qOpMul_two_entries (q : ℚ) (a b : ℕ → ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpMul q [a, b] Q).getD j (polyMonom 0 0) k =
      polyMul a (Q.getD j (polyMonom 0 0)) k +
        polyMul b ((qOpLeftD q Q).getD j (polyMonom 0 0)) k := by
  simp only [qOpMul]
  rw [getD_qOpAdd, getD_qOpScale, getD_qOpAdd, getD_qOpScale]
  simp [polyMonom]

private lemma qOpMul_D_left (q : ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpMul q [polyMonom 0 0, polyMonom 0 1] Q).getD j (polyMonom 0 0) k =
      (qOpLeftD q Q).getD j (polyMonom 0 0) k := by
  rw [qOpMul_two_entries, polyMul_zero_left, zero_add, polyMul_monom_left]
  simp

private lemma qOpMul_D2_left (q : ℚ) (Q : List (ℕ → ℚ)) (j k : ℕ) :
    (qOpMul q [polyMonom 0 0, polyMonom 0 0, polyMonom 0 1] Q).getD j (polyMonom 0 0) k =
      (qOpLeftD q (qOpLeftD q Q)).getD j (polyMonom 0 0) k := by
  simp only [qOpMul]
  rw [getD_qOpAdd, getD_qOpScale, polyMul_zero_left, zero_add,
    getD_qOpAdd, getD_qOpScale, polyMul_zero_left, zero_add,
    getD_qOpAdd, getD_qOpScale, polyMul_monom_left]
  simp [polyMonom]

/-! ## Part 1: Quantum integers, Jackson derivative, and twisted `q`-Leibniz rule -/

private lemma part1_qint_and_leibniz :
    (∀ (q : ℚ) (n : ℕ), (q - 1) * qInt q n = q ^ n - 1) ∧
    (∀ n : ℕ, qInt 1 n = (n : ℚ)) ∧
    (∀ k : ℕ, qInt (-1) (2 * k) = 0) ∧
    (∀ (q : ℚ) (n : ℕ), 0 < q → 1 ≤ n → 0 < qInt q n) ∧
    (∀ (q : ℚ) (n k : ℕ),
      qDeriv q (polyMonom (n + 1) 1) k = polyMonom n (qInt q (n + 1)) k) ∧
    (∀ (q : ℚ) (f g : ℕ → ℚ) (k : ℕ),
      qDeriv q (polyMul f g) k =
        polyAdd (polyMul (qDeriv q f) g) (polyMul (qDilate q f) (qDeriv q g)) k) := by
  refine ⟨qInt_mul_sub, qInt_one, qInt_neg_one_even,
    fun q n hq hn => qInt_pos hq hn, ?_, ?_⟩
  · intro q n k
    simp only [qDeriv, polyMonom]
    split_ifs with h1 h2
    · subst h2; ring
    · omega
    · omega
    · ring
  · intro q f g k
    unfold qDeriv polyMul polyAdd qDilate
    rw [← foldl_add_mul_left, foldl_range_succ_zero (k + 1)]
    -- Rewrite the shifted sum `j ∈ 0..k` using `qInt q (k + 1) = qInt q (j + 1) + q^(j+1) * qInt q (k - j)`
    have hsplit :
        (List.range (k + 1)).foldl
          (fun acc j => acc + qInt q (k + 1) * (f (j + 1) * g (k + 1 - (j + 1)))) 0 =
        (List.range (k + 1)).foldl
          (fun acc j => acc + (qInt q (j + 1) * f (j + 1)) * g (k - j)) 0 +
        (List.range (k + 1)).foldl
          (fun acc j => acc + (q ^ (j + 1) * f (j + 1)) * (qInt q (k - j) * g (k - j))) 0 := by
      rw [← foldl_add_add]
      apply foldl_add_congr
      intro j hj
      rw [List.mem_range] at hj
      have hsum : k + 1 = (j + 1) + (k - j) := by omega
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, hsum, qInt_add]
      ring
    rw [hsplit]
    -- The second sum equals `∑_{i=1}^k q^i f(i) qInt(k + 1 - i) g(k + 1 - i)` (its `j = k` term is 0)
    have htail :
        qInt q (k + 1) * (f 0 * g (k + 1 - 0)) +
          (List.range (k + 1)).foldl
            (fun acc j => acc + (q ^ (j + 1) * f (j + 1)) * (qInt q (k - j) * g (k - j))) 0 =
        (List.range (k + 1)).foldl
          (fun acc i => acc + q ^ i * f i * (qInt q (k - i + 1) * g (k - i + 1))) 0 := by
      nth_rw 1 [List.range_succ]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Nat.sub_self, qInt_zero, zero_mul, mul_zero, add_zero]
      rw [foldl_range_succ_zero k]
      have h0 : qInt q (k + 1) * (f 0 * g (k + 1 - 0)) =
          q ^ 0 * f 0 * (qInt q (k - 0 + 1) * g (k - 0 + 1)) := by
        simp only [Nat.sub_zero, pow_zero, one_mul]
        ring
      rw [h0]
      congr 1
      apply foldl_add_congr
      intro j hj
      rw [List.mem_range] at hj
      have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [hsub]
    calc
      qInt q (k + 1) * (f 0 * g (k + 1 - 0)) +
          ((List.range (k + 1)).foldl
            (fun acc j => acc + (qInt q (j + 1) * f (j + 1)) * g (k - j)) 0 +
          (List.range (k + 1)).foldl
            (fun acc j => acc + (q ^ (j + 1) * f (j + 1)) * (qInt q (k - j) * g (k - j))) 0)
          = (List.range (k + 1)).foldl
              (fun acc j => acc + (qInt q (j + 1) * f (j + 1)) * g (k - j)) 0 +
            (qInt q (k + 1) * (f 0 * g (k + 1 - 0)) +
              (List.range (k + 1)).foldl
                (fun acc j => acc + (q ^ (j + 1) * f (j + 1)) * (qInt q (k - j) * g (k - j))) 0) := by
              ring
      _ = (List.range (k + 1)).foldl
            (fun acc j => acc + (qInt q (j + 1) * f (j + 1)) * g (k - j)) 0 +
          (List.range (k + 1)).foldl
            (fun acc i => acc + q ^ i * f i * (qInt q (k - i + 1) * g (k - i + 1))) 0 := by
              rw [htail]

/-! ## Part 2: Exact `q`-Weyl algebra relations and `q`-dilatation normality -/

private lemma part2_qweyl_and_sigma :
    ∀ q : ℚ,
      let opOne : List (ℕ → ℚ) := [polyMonom 0 1]
      let opX : List (ℕ → ℚ) := [polyMonom 1 1]
      let opD : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 1]
      let opSigma : List (ℕ → ℚ) := [polyMonom 0 1, polyMonom 1 (q - 1)]
      qOpEq (qOpAdd (qOpMul q opD opX) (qOpScale (polyMonom 0 (-q)) (qOpMul q opX opD))) opOne ∧
      (∀ (f : ℕ → ℚ) (k : ℕ), qOpApply q opSigma f k = qDilate q f k) ∧
      qOpEq (qOpMul q opSigma opX) (qOpScale (polyMonom 0 q) (qOpMul q opX opSigma)) ∧
      qOpEq (qOpMul q opD opSigma) (qOpScale (polyMonom 0 q) (qOpMul q opSigma opD)) := by
  intro q
  dsimp only
  have hDx : ∀ k, qDeriv q (polyMonom 1 1) k = polyMonom 0 1 k := by
    intro k
    have h := part1_qint_and_leibniz.2.2.2.2.1 q 0 k
    simpa [qInt_succ, qInt_zero] using h
  have hDilX : ∀ k, qDilate q (polyMonom 1 1) k = polyMonom 1 q k := by
    intro k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  have hDil1 : ∀ k, qDilate q (polyMonom 0 1) k = polyMonom 0 1 k := by
    intro k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  have hD1 : ∀ k, qDeriv q (polyMonom 0 1) k = 0 := by
    intro k
    simp [qDeriv, polyMonom]
  have hDx_c : ∀ c k, qDeriv q (polyMonom 1 c) k = polyMonom 0 c k := by
    intro c k
    simp only [qDeriv, polyMonom]
    split_ifs with h1 h2
    · subst h2; simp [qInt]
    · omega
    · omega
    · ring
  have hDilX_c : ∀ c k, qDilate q (polyMonom 1 c) k = polyMonom 1 (q * c) k := by
    intro c k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (2a) ∂_q x - q x ∂_q = 1
    intro j k
    rw [getD_qOpAdd, qOpMul_D_left, getD_qOpLeftD, getD_qOpScale, polyMul_monom_left]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [qOpMul_one_entry]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, ↓reduceIte, add_zero, hDx]
      rw [polyMul_zero_right]
      simp [polyMonom]
    | succ m =>
      cases m with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_nil, List.getD_cons_zero,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hDilX, polyMul_monom_right]
        simp only [qDeriv, polyMonom, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        split_ifs <;> ring
      | succ _ =>
        simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [polyMul_zero_right]
        simp [qDeriv, qDilate, polyMonom]
  · -- (2b) Action of σ_q on ℚ[x] equals qDilate q
    intro f k
    simp only [qOpApply, polyAdd]
    rw [polyMul_monom_left, polyMul_monom_left]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul, polyMonom]
    cases k with
    | zero =>
      simp [qDilate]
    | succ m =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, qDeriv, qDilate]
      have hmul : (q - 1) * (qInt q (m + 1) * f (m + 1)) = ((q - 1) * qInt q (m + 1)) * f (m + 1) := by
        ring
      rw [hmul, qInt_mul_sub]
      split_ifs <;> ring
  · -- (2c) σ_q x = q x σ_q
    intro j k
    rw [qOpMul_two_entries, getD_qOpScale, polyMul_monom_left (n := 0) (c := q)]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [qOpMul_one_entry]
    have hLDx0 : (qOpLeftD q [polyMonom 1 1]).getD 0 (polyMonom 0 0) = polyMonom 0 1 := by
      funext t; rw [getD_qOpLeftD]; simp [hDx]
    have hLDx1 : (qOpLeftD q [polyMonom 1 1]).getD 1 (polyMonom 0 0) = polyMonom 1 q := by
      funext t; rw [getD_qOpLeftD]; simp [qDeriv, polyMonom, hDilX]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      rw [hLDx0, polyMul_monom_left, polyMul_monom_left, polyMul_monom_left]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul, polyMonom]
      split_ifs <;> (first | omega | ring)
    | succ m =>
      cases m with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_nil, List.getD_cons_zero]
        rw [hLDx1, polyMul_zero_right, zero_add, polyMul_monom_left, polyMul_monom_left]
        simp only [polyMonom]
        split_ifs <;> (first | omega | ring)
      | succ r =>
        have hLDx2 : (qOpLeftD q [polyMonom 1 1]).getD (r + 2) (polyMonom 0 0) = polyMonom 0 0 := by
          funext t; rw [getD_qOpLeftD]; simp [qDeriv, qDilate, polyMonom]
        simp only [List.getD_cons_succ, List.getD_nil]
        rw [hLDx2, polyMul_zero_right, polyMul_zero_right, polyMul_zero_right]
        simp
  · -- (2d) ∂_q σ_q = q σ_q ∂_q
    intro j k
    rw [qOpMul_D_left, getD_qOpLeftD, getD_qOpScale, polyMul_monom_left]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [qOpMul_two_entries]
    have hLD_D0 : (qOpLeftD q [polyMonom 0 0, polyMonom 0 1]).getD 0 (polyMonom 0 0) = polyMonom 0 0 := by
      funext t; rw [getD_qOpLeftD]; simp [qDeriv, polyMonom]
    have hLD_D1 : (qOpLeftD q [polyMonom 0 0, polyMonom 0 1]).getD 1 (polyMonom 0 0) = polyMonom 0 0 := by
      funext t; rw [getD_qOpLeftD]; simp [qDeriv, qDilate, polyMonom]
    have hLD_D2 : (qOpLeftD q [polyMonom 0 0, polyMonom 0 1]).getD 2 (polyMonom 0 0) = polyMonom 0 1 := by
      funext t; rw [getD_qOpLeftD]; simp [qDeriv, hDil1, polyMonom]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, ↓reduceIte, add_zero, hD1]
      rw [hLD_D0, polyMul_zero_right, polyMul_zero_right]
      simp
    | succ m =>
      cases m with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hDx_c, hDil1, hLD_D1, polyMul_zero_right, add_zero, polyMul_monom_left]
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, one_mul, polyMonom]
        split_ifs <;> ring
      | succ r =>
        cases r with
        | zero =>
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hDilX_c, hLD_D2, polyMul_zero_right, zero_add, polyMul_monom_left]
          simp only [qDeriv, polyMonom]
          split_ifs <;> (first | omega | ring)
        | succ s =>
          have hLD_D3 : (qOpLeftD q [polyMonom 0 0, polyMonom 0 1]).getD (s + 3) (polyMonom 0 0) =
              polyMonom 0 0 := by
            funext t; rw [getD_qOpLeftD]; simp [qDeriv, qDilate, polyMonom]
          simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hLD_D3, polyMul_zero_right, polyMul_zero_right]
          simp [qDeriv, qDilate, polyMonom]

/-! ## Part 3: Simplicity dichotomy between `q = 1` and `q ≠ 1` -/

private lemma part3_simplicity_dichotomy :
    (¬ ∃ xVal dVal : ℚ, dVal * xVal - 1 * xVal * dVal = 1) ∧
    (∀ q : ℚ, q ≠ 1 →
      ∃ xVal dVal : ℚ,
        dVal * xVal - q * xVal * dVal = 1 ∧ 1 + (q - 1) * xVal * dVal = 0) := by
  constructor
  · rintro ⟨xVal, dVal, h⟩
    have h0 : dVal * xVal - 1 * xVal * dVal = 0 := by ring
    rw [h0] at h
    exact zero_ne_one h
  · intro q hq
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
    refine ⟨1, (1 - q)⁻¹, ?_, ?_⟩
    · calc
        (1 - q)⁻¹ * 1 - q * 1 * (1 - q)⁻¹ = (1 - q) * (1 - q)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hne
    · calc
        1 + (q - 1) * 1 * (1 - q)⁻¹ = 1 - (1 - q) * (1 - q)⁻¹ := by ring
        _ = 1 - 1 := by rw [mul_inv_cancel₀ hne]
        _ = 0 := sub_self 1

/-! ## Part 4: Irreducibility of `ℚ[x]` as a `D_q`-module for `q > 0` -/

private lemma qDerivIter_succ_right (q : ℚ) (m : ℕ) (f : ℕ → ℚ) :
    qDerivIter q (m + 1) f = qDerivIter q m (qDeriv q f) := by
  induction m with
  | zero => rfl
  | succ r ih =>
    change qDeriv q (qDerivIter q (r + 1) f) = qDeriv q (qDerivIter q r (qDeriv q f))
    rw [ih]

private lemma part4_polynomial_module_simple :
    ∀ (q : ℚ), 0 < q →
      (∀ d : ℕ, 0 < qFact q d) ∧
      (∀ (d : ℕ) (f : ℕ → ℚ), f d ≠ 0 → (∀ k, d < k → f k = 0) →
        (∀ k, qDerivIter q d f k = polyMonom 0 (qFact q d * f d) k) ∧
        qFact q d * f d ≠ 0) := by
  intro q hq
  have hfact : ∀ d : ℕ, 0 < qFact q d := by
    intro d
    induction d with
    | zero => exact zero_lt_one
    | succ m ih => exact Rat.mul_pos (qInt_pos hq (by omega)) ih
  refine ⟨hfact, ?_⟩
  intro d
  induction d with
  | zero =>
    intro f hf0 hdeg
    refine ⟨fun k => ?_, mul_ne_zero (ne_of_gt (hfact 0)) hf0⟩
    simp only [qDerivIter, qFact, one_mul, polyMonom]
    cases k with
    | zero => simp
    | succ m => simp [hdeg (m + 1) (by omega)]
  | succ m ih =>
    intro f hfm hdeg
    set g := qDeriv q f
    have hgm : g m ≠ 0 := by
      simp only [g, qDeriv]
      exact mul_ne_zero (ne_of_gt (qInt_pos hq (by omega))) hfm
    have hgdeg : ∀ k, m < k → g k = 0 := by
      intro k hk
      simp only [g, qDeriv, hdeg (k + 1) (by omega), mul_zero]
    have hrec := (ih g hgm hgdeg).1
    refine ⟨fun k => ?_, mul_ne_zero (ne_of_gt (hfact (m + 1))) hfm⟩
    rw [qDerivIter_succ_right, hrec k]
    simp only [polyMonom, g, qDeriv, qFact]
    split_ifs <;> ring

/-! ## Part 5: Root-of-unity collapse at `q = -1` -/

private lemma part5_root_of_unity :
    (let opX : List (ℕ → ℚ) := [polyMonom 1 1]
     let opD : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 1]
     let opX2 : List (ℕ → ℚ) := [polyMonom 2 1]
     let opD2 : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 0, polyMonom 0 1]
     qOpEq (qOpMul (-1) opX2 opD) (qOpMul (-1) opD opX2) ∧
     qOpEq (qOpMul (-1) opD2 opX) (qOpMul (-1) opX opD2)) ∧
    (∀ (f : ℕ → ℚ) (k : ℕ), qDerivIter (-1) 2 f k = 0) ∧
    (∀ (k : ℕ) (f : ℕ → ℚ), (∀ i < 2 * k, f i = 0) →
      (∀ i < 2 * k, polyMul (polyMonom 1 1) f i = 0) ∧
      (∀ i < 2 * k, qDeriv (-1) f i = 0)) := by
  have hDx2 : ∀ k, qDeriv (-1) (polyMonom 2 1) k = 0 := by
    intro k
    have h := part1_qint_and_leibniz.2.2.2.2.1 (-1) 1 k
    have h2 : qInt (-1) 2 = 0 := qInt_neg_one_even 1
    rw [h, h2]
    simp [polyMonom]
  have hDilX2 : ∀ k, qDilate (-1) (polyMonom 2 1) k = polyMonom 2 1 k := by
    intro k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  have hDx : ∀ k, qDeriv (-1) (polyMonom 1 1) k = polyMonom 0 1 k := by
    intro k
    have h := part1_qint_and_leibniz.2.2.2.2.1 (-1) 0 k
    simpa [qInt_succ, qInt_zero] using h
  have hDilX : ∀ k, qDilate (-1) (polyMonom 1 1) k = polyMonom 1 (-1) k := by
    intro k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  have hDil1 : ∀ k, qDilate (-1) (polyMonom 0 1) k = polyMonom 0 1 k := by
    intro k
    simp only [qDilate, polyMonom]
    split_ifs with h
    · subst h; ring
    · ring
  have hD1 : ∀ k, qDeriv (-1) (polyMonom 0 1) k = 0 := by
    intro k
    simp [qDeriv, polyMonom]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- x² ∂_{-1} = ∂_{-1} x²
    intro j k
    rw [qOpMul_one_entry, qOpMul_D_left, getD_qOpLeftD]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, ↓reduceIte, add_zero, hDx2, polyMul_zero_right]
    | succ m =>
      cases m with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.getD_nil,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hDilX2, polyMul_monom_right]
        simp only [qDeriv, polyMonom, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        split_ifs <;> ring
      | succ _ =>
        simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [polyMul_zero_right]
        simp [qDeriv, qDilate, polyMonom]
  · -- ∂_{-1}² x = x ∂_{-1}²
    intro j k
    rw [qOpMul_D2_left, getD_qOpLeftD, qOpMul_one_entry]
    have hLDx0 : (qOpLeftD (-1) [polyMonom 1 1]).getD 0 (polyMonom 0 0) = polyMonom 0 1 := by
      funext t; rw [getD_qOpLeftD]; simp [hDx]
    have hLDx1 : (qOpLeftD (-1) [polyMonom 1 1]).getD 1 (polyMonom 0 0) = polyMonom 1 (-1) := by
      funext t; rw [getD_qOpLeftD]; simp [qDeriv, polyMonom, hDilX]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, ↓reduceIte, add_zero, hLDx0, hD1, polyMul_zero_right]
    | succ m =>
      cases m with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hLDx0, hLDx1, hDil1, polyMul_zero_right]
        have hDx_neg : qDeriv (-1) (polyMonom 1 (-1)) k = polyMonom 0 (-1) k := by
          simp only [qDeriv, polyMonom]
          split_ifs with h1 h2
          · subst h2; simp [qInt]
          · omega
          · omega
          · ring
        rw [hDx_neg]
        simp only [polyMonom]
        split_ifs <;> ring
      | succ r =>
        cases r with
        | zero =>
          have hLDx2 : (qOpLeftD (-1) [polyMonom 1 1]).getD 2 (polyMonom 0 0) = polyMonom 0 0 := by
            funext t; rw [getD_qOpLeftD]; simp [qDeriv, qDilate, polyMonom]
          simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hLDx1, hLDx2]
          rw [polyMul_monom_right]
          simp only [qDeriv, qDilate, polyMonom, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero, zero_add]
          split_ifs with h
          · subst h; ring
          · ring
        | succ s =>
          have hLDx_hi : ∀ n, 2 ≤ n →
              (qOpLeftD (-1) [polyMonom 1 1]).getD n (polyMonom 0 0) = polyMonom 0 0 := by
            intro n hn
            funext t
            rw [getD_qOpLeftD]
            cases n with
            | zero => omega
            | succ n' =>
              cases n' with
              | zero => omega
              | succ _ => simp [qDeriv, qDilate, polyMonom]
          simp only [List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hLDx_hi (s + 3) (by omega), hLDx_hi (s + 2) (by omega), polyMul_zero_right]
          simp [qDeriv, qDilate, polyMonom]
  · -- ∂_{-1}² f = 0 for all f ∈ ℚ[x]
    intro f k
    simp only [qDerivIter, qDeriv]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : m + m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, qInt_neg_one_even, zero_mul, mul_zero]
    · have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, qInt_neg_one_even, zero_mul]
  · -- x^{2k} ℚ[x] is a D_{-1}-submodule
    intro k f hf
    constructor
    · intro i hi
      rw [polyMul_monom_left]
      split_ifs with h
      · rw [hf (i - 1) (by omega), mul_zero]
      · rfl
    · intro i hi
      unfold qDeriv
      by_cases hlt : i + 1 < 2 * k
      · rw [hf (i + 1) hlt, mul_zero]
      · have heq : i + 1 = 2 * k := by omega
        rw [heq, qInt_neg_one_even, zero_mul]

end OMA.P_mo_452066

theorem OMA.solution : type_of% @OMA.S_mo_452066.main :=
  ⟨OMA.P_mo_452066.part1_qint_and_leibniz,
   OMA.P_mo_452066.part2_qweyl_and_sigma,
   OMA.P_mo_452066.part3_simplicity_dichotomy,
   OMA.P_mo_452066.part4_polynomial_module_simple,
   OMA.P_mo_452066.part5_root_of_unity⟩
