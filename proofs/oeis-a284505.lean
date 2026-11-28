import OMAStatements.S_oeis_a284505
import Mathlib

/-!
Proof idea. Put `λ = 1 - √3` (the contracting eigenvalue of the morphism `0 ↦ 1`, `1 ↦ 1100`)
and `ℓ(w) = #0(w) + λ * #1(w)`. Then `ℓ(σ w) = λ * ℓ(w)`. Every prefix of `σ v` is
`σ (prefix of v)` followed by a proper prefix of one image. Tracking the letter that follows the
prefix gives the invariants `ℓ ∈ [√3/3 - 3, 4√3/3]` before a `1` and
`ℓ ∈ [-2 - 2√3/3, 4√3/3 - 1]` before a `0`. Both discrepancies are multiples of `ℓ`:
`n * r - u n = (1 + √3) / 2 * ℓ` and `n * s - v n = -ℓ`.
-/

namespace OMA.P284505

open OMA.S_oeis_a284505

/-- The contracting linear form. -/
noncomputable def ell (l : List ℕ) : ℝ := (l.count 0 : ℝ) + (1 - Real.sqrt 3) * (l.count 1 : ℝ)

/-- All letters are `0` or `1`. -/
def Bin (l : List ℕ) : Prop := ∀ y ∈ l, y = 0 ∨ y = 1

lemma iter_zero : iter 0 = [1] := rfl

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  simp only [iter, Function.iterate_succ_apply']

lemma bin_sigma (x : ℕ) : Bin (sigma x) := by
  intro y hy
  unfold sigma at hy
  split at hy <;> simp at hy <;> omega

lemma bin_flatMap (v : List ℕ) : Bin (v.flatMap sigma) := by
  intro y hy
  rw [List.mem_flatMap] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact bin_sigma x y hx

lemma bin_iter (k : ℕ) : Bin (iter k) := by
  cases k with
  | zero => intro y hy; simp [iter_zero] at hy; omega
  | succ k => rw [iter_succ]; exact bin_flatMap _

lemma bin_take (l : List ℕ) (h : Bin l) (m : ℕ) : Bin (l.take m) :=
  fun y hy => h y (List.mem_of_mem_take hy)

lemma count01 (l : List ℕ) (h : Bin l) : l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rcases hx with rfl | rfl <;> simp [List.count_cons] <;> omega

lemma count_sigma (v : List ℕ) (h : Bin v) :
    (v.flatMap sigma).count 0 = 2 * v.count 1 ∧
      (v.flatMap sigma).count 1 = v.count 0 + 2 * v.count 1 := by
  induction v with
  | nil => simp
  | cons x v ih =>
    have hx := h x (by simp)
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (by simp [hy]))
    rcases hx with rfl | rfl <;>
      simp [List.flatMap_cons, List.count_append, sigma, List.count_cons, h1, h2] <;> omega

lemma ell_append (l l' : List ℕ) : ell (l ++ l') = ell l + ell l' := by
  unfold ell
  rw [List.count_append, List.count_append]
  push_cast
  ring

lemma ell_flatMap (v : List ℕ) (h : Bin v) :
    ell (v.flatMap sigma) = (1 - Real.sqrt 3) * ell v := by
  obtain ⟨h1, h2⟩ := count_sigma v h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold ell
  rw [h1, h2]
  push_cast
  ring_nf
  rw [h3]
  ring

lemma desub (v : List ℕ) (m : ℕ) (hm : m < (v.flatMap sigma).length) :
    ∃ m' j : ℕ, m' < v.length ∧ j < (sigma (v.getD m' 0)).length ∧
      (v.flatMap sigma).take m = (v.take m').flatMap sigma ++ (sigma (v.getD m' 0)).take j ∧
      (v.flatMap sigma).getD m 0 = (sigma (v.getD m' 0)).getD j 0 := by
  induction v generalizing m with
  | nil => simp at hm
  | cons x v ih =>
    rw [List.flatMap_cons] at hm ⊢
    by_cases hs : m < (sigma x).length
    · refine ⟨0, m, by simp, by simpa using hs, ?_, ?_⟩
      · simp [List.take_append, List.take_of_length_le, hs.le, Nat.sub_eq_zero_of_le hs.le]
      · simp [List.getElem?_append_left hs]
    · push Not at hs
      obtain ⟨m₂, rfl⟩ : ∃ m₂, m = (sigma x).length + m₂ := ⟨m - (sigma x).length, by omega⟩
      have hm₂ : m₂ < (v.flatMap sigma).length := by
        rw [List.length_append] at hm; omega
      obtain ⟨m', j, h1, h2, h3, h4⟩ := ih m₂ hm₂
      refine ⟨m' + 1, j, by simp; omega, by simpa using h2, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, h3]
        simp [List.flatMap_cons]
      · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, h4]
        simp

lemma iter_head (k : ℕ) : ∃ t, iter k = 1 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨[1, 0, 0] ++ t.flatMap sigma, by rw [iter_succ, ht]; simp [sigma]⟩

lemma length_flatMap_ge (t : List ℕ) : t.length ≤ (t.flatMap sigma).length := by
  induction t with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append]
    have : 1 ≤ (sigma x).length := by unfold sigma; split <;> simp
    rw [List.length_cons]; omega

lemma length_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter_zero]
  | succ k ih =>
    obtain ⟨t, ht⟩ := iter_head k
    have h := length_flatMap_ge t
    rw [iter_succ, ht, List.flatMap_cons, List.length_append]
    rw [ht, List.length_cons] at ih
    have h4 : (sigma 1).length = 4 := rfl
    rw [h4]
    omega

lemma iter_prefix_succ (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0, 0], by simp [iter_succ, iter_zero, sigma]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap sigma, ?_⟩
    calc iter (k + 1) ++ t.flatMap sigma = (iter k).flatMap sigma ++ t.flatMap sigma := by
          rw [iter_succ]
      _ = (iter k ++ t).flatMap sigma := by rw [List.flatMap_append]
      _ = (iter (k + 1)).flatMap sigma := by rw [ht]
      _ = iter (k + 1 + 1) := (iter_succ _).symm

lemma iter_prefix (k k' : ℕ) (h : k ≤ k') : iter k <+: iter k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (iter_prefix_succ _)

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hk : i ≤ (iter k).length) :
    a i = (iter k).getD (i - 1) 0 := by
  unfold a
  rcases le_total i k with h | h
  · obtain ⟨t, ht⟩ := iter_prefix i k h
    have := length_iter i
    rw [← ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := iter_prefix k i h
    rw [← ht, List.getD_append _ _ _ _ (by omega)]

lemma getD_bin (l : List ℕ) (h : Bin l) (m : ℕ) (hm : m < l.length) :
    l.getD m 0 = 0 ∨ l.getD m 0 = 1 := by
  apply h
  rw [List.getD_eq_getElem _ _ hm]
  exact List.getElem_mem hm

lemma take_succ_getD (l : List ℕ) (m : ℕ) (hm : m < l.length) :
    l.take (m + 1) = l.take m ++ [l.getD m 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, List.getD_eq_getElem _ _ hm]
  rfl

/-- The graph-directed strict invariant. -/
lemma inv (k : ℕ) : ∀ m < (iter k).length,
    ((iter k).getD m 0 = 1 →
      Real.sqrt 3 / 3 - 3 ≤ ell ((iter k).take m) ∧ ell ((iter k).take m) ≤ 4 * Real.sqrt 3 / 3) ∧
    ((iter k).getD m 0 = 0 →
      -2 - 2 * Real.sqrt 3 / 3 ≤ ell ((iter k).take m) ∧
        ell ((iter k).take m) ≤ 4 * Real.sqrt 3 / 3 - 1) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  induction k with
  | zero =>
    intro m hm
    simp [iter_zero] at hm
    subst hm
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · have h0 : ell ((iter 0).take 0) = 0 := by simp [ell]
      rw [h0]
      constructor <;> linarith
    · simp [iter_zero] at h
  | succ k ih =>
    intro m hm
    rw [iter_succ] at hm ⊢
    obtain ⟨m', j, h1, h2, h3', h4⟩ := desub (iter k) m hm
    have hbin := bin_take (iter k) (bin_iter k) m'
    rw [h3', h4, ell_append, ell_flatMap _ hbin]
    have ihm := ih m' h1
    set x := ell ((iter k).take m') with hx
    rcases getD_bin (iter k) (bin_iter k) m' h1 with hc | hc
    · -- the image is `[1]`
      rw [hc] at h2 ⊢
      obtain ⟨hL, hU⟩ := ihm.2 hc
      simp [sigma] at h2
      subst h2
      simp [sigma, ell]
      have hsm : (0 : ℝ) ≤ Real.sqrt 3 - 1 := by linarith
      constructor <;>
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hsm, mul_nonneg (sub_nonneg.mpr hU) hsm]
    · rw [hc] at h2 ⊢
      obtain ⟨hL, hU⟩ := ihm.1 hc
      have hsig : sigma 1 = [1, 1, 0, 0] := rfl
      rw [hsig] at h2 ⊢
      simp at h2
      have hsm : (0 : ℝ) ≤ Real.sqrt 3 - 1 := by linarith
      interval_cases j <;> simp [ell] <;> constructor <;>
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hsm, mul_nonneg (sub_nonneg.mpr hU) hsm]

/-- Counting through `Nat.count`. -/
lemma count_eq (b k N : ℕ) (hN : N ≤ (iter k).length) :
    Nat.count (fun i => 1 ≤ i ∧ a i = b) (N + 1) = ((iter k).take N).count b := by
  induction N with
  | zero => simp [Nat.count_succ]
  | succ N ih =>
    rw [Nat.count_succ, ih (by omega), take_succ_getD _ _ (by omega), List.count_append,
      a_eq k (N + 1) (by omega) hN]
    simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, true_and]
    by_cases h : (iter k).getD N 0 = b <;> simp [h, List.count_cons]

/-- Every prefix satisfies the coarse bound. -/
lemma ell_bound (k m : ℕ) (hm : m < (iter k).length) :
    -4 < ell ((iter k).take m) ∧ ell ((iter k).take m) < 3 := by
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 7 / 4 := by
    rw [show (7 / 4 : ℝ) = Real.sqrt ((7 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h := inv k m hm
  rcases getD_bin (iter k) (bin_iter k) m hm with hc | hc
  · obtain ⟨hL, hU⟩ := h.2 hc
    constructor <;> linarith
  · obtain ⟨hL, hU⟩ := h.1 hc
    constructor <;> linarith

/-- The `n`-th occurrence of `b` exists, with its prefix data. -/
lemma nth_occ (b n : ℕ) (hb : b = 0 ∨ b = 1) (hn : 1 ≤ n) :
    ∃ N, 1 ≤ N ∧ a N = b ∧ Nat.count (fun i => 1 ≤ i ∧ a i = b) N = n - 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 17 / 10 < Real.sqrt 3 := by
    rw [show (17 / 10 : ℝ) = Real.sqrt ((17 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 7 / 4 := by
    rw [show (7 / 4 : ℝ) = Real.sqrt ((7 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set p : ℕ → Prop := fun i => 1 ≤ i ∧ a i = b with hp
  have hex : ∃ N, n ≤ Nat.count p (N + 1) := by
    refine ⟨4 * n + 8, ?_⟩
    have hlen := length_iter (4 * n + 8)
    rw [count_eq b (4 * n + 8) (4 * n + 8) (by omega)]
    set l := (iter (4 * n + 8)).take (4 * n + 8) with hl
    have hlen' : l.length = 4 * n + 8 := by rw [hl, List.length_take]; omega
    have h01 := count01 l (bin_take _ (bin_iter _) _)
    obtain ⟨hL, hU⟩ := ell_bound (4 * n + 8) (4 * n + 8) (by omega)
    rw [← hl] at hL hU
    unfold ell at hL hU
    have hc : ((l.count 0 : ℕ) : ℝ) + (l.count 1 : ℝ) = 4 * (n : ℝ) + 8 := by
      have := congrArg (fun t : ℕ => (t : ℝ)) h01
      simp only [Nat.cast_add] at this
      rw [this, hlen']; push_cast; ring
    by_contra hcon
    push Not at hcon
    rcases hb with rfl | rfl
    · have hle : (l.count 0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : l.count 0 ≤ n - 1 := by omega
        have := (Nat.cast_le (α := ℝ)).mpr this
        rw [Nat.cast_sub hn] at this; simpa using this
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 3 - 1 by linarith) (show (0 : ℝ) < n by linarith)]
    · have hle : (l.count 1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : l.count 1 ≤ n - 1 := by omega
        have := (Nat.cast_le (α := ℝ)).mpr this
        rw [Nat.cast_sub hn] at this; simpa using this
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 3 - 1 by linarith) (show (0 : ℝ) < n by linarith)]
  have hfind : ∃ N, n ≤ Nat.count p (N + 1) ∧ ∀ M < N, ¬ n ≤ Nat.count p (M + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun M hM => Nat.find_min hex hM⟩
  obtain ⟨N, hN, hmin⟩ := hfind
  have hN0 : 1 ≤ N := by
    by_contra h0
    push Not at h0
    have : N = 0 := by omega
    rw [this] at hN
    simp [Nat.count_succ, hp] at hN
    omega
  have hprev : Nat.count p N < n := by
    have := hmin (N - 1) (by omega)
    rw [Nat.sub_add_cancel hN0] at this
    omega
  rw [Nat.count_succ] at hN
  by_cases hpN : p N
  · refine ⟨N, hN0, hpN.2, ?_⟩
    show Nat.count p N = n - 1
    simp [hpN] at hN
    omega
  · simp [hpN] at hN
    omega

end OMA.P284505

open OMA.S_oeis_a284505 OMA.P284505 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284505.main := by
  intro n hn
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- the general shape of both halves
  have key : ∀ b : ℕ, (b = 0 ∨ b = 1) → ∃ N, 1 ≤ N ∧
      Nat.nth (fun i => 1 ≤ i ∧ OMA.S_oeis_a284505.a i = b) (n - 1) = N ∧
      ∃ x : ℝ, ((b = 1 → Real.sqrt 3 / 3 - 3 ≤ x ∧ x ≤ 4 * Real.sqrt 3 / 3) ∧
        (b = 0 → -2 - 2 * Real.sqrt 3 / 3 ≤ x ∧ x ≤ 4 * Real.sqrt 3 / 3 - 1)) ∧
      ell (((iter N).take N)) = x + (if b = 0 then 1 else 1 - Real.sqrt 3) ∧
      ((iter N).take N).count b = n ∧ ((iter N).take N).length = N := by
    intro b hb
    obtain ⟨N, hN1, haN, hcnt⟩ := nth_occ b n hb hn
    refine ⟨N, hN1, ?_, ?_⟩
    · have := Nat.nth_count (p := fun i => 1 ≤ i ∧ OMA.S_oeis_a284505.a i = b) ⟨hN1, haN⟩
      rw [hcnt] at this
      exact this
    · have hlen := length_iter N
      have hm : N - 1 < (iter N).length := by omega
      have hget : (iter N).getD (N - 1) 0 = b := by rw [← a_eq N N hN1 (by omega)]; exact haN
      refine ⟨ell ((iter N).take (N - 1)), ?_, ?_, ?_, ?_⟩
      · have := inv N (N - 1) hm
        rw [hget] at this
        exact this
      · have hts := take_succ_getD (iter N) (N - 1) hm
        rw [Nat.sub_add_cancel hN1] at hts
        rw [hts, ell_append, hget]
        rcases hb with rfl | rfl <;> simp [ell]
      · have hc := count_eq b N N (by omega)
        have hcs := Nat.count_succ (fun i => 1 ≤ i ∧ OMA.S_oeis_a284505.a i = b) N
        rw [hc, hcnt] at hcs
        simp [hN1, haN] at hcs
        omega
      · rw [List.length_take]; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN1, hnth, x, ⟨-, hx⟩, hell, hcnt, hlen⟩ := key 0 (Or.inl rfl)
    obtain ⟨hL, hU⟩ := hx rfl
    have hu : OMA.S_oeis_a284505.u n = N := by
      rw [OMA.S_oeis_a284505.u]; exact hnth
    rw [hu]
    set l := (iter N).take N with hl
    have h01 := count01 l (bin_take _ (bin_iter _) _)
    rw [hcnt, hlen] at h01
    rw [if_pos rfl] at hell
    unfold ell at hell
    rw [hcnt] at hell
    have hc1 : (l.count 1 : ℝ) = (N : ℝ) - n := by
      have : l.count 1 = N - n := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hc1] at hell
    have hE : (n : ℝ) * ((3 + Real.sqrt 3) / 2) - N = (1 + Real.sqrt 3) / 2 * (x + 1) := by
      rw [← hell]
      linear_combination ((N : ℝ) - n) / 2 * h3
    unfold OMA.S_oeis_a284505.r
    rw [hE]
    have hp : 0 ≤ 1 + Real.sqrt 3 := by linarith
    have hs3 : Real.sqrt 3 < 9 / 5 := by
      rw [show (9 / 5 : ℝ) = Real.sqrt ((9 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show -1 - 2 * Real.sqrt 3 / 3 ≤ x + 1 by linarith) hp]
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ 4 * Real.sqrt 3 / 3 by linarith) hp]
  · obtain ⟨N, hN1, hnth, x, ⟨hx, -⟩, hell, hcnt, hlen⟩ := key 1 (Or.inr rfl)
    obtain ⟨hL, hU⟩ := hx rfl
    have hv : OMA.S_oeis_a284505.v n = N := by
      rw [OMA.S_oeis_a284505.v]; exact hnth
    rw [hv]
    set l := (iter N).take N with hl
    have h01 := count01 l (bin_take _ (bin_iter _) _)
    rw [hcnt, hlen] at h01
    rw [if_neg one_ne_zero] at hell
    unfold ell at hell
    rw [hcnt] at hell
    have hc0 : (l.count 0 : ℝ) = (N : ℝ) - n := by
      have : l.count 0 = N - n := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hc0] at hell
    unfold OMA.S_oeis_a284505.s
    constructor <;> linarith
