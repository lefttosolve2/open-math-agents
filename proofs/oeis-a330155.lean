import OMAStatements.S_oeis_a330155
import Mathlib

/-!
Proof of the conjectured closed form for the diagonals of OEIS A330155.

* Relabeling: one round on the stack 1..n leaves the stack `phi n` applied to 1..n-1,
  where `phi n 1 = n`, `phi n j = j - 1` for `2 <= j <= ceiling(n/2)`, and `phi n j = j`
  otherwise. Since a round only looks at positions, `T n (k+1) = phi n (T (n-1) k)`.
* So the diagonal `X m k = T (m+k-1) k` satisfies `X m 1 = z` and
  `X m (k+1) = phi (m+k) (X m k)`: a value counts down to 1, jumps to the current stack
  size, stays there while it is in the lower half, then counts down again.
* With `C x + m - 1 = G * 3^x` (and `G = m + z - 1`), the phase between `C (j-1)` and
  `C j` has length `2 D j`: `D j` rounds at the value `D j + 1`, then a countdown to 1.
-/

namespace OMA.A330155Proof

open OMA.S_oeis_a330155

def phi (n j : ℕ) : ℕ := if j = 1 then n else if j ≤ (n + 1) / 2 then j - 1 else j

theorem step_map (l : List ℕ) (g : ℕ → ℕ) : step (l.map g) = (step l).map g := by
  unfold step
  rw [List.length_map, List.eraseIdx_map, ← List.map_reverse]
  cases (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse with
  | nil => simp
  | cons b rest => simp [List.map_reverse]

theorem eidx (A R : List ℕ) (x : ℕ) : (A ++ x :: R).eraseIdx A.length = A ++ R := by
  simp [List.eraseIdx_eq_take_drop_succ]

theorem range_split (p r : ℕ) : List.range' 1 (p + 1 + (r + 1)) =
    List.range' 1 p ++ (p + 1) :: (List.range' (p + 2) r ++ [p + 1 + (r + 1)]) := by
  have h1 := (List.range'_append_1 (s := 1) (m := p) (n := r + 2))
  have h2 : List.range' (1 + p) (r + 2) = (p + 1) :: List.range' (p + 2) (r + 1) := by
    rw [List.range'_succ, show 1 + p = p + 1 by omega]
  have h3 : List.range' (p + 2) (r + 1) = List.range' (p + 2) r ++ [p + (r + 2)] := by
    rw [List.range'_concat]; congr 2; omega
  rw [show p + 1 + (r + 1) = p + (r + 2) by omega, ← h1, h2, h3]

theorem range_split' (p r : ℕ) : List.range' 1 (p + 1 + r) =
    1 :: (List.range' 2 p ++ List.range' (p + 2) r) := by
  rw [show p + 1 + r = (p + r) + 1 by omega, List.range'_succ]
  congr 1
  have := (List.range'_append_1 (s := 2) (m := p) (n := r))
  rw [show 1 + 1 = 2 by rfl, ← this, show 2 + p = p + 2 by omega]

theorem step_range (p r : ℕ) (hn : (p + 1 + (r + 1) + 1) / 2 - 1 = p) :
    step (List.range' 1 (p + 1 + (r + 1))) =
      (List.range' 1 (p + 1 + r)).map (phi (p + 1 + (r + 1))) := by
  rw [range_split, range_split']
  unfold step
  have hl : (List.range' 1 p ++ (p + 1) :: (List.range' (p + 2) r ++ [p + 1 + (r + 1)])).length = p + 1 + (r + 1) := by
    simp; omega
  rw [hl, hn]
  have := eidx (List.range' 1 p) (List.range' (p + 2) r ++ [p + 1 + (r + 1)]) (p + 1)
  rw [List.length_range'] at this
  rw [this, ← List.append_assoc, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.reverse_reverse, List.map_cons, List.map_append]
  have hphi1 : phi (p + 1 + (r + 1)) 1 = p + 1 + (r + 1) := by simp [phi]
  rw [hphi1]
  congr 2
  · rw [List.map_congr_left (g := fun x => x - 1)]
    · rw [List.map_sub_range' (a := 1) (s := 2) (by norm_num) p]
    · intro x hx
      rw [List.mem_range'] at hx
      unfold phi
      split_ifs <;> omega
  · rw [List.map_congr_left (g := id)]
    · simp
    · intro x hx
      rw [List.mem_range'] at hx
      unfold phi
      split_ifs <;> simp_all <;> omega

theorem length_step (l : List ℕ) : (step l).length = l.length - 1 := by
  unfold step
  have hlen : (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse.length = l.length - 1 := by
    rw [List.length_reverse, List.length_eraseIdx]
    split_ifs with h
    · rfl
    · have : l.length = 0 := by omega
      omega
  revert hlen
  cases (l.eraseIdx ((l.length + 1) / 2 - 1)).reverse with
  | nil => intro h; simp at h ⊢; omega
  | cons b rest => intro h; simp at h ⊢; omega

theorem length_iter (j : ℕ) (l : List ℕ) : (step^[j] l).length = l.length - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', length_step, ih]; omega

theorem iter_map (j : ℕ) (l : List ℕ) (g : ℕ → ℕ) :
    step^[j] (l.map g) = (step^[j] l).map g := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_map]

/-- The middle card of a stack. -/
def mid (l : List ℕ) : ℕ := l.getD ((l.length + 1) / 2 - 1) 0

theorem mid_map (l : List ℕ) (g : ℕ → ℕ) (h : 0 < l.length) : mid (l.map g) = g (mid l) := by
  unfold mid
  have hi : (l.length + 1) / 2 - 1 < l.length := by omega
  simp [List.getD_eq_getElem?_getD, hi]

theorem T_eq_mid (n k : ℕ) : T n k = mid (step^[k - 1] (List.range' 1 n)) := rfl

theorem step_range_n (n : ℕ) (hn : 2 ≤ n) :
    step (List.range' 1 n) = (List.range' 1 (n - 1)).map (phi n) := by
  have h := step_range ((n + 1) / 2 - 1) (n - (n + 1) / 2 - 1) (by omega)
  have e1 : (n + 1) / 2 - 1 + 1 + (n - (n + 1) / 2 - 1 + 1) = n := by omega
  have e2 : (n + 1) / 2 - 1 + 1 + (n - (n + 1) / 2 - 1) = n - 1 := by omega
  rw [e1, e2] at h
  exact h

theorem T_one (n : ℕ) (hn : 1 ≤ n) : T n 1 = (n + 1) / 2 := by
  rw [T_eq_mid]
  simp only [Nat.sub_self, Function.iterate_zero, id]
  unfold mid
  have hi : (n + 1) / 2 - 1 < n := by omega
  rw [List.length_range', List.getD_eq_getElem?_getD, List.getElem?_range' hi]
  simp
  omega

theorem T_succ (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    T n (k + 1) = phi n (T (n - 1) k) := by
  rw [T_eq_mid, T_eq_mid, Nat.add_sub_cancel]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply, step_range_n n hn, iter_map, Nat.add_sub_cancel]
  apply mid_map
  rw [length_iter, List.length_range']
  omega

/-- The m-th diagonal. -/
def X (m k : ℕ) : ℕ := T (m + k - 1) k

theorem X_one (m : ℕ) (hm : 1 ≤ m) : X m 1 = z m := by
  unfold X z; rw [show m + 1 - 1 = m by omega]; exact T_one m hm

theorem X_succ (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) : X m (k + 1) = phi (m + k) (X m k) := by
  unfold X
  rw [show m + (k + 1) - 1 = m + k by omega, T_succ (m + k) k (by omega) hk (by omega),
    show m + k - 1 = m + k - 1 by rfl]

theorem G_eq (m : ℕ) (hm : 1 ≤ m) : G m = m + z m - 1 := by
  unfold G z; split_ifs <;> omega

theorem B_add (m x : ℕ) : B m x + G m = G m * 3 ^ x := by
  induction x with
  | zero => simp [B]
  | succ x ih =>
    unfold B at *
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith

theorem C_eq (m x : ℕ) (hm : 1 ≤ m) : C m x + m - 1 = G m * 3 ^ x := by
  have hG := G_eq m hm
  have hB := B_add m x
  unfold C
  split_ifs with hx
  · subst hx; simp; omega
  · omega

theorem G_pos (m : ℕ) (hm : 1 ≤ m) : m ≤ G m := by
  have := G_eq m hm; unfold z at this; omega

/-- Countdown from z at the start. -/
theorem X_start (m : ℕ) (hm : 1 ≤ m) : ∀ i, i + 1 ≤ z m → X m (i + 1) = z m - i := by
  intro i
  induction i with
  | zero => intro _; rw [X_one m hm]; simp
  | succ i ih =>
    intro hi
    rw [X_succ m (i + 1) hm (by omega), ih (by omega)]
    unfold phi; unfold z at *
    split_ifs <;> omega

/-- One phase: from the value 1 at round c0, with c0 + m - 1 = d. -/
theorem X_phase (m c0 d : ℕ) (hm : 1 ≤ m) (hc0 : 1 ≤ c0) (hd : c0 + m - 1 = d)
    (h1 : X m c0 = 1) :
    (∀ i, 1 ≤ i → i ≤ d → X m (c0 + i) = d + 1) ∧
    (∀ i, i ≤ d → X m (c0 + d + i) = d + 1 - i) := by
  have hA : ∀ i, 1 ≤ i → i ≤ d → X m (c0 + i) = d + 1 := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      intro hid
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [X_succ m c0 hm hc0, h1]; unfold phi; simp; omega
      · rw [show c0 + (i + 1) = c0 + i + 1 by ring, X_succ m (c0 + i) hm (by omega),
          ih hipos (by omega)]
        unfold phi; split_ifs <;> omega
  refine ⟨hA, ?_⟩
  intro i
  induction i with
  | zero =>
    intro _
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · omega
    · simpa using hA d hdpos le_rfl
  | succ i ih =>
    intro hid
    rw [show c0 + d + (i + 1) = c0 + d + i + 1 by ring, X_succ m (c0 + d + i) hm (by omega),
      ih (by omega)]
    unfold phi; split_ifs <;> omega

theorem C_pos (m x : ℕ) (hm : 1 ≤ m) : 1 ≤ C m x := by
  have h := C_eq m x hm
  have hG := G_pos m hm
  have h3 : m ≤ G m * 3 ^ x := le_trans hG (Nat.le_mul_of_pos_right _ (by positivity))
  omega

theorem C_succ (m j : ℕ) (hm : 1 ≤ m) : C m (j + 1) = C m j + 2 * D m (j + 1) := by
  have h1 := C_eq m j hm
  have h2 := C_eq m (j + 1) hm
  have h3 : G m * 3 ^ (j + 1) = 3 * (G m * 3 ^ j) := by ring
  have h4 : D m (j + 1) = G m * 3 ^ j := by unfold D; rw [Nat.add_sub_cancel]
  rw [h3] at h2
  rw [h4]
  have h5 : m ≤ G m * 3 ^ j := le_trans (G_pos m hm) (Nat.le_mul_of_pos_right _ (by positivity))
  omega

theorem X_C (m : ℕ) (hm : 1 ≤ m) : ∀ j, X m (C m j) = 1 := by
  intro j
  induction j with
  | zero =>
    have hz : 1 ≤ z m := by unfold z; omega
    have := X_start m hm (z m - 1) (by omega)
    rw [show z m - 1 + 1 = z m by omega] at this
    rw [show C m 0 = z m from if_pos rfl, this]; omega
  | succ j ih =>
    have hd : C m j + m - 1 = D m (j + 1) := by
      unfold D; rw [Nat.add_sub_cancel]; exact C_eq m j hm
    have := (X_phase m (C m j) (D m (j + 1)) hm (C_pos m j hm) hd ih).2 (D m (j + 1)) le_rfl
    rw [C_succ m j hm, show C m j + 2 * D m (j + 1) = C m j + D m (j + 1) + D m (j + 1) by ring,
      this]
    omega

theorem C_ge (m x : ℕ) (hm : 1 ≤ m) : x < C m x := by
  have h := C_eq m x hm
  have hG := G_pos m hm
  have hP : x < 3 ^ x := Nat.lt_pow_self (by norm_num)
  have h4 : m * 3 ^ x ≤ G m * 3 ^ x := Nat.mul_le_mul_right _ hG
  have h5 : m + 3 ^ x ≤ m * 3 ^ x + 1 := by nlinarith
  omega

theorem S_eq (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) : X m k = S m k := by
  unfold S
  split_ifs with h0 h1
  · have := X_start m hm (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    rw [this]; omega
  all_goals
    have hne : k ∈ {x : ℕ | k ≤ C m x} := (C_ge m k hm).le
    have hmem : k ≤ C m (y m k) := Nat.sInf_mem ⟨k, hne⟩
    have hy0 : y m k ≠ 0 := by
      intro h; rw [h] at hmem; simp [C] at hmem; omega
    obtain ⟨j, hj⟩ : ∃ j, y m k = j + 1 := ⟨y m k - 1, by omega⟩
    have hlt : ¬ k ≤ C m j := by
      intro hc
      have := Nat.sInf_le (s := {x : ℕ | k ≤ C m x}) hc
      change y m k ≤ j at this
      omega
    rw [hj] at hmem ⊢
    have hd : C m j + m - 1 = D m (j + 1) := by
      unfold D; rw [Nat.add_sub_cancel]; exact C_eq m j hm
    have hph := X_phase m (C m j) (D m (j + 1)) hm (C_pos m j hm) hd (X_C m hm j)
    have hCs := C_succ m j hm
  · rw [hj] at h1
    have := hph.1 (k - C m j) (by omega) (by omega)
    rw [show C m j + (k - C m j) = k by omega] at this
    exact this
  · rw [hj] at h1
    have := hph.2 (k - C m j - D m (j + 1)) (by omega)
    rw [show C m j + D m (j + 1) + (k - C m j - D m (j + 1)) = k by omega] at this
    rw [this]; omega

end OMA.A330155Proof

open OMA.S_oeis_a330155 OMA.A330155Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a330155.main := by
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hkz
    have := X_start m hm (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    rw [show z m - k + 1 = z m - (k - 1) by omega]
    exact this
  · intro x
    exact X_C m hm x
  · intro k hk
    exact S_eq m k hm hk
