import OMAStatements.S_oeis_a286047
import Mathlib

/-!
Proof idea. The Thue-Morse word is the concatenation of the 2-blocks `B (t k)` of its own letters
(`B 0 = 01`, `B 1 = 10`). Scanning `B s₀ B s₁ ...`, the factor `011` can only start a block `01` that
is followed by a block `10`, so the transform maps the tokens `[1]`, `[0, 1]` and `[0]` (a `0`
followed by `0` or by nothing) of `s` to the blocks `10`, `10` and `01` (`tr_B`). The transform is
therefore again a concatenation of 2-blocks with exactly one `0` each, and the `n`-th `0` lies in
the `n`-th block, at position `2n - 1` or `2n`.
-/

namespace OMA.P286047

open OMA.S_oeis_a286047

def B (b : ℕ) : List ℕ := if b = 0 then [0, 1] else [1, 0]

/-- The tokens of a bit word, coded by the block they produce (0 for `01`, 1 for `10`). -/
def code : List ℕ → List ℕ
  | [] => []
  | [0] => [0]
  | 0 :: 0 :: s => 0 :: code (0 :: s)
  | 0 :: _ :: s => 1 :: code s
  | _ :: s => 1 :: code s

lemma tr_011 (t : List ℕ) : tr (0 :: 1 :: 1 :: t) = 1 :: tr t := by simp [tr]

lemma tr_00 (t : List ℕ) : tr (0 :: 0 :: t) = 0 :: tr (0 :: t) := by simp [tr]

lemma tr_010 (t : List ℕ) : tr (0 :: 1 :: 0 :: t) = 0 :: tr (1 :: 0 :: t) := by simp [tr]

lemma tr_1 (t : List ℕ) : tr (1 :: t) = 1 :: tr t := by simp [tr]

lemma B_flat (b : ℕ) (s : List ℕ) : (b :: s).flatMap B = B b ++ s.flatMap B := by
  simp [List.flatMap_cons]

lemma tr_zero_B (s : List ℕ) : tr (0 :: s.flatMap B) = 0 :: tr (s.flatMap B) := by
  cases s with
  | nil => simp [tr]
  | cons b s =>
    rw [B_flat]
    by_cases hb : b = 0
    · simp only [B, hb, if_true, List.cons_append, List.nil_append]
      rw [tr_00]
    · simp only [B, hb, if_false, List.cons_append, List.nil_append]
      rw [tr_010]

lemma tr_B (s : List ℕ) : tr (s.flatMap B) = (code s).flatMap B := by
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | _ L ih =>
    match s with
    | [] => simp [tr, code]
    | [0] => simp [B, code, tr]
    | 0 :: 0 :: s =>
      have e : (0 :: 0 :: s).flatMap B = 0 :: 1 :: (0 :: s).flatMap B := by
        simp [B, List.flatMap_cons]
      rw [e, show (0 :: s).flatMap B = 0 :: 1 :: s.flatMap B by simp [B, List.flatMap_cons],
        tr_010, tr_1, ← show (0 :: s).flatMap B = 0 :: 1 :: s.flatMap B by simp [B, List.flatMap_cons],
        ih (0 :: s).length (by simp at h ⊢; omega) (0 :: s) rfl]
      simp [code, B, List.flatMap_cons]
    | 0 :: (b + 1) :: s =>
      have e : (0 :: (b + 1) :: s).flatMap B = 0 :: 1 :: 1 :: 0 :: s.flatMap B := by
        simp [B, List.flatMap_cons]
      rw [e, tr_011, tr_zero_B, ih s.length (by simp at h ⊢; omega) s rfl]
      simp [code, B, List.flatMap_cons]
    | (b + 1) :: s =>
      have e : ((b + 1) :: s).flatMap B = 1 :: 0 :: s.flatMap B := by
        simp [B, List.flatMap_cons]
      rw [e, tr_1, tr_zero_B, ih s.length (by simp at h ⊢; omega) s rfl]
      simp [code, B, List.flatMap_cons]

lemma code_ne_nil (s : List ℕ) (h : s ≠ []) : code s ≠ [] := by
  match s with
  | [] => exact absurd rfl h
  | [0] => simp [code]
  | 0 :: 0 :: s => simp [code]
  | 0 :: (b + 1) :: s => simp [code]
  | (b + 1) :: s => simp [code]

lemma length_le_code (s : List ℕ) : s.length ≤ 2 * (code s).length := by
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | _ L ih =>
    match s with
    | [] => simp at h; omega
    | [0] => simp [code] at h ⊢; omega
    | 0 :: 0 :: s =>
      have := ih (0 :: s).length (by simp at h ⊢; omega) (0 :: s) rfl
      simp [code] at h this ⊢; omega
    | 0 :: (b + 1) :: s =>
      have := ih s.length (by simp at h ⊢; omega) s rfl
      simp [code] at h this ⊢; omega
    | (b + 1) :: s =>
      have := ih s.length (by simp at h ⊢; omega) s rfl
      simp [code] at h this ⊢; omega

lemma dropLast_cons_prefix (x : ℕ) (l m : List ℕ) (h : l.dropLast <+: m) :
    (x :: l).dropLast <+: x :: m := by
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · rw [List.dropLast_cons_of_ne_nil hl]
    exact (List.prefix_cons_inj x).mpr h

lemma code_prefix (s u : List ℕ) : (code s).dropLast <+: code (s ++ u) := by
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | _ L ih =>
    match s with
    | [] => simp [code]
    | [0] => simp [code]
    | 0 :: 0 :: s =>
      have := ih (0 :: s).length (by simp at h ⊢; omega) (0 :: s) rfl
      simp only [code, List.cons_append]
      rw [List.dropLast_cons_of_ne_nil (code_ne_nil _ (by simp))]
      exact (List.prefix_cons_inj 0).mpr this
    | 0 :: (b + 1) :: s =>
      have := ih s.length (by simp at h ⊢; omega) s rfl
      simp only [code, List.cons_append]
      exact dropLast_cons_prefix 1 _ _ this
    | (b + 1) :: s =>
      have := ih s.length (by simp at h ⊢; omega) s rfl
      simp only [code, List.cons_append]
      exact dropLast_cons_prefix 1 _ _ this

/-! ### Blocks -/

lemma length_B (b : ℕ) : (B b).length = 2 := by unfold B; split_ifs <;> rfl

lemma flat_take (c : List ℕ) (k : ℕ) : (c.flatMap B).take (2 * k) = (c.take k).flatMap B := by
  induction c generalizing k with
  | nil => simp
  | cons b c ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [B_flat, show 2 * (k + 1) = (B b).length + 2 * k by rw [length_B]; ring, List.take_append,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left, ih]
      simp [List.flatMap_cons]

lemma flat_drop (c : List ℕ) (k : ℕ) : (c.flatMap B).drop (2 * k) = (c.drop k).flatMap B := by
  induction c generalizing k with
  | nil => simp
  | cons b c ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [B_flat, show 2 * (k + 1) = (B b).length + 2 * k by rw [length_B]; ring,
        List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, ih]
      simp

lemma count_flat (c : List ℕ) : (c.flatMap B).count 0 = c.length := by
  induction c with
  | nil => simp
  | cons b c ih =>
    rw [B_flat, List.count_append, ih]
    unfold B; split_ifs <;> simp <;> omega

lemma length_flat (c : List ℕ) : (c.flatMap B).length = 2 * c.length := by
  induction c with
  | nil => simp
  | cons b c ih => rw [B_flat, List.length_append, ih, length_B]; simp; ring

lemma getD_of_prefix {u w : List ℕ} (h : u <+: w) {j : ℕ} (hj : j < u.length) :
    u.getD j 0 = w.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-! ### Thue-Morse -/

lemma tm_double (k : ℕ) : tm (2 * k) = tm k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [tm]
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma tm_double_add_one (k : ℕ) : tm (2 * k + 1) = (tm k + 1) % 2 := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]
  simp only [List.sum_cons]
  omega

lemma tm_block (k : ℕ) : [tm (2 * k), tm (2 * k + 1)] = B (tm k) := by
  rw [tm_double, tm_double_add_one]
  have : tm k < 2 := Nat.mod_lt _ (by norm_num)
  unfold B
  split_ifs with h
  · rw [h]
  · have : tm k = 1 := by omega
    rw [this]

lemma range_map (m : ℕ) : (List.range (2 * m)).map tm = ((List.range m).map tm).flatMap B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, ih, List.map_append,
      List.flatMap_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    rw [tm_block m]
    simp

/-- The `i`-th letter of A286046 can be read off a longer prefix. -/
lemma A_eq (N i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ N) :
    A286046 i = ((code ((List.range (2 * N)).map tm)).flatMap B).getD (i - 1) 0 := by
  unfold A286046
  rw [show 4 * i = 2 * (2 * i) by ring, range_map, tr_B]
  obtain ⟨d, hd⟩ : ∃ d, 2 * N = 2 * i + d := ⟨2 * N - 2 * i, by omega⟩
  have hsplit : (List.range (2 * N)).map tm =
      (List.range (2 * i)).map tm ++ (List.range d).map (fun j => tm (2 * i + j)) := by
    rw [hd, List.range_add, List.map_append, List.map_map]
    rfl
  rw [hsplit]
  set s := (List.range (2 * i)).map tm with hs
  set u := (List.range d).map (fun j => tm (2 * i + j))
  rcases Nat.lt_or_ge 1 i with hi | hi
  · -- i ≥ 2: the common prefix `dropLast (code s)` covers position i - 1
    have hlen : s.length ≤ 2 * (code s).length := length_le_code s
    have hsl : s.length = 2 * i := by simp [hs]
    have hpre := code_prefix s u
    have hcd : (code s).dropLast.length = (code s).length - 1 := List.length_dropLast
    have hP1 : ((code s).dropLast.flatMap B) <+: (code s).flatMap B := by
      obtain ⟨t, ht⟩ := List.dropLast_prefix (code s)
      exact ⟨t.flatMap B, by rw [← List.flatMap_append, ht]⟩
    have hP2 : ((code s).dropLast.flatMap B) <+: (code (s ++ u)).flatMap B := by
      obtain ⟨t, ht⟩ := hpre
      exact ⟨t.flatMap B, by rw [← List.flatMap_append, ht]⟩
    have hj : i - 1 < ((code s).dropLast.flatMap B).length := by
      rw [length_flat, hcd]; omega
    rw [← getD_of_prefix hP1 hj, getD_of_prefix hP2 hj]
  · -- i = 1
    obtain rfl : i = 1 := by omega
    have e0 : tm 0 = 0 := by simp [tm]
    have e1 : tm 1 = 1 := by
      have := tm_double_add_one 0; simp only [Nat.mul_zero, Nat.zero_add] at this; rw [this, e0]
    have hs1 : s = [0, 1] := by rw [hs]; simp [List.range_succ, e0, e1]
    rw [hs1]
    simp [code, B]

end OMA.P286047

open OMA.S_oeis_a286047 OMA.P286047 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286047.main := by
  intro n hn
  set N := 2 * n with hN
  set cs := code ((List.range (2 * N)).map tm) with hcs
  set W := cs.flatMap B with hW
  have hlenc : N ≤ cs.length := by
    have := length_le_code ((List.range (2 * N)).map tm)
    simp at this; omega
  have hlenW : W.length = 2 * cs.length := length_flat cs
  have hA : ∀ i, 1 ≤ i → i ≤ N → A286046 i = W.getD (i - 1) 0 := fun i h1 h2 => A_eq N i h1 h2
  -- counting the zeros of A286046 below a position
  have hcount : ∀ j, j ≤ N →
      Nat.count (fun i => 1 ≤ i ∧ A286046 i = 0) (j + 1) = (W.take j).count 0 := by
    intro j hj
    induction j with
    | zero => simp [Nat.count_succ]
    | succ j ih =>
      rw [Nat.count_succ, ih (by omega), hA (j + 1) (by omega) hj, Nat.add_sub_cancel,
        List.take_add_one, List.count_append]
      have hjW : j < W.length := by omega
      rw [List.getElem?_eq_getElem hjW]
      have hg : W.getD j 0 = W[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW]
      rw [hg]
      by_cases h0 : W[j] = 0 <;> simp [h0]
  -- the block of the n-th zero
  have hk : n - 1 < cs.length := by omega
  obtain ⟨rest, hrest⟩ : ∃ rest, cs.drop (n - 1) = cs[n - 1] :: rest :=
    ⟨_, List.drop_eq_getElem_cons hk⟩
  have hdrop : W.drop (2 * (n - 1)) = B cs[n - 1] ++ rest.flatMap B := by
    rw [hW, flat_drop, hrest, B_flat]
  have hget : ∀ r, r < 2 → W.getD (2 * (n - 1) + r) 0 = (B cs[n - 1]).getD r 0 := by
    intro r hr
    have : W.getD (2 * (n - 1) + r) 0 = (W.drop (2 * (n - 1))).getD r 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [this, hdrop]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < (B cs[n - 1]).length by
      rw [length_B]; exact hr)]
  have hbefore : (W.take (2 * (n - 1))).count 0 = n - 1 := by
    rw [hW, flat_take, count_flat, List.length_take]; omega
  have ha : OMA.S_oeis_a286047.a n =
      Nat.nth (fun i => 1 ≤ i ∧ A286046 i = 0) (n - 1) := rfl
  by_cases hb : cs[n - 1] = 0
  · -- block 01: the zero is at position 2n - 1
    have hP : 1 ≤ 2 * n - 1 ∧ A286046 (2 * n - 1) = 0 := by
      refine ⟨by omega, ?_⟩
      rw [hA _ (by omega) (by omega), show 2 * n - 1 - 1 = 2 * (n - 1) + 0 by omega, hget 0 (by norm_num)]
      simp [B, hb]
    have hc' : Nat.count (fun i => 1 ≤ i ∧ A286046 i = 0) (2 * n - 1) = n - 1 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, hcount _ (by omega), hbefore]
    have := Nat.nth_count (p := fun i => 1 ≤ i ∧ A286046 i = 0) hP
    rw [hc'] at this
    right
    rw [ha, this]
    push_cast [show 1 ≤ 2 * n by omega]
    ring
  · -- block 10: the zero is at position 2n
    have hP : 1 ≤ 2 * n ∧ A286046 (2 * n) = 0 := by
      refine ⟨by omega, ?_⟩
      rw [hA _ (by omega) (by omega), show 2 * n - 1 = 2 * (n - 1) + 1 by omega, hget 1 (by norm_num)]
      simp [B, hb]
    have hc' : Nat.count (fun i => 1 ≤ i ∧ A286046 i = 0) (2 * n) = n - 1 := by
      rw [show 2 * n = (2 * (n - 1) + 1) + 1 by omega, hcount _ (by omega), List.take_add_one,
        List.count_append, hbefore]
      have hjW : 2 * (n - 1) < W.length := by omega
      rw [List.getElem?_eq_getElem hjW]
      have h1 : W[2 * (n - 1)] = 1 := by
        have := hget 0 (by norm_num)
        simp only [Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW] at this
        simpa [B, hb] using this
      simp [h1]
    have := Nat.nth_count (p := fun i => 1 ≤ i ∧ A286046 i = 0) hP
    rw [hc'] at this
    left
    rw [ha, this]
    push_cast
    ring
