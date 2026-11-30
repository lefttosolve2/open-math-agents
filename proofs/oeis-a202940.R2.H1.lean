import OMAReductions.R_oeis_a202940_R2

namespace A7A202940

def big : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => decide (3 < acc.length)
  | f + 1, x, acc =>
    if 3 < acc.length then true
    else if x = 0 then false
    else big f (x / 10) (if x % 10 ∈ acc then acc else x % 10 :: acc)

lemma big_sound (f : ℕ) : ∀ x acc, acc.Nodup → big f x acc = true →
    3 < (acc.toFinset ∪ (Nat.digits 10 x).toFinset).card := by
  induction f with
  | zero =>
    intro x acc hnd h
    simp only [big, decide_eq_true_eq] at h
    calc 3 < acc.length := h
      _ = acc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ _ := Finset.card_le_card Finset.subset_union_left
  | succ f ih =>
    intro x acc hnd h
    by_cases h3 : 3 < acc.length
    · calc 3 < acc.length := h3
        _ = acc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ _ := Finset.card_le_card Finset.subset_union_left
    · by_cases hx : x = 0
      · rw [big, if_neg h3, if_pos hx] at h
        exact absurd h (by simp)
      · rw [big, if_neg h3, if_neg hx] at h
        have hnd' : (if x % 10 ∈ acc then acc else x % 10 :: acc).Nodup := by
          split_ifs with hm
          · exact hnd
          · exact List.nodup_cons.mpr ⟨hm, hnd⟩
        have hrec := ih (x / 10) _ hnd' h
        have key : (if x % 10 ∈ acc then acc else x % 10 :: acc).toFinset ∪
            (Nat.digits 10 (x / 10)).toFinset = acc.toFinset ∪ (Nat.digits 10 x).toFinset := by
          rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)]
          split_ifs with hm
          · ext d
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Or.inl hm
              · exact Or.inr h
          · ext d
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
            constructor
            · rintro ((rfl | h) | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | rfl | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr h
        rw [← key]
        exact hrec

def ok (n : ℕ) : Bool :=
  decide (n % 10 = 0 ∨ big 20 (n ^ 3) [] = true ∨
    n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 36, 62, 92, 101, 173, 192, 211, 888, 1001, 3543,
      10001])

def cr : ℕ → ℕ → Bool
  | _, 0 => true
  | a, c + 1 => ok a && cr (a + 1) c

lemma cr_sound (c : ℕ) : ∀ a, cr a c = true → ∀ n, a ≤ n → n < a + c → ok n = true := by
  induction c with
  | zero => intro a _ n h1 h2; omega
  | succ c ih =>
    intro a h n h1 h2
    simp only [cr, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact h.1
    · exact ih (a + 1) h.2 n h3 (by omega)

lemma ok_sound (n : ℕ) (h : ok n = true) (h10 : ¬ 10 ∣ n)
    (hc : (Nat.digits 10 (n ^ 3)).toFinset.card ≤ 3) :
    n ∈ ({1, 3, 4, 5, 6, 7, 8, 9, 14, 15, 36, 62, 92, 173, 192, 211, 888, 3543,
          110011, 146796} : Finset ℕ) ∨ ∃ k : ℕ, n = 10 ^ k + 1 := by
  have h' := of_decide_eq_true h
  rcases h' with h' | h' | h'
  · omega
  · have := big_sound 20 (n ^ 3) [] List.nodup_nil h'
    simp only [List.toFinset_nil, Finset.empty_union] at this
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | (left; simp; done)
        | (right; exact ⟨0, rfl⟩) | (right; exact ⟨1, rfl⟩) | (right; exact ⟨2, rfl⟩)
        | (right; exact ⟨3, rfl⟩) | (right; exact ⟨4, rfl⟩)

set_option maxRecDepth 100000 in
lemma c0 : cr 0 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c1 : cr 2000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c2 : cr 4000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c3 : cr 6000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c4 : cr 8000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c5 : cr 10000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c6 : cr 12000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c7 : cr 14000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c8 : cr 16000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c9 : cr 18000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c10 : cr 20000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c11 : cr 22000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c12 : cr 24000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c13 : cr 26000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c14 : cr 28000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c15 : cr 30000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c16 : cr 32000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c17 : cr 34000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c18 : cr 36000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c19 : cr 38000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c20 : cr 40000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c21 : cr 42000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c22 : cr 44000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c23 : cr 46000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c24 : cr 48000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c25 : cr 50000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c26 : cr 52000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c27 : cr 54000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c28 : cr 56000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c29 : cr 58000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c30 : cr 60000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c31 : cr 62000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c32 : cr 64000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c33 : cr 66000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c34 : cr 68000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c35 : cr 70000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c36 : cr 72000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c37 : cr 74000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c38 : cr 76000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c39 : cr 78000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c40 : cr 80000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c41 : cr 82000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c42 : cr 84000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c43 : cr 86000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c44 : cr 88000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c45 : cr 90000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c46 : cr 92000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c47 : cr 94000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c48 : cr 96000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c49 : cr 98000 2000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c50 : cr 100000 1 = true := by decide +kernel

lemma all_ok (n : ℕ) (hn : n < 100001) : ok n = true := by
  rcases Nat.lt_or_ge n 100000 with h | h
  · have hk : n / 2000 < 50 := by omega
    have key : ∀ k < 50, cr (k * 2000) 2000 = true := by
      intro k hk
      interval_cases k
      exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49]
    exact cr_sound 2000 (n / 2000 * 2000) (key _ hk) n (Nat.div_mul_le_self n 2000) (by omega)
  · exact cr_sound 1 100000 c50 n h (by omega)

end A7A202940

theorem OMA.solution : OMA.R_oeis_a202940_R2.H1 := by
  intro n hn hle h10 hc
  exact A7A202940.ok_sound n (A7A202940.all_ok n (by omega)) h10 hc
