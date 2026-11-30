import OMAReductions.R_oeis_a401617_R1

open OMA.S_oeis_a401617

namespace A7A401

lemma dig {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) (hx : x < b) (hxy : x ≠ 0 ∨ y ≠ 0) :
    Nat.digits b (x + b * y) = x :: Nat.digits b y :=
  Nat.digits_add b (by omega) x y hx hxy

lemma zeros {b : ℕ} (hb : 2 ≤ b) : ∀ j q, (List.replicate j 0) <+: Nat.digits b (q + 1) →
    (List.replicate j (b - 1)) <+: Nat.digits b q := by
  intro j
  induction j with
  | zero => intro q _; exact List.nil_prefix
  | succ j ih =>
    intro q h
    have hm := Nat.mod_add_div (q + 1) b
    have hr := Nat.mod_lt (q + 1) (by omega : b > 0)
    set r := (q + 1) % b
    set c := (q + 1) / b
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · rw [h0, zero_add] at hm
      obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · rw [hc] at hm; omega
        · exact ⟨c - 1, by omega⟩
      rw [hc'] at hm
      have hq : q = (b - 1) + b * c' := by
        have : b * (c' + 1) = b * c' + b := by ring
        omega
      have e1 : Nat.digits b (q + 1) = 0 :: Nat.digits b (c' + 1) := by
        rw [← hm, ← dig hb 0 (c' + 1) (by omega) (Or.inr (by omega)), zero_add]
      have e2 : Nat.digits b q = (b - 1) :: Nat.digits b c' := by
        rw [hq, dig hb (b - 1) c' (by omega) (Or.inl (by omega))]
      rw [e1, List.replicate_succ, List.cons_prefix_cons] at h
      rw [e2, List.replicate_succ, List.cons_prefix_cons]
      exact ⟨rfl, ih c' h.2⟩
    · exfalso
      have e1 : Nat.digits b (q + 1) = r :: Nat.digits b c := by
        rw [← hm, dig hb r c hr (Or.inl (by omega))]
      rw [e1, List.replicate_succ, List.cons_prefix_cons] at h
      omega

lemma carry {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) : ∀ n d,
    (List.replicate (k + 1) d) <:+: Nat.digits b (n + 1) →
    ∃ d', (List.replicate k d') <:+: Nat.digits b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d h
  have hm := Nat.mod_add_div (n + 1) b
  have hr := Nat.mod_lt (n + 1) (by omega : b > 0)
  set r := (n + 1) % b
  set c := (n + 1) / b
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · rw [h0, zero_add] at hm
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [hc] at hm; omega
      · exact ⟨c - 1, by omega⟩
    rw [hc'] at hm
    have hn : n = (b - 1) + b * c' := by
      have : b * (c' + 1) = b * c' + b := by ring
      omega
    have e1 : Nat.digits b (n + 1) = 0 :: Nat.digits b (c' + 1) := by
      rw [← hm, ← dig hb 0 (c' + 1) (by omega) (Or.inr (by omega)), zero_add]
    have e2 : Nat.digits b n = (b - 1) :: Nat.digits b c' := by
      rw [hn, dig hb (b - 1) c' (by omega) (Or.inl (by omega))]
    rw [e1, List.infix_cons_iff] at h
    rw [e2]
    rcases h with h | h
    · rw [List.replicate_succ, List.cons_prefix_cons] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨b - 1, (zeros hb k c' h).isInfix.trans (List.suffix_cons _ _).isInfix⟩
    · have hlt : c' < n := by
        have : c' ≤ b * c' := Nat.le_mul_of_pos_left c' (by omega)
        omega
      obtain ⟨d', hd'⟩ := ih c' hlt d h
      exact ⟨d', hd'.trans (List.suffix_cons _ _).isInfix⟩
  · have e1 : Nat.digits b (n + 1) = r :: Nat.digits b c := by
      rw [← hm, dig hb r c hr (Or.inl (by omega))]
    rw [e1, List.infix_cons_iff] at h
    have hsh : List.replicate k d <:+: List.replicate (k + 1) d := by
      rw [List.replicate_succ']; exact (List.prefix_append _ _).isInfix
    have h' : (List.replicate k d) <:+: Nat.digits b c := by
      rcases h with h | h
      · rw [List.replicate_succ, List.cons_prefix_cons] at h
        exact h.2.isInfix
      · exact hsh.trans h
    rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hc, mul_zero, add_zero] at hm
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · exfalso
        rw [hc, Nat.digits_zero] at h'
        have := h'.length_le
        simp at this
        omega
      · have hn : n = (r - 1) + b * c := by rw [hc]; omega
        rw [hn, dig hb (r - 1) c (by omega) (Or.inl (by omega))]
        exact ⟨d, h'.trans (List.suffix_cons _ _).isInfix⟩
    · have hn : n = (r - 1) + b * c := by omega
      rw [hn, dig hb (r - 1) c (by omega) (Or.inr (by omega))]
      exact ⟨d, h'.trans (List.suffix_cons _ _).isInfix⟩

end A7A401

theorem OMA.solution : OMA.R_oeis_a401617_R1.H2 := by
  intro n k hk ⟨b, d, hb, h⟩
  obtain ⟨d', hd'⟩ := A7A401.carry hb (by omega) n d h
  exact ⟨b, d', hb, hd'⟩
