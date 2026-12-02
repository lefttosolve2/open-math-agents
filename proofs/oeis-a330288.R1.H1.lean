import OMAReductions.R_oeis_a330288_R1
import Mathlib

/-!
The merge step preserves the sum and, unless the list is already of one parity (in which case
it is fixed), shortens the list. After n steps from 1..n the list therefore has one parity; for
n = 1, 2 (mod 4) the sum n(n+1)/2 is odd, so all entries, and hence the maximum, are odd.
-/

namespace A330288W
open OMA.S_oeis_a330288

def T (l : List ℕ) : Prop := (∀ x ∈ l, x % 2 = 1) ∨ (∀ x ∈ l, x % 2 = 0)

lemma aux (o e : ℕ) (h : o ≠ e) : ∀ l : List ℕ,
    (l.filter (fun x => x ≠ o ∧ x ≠ e)).sum + o * l.count o + e * l.count e = l.sum ∧
    (l.filter (fun x => x ≠ o ∧ x ≠ e)).length + l.count o + l.count e = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hxo : x = o
    · subst hxo
      have hxe : ¬ x = e := h
      simp only [List.filter_cons, List.count_cons, List.sum_cons, List.length_cons, ne_eq,
        not_true_eq_false, false_and, decide_false, Bool.false_eq_true, if_false, beq_self_eq_true,
        if_true, hxe, beq_iff_eq]
      try simp only [Ne.symm hxe, if_false]
      constructor <;> nlinarith
    · by_cases hxe : x = e
      · subst hxe
        simp only [List.filter_cons, List.count_cons, List.sum_cons, List.length_cons, ne_eq,
          not_true_eq_false, and_false, decide_false, Bool.false_eq_true, if_false,
          beq_self_eq_true, if_true, hxo, beq_iff_eq]
        constructor <;> nlinarith
      · simp only [List.filter_cons, List.count_cons, List.sum_cons, List.length_cons, ne_eq,
          hxo, hxe, not_false_eq_true, and_self, decide_true, if_true, beq_iff_eq, if_false]
        constructor <;> nlinarith

lemma step_spec (l : List ℕ) :
    (step l).sum = l.sum ∧ (T l ∧ step l = l ∨ (step l).length + 1 ≤ l.length) := by
  unfold step
  split
  · rename_i o e ho he
    have hmo := List.min?_mem ho
    have hme := List.min?_mem he
    simp only [List.mem_filter, beq_iff_eq] at hmo hme
    have hoe : o ≠ e := by intro h; rw [h] at hmo; omega
    obtain ⟨h1, h2⟩ := aux o e hoe l
    have c1 : 0 < l.count o := List.count_pos_iff.mpr hmo.1
    have c2 : 0 < l.count e := List.count_pos_iff.mpr hme.1
    refine ⟨?_, Or.inr ?_⟩
    · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      linarith
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · rename_i hno
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    by_contra hT
    simp only [T, not_or, not_forall] at hT
    obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hT
    obtain ⟨o, ho⟩ : ∃ o, (l.filter (fun x => x % 2 == 1)).min? = some o := by
      rw [← Option.isSome_iff_exists, List.isSome_min?_iff]
      intro h0
      have : y ∈ l.filter (fun x => x % 2 == 1) := by
        simp only [List.mem_filter, beq_iff_eq]; exact ⟨hy, by omega⟩
      rw [h0] at this; simp at this
    obtain ⟨e, he⟩ : ∃ e, (l.filter (fun x => x % 2 == 0)).min? = some e := by
      rw [← Option.isSome_iff_exists, List.isSome_min?_iff]
      intro h0
      have : x ∈ l.filter (fun x => x % 2 == 0) := by
        simp only [List.mem_filter, beq_iff_eq]; exact ⟨hx, by omega⟩
      rw [h0] at this; simp at this
    exact hno o e ho he

lemma step_T (l : List ℕ) (hT : T l) : step l = l := by
  unfold step
  split
  · rename_i o e ho he
    have hmo := List.min?_mem ho
    have hme := List.min?_mem he
    simp only [List.mem_filter, beq_iff_eq] at hmo hme
    rcases hT with h | h
    · have := h e hme.1; omega
    · have := h o hmo.1; omega
  · rfl

lemma iter_spec (l : List ℕ) : ∀ k, (step^[k] l).sum = l.sum ∧
    (T (step^[k] l) ∨ (step^[k] l).length + k ≤ l.length) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨s1, s2⟩ := step_spec (step^[k] l)
    refine ⟨s1.trans ih.1, ?_⟩
    rcases ih.2 with hT | hl
    · left; rw [step_T _ hT]; exact hT
    · rcases s2 with ⟨hT, he⟩ | hlen
      · left; rw [he]; exact hT
      · right; omega

lemma sum_range' : ∀ n s : ℕ, 2 * (List.range' s n).sum + n = n * (2 * s + n) := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    intro s
    rw [List.range'_succ, List.sum_cons]
    have := ih (s + 1)
    nlinarith

lemma foldr_max_mem : ∀ L : List ℕ, L ≠ [] → L.foldr max 0 ∈ L := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _
    rw [List.foldr_cons]
    by_cases ht : t = []
    · subst ht; simp
    · rcases max_choice x (t.foldr max 0) with h | h
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (ih ht)

lemma sum_even : ∀ L : List ℕ, (∀ x ∈ L, x % 2 = 0) → L.sum % 2 = 0 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x t ih =>
    intro h
    rw [List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem H1_proof : ∀ n : ℕ, 1 ≤ n → (n % 4 = 1 ∨ n % 4 = 2) → a n % 2 = 1 := by
  intro n hn hmod
  obtain ⟨hs, hT⟩ := iter_spec (List.range' 1 n) n
  have hlen : (List.range' 1 n).length = n := List.length_range'
  have h2 := sum_range' n 1
  set S := (List.range' 1 n).sum with hS
  have hodd : S % 2 = 1 := by
    rcases hmod with h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
      have : S = 2 * (4 * q ^ 2 + 3 * q) + 1 := by nlinarith
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
      have : S = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by nlinarith
      omega
  set L := step^[n] (List.range' 1 n) with hL
  have hne : L ≠ [] := by
    intro h0
    rw [h0] at hs
    simp at hs
    omega
  unfold a
  rw [← hL]
  rcases hT with hT | hT
  · rcases hT with h | h
    · exact h _ (foldr_max_mem L hne)
    · have := sum_even L h
      omega
  · exfalso
    apply hne
    rw [hlen] at hT
    exact List.eq_nil_of_length_eq_zero (by omega)
end A330288W

theorem OMA.solution : OMA.R_oeis_a330288_R1.H1 := A330288W.H1_proof
