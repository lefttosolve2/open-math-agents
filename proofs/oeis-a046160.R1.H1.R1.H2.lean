import OMAReductions.R_oeis_a046160_R1_H1_R1

-- Step oeis-a046160.R1.H1.R1.H2
-- Linear length bound 3 * v.length <= 4 * (columnAfter bends w i + 1) + 9
-- via Coxeter ascending-word exchange and an A_2 inversion potential on coordinates (3, 4).

namespace A046160_Len

open OMA.S_oeis_a046160

private def unitRow (a : Fin 5) : Column := fun j => if j = a then 1 else 0

private def fire (u : Column) (i : Fin 5) : Column := fun j =>
  if j = i then -u i else u j + u i

private theorem fire_twice (u : Column) (i : Fin 5) : fire (fire u i) i = u := by
  funext j
  by_cases h : j = i <;> simp [fire, h]

private theorem fire_zero (u : Column) {i : Fin 5} (h : u i = 0) : fire u i = u := by
  funext j
  by_cases e : j = i <;> simp [fire, e, h]

private theorem braid (u : Column) {i j : Fin 5} (h : i ≠ j) :
    fire (fire (fire u i) j) i = fire (fire (fire u j) i) j := by
  funext k
  have hj : j ≠ i := Ne.symm h
  by_cases a : k = i <;> by_cases b : k = j <;> (simp_all [fire]; try ring)

private def rowAfter (a : Fin 5) : List (Fin 5) → Column
  | [] => unitRow a
  | i :: w => fire (rowAfter a w) i

private inductive Asc (a : Fin 5) : List (Fin 5) → Prop
  | nil : Asc a []
  | cons {w : List (Fin 5)} (i : Fin 5) : Asc a w → 0 < rowAfter a w i → Asc a (i :: w)

private theorem exchange (a : Fin 5) (n : ℕ) :
    ∀ (w : List (Fin 5)), w.length = n → Asc a w →
      ∀ i : Fin 5, rowAfter a w i < 0 →
        ∃ v : List (Fin 5), v.length < n ∧ Asc a v ∧ rowAfter a v = fire (rowAfter a w) i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hAsc i hi
    cases hAsc with
    | nil =>
      by_cases e : i = a <;> simp [rowAfter, unitRow, e] at hi
    | @cons w0 j hw0 hj =>
      simp only [List.length_cons] at hlen
      by_cases he : j = i
      · subst j
        refine ⟨w0, by omega, hw0, ?_⟩
        simp [rowAfter, fire_twice]
      · have neg : rowAfter a w0 i + rowAfter a w0 j < 0 := by
          simpa [rowAfter, fire, Ne.symm he] using hi
        have hvi : rowAfter a w0 i < 0 := by omega
        obtain ⟨v1, hv1_len, hv1_asc, hv1_eq⟩ := ih w0.length (by omega) w0 rfl hw0 i hvi
        have hj' : rowAfter a v1 j < 0 := by
          rw [hv1_eq]
          simpa [fire, he, add_comm] using neg
        obtain ⟨v2, hv2_len, hv2_asc, hv2_eq⟩ := ih v1.length (by omega) v1 rfl hv1_asc j hj'
        have hpos : 0 < rowAfter a v2 i := by
          rw [hv2_eq, hv1_eq]
          simp [fire, he, Ne.symm he]
          omega
        have hpos' : 0 < rowAfter a (i :: v2) j := by
          simp only [rowAfter, hv2_eq, hv1_eq]
          simp [fire, he, Ne.symm he]
          omega
        refine ⟨j :: i :: v2, by simp; omega, Asc.cons j (Asc.cons i hv2_asc hpos) hpos', ?_⟩
        simp only [rowAfter, hv2_eq, hv1_eq]
        rw [braid (rowAfter a w0) (Ne.symm he), fire_twice]

private theorem accessible (a : Fin 5) (w : List (Fin 5)) :
    ∃ v : List (Fin 5), Asc a v ∧ rowAfter a v = rowAfter a w := by
  induction w with
  | nil => exact ⟨[], Asc.nil, rfl⟩
  | cons i w ih =>
    obtain ⟨v, hv_asc, hv_eq⟩ := ih
    rcases lt_trichotomy (rowAfter a v i) 0 with h | h | h
    · obtain ⟨v', _, hv'_asc, hv'_eq⟩ := exchange a v.length v rfl hv_asc i h
      exact ⟨v', hv'_asc, by rw [hv'_eq, hv_eq]; rfl⟩
    · exact ⟨v, hv_asc, by simp [rowAfter, ← hv_eq, fire_zero _ h]⟩
    · exact ⟨i :: v, Asc.cons i hv_asc h, by simp [rowAfter, hv_eq]⟩

private def pair (u c : Column) : ℤ :=
  u 0 * c 0 + u 1 * c 1 + u 2 * c 2 + u 3 * c 3 + u 4 * c 4

private def total (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private theorem pair_fire (u c : Column) (i : Fin 5) :
    pair (fire u i) c = pair u c + u i * (total c - 3 * c i) := by
  fin_cases i <;> simp +decide [pair, fire, total] <;> ring

private theorem dual (u c : Column) (i : Fin 5) :
    pair (fire u i) c = pair u (reflect c i) := by
  fin_cases i <;> simp +decide [pair, fire, reflect, Function.update] <;> ring

private theorem pair_unit (a : Fin 5) (c : Column) : pair (unitRow a) c = c a := by
  fin_cases a <;> simp +decide [unitRow, pair]

private theorem col_append (c : Column) (a b : List (Fin 5)) :
    columnAfter c (a ++ b) = columnAfter (columnAfter c b) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, columnAfter, ih]

private theorem pair_rowAfter (a : Fin 5) (w : List (Fin 5)) (c : Column) :
    pair (rowAfter a w) c = columnAfter c w.reverse a := by
  induction w generalizing c with
  | nil => exact pair_unit a c
  | cons i w ih =>
    rw [rowAfter, dual, ih (reflect c i), List.reverse_cons, col_append]
    rfl

private def inv34 (u : Column) : ℤ :=
  (if u 3 < 0 then 1 else 0) + (if u 4 < 0 then 1 else 0) + (if u 3 + u 4 < 0 then 1 else 0)

private theorem inv34_nonneg (u : Column) : 0 ≤ inv34 u := by
  unfold inv34
  split_ifs <;> omega

private theorem inv34_le_three (u : Column) : inv34 u ≤ 3 := by
  unfold inv34
  split_ifs <;> omega

private theorem inv34_unitRow (a : Fin 5) : inv34 (unitRow a) = 0 := by
  fin_cases a <;> decide

private theorem inv34_fire3 (u : Column) (h : 0 < u 3) : inv34 (fire u 3) = inv34 u + 1 := by
  unfold inv34
  have h3 : fire u 3 3 = -u 3 := by simp [fire]
  have h4 : fire u 3 4 = u 4 + u 3 := by simp [fire]
  rw [h3, h4]
  have hsum : -u 3 + (u 4 + u 3) = u 4 := by ring
  rw [hsum]
  have hsum2 : u 4 + u 3 = u 3 + u 4 := add_comm _ _
  rw [hsum2]
  split_ifs <;> omega

private theorem inv34_fire4 (u : Column) (h : 0 < u 4) : inv34 (fire u 4) = inv34 u + 1 := by
  unfold inv34
  have h3 : fire u 4 3 = u 3 + u 4 := by simp [fire]
  have h4 : fire u 4 4 = -u 4 := by simp [fire]
  rw [h3, h4]
  have hsum : u 3 + u 4 + -u 4 = u 3 := by ring
  rw [hsum]
  split_ifs <;> omega

private theorem asc_length_bound (a : Fin 5) {w : List (Fin 5)} (h : Asc a w) :
    3 * (w.length : ℤ) ≤ 4 * (pair (rowAfter a w) bends + 1) + 3 * inv34 (rowAfter a w) := by
  induction h with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, rowAfter, pair_unit, inv34_unitRow]
    fin_cases a <;> decide
  | @cons w i hw hi ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, rowAfter]
    rw [pair_fire]
    fin_cases i
    · dsimp only at hi ⊢
      have hb : total bends - 3 * bends 0 = 12 := by decide
      change 3 * ((w.length : ℤ) + 1) ≤
        4 * (pair (rowAfter a w) bends + rowAfter a w 0 * (total bends - 3 * bends 0) + 1) +
        3 * inv34 (fire (rowAfter a w) 0)
      rw [hb]
      have h0 := inv34_nonneg (fire (rowAfter a w) 0)
      have h3 := inv34_le_three (rowAfter a w)
      have hi' : 0 < rowAfter a w 0 := hi
      omega
    · dsimp only at hi ⊢
      have hb : total bends - 3 * bends 1 = 3 := by decide
      change 3 * ((w.length : ℤ) + 1) ≤
        4 * (pair (rowAfter a w) bends + rowAfter a w 1 * (total bends - 3 * bends 1) + 1) +
        3 * inv34 (fire (rowAfter a w) 1)
      rw [hb]
      have h0 := inv34_nonneg (fire (rowAfter a w) 1)
      have h3 := inv34_le_three (rowAfter a w)
      have hi' : 0 < rowAfter a w 1 := hi
      omega
    · dsimp only at hi ⊢
      have hb : total bends - 3 * bends 2 = 3 := by decide
      change 3 * ((w.length : ℤ) + 1) ≤
        4 * (pair (rowAfter a w) bends + rowAfter a w 2 * (total bends - 3 * bends 2) + 1) +
        3 * inv34 (fire (rowAfter a w) 2)
      rw [hb]
      have h0 := inv34_nonneg (fire (rowAfter a w) 2)
      have h3 := inv34_le_three (rowAfter a w)
      have hi' : 0 < rowAfter a w 2 := hi
      omega
    · dsimp only at hi ⊢
      have hb : total bends - 3 * bends 3 = 0 := by decide
      change 3 * ((w.length : ℤ) + 1) ≤
        4 * (pair (rowAfter a w) bends + rowAfter a w 3 * (total bends - 3 * bends 3) + 1) +
        3 * inv34 (fire (rowAfter a w) 3)
      rw [hb, mul_zero, add_zero, inv34_fire3 (rowAfter a w) hi]
      omega
    · dsimp only at hi ⊢
      have hb : total bends - 3 * bends 4 = 0 := by decide
      change 3 * ((w.length : ℤ) + 1) ≤
        4 * (pair (rowAfter a w) bends + rowAfter a w 4 * (total bends - 3 * bends 4) + 1) +
        3 * inv34 (fire (rowAfter a w) 4)
      rw [hb, mul_zero, add_zero, inv34_fire4 (rowAfter a w) hi]
      omega

private theorem solution_H2 : OMA.R_oeis_a046160_R1_H1_R1.H2 := by
  intro w i
  obtain ⟨v, hv_asc, hv_eq⟩ := accessible i w.reverse
  refine ⟨v.reverse, ?_, ?_⟩
  · have hbound := asc_length_bound i hv_asc
    have hinv := inv34_le_three (rowAfter i v)
    have hval : pair (rowAfter i v) bends = columnAfter bends w i := by
      rw [hv_eq, pair_rowAfter, List.reverse_reverse]
    rw [List.length_reverse]
    omega
  · rw [← pair_rowAfter, hv_eq, pair_rowAfter, List.reverse_reverse]

end A046160_Len

theorem OMA.solution : OMA.R_oeis_a046160_R1_H1_R1.H2 :=
  A046160_Len.solution_H2
