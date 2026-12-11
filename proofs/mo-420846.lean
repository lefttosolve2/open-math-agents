import OMAStatements.S_mo_420846
import Mathlib

-- Problem: mo-420846
-- Upstream: https://mathoverflow.net/questions/420846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

def Good (A : List Nat) : Prop := A.Pairwise (· < ·)
def Bounded (N : Nat) (A : List Nat) : Prop := ∀ x ∈ A, x < N
def inc (A : List Nat) := A.map (· + 1)
def parts (A : List Nat) := A.zipIdx.map fun p => p.1 - p.2

theorem row_ext {A B : List Nat} (ha : Good A) (hb : Good B)
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  ha.eq_of_mem_iff hb h

theorem good_inc {A : List Nat} (h : Good A) : Good (inc A) :=
  h.map _ (by intro a b hab; omega)

theorem good_shift {A : List Nat} (h : Good A) : Good (shiftRow A) := by
  change Good (0 :: inc A)
  refine List.pairwise_cons.mpr ⟨?_, good_inc h⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  omega

theorem mem_inc {A : List Nat} {x : Nat} : x ∈ inc A ↔ 0 < x ∧ x - 1 ∈ A := by
  unfold inc
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    simpa using hy
  · rintro ⟨hx, hm⟩
    exact List.mem_map.mpr ⟨x-1, hm, by omega⟩

theorem mem_shift {A : List Nat} {x : Nat} : x ∈ shiftRow A ↔ x = 0 ∨ (0 < x ∧ x - 1 ∈ A) := by
  change x ∈ 0 :: inc A ↔ _
  rw [List.mem_cons, mem_inc]

theorem inc_inj {A B : List Nat} (h : inc A = inc B) : A = B := by
  have hh := congrArg (List.map (· - 1)) h
  simpa [inc, List.map_map, Function.comp_def] using hh

theorem good_decompose {A : List Nat} (h : Good A) {N : Nat} (hb : Bounded (N+1) A) :
    ∃ B : List Nat, Good B ∧ Bounded N B ∧ (A = shiftRow B ∨ A = inc B) := by
  have aux : ∀ L : List Nat, Good L → Bounded (N+1) L → (∀ x ∈ L, 0 < x) →
      ∃ B, Good B ∧ Bounded N B ∧ L = inc B := by
    intro L hg hl hp
    refine ⟨L.map (· - 1), ?_, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      exact hg.imp_of_mem (by intro a b ha hb hab; have := hp a ha; omega)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hl y hy
      have := hp y hy
      omega
    · simp only [inc, List.map_map]
      conv_lhs => rw [← List.map_id L]
      apply List.map_congr_left
      intro a ha
      have := hp a ha
      simp
      omega
  cases A with
  | nil => exact ⟨[], by simp [Good], by simp [Bounded], Or.inr rfl⟩
  | cons a A =>
    have hg := List.pairwise_cons.mp h
    by_cases ha : a = 0
    · subst a
      obtain ⟨B, hB, hbB, he⟩ := aux A hg.2 (by intro x hx; exact hb x (by simp [hx])) hg.1
      exact ⟨B, hB, hbB, Or.inl (by simpa [shiftRow, inc] using congrArg (List.cons 0) he)⟩
    · obtain ⟨B, hB, hbB, he⟩ := aux (a :: A) h hb (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hg.1 x hx
          omega)
      exact ⟨B, hB, hbB, Or.inr he⟩

theorem parts_get {A : List Nat} {i : Nat} (hi : i < (parts A).length) :
    (parts A)[i] = A[i]'(by simpa [parts] using hi) - i := by
  simp [parts, List.getElem_zipIdx]

theorem parts_len (A : List Nat) : (parts A).length = A.length := by simp [parts]

theorem entry_ge {A : List Nat} (h : Good A) (i : Nat) (hi : i < A.length) :
    i ≤ A[i] := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hh := (List.pairwise_iff_getElem.mp h) i (i+1) (by omega) hi (by omega)
    have := ih (by omega)
    omega

theorem parts_inc {A : List Nat} (h : Good A) : parts (inc A) = inc (parts A) := by
  apply List.ext_getElem
  · simp [parts, inc]
  · intro i hi hj
    rw [parts_get]
    simp only [inc, List.getElem_map]
    rw [parts_get]
    have ha : i < A.length := by simpa [parts, inc] using hi
    have := entry_ge h i ha
    omega

theorem parts_shift (A : List Nat) : parts (shiftRow A) = 0 :: parts A := by
  simp only [parts, shiftRow, List.zipIdx_cons, List.map_cons, Nat.zero_sub, List.zipIdx_map,
    List.map_map, Function.comp_def, Prod.map, id_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipIdx]
    omega

theorem part_shift (A : List Nat) : rowToPartition (shiftRow A) = rowToPartition A := by
  change ((parts (shiftRow A)).filter (· > 0)).reverse = _
  rw [parts_shift]
  rfl

theorem part_inc {A : List Nat} (h : Good A) :
    rowToPartition (inc A) = (inc (parts A)).reverse := by
  change ((parts (inc A)).filter (· > 0)).reverse = _
  rw [parts_inc h, List.filter_eq_self.mpr]
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp

end OMA.Aux_mo_420846

namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

def C (N : Nat) (A : List Nat) := (List.range N).filter fun y => !(N - 1 - y ∈ A)

theorem C_eq (M : Nat) (A : List Nat) : compRevRow M A = C (M+1) A := by
  simp [compRevRow, C]

theorem C_good (N : Nat) (A : List Nat) : Good (C N A) :=
  List.pairwise_lt_range.filter _

theorem C_mem {N x : Nat} {A : List Nat} :
    x ∈ C N A ↔ x < N ∧ N - 1 - x ∉ A := by simp [C]

theorem C_bound (N : Nat) (A : List Nat) : Bounded N (C N A) :=
  fun _ hx => (C_mem.mp hx).1

theorem C_zero (A : List Nat) : C 0 A = [] := rfl

theorem C_shiftRow (N : Nat) (A : List Nat) : C (N+1) (shiftRow A) = C N A := by
  apply row_ext (C_good _ _) (C_good _ _)
  intro x
  rw [C_mem, C_mem, mem_shift]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨by omega, ?_⟩
    intro h
    apply hn
    right
    exact ⟨by omega, by convert h using 1; omega⟩
  · rintro ⟨hx, hn⟩
    refine ⟨by omega, ?_⟩
    rintro (hh | ⟨_, hh⟩)
    · omega
    · apply hn
      convert hh using 1; omega

theorem C_inc (N : Nat) (A : List Nat) : C (N+1) (inc A) = C N A ++ [N] := by
  apply row_ext (C_good _ _) ?_
  · intro x
    rw [C_mem, mem_inc, List.mem_append, C_mem]
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨hx, hn⟩
      by_cases he : x = N
      · exact Or.inr he
      · left
        refine ⟨by omega, ?_⟩
        intro hm
        apply hn
        exact ⟨by omega, by convert hm using 1; omega⟩
    · rintro (⟨hx, hn⟩ | rfl)
      · refine ⟨by omega, ?_⟩
        rintro ⟨_, hm⟩
        apply hn
        convert hm using 1; omega
      · simp
  · apply List.pairwise_append.mpr
    exact ⟨C_good _ _, by simp, by intro a ha b hb; simp only [List.mem_singleton] at hb; subst b; exact C_bound _ _ a ha⟩

theorem C_succ {N : Nat} {A : List Nat} (h : Bounded N A) : C (N+1) A = shiftRow (C N A) := by
  apply row_ext (C_good _ _) (good_shift (C_good _ _))
  intro x
  rw [C_mem, mem_shift]
  by_cases hx : x = 0
  · subst x
    have hn : N ∉ A := fun hh => by have := h N hh; omega
    simp [hn]
  · rw [C_mem]
    have he : N - x = N - 1 - (x-1) := by omega
    have hp : 0 < x := by omega
    have hh : x < N+1 ↔ x-1 < N := by omega
    simp [hx, hp, he, hh]

theorem C_C {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) : C N (C N A) = A := by
  apply row_ext (C_good _ _) h
  intro x
  rw [C_mem, C_mem]
  by_cases hx : x < N
  · have h1 : N - 1 - x < N := by omega
    have h2 : N - 1 - (N-1-x) = x := by omega
    simp [hx, h1, h2]
  · have hn : x ∉ A := fun hh => hx (hb x hh)
    simp [hx, hn]

theorem C_len {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) :
    (C N A).length + A.length = N := by
  induction N generalizing A with
  | zero =>
    have he : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by intro x hx; have := hb x hx; omega)
    simp [he, C]
  | succ N ih =>
    obtain ⟨B, hg, hbB, he | he⟩ := good_decompose h hb
    · subst A
      rw [C_shiftRow]
      have := ih hg hbB
      simp [shiftRow]
      omega
    · subst A
      rw [C_inc]
      have := ih hg hbB
      simp [inc]
      omega

theorem parts_good {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) :
    (parts A).Pairwise (· ≤ ·) := by
  induction N generalizing A with
  | zero =>
    have he : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by intro x hx; have := hb x hx; omega)
    simp [he, parts]
  | succ N ih =>
    obtain ⟨B, hg, hbB, he | he⟩ := good_decompose h hb
    · subst A
      rw [parts_shift, List.pairwise_cons]
      exact ⟨by simp, ih hg hbB⟩
    · subst A
      rw [parts_inc hg]
      exact (ih hg hbB).map _ (by intro a b hp; omega)

theorem part_append (A : List Nat) (n : Nat) :
    rowToPartition (A ++ [n]) =
      (if A.length < n then [n - A.length] else []) ++ rowToPartition A := by
  simp only [rowToPartition, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil,
    List.map_append, List.map_cons, List.map_nil, Nat.zero_add, List.filter_append,
    List.reverse_append]
  by_cases h : A.length < n
  · have h' : 0 < n - A.length := by omega
    simp [h, h']
  · have h' : ¬ 0 < n - A.length := by omega
    simp [h, h']

theorem part_def (A : List Nat) :
    rowToPartition A = ((parts A).reverse).filter (· > 0) := by
  simp [rowToPartition, parts, List.filter_reverse]

theorem conj_inc (L : List Nat) (h : L.Pairwise (· ≥ ·)) :
    conjPartition (inc L) =
      (if L = [] then [] else [L.length]) ++ conjPartition (L.filter (· > 0)) := by
  cases L with
  | nil => rfl
  | cons a L =>
    have he : ∀ j : Nat, (inc (a :: L)).countP (· > j+1) =
        ((a :: L).filter (· > 0)).countP (· > j) := by
      intro j
      rw [inc, List.countP_map, List.countP_filter]
      apply List.countP_congr
      intro x _
      simp
      omega
    have hz : (inc (a :: L)).countP (· > 0) = (a :: L).length := by
      rw [← List.length_map (f := (· + 1)) (as := a :: L)]
      apply List.countP_eq_length.mpr
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      simp
    have hh : conjPartition (inc (a :: L)) =
        (a :: L).length :: (List.range a).map fun j => ((a :: L).filter (· > 0)).countP (· > j) := by
      change (List.range (a+1)).map (fun j => (inc (a :: L)).countP (· > j)) = _
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.succ_eq_add_one, he, hz]
    rw [hh]
    simp only [List.cons_ne_nil, if_false, List.singleton_append, List.cons.injEq, true_and]
    by_cases ha : a = 0
    · subst a
      have hf : ((0 :: L).filter (· > 0)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · have := (List.pairwise_cons.mp h).1 x hx
          simp
          omega
      simp [hf, conjPartition]
    · have hp : 0 < a := by omega
      simp [hp, conjPartition]

theorem part_C {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) :
    rowToPartition (C N A) = conjPartition (rowToPartition A) := by
  induction N generalizing A with
  | zero =>
    have he : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by intro x hx; have := hb x hx; omega)
    simp [he, C, rowToPartition, conjPartition]
  | succ N ih =>
    obtain ⟨B, hg, hbB, he | he⟩ := good_decompose h hb
    · subst A
      rw [C_shiftRow, part_shift, ih hg hbB]
    · subst A
      rw [C_inc, part_inc hg, part_append, ih hg hbB]
      change _ = conjPartition ((List.map (· + 1) (parts B)).reverse)
      rw [← List.map_reverse]
      change _ = conjPartition (inc (parts B).reverse)
      have hp := parts_good hg hbB
      rw [conj_inc _ hp.reverse, ← part_def]
      have hlen := C_len hg hbB
      have hpl : ((parts B).reverse).length = B.length := by simp [parts_len]
      by_cases he : B = []
      · subst B
        simp at hlen
        simp [hlen, parts]
      · have hp : ((parts B).reverse) ≠ [] := by
          intro hh
          rw [hh] at hpl
          exact he (List.length_eq_zero_iff.mp hpl.symm)
        have hpos : 0 < B.length := List.length_pos_iff.mpr he
        simp [hp, show (C N B).length < N by omega, show N - (C N B).length = B.length by omega, hpl]

end OMA.Aux_mo_420846

namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

theorem fold_max_le (A : List Nat) (a b : Nat) :
    A.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ A, x ≤ b := by
  induction A generalizing a with
  | nil => simp
  | cons x A ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hx⟩,hA⟩
      exact ⟨ha, by intro y hy; rcases hy with rfl|hy; exact hx; exact hA y hy⟩
    · rintro ⟨ha,hA⟩
      exact ⟨⟨ha, hA x (Or.inl rfl)⟩, fun y hy => hA y (Or.inr hy)⟩

def maxRow (A : List Nat) := A.foldl max 0

theorem row_bound (A : List Nat) : Bounded (maxRow A + 1) A := by
  intro x hx
  have := (fold_max_le A 0 (maxRow A)).mp le_rfl |>.2 x hx
  omega

theorem good_parts {A : List Nat} (h : Good A) : (parts A).Pairwise (· ≤ ·) :=
  parts_good h (row_bound A)

theorem pad_parts {L : List Nat} (h : L.Pairwise (· ≤ ·)) :
    L = List.replicate (L.length - (L.filter (· > 0)).length) 0 ++ L.filter (· > 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp h
    by_cases he : a = 0
    · subst a
      have hl : (L.filter (· > 0)).length ≤ L.length := List.length_filter_le ..
      have hlen : L.length + 1 - (L.filter (· > 0)).length =
          (L.length - (L.filter (· > 0)).length) + 1 := by omega
      simp only [List.length_cons, List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
        if_false, hlen, List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      exact ih hL
    · have hf : (a :: L).filter (· > 0) = a :: L := by
        apply List.filter_eq_self.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp; omega
        · have := ha x hx
          simp
          omega
      rw [hf]
      simp

theorem part_length_inj {A B : List Nat} (hA : Good A) (hB : Good B)
    (hlen : A.length = B.length) (hp : rowToPartition A = rowToPartition B) : A = B := by
  have hpf : (parts A).filter (· > 0) = (parts B).filter (· > 0) := by
    have hh := congrArg List.reverse hp
    simpa [rowToPartition, parts] using hh
  have hraw : parts A = parts B := by
    rw [pad_parts (good_parts hA), pad_parts (good_parts hB), hpf, parts_len, parts_len, hlen]
  apply List.ext_getElem hlen
  intro i hi hj
  have hia : i < (parts A).length := by simpa [parts_len] using hi
  have hib : i < (parts B).length := by simpa [parts_len] using hj
  have hEq : (parts A)[i] = (parts B)[i] := by
    exact List.getElem_of_eq hraw hia
  rw [parts_get, parts_get] at hEq
  have := entry_ge hA i hi
  have := entry_ge hB i hj
  omega

theorem sum_inc (L : List Nat) : (inc L).sum = L.sum + L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change x+1 + (inc L).sum = x + L.sum + (L.length+1)
    rw [ih]
    omega

theorem sum_filter_pos (L : List Nat) : (L.filter (· > 0)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : 0 < x
    · simp [hx, ih]
    · have : x = 0 := by omega
      subst x
      simp [ih]

theorem sum_part (A : List Nat) : (rowToPartition A).sum = (parts A).sum := by
  change ((parts A).filter (· > 0)).reverse.sum = _
  rw [List.sum_reverse, sum_filter_pos]

theorem sum_C_part {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) :
    (rowToPartition (C N A)).sum = (rowToPartition A).sum := by
  induction N generalizing A with
  | zero =>
    have he : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by intro x hx; have := hb x hx; omega)
    simp [he, C, rowToPartition]
  | succ N ih =>
    obtain ⟨B,hB,hbB,he|he⟩ := good_decompose h hb
    · subst A
      rw [C_shiftRow, part_shift, ih hB hbB]
    · subst A
      rw [C_inc, part_append, List.sum_append, ih hB hbB, part_inc hB, List.sum_reverse, sum_inc, parts_len, sum_part]
      have hlen := C_len hB hbB
      by_cases hn : (C N B).length < N
      · simp [hn]
        omega
      · have he : B.length = 0 := by omega
        simp [hn, he]

theorem row_sum_arith {N : Nat} {A : List Nat} (h : Good A) (hb : Bounded N A) :
    2 * A.sum + A.length = 2 * (rowToPartition A).sum + A.length ^ 2 := by
  induction N generalizing A with
  | zero =>
    have he : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by intro x hx; have := hb x hx; omega)
    simp [he, rowToPartition]
  | succ N ih =>
    obtain ⟨B,hB,hbB,he|he⟩ := good_decompose h hb
    · subst A
      have hh := ih hB hbB
      rw [part_shift]
      simp only [shiftRow, List.sum_cons, zero_add, List.length_cons, List.length_map]
      change 2 * (inc B).sum + (B.length + 1) = _
      rw [sum_inc]
      nlinarith
    · subst A
      have hh := ih hB hbB
      rw [part_inc hB, List.sum_reverse, sum_inc, sum_inc, parts_len, ← sum_part]
      simp only [inc, List.length_map]
      omega

theorem shift_good {S : LusztigSymbol} (h : IsValidSymbol S) : IsValidSymbol (shift S) :=
  ⟨good_shift h.1, good_shift h.2⟩

theorem iter_good {S : LusztigSymbol} (h : IsValidSymbol S) (n : Nat) :
    IsValidSymbol (shiftIter n S) := by
  induction n with
  | zero => exact h
  | succ n ih => exact shift_good ih

theorem iter_props (S : LusztigSymbol) (n : Nat) :
    (shiftIter n S).top.length = S.top.length + n ∧
    (shiftIter n S).bot.length = S.bot.length + n ∧
    rowToPartition (shiftIter n S).top = rowToPartition S.top ∧
    rowToPartition (shiftIter n S).bot = rowToPartition S.bot := by
  induction n with
  | zero => simp [shiftIter]
  | succ n ih =>
    simp only [shiftIter, shift, shiftRow, List.length_cons, List.length_map]
    change _ ∧ _ ∧ rowToPartition (shiftRow (shiftIter n S).top) = _ ∧
      rowToPartition (shiftRow (shiftIter n S).bot) = _
    rw [part_shift, part_shift, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    simp [Nat.add_assoc]

theorem symbol_ext {S T : LusztigSymbol} (ht : S.top = T.top) (hb : S.bot = T.bot) : S = T := by
  cases S
  cases T
  simp_all

theorem classification {S T : LusztigSymbol} (hs : IsValidSymbol S) (ht : IsValidSymbol T) :
    ShiftEquiv S T ↔ signedDefect S = signedDefect T ∧
      rowToPartition S.top = rowToPartition T.top ∧ rowToPartition S.bot = rowToPartition T.bot := by
  constructor
  · rintro ⟨i,j,h⟩
    have hi := iter_props S i
    have hj := iter_props T j
    rw [h] at hi
    rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2] at hi
    refine ⟨?_,hi.2.2.1.symm,hi.2.2.2.symm⟩
    unfold signedDefect
    omega
  · rintro ⟨hd,hp,hq⟩
    refine ⟨T.top.length,S.top.length,?_⟩
    have hi := iter_props S T.top.length
    have hj := iter_props T S.top.length
    have hs' := iter_good hs T.top.length
    have ht' := iter_good ht S.top.length
    apply symbol_ext
    · apply part_length_inj hs'.1 ht'.1
      · omega
      · rw [hi.2.2.1, hj.2.2.1, hp]
    · apply part_length_inj hs'.2 ht'.2
      · unfold signedDefect at hd
        omega
      · rw [hi.2.2.2, hj.2.2.2,hq]

theorem shift_inj {S T : LusztigSymbol} (h : shift S = shift T) : S = T := by
  apply symbol_ext
  · apply inc_inj
    have hh := congrArg LusztigSymbol.top h
    exact List.cons.inj hh |>.2
  · apply inc_inj
    have hh := congrArg LusztigSymbol.bot h
    exact List.cons.inj hh |>.2

theorem iter_inj (k : Nat) {S T : LusztigSymbol} (h : shiftIter k S = shiftIter k T) : S = T := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (shift_inj h)

theorem iter_add (i j : Nat) (S : LusztigSymbol) :
    shiftIter (i+j) S = shiftIter j (shiftIter i S) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, shiftIter, shiftIter, ih]

end OMA.Aux_mo_420846

namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

def hook (A B : List Nat) (d : Nat) : Nat :=
  A.countP (fun x => d ≤ x && !(x-d ∈ B))

def hookSet (A B : List Nat) (d : Nat) : Finset Nat :=
  A.toFinset.filter (fun x => d ≤ x ∧ x-d ∉ B)

theorem hook_mem {A B : List Nat} {d x : Nat} :
    x ∈ hookSet A B d ↔ x ∈ A ∧ d ≤ x ∧ x-d ∉ B := by simp [hookSet]

theorem hook_card {A B : List Nat} (h : Good A) (d : Nat) :
    hook A B d = (hookSet A B d).card := by
  rw [hook, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _).nodup]
  simp [List.toFinset_filter, hookSet]

theorem hook_C {N d : Nat} {A B : List Nat}
    (hA : Good A) (_hB : Good B) (bA : Bounded N A) (_bB : Bounded N B) :
    hook A B d = hook (C N B) (C N A) d := by
  rw [hook_card hA, hook_card (C_good _ _)]
  apply Finset.card_bij (fun x _ => N-1-(x-d))
  · intro x hx
    rw [hook_mem] at hx ⊢
    obtain ⟨hx,hd,hn⟩ := hx
    have hb := bA x hx
    have h1 : N-1-(N-1-(x-d)) = x-d := by omega
    have h2 : N-1-(N-1-(x-d)-d) = x := by omega
    refine ⟨C_mem.mpr ⟨by omega, by simpa [h1] using hn⟩, by omega, ?_⟩
    intro hh
    apply (C_mem.mp hh).2
    rw [h2]
    exact hx
  · intro x hx y hy he
    rw [hook_mem] at hx hy
    have hx' := bA x hx.1
    have hy' := bA y hy.1
    omega
  · intro y hy
    rw [hook_mem] at hy
    obtain ⟨hy,hd,hn⟩ := hy
    obtain ⟨hb,hy⟩ := C_mem.mp hy
    have h1 : N-1-(y-d) < N := by omega
    have ha : N-1-(y-d) ∈ A := by
      by_contra hh
      exact hn (C_mem.mpr ⟨by omega,hh⟩)
    refine ⟨N-1-(y-d), hook_mem.mpr ⟨ha,by omega,?_⟩,by omega⟩
    have hh : N-1-(y-d)-d = N-1-y := by omega
    rw [hh]
    exact hy

theorem sq_div_even (k : Nat) : (2*k)^2/4 = k^2 := by
  rw [show (2*k)^2 = 4*k^2 by ring]
  omega

theorem sq_div_odd (k : Nat) : (2*k+1)^2/4 = k^2+k := by
  rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
  omega

theorem rank_arith (a b u v : Nat)
    (h : 2*u + a+b = 2*v+a^2+b^2) :
    u - (a+b-1)^2/4 = v + (if b ≤ a then a-b else b-a)^2/4 := by
  wlog hab : b ≤ a generalizing a b
  · have hh : a ≤ b := by omega
    have h' := this b a (by omega) hh
    simpa [Nat.add_comm a b, if_pos hh, if_neg hab] using h'
  rw [if_pos hab]
  let k := (a-b)/2
  by_cases he : (a-b)%2 = 0
  · have he' : a = b+2*k := by dsimp [k]; omega
    have hd : a-b = 2*k := by omega
    rw [hd, sq_div_even]
    by_cases hz : a+b=0
    · have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hk : k=0 := by omega
      simp [ha,hb,hk] at h ⊢
      omega
    · let m := b+k-1
      have hm : b+k = m+1 := by dsimp [m]; omega
      have ht : a+b-1 = 2*m+1 := by omega
      rw [ht,sq_div_odd]
      have h' : u = v + k^2 + (m^2+m) := by
        have ha : a = m+1+k := by omega
        have hb : b+k = m+1 := hm
        nlinarith [congrArg (· ^ 2) he', congrArg (· ^ 2) hm]
      omega
  · have he' : a=b+2*k+1 := by dsimp [k]; omega
    have hd : a-b=2*k+1 := by omega
    have ht : a+b-1=2*(b+k) := by omega
    rw [hd,ht,sq_div_odd,sq_div_even]
    have h' : u = v + (k^2+k) + (b+k)^2 := by
      nlinarith [congrArg (· ^ 2) he']
    omega

end OMA.Aux_mo_420846

namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

def D (N : Nat) (S : LusztigSymbol) : LusztigSymbol :=
  ⟨C N S.bot, C N S.top⟩

def cap (S : LusztigSymbol) := symbolMax S + 1

theorem bound_cap (S : LusztigSymbol) : Bounded (cap S) S.top ∧ Bounded (cap S) S.bot := by
  constructor
  · intro x hx
    have hh := row_bound S.top x hx
    unfold cap symbolMax
    unfold maxRow at hh
    omega
  · intro x hx
    have hh := row_bound S.bot x hx
    unfold cap symbolMax
    unfold maxRow at hh
    omega

theorem bound_cut {S : LusztigSymbol} {M : Nat} (h : symbolMax S ≤ M) :
    Bounded (M+1) S.top ∧ Bounded (M+1) S.bot := by
  have hh := bound_cap S
  constructor
  · intro x hx
    have hx' := hh.1 x hx
    unfold cap at hx'
    omega
  · intro x hx
    have hx' := hh.2 x hx
    unfold cap at hx'
    omega

theorem dual_at_eq (M : Nat) (S : LusztigSymbol) :
    dualSymbolAt M S = D (M+1) S := by
  simp [dualSymbolAt, D, C_eq]

theorem dual_eq (S : LusztigSymbol) : dualSymbol S = D (cap S) S :=
  dual_at_eq _ _

theorem D_good (N : Nat) (S : LusztigSymbol) : IsValidSymbol (D N S) :=
  ⟨C_good _ _, C_good _ _⟩

theorem D_lengths {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) :
    (D N S).top.length + S.bot.length = N ∧
    (D N S).bot.length + S.top.length = N :=
  ⟨C_len h.2 hb, C_len h.1 ht⟩

theorem D_defects {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) :
    signedDefect (D N S) = signedDefect S ∧ defect (D N S) = defect S := by
  obtain ⟨h1,h2⟩ := D_lengths h ht hb
  constructor
  · unfold signedDefect
    omega
  · unfold defect
    split <;> split <;> omega

theorem D_parts {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) :
    rowToPartition (D N S).top = conjPartition (rowToPartition S.bot) ∧
    rowToPartition (D N S).bot = conjPartition (rowToPartition S.top) :=
  ⟨part_C h.2 hb, part_C h.1 ht⟩

theorem conj_part_inv {A : List Nat} (h : Good A) :
    conjPartition (conjPartition (rowToPartition A)) = rowToPartition A := by
  have hb := row_bound A
  rw [← part_C h hb, ← part_C (C_good _ _) (C_bound _ _), C_C h hb]

theorem rank_formula {S : LusztigSymbol} (h : IsValidSymbol S) :
    rank S = (rowToPartition S.top).sum + (rowToPartition S.bot).sum + defect S ^ 2 / 4 := by
  have ht := row_sum_arith h.1 (row_bound S.top)
  have hb := row_sum_arith h.2 (row_bound S.bot)
  unfold rank defect
  apply rank_arith
  omega

theorem D_rank {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) :
    rank (D N S) = rank S := by
  rw [rank_formula (D_good _ _), rank_formula h, (D_defects h ht hb).2]
  change (rowToPartition (C N S.bot)).sum + (rowToPartition (C N S.top)).sum + _ = _
  rw [sum_C_part h.2 hb, sum_C_part h.1 ht]
  omega

theorem D_hooks {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) (d : Nat) :
    countHooks (D N S) d = countHooks S d := by
  change hook (C N S.bot) (C N S.bot) d + hook (C N S.top) (C N S.top) d =
    hook S.top S.top d + hook S.bot S.bot d
  rw [← hook_C h.1 h.1 ht ht, ← hook_C h.2 h.2 hb hb]
  omega

theorem D_cohooks {N : Nat} {S : LusztigSymbol} (h : IsValidSymbol S)
    (ht : Bounded N S.top) (hb : Bounded N S.bot) (d : Nat) :
    countCohooks (D N S) d = countCohooks S d := by
  change hook (C N S.bot) (C N S.top) d + hook (C N S.top) (C N S.bot) d =
    hook S.top S.bot d + hook S.bot S.top d
  rw [← hook_C h.1 h.2 ht hb, ← hook_C h.2 h.1 hb ht]

theorem dual_good (S : LusztigSymbol) : IsValidSymbol (dualSymbol S) := by
  rw [dual_eq]
  exact D_good _ _

theorem dual_defects {S : LusztigSymbol} (h : IsValidSymbol S) :
    signedDefect (dualSymbol S) = signedDefect S ∧ defect (dualSymbol S) = defect S := by
  rw [dual_eq]
  exact D_defects h (bound_cap S).1 (bound_cap S).2

theorem dual_parts {S : LusztigSymbol} (h : IsValidSymbol S) :
    rowToPartition (dualSymbol S).top = conjPartition (rowToPartition S.bot) ∧
    rowToPartition (dualSymbol S).bot = conjPartition (rowToPartition S.top) := by
  rw [dual_eq]
  exact D_parts h (bound_cap S).1 (bound_cap S).2

theorem dual_rank {S : LusztigSymbol} (h : IsValidSymbol S) :
    rank (dualSymbol S) = rank S := by
  rw [dual_eq]
  exact D_rank h (bound_cap S).1 (bound_cap S).2

theorem dual_at_class {S : LusztigSymbol} (h : IsValidSymbol S) {M : Nat}
    (hm : symbolMax S ≤ M) :
    IsValidSymbol (dualSymbolAt M S) ∧ ShiftEquiv (dualSymbolAt M S) (dualSymbol S) := by
  rw [dual_at_eq]
  refine ⟨D_good _ _, (classification (D_good _ _) (dual_good _)).mpr ?_⟩
  have hb := bound_cut hm
  rw [(D_defects h hb.1 hb.2).1, (dual_defects h).1,
    (D_parts h hb.1 hb.2).1, (D_parts h hb.1 hb.2).2,
    (dual_parts h).1, (dual_parts h).2]
  exact ⟨rfl, rfl, rfl⟩

theorem dual_shift_equiv {S T : LusztigSymbol} (hs : IsValidSymbol S) (ht : IsValidSymbol T)
    (h : ShiftEquiv S T) : ShiftEquiv (dualSymbol S) (dualSymbol T) := by
  obtain ⟨hd,hp,hq⟩ := (classification hs ht).mp h
  apply (classification (dual_good _) (dual_good _)).mpr
  rw [(dual_defects hs).1, (dual_defects ht).1,
    (dual_parts hs).1, (dual_parts hs).2, (dual_parts ht).1, (dual_parts ht).2, hd,hp,hq]
  exact ⟨rfl,rfl,rfl⟩

theorem dual_invol {S : LusztigSymbol} (h : IsValidSymbol S) :
    ShiftEquiv (dualSymbol (dualSymbol S)) S := by
  apply (classification (dual_good _) h).mpr
  rw [(dual_defects (dual_good S)).1, (dual_defects h).1,
    (dual_parts (dual_good S)).1, (dual_parts (dual_good S)).2,
    (dual_parts h).1, (dual_parts h).2, conj_part_inv h.1, conj_part_inv h.2]
  exact ⟨rfl,rfl,rfl⟩

theorem auto_part {S : LusztigSymbol} (h : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔
    rowToPartition S.bot = conjPartition (rowToPartition S.top) := by
  rw [classification (dual_good _) h, (dual_defects h).1, (dual_parts h).1, (dual_parts h).2]
  constructor
  · intro hh
    exact hh.2.2.symm
  · intro hh
    rw [hh, conj_part_inv h.1]
    exact ⟨rfl,rfl,rfl⟩

theorem part_length_le (A : List Nat) : (rowToPartition A).length ≤ A.length := by
  rw [part_def]
  have hh := List.length_filter_le (p := fun x : Nat => decide (x > 0)) (l := (parts A).reverse)
  simpa [parts_len] using hh

theorem part_decreasing {A : List Nat} (h : Good A) :
    (rowToPartition A).Pairwise (· ≥ ·) := by
  rw [part_def]
  exact (good_parts h).reverse.filter _

theorem conj_len_bound {L : List Nat} (h : L.Pairwise (· ≥ ·)) {x : Nat} (hx : x ∈ L) :
    x ≤ (conjPartition L).length := by
  cases L with
  | nil => simp at hx
  | cons y L =>
    simp only [conjPartition, List.length_map, List.length_range]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 x hx

theorem entry_bound_part {A : List Nat} (h : Good A) {x : Nat} (hx : x ∈ A) :
    x < A.length + (conjPartition (rowToPartition A)).length := by
  obtain ⟨i,hi,hxi⟩ := List.getElem_of_mem hx
  have hip : i < (parts A).length := by simpa [parts_len] using hi
  have he : (parts A)[i] = x - i := by rw [parts_get,hxi]
  by_cases hp : 0 < x-i
  · have hm : x-i ∈ rowToPartition A := by
      change x-i ∈ ((parts A).filter (· > 0)).reverse
      rw [List.mem_reverse, List.mem_filter]
      exact ⟨he ▸ List.getElem_mem hip, by simpa using hp⟩
    have hb := conj_len_bound (part_decreasing h) hm
    omega
  · omega

theorem auto_bounds {S : LusztigSymbol} (h : IsValidSymbol S)
    (hp : rowToPartition S.bot = conjPartition (rowToPartition S.top)) :
    Bounded (S.top.length + S.bot.length) S.top ∧
    Bounded (S.top.length + S.bot.length) S.bot := by
  have hq : conjPartition (rowToPartition S.bot) = rowToPartition S.top := by
    rw [hp, conj_part_inv h.1]
  constructor
  · intro x hx
    have hh := entry_bound_part h.1 hx
    rw [← hp] at hh
    have hl := part_length_le S.bot
    omega
  · intro y hy
    have hh := entry_bound_part h.2 hy
    rw [hq] at hh
    have hl := part_length_le S.top
    omega

theorem auto_cut {S : LusztigSymbol} (h : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔
    Bounded (S.top.length + S.bot.length) S.top ∧
    Bounded (S.top.length + S.bot.length) S.bot ∧
    ∀ x : Nat, x < S.top.length + S.bot.length →
      (x ∈ S.bot ↔ S.top.length + S.bot.length - 1 - x ∉ S.top) := by
  let N := S.top.length + S.bot.length
  rw [auto_part h]
  constructor
  · intro hp
    have hb := auto_bounds h hp
    have hl := C_len h.1 hb.1
    have hh : C N S.top = S.bot := by
      apply part_length_inj (C_good _ _) h.2
      · dsimp [N]
        omega
      · rw [part_C h.1 hb.1, hp]
    refine ⟨hb.1,hb.2,?_⟩
    intro x hx
    have hm := C_mem (N := N) (x := x) (A := S.top)
    rw [hh] at hm
    exact hm.trans (and_iff_right hx)
  · rintro ⟨ht,hb,hc⟩
    have he : C N S.top = S.bot := by
      apply row_ext (C_good _ _) h.2
      intro x
      rw [C_mem]
      by_cases hx : x < N
      · exact (and_iff_right hx).trans (hc x hx).symm
      · have hnb : x ∉ S.bot := fun hmem => hx (hb x hmem)
        simp [hx,hnb]
    rw [← he, part_C h.1 ht]

theorem auto_rank {S : LusztigSymbol} (h : IsValidSymbol S)
    (ha : ShiftEquiv (dualSymbol S) S) :
    rank S - defect S ^ 2 / 4 = 2 * (rowToPartition S.top).sum := by
  have hp := (auto_part h).mp ha
  have hsum := sum_C_part h.1 (row_bound S.top)
  rw [part_C h.1 (row_bound S.top), ← hp] at hsum
  rw [rank_formula h]
  omega

theorem unordered_auto {S : LusztigSymbol} (h : IsValidSymbol S) :
    UnorderedShiftEquiv (dualSymbol S) S ↔
    rowToPartition S.bot = conjPartition (rowToPartition S.top) ∨
      (S.top.length = S.bot.length ∧
        conjPartition (rowToPartition S.top) = rowToPartition S.top ∧
        conjPartition (rowToPartition S.bot) = rowToPartition S.bot) := by
  have hswap : IsValidSymbol (swapRows S) := ⟨h.2,h.1⟩
  unfold UnorderedShiftEquiv
  rw [auto_part h, classification (dual_good _) hswap,
    (dual_defects h).1, (dual_parts h).1, (dual_parts h).2]
  apply or_congr Iff.rfl
  change (signedDefect S = signedDefect (swapRows S) ∧
    conjPartition (rowToPartition S.bot) = rowToPartition S.bot ∧
    conjPartition (rowToPartition S.top) = rowToPartition S.top) ↔ _
  have hd : signedDefect S = signedDefect (swapRows S) ↔ S.top.length = S.bot.length := by
    simp only [signedDefect, swapRows]
    omega
  rw [hd]
  tauto

end OMA.Aux_mo_420846

namespace OMA.Aux_mo_420846
open OMA.S_mo_420846

theorem C_nil (N : Nat) : C N [] = List.range N := by simp [C]

theorem C_single (n : Nat) : C (n+1) [n] = inc (List.range n) := by
  apply row_ext (C_good _ _) (good_inc List.pairwise_lt_range)
  intro x
  rw [C_mem, mem_inc, List.mem_range]
  simp only [Nat.add_sub_cancel, List.mem_singleton]
  omega

theorem triv_family (n : Nat) (_hn : 1 ≤ n) :
    let triv : LusztigSymbol := ⟨[n], []⟩
    let stein : LusztigSymbol := ⟨List.range (n + 1), (List.range n).map (· + 1)⟩
    IsValidSymbol triv ∧ IsValidSymbol stein ∧
      dualSymbol triv = stein ∧
      rank triv = n ∧ defect triv = 1 ∧
      rank stein = n ∧ defect stein = 1 := by
  dsimp only
  let T : LusztigSymbol := ⟨[n], []⟩
  let U : LusztigSymbol := ⟨List.range (n+1), inc (List.range n)⟩
  change IsValidSymbol T ∧ IsValidSymbol U ∧ dualSymbol T = U ∧
    rank T = n ∧ defect T = 1 ∧ rank U = n ∧ defect U = 1
  have ht : IsValidSymbol T := by simp [T, IsValidSymbol]
  have he : dualSymbol T = U := by
    have hcap : cap T = n+1 := by simp [cap, symbolMax, T]
    rw [dual_eq, hcap]
    change (⟨C (n+1) [], C (n+1) [n]⟩ : LusztigSymbol) = U
    rw [C_nil, C_single]
  have hu := dual_good T
  rw [he] at hu
  have hr : rank T = n := by simp [T, rank]
  have hd : defect T = 1 := by simp [T, defect]
  have hr' := dual_rank ht
  have hd' := (dual_defects ht).2
  rw [he,hr] at hr'
  rw [he,hd] at hd'
  exact ⟨ht,hu,he,hr,hd,hr',hd'⟩

theorem part_range (d : Nat) : rowToPartition (List.range d) = [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ_eq_map]
    change rowToPartition (shiftRow (List.range d)) = []
    rw [part_shift,ih]

theorem cusp_family (d : Nat) :
    let cusp : LusztigSymbol := ⟨List.range d, []⟩
    IsValidSymbol cusp ∧ rank cusp = d ^ 2 / 4 ∧
      defect cusp = d ∧ ShiftEquiv (dualSymbol cusp) cusp := by
  dsimp only
  let S : LusztigSymbol := ⟨List.range d, []⟩
  change IsValidSymbol S ∧ rank S = d^2/4 ∧ defect S = d ∧ ShiftEquiv (dualSymbol S) S
  have hs : IsValidSymbol S := ⟨List.pairwise_lt_range, List.Pairwise.nil⟩
  have hd : defect S = d := by simp [S, defect]
  have hp : rowToPartition S.top = [] := part_range d
  have hq : rowToPartition S.bot = [] := rfl
  refine ⟨hs, ?_, hd, (auto_part hs).mpr ?_⟩
  · rw [rank_formula hs, hp,hq,hd]
    simp
  · rw [hp,hq]
    rfl

end OMA.Aux_mo_420846

open OMA.S_mo_420846 OMA.Aux_mo_420846 in
theorem OMA.solution : type_of% @OMA.S_mo_420846.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro S h M hm
    exact dual_at_class h hm
  · intro S T hs ht h
    exact dual_shift_equiv hs ht h
  · intro S h
    exact dual_invol h
  · intro S h
    refine ⟨(dual_defects h).1, (dual_defects h).2, dual_rank h, ?_, ?_⟩
    · intro d _
      rw [dual_eq]
      exact D_hooks h (bound_cap S).1 (bound_cap S).2 d
    · intro d _
      rw [dual_eq]
      exact D_cohooks h (bound_cap S).1 (bound_cap S).2 d
  · intro S h
    exact ⟨(dual_parts h).1, (dual_parts h).2, rank_formula h⟩
  · intro S T hs ht
    exact classification hs ht
  · intro S h
    exact ⟨auto_part h, auto_cut h, auto_rank h⟩
  · intro S h
    exact unordered_auto h
  · exact triv_family
  · exact cusp_family
