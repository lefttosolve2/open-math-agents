import OMAStatements.S_mo_420846

/-!
# Proof of MathOverflow 420846: Duals of Unipotent Characters of Classical Finite Groups of Lie Type in Terms of Lusztig's Symbols

Completely constructive proof (zero extra imports, zero `Classical.choice`) of `OMA.S_mo_420846.main`.
-/

namespace OMA.P_mo_420846

open OMA.S_mo_420846

/-! ## Section 1: Strictly Increasing Lists and `symbolMax` -/

private lemma strict_nodup {A : List Nat} (h : A.Pairwise (· < ·)) : A.Nodup :=
  h.imp (fun hlt => Nat.ne_of_lt hlt)

private lemma strict_eq_of_mem_iff {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hiff b).mpr (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    cases B with
    | nil =>
      have : a ∈ ([] : List Nat) := (hiff a).mp (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have ⟨ha_lt, has⟩ := List.pairwise_cons.mp hA
      have ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hB
      have hab : a = b := by
        have h1 : b ≤ a := by
          rcases List.mem_cons.mp ((hiff a).mp (List.mem_cons_self ..)) with rfl | hmem
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hb_lt a hmem)
        have h2 : a ≤ b := by
          rcases List.mem_cons.mp ((hiff b).mpr (List.mem_cons_self ..)) with rfl | hmem
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (ha_lt b hmem)
        exact Nat.le_antisymm h2 h1
      subst hab
      congr 1
      apply ih has hbs
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | hmem
        · exact absurd (ha_lt x hx) (Nat.lt_irrefl x)
        · exact hmem
      · intro hx
        rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | hmem
        · exact absurd (hb_lt x hx) (Nat.lt_irrefl x)
        · exact hmem

private lemma foldl_max_ge (L : List Nat) (init : Nat) : init ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))

private lemma mem_le_foldl_max (L : List Nat) (init : Nat) {x : Nat} (hx : x ∈ L) :
    x ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge as (max init x))
    · exact ih (max init a) hmem

private lemma foldl_max_le (L : List Nat) (init M : Nat)
    (hinit : init ≤ M) (hL : ∀ x ∈ L, x ≤ M) : L.foldl max init ≤ M := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih (max init a)
    · exact Nat.max_le.mpr ⟨hinit, hL a (List.mem_cons_self ..)⟩
    · intro x hx; exact hL x (List.mem_cons_of_mem a hx)

private lemma mem_top_le_symbolMax {S : LusztigSymbol} {x : Nat} (hx : x ∈ S.top) :
    x ≤ symbolMax S :=
  Nat.le_trans (mem_le_foldl_max S.top 0 hx) (Nat.le_max_left _ _)

private lemma mem_bot_le_symbolMax {S : LusztigSymbol} {x : Nat} (hx : x ∈ S.bot) :
    x ≤ symbolMax S :=
  Nat.le_trans (mem_le_foldl_max S.bot 0 hx) (Nat.le_max_right _ _)

private lemma symbolMax_le_iff {S : LusztigSymbol} {M : Nat} :
    symbolMax S ≤ M ↔ (∀ x ∈ S.top, x ≤ M) ∧ (∀ y ∈ S.bot, y ≤ M) := by
  constructor
  · intro h
    exact ⟨fun x hx => Nat.le_trans (mem_top_le_symbolMax hx) h,
           fun y hy => Nat.le_trans (mem_bot_le_symbolMax hy) h⟩
  · intro ⟨ht, hb⟩
    exact Nat.max_le.mpr ⟨foldl_max_le S.top 0 M (Nat.zero_le M) ht,
                          foldl_max_le S.bot 0 M (Nat.zero_le M) hb⟩

/-! ## Section 2: `shiftRow`, `shift`, `shiftIter`, and `ShiftEquiv` -/

private lemma shiftRow_strict {A : List Nat} (h : A.Pairwise (· < ·)) :
    (shiftRow A).Pairwise (· < ·) := by
  unfold shiftRow
  rw [List.pairwise_cons]
  constructor
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    omega
  · rw [List.pairwise_map]
    exact h.imp (fun hlt => Nat.succ_lt_succ hlt)

private lemma shift_valid {S : LusztigSymbol} (h : IsValidSymbol S) :
    IsValidSymbol (shift S) :=
  ⟨shiftRow_strict h.1, shiftRow_strict h.2⟩

private lemma shiftIter_valid (k : Nat) {S : LusztigSymbol} (h : IsValidSymbol S) :
    IsValidSymbol (shiftIter k S) := by
  induction k with
  | zero => exact h
  | succ k ih => exact shift_valid ih

private lemma shiftIter_add (a b : Nat) (S : LusztigSymbol) :
    shiftIter (a + b) S = shiftIter a (shiftIter b S) := by
  induction a with
  | zero => simp [shiftIter]
  | succ a ih =>
    rw [Nat.succ_add, shiftIter, shiftIter, ih]

private lemma shiftEquiv_refl (S : LusztigSymbol) : ShiftEquiv S S :=
  ⟨0, 0, rfl⟩

private lemma shiftEquiv_symm {S T : LusztigSymbol} (h : ShiftEquiv S T) : ShiftEquiv T S := by
  rcases h with ⟨k1, k2, heq⟩
  exact ⟨k2, k1, heq.symm⟩

private lemma shiftEquiv_trans {S T U : LusztigSymbol}
    (h1 : ShiftEquiv S T) (h2 : ShiftEquiv T U) : ShiftEquiv S U := by
  rcases h1 with ⟨k1, k2, heq1⟩
  rcases h2 with ⟨j1, j2, heq2⟩
  refine ⟨j1 + k1, k2 + j2, ?_⟩
  rw [shiftIter_add, heq1, ← shiftIter_add, Nat.add_comm j1 k2, shiftIter_add, heq2,
      ← shiftIter_add]

private lemma shiftEquiv_shift (S : LusztigSymbol) : ShiftEquiv (shift S) S :=
  ⟨0, 1, rfl⟩

private lemma shiftEquiv_shiftIter (k : Nat) (S : LusztigSymbol) :
    ShiftEquiv (shiftIter k S) S :=
  ⟨0, k, rfl⟩

private lemma shiftRow_length (A : List Nat) : (shiftRow A).length = A.length + 1 := by
  simp [shiftRow]

private lemma shiftRow_sum (A : List Nat) : (shiftRow A).sum = A.sum + A.length := by
  unfold shiftRow
  induction A with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.zero_add] at ih ⊢
    omega

private lemma shift_signedDefect (S : LusztigSymbol) :
    signedDefect (shift S) = signedDefect S := by
  simp only [signedDefect, shift, shiftRow_length]
  omega

private lemma shiftIter_signedDefect (k : Nat) (S : LusztigSymbol) :
    signedDefect (shiftIter k S) = signedDefect S := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftIter, shift_signedDefect, ih]

private lemma shiftIter_top_length (k : Nat) (S : LusztigSymbol) :
    (shiftIter k S).top.length = S.top.length + k := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih =>
    simp only [shiftIter, shift, shiftRow_length, ih]
    omega

private lemma shiftIter_bot_length (k : Nat) (S : LusztigSymbol) :
    (shiftIter k S).bot.length = S.bot.length + k := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih =>
    simp only [shiftIter, shift, shiftRow_length, ih]
    omega

private lemma shiftRow_inj {A B : List Nat} (h : shiftRow A = shiftRow B) : A = B := by
  unfold shiftRow at h
  have hmap : A.map (· + 1) = B.map (· + 1) := List.cons.inj h |>.2
  exact List.map_injective_iff.mpr (fun _ _ heq => Nat.succ.inj heq) hmap

private lemma shift_inj {S T : LusztigSymbol} (h : shift S = shift T) : S = T := by
  cases S; cases T
  simp only [shift, LusztigSymbol.mk.injEq] at h ⊢
  exact ⟨shiftRow_inj h.1, shiftRow_inj h.2⟩

private lemma shiftIter_inj (k : Nat) {S T : LusztigSymbol}
    (h : shiftIter k S = shiftIter k T) : S = T := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (shift_inj h)

private lemma mem_shiftRow {A : List Nat} {x : Nat} :
    x ∈ shiftRow A ↔ x = 0 ∨ ∃ y ∈ A, x = y + 1 := by
  simp [shiftRow, eq_comm]

/-! ## Section 3: `compRevRow`, `dualSymbolAt`, and Part 1 -/

private lemma range_strict (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private lemma mem_compRevRow {M : Nat} {A : List Nat} {y : Nat} :
    y ∈ compRevRow M A ↔ y ≤ M ∧ M - y ∉ A := by
  simp only [compRevRow, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

private lemma compRevRow_strict (M : Nat) (A : List Nat) :
    (compRevRow M A).Pairwise (· < ·) :=
  (range_strict (M + 1)).filter _

private lemma dualSymbolAt_valid (M : Nat) (S : LusztigSymbol) :
    IsValidSymbol (dualSymbolAt M S) :=
  ⟨compRevRow_strict M S.bot, compRevRow_strict M S.top⟩

private lemma dualSymbol_valid (S : LusztigSymbol) :
    IsValidSymbol (dualSymbol S) :=
  dualSymbolAt_valid (symbolMax S) S

private lemma compRevRow_succ {M : Nat} {A : List Nat} (hM : ∀ x ∈ A, x ≤ M) :
    compRevRow (M + 1) A = shiftRow (compRevRow M A) := by
  apply strict_eq_of_mem_iff (compRevRow_strict (M + 1) A) (shiftRow_strict (compRevRow_strict M A))
  intro y
  rw [mem_compRevRow, mem_shiftRow]
  cases y with
  | zero =>
    constructor
    · intro _; left; rfl
    · intro _
      refine ⟨Nat.zero_le _, ?_⟩
      intro hmem
      have := hM (M + 1) hmem
      omega
  | succ z =>
    constructor
    · intro ⟨hle, hnot⟩
      right
      refine ⟨z, ?_, rfl⟩
      rw [mem_compRevRow]
      refine ⟨by omega, ?_⟩
      simpa [Nat.succ_sub_succ] using hnot
    · intro h
      rcases h with h0 | ⟨w, hw, heq⟩
      · cases h0
      · have hzw : z = w := Nat.succ.inj heq
        subst hzw
        rw [mem_compRevRow] at hw
        refine ⟨by omega, ?_⟩
        simpa [Nat.succ_sub_succ] using hw.2

private lemma dualSymbolAt_succ {M : Nat} {S : LusztigSymbol} (hM : symbolMax S ≤ M) :
    dualSymbolAt (M + 1) S = shift (dualSymbolAt M S) := by
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp hM
  simp only [dualSymbolAt, shift, compRevRow_succ ht, compRevRow_succ hb]

private lemma dualSymbolAt_add {M d : Nat} {S : LusztigSymbol} (hM : symbolMax S ≤ M) :
    dualSymbolAt (M + d) S = shiftIter d (dualSymbolAt M S) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, dualSymbolAt_succ (Nat.le_trans hM (Nat.le_add_right M d)), ih, shiftIter]

private lemma dualSymbolAt_shiftEquiv {S : LusztigSymbol} {M : Nat} (hM : symbolMax S ≤ M) :
    ShiftEquiv (dualSymbolAt M S) (dualSymbol S) := by
  have hdiff : M = symbolMax S + (M - symbolMax S) := by omega
  refine ⟨0, M - symbolMax S, ?_⟩
  unfold dualSymbol
  rw [shiftIter, ← dualSymbolAt_add (Nat.le_refl (symbolMax S)), ← hdiff]

private lemma compRevRow_shiftRow (M : Nat) (A : List Nat) :
    compRevRow (M + 1) (shiftRow A) = compRevRow M A := by
  apply strict_eq_of_mem_iff (compRevRow_strict (M + 1) (shiftRow A)) (compRevRow_strict M A)
  intro y
  rw [mem_compRevRow, mem_compRevRow, mem_shiftRow]
  constructor
  · intro ⟨hle, hnot⟩
    have hlt : y ≤ M := by
      by_contra hgt
      have hy : y = M + 1 := by omega
      apply hnot
      left; omega
    refine ⟨hlt, ?_⟩
    intro hmem
    apply hnot
    right
    exact ⟨M - y, hmem, by omega⟩
  · intro ⟨hle, hnot⟩
    refine ⟨by omega, ?_⟩
    intro h
    rcases h with h0 | ⟨w, hw, heq⟩
    · omega
    · have : w = M - y := by omega
      subst this
      exact hnot hw

private lemma dualSymbolAt_shift (M : Nat) (S : LusztigSymbol) :
    dualSymbolAt (M + 1) (shift S) = dualSymbolAt M S := by
  simp only [dualSymbolAt, shift, compRevRow_shiftRow]

private lemma dualSymbol_shift_equiv (S : LusztigSymbol) :
    ShiftEquiv (dualSymbol (shift S)) (dualSymbol S) := by
  let M := max (symbolMax S) (symbolMax (shift S))
  have h1 : ShiftEquiv (dualSymbolAt (M + 1) (shift S)) (dualSymbol (shift S)) :=
    dualSymbolAt_shiftEquiv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
  have h2 : ShiftEquiv (dualSymbolAt M S) (dualSymbol S) :=
    dualSymbolAt_shiftEquiv (Nat.le_max_left _ _)
  rw [dualSymbolAt_shift] at h1
  exact shiftEquiv_trans (shiftEquiv_symm h1) h2

private lemma dualSymbol_shiftIter_equiv (k : Nat) (S : LusztigSymbol) :
    ShiftEquiv (dualSymbol (shiftIter k S)) (dualSymbol S) := by
  induction k with
  | zero => exact shiftEquiv_refl _
  | succ k ih =>
    rw [shiftIter]
    exact shiftEquiv_trans (dualSymbol_shift_equiv _) ih

private lemma dualSymbol_congr {S T : LusztigSymbol} (h : ShiftEquiv S T) :
    ShiftEquiv (dualSymbol S) (dualSymbol T) := by
  rcases h with ⟨k1, k2, heq⟩
  have h1 := dualSymbol_shiftIter_equiv k1 S
  have h2 := dualSymbol_shiftIter_equiv k2 T
  rw [heq] at h1
  exact shiftEquiv_trans (shiftEquiv_symm h1) h2

private lemma compRevRow_compRevRow {M : Nat} {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hM : ∀ x ∈ A, x ≤ M) :
    compRevRow M (compRevRow M A) = A := by
  apply strict_eq_of_mem_iff (compRevRow_strict M (compRevRow M A)) hA
  intro y
  rw [mem_compRevRow, mem_compRevRow]
  constructor
  · intro ⟨hle, hnot⟩
    by_contra hy
    apply hnot
    exact ⟨by omega, by rw [Nat.sub_sub_self hle]; exact hy⟩
  · intro hy
    have hle := hM y hy
    refine ⟨hle, ?_⟩
    intro ⟨_, hnot⟩
    rw [Nat.sub_sub_self hle] at hnot
    exact hnot hy

private lemma dualSymbolAt_invol {M : Nat} {S : LusztigSymbol}
    (hS : IsValidSymbol S) (hM : symbolMax S ≤ M) :
    dualSymbolAt M (dualSymbolAt M S) = S := by
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp hM
  cases S with | mk top bot =>
  simp only [dualSymbolAt, compRevRow_compRevRow hS.1 ht, compRevRow_compRevRow hS.2 hb]

private lemma symbolMax_dualSymbolAt_le (M : Nat) (S : LusztigSymbol) :
    symbolMax (dualSymbolAt M S) ≤ M := by
  rw [symbolMax_le_iff]
  constructor
  · intro x hx; exact (mem_compRevRow.mp hx).1
  · intro y hy; exact (mem_compRevRow.mp hy).1

private lemma dualSymbol_invol {S : LusztigSymbol} (hS : IsValidSymbol S) :
    ShiftEquiv (dualSymbol (dualSymbol S)) S := by
  have hle : symbolMax (dualSymbol S) ≤ symbolMax S :=
    symbolMax_dualSymbolAt_le (symbolMax S) S
  have h1 : ShiftEquiv (dualSymbolAt (symbolMax S) (dualSymbol S)) (dualSymbol (dualSymbol S)) :=
    dualSymbolAt_shiftEquiv hle
  rw [dualSymbol, dualSymbolAt_invol hS (Nat.le_refl _)] at h1
  exact shiftEquiv_symm h1

/-! ## Section 4: Length, Sum, Defect, Rank, Hooks, and Cohooks -/

private lemma range_map_sub_eq_reverse (M : Nat) :
    (List.range (M + 1)).map (fun y => M - y) = (List.range (M + 1)).reverse := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
    have hmap : (List.range (M + 1)).map ((fun y => M + 1 - y) ∘ (· + 1)) =
        (List.range (M + 1)).map (fun y => M - y) := by
      apply List.map_congr_left
      intro x _
      simp [Nat.succ_sub_succ]
    rw [hmap, ih, Nat.sub_zero]
    have hrev : (List.range (M + 1)).reverse =
        ((List.range (M + 1)).map (· + 1)).reverse.map (· - 1) := by
      rw [← List.map_reverse, List.map_map]
      simp [Function.comp_def]
    -- Simpler: use List.range_succ on RHS directly
    have hrhs : (List.range (M + 2)).reverse = (M + 1) :: (List.range (M + 1)).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [← hrhs]
    -- Wait: LHS is (M + 1) :: (List.range (M + 1)).reverse, RHS was ((List.range (M + 1)).map (· + 1)).reverse ++ [0]
    -- Let's prove directly without rw [List.reverse_cons]
    have haux : ((List.range (M + 1)).map (· + 1)).reverse ++ [0] = (List.range (M + 2)).reverse := by
      rw [← List.reverse_cons, ← List.range_succ_eq_map]
    rw [haux, hrhs]

private lemma range_filter_mem_eq {M : Nat} {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hM : ∀ x ∈ A, x ≤ M) :
    (List.range (M + 1)).filter (· ∈ A) = A := by
  apply strict_eq_of_mem_iff ((range_strict (M + 1)).filter _) hA
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨Nat.lt_succ_of_le (hM x hx), hx⟩

private lemma filter_length_add_not (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

private lemma filter_sum_add_not (L : List Nat) (p : Nat → Bool) :
    (L.filter p).sum + (L.filter fun x => !p x).sum = L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

private lemma compRevRow_eq_reverse_map (M : Nat) (A : List Nat) :
    compRevRow M A =
    (((List.range (M + 1)).filter fun x => !(x ∈ A)).map fun x => M - x).reverse := by
  unfold compRevRow
  have h1 : ((List.range (M + 1)).filter fun x => !(x ∈ A)).reverse =
      (List.range (M + 1)).reverse.filter fun x => !(x ∈ A) :=
    (List.filter_reverse ..).symm
  rw [← List.map_reverse, h1, ← range_map_sub_eq_reverse, List.filter_map, List.map_map]
  have hpred : ((fun x => !(x ∈ A)) ∘ fun y => M - y) = fun y => !(M - y ∈ A) := rfl
  rw [hpred]
  have hid : ∀ y ∈ (List.range (M + 1)).filter (fun y => !(M - y ∈ A)), M - (M - y) = y := by
    intro y hy
    have hle : y ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hy).1)
    exact Nat.sub_sub_self hle
  symm
  calc
    List.map ((fun x => M - x) ∘ fun y => M - y)
        ((List.range (M + 1)).filter fun y => !(M - y ∈ A))
      = List.map id ((List.range (M + 1)).filter fun y => !(M - y ∈ A)) := by
        apply List.map_congr_left
        intro y hy
        exact hid y hy
    _ = (List.range (M + 1)).filter fun y => !(M - y ∈ A) := List.map_id _

private lemma compRevRow_length {M : Nat} {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hM : ∀ x ∈ A, x ≤ M) :
    (compRevRow M A).length + A.length = M + 1 := by
  rw [compRevRow_eq_reverse_map, List.length_reverse, List.length_map]
  have h1 := filter_length_add_not (List.range (M + 1)) (fun x => decide (x ∈ A))
  rw [List.length_range] at h1
  have h2 : (List.range (M + 1)).filter (fun x => decide (x ∈ A)) = A :=
    range_filter_mem_eq hA hM
  rw [h2] at h1
  omega

private lemma range_sum_twice (n : Nat) : 2 * (List.range n).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      have : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by
        rw [Nat.add_mul k 2 (k + 1), Nat.mul_comm k (k + 1)]
      simpa using this

private lemma map_sub_sum {M : Nat} (L : List Nat) (hL : ∀ x ∈ L, x ≤ M) :
    (L.map fun x => M - x).sum + L.sum = M * L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : a ≤ M := hL a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x ≤ M := fun x hx => hL x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h := ih has
    omega

private lemma compRevRow_sum_twice {M : Nat} {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hM : ∀ x ∈ A, x ≤ M) :
    2 * (compRevRow M A).sum + 2 * M * A.length = M * (M + 1) + 2 * A.sum := by
  rw [compRevRow_eq_reverse_map, List.sum_reverse]
  let L := (List.range (M + 1)).filter fun x => !(x ∈ A)
  have hL_le : ∀ x ∈ L, x ≤ M := by
    intro x hx
    exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hx).1)
  have hmsub := map_sub_sum L hL_le
  have hlen : L.length + A.length = M + 1 := by
    have h1 := filter_length_add_not (List.range (M + 1)) (fun x => decide (x ∈ A))
    rw [List.length_range, range_filter_mem_eq hA hM] at h1
    dsimp only [L]
    omega
  have hsum : L.sum + A.sum = (List.range (M + 1)).sum := by
    have h1 := filter_sum_add_not (List.range (M + 1)) (fun x => decide (x ∈ A))
    rw [range_filter_mem_eq hA hM] at h1
    dsimp only [L]
    omega
  have hrsum : 2 * (List.range (M + 1)).sum = (M + 1) * M := by
    simpa using range_sum_twice (M + 1)
  have h1 : 2 * (L.map fun x => M - x).sum + 2 * L.sum = 2 * M * L.length := by
    calc 2 * (L.map fun x => M - x).sum + 2 * L.sum
        = 2 * ((L.map fun x => M - x).sum + L.sum) := by omega
      _ = 2 * (M * L.length) := by rw [hmsub]
      _ = 2 * M * L.length := by rw [Nat.mul_assoc]
  have h2 : 2 * M * L.length + 2 * M * A.length = 2 * M * (M + 1) := by
    rw [← Nat.mul_add, hlen]
  have h3 : (M + 1) * M = M * (M + 1) := Nat.mul_comm _ _
  have h4 : 2 * M * (M + 1) = 2 * (M * (M + 1)) := Nat.mul_assoc 2 M (M + 1)
  change 2 * (L.map fun x => M - x).sum + 2 * M * A.length = M * (M + 1) + 2 * A.sum
  omega

private lemma dualSymbolAt_signedDefect {M : Nat} {S : LusztigSymbol}
    (hS : IsValidSymbol S) (hM : symbolMax S ≤ M) :
    signedDefect (dualSymbolAt M S) = signedDefect S := by
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp hM
  have h1 := compRevRow_length hS.1 ht
  have h2 := compRevRow_length hS.2 hb
  simp only [signedDefect, dualSymbolAt]
  omega

private lemma dualSymbol_signedDefect {S : LusztigSymbol} (hS : IsValidSymbol S) :
    signedDefect (dualSymbol S) = signedDefect S :=
  dualSymbolAt_signedDefect hS (Nat.le_refl _)

private lemma dualSymbol_defect {S : LusztigSymbol} (hS : IsValidSymbol S) :
    defect (dualSymbol S) = defect S := by
  have h := dualSymbol_signedDefect hS
  simp only [signedDefect, defect] at h ⊢
  split_ifs <;> omega

private lemma strict_sum_ge_tri_shift (c : Nat) {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hc : ∀ x ∈ A, c ≤ x) :
    2 * c * A.length + A.length * (A.length - 1) ≤ 2 * A.sum := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih =>
    have ⟨ha, has⟩ := List.pairwise_cons.mp hA
    have hac : c ≤ a := hc a (List.mem_cons_self ..)
    have hih := ih (c + 1) has (fun x hx => Nat.le_trans (Nat.succ_le_succ hac) (ha x hx))
    simp only [List.length_cons, List.sum_cons, Nat.add_sub_cancel]
    have h1 : 2 * (c + 1) * as.length = 2 * c * as.length + 2 * as.length := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have h2 : (as.length + 1) * as.length = as.length * (as.length - 1) + 2 * as.length := by
      cases as with
      | nil => simp
      | cons b bs =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have ha1 : (bs.length + 1 + 1) * (bs.length + 1) =
            (bs.length + 1) * (bs.length + 1) + (bs.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have ha2 : (bs.length + 1) * (bs.length + 1) =
            (bs.length + 1) * bs.length + (bs.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
    have h3 : 2 * c * (as.length + 1) = 2 * c * as.length + 2 * c := by
      rw [Nat.mul_add]; omega
    omega

private lemma tri_add_ge_sq_div4 (r s : Nat) :
    (r + s - 1) ^ 2 / 4 ≤ r * (r - 1) / 2 + s * (s - 1) / 2 := by
  have heven : ∀ n : Nat, 2 ∣ n * (n - 1) := by
    intro n
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · let m := k / 2
        have hm : k = 2 * m := by omega
        refine ⟨(2 * m + 1) * m, ?_⟩
        rw [Nat.add_sub_cancel, hm]
        rw [Nat.mul_comm (2 * m + 1) (2 * m), Nat.mul_assoc, Nat.mul_comm m (2 * m + 1)]
      · let m := k / 2
        have hm : k = 2 * m + 1 := by omega
        refine ⟨(m + 1) * (2 * m + 1), ?_⟩
        rw [Nat.add_sub_cancel, hm]
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.mul_assoc]
  have h2r : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' (heven r)
  have h2s : 2 * (s * (s - 1) / 2) = s * (s - 1) := Nat.mul_div_cancel' (heven s)
  have hineq : (r + s - 1) ^ 2 ≤ 2 * (r * (r - 1) + s * (s - 1)) + 1 := by
    cases r with
    | zero =>
      cases s with
      | zero => simp
      | succ s' =>
        simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.zero_mul, Nat.pow_two]
        have h1 : s' * s' ≤ 2 * ((s' + 1) * s') + 1 := by
          rw [Nat.add_mul]; omega
        exact h1
    | succ r' =>
      cases s with
      | zero =>
        simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.zero_mul, Nat.pow_two]
        have h1 : r' * r' ≤ 2 * ((r' + 1) * r') + 1 := by
          rw [Nat.add_mul]; omega
        exact h1
      | succ s' =>
        simp only [Nat.add_sub_cancel, Nat.pow_two]
        -- Pure Nat arithmetic: (r' + s' + 1)^2 ≤ 2 * ((r'+1)*r' + (s'+1)*s') + 1
        have hnat : ∀ a b : Nat, (a + b + 1) * (a + b + 1) ≤ 2 * ((a + 1) * a + (b + 1) * b) + 1 := by
          intro a b
          have hdiff : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
            intro x y
            rcases Nat.le_total x y with hxy | hyx
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
              have : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]; omega
              have : x * (x + d) = x * x + x * d := Nat.mul_add x x d
              omega
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
              have : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d y]; omega
              have : (y + d) * y = y * y + d * y := Nat.add_mul y d y
              have : d * y = y * d := Nat.mul_comm d y
              omega
          have hL : (a + b + 1) * (a + b + 1) =
              a * a + b * b + 2 * (a * b) + 2 * a + 2 * b + 1 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
                Nat.mul_add, Nat.mul_comm b a]
            omega
          have hR : 2 * ((a + 1) * a + (b + 1) * b) + 1 =
              2 * (a * a) + 2 * (b * b) + 2 * a + 2 * b + 1 := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          have := hdiff a b
          omega
        have : r' + 1 + (s' + 1) - 1 = r' + s' + 1 := by omega
        rw [this]
        exact hnat r' s'
  omega

private lemma dualSymbol_rank {S : LusztigSymbol} (hS : IsValidSymbol S) :
    rank (dualSymbol S) = rank S := by
  let M := symbolMax S
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp (Nat.le_refl M)
  have hr' := compRevRow_length hS.2 hb
  have hs' := compRevRow_length hS.1 ht
  have hsumt := compRevRow_sum_twice hS.2 hb
  have hsums := compRevRow_sum_twice hS.1 ht
  set r := S.top.length
  set s := S.bot.length
  set r' := (compRevRow M S.bot).length
  set s' := (compRevRow M S.top).length
  have hsum_eq : (compRevRow M S.bot).sum + (compRevRow M S.top).sum + M * (r + s) =
      M * (M + 1) + (S.top.sum + S.bot.sum) := by
    have hm1 : 2 * (M * (r + s)) = 2 * M * r + 2 * M * s := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hsq_ge : (r + s - 1) ^ 2 / 4 ≤ S.top.sum + S.bot.sum := by
    have h1 : r * (r - 1) ≤ 2 * S.top.sum := by
      have := strict_sum_ge_tri_shift 0 hS.1 (fun _ _ => Nat.zero_le _)
      simpa [r] using this
    have h2 : s * (s - 1) ≤ 2 * S.bot.sum := by
      have := strict_sum_ge_tri_shift 0 hS.2 (fun _ _ => Nat.zero_le _)
      simpa [s] using this
    have h3 := tri_add_ge_sq_div4 r s
    omega
  have h2M2 : ∀ x : Nat, (2 * x) * (2 * x) = 4 * (x * x) := by
    intro x
    rw [Nat.mul_assoc 2 x (2 * x), Nat.mul_comm x (2 * x), Nat.mul_assoc 2 x x,
        ← Nat.mul_assoc 2 2 (x * x)]
  simp only [rank, dualSymbol, dualSymbolAt]
  change (compRevRow M S.bot).sum + (compRevRow M S.top).sum - (r' + s' - 1) ^ 2 / 4 =
      S.top.sum + S.bot.sum - (r + s - 1) ^ 2 / 4
  by_cases h0 : r + s = 0
  · have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    have htop0 : S.top = [] := List.eq_nil_of_length_eq_zero hr0
    have hbot0 : S.bot = [] := List.eq_nil_of_length_eq_zero hs0
    have hsum_top0 : S.top.sum = 0 := by rw [htop0]; rfl
    have hsum_bot0 : S.bot.sum = 0 := by rw [hbot0]; rfl
    have hr'0 : r' = M + 1 := by omega
    have hs'0 : s' = M + 1 := by omega
    have hsum0 : (compRevRow M S.bot).sum + (compRevRow M S.top).sum = M * (M + 1) := by
      rw [h0, Nat.mul_zero, Nat.add_zero, hsum_top0, hsum_bot0, Nat.add_zero] at hsum_eq
      exact hsum_eq
    have hsq0 : (r' + s' - 1) ^ 2 / 4 = M * (M + 1) := by
      have : r' + s' - 1 = 2 * M + 1 := by omega
      rw [this, Nat.pow_two]
      have hmul : (2 * M + 1) * (2 * M + 1) = 4 * (M * (M + 1)) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, h2M2 M]
        omega
      rw [hmul]
      omega
    omega
  · by_cases h0' : r' + s' = 0
    · have hr'0 : r' = 0 := by omega
      have hs'0 : s' = 0 := by omega
      have htop'0 : compRevRow M S.bot = [] := List.eq_nil_of_length_eq_zero hr'0
      have hbot'0 : compRevRow M S.top = [] := List.eq_nil_of_length_eq_zero hs'0
      have hsum_top'0 : (compRevRow M S.bot).sum = 0 := by rw [htop'0]; rfl
      have hsum_bot'0 : (compRevRow M S.top).sum = 0 := by rw [hbot'0]; rfl
      have hrs : r + s = 2 * (M + 1) := by omega
      have hsum0 : S.top.sum + S.bot.sum = M * (M + 1) := by
        rw [hsum_top'0, hsum_bot'0, hrs] at hsum_eq
        have hm : M * (2 * (M + 1)) = 2 * (M * (M + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
        omega
      have hsq0 : (r + s - 1) ^ 2 / 4 = M * (M + 1) := by
        have : r + s - 1 = 2 * M + 1 := by omega
        rw [this, Nat.pow_two]
        have hmul : (2 * M + 1) * (2 * M + 1) = 4 * (M * (M + 1)) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, h2M2 M]
          omega
        rw [hmul]
        omega
      omega
    have hu_pos : 1 ≤ r + s := by omega
    have hu_le : r + s ≤ 2 * M + 1 := by omega
    have hsq_diff : (r' + s' - 1) ^ 2 + 4 * M * (r + s) =
        (r + s - 1) ^ 2 + 4 * M * (M + 1) := by
      have h1 : r' + s' - 1 = 2 * (M + 1) - (r + s) - 1 := by omega
      set u := r + s
      have h2 : (2 * (M + 1) - u - 1) + (u - 1) = 2 * M := by omega
      set v := u - 1
      have huv : u = v + 1 := by omega
      have h2M : v ≤ 2 * M := by omega
      set w := 2 * M - v
      have hvw : w + v = 2 * M := by omega
      have hw : r' + s' - 1 = w := by omega
      rw [hw, huv, Nat.pow_two, Nat.pow_two]
      have hsq1 : (w + v) * (w + v) = w * w + 2 * (w * v) + v * v := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v w]; omega
      have hsq2 : (2 * M) * (2 * M) = 4 * M * M := by
        rw [h2M2 M, Nat.mul_assoc]
      have hmul1 : w * w + 2 * (w * v) + v * v = 4 * M * M := by
        rw [← hsq1, hvw, hsq2]
      have hmul2 : 2 * (w * v) + 2 * (v * v) = 4 * M * v := by
        have : 2 * (w * v) + 2 * (v * v) = 2 * ((w + v) * v) := by
          rw [Nat.add_mul]; omega
        rw [this, hvw, ← Nat.mul_assoc 2 (2 * M) v, ← Nat.mul_assoc 2 2 M]
      have hmul3 : 4 * M * (v + 1) = 4 * M * v + 4 * M := by rw [Nat.mul_add, Nat.mul_one]
      have hmul4 : 4 * M * (M + 1) = 4 * M * M + 4 * M := by rw [Nat.mul_add, Nat.mul_one]
      have hsub : w * w + 4 * M * v = v * v + 4 * M * M := by omega
      omega
    have hdiv_diff : (r' + s' - 1) ^ 2 / 4 + M * (r + s) =
        (r + s - 1) ^ 2 / 4 + M * (M + 1) := by
      have : 4 * (M * (r + s)) = 4 * M * (r + s) := (Nat.mul_assoc 4 M (r + s)).symm
      have : 4 * (M * (M + 1)) = 4 * M * (M + 1) := (Nat.mul_assoc 4 M (M + 1)).symm
      omega
    omega

private lemma countP_range_sub (n : Nat) (p : Nat → Bool) :
    (List.range n).countP (fun z => p (n - 1 - z)) = (List.range n).countP p := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : (List.range (m + 1)).countP (fun z => p (m - z)) =
        ((List.range (m + 1)).map (fun z => m - z)).countP p := by
      rw [List.countP_map]; rfl
    simpa [Nat.add_sub_cancel, range_map_sub_eq_reverse, List.countP_reverse] using h1

private lemma count_hook_compRevRow {M d : Nat} {A : List Nat} (B : List Nat)
    (hA : A.Pairwise (· < ·)) (hAM : ∀ x ∈ A, x ≤ M) (hd : 1 ≤ d) :
    A.countP (fun x => d ≤ x && !(x - d ∈ B)) =
    (compRevRow M B).countP (fun y => d ≤ y && !(y - d ∈ compRevRow M A)) := by
  have hLHS : A.countP (fun x => d ≤ x && !(x - d ∈ B)) =
      (List.range (M + 1)).countP (fun x => (x ∈ A) && d ≤ x && !(x - d ∈ B)) := by
    conv_lhs => rw [← range_filter_mem_eq hA hAM]
    rw [List.countP_filter]
    congr 1; funext x
    cases decide (x ∈ A) <;> cases decide (d ≤ x) <;> cases decide (x - d ∈ B) <;> rfl
  have hRHS : (compRevRow M B).countP (fun y => d ≤ y && !(y - d ∈ compRevRow M A)) =
      (List.range (M + 1)).countP (fun y => !(M - y ∈ B) && d ≤ y && (M - (y - d) ∈ A)) := by
    change ((List.range (M + 1)).filter fun y => !(M - y ∈ B)).countP
      (fun y => d ≤ y && !(y - d ∈ compRevRow M A)) = _
    rw [List.countP_filter]
    apply List.countP_congr
    intro y hy
    have hle : y ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hy)
    have hle' : y - d ≤ M := Nat.le_trans (Nat.sub_le y d) hle
    have hmem : (y - d ∈ compRevRow M A) ↔ M - (y - d) ∉ A := by
      rw [mem_compRevRow]; exact ⟨fun h => h.2, fun h => ⟨hle', h⟩⟩
    by_cases h1 : M - y ∈ B <;> by_cases h2 : d ≤ y <;> by_cases h3 : M - (y - d) ∈ A <;>
      simp [hmem, h1, h2, h3]
  rw [hLHS, hRHS]
  by_cases hMd : M < d
  · have h0L : (List.range (M + 1)).countP (fun x => (x ∈ A) && d ≤ x && !(x - d ∈ B)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      have := List.mem_range.mp hx
      have : ¬ (d ≤ x) := by omega
      simp [this]
    have h0R : (List.range (M + 1)).countP (fun y => !(M - y ∈ B) && d ≤ y && (M - (y - d) ∈ A)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      have := List.mem_range.mp hy
      have : ¬ (d ≤ y) := by omega
      simp [this]
    rw [h0L, h0R]
  · have hsplit : ∀ (p : Nat → Bool),
        (List.range (M + 1)).countP (fun x => decide (d ≤ x) && p x) =
        (List.range (M + 1 - d)).countP (fun z => p (d + z)) := by
      intro p
      have hrange : List.range (M + 1) =
          List.range d ++ (List.range (M + 1 - d)).map (fun z => d + z) := by
        have hadd : M + 1 = d + (M + 1 - d) := by omega
        conv_lhs => rw [hadd, List.range_add]
      rw [hrange, List.countP_append, List.countP_map]
      have h0 : (List.range d).countP (fun x => decide (d ≤ x) && p x) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := List.mem_range.mp hx
        have : ¬ (d ≤ x) := by omega
        simp [this]
      rw [h0, Nat.zero_add]
      apply List.countP_congr
      intro z _
      have : d ≤ d + z := Nat.le_add_right d z
      simp [this]
    have hL1 : (List.range (M + 1)).countP (fun x => (x ∈ A) && d ≤ x && !(x - d ∈ B)) =
        (List.range (M + 1)).countP (fun x => decide (d ≤ x) && ((x ∈ A) && !(x - d ∈ B))) := by
      congr 1; funext x
      cases decide (x ∈ A) <;> cases decide (d ≤ x) <;> cases decide (x - d ∈ B) <;> rfl
    have hR1 : (List.range (M + 1)).countP (fun y => !(M - y ∈ B) && d ≤ y && (M - (y - d) ∈ A)) =
        (List.range (M + 1)).countP (fun y => decide (d ≤ y) && (!(M - y ∈ B) && (M - (y - d) ∈ A))) := by
      congr 1; funext y
      cases decide (M - y ∈ B) <;> cases decide (d ≤ y) <;> cases decide (M - (y - d) ∈ A) <;> rfl
    rw [hL1, hR1, hsplit, hsplit]
    rw [← countP_range_sub (M + 1 - d) (fun z => decide (d + z ∈ A) && !(d + z - d ∈ B))]
    apply List.countP_congr
    intro z hz
    have hzlt : z < M + 1 - d := List.mem_range.mp hz
    have hsub1 : M - (d + z) = M + 1 - d - 1 - z := by omega
    have hsub2 : d + (M + 1 - d - 1 - z) = M - (d + z - d) := by omega
    have hsub3 : d + (M + 1 - d - 1 - z) - d = M + 1 - d - 1 - z := by omega
    rw [hsub1, hsub3, hsub2]
    cases decide (M - (d + z - d) ∈ A) <;> cases decide (M + 1 - d - 1 - z ∈ B) <;> rfl

private lemma dualSymbol_countHooks {S : LusztigSymbol} (hS : IsValidSymbol S)
    {d : Nat} (hd : 1 ≤ d) :
    countHooks (dualSymbol S) d = countHooks S d := by
  let M := symbolMax S
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp (Nat.le_refl M)
  dsimp only [countHooks, dualSymbol, dualSymbolAt]
  have h1 := count_hook_compRevRow S.top hS.1 ht hd
  have h2 := count_hook_compRevRow S.bot hS.2 hb hd
  dsimp only [M] at h1 h2
  rw [← h1, ← h2]
  exact Nat.add_comm _ _

private lemma dualSymbol_countCohooks {S : LusztigSymbol} (hS : IsValidSymbol S)
    {d : Nat} (hd : 1 ≤ d) :
    countCohooks (dualSymbol S) d = countCohooks S d := by
  let M := symbolMax S
  have ⟨ht, hb⟩ := symbolMax_le_iff.mp (Nat.le_refl M)
  dsimp only [countCohooks, dualSymbol, dualSymbolAt]
  have h1 := count_hook_compRevRow S.bot hS.1 ht hd
  have h2 := count_hook_compRevRow S.top hS.2 hb hd
  dsimp only [M] at h1 h2
  rw [← h1, ← h2]

/-! ## Section 5: Bi-Partitions (`rowToPartition`) and Conjugate Partitions (`conjPartition`) -/

private lemma zipIdx_map_eq_of_strict {A : List Nat} (k : Nat) (hA : A.Pairwise (· < ·)) :
    (A.zipIdx k).map (fun p => p.1) = A := by
  induction A generalizing k with
  | nil => simp
  | cons a as ih =>
    simp [List.zipIdx_cons, ih (k + 1) (List.pairwise_cons.mp hA).2]

private lemma rowToPartition_shiftRow (A : List Nat) :
    rowToPartition (shiftRow A) = rowToPartition A := by
  unfold rowToPartition shiftRow
  have hzip : ∀ (L : List Nat) (k : Nat),
      ((L.map (· + 1)).zipIdx (k + 1)).map (fun p => p.1 - p.2) =
      (L.zipIdx k).map (fun p => p.1 - p.2) := by
    intro L
    induction L with
    | nil => intro k; simp
    | cons a as ih =>
      intro k
      simp only [List.map_cons, List.zipIdx_cons, Nat.succ_sub_succ]
      congr 1
      exact ih (k + 1)
  simp only [List.zipIdx_cons, List.map_cons, Nat.sub_zero, List.filter_cons,
    show ¬ (0 > 0) from Nat.lt_irrefl 0, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hzip A 0]

private lemma rowToPartition_shiftIter_top (k : Nat) (S : LusztigSymbol) :
    rowToPartition (shiftIter k S).top = rowToPartition S.top := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftIter, shift, rowToPartition_shiftRow, ih]

private lemma rowToPartition_shiftIter_bot (k : Nat) (S : LusztigSymbol) :
    rowToPartition (shiftIter k S).bot = rowToPartition S.bot := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftIter, shift, rowToPartition_shiftRow, ih]

private lemma zipIdx_sub_le_of_strict {A : List Nat} (hA : A.Pairwise (· < ·)) :
    ∀ k : Nat, (∀ x ∈ A, k ≤ x) →
      ((A.zipIdx k).map fun p => p.1 - p.2).Pairwise (· ≤ ·) := by
  induction A with
  | nil => intro k _; simp
  | cons a as ih =>
    intro k hk
    have ⟨ha, has⟩ := List.pairwise_cons.mp hA
    have hak : k ≤ a := hk a (List.mem_cons_self ..)
    simp only [List.zipIdx_cons, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih has (k + 1) (fun x hx => Nat.le_trans (Nat.succ_le_succ hak) (ha x hx))⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨x, idx⟩, hmem, rfl⟩
    -- Need: a - k ≤ x - idx for every (x, idx) ∈ as.zipIdx (k + 1)
    have hbound : ∀ (L : List Nat) (m : Nat), L.Pairwise (· < ·) →
        (∀ z ∈ L, a + 1 + (m - (k + 1)) ≤ z) → k + 1 ≤ m →
        ∀ p ∈ L.zipIdx m, a - k ≤ p.1 - p.2 := by
      intro L
      induction L with
      | nil => intro m _ _ _ p hp; cases hp
      | cons b bs ihb =>
        intro m hL hb hkm p hp
        have ⟨hblt, hbs⟩ := List.pairwise_cons.mp hL
        rw [List.zipIdx_cons, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · have := hb b (List.mem_cons_self ..)
          omega
        · apply ihb (m + 1) hbs ?_ (by omega) p hp'
          intro z hz
          have h1 := hb b (List.mem_cons_self ..)
          have h2 := hblt z hz
          omega
    exact hbound as (k + 1) has (fun z hz => by have := ha z hz; omega) (Nat.le_refl _) ⟨x, idx⟩ hmem

private lemma rowToPartition_sum_add_tri {A : List Nat} (hA : A.Pairwise (· < ·)) :
    2 * (rowToPartition A).sum + A.length * (A.length - 1) = 2 * A.sum := by
  have hsum_filter : ((A.zipIdx.map fun p => p.1 - p.2).filter (· > 0)).sum =
      (A.zipIdx.map fun p => p.1 - p.2).sum := by
    have hgen : ∀ L : List Nat, (L.filter (· > 0)).sum = L.sum := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih =>
        cases x with
        | zero => simp [ih]
        | succ x' => simp [ih]
    exact hgen _
  unfold rowToPartition
  rw [List.sum_reverse, hsum_filter]
  have haux : ∀ (L : List Nat) (k : Nat), L.Pairwise (· < ·) → (∀ x ∈ L, k ≤ x) →
      2 * ((L.zipIdx k).map fun p => p.1 - p.2).sum + 2 * k * L.length +
        L.length * (L.length - 1) = 2 * L.sum := by
    intro L
    induction L with
    | nil => intro k _ _; simp
    | cons a as ih =>
      intro k hL hk
      have ⟨ha, has⟩ := List.pairwise_cons.mp hL
      have hak : k ≤ a := hk a (List.mem_cons_self ..)
      have hih := ih (k + 1) has (fun x hx => Nat.le_trans (Nat.succ_le_succ hak) (ha x hx))
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_cancel]
      have h1 : 2 * (k + 1) * as.length = 2 * k * as.length + 2 * as.length := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have h2 : (as.length + 1) * as.length = as.length * (as.length - 1) + 2 * as.length := by
        cases as with
        | nil => simp
        | cons b bs =>
          simp only [List.length_cons, Nat.add_sub_cancel]
          have ha1 : (bs.length + 1 + 1) * (bs.length + 1) =
              (bs.length + 1) * (bs.length + 1) + (bs.length + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have ha2 : (bs.length + 1) * (bs.length + 1) =
              (bs.length + 1) * bs.length + (bs.length + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
      have h3 : 2 * k * (as.length + 1) = 2 * k * as.length + 2 * k := by
        rw [Nat.mul_add]; omega
      omega
  have := haux A 0 hA (fun _ _ => Nat.zero_le _)
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at this
  exact this

private lemma rank_eq_bipartition_sum {S : LusztigSymbol} (hS : IsValidSymbol S) :
    rank S = (rowToPartition S.top).sum + (rowToPartition S.bot).sum + defect S ^ 2 / 4 := by
  have ht := rowToPartition_sum_add_tri hS.1
  have hb := rowToPartition_sum_add_tri hS.2
  set r := S.top.length
  set s := S.bot.length
  set d := defect S
  have h2x2 : ∀ x : Nat, (2 * x) * (2 * x) = 4 * (x * x) := by
    intro x
    rw [Nat.mul_assoc 2 x (2 * x), Nat.mul_comm x (2 * x), Nat.mul_assoc 2 x x,
        ← Nat.mul_assoc 2 2 (x * x)]
  have hd_val : d = if r ≥ s then r - s else s - r := rfl
  have hd_sq : 2 * (r * (r - 1) + s * (s - 1)) = (r + s - 1) ^ 2 + d ^ 2 - (if r + s = 0 then 0 else 1) := by
    by_cases h0 : r + s = 0
    · have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      have hd0 : d = 0 := by rw [hd_val]; split_ifs <;> omega
      rw [hr0, hs0, hd0]
      simp
    · rw [if_neg h0]
      have hcase : ∀ a b : Nat, 1 ≤ a + b → b ≤ a →
          2 * (a * (a - 1) + b * (b - 1)) + 1 = (a + b - 1) ^ 2 + (a - b) ^ 2 := by
        intro a b hab hba
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
        cases b with
        | zero =>
          cases k with
          | zero => omega
          | succ k' =>
            simp only [Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel, Nat.zero_mul, Nat.sub_zero,
              Nat.pow_two]
            have h1 : (k' + 1) * (k' + 1) = k' * k' + 2 * k' + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            have h2 : (k' + 1) * k' = k' * k' + k' := by rw [Nat.add_mul, Nat.one_mul]
            omega
        | succ b' =>
          have h1 : b' + 1 + k - 1 = b' + k := by omega
          have h2 : b' + 1 + k + (b' + 1) - 1 = 2 * b' + k + 1 := by omega
          have h3 : b' + 1 + k - (b' + 1) = k := by omega
          rw [h1, h2, h3, Nat.add_sub_cancel, Nat.pow_two, Nat.pow_two]
          have hL : 2 * ((b' + 1 + k) * (b' + k) + (b' + 1) * b') + 1 =
              4 * (b' * b') + 4 * (b' * k) + 2 * (k * k) + 4 * b' + 2 * k + 1 := by
            have ha1 : (b' + 1 + k) * (b' + k) =
                b' * b' + 2 * (b' * k) + k * k + b' + k := by
              rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul,
                  Nat.mul_comm k b']
              omega
            have ha2 : (b' + 1) * b' = b' * b' + b' := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hR : (2 * b' + k + 1) * (2 * b' + k + 1) + k * k =
              4 * (b' * b') + 4 * (b' * k) + 2 * (k * k) + 4 * b' + 2 * k + 1 := by
            have ha1 : (2 * b' + k + 1) * (2 * b' + k + 1) =
                (2 * b' + k) * (2 * b' + k) + 2 * (2 * b' + k) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            have ha2 : (2 * b' + k) * (2 * b' + k) =
                4 * (b' * b') + 4 * (b' * k) + k * k := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h2x2 b', Nat.mul_comm k (2 * b')]
              have : 2 * b' * k = 2 * (b' * k) := Nat.mul_assoc 2 b' k
              omega
            omega
          rw [hL, hR]
      by_cases hge : r ≥ s
      · have hd1 : d = r - s := by rw [hd_val, if_pos hge]
        rw [hd1]
        have := hcase r s (by omega) hge
        omega
      · have hd1 : d = s - r := by rw [hd_val, if_neg hge]
        rw [hd1]
        have := hcase s r (by omega) (by omega)
        have hcomm : s + r = r + s := Nat.add_comm s r
        rw [hcomm] at this
        omega
  have hdiv : (r * (r - 1) + s * (s - 1)) / 2 = (r + s - 1) ^ 2 / 4 + d ^ 2 / 4 := by
    by_cases h0 : r + s = 0
    · have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      have hd0 : d = 0 := by rw [hd_val]; split_ifs <;> omega
      rw [hr0, hs0, hd0]
    · rw [if_neg h0] at hd_sq
      have hpar : (r + s - 1) % 2 ≠ d % 2 := by
        rw [hd_val]
        split_ifs <;> omega
      have hmod4 : ∀ x : Nat, x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
        intro x
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx
        · let m := x / 2
          have hxm : x = 2 * m := by omega
          rw [hxm, Nat.pow_two, h2x2 m]
          split_ifs <;> omega
        · let m := x / 2
          have hxm : x = 2 * m + 1 := by omega
          rw [hxm, Nat.pow_two]
          have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, h2x2 m]
            omega
          rw [this]; split_ifs <;> omega
      have hm1 := hmod4 (r + s - 1)
      have hm2 := hmod4 d
      have hsum_mod : (r + s - 1) ^ 2 % 4 + d ^ 2 % 4 = 1 := by
        rw [hm1, hm2]
        split_ifs <;> omega
      omega
  have heven_rs : r * (r - 1) + s * (s - 1) = 2 * ((r * (r - 1) + s * (s - 1)) / 2) := by
    omega
  simp only [rank]
  change S.top.sum + S.bot.sum - (r + s - 1) ^ 2 / 4 =
      (rowToPartition S.top).sum + (rowToPartition S.bot).sum + d ^ 2 / 4
  omega

/-- Crucial hole-counting identity: for a strictly increasing list `A`, the `i`-th entry minus `i`
equals the number of non-members of `A` strictly below `A[i]`. -/
private lemma mem_of_mem_takeWhile_aux {p : Nat → Bool} {L : List Nat} {x : Nat}
    (hx : x ∈ L.takeWhile p) : x ∈ L ∧ p x = true := by
  induction L with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx with hpb
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨List.mem_cons_self .., hpb⟩
      · exact ⟨List.mem_cons_of_mem b (ih hmem).1, (ih hmem).2⟩
    · cases hx

private lemma zipIdx_sub_eq_count_holes {A : List Nat} (hA : A.Pairwise (· < ·)) :
    (A.zipIdx.map fun p => p.1 - p.2) =
    A.map (fun x => (List.range x).countP (fun u => !(u ∈ A))) := by
  have haux : ∀ (L : List Nat) (k : Nat), L.Pairwise (· < ·) →
      (∀ x ∈ L, (List.range x).countP (fun u => u ∈ A) =
        (L.takeWhile (· < x)).length + k) →
      (L.zipIdx k).map (fun p => p.1 - p.2) =
      L.map (fun x => (List.range x).countP (fun u => !(u ∈ A))) := by
    intro L
    induction L with
    | nil => intro k _ _; simp
    | cons a as ih =>
      intro k hL hcnt
      have ⟨ha, has⟩ := List.pairwise_cons.mp hL
      simp only [List.zipIdx_cons, List.map_cons]
      congr 1
      · have h1 := hcnt a (List.mem_cons_self ..)
        have htw : (a :: as).takeWhile (· < a) = [] := by simp
        rw [htw, List.length_nil, Nat.zero_add] at h1
        have htot : (List.range a).countP (fun u => u ∈ A) +
            (List.range a).countP (fun u => !(u ∈ A)) = a := by
          have := filter_length_add_not (List.range a) (fun u => decide (u ∈ A))
          simpa [List.countP_eq_length_filter, List.length_range] using this
        omega
      · apply ih (k + 1) has
        intro x hx
        have h1 := hcnt x (List.mem_cons_of_mem a hx)
        have hax : a < x := ha x hx
        have htw : (a :: as).takeWhile (· < x) = a :: as.takeWhile (· < x) := by
          simp [hax]
        rw [htw, List.length_cons] at h1
        omega
  apply haux A 0 hA
  intro x hx
  rw [Nat.add_zero]
  have hfilt : (List.range x).filter (· ∈ A) = A.takeWhile (· < x) := by
    have htw_strict : (A.takeWhile (· < x)).Pairwise (· < ·) := by
      have : ∀ L : List Nat, L.Pairwise (· < ·) → (L.takeWhile (· < x)).Pairwise (· < ·) := by
        intro L hL; induction L with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.takeWhile_cons]
          split_ifs with hbx
          · rw [List.pairwise_cons] at hL ⊢
            exact ⟨fun y hy => hL.1 y (mem_of_mem_takeWhile_aux hy).1, ihb hL.2⟩
          · simp
      exact this A hA
    apply strict_eq_of_mem_iff ((range_strict x).filter _) htw_strict
    intro u
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro ⟨hux, huA⟩
      have hgen : ∀ L : List Nat, L.Pairwise (· < ·) → u ∈ L → u < x → u ∈ L.takeWhile (· < x) := by
        intro L hL huL hux'
        induction L with
        | nil => cases huL
        | cons b bs ihb =>
          have ⟨hblt, hbs⟩ := List.pairwise_cons.mp hL
          simp only [List.takeWhile_cons]
          rcases List.mem_cons.mp huL with rfl | hubs
          · simp [hux']
          · have hbx : b < x := Nat.lt_trans (hblt u hubs) hux'
            simp [hbx, ihb hbs hubs]
      exact hgen A hA huA hux
    · intro hutw
      have huA : u ∈ A := (mem_of_mem_takeWhile_aux hutw).1
      have hux : u < x := by
        have hgen : ∀ L : List Nat, u ∈ L.takeWhile (· < x) → u < x := by
          intro L huL; induction L with
          | nil => cases huL
          | cons b bs ihb =>
            simp only [List.takeWhile_cons] at huL
            split_ifs at huL with hbx
            · rcases List.mem_cons.mp huL with rfl | hmem
              · exact of_decide_eq_true hbx
              · exact ihb hmem
            · cases huL
        exact hgen A hutw
      exact ⟨hux, huA⟩
  rw [List.countP_eq_length_filter, hfilt]

private lemma rowToPartition_compRevRow {M : Nat} {A : List Nat}
    (hA : A.Pairwise (· < ·)) (hM : ∀ x ∈ A, x ≤ M) :
    rowToPartition (compRevRow M A) = conjPartition (rowToPartition A) := by
  have hcr_strict : (compRevRow M A).Pairwise (· < ·) := compRevRow_strict M A
  -- Step 1: express rowToPartition (compRevRow M A) via holes of A in {0..M}
  let H := (List.range (M + 1)).filter fun u => !(u ∈ A)
  have hLHS : rowToPartition (compRevRow M A) =
      (H.map fun u => A.countP (· > u)).filter (· > 0) := by
    unfold rowToPartition
    rw [zipIdx_sub_eq_count_holes hcr_strict]
    have hcr_outer : (compRevRow M A).map
        (fun y => (List.range y).countP (fun v => !(v ∈ compRevRow M A))) =
        ((H.map fun u => M - u).reverse).map
        (fun y => (List.range y).countP (fun v => !(v ∈ compRevRow M A))) :=
      congrArg (List.map _) (compRevRow_eq_reverse_map M A)
    rw [hcr_outer, List.map_reverse, List.filter_reverse, List.reverse_reverse, List.map_map]
    have hmap : H.map ((fun y => (List.range y).countP (fun v => !(v ∈ compRevRow M A))) ∘
        fun u => M - u) = H.map (fun u => A.countP (· > u)) := by
      apply List.map_congr_left
      intro u hu
      have huM : u ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hu).1)
      simp only [Function.comp_def]
      -- Count v < M - u with v ∉ compRevRow M A = count w ∈ A with w > u
      have h1 : (List.range (M - u)).countP (fun v => !(v ∈ compRevRow M A)) =
          (List.range (M - u)).countP (fun v => decide (M - v ∈ A)) := by
        apply List.countP_congr
        intro v hv
        have hvlt : v < M - u := List.mem_range.mp hv
        have hvM : v ≤ M := by omega
        by_cases hmem : M - v ∈ A
        · have : v ∉ compRevRow M A := by rw [mem_compRevRow]; intro ⟨_, hn⟩; exact hn hmem
          simp [hmem, this]
        · have : v ∈ compRevRow M A := mem_compRevRow.mpr ⟨hvM, hmem⟩
          simp [hmem, this]
      rw [h1]
      -- Now map v ↦ M - v bijects List.range (M - u) with {u+1, ..., M}
      have h2 : A.countP (· > u) =
          (List.range (M + 1)).countP (fun w => decide (w ∈ A) && decide (u < w)) := by
        conv_lhs => rw [← range_filter_mem_eq hA hM]
        rw [List.countP_filter]
        congr 1; funext w
        cases decide (w ∈ A) <;> cases decide (u < w) <;> rfl
      rw [h2]
      have hrange : List.range (M + 1) =
          List.range (u + 1) ++ (List.range (M - u)).map (fun z => u + 1 + z) := by
        have : M + 1 = (u + 1) + (M - u) := by omega
        conv_lhs => rw [this, List.range_add]
      rw [hrange, List.countP_append, List.countP_map]
      have h0 : (List.range (u + 1)).countP (fun w => decide (w ∈ A) && decide (u < w)) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := List.mem_range.mp hw
        have : ¬ (u < w) := by omega
        simp [this]
      rw [h0, Nat.zero_add]
      rw [← countP_range_sub (M - u) (fun z => decide (M - z ∈ A))]
      apply List.countP_congr
      intro z hz
      have hzlt : z < M - u := List.mem_range.mp hz
      have hsub : M - (M - u - 1 - z) = u + 1 + z := by omega
      have hlt : u < u + 1 + z := by omega
      simp [hsub, hlt]
    rw [hmap]
  -- Step 2: compute head of rowToPartition A and conjPartition (rowToPartition A)
  have hH_strict : H.Pairwise (· < ·) := (range_strict (M + 1)).filter _
  -- For any x ∈ A, the number of holes < x is H.countP (· < x)
  have hholes_eq : ∀ x ∈ A, (List.range x).countP (fun u => !(u ∈ A)) = H.countP (· < x) := by
    intro x hx
    have hxM : x ≤ M := hM x hx
    have hfilt : (List.range x).filter (fun u => !(u ∈ A)) = H.filter (· < x) := by
      apply strict_eq_of_mem_iff ((range_strict x).filter _) (hH_strict.filter _)
      intro u
      simp only [H, List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, hfilt]
  -- Express (rowToPartition A).countP (· > j) in terms of H[j]!
  have hcount_gt : ∀ j : Nat,
      (rowToPartition A).countP (· > j) =
      if hj : j < H.length then A.countP (· > H[j]) else 0 := by
    intro j
    unfold rowToPartition
    rw [zipIdx_sub_eq_count_holes hA, List.countP_reverse, List.countP_filter, List.countP_map]
    have hstep : A.countP (fun x => decide ((List.range x).countP (fun u => !(u ∈ A)) > j) &&
        decide ((List.range x).countP (fun u => !(u ∈ A)) > 0)) =
        A.countP (fun x => decide (H.countP (· < x) > j)) := by
      apply List.countP_congr
      intro x hx
      rw [hholes_eq x hx]
      by_cases h : H.countP (· < x) > j
      · have : H.countP (· < x) > 0 := by omega
        simp [h, this]
      · simp [h]
    have hcomp : ((fun a => decide (a > j) && decide (a > 0)) ∘
        fun x => (List.range x).countP (fun u => !(u ∈ A))) =
        fun x => decide ((List.range x).countP (fun u => !(u ∈ A)) > j) &&
          decide ((List.range x).countP (fun u => !(u ∈ A)) > 0) := rfl
    rw [hcomp, hstep]
    split_ifs with hj
    · apply List.countP_congr
      intro x _
      -- Key lemma for strictly increasing H: H.countP (· < x) > j ↔ H[j] < x!
      have hiff : H.countP (· < x) > j ↔ H[j] < x := by
        have hgen : ∀ (L : List Nat) (idx : Nat) (hidx : idx < L.length),
            L.Pairwise (· < ·) → (L.countP (· < x) > idx ↔ L[idx] < x) := by
          intro L
          induction L with
          | nil => intro idx hidx; cases hidx
          | cons b bs ihb =>
            intro idx hidx hL
            have ⟨hblt, hbs⟩ := List.pairwise_cons.mp hL
            cases idx with
            | zero =>
              simp only [List.countP_cons, List.getElem_cons_zero]
              by_cases hbx : b < x
              · simp [hbx]
              · have h0 : bs.countP (· < x) = 0 := by
                  rw [List.countP_eq_zero]
                  intro z hz
                  have := hblt z hz
                  have : ¬ (z < x) := by omega
                  simp [this]
                simp [hbx, h0]
            | succ idx' =>
              simp only [List.countP_cons, List.getElem_cons_succ]
              have hidx' : idx' < bs.length := Nat.lt_of_succ_lt_succ hidx
              by_cases hbx : b < x
              · have := ihb idx' hidx' hbs
                simp [hbx, gt_iff_lt] at this ⊢
                omega
              · have h0 : bs.countP (· < x) = 0 := by
                  rw [List.countP_eq_zero]
                  intro z hz
                  have := hblt z hz
                  have : ¬ (z < x) := by omega
                  simp [this]
                have hnot : ¬ (bs[idx'] < x) := by
                  have := hblt bs[idx'] (List.getElem_mem hidx')
                  omega
                simp [hbx, h0, hnot]
        exact hgen H j hj hH_strict
      by_cases h : H[j] < x
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    · rw [List.countP_eq_zero]
      intro x _
      have hle : H.countP (· < x) ≤ H.length := List.countP_le_length
      have : ¬ (H.countP (· < x) > j) := by omega
      simp [this]
  -- Step 3: show (H.map (fun u => A.countP (· > u))).filter (· > 0) = conjPartition (rowToPartition A)
  -- Notice that u ↦ A.countP (· > u) is weakly decreasing on H!
  have hdec : ∀ i j : Nat, (hi : i < H.length) → (hj : j < H.length) → i ≤ j →
      A.countP (· > H[j]) ≤ A.countP (· > H[i]) := by
    intro i j hi hj hij
    have hHle : H[i] ≤ H[j] := by
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hH_strict i j hi hj hlt)
    have hmono : ∀ L : List Nat, L.countP (· > H[j]) ≤ L.countP (· > H[i]) := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.countP_cons, gt_iff_lt] at ih ⊢
        by_cases h1 : H[j] < a
        · have h2 : H[i] < a := by omega
          simp [h1, h2]; omega
        · simp [h1]; by_cases h2 : H[i] < a <;> simp [h2] <;> omega
    exact hmono A
  -- Let m be the first element of rowToPartition A (or 0 if empty)
  have hpart_dec : (rowToPartition A).Pairwise (· ≥ ·) := by
    unfold rowToPartition
    rw [List.pairwise_reverse]
    exact ((zipIdx_sub_le_of_strict hA 0 (fun _ _ => Nat.zero_le _)).filter _)
  have hpart_pos : ∀ x ∈ rowToPartition A, 0 < x := by
    intro x hx
    unfold rowToPartition at hx
    rw [List.mem_reverse, List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  rw [hLHS]
  cases hlam : rowToPartition A with
  | nil =>
    simp only [conjPartition]
    -- Every u ∈ H has A.countP (· > u) = 0, because otherwise rowToPartition A would be nonempty
    rw [List.filter_eq_nil_iff]
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, huH, rfl⟩
    rcases List.getElem_of_mem huH with ⟨j, hj, rfl⟩
    have hcj := hcount_gt j
    rw [hlam, List.countP_nil, dif_pos hj] at hcj
    simp [← hcj]
  | cons m ms =>
    simp only [conjPartition]
    -- Show m ≤ H.length and for j < H.length: A.countP (· > H[j]) > 0 ↔ j < m!
    have hgt_iff : ∀ j : Nat, (rowToPartition A).countP (· > j) > 0 ↔ j < m := by
      intro j
      rw [hlam]
      have hm_ge : ∀ x ∈ ms, x ≤ m := (List.pairwise_cons.mp (hlam ▸ hpart_dec)).1
      constructor
      · intro hpos
        by_contra hge
        have h0 : (m :: ms).countP (· > j) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          rcases List.mem_cons.mp hx with hxm | hxms
          · subst hxm
            have : ¬ (x > j) := by omega
            simp [this]
          · have := hm_ge x hxms
            have : ¬ (x > j) := by omega
            simp [this]
        omega
      · intro hjm
        simp [hjm]
    have hm_le_H : m ≤ H.length := by
      by_contra hgt
      have hpos : (rowToPartition A).countP (· > H.length) > 0 := (hgt_iff H.length).mpr (by omega)
      have hc := hcount_gt H.length
      rw [dif_neg (Nat.lt_irrefl _)] at hc
      omega
    -- Express H.map (fun u => A.countP (· > u)) via List.range H.length
    have hmapH : H.map (fun u => A.countP (· > u)) =
        (List.range H.length).map (fun j => if hj : j < H.length then A.countP (· > H[j]) else 0) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        have hjH : j < H.length := by simpa using hj1
        simp [hjH]
    rw [hmapH]
    have hsplit_range : List.range H.length =
        List.range m ++ (List.range (H.length - m)).map (fun z => m + z) := by
      have : H.length = m + (H.length - m) := by omega
      conv_lhs => rw [this, List.range_add]
    rw [hsplit_range, List.map_append, List.filter_append]
    have hleft : ((List.range m).map (fun j => if hj : j < H.length then A.countP (· > H[j]) else 0)).filter (· > 0) =
        (List.range m).map (fun j => (m :: ms).countP (· > j)) := by
      have hall : ∀ y ∈ (List.range m).map (fun j => if hj : j < H.length then A.countP (· > H[j]) else 0),
          decide (y > 0) = true := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
        have hjm : j < m := List.mem_range.mp hj
        have hpos := (hgt_iff j).mpr hjm
        rw [hcount_gt j] at hpos
        exact decide_eq_true hpos
      rw [List.filter_eq_self.mpr hall]
      apply List.map_congr_left
      intro j hj
      have := hcount_gt j
      rw [hlam] at this
      exact this.symm
    have hright : (((List.range (H.length - m)).map (fun z => m + z)).map
        (fun j => if hj : j < H.length then A.countP (· > H[j]) else 0)).filter (· > 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
      rcases List.mem_map.mp hj with ⟨z, _, rfl⟩
      have h0 : ¬ ((rowToPartition A).countP (· > m + z) > 0) :=
        mt (hgt_iff (m + z)).mp (by omega)
      rw [hcount_gt (m + z)] at h0
      simp [h0]
    rw [hleft, hright, List.append_nil]

private lemma dualSymbol_rowToPartition_top {S : LusztigSymbol} (hS : IsValidSymbol S) :
    rowToPartition (dualSymbol S).top = conjPartition (rowToPartition S.bot) :=
  rowToPartition_compRevRow hS.2 (symbolMax_le_iff.mp (Nat.le_refl _)).2

private lemma dualSymbol_rowToPartition_bot {S : LusztigSymbol} (hS : IsValidSymbol S) :
    rowToPartition (dualSymbol S).bot = conjPartition (rowToPartition S.top) :=
  rowToPartition_compRevRow hS.1 (symbolMax_le_iff.mp (Nat.le_refl _)).1

private lemma conjPartition_invol {A : List Nat} (hA : A.Pairwise (· < ·)) :
    conjPartition (conjPartition (rowToPartition A)) = rowToPartition A := by
  let M := A.foldl max 0
  have hM : ∀ x ∈ A, x ≤ M := fun x hx => mem_le_foldl_max A 0 hx
  have h1 := rowToPartition_compRevRow hA hM
  have h2 := rowToPartition_compRevRow (compRevRow_strict M A) (fun y hy => (mem_compRevRow.mp hy).1)
  rw [compRevRow_compRevRow hA hM, h1] at h2
  exact h2.symm

/-! ## Section 6: Classification by Signed Defect & Bi-Partition -/

private lemma eq_of_strict_length_rowToPartition {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hlen : A.length = B.length) (hpart : rowToPartition A = rowToPartition B) :
    A = B := by
  have hfilt_eq : (A.zipIdx.map fun p => p.1 - p.2).filter (· > 0) =
      (B.zipIdx.map fun p => p.1 - p.2).filter (· > 0) := by
    unfold rowToPartition at hpart
    have := congrArg List.reverse hpart
    simpa using this
  have hweak_eq : ∀ (L1 L2 : List Nat), L1.Pairwise (· ≤ ·) → L2.Pairwise (· ≤ ·) →
      L1.length = L2.length → L1.filter (· > 0) = L2.filter (· > 0) → L1 = L2 := by
    intro L1 L2 h1 h2 hl hf
    have hdecomp : ∀ (L : List Nat), L.Pairwise (· ≤ ·) →
        L = List.replicate (L.length - (L.filter (· > 0)).length) 0 ++ L.filter (· > 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have ⟨ha, has⟩ := List.pairwise_cons.mp hL
        cases a with
        | zero =>
          simp only [List.filter_cons, show ¬ (0 > 0) from Nat.lt_irrefl 0, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hle : (as.filter (· > 0)).length ≤ as.length := List.length_filter_le _ _
          have hsub : as.length + 1 - (as.filter (· > 0)).length =
              (as.length - (as.filter (· > 0)).length) + 1 := by omega
          rw [hsub, List.replicate_succ, List.cons_append]
          congr 1
          exact ih has
        | succ a' =>
          have hall : ∀ y ∈ (a' + 1) :: as, decide (y > 0) = true := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hyas
            · simp
            · have := ha y hyas
              exact decide_eq_true (by omega)
          rw [List.filter_eq_self.mpr hall, Nat.sub_self, List.replicate_zero, List.nil_append]
    rw [hdecomp L1 h1, hdecomp L2 h2, hl, hf]
  have hdiff_eq : (A.zipIdx.map fun p => p.1 - p.2) = (B.zipIdx.map fun p => p.1 - p.2) :=
    hweak_eq _ _ (zipIdx_sub_le_of_strict hA 0 (fun _ _ => Nat.zero_le _))
      (zipIdx_sub_le_of_strict hB 0 (fun _ _ => Nat.zero_le _))
      (by simp [hlen]) hfilt_eq
  have hge_idx : ∀ (L : List Nat) (k : Nat), L.Pairwise (· < ·) → (∀ x ∈ L, k ≤ x) →
      ∀ (i : Nat) (hi : i < L.length), k + i ≤ L[i] := by
    intro L
    induction L with
    | nil => intro k _ _ i hi; cases hi
    | cons a as ih =>
      intro k hL hk i hi
      have ⟨ha, has⟩ := List.pairwise_cons.mp hL
      have hak : k ≤ a := hk a (List.mem_cons_self ..)
      cases i with
      | zero => simpa using hak
      | succ i' =>
        simp only [List.getElem_cons_succ]
        have := ih (k + 1) has (fun x hx => Nat.le_trans (Nat.succ_le_succ hak) (ha x hx)) i'
          (Nat.lt_of_succ_lt_succ hi)
        omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 := congrArg (fun L => L[i]?) hdiff_eq
  simp only [List.getElem?_map, List.getElem?_zipIdx, hi1, hi2, Option.map_some,
    List.getElem?_eq_getElem, Option.some.injEq, Nat.zero_add] at h1
  have hAi : i ≤ A[i] := by simpa using hge_idx A 0 hA (fun _ _ => Nat.zero_le _) i hi1
  have hBi : i ≤ B[i] := by simpa using hge_idx B 0 hB (fun _ _ => Nat.zero_le _) i hi2
  omega

private lemma shiftEquiv_iff_defect_bipartition {S T : LusztigSymbol}
    (hS : IsValidSymbol S) (hT : IsValidSymbol T) :
    ShiftEquiv S T ↔
      signedDefect S = signedDefect T ∧
      rowToPartition S.top = rowToPartition T.top ∧
      rowToPartition S.bot = rowToPartition T.bot := by
  constructor
  · intro ⟨k1, k2, heq⟩
    have hd : signedDefect S = signedDefect T := by
      rw [← shiftIter_signedDefect k1 S, heq, shiftIter_signedDefect k2 T]
    have ht : rowToPartition S.top = rowToPartition T.top := by
      rw [← rowToPartition_shiftIter_top k1 S, heq, rowToPartition_shiftIter_top k2 T]
    have hb : rowToPartition S.bot = rowToPartition T.bot := by
      rw [← rowToPartition_shiftIter_bot k1 S, heq, rowToPartition_shiftIter_bot k2 T]
    exact ⟨hd, ht, hb⟩
  · intro ⟨hd, ht, hb⟩
    refine ⟨T.top.length, S.top.length, ?_⟩
    have hS' := shiftIter_valid T.top.length hS
    have hT' := shiftIter_valid S.top.length hT
    have htop_len : (shiftIter T.top.length S).top.length = (shiftIter S.top.length T).top.length := by
      rw [shiftIter_top_length, shiftIter_top_length, Nat.add_comm]
    have hbot_len : (shiftIter T.top.length S).bot.length = (shiftIter S.top.length T).bot.length := by
      rw [shiftIter_bot_length, shiftIter_bot_length]
      simp only [signedDefect] at hd
      omega
    have htop_eq : (shiftIter T.top.length S).top = (shiftIter S.top.length T).top :=
      eq_of_strict_length_rowToPartition hS'.1 hT'.1 htop_len
        (by rw [rowToPartition_shiftIter_top, rowToPartition_shiftIter_top, ht])
    have hbot_eq : (shiftIter T.top.length S).bot = (shiftIter S.top.length T).bot :=
      eq_of_strict_length_rowToPartition hS'.2 hT'.2 hbot_len
        (by rw [rowToPartition_shiftIter_bot, rowToPartition_shiftIter_bot, hb])
    cases h1 : shiftIter T.top.length S
    cases h2 : shiftIter S.top.length T
    simp only [h1, h2] at htop_eq hbot_eq
    congr

/-! ## Section 7: Ordered and Unordered Self-Dual Characterizations -/

private lemma conjPartition_length_eq_head {lam : List Nat} :
    (conjPartition lam).length = match lam with | [] => 0 | m :: _ => m := by
  cases lam with
  | nil => simp [conjPartition]
  | cons m ms => simp [conjPartition]

private lemma rowToPartition_head_le_of_strict {A : List Nat} (_hA : A.Pairwise (· < ·))
    (B : Nat) (hB : ∀ x ∈ rowToPartition A, x ≤ B) :
    ∀ x ∈ A, x < A.length + B := by
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hmem : A[i] - i ∈ (A.zipIdx.map fun p => p.1 - p.2) := by
    refine List.mem_map.mpr ⟨(A[i], i), ?_, rfl⟩
    have hget : (A.zipIdx)[i]? = some (A[i], i) := by
      simp [hi]
    exact List.mem_of_getElem? hget
  by_cases hpos : 0 < A[i] - i
  · have hmem' : A[i] - i ∈ rowToPartition A := by
      unfold rowToPartition
      rw [List.mem_reverse, List.mem_filter]
      exact ⟨hmem, decide_eq_true hpos⟩
    have hle := hB (A[i] - i) hmem'
    omega
  · omega

private lemma mem_rowToPartition_le_conj_len {A : List Nat} (hA : A.Pairwise (· < ·))
    {x : Nat} (hx : x ∈ rowToPartition A) :
    x ≤ (conjPartition (rowToPartition A)).length := by
  have hdec : (rowToPartition A).Pairwise (· ≥ ·) := by
    unfold rowToPartition
    rw [List.pairwise_reverse]
    exact ((zipIdx_sub_le_of_strict hA 0 (fun _ _ => Nat.zero_le _)).filter _)
  cases hlam : rowToPartition A with
  | nil => rw [hlam] at hx; cases hx
  | cons m ms =>
    rw [hlam] at hx hdec
    rw [conjPartition_length_eq_head]
    rcases List.mem_cons.mp hx with hxm | hxms
    · subst hxm; exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hdec).1 x hxms

private lemma rowToPartition_length_le (A : List Nat) : (rowToPartition A).length ≤ A.length := by
  unfold rowToPartition
  rw [List.length_reverse]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

private lemma selfDual_ordered_iff_bipartition {S : LusztigSymbol} (hS : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔ rowToPartition S.bot = conjPartition (rowToPartition S.top) := by
  rw [shiftEquiv_iff_defect_bipartition (dualSymbol_valid S) hS,
      dualSymbol_signedDefect hS, dualSymbol_rowToPartition_top hS, dualSymbol_rowToPartition_bot hS]
  constructor
  · intro ⟨_, _, hbot⟩; exact hbot.symm
  · intro hbot
    refine ⟨rfl, ?_, hbot.symm⟩
    rw [hbot, conjPartition_invol hS.1]

private lemma selfDual_ordered_iff_direct {S : LusztigSymbol} (hS : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔
      (∀ x ∈ S.top, x < S.top.length + S.bot.length) ∧
      (∀ y ∈ S.bot, y < S.top.length + S.bot.length) ∧
      ∀ x : Nat, x < S.top.length + S.bot.length →
        (x ∈ S.bot ↔ S.top.length + S.bot.length - 1 - x ∉ S.top) := by
  rw [selfDual_ordered_iff_bipartition hS]
  constructor
  · intro hbot
    have htop_lt : ∀ x ∈ S.top, x < S.top.length + S.bot.length := by
      apply rowToPartition_head_le_of_strict hS.1 S.bot.length
      intro z hz
      calc z ≤ (conjPartition (rowToPartition S.top)).length := mem_rowToPartition_le_conj_len hS.1 hz
        _ = (rowToPartition S.bot).length := by rw [hbot]
        _ ≤ S.bot.length := rowToPartition_length_le S.bot
    have hbot_lt : ∀ y ∈ S.bot, y < S.top.length + S.bot.length := by
      have htop' : rowToPartition S.top = conjPartition (rowToPartition S.bot) := by
        rw [hbot, conjPartition_invol hS.1]
      intro y hy
      have := rowToPartition_head_le_of_strict hS.2 S.top.length (fun z hz =>
        calc z ≤ (conjPartition (rowToPartition S.bot)).length := mem_rowToPartition_le_conj_len hS.2 hz
          _ = (rowToPartition S.top).length := by rw [htop']
          _ ≤ S.top.length := rowToPartition_length_le S.top) y hy
      omega
    refine ⟨htop_lt, hbot_lt, ?_⟩
    cases hL : S.top.length + S.bot.length with
    | zero => intro x hx; omega
    | succ M =>
      have htop_le : ∀ x ∈ S.top, x ≤ M := fun x hx => by have := htop_lt x hx; omega
      have hcr_len : (compRevRow M S.top).length = S.bot.length := by
        have := compRevRow_length hS.1 htop_le
        omega
      have hcr_part : rowToPartition (compRevRow M S.top) = rowToPartition S.bot := by
        rw [rowToPartition_compRevRow hS.1 htop_le, hbot]
      have hcr_eq : compRevRow M S.top = S.bot :=
        eq_of_strict_length_rowToPartition (compRevRow_strict M S.top) hS.2 hcr_len hcr_part
      intro x hx
      rw [← hcr_eq, mem_compRevRow]
      have hle : x ≤ M := by omega
      simp [hle]
  · intro ⟨htop_lt, hbot_lt, hsym⟩
    cases hL : S.top.length + S.bot.length with
    | zero =>
      have ht0 : S.top = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : S.bot = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [ht0, hb0, rowToPartition, conjPartition]
    | succ M =>
      have htop_le : ∀ x ∈ S.top, x ≤ M := fun x hx => by have := htop_lt x hx; omega
      have hcr_eq : compRevRow M S.top = S.bot := by
        apply strict_eq_of_mem_iff (compRevRow_strict M S.top) hS.2
        intro x
        rw [mem_compRevRow]
        constructor
        · intro ⟨hle, hnot⟩
          exact (hsym x (by omega)).mpr (by rw [hL, Nat.add_sub_cancel]; exact hnot)
        · intro hx
          have hlt := hbot_lt x hx
          refine ⟨by omega, ?_⟩
          have := (hsym x (by omega)).mp hx
          rwa [hL, Nat.add_sub_cancel] at this
      rw [← hcr_eq, rowToPartition_compRevRow hS.1 htop_le]

private lemma selfDual_ordered_rank_even {S : LusztigSymbol} (hS : IsValidSymbol S)
    (hself : ShiftEquiv (dualSymbol S) S) :
    rank S - defect S ^ 2 / 4 = 2 * (rowToPartition S.top).sum := by
  have hbot := (selfDual_ordered_iff_bipartition hS).mp hself
  have hrank := rank_eq_bipartition_sum hS
  -- Also need (conjPartition (rowToPartition S.top)).sum = (rowToPartition S.top).sum!
  have hsum_conj : (conjPartition (rowToPartition S.top)).sum = (rowToPartition S.top).sum := by
    have hrank_d := rank_eq_bipartition_sum (dualSymbol_valid S)
    rw [dualSymbol_rank hS, dualSymbol_defect hS, dualSymbol_rowToPartition_top hS,
        dualSymbol_rowToPartition_bot hS] at hrank_d
    -- Wait: we know (rowToPartition S.top).sum + (rowToPartition S.bot).sum =
    -- (conjPartition (rowToPartition S.bot)).sum + (conjPartition (rowToPartition S.top)).sum,
    -- which for general S doesn't separate the two; apply it to ⟨S.top, []⟩!
    let S0 : LusztigSymbol := ⟨S.top, []⟩
    have hS0 : IsValidSymbol S0 := ⟨hS.1, List.Pairwise.nil⟩
    have hr0 := rank_eq_bipartition_sum hS0
    have hr0d := rank_eq_bipartition_sum (dualSymbol_valid S0)
    rw [dualSymbol_rank hS0, dualSymbol_defect hS0, dualSymbol_rowToPartition_top hS0,
        dualSymbol_rowToPartition_bot hS0] at hr0d
    have hnil : rowToPartition ([] : List Nat) = [] := rfl
    have hcnil : conjPartition [] = [] := rfl
    simp only [S0, hnil, hcnil, List.sum_nil, Nat.add_zero, Nat.zero_add] at hr0 hr0d
    omega
  rw [hrank, hbot, hsum_conj]
  omega

private lemma selfDual_unordered_iff {S : LusztigSymbol} (hS : IsValidSymbol S) :
    UnorderedShiftEquiv (dualSymbol S) S ↔
      rowToPartition S.bot = conjPartition (rowToPartition S.top) ∨
      (S.top.length = S.bot.length ∧
        conjPartition (rowToPartition S.top) = rowToPartition S.top ∧
        conjPartition (rowToPartition S.bot) = rowToPartition S.bot) := by
  unfold UnorderedShiftEquiv
  rw [selfDual_ordered_iff_bipartition hS]
  have hswap_valid : IsValidSymbol (swapRows S) := ⟨hS.2, hS.1⟩
  rw [shiftEquiv_iff_defect_bipartition (dualSymbol_valid S) hswap_valid,
      dualSymbol_signedDefect hS, dualSymbol_rowToPartition_top hS, dualSymbol_rowToPartition_bot hS]
  simp only [swapRows, signedDefect]
  constructor
  · rintro (h1 | ⟨hd, ht, hb⟩)
    · left; exact h1
    · right
      exact ⟨by omega, hb, ht⟩
  · rintro (h1 | ⟨hlen, ht, hb⟩)
    · left; exact h1
    · right
      exact ⟨by omega, hb, ht⟩

/-! ## Section 8: Canonical Families (Trivial/Steinberg and Cuspidal) -/

private lemma range_map_succ_strict (n : Nat) :
    ((List.range n).map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (range_strict n).imp (fun h => Nat.succ_lt_succ h)

private lemma trivial_steinberg_family (n : Nat) (hn : 1 ≤ n) :
    let triv : LusztigSymbol := ⟨[n], []⟩
    let stein : LusztigSymbol := ⟨List.range (n + 1), (List.range n).map (· + 1)⟩
    IsValidSymbol triv ∧ IsValidSymbol stein ∧
    dualSymbol triv = stein ∧
    rank triv = n ∧ defect triv = 1 ∧
    rank stein = n ∧ defect stein = 1 := by
  intro triv stein
  have htv : IsValidSymbol triv := ⟨by simp [triv], List.Pairwise.nil⟩
  have hsv : IsValidSymbol stein := ⟨range_strict (n + 1), range_map_succ_strict n⟩
  have hmax : symbolMax triv = n := by
    simp [triv, symbolMax]
  have hdual : dualSymbol triv = stein := by
    simp only [dualSymbol, dualSymbolAt, hmax, triv, stein]
    congr 1
    · unfold compRevRow
      simp
    · apply strict_eq_of_mem_iff (compRevRow_strict n [n]) (range_map_succ_strict n)
      intro y
      rw [mem_compRevRow]
      simp only [List.mem_singleton, List.mem_map, List.mem_range]
      constructor
      · intro ⟨hle, hne⟩
        refine ⟨y - 1, ?_, ?_⟩
        · omega
        · omega
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by omega, by omega⟩
  have hrank_t : rank triv = n := by
    simp [rank, triv]
  have hdef_t : defect triv = 1 := by
    simp [defect, triv]
  have hrank_s : rank stein = n := by
    rw [← hdual, dualSymbol_rank htv, hrank_t]
  have hdef_s : defect stein = 1 := by
    rw [← hdual, dualSymbol_defect htv, hdef_t]
  exact ⟨htv, hsv, hdual, hrank_t, hdef_t, hrank_s, hdef_s⟩

private lemma rowToPartition_range (d : Nat) : rowToPartition (List.range d) = [] := by
  unfold rowToPartition
  have hzero : ((List.range d).zipIdx.map fun p => p.1 - p.2).filter (· > 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨a, i⟩, hmem, rfl⟩
    have haux : ∀ (n : Nat) (p : Nat × Nat), p ∈ (List.range n).zipIdx → p.1 = p.2 := by
      intro n
      induction n with
      | zero => intro p hp; cases hp
      | succ n ih =>
        intro p hp
        rw [List.range_succ, List.zipIdx_append, List.mem_append] at hp
        rcases hp with hp1 | hp2
        · exact ih p hp1
        · simp only [List.length_range, List.zipIdx_cons, List.zipIdx_nil,
            List.mem_singleton] at hp2
          simp [hp2]
    have heq : a = i := haux d (a, i) hmem
    simp [heq]
  rw [hzero, List.reverse_nil]

private lemma cuspidal_family (d : Nat) :
    let cusp : LusztigSymbol := ⟨List.range d, []⟩
    IsValidSymbol cusp ∧
    rank cusp = d ^ 2 / 4 ∧
    defect cusp = d ∧
    ShiftEquiv (dualSymbol cusp) cusp := by
  intro cusp
  have hcv : IsValidSymbol cusp := ⟨range_strict d, List.Pairwise.nil⟩
  have hdef : defect cusp = d := by
    simp [defect, cusp]
  have hnil : rowToPartition ([] : List Nat) = [] := rfl
  have hrank : rank cusp = d ^ 2 / 4 := by
    rw [rank_eq_bipartition_sum hcv, hdef]
    simp [cusp, rowToPartition_range, hnil]
  have hself : ShiftEquiv (dualSymbol cusp) cusp := by
    rw [selfDual_ordered_iff_bipartition hcv]
    simp [cusp, rowToPartition_range, hnil, conjPartition]
  exact ⟨hcv, hrank, hdef, hself⟩

/-! ## Section 9: Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_420846.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ M hM
    exact ⟨dualSymbolAt_valid M S, dualSymbolAt_shiftEquiv hM⟩
  · intro S T _ _ hST
    exact dualSymbol_congr hST
  · intro S hS
    exact dualSymbol_invol hS
  · intro S hS
    exact ⟨dualSymbol_signedDefect hS, dualSymbol_defect hS, dualSymbol_rank hS,
           fun d hd => dualSymbol_countHooks hS hd,
           fun d hd => dualSymbol_countCohooks hS hd⟩
  · intro S hS
    exact ⟨dualSymbol_rowToPartition_top hS, dualSymbol_rowToPartition_bot hS,
           rank_eq_bipartition_sum hS⟩
  · intro S T hS hT
    exact shiftEquiv_iff_defect_bipartition hS hT
  · intro S hS
    exact ⟨selfDual_ordered_iff_bipartition hS,
           selfDual_ordered_iff_direct hS,
           selfDual_ordered_rank_even hS⟩
  · intro S hS
    exact selfDual_unordered_iff hS
  · exact trivial_steinberg_family
  · exact cuspidal_family

end OMA.P_mo_420846

theorem OMA.solution : type_of% @OMA.S_mo_420846.main :=
  OMA.P_mo_420846.main_proof
