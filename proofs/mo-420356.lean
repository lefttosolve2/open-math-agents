import OMAStatements.S_mo_420356
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace Mo420356Proof

open OMA.S_mo_420356.RecursiveRunoff

section Clause2

private def ValidTable {n : ℕ} (f : Table n) : Prop :=
  ∀ S : Menu n, S.Nonempty → ∃ i ∈ S, f S = some i

private def ValidState {n : ℕ} (x : State n) : Prop :=
  ValidTable x.1 ∧ ValidTable x.2

private lemma extreme_valid_of_isSome {n : ℕ} {α : Type*} [LinearOrder α]
    (largest : Bool) (score : Scores n α) (S : Menu n)
    (h : (extreme largest score S).isSome = true) :
    ∃ i ∈ S, extreme largest score S = some i := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  refine ⟨i, ?_, hi⟩
  have hp := List.find?_some hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1

private lemma validState_initial_of_uniqueExtrema {n : ℕ} {p : Ranking n → ℝ}
    (hu : UniqueExtrema p) : ValidState (initial (profileScores p)) := by
  constructor
  · intro S hS
    exact extreme_valid_of_isSome true (profileScores p) S (hu S hS).1
  · intro S hS
    exact extreme_valid_of_isSome false (profileScores p) S (hu S hS).2

private lemma finRange_find?_mem {n : ℕ} {S : Menu n} (hS : S.Nonempty) :
    ∃ i ∈ S, (List.finRange n).find? (fun j => decide (j ∈ S)) = some i := by
  obtain ⟨a, ha⟩ := hS
  have hsome : ((List.finRange n).find? (fun j => decide (j ∈ S))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨a, List.mem_finRange a, by simp [ha]⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.find?_some hi
  exact ⟨i, of_decide_eq_true hmem, hi⟩

private lemma survivorAux_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ∀ (k : ℕ) (S : Menu n), S.Nonempty → S.card ≤ k + 1 →
      ∃ i ∈ S, survivorAux f k S = some i
  | 0, S, hS, hcard => by
    have h1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    simp only [survivorAux, h1, ↓reduceIte]
    exact finRange_find?_mem hS
  | k + 1, S, hS, hcard => by
    by_cases h1 : S.card = 1
    · simp only [survivorAux, h1, ↓reduceIte]
      exact finRange_find?_mem hS
    · have h2 : 2 ≤ S.card := by
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      obtain ⟨j, hjS, hfj⟩ := hf S hS
      simp only [survivorAux, h1, ↓reduceIte, hfj, hjS]
      have hcard_erase : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
      have hne : (S.erase j).Nonempty := Finset.card_pos.mp (by omega)
      have hle : (S.erase j).card ≤ k + 1 := by omega
      obtain ⟨i, hi, hres⟩ := survivorAux_valid hf k (S.erase j) hne hle
      exact ⟨i, Finset.mem_of_mem_erase hi, hres⟩

private lemma survivor_valid {n : ℕ} {f : Table n} (hf : ValidTable f) :
    ValidTable (survivor f) := by
  intro S hS
  have hle : S.card ≤ n + 1 := by
    have h1 : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    omega
  exact survivorAux_valid hf n S hS hle

private lemma validState_step {n : ℕ} {x : State n} (hx : ValidState x) :
    ValidState (step x) :=
  ⟨survivor_valid hx.2, survivor_valid hx.1⟩

private lemma validState_evolve {n : ℕ} {x : State n} (hx : ValidState x) :
    ∀ k : ℕ, ValidState (evolve x k)
  | 0 => hx
  | k + 1 => validState_step (validState_evolve hx k)

private lemma evolve_periodic_of_eq {n : ℕ} (x : State n) (a d : ℕ)
    (heq : evolve x (a + d) = evolve x a) :
    ∀ k : ℕ, evolve x (a + k + d) = evolve x (a + k)
  | 0 => by simpa using heq
  | k + 1 => by
    have h1 : a + (k + 1) + d = (a + k + d) + 1 := by omega
    have h2 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, h2, evolve, evolve, evolve_periodic_of_eq x a d heq k]

private lemma clause2 :
    ∃ B : ℕ → ℕ, ∀ (n : ℕ), 0 < n →
      ∀ p : Ranking n → ℝ, Simplex p → UniqueExtrema p →
        (∀ k, (result p k).isSome = true) ∧
        ∃ a d : ℕ, 0 < d ∧ a + d ≤ B n ∧ ∀ k, result p (a + k + d) = result p (a + k) := by
  refine ⟨fun n => Fintype.card (State n), ?_⟩
  intro n hn p _ hu
  set x : State n := initial (profileScores p)
  have hx : ValidState x := validState_initial_of_uniqueExtrema hu
  constructor
  · intro k
    have hne : (Finset.univ : Menu n).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := (validState_evolve hx k).1 Finset.univ hne
    change ((evolve x k).1 Finset.univ).isSome = true
    rw [hi]
    rfl
  · let B := Fintype.card (State n)
    have hlt : Fintype.card (State n) < Fintype.card (Fin (B + 1)) := by
      simp [B]
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun m : Fin (B + 1) => evolve x m.val) hlt
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt_ij | hlt_ji
    · refine ⟨i.val, j.val - i.val, by omega, by dsimp only; have := j.isLt; omega, ?_⟩
      have had : i.val + (j.val - i.val) = j.val := by omega
      have hper := evolve_periodic_of_eq x i.val (j.val - i.val) (by rw [had]; exact heq.symm)
      intro k
      change (evolve x (i.val + k + (j.val - i.val))).1 Finset.univ =
        (evolve x (i.val + k)).1 Finset.univ
      rw [hper k]
    · refine ⟨j.val, i.val - j.val, by omega, by dsimp only; have := i.isLt; omega, ?_⟩
      have had : j.val + (i.val - j.val) = i.val := by omega
      have hper := evolve_periodic_of_eq x j.val (i.val - j.val) (by rw [had]; exact heq)
      intro k
      change (evolve x (j.val + k + (i.val - j.val))).1 Finset.univ =
        (evolve x (j.val + k)).1 Finset.univ
      rw [hper k]

end Clause2

section Clause1

private def bit (m : ℕ) (i : Fin 5) : Bool := (m / 2 ^ i.val) % 2 == 1

private def menuMask (S : Menu 5) : Fin 32 :=
  ⟨(if (0 : Fin 5) ∈ S then 1 else 0) +
   (if (1 : Fin 5) ∈ S then 2 else 0) +
   (if (2 : Fin 5) ∈ S then 4 else 0) +
   (if (3 : Fin 5) ∈ S then 8 else 0) +
   (if (4 : Fin 5) ∈ S then 16 else 0), by
     split_ifs <;> omega⟩

private lemma mem_iff_bit_true (S : Menu 5) (i : Fin 5) :
    i ∈ S ↔ bit (menuMask S).val i = true := by
  have h0 : (if (0 : Fin 5) ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if (1 : Fin 5) ∈ S then 2 else 0) = 0 ∨ (if (1 : Fin 5) ∈ S then 2 else 0) = 2 := by
    split_ifs <;> omega
  have h2 : (if (2 : Fin 5) ∈ S then 4 else 0) = 0 ∨ (if (2 : Fin 5) ∈ S then 4 else 0) = 4 := by
    split_ifs <;> omega
  have h3 : (if (3 : Fin 5) ∈ S then 8 else 0) = 0 ∨ (if (3 : Fin 5) ∈ S then 8 else 0) = 8 := by
    split_ifs <;> omega
  have h4 : (if (4 : Fin 5) ∈ S then 16 else 0) = 0 ∨ (if (4 : Fin 5) ∈ S then 16 else 0) = 16 := by
    split_ifs <;> omega
  fin_cases i
  · by_cases h : (0 : Fin 5) ∈ S <;>
      simp only [Fin.zero_eta, h, bit, menuMask, beq_iff_eq, pow_zero, Nat.div_one,
        ↓reduceIte, true_iff, false_iff] <;>
      omega
  · by_cases h : (1 : Fin 5) ∈ S <;>
      simp only [Fin.mk_one, h, bit, menuMask, beq_iff_eq, pow_one,
        ↓reduceIte, true_iff, false_iff] <;>
      omega
  · by_cases h : (2 : Fin 5) ∈ S <;>
      simp only [Fin.reduceFinMk, h, bit, menuMask, beq_iff_eq,
        ↓reduceIte, true_iff, false_iff] <;>
      omega
  · by_cases h : (3 : Fin 5) ∈ S <;>
      simp only [Fin.reduceFinMk, h, bit, menuMask, beq_iff_eq,
        ↓reduceIte, true_iff, false_iff] <;>
      omega
  · by_cases h : (4 : Fin 5) ∈ S <;>
      simp only [Fin.reduceFinMk, h, bit, menuMask, beq_iff_eq,
        ↓reduceIte, true_iff, false_iff] <;>
      omega

private lemma mem_iff_bit (S : Menu 5) (i : Fin 5) :
    decide (i ∈ S) = bit (menuMask S).val i := by
  by_cases h : i ∈ S
  · simp [h, (mem_iff_bit_true S i).mp h]
  · have hnb : bit (menuMask S).val i = false := by
      cases hb : bit (menuMask S).val i
      · rfl
      · exact absurd ((mem_iff_bit_true S i).mpr hb) h
    simp [h, hnb]

private lemma menuMask_univ : menuMask (Finset.univ : Menu 5) = ⟨31, by decide⟩ := by
  apply Fin.ext
  simp [menuMask]

private lemma menuMask_ne_zero_of_nonempty {S : Menu 5} (hS : S.Nonempty) :
    (menuMask S).val ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h0
  have hb := (mem_iff_bit_true S i).mp hi
  rw [h0] at hb
  have hzero : ∀ j : Fin 5, bit 0 j = false := by decide
  rw [hzero i] at hb
  exact Bool.false_ne_true hb

private def maskCard (m : ℕ) : ℕ :=
  (if bit m 0 then 1 else 0) +
  (if bit m 1 then 1 else 0) +
  (if bit m 2 then 1 else 0) +
  (if bit m 3 then 1 else 0) +
  (if bit m 4 then 1 else 0)

private lemma card_eq_maskCard (S : Menu 5) : S.card = maskCard (menuMask S).val := by
  have h1 : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext i
    simp
  rw [h1, Fin.sum_univ_five, maskCard]
  simp only [mem_iff_bit_true]

private def maskErase (m : Fin 32) (i : Fin 5) : Fin 32 :=
  ⟨if bit m.val i then m.val - 2 ^ i.val else m.val, by
    split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le _ _) m.isLt
    · exact m.isLt⟩

private lemma menuMask_erase (S : Menu 5) (i : Fin 5) :
    menuMask (S.erase i) = maskErase (menuMask S) i := by
  apply Fin.ext
  dsimp only [maskErase]
  rw [← mem_iff_bit S i]
  fin_cases i
  · by_cases h : (0 : Fin 5) ∈ S
    · simp [menuMask, Finset.mem_erase, h]; omega
    · simp [menuMask, h]
  · by_cases h : (1 : Fin 5) ∈ S
    · simp [menuMask, Finset.mem_erase, h]; omega
    · simp [menuMask, h]
  · by_cases h : (2 : Fin 5) ∈ S
    · simp [menuMask, Finset.mem_erase, h]; omega
    · simp [menuMask, h]
  · by_cases h : (3 : Fin 5) ∈ S
    · simp [menuMask, Finset.mem_erase, h]; omega
    · simp [menuMask, h]
  · by_cases h : (4 : Fin 5) ∈ S <;>
      simp [menuMask, Finset.mem_erase, h]

private def maskFind (m : ℕ) : Option (Fin 5) :=
  (List.finRange 5).find? (fun i => bit m i)

private lemma find?_eq_maskFind (S : Menu 5) :
    (List.finRange 5).find? (fun i => decide (i ∈ S)) = maskFind (menuMask S).val := by
  unfold maskFind
  congr 1
  funext i
  exact mem_iff_bit S i

private def firstOnMask (order : List (Fin 5)) (m : ℕ) : Option (Fin 5) :=
  order.find? (fun i => bit m i)

private lemma firstOn_eq_mask (order : List (Fin 5)) (S : Menu 5) :
    firstOn order S = firstOnMask order (menuMask S).val := by
  unfold firstOn firstOnMask
  congr 1
  funext i
  exact mem_iff_bit S i

private def b0 : List (Fin 5) := [3, 0, 4, 2, 1]
private def b1 : List (Fin 5) := [0, 1, 3, 4, 2]
private def b2 : List (Fin 5) := [2, 4, 1, 3, 0]
private def b3 : List (Fin 5) := [0, 4, 1, 3, 2]
private def b4 : List (Fin 5) := [2, 1, 0, 4, 3]
private def b5 : List (Fin 5) := [4, 3, 0, 2, 1]
private def b6 : List (Fin 5) := [1, 0, 2, 3, 4]

private def mkRanking (l : List (Fin 5)) (h : l.Perm (List.finRange 5)) : Ranking 5 :=
  ⟨l, List.mem_toFinset.mpr (List.mem_permutations.mpr h)⟩

private def r0 : Ranking 5 := mkRanking b0 (by decide)
private def r1 : Ranking 5 := mkRanking b1 (by decide)
private def r2 : Ranking 5 := mkRanking b2 (by decide)
private def r3 : Ranking 5 := mkRanking b3 (by decide)
private def r4 : Ranking 5 := mkRanking b4 (by decide)
private def r5 : Ranking 5 := mkRanking b5 (by decide)
private def r6 : Ranking 5 := mkRanking b6 (by decide)

private def w0 (r : Ranking 5) : ℕ :=
  (if r = r0 then 30 else 0) +
  (if r = r1 then 1 else 0) +
  (if r = r2 then 29 else 0) +
  (if r = r3 then 23 else 0) +
  (if r = r4 then 9 else 0) +
  (if r = r5 then 12 else 0) +
  (if r = r6 then 19 else 0)

private noncomputable def p0 (r : Ranking 5) : ℝ := (w0 r : ℝ) / 123

private lemma p0_nonneg (r : Ranking 5) : 0 ≤ p0 r := by
  unfold p0
  positivity

private lemma sum_p0 : ∑ r : Ranking 5, p0 r = 1 := by
  simp only [p0, w0, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_add, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  norm_num

private def intScoreMask (m : ℕ) (i : Fin 5) : ℕ :=
  (if firstOnMask b0 m = some i then 30 else 0) +
  (if firstOnMask b1 m = some i then 1 else 0) +
  (if firstOnMask b2 m = some i then 29 else 0) +
  (if firstOnMask b3 m = some i then 23 else 0) +
  (if firstOnMask b4 m = some i then 9 else 0) +
  (if firstOnMask b5 m = some i then 12 else 0) +
  (if firstOnMask b6 m = some i then 19 else 0)

private def intScore : Scores 5 ℕ := fun S i => intScoreMask (menuMask S).val i

private lemma profileScores_p0 (S : Menu 5) (i : Fin 5) :
    profileScores p0 S i = (intScore S i : ℝ) / 123 := by
  unfold profileScores p0 w0 intScore intScoreMask
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Nat.cast_add, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_zero, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  simp only [r0, r1, r2, r3, r4, r5, r6, mkRanking, firstOn_eq_mask, ite_mul, one_mul, zero_mul]

private def extremeMask (largest : Bool) (m : ℕ) : Option (Fin 5) :=
  (List.finRange 5).find? (fun i =>
    bit m i && (List.finRange 5).all (fun j =>
      (!bit m j || decide (i = j)) ||
      if largest then decide (intScoreMask m j < intScoreMask m i)
      else decide (intScoreMask m i < intScoreMask m j)))

private lemma extreme_intScore_eq_mask (largest : Bool) (S : Menu 5) :
    extreme largest intScore S = extremeMask largest (menuMask S).val := by
  unfold extreme extremeMask intScore
  congr 1
  funext i
  rw [mem_iff_bit S i]
  congr 1
  congr 1
  funext j
  have hj : decide (j ∉ S ∨ i = j) = (!bit (menuMask S).val j || decide (i = j)) := by
    rw [← mem_iff_bit S j]
    by_cases h1 : j ∈ S <;> by_cases h2 : i = j <;> simp [h1, h2]
  rw [hj]

private def survivorAuxMask (g : Fin 32 → Option (Fin 5)) : ℕ → Fin 32 → Option (Fin 5)
  | 0, m => if maskCard m.val = 1 then maskFind m.val else none
  | k + 1, m =>
    if maskCard m.val = 1 then maskFind m.val
    else match g m with
      | none => none
      | some i => if bit m.val i then survivorAuxMask g k (maskErase m i) else none

private def survivorMask (g : Fin 32 → Option (Fin 5)) : Fin 32 → Option (Fin 5) :=
  survivorAuxMask g 5

private lemma survivorAux_eq_mask {f : Table 5} {g : Fin 32 → Option (Fin 5)}
    (hfg : ∀ S, f S = g (menuMask S)) :
    ∀ k S, survivorAux f k S = survivorAuxMask g k (menuMask S)
  | 0, S => by
    simp only [survivorAux, survivorAuxMask, card_eq_maskCard, find?_eq_maskFind]
  | k + 1, S => by
    simp only [survivorAux, survivorAuxMask, card_eq_maskCard, find?_eq_maskFind, hfg S]
    split_ifs with h1
    · rfl
    · cases hgm : g (menuMask S) with
      | none => rfl
      | some i =>
        simp only [mem_iff_bit_true]
        split_ifs with hb
        · rw [survivorAux_eq_mask hfg k (S.erase i), menuMask_erase]
        · rfl

private def lookup (t : List (Option (Fin 5))) (m : Fin 32) : Option (Fin 5) :=
  t.getD m.val none

private def lift (t : List (Option (Fin 5))) : Table 5 :=
  fun S => lookup t (menuMask S)

private lemma survivor_lift {t t' : List (Option (Fin 5))}
    (h : ∀ m : Fin 32, survivorMask (lookup t) m = lookup t' m) :
    survivor (lift t) = lift t' := by
  funext S
  unfold survivor lift
  rw [survivorAux_eq_mask (g := lookup t) (fun _ => rfl) 5 S]
  exact h (menuMask S)

private def t0a : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 0, some 2, some 0, some 2, some 0,
   some 3, some 3, some 1, some 1, some 3, some 0, some 1, some 3,
   some 4, some 0, some 4, some 0, some 4, some 0, some 4, some 0,
   some 4, some 0, some 4, some 4, some 2, some 0, some 2, some 2]

private def t0b : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 0, some 3, some 0, some 2, some 2, some 2, some 1,
   some 4, some 4, some 1, some 1, some 2, some 4, some 1, some 4,
   some 3, some 3, some 1, some 0, some 3, some 4, some 1, some 4]

private def t1a : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 0, some 2, some 0, some 2, some 0,
   some 3, some 3, some 1, some 1, some 3, some 3, some 1, some 3,
   some 4, some 0, some 4, some 0, some 4, some 0, some 4, some 0,
   some 4, some 0, some 4, some 4, some 4, some 3, some 4, some 3]

private def t1b : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 0, some 3, some 0, some 2, some 2, some 2, some 1,
   some 4, some 4, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 3, some 3, some 0, some 3, some 3, some 3, some 0]

private def t2a : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 0, some 2, some 0, some 2, some 0,
   some 3, some 3, some 1, some 1, some 3, some 3, some 1, some 3,
   some 4, some 0, some 4, some 0, some 4, some 0, some 4, some 0,
   some 4, some 0, some 4, some 4, some 4, some 0, some 4, some 4]

private def t2b : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 0, some 3, some 0, some 2, some 2, some 2, some 1,
   some 4, some 4, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 3, some 3, some 0, some 2, some 2, some 2, some 1]

private def t3a : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 0, some 2, some 0, some 2, some 0,
   some 3, some 3, some 1, some 1, some 3, some 3, some 1, some 3,
   some 4, some 0, some 4, some 0, some 4, some 0, some 4, some 0,
   some 4, some 0, some 4, some 4, some 4, some 0, some 4, some 0]

private def t4b : List (Option (Fin 5)) :=
  [none, some 0, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 0, some 3, some 0, some 2, some 2, some 2, some 1,
   some 4, some 4, some 1, some 1, some 2, some 2, some 1, some 1,
   some 3, some 3, some 3, some 0, some 2, some 2, some 2, some 2]

private lemma intScoreMask_ne :
    ∀ (m : Fin 32) (i j : Fin 5),
      bit m.val i = true → bit m.val j = true → i ≠ j →
      intScoreMask m.val i ≠ intScoreMask m.val j := by
  decide

private lemma extremeMask_t0a : ∀ m : Fin 32, extremeMask true m.val = lookup t0a m := by
  decide

private lemma extremeMask_t0b : ∀ m : Fin 32, extremeMask false m.val = lookup t0b m := by
  decide

private lemma t0_isSome :
    ∀ m : Fin 32, m.val ≠ 0 →
      (lookup t0a m).isSome = true ∧ (lookup t0b m).isSome = true := by
  decide

private lemma step_t0b_t1a : ∀ m : Fin 32, survivorMask (lookup t0b) m = lookup t1a m := by decide
private lemma step_t0a_t1b : ∀ m : Fin 32, survivorMask (lookup t0a) m = lookup t1b m := by decide
private lemma step_t1b_t2a : ∀ m : Fin 32, survivorMask (lookup t1b) m = lookup t2a m := by decide
private lemma step_t1a_t2b : ∀ m : Fin 32, survivorMask (lookup t1a) m = lookup t2b m := by decide
private lemma step_t2b_t3a : ∀ m : Fin 32, survivorMask (lookup t2b) m = lookup t3a m := by decide
private lemma step_t2a_t2b : ∀ m : Fin 32, survivorMask (lookup t2a) m = lookup t2b m := by decide
private lemma step_t3a_t4b : ∀ m : Fin 32, survivorMask (lookup t3a) m = lookup t4b m := by decide
private lemma step_t4b_t2a : ∀ m : Fin 32, survivorMask (lookup t4b) m = lookup t2a m := by decide

private lemma initial_intScore_eq : initial intScore = (lift t0a, lift t0b) := by
  apply Prod.ext
  · funext S
    change extreme true intScore S = lookup t0a (menuMask S)
    rw [extreme_intScore_eq_mask, extremeMask_t0a]
  · funext S
    change extreme false intScore S = lookup t0b (menuMask S)
    rw [extreme_intScore_eq_mask, extremeMask_t0b]

private lemma evolve_intScore_two_add_four_mul :
    ∀ k : ℕ, evolve (initial intScore) (2 + 4 * k) = (lift t2a, lift t2b)
  | 0 => by
    change step (step (initial intScore)) = (lift t2a, lift t2b)
    rw [initial_intScore_eq]
    simp only [step, survivor_lift step_t0b_t1a, survivor_lift step_t0a_t1b,
      survivor_lift step_t1b_t2a, survivor_lift step_t1a_t2b]
  | k + 1 => by
    have hidx : 2 + 4 * (k + 1) = (2 + 4 * k) + 4 := by omega
    rw [hidx]
    change step (step (step (step (evolve (initial intScore) (2 + 4 * k))))) = (lift t2a, lift t2b)
    rw [evolve_intScore_two_add_four_mul k]
    simp only [step, survivor_lift step_t2b_t3a, survivor_lift step_t2a_t2b,
      survivor_lift step_t3a_t4b, survivor_lift step_t4b_t2a]

private lemma fourPhases_of_initial_eq {p : Ranking 5 → ℝ}
    (hinit : initial (profileScores p) = initial intScore) :
    FourPhases p := by
  intro k
  have h2 : evolve (initial (profileScores p)) (2 + 4 * k) = (lift t2a, lift t2b) := by
    rw [hinit, evolve_intScore_two_add_four_mul k]
  have h3 : evolve (initial (profileScores p)) (3 + 4 * k) = (lift t3a, lift t2b) := by
    have hidx : 3 + 4 * k = (2 + 4 * k) + 1 := by omega
    rw [hidx, evolve, h2]
    simp only [step, survivor_lift step_t2b_t3a, survivor_lift step_t2a_t2b]
  have h4 : evolve (initial (profileScores p)) (3 + 4 * k + 1) = (lift t3a, lift t4b) := by
    rw [evolve, h3]
    simp only [step, survivor_lift step_t2b_t3a, survivor_lift step_t3a_t4b]
  have h5 : evolve (initial (profileScores p)) (3 + 4 * k + 2) = (lift t2a, lift t4b) := by
    rw [evolve, h4]
    simp only [step, survivor_lift step_t4b_t2a, survivor_lift step_t3a_t4b]
  have h6 : evolve (initial (profileScores p)) (3 + 4 * k + 3) = (lift t2a, lift t2b) := by
    rw [evolve, h5]
    simp only [step, survivor_lift step_t4b_t2a, survivor_lift step_t2a_t2b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold result winner
    rw [h3]
    change lookup t3a (menuMask Finset.univ) = some 0
    rw [menuMask_univ]
    decide
  · unfold result winner
    rw [h4]
    change lookup t3a (menuMask Finset.univ) = some 0
    rw [menuMask_univ]
    decide
  · unfold result winner
    rw [h5]
    change lookup t2a (menuMask Finset.univ) = some 4
    rw [menuMask_univ]
    decide
  · unfold result winner
    rw [h6]
    change lookup t2a (menuMask Finset.univ) = some 4
    rw [menuMask_univ]
    decide

private lemma uniqueExtrema_of_initial_eq {p : Ranking 5 → ℝ}
    (hinit : initial (profileScores p) = initial intScore) :
    UniqueExtrema p := by
  intro S hS
  rw [hinit, initial_intScore_eq]
  exact t0_isSome (menuMask S) (menuMask_ne_zero_of_nonempty hS)

private lemma not_stabilizes_of_fourPhases {p : Ranking 5 → ℝ} (h4 : FourPhases p) :
    ¬ Stabilizes p := by
  rintro ⟨i, K, hK⟩
  have h0 : result p (3 + 4 * K) = some 0 := (h4 K).1
  have h4w : result p (3 + 4 * K + 2) = some 4 := (h4 K).2.2.1
  have hi0 : result p (3 + 4 * K) = some i := hK (3 + 4 * K) (by omega)
  have hi4 : result p (3 + 4 * K + 2) = some i := hK (3 + 4 * K + 2) (by omega)
  have heq : (some (0 : Fin 5)) = some (4 : Fin 5) := h0.symm.trans (hi0.trans (hi4.symm.trans h4w))
  exact (by decide : (some (0 : Fin 5)) ≠ some (4 : Fin 5)) heq

private lemma abs_profileScores_sub_le (p : Ranking 5 → ℝ) (S : Menu 5) (i : Fin 5) :
    |profileScores p S i - profileScores p0 S i| ≤ ∑ r : Ranking 5, |p r - p0 r| := by
  unfold profileScores
  rw [← Finset.sum_sub_distrib]
  have hrewrite :
      (∑ r : Ranking 5,
        ((if firstOn r.val S = some i then (1 : ℝ) else 0) * p r -
         (if firstOn r.val S = some i then (1 : ℝ) else 0) * p0 r)) =
      ∑ r : Ranking 5,
        (if firstOn r.val S = some i then (1 : ℝ) else 0) * (p r - p0 r) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    ring
  rw [hrewrite]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro r _
  split_ifs
  · simp
  · simp

private lemma initial_eq_of_l1_close {p : Ranking 5 → ℝ}
    (hclose : ∑ r : Ranking 5, |p r - p0 r| < 1 / 246) :
    initial (profileScores p) = initial intScore := by
  have hscore_close : ∀ S i, |profileScores p S i - profileScores p0 S i| < 1 / 246 := fun S i =>
    (abs_profileScores_sub_le p S i).trans_lt hclose
  have hlt_iff : ∀ S : Menu 5, ∀ i j : Fin 5, i ∈ S → j ∈ S → i ≠ j →
      (profileScores p S j < profileScores p S i ↔ intScore S j < intScore S i) := by
    intro S i j hiS hjS hij
    have hne_int : intScore S i ≠ intScore S j :=
      intScoreMask_ne (menuMask S) i j ((mem_iff_bit_true S i).mp hiS)
        ((mem_iff_bit_true S j).mp hjS) hij
    have hi_err := abs_lt.mp (hscore_close S i)
    have hj_err := abs_lt.mp (hscore_close S j)
    have hpi := profileScores_p0 S i
    have hpj := profileScores_p0 S j
    constructor
    · intro hlt
      by_contra hge
      have hji : intScore S i + 1 ≤ intScore S j := by omega
      have hji_r : (intScore S i : ℝ) + 1 ≤ (intScore S j : ℝ) := by exact_mod_cast hji
      linarith
    · intro hlt
      have hij_nat : intScore S j + 1 ≤ intScore S i := by omega
      have hij_r : (intScore S j : ℝ) + 1 ≤ (intScore S i : ℝ) := by exact_mod_cast hij_nat
      linarith
  have hext : ∀ (largest : Bool) (S : Menu 5),
      extreme largest (profileScores p) S = extreme largest intScore S := by
    intro largest S
    unfold extreme
    congr 1
    funext i
    by_cases hiS : i ∈ S
    · simp only [hiS, decide_true, Bool.true_and]
      congr 1
      funext j
      by_cases hjS : j ∈ S
      · by_cases hij : i = j
        · simp [hij]
        · have hne : j ≠ i := fun h => hij h.symm
          simp only [hjS, not_true_eq_false, hij, or_self, decide_false, Bool.false_or]
          cases largest
          · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
            exact hlt_iff S j i hjS hiS hne
          · simp only [↓reduceIte, decide_eq_decide]
            exact hlt_iff S i j hiS hjS hij
      · simp [hjS]
    · simp [hiS]
  exact Prod.ext (funext (hext true)) (funext (hext false))

private lemma clause1 :
    ∀ (c : ℕ → Ranking 5 → ℝ) (b : ℕ → ℝ),
      (∀ j, ∃ r, c j r ≠ b j) →
      ∃ p : Ranking 5 → ℝ, Simplex p ∧
        (∀ j, ∑ r, c j r * p r ≠ b j) ∧
        UniqueExtrema p ∧ FourPhases p ∧ ¬ Stabilizes p := by
  intro c b hprop
  let N : ℕ := Fintype.card (Ranking 5)
  let e : Fin N ≃ Ranking 5 := (Fintype.equivFin (Ranking 5)).symm
  let δ : ℝ := 1 / (1000 * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  let curveS : ℝ → ℝ := fun t => ∑ i : Fin N, t ^ (i.val + 1)
  let curveP : ℝ → Ranking 5 → ℝ := fun t r =>
    (1 - curveS t) * p0 r + t ^ ((e.symm r).val + 1)
  let a0 : ℕ → ℝ := fun j => ∑ r : Ranking 5, c j r * p0 r
  let P : ℕ → Polynomial ℝ := fun j =>
    Polynomial.C (a0 j - b j) +
      ∑ i : Fin N, Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1)
  have hP_eval : ∀ j t, Polynomial.eval t (P j) = (∑ r : Ranking 5, c j r * curveP t r) - b j := by
    intro j t
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]
    have hterm :
        (∑ i : Fin N, Polynomial.eval t (Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1))) =
        (∑ i : Fin N, c j (e i) * t ^ (i.val + 1)) - a0 j * curveS t := by
      have h1 : ∀ i : Fin N,
          Polynomial.eval t (Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1)) =
          c j (e i) * t ^ (i.val + 1) - a0 j * t ^ (i.val + 1) := by
        intro i
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hterm]
    have hsum_equiv :
        (∑ i : Fin N, c j (e i) * t ^ (i.val + 1)) =
        ∑ r : Ranking 5, c j r * t ^ ((e.symm r).val + 1) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro i
      simp
    rw [hsum_equiv]
    have hrhs :
        (∑ r : Ranking 5, c j r * curveP t r) =
        (1 - curveS t) * a0 j + ∑ r : Ranking 5, c j r * t ^ ((e.symm r).val + 1) := by
      dsimp only [curveP, a0]
      have h2 : ∀ r : Ranking 5,
          c j r * ((1 - curveS t) * p0 r + t ^ ((e.symm r).val + 1)) =
          (1 - curveS t) * (c j r * p0 r) + c j r * t ^ ((e.symm r).val + 1) := by
        intro r; ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrhs]
    ring
  have hP_ne : ∀ j, P j ≠ 0 := by
    intro j h0
    have hc0 : (P j).coeff 0 = 0 := by rw [h0]; simp
    dsimp only [P] at hc0
    rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at hc0
    have hsum0 :
        (∑ i : Fin N, (Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1)).coeff 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow]
      simp
    rw [hsum0, add_zero] at hc0
    have ha0_eq : a0 j = b j := sub_eq_zero.mp hc0
    obtain ⟨r, hr⟩ := hprop j
    let k : Fin N := e.symm r
    have hck : (P j).coeff (k.val + 1) = 0 := by rw [h0]; simp
    dsimp only [P] at hck
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff] at hck
    have hne0 : k.val + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, zero_add] at hck
    have hsumk :
        (∑ i : Fin N, (Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1)).coeff (k.val + 1)) =
        c j (e k) - a0 j := by
      have htermk : ∀ i : Fin N,
          (Polynomial.C (c j (e i) - a0 j) * Polynomial.X ^ (i.val + 1)).coeff (k.val + 1) =
          if i = k then c j (e i) - a0 j else 0 := by
        intro i
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hik : i = k
        · simp [hik]
        · have hne' : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
          simp [hik, hne']
      simp_rw [htermk]
      simp
    rw [hsumk] at hck
    have hcr : c j r = a0 j := by
      have hek : e k = r := Equiv.apply_symm_apply e r
      rw [hek] at hck
      exact sub_eq_zero.mp hck
    exact hr (hcr.trans ha0_eq)
  let Z : Set ℝ := ⋃ j : ℕ, {t : ℝ | Polynomial.IsRoot (P j) t}
  have hZ_countable : Z.Countable :=
    Set.countable_iUnion fun j => (Polynomial.finite_setOfPred_isRoot (hP_ne j)).countable
  have hIoo_uncountable : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  have hexists_t : ∃ t ∈ Set.Ioo (0 : ℝ) δ, t ∉ Z := by
    by_contra hall
    refine hIoo_uncountable (hZ_countable.mono fun t ht => ?_)
    by_contra hnt
    exact hall ⟨t, ht, hnt⟩
  obtain ⟨t, ⟨ht0, htδ⟩, htZ⟩ := hexists_t
  have ht1 : t < 1 := htδ.trans hδ_lt_one
  have hS_nonneg : 0 ≤ curveS t := by
    refine Finset.sum_nonneg ?_
    intro i _
    exact pow_nonneg (le_of_lt ht0) _
  have hS_lt : curveS t < 1 / 1000 := by
    have hle1 : curveS t ≤ ∑ _ : Fin N, t := by
      refine Finset.sum_le_sum ?_
      intro i _
      have hpow : t ^ (i.val + 1) ≤ t ^ 1 :=
        pow_le_pow_of_le_one (le_of_lt ht0) (le_of_lt ht1) (by omega)
      simpa using hpow
    have hsum_const : (∑ _ : Fin N, t) = (N : ℝ) * t := by
      simp
    have hle2 : (N : ℝ) * t ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt htδ) (Nat.cast_nonneg N)
    have hlt3 : (N : ℝ) * δ < 1 / 1000 := by
      dsimp only [δ]
      have hden : (0 : ℝ) < 1000 * ((N : ℝ) + 1) := by positivity
      rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num)]
      linarith
    linarith
  have hsimplex : Simplex (curveP t) := by
    constructor
    · intro r
      dsimp only [curveP]
      have h1 : 0 ≤ (1 - curveS t) * p0 r := mul_nonneg (by linarith) (p0_nonneg r)
      have h2 : 0 ≤ t ^ ((e.symm r).val + 1) := pow_nonneg (le_of_lt ht0) _
      linarith
    · dsimp only [curveP]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_p0, mul_one]
      have hse : (∑ r : Ranking 5, t ^ ((e.symm r).val + 1)) = curveS t :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      rw [hse]
      ring
  have hl1 : ∑ r : Ranking 5, |curveP t r - p0 r| < 1 / 246 := by
    have hbound : ∑ r : Ranking 5, |curveP t r - p0 r| ≤
        ∑ r : Ranking 5, (t ^ ((e.symm r).val + 1) + curveS t * p0 r) := by
      refine Finset.sum_le_sum ?_
      intro r _
      have hdiff : curveP t r - p0 r = t ^ ((e.symm r).val + 1) - curveS t * p0 r := by
        dsimp only [curveP]; ring
      rw [hdiff]
      have h1 : 0 ≤ t ^ ((e.symm r).val + 1) := pow_nonneg (le_of_lt ht0) _
      have h2 : 0 ≤ curveS t * p0 r := mul_nonneg hS_nonneg (p0_nonneg r)
      calc
        |t ^ ((e.symm r).val + 1) - curveS t * p0 r|
            ≤ |t ^ ((e.symm r).val + 1)| + |curveS t * p0 r| := abs_sub _ _
        _ = t ^ ((e.symm r).val + 1) + curveS t * p0 r := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have hsum_rhs :
        (∑ r : Ranking 5, (t ^ ((e.symm r).val + 1) + curveS t * p0 r)) = 2 * curveS t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_p0, mul_one]
      have hse : (∑ r : Ranking 5, t ^ ((e.symm r).val + 1)) = curveS t :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      rw [hse]
      ring
    linarith
  have hinit : initial (profileScores (curveP t)) = initial intScore :=
    initial_eq_of_l1_close hl1
  have h4 : FourPhases (curveP t) := fourPhases_of_initial_eq hinit
  refine ⟨curveP t, hsimplex, ?_, uniqueExtrema_of_initial_eq hinit, h4,
    not_stabilizes_of_fourPhases h4⟩
  intro j heq
  apply htZ
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change Polynomial.eval t (P j) = 0
  rw [hP_eval j t, heq, sub_self]

end Clause1

end Mo420356Proof

theorem OMA.solution : type_of% @OMA.S_mo_420356.main :=
  ⟨Mo420356Proof.clause1, Mo420356Proof.clause2⟩
