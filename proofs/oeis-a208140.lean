import OMAStatements.S_oeis_a208140
import Mathlib

/-!
# oeis-a208140: counting the arrays row by row, with the counts computed by the kernel

The pattern conditions at a row involve only that row and the rows above and below it, so the
number `F m p r` of ways to continue a row `r` below a row `p` by `m` more rows satisfies a linear
recursion over the next row. The recursion is transcribed into a list computation (`it`), whose
successor lists are checked against the conditions by the kernel; by induction `F` is given by the
computed lists. The recurrence holds for the lists (kernel check for the first values, then by
linearity of the recursion), hence for `a`, and the generating function follows by comparing
coefficients.
-/

namespace OMA.P_oeis_a208140

open OMA.S_oeis_a208140

abbrev R := Fin 6 → Fin 2

/-- Row `i` of `x`, if it exists. -/
def orow {n : ℕ} (x : Fin n → R) (i : ℤ) : Option R :=
  if h : 0 ≤ i ∧ i < n then some (x ⟨i.toNat, by omega⟩) else none

/-- The horizontal condition on a row. -/
def hz (r : R) : Prop := ∀ j : Fin 4, ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (0, 0, 1) ∧ ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (0, 1, 1)

/-- The vertical condition on three consecutive rows. -/
def vt (p r s : R) : Prop := ∀ j : Fin 6, ((p j : ℕ), (r j : ℕ), (s j : ℕ)) ≠ (0, 0, 1) ∧ ((p j : ℕ), (r j : ℕ), (s j : ℕ)) ≠ (1, 0, 1)

/-- The conditions for a row `r` between the rows `p` above and `s` below (if any). -/
def W (p : Option R) (r : R) (s : Option R) : Prop :=
  hz r ∧ match p, s with
    | some p', some s' => vt p' r s'
    | _, _ => True

instance (r : R) : Decidable (hz r) := by unfold hz; infer_instance

instance (p r s : R) : Decidable (vt p r s) := by unfold vt; infer_instance

instance (p : Option R) (r : R) (s : Option R) : Decidable (W p r s) := by
  unfold W; cases p <;> cases s <;> infer_instance

lemma W_iff (p : Option R) (r : R) (s : Option R) :
    W p r s ↔ hz r ∧ ∀ p' s', p = some p' → s = some s' → vt p' r s' := by
  unfold W; cases p <;> cases s <;> simp

lemma get_in {n : ℕ} (x : Fin n → R) (i : ℕ) (j : ℕ) (hi : i < n) (hj : j < 6) :
    S_oeis_a208140.get x i j = (x ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) := by
  unfold S_oeis_a208140.get; rw [dif_pos ⟨hi, hj⟩]

lemma valid_iff {n : ℕ} (x : Fin n → R) :
    avoids x = true ↔ ∀ i : Fin n, W (orow x ((i : ℕ) - 1)) (x i) (orow x ((i : ℕ) + 1)) := by
  simp only [W_iff]
  unfold avoids
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨hH, hV⟩ i
    refine ⟨fun j => ?_, fun p' s' hp hs => fun j => ?_⟩
    · have := hH i i.isLt j (by omega)
      rwa [get_in x i j i.isLt (by omega), get_in x i (j + 1) i.isLt (by omega),
        get_in x i (j + 2) i.isLt (by omega)] at this
    · unfold orow at hp hs
      split_ifs at hp hs with h1 h2
      simp only [Option.some.injEq] at hp hs
      subst hp hs
      have := hV ((i : ℕ) - 1) (by omega) j j.isLt
      rw [get_in x _ j (by omega) j.isLt, get_in x _ j (by omega) j.isLt,
        get_in x _ j (by omega) j.isLt] at this
      have e1 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
      have e2 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin n) = ⟨((i : ℤ) + 1).toNat, by omega⟩ :=
        Fin.ext (by simp only; omega)
      have e0 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = ⟨((i : ℤ) - 1).toNat, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e1, e2, e0] at this
      exact this
  · intro h
    refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · have := (h ⟨i, hi⟩).1 ⟨j, by omega⟩
      rw [get_in x i j hi (by omega), get_in x i (j + 1) hi (by omega),
        get_in x i (j + 2) hi (by omega)]
      exact this
    · have := (h ⟨i + 1, by omega⟩).2 (x ⟨i, by omega⟩) (x ⟨i + 2, by omega⟩)
        (by unfold orow; rw [dif_pos (by simp only; omega)]; first | (congr 2; ext; simp only; omega) | congr 2 | rfl)
        (by unfold orow; rw [dif_pos (by simp only; omega)]; first | (congr 2; ext; simp only; omega) | congr 2 | rfl)
        ⟨j, hj⟩
      rw [get_in x i j (by omega) hj, get_in x (i + 1) j (by omega) hj,
        get_in x (i + 2) j (by omega) hj]
      exact this

/-- The window conditions, row by row, with `p` the row above the first one. -/
def G : (m : ℕ) → Option R → (Fin m → R) → Prop
  | 0, _, _ => True
  | m + 1, p, y => W p (y 0) (orow (Fin.tail y) 0) ∧ G m (some (y 0)) (Fin.tail y)

instance decG : ∀ (m : ℕ) (p : Option R) (y : Fin m → R), Decidable (G m p y)
  | 0, _, _ => isTrue trivial
  | m + 1, p, y => by
    unfold G
    haveI := decG m (some (y 0)) (Fin.tail y)
    infer_instance

lemma orow_tail {m : ℕ} (y : Fin (m + 1) → R) (t : ℤ) (ht : 0 ≤ t) :
    orow (Fin.tail y) t = orow y (t + 1) := by
  unfold orow
  by_cases h : 0 ≤ t ∧ t < m
  · rw [dif_pos h, dif_pos (by omega)]
    simp only [Fin.tail, Option.some.injEq]
    congr 1; ext; simp only [Fin.val_succ]; omega
  · rw [dif_neg h, dif_neg (by omega)]

lemma G_iff : ∀ (m : ℕ) (p : Option R) (y : Fin m → R),
    G m p y ↔ ∀ i : Fin m, W (if (i : ℕ) = 0 then p else orow y ((i : ℕ) - 1)) (y i) (orow y ((i : ℕ) + 1)) := by
  intro m
  induction m with
  | zero => intro p y; exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ m ih =>
    intro p y
    rw [G, ih, Fin.forall_fin_succ]
    apply and_congr
    · simp only [Fin.val_zero, if_true, Nat.cast_zero, zero_add]
      rw [orow_tail y 0 le_rfl, zero_add]
    · refine forall_congr' fun i => ?_
      have e1 : orow (Fin.tail y) ((i : ℕ) + 1) = orow y (((i.succ : Fin (m + 1)) : ℕ) + 1) := by
        rw [orow_tail y _ (by omega)]; simp
      have e2 : (if (i : ℕ) = 0 then some (y 0) else orow (Fin.tail y) ((i : ℕ) - 1)) =
          orow y (((i.succ : Fin (m + 1)) : ℕ) - 1) := by
        split_ifs with h
        · have : ((i.succ : Fin (m + 1)) : ℕ) = 1 := by simp [h]
          rw [this]; unfold orow; rw [dif_pos (by omega)]; rfl
        · rw [orow_tail y _ (by omega)]; congr 1; (try simp)
      rw [e1, e2, if_neg (by simp)]
      rfl

lemma valid_iff_G {n : ℕ} (x : Fin n → R) : avoids x = true ↔ G n none x := by
  rw [valid_iff, G_iff]
  refine forall_congr' fun i => ?_
  split_ifs with h
  · rw [h]; unfold orow; rw [dif_neg (by omega)]
  · rfl

/-- Ways to continue a first row `r` (below an optional row `p`) by `m` more rows. -/
def F (m : ℕ) (p : Option R) (r : R) : ℕ :=
  (Finset.univ.filter fun y : Fin m → R => G (m + 1) p (Fin.cons r y)).card

lemma card_succ (m : ℕ) (P : (Fin (m + 1) → R) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ r : R, (Finset.univ.filter fun y : Fin m → R => P (Fin.cons r y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma a_eq (m : ℕ) : a (m + 1) = ∑ r : R, (F m none r : ℤ) := by
  unfold a F
  rw [card_succ]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  exact_mod_cast congrArg Finset.card (Finset.filter_congr fun y _ => valid_iff_G _)

lemma orow_nil (y : Fin 0 → R) (t : ℤ) : orow y t = none := by
  unfold orow; rw [dif_neg (by omega)]

lemma orow_cons0 {m : ℕ} (s : R) (y : Fin m → R) : orow (Fin.cons s y : Fin (m + 1) → R) 0 = some s := by
  unfold orow; rw [dif_pos (by omega)]; rfl

lemma F_zero (p : Option R) (r : R) : F 0 p r = if W p r none then 1 else 0 := by
  unfold F
  have := orow_nil (Fin.tail (Fin.cons r (Fin.elim0 : Fin 0 → R) : Fin 1 → R)) 0
  split_ifs with h
  · rw [Finset.card_eq_one]; refine ⟨Fin.elim0, ?_⟩
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro hy; subst hy; refine ⟨?_, trivial⟩; simpa [this, orow_nil] using h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    apply h
    have hy0 := hy.1
    have : y = Fin.elim0 := funext fun i => i.elim0
    subst this
    simpa [this, orow_nil] using hy0

lemma F_succ (m : ℕ) (p : Option R) (r : R) :
    F (m + 1) p r = ∑ s : R, if W p r (some s) then F m (some r) s else 0 := by
  unfold F
  rw [card_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∀ y : Fin m → R, G (m + 1 + 1) p (Fin.cons r (Fin.cons s y)) ↔
      W p r (some s) ∧ G (m + 1) (some r) (Fin.cons s y) := by
    intro y
    rw [G]
    simp only [Fin.cons_zero, Fin.tail_cons, orow_cons0]
  simp only [e]
  split_ifs with h
  · simp [h]
  · simp [h]


lemma F_bad (m : ℕ) (p : Option R) (r : R) (h : ¬ hz r) : F m p r = 0 := by
  cases m with
  | zero => rw [F_zero, if_neg (fun hw => h hw.1)]
  | succ m =>
    rw [F_succ]
    exact Finset.sum_eq_zero fun s _ => if_neg (fun hw => h hw.1)

/-- The rows satisfying the horizontal condition. -/
def HR : List R := [![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 1, 0, 1], ![1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 1, 0], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1]]

/-- Successors: for the state (row above `c`, with `0` for none and `c` for `HR[c-1]`; row `HR[b]`),
the indices `b'` of the rows `HR[b']` that may follow. -/
def SB : List (List (List ℕ)) := [[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 4, 5], [0, 4, 5, 6], [0, 1, 4, 7], [0, 1, 2, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 4, 5, 7, 10], [0, 1, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]]

/-- The row with bit code `t`. -/
def dec (t : ℕ) : R := fun j => ⟨(t / 2 ^ j.val) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Bit codes of the rows in `HR`. -/
def HC : List ℕ := [0, 2, 10, 42, 1, 5, 21, 3, 11, 43, 7, 23, 15, 47, 31, 63]

/-- The row with index `b`. -/
def hr (b : ℕ) : R := dec (HC.getD b 0)

/-- The state with codes `c`, `b`. -/
def stp (c : ℕ) : Option R := if c = 0 then none else some (hr (c - 1))

/-- The successor list of a state. -/
def sb (c b : ℕ) : List ℕ := (SB.getD c []).getD b []

/-- One step of the recursion on the table of counts. -/
def step (V : List (List ℕ)) : List (List ℕ) :=
  (List.range (16 + 1)).map fun c => (List.range 16).map fun b =>
    ((sb c b).map fun b' => (V.getD (b + 1) []).getD b' 0).sum

/-- The table of counts after `m` steps. -/
def it : ℕ → List (List ℕ)
  | 0 => List.replicate (16 + 1) (List.replicate 16 1)
  | m + 1 => step (it m)

/-- An entry of a table. -/
def ent (V : List (List ℕ)) (c b : ℕ) : ℕ := (V.getD c []).getD b 0

lemma ent_step (V : List (List ℕ)) (c b : ℕ) (hc : c ≤ 16) (hb : b < 16) :
    ent (step V) c b = ((sb c b).map fun b' => ent V (b + 1) b').sum := by
  have hc' : c < 16 + 1 := by omega
  simp [ent, step, List.getElem?_range hc', List.getElem?_range hb]

/-- The table after 0 steps. -/
def T0 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The table after 1 steps. -/
def T1 : List (List ℕ) := [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16], [1, 2, 3, 4, 2, 3, 4, 4, 6, 8, 6, 8, 9, 12, 12, 16]]

/-- The table after 2 steps. -/
def T2 : List (List ℕ) := [[100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100], [1, 3, 6, 10, 3, 6, 10, 9, 18, 30, 18, 30, 36, 60, 60, 100]]

/-- The table after 3 steps. -/
def T3 : List (List ℕ) := [[400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400], [1, 4, 10, 20, 4, 10, 20, 16, 40, 80, 40, 80, 100, 200, 200, 400]]

/-- The table after 4 steps. -/
def T4 : List (List ℕ) := [[1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225], [1, 5, 15, 35, 5, 15, 35, 25, 75, 175, 75, 175, 225, 525, 525, 1225]]

/-- The table after 5 steps. -/
def T5 : List (List ℕ) := [[3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136], [1, 6, 21, 56, 6, 21, 56, 36, 126, 336, 126, 336, 441, 1176, 1176, 3136]]

/-- The table after 6 steps. -/
def T6 : List (List ℕ) := [[7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056], [1, 7, 28, 84, 7, 28, 84, 49, 196, 588, 196, 588, 784, 2352, 2352, 7056]]

/-- The table after 7 steps. -/
def T7 : List (List ℕ) := [[14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400], [1, 8, 36, 120, 8, 36, 120, 64, 288, 960, 288, 960, 1296, 4320, 4320, 14400]]

lemma it_0 : it 0 = T0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma it_1 : it 1 = T1 := by
  rw [show it 1 = step (it 0) from rfl, it_0]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_2 : it 2 = T2 := by
  rw [show it 2 = step (it 1) from rfl, it_1]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_3 : it 3 = T3 := by
  rw [show it 3 = step (it 2) from rfl, it_2]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_4 : it 4 = T4 := by
  rw [show it 4 = step (it 3) from rfl, it_3]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_5 : it 5 = T5 := by
  rw [show it 5 = step (it 4) from rfl, it_4]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_6 : it 6 = T6 := by
  rw [show it 6 = step (it 5) from rfl, it_5]; decide +kernel

set_option maxRecDepth 100000 in
lemma it_7 : it 7 = T7 := by
  rw [show it 7 = step (it 6) from rfl, it_6]; decide +kernel

set_option maxRecDepth 100000 in
lemma ent_zero0 : ∀ c, c ≤ 16 → ∀ b, b < 16 → ent (it 0) c b = 1 := by
  rw [it_0]; decide +kernel

lemma ent_zero (c b : ℕ) (hc : c ≤ 16) (hb : b < 16) : ent (it 0) c b = 1 := ent_zero0 c hc b hb

set_option maxRecDepth 100000 in
lemma fW0 : ∀ c, c ≤ 16 → ∀ b, b < 16 → W (stp c) (hr b) none := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc0 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 0) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 0 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc1 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 1) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 1 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc2 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 2) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 2 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc3 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 3) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 3 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc4 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 4) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 4 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc5 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 5) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 5 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc6 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 6) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 6 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc7 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 7) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 7 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc8 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 8) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 8 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc9 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 9) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 9 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc10 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 10) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 10 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc11 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 11) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 11 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc12 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 12) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 12 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc13 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 13) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 13 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc14 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 14) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 14 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc15 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 15) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 15 b).map hr := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fWc16 : ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp 16) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb 16 b).map hr := by
  decide +kernel

lemma fW' : ∀ c, c ≤ 16 → ∀ b, b < 16 → ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, (W (stp c) (hr b) (some ![y0, y1, y2, y3, y4, y5]) ∧ hz ![y0, y1, y2, y3, y4, y5]) ↔ ![y0, y1, y2, y3, y4, y5] ∈ (sb c b).map hr := by
  intro c hc
  interval_cases c
  exacts [fWc0, fWc1, fWc2, fWc3, fWc4, fWc5, fWc6, fWc7, fWc8, fWc9, fWc10, fWc11, fWc12, fWc13, fWc14, fWc15, fWc16]

lemma eR (q : R) : q = ![q 0, q 1, q 2, q 3, q 4, q 5] := by ext j; fin_cases j <;> rfl

lemma fW : ∀ c, c ≤ 16 → ∀ b, b < 16 → ∀ s : R, (W (stp c) (hr b) (some s) ∧ hz s) ↔ s ∈ (sb c b).map hr := by
  intro c hc b hb s
  rw [eR s]
  exact fW' c hc b hb (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

set_option maxRecDepth 100000 in
lemma fND : ∀ c, c ≤ 16 → ∀ b, b < 16 → ((sb c b).map hr).Nodup ∧ ∀ b' ∈ sb c b, b' < 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fHZ' : ∀ y0 : Fin 2, ∀ y1 : Fin 2, ∀ y2 : Fin 2, ∀ y3 : Fin 2, ∀ y4 : Fin 2, ∀ y5 : Fin 2, hz ![y0, y1, y2, y3, y4, y5] ↔ ![y0, y1, y2, y3, y4, y5] ∈ HR := by
  decide +kernel

lemma fHZ : ∀ r : R, hz r ↔ r ∈ HR := by
  intro s
  rw [eR s]
  exact fHZ' (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)

lemma fHN : HR.Nodup ∧ HR.length = 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fHC : HR = (List.range 16).map hr := by
  decide +kernel

lemma sum_sb (c b : ℕ) (hc : c ≤ 16) (hb : b < 16) (g : R → ℕ) (hg : ∀ s, ¬ hz s → g s = 0) :
    (∑ s : R, if W (stp c) (hr b) (some s) then g s else 0) = ((sb c b).map fun b' => g (hr b')).sum := by
  have e0 : (∑ s : R, if W (stp c) (hr b) (some s) then g s else 0) =
      ∑ s : R, if (W (stp c) (hr b) (some s) ∧ hz s) then g s else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : hz s
    · simp [hs]
    · simp [hs, hg s hs]
  rw [e0, ← Finset.sum_filter]
  have e : Finset.univ.filter (fun s => W (stp c) (hr b) (some s) ∧ hz s) = ((sb c b).map hr).toFinset := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact (fW c hc b hb s)
  rw [e, List.sum_toFinset _ (fND c hc b hb).1, List.map_map]
  rfl

lemma F_it (m : ℕ) : ∀ c, c ≤ 16 → ∀ b, b < 16 → F m (stp c) (hr b) = ent (it m) c b := by
  induction m with
  | zero => intro c hc b hb; rw [F_zero, if_pos (fW0 c hc b hb), ent_zero c b hc hb]
  | succ m ih =>
    intro c hc b hb
    rw [F_succ, sum_sb c b hc hb _ (fun s hs => F_bad m _ s hs), it, ent_step _ c b hc hb]
    congr 1
    apply List.map_congr_left
    intro b' hb'
    have hb'h := (fND c hc b hb).2 b' hb'
    have : (some (hr b) : Option R) = stp (b + 1) := by unfold stp; simp
    rw [this, ih (b + 1) (by omega) b' hb'h]

lemma a_ent (m : ℕ) : a (m + 1) = ((List.range 16).map fun b => (ent (it m) 0 b : ℤ)).sum := by
  rw [a_eq]
  have e1 : ∑ r : R, (F m none r : ℤ) = ∑ r ∈ HR.toFinset, (F m none r : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro r _ hr
    have : ¬ hz r := fun h' => hr (List.mem_toFinset.mpr ((fHZ r).mp h'))
    simp [F_bad m none r this]
  rw [e1, List.sum_toFinset _ fHN.1]
  have e2 : HR = (List.range 16).map hr := fHC
  rw [e2, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hb' : b < 16 := List.mem_range.mp hb
  simp only [Function.comp]
  rw [show (none : Option R) = stp 0 by rfl, F_it m 0 (by omega) b hb']

set_option maxRecDepth 100000 in
lemma it_rec0 : ∀ c, c ≤ 16 → ∀ b, b < 16 → (ent (it 7) c b : ℤ) = (7 : ℤ) * (ent (it 6) c b : ℤ) + (-21 : ℤ) * (ent (it 5) c b : ℤ) + (35 : ℤ) * (ent (it 4) c b : ℤ) + (-35 : ℤ) * (ent (it 3) c b : ℤ) + (21 : ℤ) * (ent (it 2) c b : ℤ) + (-7 : ℤ) * (ent (it 1) c b : ℤ) + (1 : ℤ) * (ent (it 0) c b : ℤ) := by
  simp only [it_0, it_1, it_2, it_3, it_4, it_5, it_6, it_7]
  decide +kernel

lemma ent_it_succ (n c b : ℕ) (hc : c ≤ 16) (hb : b < 16) :
    ent (it (n + 1)) c b = ((sb c b).map fun b' => ent (it n) (b + 1) b').sum :=
  ent_step (it n) c b hc hb

lemma it_rec (m : ℕ) : ∀ c, c ≤ 16 → ∀ b, b < 16 →
    (ent (it (m + 7)) c b : ℤ) = (7 : ℤ) * (ent (it (m + 6)) c b : ℤ) + (-21 : ℤ) * (ent (it (m + 5)) c b : ℤ) + (35 : ℤ) * (ent (it (m + 4)) c b : ℤ) + (-35 : ℤ) * (ent (it (m + 3)) c b : ℤ) + (21 : ℤ) * (ent (it (m + 2)) c b : ℤ) + (-7 : ℤ) * (ent (it (m + 1)) c b : ℤ) + (1 : ℤ) * (ent (it (m)) c b : ℤ) := by
  induction m with
  | zero => simpa using it_rec0
  | succ m ih =>
    intro c hc b hb
    rw [show m + 1 + 0 = (m) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega, show m + 1 + 6 = (m + 6) + 1 by omega, show m + 1 + 7 = (m + 7) + 1 by omega]
    rw [ent_it_succ (m + 7) c b hc hb, ent_it_succ (m + 6) c b hc hb, ent_it_succ (m + 5) c b hc hb, ent_it_succ (m + 4) c b hc hb, ent_it_succ (m + 3) c b hc hb, ent_it_succ (m + 2) c b hc hb, ent_it_succ (m + 1) c b hc hb, ent_it_succ (m) c b hc hb]
    push_cast
    simp only [List.map_map, Function.comp_def]
    have e : (sb c b).map (fun b' => (ent (it (m + 7)) (b + 1) b' : ℤ)) =
        (sb c b).map (fun b' => (7 : ℤ) * (ent (it (m + 6)) (b + 1) b' : ℤ) + (-21 : ℤ) * (ent (it (m + 5)) (b + 1) b' : ℤ) + (35 : ℤ) * (ent (it (m + 4)) (b + 1) b' : ℤ) + (-35 : ℤ) * (ent (it (m + 3)) (b + 1) b' : ℤ) + (21 : ℤ) * (ent (it (m + 2)) (b + 1) b' : ℤ) + (-7 : ℤ) * (ent (it (m + 1)) (b + 1) b' : ℤ) + (1 : ℤ) * (ent (it (m)) (b + 1) b' : ℤ)) :=
      List.map_congr_left (fun b' hb' => ih (b + 1) (by omega) b' ((fND c hc b hb).2 b' hb'))
    rw [e]
    simp only [List.sum_map_add, List.sum_map_mul_left]

theorem a_rec (m : ℕ) : a (m + 8) = (7 : ℤ) * a (m + 7) + (-21 : ℤ) * a (m + 6) + (35 : ℤ) * a (m + 5) + (-35 : ℤ) * a (m + 4) + (21 : ℤ) * a (m + 3) + (-7 : ℤ) * a (m + 2) + (1 : ℤ) * a (m + 1) := by
  rw [show m + 1 = (m) + 1 by omega, show m + 2 = (m + 1) + 1 by omega, show m + 3 = (m + 2) + 1 by omega, show m + 4 = (m + 3) + 1 by omega, show m + 5 = (m + 4) + 1 by omega, show m + 6 = (m + 5) + 1 by omega, show m + 7 = (m + 6) + 1 by omega, show m + 8 = (m + 7) + 1 by omega]
  rw [a_ent, a_ent, a_ent, a_ent, a_ent, a_ent, a_ent, a_ent]
  have e : (List.range 16).map (fun b => (ent (it (m + 7)) 0 b : ℤ)) =
      (List.range 16).map (fun b => (7 : ℤ) * (ent (it (m + 6)) 0 b : ℤ) + (-21 : ℤ) * (ent (it (m + 5)) 0 b : ℤ) + (35 : ℤ) * (ent (it (m + 4)) 0 b : ℤ) + (-35 : ℤ) * (ent (it (m + 3)) 0 b : ℤ) + (21 : ℤ) * (ent (it (m + 2)) 0 b : ℤ) + (-7 : ℤ) * (ent (it (m + 1)) 0 b : ℤ) + (1 : ℤ) * (ent (it (m)) 0 b : ℤ)) :=
    List.map_congr_left (fun b hb => it_rec m 0 (by omega) b (List.mem_range.mp hb))
  rw [e]
  simp only [List.sum_map_add, List.sum_map_mul_left]

set_option maxRecDepth 100000 in
lemma a1 : a 1 = 16 := by
  rw [show 1 = 0 + 1 by rfl, a_ent, it_0]; decide +kernel

set_option maxRecDepth 100000 in
lemma a2 : a 2 = 256 := by
  rw [show 2 = 1 + 1 by rfl, a_ent, it_1]; decide +kernel

set_option maxRecDepth 100000 in
lemma a3 : a 3 = 1600 := by
  rw [show 3 = 2 + 1 by rfl, a_ent, it_2]; decide +kernel

set_option maxRecDepth 100000 in
lemma a4 : a 4 = 6400 := by
  rw [show 4 = 3 + 1 by rfl, a_ent, it_3]; decide +kernel

set_option maxRecDepth 100000 in
lemma a5 : a 5 = 19600 := by
  rw [show 5 = 4 + 1 by rfl, a_ent, it_4]; decide +kernel

set_option maxRecDepth 100000 in
lemma a6 : a 6 = 50176 := by
  rw [show 6 = 5 + 1 by rfl, a_ent, it_5]; decide +kernel

set_option maxRecDepth 100000 in
lemma a7 : a 7 = 112896 := by
  rw [show 7 = 6 + 1 by rfl, a_ent, it_6]; decide +kernel

set_option maxRecDepth 100000 in
lemma a8 : a 8 = 230400 := by
  rw [show 8 = 7 + 1 by rfl, a_ent, it_7]; decide +kernel

open PowerSeries in
theorem full :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 7 : PowerSeries ℚ) = 16 * X * (1 + X) * (1 + 8 * X + X ^ 2)) ∧
    (∀ n : ℕ, 8 ≤ n → (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  have hrec : ∀ m : ℕ, (a (m + 8) : ℚ) = (7 : ℚ) * a (m + 7) + (-21 : ℚ) * a (m + 6) + (35 : ℚ) * a (m + 5) + (-35 : ℚ) * a (m + 4) + (21 : ℚ) * a (m + 3) + (-7 : ℚ) * a (m + 2) + (1 : ℚ) * a (m + 1) := by
    intro m
    have := congrArg (Int.cast : ℤ → ℚ) (a_rec m)
    push_cast at this
    linarith
  refine ⟨?_, fun n hn => ?_⟩
  · set b := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) with hb
    have hL : b * ((1 - X) ^ 7 : PowerSeries ℚ) = b + C (-7 : ℚ) * (b * X ^ 1) + C (21 : ℚ) * (b * X ^ 2) + C (-35 : ℚ) * (b * X ^ 3) + C (35 : ℚ) * (b * X ^ 4) + C (-21 : ℚ) * (b * X ^ 5) + C (7 : ℚ) * (b * X ^ 6) + C (-1 : ℚ) * (b * X ^ 7) := by
      simp only [map_neg, map_ofNat, map_one]; ring
    have hR : (16 * X * (1 + X) * (1 + 8 * X + X ^ 2) : PowerSeries ℚ) = C (16 : ℚ) * X ^ 1 + C (144 : ℚ) * X ^ 2 + C (144 : ℚ) * X ^ 3 + C (16 : ℚ) * X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge c 8 with h | h
    · interval_cases c <;> simp [a1, a2, a3, a4, a5, a6, a7] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 8 := ⟨c - 8, by omega⟩
      have hr := hrec (m + 0)
      simp only [show m + 0 + 8 = m + 8 by omega, show m + 0 + 7 = m + 7 by omega, show m + 0 + 6 = m + 6 by omega, show m + 0 + 5 = m + 5 by omega, show m + 0 + 4 = m + 4 by omega, show m + 0 + 3 = m + 3 by omega, show m + 0 + 2 = m + 2 by omega, show m + 0 + 1 = m + 1 by omega] at hr
      simp (disch := omega) only [if_pos, if_neg, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [hrec m, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
    ring

end OMA.P_oeis_a208140

theorem OMA.solution : type_of% @OMA.S_oeis_a208140.main := OMA.P_oeis_a208140.full
