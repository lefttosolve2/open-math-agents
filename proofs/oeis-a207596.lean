import OMAStatements.S_oeis_a207596
import Mathlib

/-!
# oeis-a207596: counting n X 3 arrays row by row

The condition at a cell involves only its row and the rows above and below. Writing `F m p r` for
the number of ways to continue a top row `r` (with `p` the row above it, if any) by `m` more rows,
`F` satisfies a linear recursion over the next row. The defect of the conjectured recurrence
satisfies the same recursion and vanishes for `m = 0` (computed for all 72 states), so it vanishes
identically. Summing over the top row gives the recurrence for `a`, and the generating function
follows by comparing coefficients.
-/

namespace OMA.P_oeis_a207596

open OMA.S_oeis_a207596

abbrev R := Fin 5 → Fin 2

/-- Row `i` of `x`, if it exists. -/
def orow {n : ℕ} (x : Fin n → R) (i : ℤ) : Option R :=
  if h : 0 ≤ i ∧ i < n then some (x ⟨i.toNat, by omega⟩) else none

/-- The horizontal condition on a row. -/
def hz (r : R) : Prop := ∀ j : Fin 3,
  ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (0, 0, 0) ∧
  ((r ⟨j, by omega⟩ : ℕ), (r ⟨j + 1, by omega⟩ : ℕ), (r ⟨j + 2, by omega⟩ : ℕ)) ≠ (0, 1, 0)

/-- The vertical condition on three consecutive rows. -/
def vt (p r s : R) : Prop := ∀ j : Fin 5,
  ((p j : ℕ), (r j : ℕ), (s j : ℕ)) ≠ (0, 0, 1) ∧ ((p j : ℕ), (r j : ℕ), (s j : ℕ)) ≠ (1, 0, 1)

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

lemma orow_self {n : ℕ} (x : Fin n → R) (i : Fin n) : orow x (i : ℕ) = some (x i) := by
  unfold orow; rw [dif_pos (by omega)]; congr

lemma get_in {n : ℕ} (x : Fin n → R) (i : ℕ) (j : ℕ) (hi : i < n) (hj : j < 5) :
    S_oeis_a207596.get x i j = (x ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) := by
  unfold S_oeis_a207596.get; rw [dif_pos ⟨hi, hj⟩]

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
        · rw [orow_tail y _ (by omega)]; congr 1; (try simp); (try omega)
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

lemma sumR {M : Type*} [AddCommMonoid M] (g : R → M) :
    ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ y3 : Fin 2, ∑ y4 : Fin 2, g ![y0, y1, y2, y3, y4] := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2], fun f => (f 0, f 1, f 2, f 3, f 4), fun q => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sumL {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = g ![0, 0, 0, 0, 0] + g ![0, 0, 0, 0, 1] + g ![0, 0, 0, 1, 0] + g ![0, 0, 0, 1, 1] + g ![0, 0, 1, 0, 0] + g ![0, 0, 1, 0, 1] + g ![0, 0, 1, 1, 0] + g ![0, 0, 1, 1, 1] + g ![0, 1, 0, 0, 0] + g ![0, 1, 0, 0, 1] + g ![0, 1, 0, 1, 0] + g ![0, 1, 0, 1, 1] + g ![0, 1, 1, 0, 0] + g ![0, 1, 1, 0, 1] + g ![0, 1, 1, 1, 0] + g ![0, 1, 1, 1, 1] + g ![1, 0, 0, 0, 0] + g ![1, 0, 0, 0, 1] + g ![1, 0, 0, 1, 0] + g ![1, 0, 0, 1, 1] + g ![1, 0, 1, 0, 0] + g ![1, 0, 1, 0, 1] + g ![1, 0, 1, 1, 0] + g ![1, 0, 1, 1, 1] + g ![1, 1, 0, 0, 0] + g ![1, 1, 0, 0, 1] + g ![1, 1, 0, 1, 0] + g ![1, 1, 0, 1, 1] + g ![1, 1, 1, 0, 0] + g ![1, 1, 1, 0, 1] + g ![1, 1, 1, 1, 0] + g ![1, 1, 1, 1, 1] := by
  rw [sumR]; simp only [Fin.sum_univ_two, add_assoc]

lemma fb_0 (m : ℕ) (p : Option R) : F m p ![0, 0, 0, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_1 (m : ℕ) (p : Option R) : F m p ![0, 0, 0, 0, 1] = 0 := F_bad m p _ (by decide)

lemma fb_2 (m : ℕ) (p : Option R) : F m p ![0, 0, 0, 1, 0] = 0 := F_bad m p _ (by decide)

lemma fb_3 (m : ℕ) (p : Option R) : F m p ![0, 0, 0, 1, 1] = 0 := F_bad m p _ (by decide)

lemma fb_4 (m : ℕ) (p : Option R) : F m p ![0, 0, 1, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_5 (m : ℕ) (p : Option R) : F m p ![0, 0, 1, 0, 1] = 0 := F_bad m p _ (by decide)

lemma fb_8 (m : ℕ) (p : Option R) : F m p ![0, 1, 0, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_9 (m : ℕ) (p : Option R) : F m p ![0, 1, 0, 0, 1] = 0 := F_bad m p _ (by decide)

lemma fb_10 (m : ℕ) (p : Option R) : F m p ![0, 1, 0, 1, 0] = 0 := F_bad m p _ (by decide)

lemma fb_11 (m : ℕ) (p : Option R) : F m p ![0, 1, 0, 1, 1] = 0 := F_bad m p _ (by decide)

lemma fb_16 (m : ℕ) (p : Option R) : F m p ![1, 0, 0, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_17 (m : ℕ) (p : Option R) : F m p ![1, 0, 0, 0, 1] = 0 := F_bad m p _ (by decide)

lemma fb_18 (m : ℕ) (p : Option R) : F m p ![1, 0, 0, 1, 0] = 0 := F_bad m p _ (by decide)

lemma fb_20 (m : ℕ) (p : Option R) : F m p ![1, 0, 1, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_21 (m : ℕ) (p : Option R) : F m p ![1, 0, 1, 0, 1] = 0 := F_bad m p _ (by decide)

lemma fb_24 (m : ℕ) (p : Option R) : F m p ![1, 1, 0, 0, 0] = 0 := F_bad m p _ (by decide)

lemma fb_26 (m : ℕ) (p : Option R) : F m p ![1, 1, 0, 1, 0] = 0 := F_bad m p _ (by decide)

lemma st_n_6 (m : ℕ) : F (m + 1) none ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] + F m (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] + F m (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] + F m (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_7 (m : ℕ) : F (m + 1) none ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_12 (m : ℕ) : F (m + 1) none ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] + F m (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] + F m (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_13 (m : ℕ) : F (m + 1) none ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] + F m (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] + F m (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_14 (m : ℕ) : F (m + 1) none ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_15 (m : ℕ) : F (m + 1) none ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_19 (m : ℕ) : F (m + 1) none ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_22 (m : ℕ) : F (m + 1) none ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] + F m (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_23 (m : ℕ) : F (m + 1) none ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_25 (m : ℕ) : F (m + 1) none ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_27 (m : ℕ) : F (m + 1) none ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_28 (m : ℕ) : F (m + 1) none ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_29 (m : ℕ) : F (m + 1) none ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_30 (m : ℕ) : F (m + 1) none ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_n_31 (m : ℕ) : F (m + 1) none ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_6 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_7 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_12 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_13 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_14 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_15 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_19 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_22 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_23 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_25 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_27 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_28 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_29 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_30 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_6_31 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_6 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_7 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_12 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_13 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_14 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_15 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_19 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_22 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_23 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_25 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_27 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_28 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_29 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_30 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_7_31 (m : ℕ) : F (m + 1) (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_6 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_7 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_12 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_13 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_14 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_15 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_19 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_22 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_23 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_25 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_27 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_28 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_29 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_30 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_12_31 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_6 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_7 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_12 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_13 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_14 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_15 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_19 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_22 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_23 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_25 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_27 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_28 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_29 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_30 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_13_31 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_6 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_7 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_12 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_13 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_14 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_15 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_19 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_22 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_23 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_25 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_27 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_28 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_29 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_30 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_14_31 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_6 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_7 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_12 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_13 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_14 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_15 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_19 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_22 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_23 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_25 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_27 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_28 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_29 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_30 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_15_31 (m : ℕ) : F (m + 1) (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_6 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_7 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_12 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_13 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_14 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_15 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_19 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_22 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_23 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_25 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_27 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_28 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_29 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_30 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_19_31 (m : ℕ) : F (m + 1) (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_6 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_7 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_12 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_13 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_14 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_15 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_19 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_22 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_23 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_25 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_27 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_28 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_29 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_30 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_22_31 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_6 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_7 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_12 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_13 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_14 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_15 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_19 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_22 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_23 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_25 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_27 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_28 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_29 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_30 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_23_31 (m : ℕ) : F (m + 1) (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_6 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_7 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_12 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_13 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_14 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_15 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_19 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_22 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_23 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_25 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_27 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_28 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_29 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_30 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_25_31 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_6 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_7 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_12 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_13 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_14 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_15 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_19 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_22 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_23 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_25 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_27 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_28 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_29 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_30 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_27_31 (m : ℕ) : F (m + 1) (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_6 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_7 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_12 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_13 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_14 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_15 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_19 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_22 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_23 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_25 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_27 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_28 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_29 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_30 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_28_31 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_6 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_7 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_12 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_13 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_14 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_15 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_19 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_22 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_23 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_25 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_27 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_28 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_29 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_30 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_29_31 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_6 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_7 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_12 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_13 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_14 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_15 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_19 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_22 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_23 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_25 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_27 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_28 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_29 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_30 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_30_31 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_6 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = F m (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_7 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_12 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = F m (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_13 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_14 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = F m (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_15 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_19 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = F m (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_22 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = F m (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_23 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_25 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = F m (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_27 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = F m (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_28 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = F m (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_29 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_30 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = F m (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, if_false, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma st_31_31 (m : ℕ) : F (m + 1) (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] + F m (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] := by
  rw [F_succ, sumL]
  simp +decide only [if_true, add_zero, zero_add, add_assoc, fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26]

lemma v0_n_6 : F 0 none ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_7 : F 0 none ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_12 : F 0 none ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_13 : F 0 none ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_14 : F 0 none ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_15 : F 0 none ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_19 : F 0 none ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_22 : F 0 none ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_23 : F 0 none ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_25 : F 0 none ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_27 : F 0 none ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_28 : F 0 none ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_29 : F 0 none ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_n_30 : F 0 none ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_n_31 : F 0 none ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_6 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_7 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_12 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_13 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_14 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_15 : F 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_19 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_22 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_23 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_25 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_27 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_28 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_29 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_6_30 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_6_31 : F 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_6 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_7 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_12 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_13 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_14 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_15 : F 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_19 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_22 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_23 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_25 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_27 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_28 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_29 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_7_30 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_7_31 : F 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_6 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_7 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_12 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_13 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_14 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_15 : F 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_19 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_22 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_23 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_25 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_27 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_28 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_29 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_12_30 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_12_31 : F 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_6 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_7 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_12 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_13 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_14 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_15 : F 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_19 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_22 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_23 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_25 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_27 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_28 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_29 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_13_30 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_13_31 : F 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_6 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_7 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_12 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_13 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_14 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_15 : F 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_19 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_22 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_23 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_25 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_27 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_28 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_29 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_14_30 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_14_31 : F 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_6 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_7 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_12 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_13 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_14 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_15 : F 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_19 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_22 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_23 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_25 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_27 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_28 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_29 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_15_30 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_15_31 : F 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_6 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_7 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_12 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_13 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_14 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_15 : F 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_19 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_22 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_23 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_25 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_27 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_28 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_29 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_19_30 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_19_31 : F 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_6 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_7 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_12 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_13 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_14 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_15 : F 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_19 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_22 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_23 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_25 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_27 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_28 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_29 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_22_30 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_22_31 : F 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_6 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_7 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_12 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_13 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_14 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_15 : F 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_19 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_22 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_23 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_25 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_27 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_28 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_29 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_23_30 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_23_31 : F 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_6 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_7 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_12 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_13 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_14 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_15 : F 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_19 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_22 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_23 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_25 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_27 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_28 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_29 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_25_30 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_25_31 : F 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_6 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_7 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_12 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_13 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_14 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_15 : F 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_19 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_22 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_23 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_25 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_27 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_28 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_29 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_27_30 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_27_31 : F 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_6 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_7 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_12 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_13 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_14 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_15 : F 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_19 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_22 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_23 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_25 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_27 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_28 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_29 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_28_30 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_28_31 : F 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_6 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_7 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_12 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_13 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_14 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_15 : F 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_19 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_22 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_23 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_25 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_27 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_28 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_29 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_29_30 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_29_31 : F 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_6 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_7 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_12 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_13 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_14 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_15 : F 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_19 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_22 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_23 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_25 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_27 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_28 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_29 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_30_30 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_30_31 : F 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_6 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_7 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_12 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_13 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_14 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_15 : F 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_19 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_22 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_23 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_25 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_27 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_28 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_29 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 1 := by
  rw [F_zero]; decide

lemma v0_31_30 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 1 := by
  rw [F_zero]; decide

lemma v0_31_31 : F 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 1 := by
  rw [F_zero]; decide

lemma v1_n_6 : F 1 none ![0, 0, 1, 1, 0] = 15 := by
  rw [st_n_6]; simp only [v0_6_6, v0_6_7, v0_6_12, v0_6_13, v0_6_14, v0_6_15, v0_6_19, v0_6_22, v0_6_23, v0_6_25, v0_6_27, v0_6_28, v0_6_29, v0_6_30, v0_6_31]

lemma v1_n_7 : F 1 none ![0, 0, 1, 1, 1] = 15 := by
  rw [st_n_7]; simp only [v0_7_6, v0_7_7, v0_7_12, v0_7_13, v0_7_14, v0_7_15, v0_7_19, v0_7_22, v0_7_23, v0_7_25, v0_7_27, v0_7_28, v0_7_29, v0_7_30, v0_7_31]

lemma v1_n_12 : F 1 none ![0, 1, 1, 0, 0] = 15 := by
  rw [st_n_12]; simp only [v0_12_6, v0_12_7, v0_12_12, v0_12_13, v0_12_14, v0_12_15, v0_12_19, v0_12_22, v0_12_23, v0_12_25, v0_12_27, v0_12_28, v0_12_29, v0_12_30, v0_12_31]

lemma v1_n_13 : F 1 none ![0, 1, 1, 0, 1] = 15 := by
  rw [st_n_13]; simp only [v0_13_6, v0_13_7, v0_13_12, v0_13_13, v0_13_14, v0_13_15, v0_13_19, v0_13_22, v0_13_23, v0_13_25, v0_13_27, v0_13_28, v0_13_29, v0_13_30, v0_13_31]

lemma v1_n_14 : F 1 none ![0, 1, 1, 1, 0] = 15 := by
  rw [st_n_14]; simp only [v0_14_6, v0_14_7, v0_14_12, v0_14_13, v0_14_14, v0_14_15, v0_14_19, v0_14_22, v0_14_23, v0_14_25, v0_14_27, v0_14_28, v0_14_29, v0_14_30, v0_14_31]

lemma v1_n_15 : F 1 none ![0, 1, 1, 1, 1] = 15 := by
  rw [st_n_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15, v0_15_19, v0_15_22, v0_15_23, v0_15_25, v0_15_27, v0_15_28, v0_15_29, v0_15_30, v0_15_31]

lemma v1_n_19 : F 1 none ![1, 0, 0, 1, 1] = 15 := by
  rw [st_n_19]; simp only [v0_19_6, v0_19_7, v0_19_12, v0_19_13, v0_19_14, v0_19_15, v0_19_19, v0_19_22, v0_19_23, v0_19_25, v0_19_27, v0_19_28, v0_19_29, v0_19_30, v0_19_31]

lemma v1_n_22 : F 1 none ![1, 0, 1, 1, 0] = 15 := by
  rw [st_n_22]; simp only [v0_22_6, v0_22_7, v0_22_12, v0_22_13, v0_22_14, v0_22_15, v0_22_19, v0_22_22, v0_22_23, v0_22_25, v0_22_27, v0_22_28, v0_22_29, v0_22_30, v0_22_31]

lemma v1_n_23 : F 1 none ![1, 0, 1, 1, 1] = 15 := by
  rw [st_n_23]; simp only [v0_23_6, v0_23_7, v0_23_12, v0_23_13, v0_23_14, v0_23_15, v0_23_19, v0_23_22, v0_23_23, v0_23_25, v0_23_27, v0_23_28, v0_23_29, v0_23_30, v0_23_31]

lemma v1_n_25 : F 1 none ![1, 1, 0, 0, 1] = 15 := by
  rw [st_n_25]; simp only [v0_25_6, v0_25_7, v0_25_12, v0_25_13, v0_25_14, v0_25_15, v0_25_19, v0_25_22, v0_25_23, v0_25_25, v0_25_27, v0_25_28, v0_25_29, v0_25_30, v0_25_31]

lemma v1_n_27 : F 1 none ![1, 1, 0, 1, 1] = 15 := by
  rw [st_n_27]; simp only [v0_27_6, v0_27_7, v0_27_12, v0_27_13, v0_27_14, v0_27_15, v0_27_19, v0_27_22, v0_27_23, v0_27_25, v0_27_27, v0_27_28, v0_27_29, v0_27_30, v0_27_31]

lemma v1_n_28 : F 1 none ![1, 1, 1, 0, 0] = 15 := by
  rw [st_n_28]; simp only [v0_28_6, v0_28_7, v0_28_12, v0_28_13, v0_28_14, v0_28_15, v0_28_19, v0_28_22, v0_28_23, v0_28_25, v0_28_27, v0_28_28, v0_28_29, v0_28_30, v0_28_31]

lemma v1_n_29 : F 1 none ![1, 1, 1, 0, 1] = 15 := by
  rw [st_n_29]; simp only [v0_29_6, v0_29_7, v0_29_12, v0_29_13, v0_29_14, v0_29_15, v0_29_19, v0_29_22, v0_29_23, v0_29_25, v0_29_27, v0_29_28, v0_29_29, v0_29_30, v0_29_31]

lemma v1_n_30 : F 1 none ![1, 1, 1, 1, 0] = 15 := by
  rw [st_n_30]; simp only [v0_30_6, v0_30_7, v0_30_12, v0_30_13, v0_30_14, v0_30_15, v0_30_19, v0_30_22, v0_30_23, v0_30_25, v0_30_27, v0_30_28, v0_30_29, v0_30_30, v0_30_31]

lemma v1_n_31 : F 1 none ![1, 1, 1, 1, 1] = 15 := by
  rw [st_n_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_6_6 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_6_6]; simp only [v0_6_6]

lemma v1_6_7 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_6_7]; simp only [v0_7_6, v0_7_7]

lemma v1_6_12 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_6_12]; simp only [v0_12_12]

lemma v1_6_13 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_6_13]; simp only [v0_13_12, v0_13_13]

lemma v1_6_14 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_6_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_6_15 : F 1 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_6_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_6_19 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_6_19]; simp only [v0_19_19]

lemma v1_6_22 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_6_22]; simp only [v0_22_6, v0_22_22]

lemma v1_6_23 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_6_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_6_25 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_6_25]; simp only [v0_25_25]

lemma v1_6_27 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_6_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_6_28 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_6_28]; simp only [v0_28_12, v0_28_28]

lemma v1_6_29 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_6_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_6_30 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_6_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_6_31 : F 1 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_6_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_7_6 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_7_6]; simp only [v0_6_6]

lemma v1_7_7 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_7_7]; simp only [v0_7_6, v0_7_7]

lemma v1_7_12 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_7_12]; simp only [v0_12_12]

lemma v1_7_13 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_7_13]; simp only [v0_13_12, v0_13_13]

lemma v1_7_14 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_7_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_7_15 : F 1 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_7_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_7_19 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_7_19]; simp only [v0_19_19]

lemma v1_7_22 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_7_22]; simp only [v0_22_6, v0_22_22]

lemma v1_7_23 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_7_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_7_25 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_7_25]; simp only [v0_25_25]

lemma v1_7_27 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_7_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_7_28 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_7_28]; simp only [v0_28_12, v0_28_28]

lemma v1_7_29 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_7_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_7_30 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_7_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_7_31 : F 1 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_7_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_12_6 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_12_6]; simp only [v0_6_6]

lemma v1_12_7 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_12_7]; simp only [v0_7_6, v0_7_7]

lemma v1_12_12 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_12_12]; simp only [v0_12_12]

lemma v1_12_13 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_12_13]; simp only [v0_13_12, v0_13_13]

lemma v1_12_14 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_12_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_12_15 : F 1 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_12_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_12_19 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_12_19]; simp only [v0_19_19]

lemma v1_12_22 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_12_22]; simp only [v0_22_6, v0_22_22]

lemma v1_12_23 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_12_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_12_25 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_12_25]; simp only [v0_25_25]

lemma v1_12_27 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_12_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_12_28 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_12_28]; simp only [v0_28_12, v0_28_28]

lemma v1_12_29 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_12_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_12_30 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_12_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_12_31 : F 1 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_12_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_13_6 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_13_6]; simp only [v0_6_6]

lemma v1_13_7 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_13_7]; simp only [v0_7_6, v0_7_7]

lemma v1_13_12 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_13_12]; simp only [v0_12_12]

lemma v1_13_13 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_13_13]; simp only [v0_13_12, v0_13_13]

lemma v1_13_14 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_13_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_13_15 : F 1 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_13_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_13_19 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_13_19]; simp only [v0_19_19]

lemma v1_13_22 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_13_22]; simp only [v0_22_6, v0_22_22]

lemma v1_13_23 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_13_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_13_25 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_13_25]; simp only [v0_25_25]

lemma v1_13_27 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_13_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_13_28 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_13_28]; simp only [v0_28_12, v0_28_28]

lemma v1_13_29 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_13_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_13_30 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_13_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_13_31 : F 1 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_13_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_14_6 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_14_6]; simp only [v0_6_6]

lemma v1_14_7 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_14_7]; simp only [v0_7_6, v0_7_7]

lemma v1_14_12 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_14_12]; simp only [v0_12_12]

lemma v1_14_13 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_14_13]; simp only [v0_13_12, v0_13_13]

lemma v1_14_14 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_14_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_14_15 : F 1 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_14_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_14_19 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_14_19]; simp only [v0_19_19]

lemma v1_14_22 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_14_22]; simp only [v0_22_6, v0_22_22]

lemma v1_14_23 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_14_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_14_25 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_14_25]; simp only [v0_25_25]

lemma v1_14_27 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_14_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_14_28 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_14_28]; simp only [v0_28_12, v0_28_28]

lemma v1_14_29 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_14_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_14_30 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_14_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_14_31 : F 1 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_14_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_15_6 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_15_6]; simp only [v0_6_6]

lemma v1_15_7 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_15_7]; simp only [v0_7_6, v0_7_7]

lemma v1_15_12 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_15_12]; simp only [v0_12_12]

lemma v1_15_13 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_15_13]; simp only [v0_13_12, v0_13_13]

lemma v1_15_14 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_15_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_15_15 : F 1 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_15_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_15_19 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_15_19]; simp only [v0_19_19]

lemma v1_15_22 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_15_22]; simp only [v0_22_6, v0_22_22]

lemma v1_15_23 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_15_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_15_25 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_15_25]; simp only [v0_25_25]

lemma v1_15_27 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_15_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_15_28 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_15_28]; simp only [v0_28_12, v0_28_28]

lemma v1_15_29 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_15_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_15_30 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_15_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_15_31 : F 1 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_15_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_19_6 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_19_6]; simp only [v0_6_6]

lemma v1_19_7 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_19_7]; simp only [v0_7_6, v0_7_7]

lemma v1_19_12 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_19_12]; simp only [v0_12_12]

lemma v1_19_13 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_19_13]; simp only [v0_13_12, v0_13_13]

lemma v1_19_14 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_19_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_19_15 : F 1 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_19_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_19_19 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_19_19]; simp only [v0_19_19]

lemma v1_19_22 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_19_22]; simp only [v0_22_6, v0_22_22]

lemma v1_19_23 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_19_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_19_25 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_19_25]; simp only [v0_25_25]

lemma v1_19_27 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_19_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_19_28 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_19_28]; simp only [v0_28_12, v0_28_28]

lemma v1_19_29 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_19_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_19_30 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_19_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_19_31 : F 1 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_19_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_22_6 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_22_6]; simp only [v0_6_6]

lemma v1_22_7 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_22_7]; simp only [v0_7_6, v0_7_7]

lemma v1_22_12 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_22_12]; simp only [v0_12_12]

lemma v1_22_13 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_22_13]; simp only [v0_13_12, v0_13_13]

lemma v1_22_14 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_22_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_22_15 : F 1 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_22_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_22_19 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_22_19]; simp only [v0_19_19]

lemma v1_22_22 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_22_22]; simp only [v0_22_6, v0_22_22]

lemma v1_22_23 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_22_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_22_25 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_22_25]; simp only [v0_25_25]

lemma v1_22_27 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_22_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_22_28 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_22_28]; simp only [v0_28_12, v0_28_28]

lemma v1_22_29 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_22_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_22_30 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_22_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_22_31 : F 1 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_22_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_23_6 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_23_6]; simp only [v0_6_6]

lemma v1_23_7 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_23_7]; simp only [v0_7_6, v0_7_7]

lemma v1_23_12 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_23_12]; simp only [v0_12_12]

lemma v1_23_13 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_23_13]; simp only [v0_13_12, v0_13_13]

lemma v1_23_14 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_23_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_23_15 : F 1 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_23_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_23_19 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_23_19]; simp only [v0_19_19]

lemma v1_23_22 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_23_22]; simp only [v0_22_6, v0_22_22]

lemma v1_23_23 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_23_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_23_25 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_23_25]; simp only [v0_25_25]

lemma v1_23_27 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_23_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_23_28 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_23_28]; simp only [v0_28_12, v0_28_28]

lemma v1_23_29 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_23_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_23_30 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_23_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_23_31 : F 1 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_23_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_25_6 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_25_6]; simp only [v0_6_6]

lemma v1_25_7 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_25_7]; simp only [v0_7_6, v0_7_7]

lemma v1_25_12 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_25_12]; simp only [v0_12_12]

lemma v1_25_13 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_25_13]; simp only [v0_13_12, v0_13_13]

lemma v1_25_14 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_25_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_25_15 : F 1 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_25_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_25_19 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_25_19]; simp only [v0_19_19]

lemma v1_25_22 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_25_22]; simp only [v0_22_6, v0_22_22]

lemma v1_25_23 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_25_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_25_25 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_25_25]; simp only [v0_25_25]

lemma v1_25_27 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_25_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_25_28 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_25_28]; simp only [v0_28_12, v0_28_28]

lemma v1_25_29 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_25_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_25_30 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_25_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_25_31 : F 1 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_25_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_27_6 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_27_6]; simp only [v0_6_6]

lemma v1_27_7 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_27_7]; simp only [v0_7_6, v0_7_7]

lemma v1_27_12 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_27_12]; simp only [v0_12_12]

lemma v1_27_13 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_27_13]; simp only [v0_13_12, v0_13_13]

lemma v1_27_14 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_27_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_27_15 : F 1 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_27_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_27_19 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_27_19]; simp only [v0_19_19]

lemma v1_27_22 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_27_22]; simp only [v0_22_6, v0_22_22]

lemma v1_27_23 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_27_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_27_25 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_27_25]; simp only [v0_25_25]

lemma v1_27_27 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_27_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_27_28 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_27_28]; simp only [v0_28_12, v0_28_28]

lemma v1_27_29 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_27_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_27_30 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_27_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_27_31 : F 1 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_27_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_28_6 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_28_6]; simp only [v0_6_6]

lemma v1_28_7 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_28_7]; simp only [v0_7_6, v0_7_7]

lemma v1_28_12 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_28_12]; simp only [v0_12_12]

lemma v1_28_13 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_28_13]; simp only [v0_13_12, v0_13_13]

lemma v1_28_14 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_28_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_28_15 : F 1 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_28_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_28_19 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_28_19]; simp only [v0_19_19]

lemma v1_28_22 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_28_22]; simp only [v0_22_6, v0_22_22]

lemma v1_28_23 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_28_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_28_25 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_28_25]; simp only [v0_25_25]

lemma v1_28_27 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_28_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_28_28 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_28_28]; simp only [v0_28_12, v0_28_28]

lemma v1_28_29 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_28_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_28_30 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_28_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_28_31 : F 1 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_28_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_29_6 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_29_6]; simp only [v0_6_6]

lemma v1_29_7 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_29_7]; simp only [v0_7_6, v0_7_7]

lemma v1_29_12 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_29_12]; simp only [v0_12_12]

lemma v1_29_13 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_29_13]; simp only [v0_13_12, v0_13_13]

lemma v1_29_14 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_29_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_29_15 : F 1 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_29_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_29_19 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_29_19]; simp only [v0_19_19]

lemma v1_29_22 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_29_22]; simp only [v0_22_6, v0_22_22]

lemma v1_29_23 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_29_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_29_25 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_29_25]; simp only [v0_25_25]

lemma v1_29_27 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_29_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_29_28 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_29_28]; simp only [v0_28_12, v0_28_28]

lemma v1_29_29 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_29_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_29_30 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_29_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_29_31 : F 1 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_29_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_30_6 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_30_6]; simp only [v0_6_6]

lemma v1_30_7 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_30_7]; simp only [v0_7_6, v0_7_7]

lemma v1_30_12 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_30_12]; simp only [v0_12_12]

lemma v1_30_13 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_30_13]; simp only [v0_13_12, v0_13_13]

lemma v1_30_14 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_30_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_30_15 : F 1 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_30_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_30_19 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_30_19]; simp only [v0_19_19]

lemma v1_30_22 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_30_22]; simp only [v0_22_6, v0_22_22]

lemma v1_30_23 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_30_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_30_25 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_30_25]; simp only [v0_25_25]

lemma v1_30_27 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_30_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_30_28 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_30_28]; simp only [v0_28_12, v0_28_28]

lemma v1_30_29 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_30_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_30_30 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_30_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_30_31 : F 1 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_30_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v1_31_6 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_31_6]; simp only [v0_6_6]

lemma v1_31_7 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 2 := by
  rw [st_31_7]; simp only [v0_7_6, v0_7_7]

lemma v1_31_12 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_31_12]; simp only [v0_12_12]

lemma v1_31_13 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 2 := by
  rw [st_31_13]; simp only [v0_13_12, v0_13_13]

lemma v1_31_14 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 3 := by
  rw [st_31_14]; simp only [v0_14_6, v0_14_12, v0_14_14]

lemma v1_31_15 : F 1 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 6 := by
  rw [st_31_15]; simp only [v0_15_6, v0_15_7, v0_15_12, v0_15_13, v0_15_14, v0_15_15]

lemma v1_31_19 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_31_19]; simp only [v0_19_19]

lemma v1_31_22 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 2 := by
  rw [st_31_22]; simp only [v0_22_6, v0_22_22]

lemma v1_31_23 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 5 := by
  rw [st_31_23]; simp only [v0_23_6, v0_23_7, v0_23_19, v0_23_22, v0_23_23]

lemma v1_31_25 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_31_25]; simp only [v0_25_25]

lemma v1_31_27 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 3 := by
  rw [st_31_27]; simp only [v0_27_19, v0_27_25, v0_27_27]

lemma v1_31_28 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 2 := by
  rw [st_31_28]; simp only [v0_28_12, v0_28_28]

lemma v1_31_29 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 5 := by
  rw [st_31_29]; simp only [v0_29_12, v0_29_13, v0_29_25, v0_29_28, v0_29_29]

lemma v1_31_30 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 6 := by
  rw [st_31_30]; simp only [v0_30_6, v0_30_12, v0_30_14, v0_30_22, v0_30_28, v0_30_30]

lemma v1_31_31 : F 1 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 15 := by
  rw [st_31_31]; simp only [v0_31_6, v0_31_7, v0_31_12, v0_31_13, v0_31_14, v0_31_15, v0_31_19, v0_31_22, v0_31_23, v0_31_25, v0_31_27, v0_31_28, v0_31_29, v0_31_30, v0_31_31]

lemma v2_n_6 : F 2 none ![0, 0, 1, 1, 0] = 55 := by
  rw [st_n_6]; simp only [v1_6_6, v1_6_7, v1_6_12, v1_6_13, v1_6_14, v1_6_15, v1_6_19, v1_6_22, v1_6_23, v1_6_25, v1_6_27, v1_6_28, v1_6_29, v1_6_30, v1_6_31]

lemma v2_n_7 : F 2 none ![0, 0, 1, 1, 1] = 55 := by
  rw [st_n_7]; simp only [v1_7_6, v1_7_7, v1_7_12, v1_7_13, v1_7_14, v1_7_15, v1_7_19, v1_7_22, v1_7_23, v1_7_25, v1_7_27, v1_7_28, v1_7_29, v1_7_30, v1_7_31]

lemma v2_n_12 : F 2 none ![0, 1, 1, 0, 0] = 55 := by
  rw [st_n_12]; simp only [v1_12_6, v1_12_7, v1_12_12, v1_12_13, v1_12_14, v1_12_15, v1_12_19, v1_12_22, v1_12_23, v1_12_25, v1_12_27, v1_12_28, v1_12_29, v1_12_30, v1_12_31]

lemma v2_n_13 : F 2 none ![0, 1, 1, 0, 1] = 55 := by
  rw [st_n_13]; simp only [v1_13_6, v1_13_7, v1_13_12, v1_13_13, v1_13_14, v1_13_15, v1_13_19, v1_13_22, v1_13_23, v1_13_25, v1_13_27, v1_13_28, v1_13_29, v1_13_30, v1_13_31]

lemma v2_n_14 : F 2 none ![0, 1, 1, 1, 0] = 55 := by
  rw [st_n_14]; simp only [v1_14_6, v1_14_7, v1_14_12, v1_14_13, v1_14_14, v1_14_15, v1_14_19, v1_14_22, v1_14_23, v1_14_25, v1_14_27, v1_14_28, v1_14_29, v1_14_30, v1_14_31]

lemma v2_n_15 : F 2 none ![0, 1, 1, 1, 1] = 55 := by
  rw [st_n_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15, v1_15_19, v1_15_22, v1_15_23, v1_15_25, v1_15_27, v1_15_28, v1_15_29, v1_15_30, v1_15_31]

lemma v2_n_19 : F 2 none ![1, 0, 0, 1, 1] = 55 := by
  rw [st_n_19]; simp only [v1_19_6, v1_19_7, v1_19_12, v1_19_13, v1_19_14, v1_19_15, v1_19_19, v1_19_22, v1_19_23, v1_19_25, v1_19_27, v1_19_28, v1_19_29, v1_19_30, v1_19_31]

lemma v2_n_22 : F 2 none ![1, 0, 1, 1, 0] = 55 := by
  rw [st_n_22]; simp only [v1_22_6, v1_22_7, v1_22_12, v1_22_13, v1_22_14, v1_22_15, v1_22_19, v1_22_22, v1_22_23, v1_22_25, v1_22_27, v1_22_28, v1_22_29, v1_22_30, v1_22_31]

lemma v2_n_23 : F 2 none ![1, 0, 1, 1, 1] = 55 := by
  rw [st_n_23]; simp only [v1_23_6, v1_23_7, v1_23_12, v1_23_13, v1_23_14, v1_23_15, v1_23_19, v1_23_22, v1_23_23, v1_23_25, v1_23_27, v1_23_28, v1_23_29, v1_23_30, v1_23_31]

lemma v2_n_25 : F 2 none ![1, 1, 0, 0, 1] = 55 := by
  rw [st_n_25]; simp only [v1_25_6, v1_25_7, v1_25_12, v1_25_13, v1_25_14, v1_25_15, v1_25_19, v1_25_22, v1_25_23, v1_25_25, v1_25_27, v1_25_28, v1_25_29, v1_25_30, v1_25_31]

lemma v2_n_27 : F 2 none ![1, 1, 0, 1, 1] = 55 := by
  rw [st_n_27]; simp only [v1_27_6, v1_27_7, v1_27_12, v1_27_13, v1_27_14, v1_27_15, v1_27_19, v1_27_22, v1_27_23, v1_27_25, v1_27_27, v1_27_28, v1_27_29, v1_27_30, v1_27_31]

lemma v2_n_28 : F 2 none ![1, 1, 1, 0, 0] = 55 := by
  rw [st_n_28]; simp only [v1_28_6, v1_28_7, v1_28_12, v1_28_13, v1_28_14, v1_28_15, v1_28_19, v1_28_22, v1_28_23, v1_28_25, v1_28_27, v1_28_28, v1_28_29, v1_28_30, v1_28_31]

lemma v2_n_29 : F 2 none ![1, 1, 1, 0, 1] = 55 := by
  rw [st_n_29]; simp only [v1_29_6, v1_29_7, v1_29_12, v1_29_13, v1_29_14, v1_29_15, v1_29_19, v1_29_22, v1_29_23, v1_29_25, v1_29_27, v1_29_28, v1_29_29, v1_29_30, v1_29_31]

lemma v2_n_30 : F 2 none ![1, 1, 1, 1, 0] = 55 := by
  rw [st_n_30]; simp only [v1_30_6, v1_30_7, v1_30_12, v1_30_13, v1_30_14, v1_30_15, v1_30_19, v1_30_22, v1_30_23, v1_30_25, v1_30_27, v1_30_28, v1_30_29, v1_30_30, v1_30_31]

lemma v2_n_31 : F 2 none ![1, 1, 1, 1, 1] = 55 := by
  rw [st_n_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_6_6 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_6_6]; simp only [v1_6_6]

lemma v2_6_7 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_6_7]; simp only [v1_7_6, v1_7_7]

lemma v2_6_12 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_6_12]; simp only [v1_12_12]

lemma v2_6_13 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_6_13]; simp only [v1_13_12, v1_13_13]

lemma v2_6_14 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_6_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_6_15 : F 2 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_6_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_6_19 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_6_19]; simp only [v1_19_19]

lemma v2_6_22 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_6_22]; simp only [v1_22_6, v1_22_22]

lemma v2_6_23 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_6_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_6_25 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_6_25]; simp only [v1_25_25]

lemma v2_6_27 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_6_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_6_28 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_6_28]; simp only [v1_28_12, v1_28_28]

lemma v2_6_29 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_6_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_6_30 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_6_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_6_31 : F 2 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_6_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_7_6 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_7_6]; simp only [v1_6_6]

lemma v2_7_7 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_7_7]; simp only [v1_7_6, v1_7_7]

lemma v2_7_12 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_7_12]; simp only [v1_12_12]

lemma v2_7_13 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_7_13]; simp only [v1_13_12, v1_13_13]

lemma v2_7_14 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_7_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_7_15 : F 2 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_7_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_7_19 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_7_19]; simp only [v1_19_19]

lemma v2_7_22 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_7_22]; simp only [v1_22_6, v1_22_22]

lemma v2_7_23 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_7_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_7_25 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_7_25]; simp only [v1_25_25]

lemma v2_7_27 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_7_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_7_28 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_7_28]; simp only [v1_28_12, v1_28_28]

lemma v2_7_29 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_7_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_7_30 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_7_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_7_31 : F 2 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_7_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_12_6 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_12_6]; simp only [v1_6_6]

lemma v2_12_7 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_12_7]; simp only [v1_7_6, v1_7_7]

lemma v2_12_12 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_12_12]; simp only [v1_12_12]

lemma v2_12_13 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_12_13]; simp only [v1_13_12, v1_13_13]

lemma v2_12_14 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_12_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_12_15 : F 2 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_12_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_12_19 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_12_19]; simp only [v1_19_19]

lemma v2_12_22 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_12_22]; simp only [v1_22_6, v1_22_22]

lemma v2_12_23 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_12_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_12_25 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_12_25]; simp only [v1_25_25]

lemma v2_12_27 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_12_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_12_28 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_12_28]; simp only [v1_28_12, v1_28_28]

lemma v2_12_29 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_12_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_12_30 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_12_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_12_31 : F 2 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_12_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_13_6 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_13_6]; simp only [v1_6_6]

lemma v2_13_7 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_13_7]; simp only [v1_7_6, v1_7_7]

lemma v2_13_12 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_13_12]; simp only [v1_12_12]

lemma v2_13_13 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_13_13]; simp only [v1_13_12, v1_13_13]

lemma v2_13_14 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_13_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_13_15 : F 2 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_13_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_13_19 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_13_19]; simp only [v1_19_19]

lemma v2_13_22 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_13_22]; simp only [v1_22_6, v1_22_22]

lemma v2_13_23 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_13_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_13_25 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_13_25]; simp only [v1_25_25]

lemma v2_13_27 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_13_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_13_28 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_13_28]; simp only [v1_28_12, v1_28_28]

lemma v2_13_29 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_13_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_13_30 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_13_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_13_31 : F 2 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_13_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_14_6 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_14_6]; simp only [v1_6_6]

lemma v2_14_7 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_14_7]; simp only [v1_7_6, v1_7_7]

lemma v2_14_12 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_14_12]; simp only [v1_12_12]

lemma v2_14_13 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_14_13]; simp only [v1_13_12, v1_13_13]

lemma v2_14_14 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_14_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_14_15 : F 2 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_14_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_14_19 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_14_19]; simp only [v1_19_19]

lemma v2_14_22 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_14_22]; simp only [v1_22_6, v1_22_22]

lemma v2_14_23 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_14_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_14_25 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_14_25]; simp only [v1_25_25]

lemma v2_14_27 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_14_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_14_28 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_14_28]; simp only [v1_28_12, v1_28_28]

lemma v2_14_29 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_14_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_14_30 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_14_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_14_31 : F 2 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_14_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_15_6 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_15_6]; simp only [v1_6_6]

lemma v2_15_7 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_15_7]; simp only [v1_7_6, v1_7_7]

lemma v2_15_12 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_15_12]; simp only [v1_12_12]

lemma v2_15_13 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_15_13]; simp only [v1_13_12, v1_13_13]

lemma v2_15_14 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_15_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_15_15 : F 2 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_15_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_15_19 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_15_19]; simp only [v1_19_19]

lemma v2_15_22 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_15_22]; simp only [v1_22_6, v1_22_22]

lemma v2_15_23 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_15_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_15_25 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_15_25]; simp only [v1_25_25]

lemma v2_15_27 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_15_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_15_28 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_15_28]; simp only [v1_28_12, v1_28_28]

lemma v2_15_29 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_15_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_15_30 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_15_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_15_31 : F 2 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_15_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_19_6 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_19_6]; simp only [v1_6_6]

lemma v2_19_7 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_19_7]; simp only [v1_7_6, v1_7_7]

lemma v2_19_12 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_19_12]; simp only [v1_12_12]

lemma v2_19_13 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_19_13]; simp only [v1_13_12, v1_13_13]

lemma v2_19_14 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_19_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_19_15 : F 2 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_19_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_19_19 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_19_19]; simp only [v1_19_19]

lemma v2_19_22 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_19_22]; simp only [v1_22_6, v1_22_22]

lemma v2_19_23 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_19_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_19_25 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_19_25]; simp only [v1_25_25]

lemma v2_19_27 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_19_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_19_28 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_19_28]; simp only [v1_28_12, v1_28_28]

lemma v2_19_29 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_19_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_19_30 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_19_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_19_31 : F 2 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_19_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_22_6 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_22_6]; simp only [v1_6_6]

lemma v2_22_7 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_22_7]; simp only [v1_7_6, v1_7_7]

lemma v2_22_12 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_22_12]; simp only [v1_12_12]

lemma v2_22_13 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_22_13]; simp only [v1_13_12, v1_13_13]

lemma v2_22_14 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_22_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_22_15 : F 2 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_22_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_22_19 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_22_19]; simp only [v1_19_19]

lemma v2_22_22 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_22_22]; simp only [v1_22_6, v1_22_22]

lemma v2_22_23 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_22_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_22_25 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_22_25]; simp only [v1_25_25]

lemma v2_22_27 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_22_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_22_28 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_22_28]; simp only [v1_28_12, v1_28_28]

lemma v2_22_29 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_22_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_22_30 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_22_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_22_31 : F 2 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_22_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_23_6 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_23_6]; simp only [v1_6_6]

lemma v2_23_7 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_23_7]; simp only [v1_7_6, v1_7_7]

lemma v2_23_12 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_23_12]; simp only [v1_12_12]

lemma v2_23_13 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_23_13]; simp only [v1_13_12, v1_13_13]

lemma v2_23_14 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_23_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_23_15 : F 2 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_23_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_23_19 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_23_19]; simp only [v1_19_19]

lemma v2_23_22 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_23_22]; simp only [v1_22_6, v1_22_22]

lemma v2_23_23 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_23_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_23_25 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_23_25]; simp only [v1_25_25]

lemma v2_23_27 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_23_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_23_28 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_23_28]; simp only [v1_28_12, v1_28_28]

lemma v2_23_29 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_23_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_23_30 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_23_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_23_31 : F 2 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_23_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_25_6 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_25_6]; simp only [v1_6_6]

lemma v2_25_7 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_25_7]; simp only [v1_7_6, v1_7_7]

lemma v2_25_12 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_25_12]; simp only [v1_12_12]

lemma v2_25_13 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_25_13]; simp only [v1_13_12, v1_13_13]

lemma v2_25_14 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_25_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_25_15 : F 2 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_25_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_25_19 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_25_19]; simp only [v1_19_19]

lemma v2_25_22 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_25_22]; simp only [v1_22_6, v1_22_22]

lemma v2_25_23 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_25_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_25_25 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_25_25]; simp only [v1_25_25]

lemma v2_25_27 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_25_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_25_28 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_25_28]; simp only [v1_28_12, v1_28_28]

lemma v2_25_29 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_25_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_25_30 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_25_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_25_31 : F 2 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_25_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_27_6 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_27_6]; simp only [v1_6_6]

lemma v2_27_7 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_27_7]; simp only [v1_7_6, v1_7_7]

lemma v2_27_12 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_27_12]; simp only [v1_12_12]

lemma v2_27_13 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_27_13]; simp only [v1_13_12, v1_13_13]

lemma v2_27_14 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_27_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_27_15 : F 2 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_27_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_27_19 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_27_19]; simp only [v1_19_19]

lemma v2_27_22 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_27_22]; simp only [v1_22_6, v1_22_22]

lemma v2_27_23 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_27_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_27_25 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_27_25]; simp only [v1_25_25]

lemma v2_27_27 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_27_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_27_28 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_27_28]; simp only [v1_28_12, v1_28_28]

lemma v2_27_29 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_27_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_27_30 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_27_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_27_31 : F 2 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_27_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_28_6 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_28_6]; simp only [v1_6_6]

lemma v2_28_7 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_28_7]; simp only [v1_7_6, v1_7_7]

lemma v2_28_12 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_28_12]; simp only [v1_12_12]

lemma v2_28_13 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_28_13]; simp only [v1_13_12, v1_13_13]

lemma v2_28_14 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_28_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_28_15 : F 2 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_28_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_28_19 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_28_19]; simp only [v1_19_19]

lemma v2_28_22 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_28_22]; simp only [v1_22_6, v1_22_22]

lemma v2_28_23 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_28_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_28_25 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_28_25]; simp only [v1_25_25]

lemma v2_28_27 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_28_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_28_28 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_28_28]; simp only [v1_28_12, v1_28_28]

lemma v2_28_29 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_28_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_28_30 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_28_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_28_31 : F 2 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_28_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_29_6 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_29_6]; simp only [v1_6_6]

lemma v2_29_7 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_29_7]; simp only [v1_7_6, v1_7_7]

lemma v2_29_12 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_29_12]; simp only [v1_12_12]

lemma v2_29_13 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_29_13]; simp only [v1_13_12, v1_13_13]

lemma v2_29_14 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_29_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_29_15 : F 2 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_29_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_29_19 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_29_19]; simp only [v1_19_19]

lemma v2_29_22 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_29_22]; simp only [v1_22_6, v1_22_22]

lemma v2_29_23 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_29_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_29_25 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_29_25]; simp only [v1_25_25]

lemma v2_29_27 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_29_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_29_28 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_29_28]; simp only [v1_28_12, v1_28_28]

lemma v2_29_29 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_29_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_29_30 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_29_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_29_31 : F 2 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_29_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_30_6 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_30_6]; simp only [v1_6_6]

lemma v2_30_7 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_30_7]; simp only [v1_7_6, v1_7_7]

lemma v2_30_12 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_30_12]; simp only [v1_12_12]

lemma v2_30_13 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_30_13]; simp only [v1_13_12, v1_13_13]

lemma v2_30_14 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_30_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_30_15 : F 2 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_30_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_30_19 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_30_19]; simp only [v1_19_19]

lemma v2_30_22 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_30_22]; simp only [v1_22_6, v1_22_22]

lemma v2_30_23 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_30_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_30_25 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_30_25]; simp only [v1_25_25]

lemma v2_30_27 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_30_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_30_28 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_30_28]; simp only [v1_28_12, v1_28_28]

lemma v2_30_29 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_30_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_30_30 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_30_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_30_31 : F 2 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_30_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v2_31_6 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_31_6]; simp only [v1_6_6]

lemma v2_31_7 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 3 := by
  rw [st_31_7]; simp only [v1_7_6, v1_7_7]

lemma v2_31_12 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_31_12]; simp only [v1_12_12]

lemma v2_31_13 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 3 := by
  rw [st_31_13]; simp only [v1_13_12, v1_13_13]

lemma v2_31_14 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 5 := by
  rw [st_31_14]; simp only [v1_14_6, v1_14_12, v1_14_14]

lemma v2_31_15 : F 2 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 15 := by
  rw [st_31_15]; simp only [v1_15_6, v1_15_7, v1_15_12, v1_15_13, v1_15_14, v1_15_15]

lemma v2_31_19 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_31_19]; simp only [v1_19_19]

lemma v2_31_22 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 3 := by
  rw [st_31_22]; simp only [v1_22_6, v1_22_22]

lemma v2_31_23 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 11 := by
  rw [st_31_23]; simp only [v1_23_6, v1_23_7, v1_23_19, v1_23_22, v1_23_23]

lemma v2_31_25 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_31_25]; simp only [v1_25_25]

lemma v2_31_27 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 5 := by
  rw [st_31_27]; simp only [v1_27_19, v1_27_25, v1_27_27]

lemma v2_31_28 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 3 := by
  rw [st_31_28]; simp only [v1_28_12, v1_28_28]

lemma v2_31_29 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 11 := by
  rw [st_31_29]; simp only [v1_29_12, v1_29_13, v1_29_25, v1_29_28, v1_29_29]

lemma v2_31_30 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 15 := by
  rw [st_31_30]; simp only [v1_30_6, v1_30_12, v1_30_14, v1_30_22, v1_30_28, v1_30_30]

lemma v2_31_31 : F 2 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 55 := by
  rw [st_31_31]; simp only [v1_31_6, v1_31_7, v1_31_12, v1_31_13, v1_31_14, v1_31_15, v1_31_19, v1_31_22, v1_31_23, v1_31_25, v1_31_27, v1_31_28, v1_31_29, v1_31_30, v1_31_31]

lemma v3_n_6 : F 3 none ![0, 0, 1, 1, 0] = 133 := by
  rw [st_n_6]; simp only [v2_6_6, v2_6_7, v2_6_12, v2_6_13, v2_6_14, v2_6_15, v2_6_19, v2_6_22, v2_6_23, v2_6_25, v2_6_27, v2_6_28, v2_6_29, v2_6_30, v2_6_31]

lemma v3_n_7 : F 3 none ![0, 0, 1, 1, 1] = 133 := by
  rw [st_n_7]; simp only [v2_7_6, v2_7_7, v2_7_12, v2_7_13, v2_7_14, v2_7_15, v2_7_19, v2_7_22, v2_7_23, v2_7_25, v2_7_27, v2_7_28, v2_7_29, v2_7_30, v2_7_31]

lemma v3_n_12 : F 3 none ![0, 1, 1, 0, 0] = 133 := by
  rw [st_n_12]; simp only [v2_12_6, v2_12_7, v2_12_12, v2_12_13, v2_12_14, v2_12_15, v2_12_19, v2_12_22, v2_12_23, v2_12_25, v2_12_27, v2_12_28, v2_12_29, v2_12_30, v2_12_31]

lemma v3_n_13 : F 3 none ![0, 1, 1, 0, 1] = 133 := by
  rw [st_n_13]; simp only [v2_13_6, v2_13_7, v2_13_12, v2_13_13, v2_13_14, v2_13_15, v2_13_19, v2_13_22, v2_13_23, v2_13_25, v2_13_27, v2_13_28, v2_13_29, v2_13_30, v2_13_31]

lemma v3_n_14 : F 3 none ![0, 1, 1, 1, 0] = 133 := by
  rw [st_n_14]; simp only [v2_14_6, v2_14_7, v2_14_12, v2_14_13, v2_14_14, v2_14_15, v2_14_19, v2_14_22, v2_14_23, v2_14_25, v2_14_27, v2_14_28, v2_14_29, v2_14_30, v2_14_31]

lemma v3_n_15 : F 3 none ![0, 1, 1, 1, 1] = 133 := by
  rw [st_n_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15, v2_15_19, v2_15_22, v2_15_23, v2_15_25, v2_15_27, v2_15_28, v2_15_29, v2_15_30, v2_15_31]

lemma v3_n_19 : F 3 none ![1, 0, 0, 1, 1] = 133 := by
  rw [st_n_19]; simp only [v2_19_6, v2_19_7, v2_19_12, v2_19_13, v2_19_14, v2_19_15, v2_19_19, v2_19_22, v2_19_23, v2_19_25, v2_19_27, v2_19_28, v2_19_29, v2_19_30, v2_19_31]

lemma v3_n_22 : F 3 none ![1, 0, 1, 1, 0] = 133 := by
  rw [st_n_22]; simp only [v2_22_6, v2_22_7, v2_22_12, v2_22_13, v2_22_14, v2_22_15, v2_22_19, v2_22_22, v2_22_23, v2_22_25, v2_22_27, v2_22_28, v2_22_29, v2_22_30, v2_22_31]

lemma v3_n_23 : F 3 none ![1, 0, 1, 1, 1] = 133 := by
  rw [st_n_23]; simp only [v2_23_6, v2_23_7, v2_23_12, v2_23_13, v2_23_14, v2_23_15, v2_23_19, v2_23_22, v2_23_23, v2_23_25, v2_23_27, v2_23_28, v2_23_29, v2_23_30, v2_23_31]

lemma v3_n_25 : F 3 none ![1, 1, 0, 0, 1] = 133 := by
  rw [st_n_25]; simp only [v2_25_6, v2_25_7, v2_25_12, v2_25_13, v2_25_14, v2_25_15, v2_25_19, v2_25_22, v2_25_23, v2_25_25, v2_25_27, v2_25_28, v2_25_29, v2_25_30, v2_25_31]

lemma v3_n_27 : F 3 none ![1, 1, 0, 1, 1] = 133 := by
  rw [st_n_27]; simp only [v2_27_6, v2_27_7, v2_27_12, v2_27_13, v2_27_14, v2_27_15, v2_27_19, v2_27_22, v2_27_23, v2_27_25, v2_27_27, v2_27_28, v2_27_29, v2_27_30, v2_27_31]

lemma v3_n_28 : F 3 none ![1, 1, 1, 0, 0] = 133 := by
  rw [st_n_28]; simp only [v2_28_6, v2_28_7, v2_28_12, v2_28_13, v2_28_14, v2_28_15, v2_28_19, v2_28_22, v2_28_23, v2_28_25, v2_28_27, v2_28_28, v2_28_29, v2_28_30, v2_28_31]

lemma v3_n_29 : F 3 none ![1, 1, 1, 0, 1] = 133 := by
  rw [st_n_29]; simp only [v2_29_6, v2_29_7, v2_29_12, v2_29_13, v2_29_14, v2_29_15, v2_29_19, v2_29_22, v2_29_23, v2_29_25, v2_29_27, v2_29_28, v2_29_29, v2_29_30, v2_29_31]

lemma v3_n_30 : F 3 none ![1, 1, 1, 1, 0] = 133 := by
  rw [st_n_30]; simp only [v2_30_6, v2_30_7, v2_30_12, v2_30_13, v2_30_14, v2_30_15, v2_30_19, v2_30_22, v2_30_23, v2_30_25, v2_30_27, v2_30_28, v2_30_29, v2_30_30, v2_30_31]

lemma v3_n_31 : F 3 none ![1, 1, 1, 1, 1] = 133 := by
  rw [st_n_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_6_6 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_6_6]; simp only [v2_6_6]

lemma v3_6_7 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_6_7]; simp only [v2_7_6, v2_7_7]

lemma v3_6_12 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_6_12]; simp only [v2_12_12]

lemma v3_6_13 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_6_13]; simp only [v2_13_12, v2_13_13]

lemma v3_6_14 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_6_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_6_15 : F 3 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_6_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_6_19 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_6_19]; simp only [v2_19_19]

lemma v3_6_22 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_6_22]; simp only [v2_22_6, v2_22_22]

lemma v3_6_23 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_6_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_6_25 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_6_25]; simp only [v2_25_25]

lemma v3_6_27 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_6_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_6_28 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_6_28]; simp only [v2_28_12, v2_28_28]

lemma v3_6_29 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_6_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_6_30 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_6_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_6_31 : F 3 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_6_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_7_6 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_7_6]; simp only [v2_6_6]

lemma v3_7_7 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_7_7]; simp only [v2_7_6, v2_7_7]

lemma v3_7_12 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_7_12]; simp only [v2_12_12]

lemma v3_7_13 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_7_13]; simp only [v2_13_12, v2_13_13]

lemma v3_7_14 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_7_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_7_15 : F 3 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_7_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_7_19 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_7_19]; simp only [v2_19_19]

lemma v3_7_22 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_7_22]; simp only [v2_22_6, v2_22_22]

lemma v3_7_23 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_7_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_7_25 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_7_25]; simp only [v2_25_25]

lemma v3_7_27 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_7_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_7_28 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_7_28]; simp only [v2_28_12, v2_28_28]

lemma v3_7_29 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_7_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_7_30 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_7_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_7_31 : F 3 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_7_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_12_6 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_12_6]; simp only [v2_6_6]

lemma v3_12_7 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_12_7]; simp only [v2_7_6, v2_7_7]

lemma v3_12_12 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_12_12]; simp only [v2_12_12]

lemma v3_12_13 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_12_13]; simp only [v2_13_12, v2_13_13]

lemma v3_12_14 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_12_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_12_15 : F 3 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_12_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_12_19 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_12_19]; simp only [v2_19_19]

lemma v3_12_22 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_12_22]; simp only [v2_22_6, v2_22_22]

lemma v3_12_23 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_12_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_12_25 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_12_25]; simp only [v2_25_25]

lemma v3_12_27 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_12_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_12_28 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_12_28]; simp only [v2_28_12, v2_28_28]

lemma v3_12_29 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_12_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_12_30 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_12_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_12_31 : F 3 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_12_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_13_6 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_13_6]; simp only [v2_6_6]

lemma v3_13_7 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_13_7]; simp only [v2_7_6, v2_7_7]

lemma v3_13_12 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_13_12]; simp only [v2_12_12]

lemma v3_13_13 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_13_13]; simp only [v2_13_12, v2_13_13]

lemma v3_13_14 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_13_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_13_15 : F 3 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_13_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_13_19 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_13_19]; simp only [v2_19_19]

lemma v3_13_22 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_13_22]; simp only [v2_22_6, v2_22_22]

lemma v3_13_23 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_13_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_13_25 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_13_25]; simp only [v2_25_25]

lemma v3_13_27 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_13_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_13_28 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_13_28]; simp only [v2_28_12, v2_28_28]

lemma v3_13_29 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_13_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_13_30 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_13_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_13_31 : F 3 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_13_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_14_6 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_14_6]; simp only [v2_6_6]

lemma v3_14_7 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_14_7]; simp only [v2_7_6, v2_7_7]

lemma v3_14_12 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_14_12]; simp only [v2_12_12]

lemma v3_14_13 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_14_13]; simp only [v2_13_12, v2_13_13]

lemma v3_14_14 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_14_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_14_15 : F 3 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_14_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_14_19 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_14_19]; simp only [v2_19_19]

lemma v3_14_22 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_14_22]; simp only [v2_22_6, v2_22_22]

lemma v3_14_23 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_14_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_14_25 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_14_25]; simp only [v2_25_25]

lemma v3_14_27 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_14_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_14_28 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_14_28]; simp only [v2_28_12, v2_28_28]

lemma v3_14_29 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_14_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_14_30 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_14_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_14_31 : F 3 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_14_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_15_6 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_15_6]; simp only [v2_6_6]

lemma v3_15_7 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_15_7]; simp only [v2_7_6, v2_7_7]

lemma v3_15_12 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_15_12]; simp only [v2_12_12]

lemma v3_15_13 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_15_13]; simp only [v2_13_12, v2_13_13]

lemma v3_15_14 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_15_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_15_15 : F 3 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_15_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_15_19 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_15_19]; simp only [v2_19_19]

lemma v3_15_22 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_15_22]; simp only [v2_22_6, v2_22_22]

lemma v3_15_23 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_15_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_15_25 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_15_25]; simp only [v2_25_25]

lemma v3_15_27 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_15_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_15_28 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_15_28]; simp only [v2_28_12, v2_28_28]

lemma v3_15_29 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_15_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_15_30 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_15_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_15_31 : F 3 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_15_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_19_6 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_19_6]; simp only [v2_6_6]

lemma v3_19_7 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_19_7]; simp only [v2_7_6, v2_7_7]

lemma v3_19_12 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_19_12]; simp only [v2_12_12]

lemma v3_19_13 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_19_13]; simp only [v2_13_12, v2_13_13]

lemma v3_19_14 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_19_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_19_15 : F 3 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_19_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_19_19 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_19_19]; simp only [v2_19_19]

lemma v3_19_22 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_19_22]; simp only [v2_22_6, v2_22_22]

lemma v3_19_23 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_19_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_19_25 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_19_25]; simp only [v2_25_25]

lemma v3_19_27 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_19_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_19_28 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_19_28]; simp only [v2_28_12, v2_28_28]

lemma v3_19_29 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_19_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_19_30 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_19_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_19_31 : F 3 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_19_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_22_6 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_22_6]; simp only [v2_6_6]

lemma v3_22_7 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_22_7]; simp only [v2_7_6, v2_7_7]

lemma v3_22_12 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_22_12]; simp only [v2_12_12]

lemma v3_22_13 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_22_13]; simp only [v2_13_12, v2_13_13]

lemma v3_22_14 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_22_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_22_15 : F 3 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_22_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_22_19 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_22_19]; simp only [v2_19_19]

lemma v3_22_22 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_22_22]; simp only [v2_22_6, v2_22_22]

lemma v3_22_23 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_22_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_22_25 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_22_25]; simp only [v2_25_25]

lemma v3_22_27 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_22_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_22_28 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_22_28]; simp only [v2_28_12, v2_28_28]

lemma v3_22_29 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_22_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_22_30 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_22_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_22_31 : F 3 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_22_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_23_6 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_23_6]; simp only [v2_6_6]

lemma v3_23_7 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_23_7]; simp only [v2_7_6, v2_7_7]

lemma v3_23_12 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_23_12]; simp only [v2_12_12]

lemma v3_23_13 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_23_13]; simp only [v2_13_12, v2_13_13]

lemma v3_23_14 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_23_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_23_15 : F 3 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_23_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_23_19 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_23_19]; simp only [v2_19_19]

lemma v3_23_22 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_23_22]; simp only [v2_22_6, v2_22_22]

lemma v3_23_23 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_23_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_23_25 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_23_25]; simp only [v2_25_25]

lemma v3_23_27 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_23_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_23_28 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_23_28]; simp only [v2_28_12, v2_28_28]

lemma v3_23_29 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_23_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_23_30 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_23_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_23_31 : F 3 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_23_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_25_6 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_25_6]; simp only [v2_6_6]

lemma v3_25_7 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_25_7]; simp only [v2_7_6, v2_7_7]

lemma v3_25_12 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_25_12]; simp only [v2_12_12]

lemma v3_25_13 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_25_13]; simp only [v2_13_12, v2_13_13]

lemma v3_25_14 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_25_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_25_15 : F 3 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_25_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_25_19 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_25_19]; simp only [v2_19_19]

lemma v3_25_22 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_25_22]; simp only [v2_22_6, v2_22_22]

lemma v3_25_23 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_25_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_25_25 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_25_25]; simp only [v2_25_25]

lemma v3_25_27 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_25_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_25_28 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_25_28]; simp only [v2_28_12, v2_28_28]

lemma v3_25_29 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_25_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_25_30 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_25_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_25_31 : F 3 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_25_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_27_6 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_27_6]; simp only [v2_6_6]

lemma v3_27_7 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_27_7]; simp only [v2_7_6, v2_7_7]

lemma v3_27_12 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_27_12]; simp only [v2_12_12]

lemma v3_27_13 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_27_13]; simp only [v2_13_12, v2_13_13]

lemma v3_27_14 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_27_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_27_15 : F 3 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_27_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_27_19 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_27_19]; simp only [v2_19_19]

lemma v3_27_22 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_27_22]; simp only [v2_22_6, v2_22_22]

lemma v3_27_23 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_27_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_27_25 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_27_25]; simp only [v2_25_25]

lemma v3_27_27 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_27_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_27_28 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_27_28]; simp only [v2_28_12, v2_28_28]

lemma v3_27_29 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_27_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_27_30 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_27_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_27_31 : F 3 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_27_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_28_6 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_28_6]; simp only [v2_6_6]

lemma v3_28_7 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_28_7]; simp only [v2_7_6, v2_7_7]

lemma v3_28_12 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_28_12]; simp only [v2_12_12]

lemma v3_28_13 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_28_13]; simp only [v2_13_12, v2_13_13]

lemma v3_28_14 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_28_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_28_15 : F 3 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_28_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_28_19 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_28_19]; simp only [v2_19_19]

lemma v3_28_22 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_28_22]; simp only [v2_22_6, v2_22_22]

lemma v3_28_23 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_28_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_28_25 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_28_25]; simp only [v2_25_25]

lemma v3_28_27 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_28_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_28_28 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_28_28]; simp only [v2_28_12, v2_28_28]

lemma v3_28_29 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_28_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_28_30 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_28_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_28_31 : F 3 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_28_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_29_6 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_29_6]; simp only [v2_6_6]

lemma v3_29_7 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_29_7]; simp only [v2_7_6, v2_7_7]

lemma v3_29_12 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_29_12]; simp only [v2_12_12]

lemma v3_29_13 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_29_13]; simp only [v2_13_12, v2_13_13]

lemma v3_29_14 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_29_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_29_15 : F 3 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_29_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_29_19 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_29_19]; simp only [v2_19_19]

lemma v3_29_22 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_29_22]; simp only [v2_22_6, v2_22_22]

lemma v3_29_23 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_29_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_29_25 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_29_25]; simp only [v2_25_25]

lemma v3_29_27 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_29_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_29_28 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_29_28]; simp only [v2_28_12, v2_28_28]

lemma v3_29_29 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_29_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_29_30 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_29_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_29_31 : F 3 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_29_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_30_6 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_30_6]; simp only [v2_6_6]

lemma v3_30_7 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_30_7]; simp only [v2_7_6, v2_7_7]

lemma v3_30_12 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_30_12]; simp only [v2_12_12]

lemma v3_30_13 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_30_13]; simp only [v2_13_12, v2_13_13]

lemma v3_30_14 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_30_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_30_15 : F 3 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_30_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_30_19 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_30_19]; simp only [v2_19_19]

lemma v3_30_22 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_30_22]; simp only [v2_22_6, v2_22_22]

lemma v3_30_23 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_30_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_30_25 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_30_25]; simp only [v2_25_25]

lemma v3_30_27 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_30_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_30_28 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_30_28]; simp only [v2_28_12, v2_28_28]

lemma v3_30_29 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_30_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_30_30 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_30_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_30_31 : F 3 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_30_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v3_31_6 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_31_6]; simp only [v2_6_6]

lemma v3_31_7 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 4 := by
  rw [st_31_7]; simp only [v2_7_6, v2_7_7]

lemma v3_31_12 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_31_12]; simp only [v2_12_12]

lemma v3_31_13 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 4 := by
  rw [st_31_13]; simp only [v2_13_12, v2_13_13]

lemma v3_31_14 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 7 := by
  rw [st_31_14]; simp only [v2_14_6, v2_14_12, v2_14_14]

lemma v3_31_15 : F 3 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 28 := by
  rw [st_31_15]; simp only [v2_15_6, v2_15_7, v2_15_12, v2_15_13, v2_15_14, v2_15_15]

lemma v3_31_19 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_31_19]; simp only [v2_19_19]

lemma v3_31_22 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 4 := by
  rw [st_31_22]; simp only [v2_22_6, v2_22_22]

lemma v3_31_23 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 19 := by
  rw [st_31_23]; simp only [v2_23_6, v2_23_7, v2_23_19, v2_23_22, v2_23_23]

lemma v3_31_25 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_31_25]; simp only [v2_25_25]

lemma v3_31_27 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 7 := by
  rw [st_31_27]; simp only [v2_27_19, v2_27_25, v2_27_27]

lemma v3_31_28 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 4 := by
  rw [st_31_28]; simp only [v2_28_12, v2_28_28]

lemma v3_31_29 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 19 := by
  rw [st_31_29]; simp only [v2_29_12, v2_29_13, v2_29_25, v2_29_28, v2_29_29]

lemma v3_31_30 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 28 := by
  rw [st_31_30]; simp only [v2_30_6, v2_30_12, v2_30_14, v2_30_22, v2_30_28, v2_30_30]

lemma v3_31_31 : F 3 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 133 := by
  rw [st_31_31]; simp only [v2_31_6, v2_31_7, v2_31_12, v2_31_13, v2_31_14, v2_31_15, v2_31_19, v2_31_22, v2_31_23, v2_31_25, v2_31_27, v2_31_28, v2_31_29, v2_31_30, v2_31_31]

lemma v4_n_6 : F 4 none ![0, 0, 1, 1, 0] = 261 := by
  rw [st_n_6]; simp only [v3_6_6, v3_6_7, v3_6_12, v3_6_13, v3_6_14, v3_6_15, v3_6_19, v3_6_22, v3_6_23, v3_6_25, v3_6_27, v3_6_28, v3_6_29, v3_6_30, v3_6_31]

lemma v4_n_7 : F 4 none ![0, 0, 1, 1, 1] = 261 := by
  rw [st_n_7]; simp only [v3_7_6, v3_7_7, v3_7_12, v3_7_13, v3_7_14, v3_7_15, v3_7_19, v3_7_22, v3_7_23, v3_7_25, v3_7_27, v3_7_28, v3_7_29, v3_7_30, v3_7_31]

lemma v4_n_12 : F 4 none ![0, 1, 1, 0, 0] = 261 := by
  rw [st_n_12]; simp only [v3_12_6, v3_12_7, v3_12_12, v3_12_13, v3_12_14, v3_12_15, v3_12_19, v3_12_22, v3_12_23, v3_12_25, v3_12_27, v3_12_28, v3_12_29, v3_12_30, v3_12_31]

lemma v4_n_13 : F 4 none ![0, 1, 1, 0, 1] = 261 := by
  rw [st_n_13]; simp only [v3_13_6, v3_13_7, v3_13_12, v3_13_13, v3_13_14, v3_13_15, v3_13_19, v3_13_22, v3_13_23, v3_13_25, v3_13_27, v3_13_28, v3_13_29, v3_13_30, v3_13_31]

lemma v4_n_14 : F 4 none ![0, 1, 1, 1, 0] = 261 := by
  rw [st_n_14]; simp only [v3_14_6, v3_14_7, v3_14_12, v3_14_13, v3_14_14, v3_14_15, v3_14_19, v3_14_22, v3_14_23, v3_14_25, v3_14_27, v3_14_28, v3_14_29, v3_14_30, v3_14_31]

lemma v4_n_15 : F 4 none ![0, 1, 1, 1, 1] = 261 := by
  rw [st_n_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15, v3_15_19, v3_15_22, v3_15_23, v3_15_25, v3_15_27, v3_15_28, v3_15_29, v3_15_30, v3_15_31]

lemma v4_n_19 : F 4 none ![1, 0, 0, 1, 1] = 261 := by
  rw [st_n_19]; simp only [v3_19_6, v3_19_7, v3_19_12, v3_19_13, v3_19_14, v3_19_15, v3_19_19, v3_19_22, v3_19_23, v3_19_25, v3_19_27, v3_19_28, v3_19_29, v3_19_30, v3_19_31]

lemma v4_n_22 : F 4 none ![1, 0, 1, 1, 0] = 261 := by
  rw [st_n_22]; simp only [v3_22_6, v3_22_7, v3_22_12, v3_22_13, v3_22_14, v3_22_15, v3_22_19, v3_22_22, v3_22_23, v3_22_25, v3_22_27, v3_22_28, v3_22_29, v3_22_30, v3_22_31]

lemma v4_n_23 : F 4 none ![1, 0, 1, 1, 1] = 261 := by
  rw [st_n_23]; simp only [v3_23_6, v3_23_7, v3_23_12, v3_23_13, v3_23_14, v3_23_15, v3_23_19, v3_23_22, v3_23_23, v3_23_25, v3_23_27, v3_23_28, v3_23_29, v3_23_30, v3_23_31]

lemma v4_n_25 : F 4 none ![1, 1, 0, 0, 1] = 261 := by
  rw [st_n_25]; simp only [v3_25_6, v3_25_7, v3_25_12, v3_25_13, v3_25_14, v3_25_15, v3_25_19, v3_25_22, v3_25_23, v3_25_25, v3_25_27, v3_25_28, v3_25_29, v3_25_30, v3_25_31]

lemma v4_n_27 : F 4 none ![1, 1, 0, 1, 1] = 261 := by
  rw [st_n_27]; simp only [v3_27_6, v3_27_7, v3_27_12, v3_27_13, v3_27_14, v3_27_15, v3_27_19, v3_27_22, v3_27_23, v3_27_25, v3_27_27, v3_27_28, v3_27_29, v3_27_30, v3_27_31]

lemma v4_n_28 : F 4 none ![1, 1, 1, 0, 0] = 261 := by
  rw [st_n_28]; simp only [v3_28_6, v3_28_7, v3_28_12, v3_28_13, v3_28_14, v3_28_15, v3_28_19, v3_28_22, v3_28_23, v3_28_25, v3_28_27, v3_28_28, v3_28_29, v3_28_30, v3_28_31]

lemma v4_n_29 : F 4 none ![1, 1, 1, 0, 1] = 261 := by
  rw [st_n_29]; simp only [v3_29_6, v3_29_7, v3_29_12, v3_29_13, v3_29_14, v3_29_15, v3_29_19, v3_29_22, v3_29_23, v3_29_25, v3_29_27, v3_29_28, v3_29_29, v3_29_30, v3_29_31]

lemma v4_n_30 : F 4 none ![1, 1, 1, 1, 0] = 261 := by
  rw [st_n_30]; simp only [v3_30_6, v3_30_7, v3_30_12, v3_30_13, v3_30_14, v3_30_15, v3_30_19, v3_30_22, v3_30_23, v3_30_25, v3_30_27, v3_30_28, v3_30_29, v3_30_30, v3_30_31]

lemma v4_n_31 : F 4 none ![1, 1, 1, 1, 1] = 261 := by
  rw [st_n_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_6_6 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_6_6]; simp only [v3_6_6]

lemma v4_6_7 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_6_7]; simp only [v3_7_6, v3_7_7]

lemma v4_6_12 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_6_12]; simp only [v3_12_12]

lemma v4_6_13 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_6_13]; simp only [v3_13_12, v3_13_13]

lemma v4_6_14 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_6_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_6_15 : F 4 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_6_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_6_19 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_6_19]; simp only [v3_19_19]

lemma v4_6_22 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_6_22]; simp only [v3_22_6, v3_22_22]

lemma v4_6_23 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_6_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_6_25 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_6_25]; simp only [v3_25_25]

lemma v4_6_27 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_6_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_6_28 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_6_28]; simp only [v3_28_12, v3_28_28]

lemma v4_6_29 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_6_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_6_30 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_6_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_6_31 : F 4 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_6_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_7_6 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_7_6]; simp only [v3_6_6]

lemma v4_7_7 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_7_7]; simp only [v3_7_6, v3_7_7]

lemma v4_7_12 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_7_12]; simp only [v3_12_12]

lemma v4_7_13 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_7_13]; simp only [v3_13_12, v3_13_13]

lemma v4_7_14 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_7_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_7_15 : F 4 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_7_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_7_19 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_7_19]; simp only [v3_19_19]

lemma v4_7_22 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_7_22]; simp only [v3_22_6, v3_22_22]

lemma v4_7_23 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_7_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_7_25 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_7_25]; simp only [v3_25_25]

lemma v4_7_27 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_7_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_7_28 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_7_28]; simp only [v3_28_12, v3_28_28]

lemma v4_7_29 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_7_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_7_30 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_7_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_7_31 : F 4 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_7_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_12_6 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_12_6]; simp only [v3_6_6]

lemma v4_12_7 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_12_7]; simp only [v3_7_6, v3_7_7]

lemma v4_12_12 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_12_12]; simp only [v3_12_12]

lemma v4_12_13 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_12_13]; simp only [v3_13_12, v3_13_13]

lemma v4_12_14 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_12_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_12_15 : F 4 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_12_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_12_19 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_12_19]; simp only [v3_19_19]

lemma v4_12_22 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_12_22]; simp only [v3_22_6, v3_22_22]

lemma v4_12_23 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_12_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_12_25 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_12_25]; simp only [v3_25_25]

lemma v4_12_27 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_12_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_12_28 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_12_28]; simp only [v3_28_12, v3_28_28]

lemma v4_12_29 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_12_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_12_30 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_12_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_12_31 : F 4 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_12_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_13_6 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_13_6]; simp only [v3_6_6]

lemma v4_13_7 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_13_7]; simp only [v3_7_6, v3_7_7]

lemma v4_13_12 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_13_12]; simp only [v3_12_12]

lemma v4_13_13 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_13_13]; simp only [v3_13_12, v3_13_13]

lemma v4_13_14 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_13_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_13_15 : F 4 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_13_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_13_19 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_13_19]; simp only [v3_19_19]

lemma v4_13_22 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_13_22]; simp only [v3_22_6, v3_22_22]

lemma v4_13_23 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_13_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_13_25 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_13_25]; simp only [v3_25_25]

lemma v4_13_27 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_13_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_13_28 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_13_28]; simp only [v3_28_12, v3_28_28]

lemma v4_13_29 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_13_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_13_30 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_13_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_13_31 : F 4 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_13_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_14_6 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_14_6]; simp only [v3_6_6]

lemma v4_14_7 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_14_7]; simp only [v3_7_6, v3_7_7]

lemma v4_14_12 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_14_12]; simp only [v3_12_12]

lemma v4_14_13 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_14_13]; simp only [v3_13_12, v3_13_13]

lemma v4_14_14 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_14_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_14_15 : F 4 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_14_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_14_19 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_14_19]; simp only [v3_19_19]

lemma v4_14_22 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_14_22]; simp only [v3_22_6, v3_22_22]

lemma v4_14_23 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_14_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_14_25 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_14_25]; simp only [v3_25_25]

lemma v4_14_27 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_14_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_14_28 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_14_28]; simp only [v3_28_12, v3_28_28]

lemma v4_14_29 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_14_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_14_30 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_14_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_14_31 : F 4 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_14_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_15_6 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_15_6]; simp only [v3_6_6]

lemma v4_15_7 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_15_7]; simp only [v3_7_6, v3_7_7]

lemma v4_15_12 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_15_12]; simp only [v3_12_12]

lemma v4_15_13 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_15_13]; simp only [v3_13_12, v3_13_13]

lemma v4_15_14 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_15_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_15_15 : F 4 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_15_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_15_19 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_15_19]; simp only [v3_19_19]

lemma v4_15_22 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_15_22]; simp only [v3_22_6, v3_22_22]

lemma v4_15_23 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_15_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_15_25 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_15_25]; simp only [v3_25_25]

lemma v4_15_27 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_15_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_15_28 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_15_28]; simp only [v3_28_12, v3_28_28]

lemma v4_15_29 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_15_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_15_30 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_15_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_15_31 : F 4 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_15_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_19_6 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_19_6]; simp only [v3_6_6]

lemma v4_19_7 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_19_7]; simp only [v3_7_6, v3_7_7]

lemma v4_19_12 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_19_12]; simp only [v3_12_12]

lemma v4_19_13 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_19_13]; simp only [v3_13_12, v3_13_13]

lemma v4_19_14 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_19_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_19_15 : F 4 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_19_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_19_19 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_19_19]; simp only [v3_19_19]

lemma v4_19_22 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_19_22]; simp only [v3_22_6, v3_22_22]

lemma v4_19_23 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_19_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_19_25 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_19_25]; simp only [v3_25_25]

lemma v4_19_27 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_19_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_19_28 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_19_28]; simp only [v3_28_12, v3_28_28]

lemma v4_19_29 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_19_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_19_30 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_19_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_19_31 : F 4 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_19_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_22_6 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_22_6]; simp only [v3_6_6]

lemma v4_22_7 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_22_7]; simp only [v3_7_6, v3_7_7]

lemma v4_22_12 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_22_12]; simp only [v3_12_12]

lemma v4_22_13 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_22_13]; simp only [v3_13_12, v3_13_13]

lemma v4_22_14 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_22_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_22_15 : F 4 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_22_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_22_19 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_22_19]; simp only [v3_19_19]

lemma v4_22_22 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_22_22]; simp only [v3_22_6, v3_22_22]

lemma v4_22_23 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_22_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_22_25 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_22_25]; simp only [v3_25_25]

lemma v4_22_27 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_22_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_22_28 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_22_28]; simp only [v3_28_12, v3_28_28]

lemma v4_22_29 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_22_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_22_30 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_22_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_22_31 : F 4 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_22_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_23_6 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_23_6]; simp only [v3_6_6]

lemma v4_23_7 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_23_7]; simp only [v3_7_6, v3_7_7]

lemma v4_23_12 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_23_12]; simp only [v3_12_12]

lemma v4_23_13 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_23_13]; simp only [v3_13_12, v3_13_13]

lemma v4_23_14 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_23_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_23_15 : F 4 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_23_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_23_19 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_23_19]; simp only [v3_19_19]

lemma v4_23_22 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_23_22]; simp only [v3_22_6, v3_22_22]

lemma v4_23_23 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_23_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_23_25 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_23_25]; simp only [v3_25_25]

lemma v4_23_27 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_23_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_23_28 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_23_28]; simp only [v3_28_12, v3_28_28]

lemma v4_23_29 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_23_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_23_30 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_23_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_23_31 : F 4 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_23_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_25_6 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_25_6]; simp only [v3_6_6]

lemma v4_25_7 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_25_7]; simp only [v3_7_6, v3_7_7]

lemma v4_25_12 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_25_12]; simp only [v3_12_12]

lemma v4_25_13 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_25_13]; simp only [v3_13_12, v3_13_13]

lemma v4_25_14 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_25_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_25_15 : F 4 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_25_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_25_19 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_25_19]; simp only [v3_19_19]

lemma v4_25_22 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_25_22]; simp only [v3_22_6, v3_22_22]

lemma v4_25_23 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_25_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_25_25 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_25_25]; simp only [v3_25_25]

lemma v4_25_27 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_25_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_25_28 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_25_28]; simp only [v3_28_12, v3_28_28]

lemma v4_25_29 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_25_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_25_30 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_25_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_25_31 : F 4 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_25_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_27_6 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_27_6]; simp only [v3_6_6]

lemma v4_27_7 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_27_7]; simp only [v3_7_6, v3_7_7]

lemma v4_27_12 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_27_12]; simp only [v3_12_12]

lemma v4_27_13 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_27_13]; simp only [v3_13_12, v3_13_13]

lemma v4_27_14 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_27_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_27_15 : F 4 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_27_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_27_19 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_27_19]; simp only [v3_19_19]

lemma v4_27_22 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_27_22]; simp only [v3_22_6, v3_22_22]

lemma v4_27_23 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_27_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_27_25 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_27_25]; simp only [v3_25_25]

lemma v4_27_27 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_27_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_27_28 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_27_28]; simp only [v3_28_12, v3_28_28]

lemma v4_27_29 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_27_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_27_30 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_27_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_27_31 : F 4 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_27_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_28_6 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_28_6]; simp only [v3_6_6]

lemma v4_28_7 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_28_7]; simp only [v3_7_6, v3_7_7]

lemma v4_28_12 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_28_12]; simp only [v3_12_12]

lemma v4_28_13 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_28_13]; simp only [v3_13_12, v3_13_13]

lemma v4_28_14 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_28_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_28_15 : F 4 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_28_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_28_19 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_28_19]; simp only [v3_19_19]

lemma v4_28_22 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_28_22]; simp only [v3_22_6, v3_22_22]

lemma v4_28_23 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_28_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_28_25 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_28_25]; simp only [v3_25_25]

lemma v4_28_27 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_28_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_28_28 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_28_28]; simp only [v3_28_12, v3_28_28]

lemma v4_28_29 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_28_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_28_30 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_28_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_28_31 : F 4 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_28_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_29_6 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_29_6]; simp only [v3_6_6]

lemma v4_29_7 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_29_7]; simp only [v3_7_6, v3_7_7]

lemma v4_29_12 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_29_12]; simp only [v3_12_12]

lemma v4_29_13 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_29_13]; simp only [v3_13_12, v3_13_13]

lemma v4_29_14 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_29_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_29_15 : F 4 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_29_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_29_19 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_29_19]; simp only [v3_19_19]

lemma v4_29_22 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_29_22]; simp only [v3_22_6, v3_22_22]

lemma v4_29_23 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_29_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_29_25 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_29_25]; simp only [v3_25_25]

lemma v4_29_27 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_29_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_29_28 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_29_28]; simp only [v3_28_12, v3_28_28]

lemma v4_29_29 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_29_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_29_30 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_29_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_29_31 : F 4 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_29_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_30_6 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_30_6]; simp only [v3_6_6]

lemma v4_30_7 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_30_7]; simp only [v3_7_6, v3_7_7]

lemma v4_30_12 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_30_12]; simp only [v3_12_12]

lemma v4_30_13 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_30_13]; simp only [v3_13_12, v3_13_13]

lemma v4_30_14 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_30_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_30_15 : F 4 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_30_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_30_19 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_30_19]; simp only [v3_19_19]

lemma v4_30_22 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_30_22]; simp only [v3_22_6, v3_22_22]

lemma v4_30_23 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_30_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_30_25 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_30_25]; simp only [v3_25_25]

lemma v4_30_27 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_30_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_30_28 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_30_28]; simp only [v3_28_12, v3_28_28]

lemma v4_30_29 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_30_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_30_30 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_30_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_30_31 : F 4 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_30_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

lemma v4_31_6 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 1 := by
  rw [st_31_6]; simp only [v3_6_6]

lemma v4_31_7 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 5 := by
  rw [st_31_7]; simp only [v3_7_6, v3_7_7]

lemma v4_31_12 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 1 := by
  rw [st_31_12]; simp only [v3_12_12]

lemma v4_31_13 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 5 := by
  rw [st_31_13]; simp only [v3_13_12, v3_13_13]

lemma v4_31_14 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 9 := by
  rw [st_31_14]; simp only [v3_14_6, v3_14_12, v3_14_14]

lemma v4_31_15 : F 4 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 45 := by
  rw [st_31_15]; simp only [v3_15_6, v3_15_7, v3_15_12, v3_15_13, v3_15_14, v3_15_15]

lemma v4_31_19 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 1 := by
  rw [st_31_19]; simp only [v3_19_19]

lemma v4_31_22 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 5 := by
  rw [st_31_22]; simp only [v3_22_6, v3_22_22]

lemma v4_31_23 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 29 := by
  rw [st_31_23]; simp only [v3_23_6, v3_23_7, v3_23_19, v3_23_22, v3_23_23]

lemma v4_31_25 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 1 := by
  rw [st_31_25]; simp only [v3_25_25]

lemma v4_31_27 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 9 := by
  rw [st_31_27]; simp only [v3_27_19, v3_27_25, v3_27_27]

lemma v4_31_28 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 5 := by
  rw [st_31_28]; simp only [v3_28_12, v3_28_28]

lemma v4_31_29 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 29 := by
  rw [st_31_29]; simp only [v3_29_12, v3_29_13, v3_29_25, v3_29_28, v3_29_29]

lemma v4_31_30 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 45 := by
  rw [st_31_30]; simp only [v3_30_6, v3_30_12, v3_30_14, v3_30_22, v3_30_28, v3_30_30]

lemma v4_31_31 : F 4 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 261 := by
  rw [st_31_31]; simp only [v3_31_6, v3_31_7, v3_31_12, v3_31_13, v3_31_14, v3_31_15, v3_31_19, v3_31_22, v3_31_23, v3_31_25, v3_31_27, v3_31_28, v3_31_29, v3_31_30, v3_31_31]

def D (m : ℕ) (p : Option R) (r : R) : ℤ := (F (m + 4) p r : ℤ) - ((4 : ℤ) * (F (m + 3) p r : ℤ) + (-6 : ℤ) * (F (m + 2) p r : ℤ) + (4 : ℤ) * (F (m + 1) p r : ℤ) + (-1 : ℤ) * (F (m + 0) p r : ℤ))

lemma D_succ (m : ℕ) (p : Option R) (r : R) :
    D (m + 1) p r = ∑ s : R, if W p r (some s) then D m (some r) s else 0 := by
  unfold D
  rw [show m + 1 + 0 = (m + 0) + 1 by omega, show m + 1 + 1 = (m + 1) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega]
  rw [F_succ (m + 0), F_succ (m + 1), F_succ (m + 2), F_succ (m + 3), F_succ (m + 4)]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

lemma D_bad (m : ℕ) (p : Option R) (r : R) (h : ¬ hz r) : D m p r = 0 := by
  unfold D; simp only [F_bad _ _ _ h]; norm_num

lemma d0_n_6 : D 0 none ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_6, v1_n_6, v2_n_6, v3_n_6, v4_n_6]; norm_num

lemma d0_n_7 : D 0 none ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_7, v1_n_7, v2_n_7, v3_n_7, v4_n_7]; norm_num

lemma d0_n_12 : D 0 none ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_12, v1_n_12, v2_n_12, v3_n_12, v4_n_12]; norm_num

lemma d0_n_13 : D 0 none ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_13, v1_n_13, v2_n_13, v3_n_13, v4_n_13]; norm_num

lemma d0_n_14 : D 0 none ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_14, v1_n_14, v2_n_14, v3_n_14, v4_n_14]; norm_num

lemma d0_n_15 : D 0 none ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_15, v1_n_15, v2_n_15, v3_n_15, v4_n_15]; norm_num

lemma d0_n_19 : D 0 none ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_19, v1_n_19, v2_n_19, v3_n_19, v4_n_19]; norm_num

lemma d0_n_22 : D 0 none ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_22, v1_n_22, v2_n_22, v3_n_22, v4_n_22]; norm_num

lemma d0_n_23 : D 0 none ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_23, v1_n_23, v2_n_23, v3_n_23, v4_n_23]; norm_num

lemma d0_n_25 : D 0 none ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_25, v1_n_25, v2_n_25, v3_n_25, v4_n_25]; norm_num

lemma d0_n_27 : D 0 none ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_27, v1_n_27, v2_n_27, v3_n_27, v4_n_27]; norm_num

lemma d0_n_28 : D 0 none ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_28, v1_n_28, v2_n_28, v3_n_28, v4_n_28]; norm_num

lemma d0_n_29 : D 0 none ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_29, v1_n_29, v2_n_29, v3_n_29, v4_n_29]; norm_num

lemma d0_n_30 : D 0 none ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_n_30, v1_n_30, v2_n_30, v3_n_30, v4_n_30]; norm_num

lemma d0_n_31 : D 0 none ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_n_31, v1_n_31, v2_n_31, v3_n_31, v4_n_31]; norm_num

lemma d0_6_6 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_6, v1_6_6, v2_6_6, v3_6_6, v4_6_6]; norm_num

lemma d0_6_7 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_7, v1_6_7, v2_6_7, v3_6_7, v4_6_7]; norm_num

lemma d0_6_12 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_12, v1_6_12, v2_6_12, v3_6_12, v4_6_12]; norm_num

lemma d0_6_13 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_13, v1_6_13, v2_6_13, v3_6_13, v4_6_13]; norm_num

lemma d0_6_14 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_14, v1_6_14, v2_6_14, v3_6_14, v4_6_14]; norm_num

lemma d0_6_15 : D 0 (some ![0, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_15, v1_6_15, v2_6_15, v3_6_15, v4_6_15]; norm_num

lemma d0_6_19 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_19, v1_6_19, v2_6_19, v3_6_19, v4_6_19]; norm_num

lemma d0_6_22 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_22, v1_6_22, v2_6_22, v3_6_22, v4_6_22]; norm_num

lemma d0_6_23 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_23, v1_6_23, v2_6_23, v3_6_23, v4_6_23]; norm_num

lemma d0_6_25 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_25, v1_6_25, v2_6_25, v3_6_25, v4_6_25]; norm_num

lemma d0_6_27 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_27, v1_6_27, v2_6_27, v3_6_27, v4_6_27]; norm_num

lemma d0_6_28 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_28, v1_6_28, v2_6_28, v3_6_28, v4_6_28]; norm_num

lemma d0_6_29 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_29, v1_6_29, v2_6_29, v3_6_29, v4_6_29]; norm_num

lemma d0_6_30 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_6_30, v1_6_30, v2_6_30, v3_6_30, v4_6_30]; norm_num

lemma d0_6_31 : D 0 (some ![0, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_6_31, v1_6_31, v2_6_31, v3_6_31, v4_6_31]; norm_num

lemma d0_7_6 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_6, v1_7_6, v2_7_6, v3_7_6, v4_7_6]; norm_num

lemma d0_7_7 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_7, v1_7_7, v2_7_7, v3_7_7, v4_7_7]; norm_num

lemma d0_7_12 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_12, v1_7_12, v2_7_12, v3_7_12, v4_7_12]; norm_num

lemma d0_7_13 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_13, v1_7_13, v2_7_13, v3_7_13, v4_7_13]; norm_num

lemma d0_7_14 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_14, v1_7_14, v2_7_14, v3_7_14, v4_7_14]; norm_num

lemma d0_7_15 : D 0 (some ![0, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_15, v1_7_15, v2_7_15, v3_7_15, v4_7_15]; norm_num

lemma d0_7_19 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_19, v1_7_19, v2_7_19, v3_7_19, v4_7_19]; norm_num

lemma d0_7_22 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_22, v1_7_22, v2_7_22, v3_7_22, v4_7_22]; norm_num

lemma d0_7_23 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_23, v1_7_23, v2_7_23, v3_7_23, v4_7_23]; norm_num

lemma d0_7_25 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_25, v1_7_25, v2_7_25, v3_7_25, v4_7_25]; norm_num

lemma d0_7_27 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_27, v1_7_27, v2_7_27, v3_7_27, v4_7_27]; norm_num

lemma d0_7_28 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_28, v1_7_28, v2_7_28, v3_7_28, v4_7_28]; norm_num

lemma d0_7_29 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_29, v1_7_29, v2_7_29, v3_7_29, v4_7_29]; norm_num

lemma d0_7_30 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_7_30, v1_7_30, v2_7_30, v3_7_30, v4_7_30]; norm_num

lemma d0_7_31 : D 0 (some ![0, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_7_31, v1_7_31, v2_7_31, v3_7_31, v4_7_31]; norm_num

lemma d0_12_6 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_6, v1_12_6, v2_12_6, v3_12_6, v4_12_6]; norm_num

lemma d0_12_7 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_7, v1_12_7, v2_12_7, v3_12_7, v4_12_7]; norm_num

lemma d0_12_12 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_12, v1_12_12, v2_12_12, v3_12_12, v4_12_12]; norm_num

lemma d0_12_13 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_13, v1_12_13, v2_12_13, v3_12_13, v4_12_13]; norm_num

lemma d0_12_14 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_14, v1_12_14, v2_12_14, v3_12_14, v4_12_14]; norm_num

lemma d0_12_15 : D 0 (some ![0, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_15, v1_12_15, v2_12_15, v3_12_15, v4_12_15]; norm_num

lemma d0_12_19 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_19, v1_12_19, v2_12_19, v3_12_19, v4_12_19]; norm_num

lemma d0_12_22 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_22, v1_12_22, v2_12_22, v3_12_22, v4_12_22]; norm_num

lemma d0_12_23 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_23, v1_12_23, v2_12_23, v3_12_23, v4_12_23]; norm_num

lemma d0_12_25 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_25, v1_12_25, v2_12_25, v3_12_25, v4_12_25]; norm_num

lemma d0_12_27 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_27, v1_12_27, v2_12_27, v3_12_27, v4_12_27]; norm_num

lemma d0_12_28 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_28, v1_12_28, v2_12_28, v3_12_28, v4_12_28]; norm_num

lemma d0_12_29 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_29, v1_12_29, v2_12_29, v3_12_29, v4_12_29]; norm_num

lemma d0_12_30 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_12_30, v1_12_30, v2_12_30, v3_12_30, v4_12_30]; norm_num

lemma d0_12_31 : D 0 (some ![0, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_12_31, v1_12_31, v2_12_31, v3_12_31, v4_12_31]; norm_num

lemma d0_13_6 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_6, v1_13_6, v2_13_6, v3_13_6, v4_13_6]; norm_num

lemma d0_13_7 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_7, v1_13_7, v2_13_7, v3_13_7, v4_13_7]; norm_num

lemma d0_13_12 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_12, v1_13_12, v2_13_12, v3_13_12, v4_13_12]; norm_num

lemma d0_13_13 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_13, v1_13_13, v2_13_13, v3_13_13, v4_13_13]; norm_num

lemma d0_13_14 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_14, v1_13_14, v2_13_14, v3_13_14, v4_13_14]; norm_num

lemma d0_13_15 : D 0 (some ![0, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_15, v1_13_15, v2_13_15, v3_13_15, v4_13_15]; norm_num

lemma d0_13_19 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_19, v1_13_19, v2_13_19, v3_13_19, v4_13_19]; norm_num

lemma d0_13_22 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_22, v1_13_22, v2_13_22, v3_13_22, v4_13_22]; norm_num

lemma d0_13_23 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_23, v1_13_23, v2_13_23, v3_13_23, v4_13_23]; norm_num

lemma d0_13_25 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_25, v1_13_25, v2_13_25, v3_13_25, v4_13_25]; norm_num

lemma d0_13_27 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_27, v1_13_27, v2_13_27, v3_13_27, v4_13_27]; norm_num

lemma d0_13_28 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_28, v1_13_28, v2_13_28, v3_13_28, v4_13_28]; norm_num

lemma d0_13_29 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_29, v1_13_29, v2_13_29, v3_13_29, v4_13_29]; norm_num

lemma d0_13_30 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_13_30, v1_13_30, v2_13_30, v3_13_30, v4_13_30]; norm_num

lemma d0_13_31 : D 0 (some ![0, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_13_31, v1_13_31, v2_13_31, v3_13_31, v4_13_31]; norm_num

lemma d0_14_6 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_6, v1_14_6, v2_14_6, v3_14_6, v4_14_6]; norm_num

lemma d0_14_7 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_7, v1_14_7, v2_14_7, v3_14_7, v4_14_7]; norm_num

lemma d0_14_12 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_12, v1_14_12, v2_14_12, v3_14_12, v4_14_12]; norm_num

lemma d0_14_13 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_13, v1_14_13, v2_14_13, v3_14_13, v4_14_13]; norm_num

lemma d0_14_14 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_14, v1_14_14, v2_14_14, v3_14_14, v4_14_14]; norm_num

lemma d0_14_15 : D 0 (some ![0, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_15, v1_14_15, v2_14_15, v3_14_15, v4_14_15]; norm_num

lemma d0_14_19 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_19, v1_14_19, v2_14_19, v3_14_19, v4_14_19]; norm_num

lemma d0_14_22 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_22, v1_14_22, v2_14_22, v3_14_22, v4_14_22]; norm_num

lemma d0_14_23 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_23, v1_14_23, v2_14_23, v3_14_23, v4_14_23]; norm_num

lemma d0_14_25 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_25, v1_14_25, v2_14_25, v3_14_25, v4_14_25]; norm_num

lemma d0_14_27 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_27, v1_14_27, v2_14_27, v3_14_27, v4_14_27]; norm_num

lemma d0_14_28 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_28, v1_14_28, v2_14_28, v3_14_28, v4_14_28]; norm_num

lemma d0_14_29 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_29, v1_14_29, v2_14_29, v3_14_29, v4_14_29]; norm_num

lemma d0_14_30 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_14_30, v1_14_30, v2_14_30, v3_14_30, v4_14_30]; norm_num

lemma d0_14_31 : D 0 (some ![0, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_14_31, v1_14_31, v2_14_31, v3_14_31, v4_14_31]; norm_num

lemma d0_15_6 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_6, v1_15_6, v2_15_6, v3_15_6, v4_15_6]; norm_num

lemma d0_15_7 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_7, v1_15_7, v2_15_7, v3_15_7, v4_15_7]; norm_num

lemma d0_15_12 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_12, v1_15_12, v2_15_12, v3_15_12, v4_15_12]; norm_num

lemma d0_15_13 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_13, v1_15_13, v2_15_13, v3_15_13, v4_15_13]; norm_num

lemma d0_15_14 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_14, v1_15_14, v2_15_14, v3_15_14, v4_15_14]; norm_num

lemma d0_15_15 : D 0 (some ![0, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_15, v1_15_15, v2_15_15, v3_15_15, v4_15_15]; norm_num

lemma d0_15_19 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_19, v1_15_19, v2_15_19, v3_15_19, v4_15_19]; norm_num

lemma d0_15_22 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_22, v1_15_22, v2_15_22, v3_15_22, v4_15_22]; norm_num

lemma d0_15_23 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_23, v1_15_23, v2_15_23, v3_15_23, v4_15_23]; norm_num

lemma d0_15_25 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_25, v1_15_25, v2_15_25, v3_15_25, v4_15_25]; norm_num

lemma d0_15_27 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_27, v1_15_27, v2_15_27, v3_15_27, v4_15_27]; norm_num

lemma d0_15_28 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_28, v1_15_28, v2_15_28, v3_15_28, v4_15_28]; norm_num

lemma d0_15_29 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_29, v1_15_29, v2_15_29, v3_15_29, v4_15_29]; norm_num

lemma d0_15_30 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_15_30, v1_15_30, v2_15_30, v3_15_30, v4_15_30]; norm_num

lemma d0_15_31 : D 0 (some ![0, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_15_31, v1_15_31, v2_15_31, v3_15_31, v4_15_31]; norm_num

lemma d0_19_6 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_6, v1_19_6, v2_19_6, v3_19_6, v4_19_6]; norm_num

lemma d0_19_7 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_7, v1_19_7, v2_19_7, v3_19_7, v4_19_7]; norm_num

lemma d0_19_12 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_12, v1_19_12, v2_19_12, v3_19_12, v4_19_12]; norm_num

lemma d0_19_13 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_13, v1_19_13, v2_19_13, v3_19_13, v4_19_13]; norm_num

lemma d0_19_14 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_14, v1_19_14, v2_19_14, v3_19_14, v4_19_14]; norm_num

lemma d0_19_15 : D 0 (some ![1, 0, 0, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_15, v1_19_15, v2_19_15, v3_19_15, v4_19_15]; norm_num

lemma d0_19_19 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_19, v1_19_19, v2_19_19, v3_19_19, v4_19_19]; norm_num

lemma d0_19_22 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_22, v1_19_22, v2_19_22, v3_19_22, v4_19_22]; norm_num

lemma d0_19_23 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_23, v1_19_23, v2_19_23, v3_19_23, v4_19_23]; norm_num

lemma d0_19_25 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_25, v1_19_25, v2_19_25, v3_19_25, v4_19_25]; norm_num

lemma d0_19_27 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_27, v1_19_27, v2_19_27, v3_19_27, v4_19_27]; norm_num

lemma d0_19_28 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_28, v1_19_28, v2_19_28, v3_19_28, v4_19_28]; norm_num

lemma d0_19_29 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_29, v1_19_29, v2_19_29, v3_19_29, v4_19_29]; norm_num

lemma d0_19_30 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_19_30, v1_19_30, v2_19_30, v3_19_30, v4_19_30]; norm_num

lemma d0_19_31 : D 0 (some ![1, 0, 0, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_19_31, v1_19_31, v2_19_31, v3_19_31, v4_19_31]; norm_num

lemma d0_22_6 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_6, v1_22_6, v2_22_6, v3_22_6, v4_22_6]; norm_num

lemma d0_22_7 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_7, v1_22_7, v2_22_7, v3_22_7, v4_22_7]; norm_num

lemma d0_22_12 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_12, v1_22_12, v2_22_12, v3_22_12, v4_22_12]; norm_num

lemma d0_22_13 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_13, v1_22_13, v2_22_13, v3_22_13, v4_22_13]; norm_num

lemma d0_22_14 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_14, v1_22_14, v2_22_14, v3_22_14, v4_22_14]; norm_num

lemma d0_22_15 : D 0 (some ![1, 0, 1, 1, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_15, v1_22_15, v2_22_15, v3_22_15, v4_22_15]; norm_num

lemma d0_22_19 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_19, v1_22_19, v2_22_19, v3_22_19, v4_22_19]; norm_num

lemma d0_22_22 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_22, v1_22_22, v2_22_22, v3_22_22, v4_22_22]; norm_num

lemma d0_22_23 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_23, v1_22_23, v2_22_23, v3_22_23, v4_22_23]; norm_num

lemma d0_22_25 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_25, v1_22_25, v2_22_25, v3_22_25, v4_22_25]; norm_num

lemma d0_22_27 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_27, v1_22_27, v2_22_27, v3_22_27, v4_22_27]; norm_num

lemma d0_22_28 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_28, v1_22_28, v2_22_28, v3_22_28, v4_22_28]; norm_num

lemma d0_22_29 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_29, v1_22_29, v2_22_29, v3_22_29, v4_22_29]; norm_num

lemma d0_22_30 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_22_30, v1_22_30, v2_22_30, v3_22_30, v4_22_30]; norm_num

lemma d0_22_31 : D 0 (some ![1, 0, 1, 1, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_22_31, v1_22_31, v2_22_31, v3_22_31, v4_22_31]; norm_num

lemma d0_23_6 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_6, v1_23_6, v2_23_6, v3_23_6, v4_23_6]; norm_num

lemma d0_23_7 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_7, v1_23_7, v2_23_7, v3_23_7, v4_23_7]; norm_num

lemma d0_23_12 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_12, v1_23_12, v2_23_12, v3_23_12, v4_23_12]; norm_num

lemma d0_23_13 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_13, v1_23_13, v2_23_13, v3_23_13, v4_23_13]; norm_num

lemma d0_23_14 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_14, v1_23_14, v2_23_14, v3_23_14, v4_23_14]; norm_num

lemma d0_23_15 : D 0 (some ![1, 0, 1, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_15, v1_23_15, v2_23_15, v3_23_15, v4_23_15]; norm_num

lemma d0_23_19 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_19, v1_23_19, v2_23_19, v3_23_19, v4_23_19]; norm_num

lemma d0_23_22 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_22, v1_23_22, v2_23_22, v3_23_22, v4_23_22]; norm_num

lemma d0_23_23 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_23, v1_23_23, v2_23_23, v3_23_23, v4_23_23]; norm_num

lemma d0_23_25 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_25, v1_23_25, v2_23_25, v3_23_25, v4_23_25]; norm_num

lemma d0_23_27 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_27, v1_23_27, v2_23_27, v3_23_27, v4_23_27]; norm_num

lemma d0_23_28 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_28, v1_23_28, v2_23_28, v3_23_28, v4_23_28]; norm_num

lemma d0_23_29 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_29, v1_23_29, v2_23_29, v3_23_29, v4_23_29]; norm_num

lemma d0_23_30 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_23_30, v1_23_30, v2_23_30, v3_23_30, v4_23_30]; norm_num

lemma d0_23_31 : D 0 (some ![1, 0, 1, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_23_31, v1_23_31, v2_23_31, v3_23_31, v4_23_31]; norm_num

lemma d0_25_6 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_6, v1_25_6, v2_25_6, v3_25_6, v4_25_6]; norm_num

lemma d0_25_7 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_7, v1_25_7, v2_25_7, v3_25_7, v4_25_7]; norm_num

lemma d0_25_12 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_12, v1_25_12, v2_25_12, v3_25_12, v4_25_12]; norm_num

lemma d0_25_13 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_13, v1_25_13, v2_25_13, v3_25_13, v4_25_13]; norm_num

lemma d0_25_14 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_14, v1_25_14, v2_25_14, v3_25_14, v4_25_14]; norm_num

lemma d0_25_15 : D 0 (some ![1, 1, 0, 0, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_15, v1_25_15, v2_25_15, v3_25_15, v4_25_15]; norm_num

lemma d0_25_19 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_19, v1_25_19, v2_25_19, v3_25_19, v4_25_19]; norm_num

lemma d0_25_22 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_22, v1_25_22, v2_25_22, v3_25_22, v4_25_22]; norm_num

lemma d0_25_23 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_23, v1_25_23, v2_25_23, v3_25_23, v4_25_23]; norm_num

lemma d0_25_25 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_25, v1_25_25, v2_25_25, v3_25_25, v4_25_25]; norm_num

lemma d0_25_27 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_27, v1_25_27, v2_25_27, v3_25_27, v4_25_27]; norm_num

lemma d0_25_28 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_28, v1_25_28, v2_25_28, v3_25_28, v4_25_28]; norm_num

lemma d0_25_29 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_29, v1_25_29, v2_25_29, v3_25_29, v4_25_29]; norm_num

lemma d0_25_30 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_25_30, v1_25_30, v2_25_30, v3_25_30, v4_25_30]; norm_num

lemma d0_25_31 : D 0 (some ![1, 1, 0, 0, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_25_31, v1_25_31, v2_25_31, v3_25_31, v4_25_31]; norm_num

lemma d0_27_6 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_6, v1_27_6, v2_27_6, v3_27_6, v4_27_6]; norm_num

lemma d0_27_7 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_7, v1_27_7, v2_27_7, v3_27_7, v4_27_7]; norm_num

lemma d0_27_12 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_12, v1_27_12, v2_27_12, v3_27_12, v4_27_12]; norm_num

lemma d0_27_13 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_13, v1_27_13, v2_27_13, v3_27_13, v4_27_13]; norm_num

lemma d0_27_14 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_14, v1_27_14, v2_27_14, v3_27_14, v4_27_14]; norm_num

lemma d0_27_15 : D 0 (some ![1, 1, 0, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_15, v1_27_15, v2_27_15, v3_27_15, v4_27_15]; norm_num

lemma d0_27_19 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_19, v1_27_19, v2_27_19, v3_27_19, v4_27_19]; norm_num

lemma d0_27_22 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_22, v1_27_22, v2_27_22, v3_27_22, v4_27_22]; norm_num

lemma d0_27_23 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_23, v1_27_23, v2_27_23, v3_27_23, v4_27_23]; norm_num

lemma d0_27_25 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_25, v1_27_25, v2_27_25, v3_27_25, v4_27_25]; norm_num

lemma d0_27_27 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_27, v1_27_27, v2_27_27, v3_27_27, v4_27_27]; norm_num

lemma d0_27_28 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_28, v1_27_28, v2_27_28, v3_27_28, v4_27_28]; norm_num

lemma d0_27_29 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_29, v1_27_29, v2_27_29, v3_27_29, v4_27_29]; norm_num

lemma d0_27_30 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_27_30, v1_27_30, v2_27_30, v3_27_30, v4_27_30]; norm_num

lemma d0_27_31 : D 0 (some ![1, 1, 0, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_27_31, v1_27_31, v2_27_31, v3_27_31, v4_27_31]; norm_num

lemma d0_28_6 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_6, v1_28_6, v2_28_6, v3_28_6, v4_28_6]; norm_num

lemma d0_28_7 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_7, v1_28_7, v2_28_7, v3_28_7, v4_28_7]; norm_num

lemma d0_28_12 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_12, v1_28_12, v2_28_12, v3_28_12, v4_28_12]; norm_num

lemma d0_28_13 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_13, v1_28_13, v2_28_13, v3_28_13, v4_28_13]; norm_num

lemma d0_28_14 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_14, v1_28_14, v2_28_14, v3_28_14, v4_28_14]; norm_num

lemma d0_28_15 : D 0 (some ![1, 1, 1, 0, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_15, v1_28_15, v2_28_15, v3_28_15, v4_28_15]; norm_num

lemma d0_28_19 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_19, v1_28_19, v2_28_19, v3_28_19, v4_28_19]; norm_num

lemma d0_28_22 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_22, v1_28_22, v2_28_22, v3_28_22, v4_28_22]; norm_num

lemma d0_28_23 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_23, v1_28_23, v2_28_23, v3_28_23, v4_28_23]; norm_num

lemma d0_28_25 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_25, v1_28_25, v2_28_25, v3_28_25, v4_28_25]; norm_num

lemma d0_28_27 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_27, v1_28_27, v2_28_27, v3_28_27, v4_28_27]; norm_num

lemma d0_28_28 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_28, v1_28_28, v2_28_28, v3_28_28, v4_28_28]; norm_num

lemma d0_28_29 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_29, v1_28_29, v2_28_29, v3_28_29, v4_28_29]; norm_num

lemma d0_28_30 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_28_30, v1_28_30, v2_28_30, v3_28_30, v4_28_30]; norm_num

lemma d0_28_31 : D 0 (some ![1, 1, 1, 0, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_28_31, v1_28_31, v2_28_31, v3_28_31, v4_28_31]; norm_num

lemma d0_29_6 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_6, v1_29_6, v2_29_6, v3_29_6, v4_29_6]; norm_num

lemma d0_29_7 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_7, v1_29_7, v2_29_7, v3_29_7, v4_29_7]; norm_num

lemma d0_29_12 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_12, v1_29_12, v2_29_12, v3_29_12, v4_29_12]; norm_num

lemma d0_29_13 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_13, v1_29_13, v2_29_13, v3_29_13, v4_29_13]; norm_num

lemma d0_29_14 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_14, v1_29_14, v2_29_14, v3_29_14, v4_29_14]; norm_num

lemma d0_29_15 : D 0 (some ![1, 1, 1, 0, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_15, v1_29_15, v2_29_15, v3_29_15, v4_29_15]; norm_num

lemma d0_29_19 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_19, v1_29_19, v2_29_19, v3_29_19, v4_29_19]; norm_num

lemma d0_29_22 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_22, v1_29_22, v2_29_22, v3_29_22, v4_29_22]; norm_num

lemma d0_29_23 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_23, v1_29_23, v2_29_23, v3_29_23, v4_29_23]; norm_num

lemma d0_29_25 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_25, v1_29_25, v2_29_25, v3_29_25, v4_29_25]; norm_num

lemma d0_29_27 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_27, v1_29_27, v2_29_27, v3_29_27, v4_29_27]; norm_num

lemma d0_29_28 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_28, v1_29_28, v2_29_28, v3_29_28, v4_29_28]; norm_num

lemma d0_29_29 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_29, v1_29_29, v2_29_29, v3_29_29, v4_29_29]; norm_num

lemma d0_29_30 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_29_30, v1_29_30, v2_29_30, v3_29_30, v4_29_30]; norm_num

lemma d0_29_31 : D 0 (some ![1, 1, 1, 0, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_29_31, v1_29_31, v2_29_31, v3_29_31, v4_29_31]; norm_num

lemma d0_30_6 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_6, v1_30_6, v2_30_6, v3_30_6, v4_30_6]; norm_num

lemma d0_30_7 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_7, v1_30_7, v2_30_7, v3_30_7, v4_30_7]; norm_num

lemma d0_30_12 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_12, v1_30_12, v2_30_12, v3_30_12, v4_30_12]; norm_num

lemma d0_30_13 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_13, v1_30_13, v2_30_13, v3_30_13, v4_30_13]; norm_num

lemma d0_30_14 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_14, v1_30_14, v2_30_14, v3_30_14, v4_30_14]; norm_num

lemma d0_30_15 : D 0 (some ![1, 1, 1, 1, 0]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_15, v1_30_15, v2_30_15, v3_30_15, v4_30_15]; norm_num

lemma d0_30_19 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_19, v1_30_19, v2_30_19, v3_30_19, v4_30_19]; norm_num

lemma d0_30_22 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_22, v1_30_22, v2_30_22, v3_30_22, v4_30_22]; norm_num

lemma d0_30_23 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_23, v1_30_23, v2_30_23, v3_30_23, v4_30_23]; norm_num

lemma d0_30_25 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_25, v1_30_25, v2_30_25, v3_30_25, v4_30_25]; norm_num

lemma d0_30_27 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_27, v1_30_27, v2_30_27, v3_30_27, v4_30_27]; norm_num

lemma d0_30_28 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_28, v1_30_28, v2_30_28, v3_30_28, v4_30_28]; norm_num

lemma d0_30_29 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_29, v1_30_29, v2_30_29, v3_30_29, v4_30_29]; norm_num

lemma d0_30_30 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_30_30, v1_30_30, v2_30_30, v3_30_30, v4_30_30]; norm_num

lemma d0_30_31 : D 0 (some ![1, 1, 1, 1, 0]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_30_31, v1_30_31, v2_30_31, v3_30_31, v4_30_31]; norm_num

lemma d0_31_6 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_6, v1_31_6, v2_31_6, v3_31_6, v4_31_6]; norm_num

lemma d0_31_7 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_7, v1_31_7, v2_31_7, v3_31_7, v4_31_7]; norm_num

lemma d0_31_12 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_12, v1_31_12, v2_31_12, v3_31_12, v4_31_12]; norm_num

lemma d0_31_13 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_13, v1_31_13, v2_31_13, v3_31_13, v4_31_13]; norm_num

lemma d0_31_14 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_14, v1_31_14, v2_31_14, v3_31_14, v4_31_14]; norm_num

lemma d0_31_15 : D 0 (some ![1, 1, 1, 1, 1]) ![0, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_15, v1_31_15, v2_31_15, v3_31_15, v4_31_15]; norm_num

lemma d0_31_19 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_19, v1_31_19, v2_31_19, v3_31_19, v4_31_19]; norm_num

lemma d0_31_22 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_22, v1_31_22, v2_31_22, v3_31_22, v4_31_22]; norm_num

lemma d0_31_23 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 0, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_23, v1_31_23, v2_31_23, v3_31_23, v4_31_23]; norm_num

lemma d0_31_25 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_25, v1_31_25, v2_31_25, v3_31_25, v4_31_25]; norm_num

lemma d0_31_27 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 0, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_27, v1_31_27, v2_31_27, v3_31_27, v4_31_27]; norm_num

lemma d0_31_28 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_28, v1_31_28, v2_31_28, v3_31_28, v4_31_28]; norm_num

lemma d0_31_29 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 0, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_29, v1_31_29, v2_31_29, v3_31_29, v4_31_29]; norm_num

lemma d0_31_30 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 0] = 0 := by
  unfold D; simp only [zero_add, v0_31_30, v1_31_30, v2_31_30, v3_31_30, v4_31_30]; norm_num

lemma d0_31_31 : D 0 (some ![1, 1, 1, 1, 1]) ![1, 1, 1, 1, 1] = 0 := by
  unfold D; simp only [zero_add, v0_31_31, v1_31_31, v2_31_31, v3_31_31, v4_31_31]; norm_num

lemma eR (q : R) : q = ![q 0, q 1, q 2, q 3, q 4] := by ext j; fin_cases j <;> rfl

lemma Dz_n (r : R) (hr : hz r) : D 0 none r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_n_6, d0_n_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_n_12, d0_n_13, d0_n_14, d0_n_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_n_19, absurd hr (by decide), absurd hr (by decide), d0_n_22, d0_n_23, absurd hr (by decide), d0_n_25, absurd hr (by decide), d0_n_27, d0_n_28, d0_n_29, d0_n_30, d0_n_31]

lemma Dz_6 (r : R) (hr : hz r) : D 0 (some ![0, 0, 1, 1, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_6_6, d0_6_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_6_12, d0_6_13, d0_6_14, d0_6_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_6_19, absurd hr (by decide), absurd hr (by decide), d0_6_22, d0_6_23, absurd hr (by decide), d0_6_25, absurd hr (by decide), d0_6_27, d0_6_28, d0_6_29, d0_6_30, d0_6_31]

lemma Dz_7 (r : R) (hr : hz r) : D 0 (some ![0, 0, 1, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_7_6, d0_7_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_7_12, d0_7_13, d0_7_14, d0_7_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_7_19, absurd hr (by decide), absurd hr (by decide), d0_7_22, d0_7_23, absurd hr (by decide), d0_7_25, absurd hr (by decide), d0_7_27, d0_7_28, d0_7_29, d0_7_30, d0_7_31]

lemma Dz_12 (r : R) (hr : hz r) : D 0 (some ![0, 1, 1, 0, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_12_6, d0_12_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_12_12, d0_12_13, d0_12_14, d0_12_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_12_19, absurd hr (by decide), absurd hr (by decide), d0_12_22, d0_12_23, absurd hr (by decide), d0_12_25, absurd hr (by decide), d0_12_27, d0_12_28, d0_12_29, d0_12_30, d0_12_31]

lemma Dz_13 (r : R) (hr : hz r) : D 0 (some ![0, 1, 1, 0, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_13_6, d0_13_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_13_12, d0_13_13, d0_13_14, d0_13_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_13_19, absurd hr (by decide), absurd hr (by decide), d0_13_22, d0_13_23, absurd hr (by decide), d0_13_25, absurd hr (by decide), d0_13_27, d0_13_28, d0_13_29, d0_13_30, d0_13_31]

lemma Dz_14 (r : R) (hr : hz r) : D 0 (some ![0, 1, 1, 1, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_14_6, d0_14_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_14_12, d0_14_13, d0_14_14, d0_14_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_14_19, absurd hr (by decide), absurd hr (by decide), d0_14_22, d0_14_23, absurd hr (by decide), d0_14_25, absurd hr (by decide), d0_14_27, d0_14_28, d0_14_29, d0_14_30, d0_14_31]

lemma Dz_15 (r : R) (hr : hz r) : D 0 (some ![0, 1, 1, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_15_6, d0_15_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_15_12, d0_15_13, d0_15_14, d0_15_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_15_19, absurd hr (by decide), absurd hr (by decide), d0_15_22, d0_15_23, absurd hr (by decide), d0_15_25, absurd hr (by decide), d0_15_27, d0_15_28, d0_15_29, d0_15_30, d0_15_31]

lemma Dz_19 (r : R) (hr : hz r) : D 0 (some ![1, 0, 0, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_19_6, d0_19_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_19_12, d0_19_13, d0_19_14, d0_19_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_19_19, absurd hr (by decide), absurd hr (by decide), d0_19_22, d0_19_23, absurd hr (by decide), d0_19_25, absurd hr (by decide), d0_19_27, d0_19_28, d0_19_29, d0_19_30, d0_19_31]

lemma Dz_22 (r : R) (hr : hz r) : D 0 (some ![1, 0, 1, 1, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_22_6, d0_22_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_22_12, d0_22_13, d0_22_14, d0_22_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_22_19, absurd hr (by decide), absurd hr (by decide), d0_22_22, d0_22_23, absurd hr (by decide), d0_22_25, absurd hr (by decide), d0_22_27, d0_22_28, d0_22_29, d0_22_30, d0_22_31]

lemma Dz_23 (r : R) (hr : hz r) : D 0 (some ![1, 0, 1, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_23_6, d0_23_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_23_12, d0_23_13, d0_23_14, d0_23_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_23_19, absurd hr (by decide), absurd hr (by decide), d0_23_22, d0_23_23, absurd hr (by decide), d0_23_25, absurd hr (by decide), d0_23_27, d0_23_28, d0_23_29, d0_23_30, d0_23_31]

lemma Dz_25 (r : R) (hr : hz r) : D 0 (some ![1, 1, 0, 0, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_25_6, d0_25_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_25_12, d0_25_13, d0_25_14, d0_25_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_25_19, absurd hr (by decide), absurd hr (by decide), d0_25_22, d0_25_23, absurd hr (by decide), d0_25_25, absurd hr (by decide), d0_25_27, d0_25_28, d0_25_29, d0_25_30, d0_25_31]

lemma Dz_27 (r : R) (hr : hz r) : D 0 (some ![1, 1, 0, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_27_6, d0_27_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_27_12, d0_27_13, d0_27_14, d0_27_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_27_19, absurd hr (by decide), absurd hr (by decide), d0_27_22, d0_27_23, absurd hr (by decide), d0_27_25, absurd hr (by decide), d0_27_27, d0_27_28, d0_27_29, d0_27_30, d0_27_31]

lemma Dz_28 (r : R) (hr : hz r) : D 0 (some ![1, 1, 1, 0, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_28_6, d0_28_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_28_12, d0_28_13, d0_28_14, d0_28_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_28_19, absurd hr (by decide), absurd hr (by decide), d0_28_22, d0_28_23, absurd hr (by decide), d0_28_25, absurd hr (by decide), d0_28_27, d0_28_28, d0_28_29, d0_28_30, d0_28_31]

lemma Dz_29 (r : R) (hr : hz r) : D 0 (some ![1, 1, 1, 0, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_29_6, d0_29_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_29_12, d0_29_13, d0_29_14, d0_29_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_29_19, absurd hr (by decide), absurd hr (by decide), d0_29_22, d0_29_23, absurd hr (by decide), d0_29_25, absurd hr (by decide), d0_29_27, d0_29_28, d0_29_29, d0_29_30, d0_29_31]

lemma Dz_30 (r : R) (hr : hz r) : D 0 (some ![1, 1, 1, 1, 0]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_30_6, d0_30_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_30_12, d0_30_13, d0_30_14, d0_30_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_30_19, absurd hr (by decide), absurd hr (by decide), d0_30_22, d0_30_23, absurd hr (by decide), d0_30_25, absurd hr (by decide), d0_30_27, d0_30_28, d0_30_29, d0_30_30, d0_30_31]

lemma Dz_31 (r : R) (hr : hz r) : D 0 (some ![1, 1, 1, 1, 1]) r = 0 := by
  rw [eR r] at hr ⊢
  generalize r 0 = b0, r 1 = b1, r 2 = b2, r 3 = b3, r 4 = b4 at hr ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4
  exacts [absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_31_6, d0_31_7, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_31_12, d0_31_13, d0_31_14, d0_31_15, absurd hr (by decide), absurd hr (by decide), absurd hr (by decide), d0_31_19, absurd hr (by decide), absurd hr (by decide), d0_31_22, d0_31_23, absurd hr (by decide), d0_31_25, absurd hr (by decide), d0_31_27, d0_31_28, d0_31_29, d0_31_30, d0_31_31]

lemma D_zero (p : Option R) (r : R) (hp : ∀ p', p = some p' → hz p') : D 0 p r = 0 := by
  by_cases hr : hz r
  · rcases p with _ | q
    · exact Dz_n r hr
    · have hq := hp q rfl
      rw [eR q] at hq ⊢
      generalize q 0 = c0, q 1 = c1, q 2 = c2, q 3 = c3, q 4 = c4 at hq ⊢
      fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4
      exacts [absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), Dz_6 r hr, Dz_7 r hr, absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), Dz_12 r hr, Dz_13 r hr, Dz_14 r hr, Dz_15 r hr, absurd hq (by decide), absurd hq (by decide), absurd hq (by decide), Dz_19 r hr, absurd hq (by decide), absurd hq (by decide), Dz_22 r hr, Dz_23 r hr, absurd hq (by decide), Dz_25 r hr, absurd hq (by decide), Dz_27 r hr, Dz_28 r hr, Dz_29 r hr, Dz_30 r hr, Dz_31 r hr]
  · exact D_bad 0 p r hr

lemma D_all (m : ℕ) : ∀ p r, (∀ p', p = some p' → hz p') → D m p r = 0 := by
  induction m with
  | zero => exact D_zero
  | succ m ih =>
    intro p r hp
    rw [D_succ]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hw
    · exact ih (some r) s (fun p' h => by cases h; exact hw.1)
    · rfl

theorem a_rec (m : ℕ) : a (m + 5) = (4 : ℤ) * a (m + 4) + (-6 : ℤ) * a (m + 3) + (4 : ℤ) * a (m + 2) + (-1 : ℤ) * a (m + 1) := by
  have h1 : a (m + 1) = ∑ r : R, (F (m + 0) none r : ℤ) := by
    rw [show m + 1 = (m + 0) + 1 from rfl, a_eq]; rfl
  have h2 : a (m + 2) = ∑ r : R, (F (m + 1) none r : ℤ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, a_eq]
  have h3 : a (m + 3) = ∑ r : R, (F (m + 2) none r : ℤ) := by
    rw [show m + 3 = (m + 2) + 1 from rfl, a_eq]
  have h4 : a (m + 4) = ∑ r : R, (F (m + 3) none r : ℤ) := by
    rw [show m + 4 = (m + 3) + 1 from rfl, a_eq]
  have h5 : a (m + 5) = ∑ r : R, (F (m + 4) none r : ℤ) := by
    rw [show m + 5 = (m + 4) + 1 from rfl, a_eq]
  rw [h5, h4, h3, h2, h1]
  have hf : ∀ r, (F (m + 4) none r : ℤ) = (4 : ℤ) * (F (m + 3) none r : ℤ) + (-6 : ℤ) * (F (m + 2) none r : ℤ) + (4 : ℤ) * (F (m + 1) none r : ℤ) + (-1 : ℤ) * (F (m + 0) none r : ℤ) := fun r => by
    have := D_all m none r (fun p' h => by cases h); unfold D at this; linarith
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma a1 : a 1 = 15 := by
  rw [show 1 = 0 + 1 by rfl, a_eq, sumL]; simp only [fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26, v0_n_6, v0_n_7, v0_n_12, v0_n_13, v0_n_14, v0_n_15, v0_n_19, v0_n_22, v0_n_23, v0_n_25, v0_n_27, v0_n_28, v0_n_29, v0_n_30, v0_n_31]; norm_num

lemma a2 : a 2 = 225 := by
  rw [show 2 = 1 + 1 by rfl, a_eq, sumL]; simp only [fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26, v1_n_6, v1_n_7, v1_n_12, v1_n_13, v1_n_14, v1_n_15, v1_n_19, v1_n_22, v1_n_23, v1_n_25, v1_n_27, v1_n_28, v1_n_29, v1_n_30, v1_n_31]; norm_num

lemma a3 : a 3 = 825 := by
  rw [show 3 = 2 + 1 by rfl, a_eq, sumL]; simp only [fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26, v2_n_6, v2_n_7, v2_n_12, v2_n_13, v2_n_14, v2_n_15, v2_n_19, v2_n_22, v2_n_23, v2_n_25, v2_n_27, v2_n_28, v2_n_29, v2_n_30, v2_n_31]; norm_num

lemma a4 : a 4 = 1995 := by
  rw [show 4 = 3 + 1 by rfl, a_eq, sumL]; simp only [fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26, v3_n_6, v3_n_7, v3_n_12, v3_n_13, v3_n_14, v3_n_15, v3_n_19, v3_n_22, v3_n_23, v3_n_25, v3_n_27, v3_n_28, v3_n_29, v3_n_30, v3_n_31]; norm_num

lemma a5 : a 5 = 3915 := by
  rw [show 5 = 4 + 1 by rfl, a_eq, sumL]; simp only [fb_0, fb_1, fb_2, fb_3, fb_4, fb_5, fb_8, fb_9, fb_10, fb_11, fb_16, fb_17, fb_18, fb_20, fb_21, fb_24, fb_26, v4_n_6, v4_n_7, v4_n_12, v4_n_13, v4_n_14, v4_n_15, v4_n_19, v4_n_22, v4_n_23, v4_n_25, v4_n_27, v4_n_28, v4_n_29, v4_n_30, v4_n_31]; norm_num

open PowerSeries in
theorem full :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 4 : PowerSeries ℚ) = 15 * X * (1 + 11 * X + X ^ 2 - X ^ 3)) ∧
    (∀ n : ℕ, 5 ≤ n → (a n : ℚ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)) := by
  have hrec : ∀ m : ℕ, (a (m + 5) : ℚ) = 4 * a (m + 4) - 6 * a (m + 3) + 4 * a (m + 2) - a (m + 1) := by
    intro m
    have := congrArg (Int.cast : ℤ → ℚ) (a_rec m)
    push_cast at this
    linarith
  refine ⟨?_, fun n hn => ?_⟩
  · set b := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) with hb
    have hL : b * ((1 - X) ^ 4 : PowerSeries ℚ) = b + C (-4 : ℚ) * (b * X ^ 1) + C (6 : ℚ) * (b * X ^ 2) +
        C (-4 : ℚ) * (b * X ^ 3) + C (1 : ℚ) * (b * X ^ 4) := by
      simp only [map_neg, map_ofNat, map_one]; ring
    have hR : (15 * X * (1 + 11 * X + X ^ 2 - X ^ 3) : PowerSeries ℚ) = C (15 : ℚ) * X ^ 1 +
        C (165 : ℚ) * X ^ 2 + C (15 : ℚ) * X ^ 3 + C (-15 : ℚ) * X ^ 4 := by
      simp only [map_neg, map_ofNat]; ring
    rw [hL, hR]
    ext c
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', hb, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge c 5 with h | h
    · interval_cases c <;> simp [a1, a2, a3, a4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, c = m + 5 := ⟨c - 5, by omega⟩
      have hr := hrec m
      simp (disch := omega) only [if_pos, if_neg, show m + 5 - 1 = m + 4 by omega,
        show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
        show m + 5 - 4 = m + 1 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [hrec m, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]

end OMA.P_oeis_a207596

theorem OMA.solution : type_of% @OMA.S_oeis_a207596.main := OMA.P_oeis_a207596.full
