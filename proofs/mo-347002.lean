import OMAStatements.S_mo_347002
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

namespace OMA_mo_347002

open Finset OMA.S_mo_347002

/-! ### Part 1: Vector space and algebra laws for `CayleyDickson n` -/

private noncomputable local instance q1 : (n : ℕ) → AddCommGroup (CayleyDickson n)
  | 0 => inferInstanceAs (AddCommGroup ℝ)
  | n + 1 =>
    letI := q1 n
    Prod.instAddCommGroup

private noncomputable local instance q2 : (n : ℕ) → Module ℝ (CayleyDickson n)
  | 0 => inferInstanceAs (Module ℝ ℝ)
  | n + 1 =>
    letI := q1 n
    letI := q2 n
    Prod.instModule

private lemma q3 (n : ℕ) : cdZero n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih ih

private lemma q4 (n : ℕ) (x y : CayleyDickson n) : cdAdd n x y = x + y := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1 y.1) (ih x.2 y.2)

private lemma q5 (n : ℕ) (x : CayleyDickson n) : cdNeg n x = -x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (ih x.1) (ih x.2)

private lemma q6 (n : ℕ) (x y : CayleyDickson n) :
    cdConjugate n (x + y) = cdConjugate n x + cdConjugate n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih x.1 y.1)
    change cdNeg n (x.2 + y.2) = cdNeg n x.2 + cdNeg n y.2
    rw [q5, q5, q5, neg_add]

private lemma q7 (n : ℕ) (r : ℝ) (x : CayleyDickson n) :
    cdConjugate n (r • x) = r • cdConjugate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih x.1)
    change cdNeg n (r • x.2) = r • cdNeg n x.2
    rw [q5, q5, smul_neg]

private lemma q8 (n : ℕ) : cdConjugate n 0 = 0 := by
  have h := q7 n 0 0
  simpa using h

private lemma q9 (n : ℕ) : cdConjugate n (cdOne n) = cdOne n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext ih
    change cdNeg n (cdZero n) = cdZero n
    rw [q5, q3, neg_zero]

private lemma q10 (n : ℕ) :
    (∀ x₁ x₂ y : CayleyDickson n, cdMul n (x₁ + x₂) y = cdMul n x₁ y + cdMul n x₂ y) ∧
    (∀ x y₁ y₂ : CayleyDickson n, cdMul n x (y₁ + y₂) = cdMul n x y₁ + cdMul n x y₂) ∧
    (∀ (r : ℝ) (x y : CayleyDickson n), cdMul n (r • x) y = r • cdMul n x y) ∧
    (∀ (r : ℝ) (x y : CayleyDickson n), cdMul n x (r • y) = r • cdMul n x y) := by
  induction n with
  | zero =>
    refine ⟨fun x₁ x₂ y => add_mul x₁ x₂ y, fun x y₁ y₂ => mul_add x y₁ y₂,
      fun r x y => mul_assoc r x y, fun r x y => by show x * (r * y) = r * (x * y); ring⟩
  | succ n ih =>
    rcases ih with ⟨hal, har, hsl, hsr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      apply Prod.ext
      · change cdAdd n (cdMul n (x₁.1 + x₂.1) y.1)
            (cdNeg n (cdMul n (cdConjugate n y.2) (x₁.2 + x₂.2))) =
          cdAdd n (cdMul n x₁.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x₁.2)) +
          cdAdd n (cdMul n x₂.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x₂.2))
        simp only [q4, q5, hal, har, neg_add]
        abel
      · change cdAdd n (cdMul n y.2 (x₁.1 + x₂.1))
            (cdMul n (x₁.2 + x₂.2) (cdConjugate n y.1)) =
          cdAdd n (cdMul n y.2 x₁.1) (cdMul n x₁.2 (cdConjugate n y.1)) +
          cdAdd n (cdMul n y.2 x₂.1) (cdMul n x₂.2 (cdConjugate n y.1))
        simp only [q4, hal, har]
        abel
    · intro x y₁ y₂
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (y₁.1 + y₂.1))
            (cdNeg n (cdMul n (cdConjugate n (y₁.2 + y₂.2)) x.2)) =
          cdAdd n (cdMul n x.1 y₁.1) (cdNeg n (cdMul n (cdConjugate n y₁.2) x.2)) +
          cdAdd n (cdMul n x.1 y₂.1) (cdNeg n (cdMul n (cdConjugate n y₂.2) x.2))
        simp only [q4, q5, q6, hal, har, neg_add]
        abel
      · change cdAdd n (cdMul n (y₁.2 + y₂.2) x.1)
            (cdMul n x.2 (cdConjugate n (y₁.1 + y₂.1))) =
          cdAdd n (cdMul n y₁.2 x.1) (cdMul n x.2 (cdConjugate n y₁.1)) +
          cdAdd n (cdMul n y₂.2 x.1) (cdMul n x.2 (cdConjugate n y₂.1))
        simp only [q4, q6, hal, har]
        abel
    · intro r x y
      apply Prod.ext
      · change cdAdd n (cdMul n (r • x.1) y.1)
            (cdNeg n (cdMul n (cdConjugate n y.2) (r • x.2))) =
          r • cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))
        simp only [q4, q5, hsl, hsr, smul_add, smul_neg]
      · change cdAdd n (cdMul n y.2 (r • x.1)) (cdMul n (r • x.2) (cdConjugate n y.1)) =
          r • cdAdd n (cdMul n y.2 x.1) (cdMul n x.2 (cdConjugate n y.1))
        simp only [q4, hsl, hsr, smul_add]
    · intro r x y
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (r • y.1))
            (cdNeg n (cdMul n (cdConjugate n (r • y.2)) x.2)) =
          r • cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))
        simp only [q4, q5, q7, hsl, hsr, smul_add, smul_neg]
      · change cdAdd n (cdMul n (r • y.2) x.1) (cdMul n x.2 (cdConjugate n (r • y.1))) =
          r • cdAdd n (cdMul n y.2 x.1) (cdMul n x.2 (cdConjugate n y.1))
        simp only [q4, q7, hsl, hsr, smul_add]

private lemma q11 (n : ℕ) (x₁ x₂ y : CayleyDickson n) :
    cdMul n (x₁ + x₂) y = cdMul n x₁ y + cdMul n x₂ y :=
  (q10 n).1 x₁ x₂ y

private lemma q12 (n : ℕ) (x y₁ y₂ : CayleyDickson n) :
    cdMul n x (y₁ + y₂) = cdMul n x y₁ + cdMul n x y₂ :=
  (q10 n).2.1 x y₁ y₂

private lemma q13 (n : ℕ) (r : ℝ) (x y : CayleyDickson n) :
    cdMul n (r • x) y = r • cdMul n x y :=
  (q10 n).2.2.1 r x y

private lemma q14 (n : ℕ) (r : ℝ) (x y : CayleyDickson n) :
    cdMul n x (r • y) = r • cdMul n x y :=
  (q10 n).2.2.2 r x y

private lemma q15 (n : ℕ) (y : CayleyDickson n) : cdMul n 0 y = 0 := by
  have h := q13 n 0 0 y
  simpa using h

private lemma q16 (n : ℕ) (x : CayleyDickson n) : cdMul n x 0 = 0 := by
  have h := q14 n 0 x 0
  simpa using h

private lemma q17 (n : ℕ) (x y : CayleyDickson n) :
    cdMul n (-x) y = -cdMul n x y := by
  have h := q13 n (-1) x y
  simpa using h

private lemma q18 (n : ℕ) (x y : CayleyDickson n) :
    cdMul n x (-y) = -cdMul n x y := by
  have h := q14 n (-1) x y
  simpa using h

private lemma q19 (n : ℕ) :
    (∀ x : CayleyDickson n, cdMul n (cdOne n) x = x) ∧
    (∀ x : CayleyDickson n, cdMul n x (cdOne n) = x) := by
  induction n with
  | zero => exact ⟨one_mul, mul_one⟩
  | succ n ih =>
    rcases ih with ⟨hl, hr⟩
    constructor
    · intro x
      apply Prod.ext
      · change cdAdd n (cdMul n (cdOne n) x.1) (cdNeg n (cdMul n (cdConjugate n x.2) (cdZero n))) = x.1
        rw [q4, q5, q3, hl, q16, neg_zero, add_zero]
      · change cdAdd n (cdMul n x.2 (cdOne n)) (cdMul n (cdZero n) (cdConjugate n x.1)) = x.2
        rw [q4, q3, hr, q15, add_zero]
    · intro x
      apply Prod.ext
      · change cdAdd n (cdMul n x.1 (cdOne n)) (cdNeg n (cdMul n (cdConjugate n (cdZero n)) x.2)) = x.1
        rw [q4, q5, q3, hr, q8, q15, neg_zero, add_zero]
      · change cdAdd n (cdMul n (cdZero n) x.1) (cdMul n x.2 (cdConjugate n (cdOne n))) = x.2
        rw [q4, q3, q15, zero_add, q9, hr]

private lemma q20 (n : ℕ) (x : CayleyDickson n) : cdMul n (cdOne n) x = x :=
  (q19 n).1 x

/-! ### Part 2: Formal differences `q21` encoding negation in `(+, *, 0, 1)` -/

private abbrev q21 := Term × Term

private noncomputable def q22 (n : ℕ) (a : ℕ → CayleyDickson n) (d : q21) :
    CayleyDickson n :=
  evaluate n a d.1 - evaluate n a d.2

private def q23 : q21 := (.zero, .zero)
private def q24 : q21 := (.one, .zero)
private def q25 (i : ℕ) : q21 := (.variable i, .zero)
private def q26 (p q : q21) : q21 := (.add p.1 q.1, .add p.2 q.2)
private def q27 (p : q21) : q21 := (p.2, p.1)
private def q28 (p q : q21) : q21 := q26 p (q27 q)
private def q29 (p q : q21) : q21 :=
  (.add (.mul p.1 q.1) (.mul p.2 q.2), .add (.mul p.1 q.2) (.mul p.2 q.1))

private def q30 : List q21 → q21
  | [] => q23
  | d :: ds => q26 d (q30 ds)

private def q31 : List q21 → q21
  | [] => q24
  | d :: ds => q29 d (q31 ds)

private noncomputable def q32 (n : ℕ) : List (CayleyDickson n) → CayleyDickson n
  | [] => cdOne n
  | x :: xs => cdMul n x (q32 n xs)

private lemma q33 (n : ℕ) (a : ℕ → CayleyDickson n) :
    q22 n a q23 = 0 := by
  simp [q22, q23, evaluate, q3]

private lemma q34 (n : ℕ) (a : ℕ → CayleyDickson n) :
    q22 n a q24 = cdOne n := by
  simp [q22, q24, evaluate, q3]

private lemma q35 (n : ℕ) (a : ℕ → CayleyDickson n) (i : ℕ) :
    q22 n a (q25 i) = a i := by
  simp [q22, q25, evaluate, q3]

private lemma q36 (n : ℕ) (a : ℕ → CayleyDickson n) (p q : q21) :
    q22 n a (q26 p q) = q22 n a p + q22 n a q := by
  simp only [q22, q26, evaluate, q4]
  abel

private lemma q37 (n : ℕ) (a : ℕ → CayleyDickson n) (p : q21) :
    q22 n a (q27 p) = -q22 n a p := by
  simp only [q22, q27]
  abel

private lemma q38 (n : ℕ) (a : ℕ → CayleyDickson n) (p q : q21) :
    q22 n a (q28 p q) = q22 n a p - q22 n a q := by
  rw [q28, q36, q37, sub_eq_add_neg]

private lemma q39 (n : ℕ) (a : ℕ → CayleyDickson n) (p q : q21) :
    q22 n a (q29 p q) = cdMul n (q22 n a p) (q22 n a q) := by
  simp only [q22, q29, evaluate, q4, sub_eq_add_neg,
    q11, q12, q17, q18]
  abel

private lemma q40 (n : ℕ) (a : ℕ → CayleyDickson n) (L : List q21) :
    q22 n a (q30 L) = (L.map (q22 n a)).sum := by
  induction L with
  | nil => exact q33 n a
  | cons d ds ih =>
    simp only [q30, List.map_cons, List.sum_cons, q36, ih]

private lemma q41 (n : ℕ) (a : ℕ → CayleyDickson n) (L : List q21) :
    q22 n a (q31 L) = q32 n (L.map (q22 n a)) := by
  induction L with
  | nil => exact q34 n a
  | cons d ds ih =>
    simp only [q31, List.map_cons, q32, q39, ih]

private lemma q42 (n : ℕ) (a : ℕ → CayleyDickson n) (d : q21) :
    q22 n a d = 0 ↔ evaluate n a d.1 = evaluate n a d.2 :=
  sub_eq_zero

/-! ### Part 3: Separating 17-variable alternating identity -/

private def q43 (w t : q21) : q21 :=
  q28 t (q29 w (q29 t w))

private def q44 (t : q21) : q21 :=
  q43 (q25 18) (q43 (q25 17) t)

private def q45 (k : Fin 17) (t : q21) : q21 :=
  q44 (q29 t (q25 (19 + k.val)))

private def q46 (σ : Equiv.Perm (Fin 17)) : q21 :=
  q31 ((List.finRange 17).map fun k => q45 k (q25 (σ k).val))

private noncomputable def q47 (σ : Equiv.Perm (Fin 17)) : q21 :=
  if Equiv.Perm.sign σ = 1 then q46 σ else q27 (q46 σ)

private noncomputable def q48 : q21 :=
  q30 ((Finset.univ : Finset (Equiv.Perm (Fin 17))).toList.map q47)

private noncomputable def q49 (n : ℕ) (w x : CayleyDickson n) : CayleyDickson n :=
  x - cdMul n w (cdMul n x w)

private noncomputable def q50 (n : ℕ) (u v x : CayleyDickson n) : CayleyDickson n :=
  q49 n v (q49 n u x)

private noncomputable def q51 (n : ℕ) (u v y x : CayleyDickson n) : CayleyDickson n :=
  q50 n u v (cdMul n x y)

private lemma q52 (n : ℕ) (w x₁ x₂ : CayleyDickson n) :
    q49 n w (x₁ + x₂) = q49 n w x₁ + q49 n w x₂ := by
  simp only [q49, q11, q12]
  abel

private lemma q53 (n : ℕ) (w : CayleyDickson n) (r : ℝ) (x : CayleyDickson n) :
    q49 n w (r • x) = r • q49 n w x := by
  simp only [q49, q13, q14, smul_sub]

private lemma q54 (n : ℕ) (u v y x₁ x₂ : CayleyDickson n) :
    q51 n u v y (x₁ + x₂) = q51 n u v y x₁ + q51 n u v y x₂ := by
  simp only [q51, q50, q11, q52]

private lemma q55 (n : ℕ) (u v y : CayleyDickson n) (r : ℝ) (x : CayleyDickson n) :
    q51 n u v y (r • x) = r • q51 n u v y x := by
  simp only [q51, q50, q13, q53]

private lemma q56 (n : ℕ) (a : ℕ → CayleyDickson n) (k : Fin 17) (t : q21) :
    q22 n a (q45 k t) = q51 n (a 17) (a 18) (a (19 + k.val)) (q22 n a t) := by
  simp only [q45, q44, q43, q51, q50, q49,
    q38, q39, q35]

private lemma q57 (n : ℕ) (a : ℕ → CayleyDickson n) :
    q22 n a q48 =
      ∑ σ : Equiv.Perm (Fin 17),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          q32 n ((List.finRange 17).map fun k =>
            q51 n (a 17) (a 18) (a (19 + k.val)) (a (σ k).val)) := by
  unfold q48
  rw [q40, List.map_map]
  have htoList : (List.map (q22 n a ∘ q47) (Finset.univ : Finset (Equiv.Perm (Fin 17))).toList).sum =
      ∑ σ : Equiv.Perm (Fin 17), (q22 n a ∘ q47) σ := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [htoList]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Function.comp_apply, q47]
  split_ifs with h
  · rw [q46, q41, List.map_map]
    simp only [h, Units.val_one, Int.cast_one, one_smul]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, q56, q35]
  · rw [q37, q46, q41, List.map_map]
    have hneg : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · exact absurd h1 h
      · exact h2
    simp only [hneg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, q56, q35]

/-! ### Part 4: `IsIdentity 4 q48.1 q48.2` via linear dependence in dim 16 -/

private lemma q58 :
    ∀ (d : ℕ) (v : Fin (d + 1) → Fin d → ℝ),
      ∃ c : Fin (d + 1) → ℝ, (∃ j : Fin (d + 1), c j ≠ 0) ∧
        ∀ m : Fin d, ∑ i : Fin (d + 1), c i * v i m = 0 := by
  intro d
  induction d with
  | zero =>
    intro v
    exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun m => Fin.elim0 m⟩
  | succ d ih =>
    intro v
    by_cases hall : ∀ i : Fin (d + 2), v i (Fin.last d) = 0
    · let v' : Fin (d + 1) → Fin d → ℝ := fun i m => v i.castSucc m.castSucc
      obtain ⟨c', ⟨j', hj'⟩, hsum'⟩ := ih v'
      refine ⟨fun i => if h : i.val < d + 1 then c' ⟨i.val, h⟩ else 0, ?_, ?_⟩
      · refine ⟨j'.castSucc, ?_⟩
        simpa [Fin.val_castSucc, j'.isLt] using hj'
      · intro m
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬((Fin.last (d + 1)).val < d + 1) := by simp
        simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, hlast, zero_mul, add_zero]
        refine Fin.lastCases ?_ ?_ m
        · apply Finset.sum_eq_zero
          intro i _
          rw [hall, mul_zero]
        · intro m'
          exact hsum' m'
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      let v' : Fin (d + 1) → Fin d → ℝ := fun i m =>
        v (k.succAbove i) m.castSucc -
          (v (k.succAbove i) (Fin.last d) / v k (Fin.last d)) * v k m.castSucc
      obtain ⟨c', ⟨j', hj'⟩, hsum'⟩ := ih v'
      let c : Fin (d + 2) → ℝ := fun i =>
        match finSuccEquiv' k i with
        | none => -(∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d)))
        | some r => c' r
      have hck : c k = -(∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d))) := by
        simp [c]
      have hcs : ∀ r : Fin (d + 1), c (k.succAbove r) = c' r := fun r => by
        simp [c]
      refine ⟨c, ⟨k.succAbove j', by rw [hcs]; exact hj'⟩, ?_⟩
      intro m
      rw [← Equiv.sum_comp (finSuccEquiv' k).symm]
      rw [Fintype.sum_option]
      simp only [finSuccEquiv'_symm_none, finSuccEquiv'_symm_some, hck, hcs]
      refine Fin.lastCases ?_ ?_ m
      · rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
        apply Finset.sum_congr rfl
        intro r _
        field_simp [hk]
      · intro m'
        have h := hsum' m'
        simp only [v', mul_sub, Finset.sum_sub_distrib] at h
        rw [neg_mul, Finset.sum_mul]
        have h2 : ∑ r : Fin (d + 1), c' r * (v (k.succAbove r) (Fin.last d) / v k (Fin.last d)) *
              v k m'.castSucc =
            ∑ r : Fin (d + 1), c' r * ((v (k.succAbove r) (Fin.last d) / v k (Fin.last d)) *
              v k m'.castSucc) :=
          Finset.sum_congr rfl (fun r _ => by ring)
        rw [h2]
        linarith

private noncomputable def q59 : (n : ℕ) → CayleyDickson n → (Fin (2 ^ n) → ℝ)
  | 0, x => fun _ => x
  | n + 1, x => fun i =>
      if h : i.val < 2 ^ n then
        q59 n x.1 ⟨i.val, h⟩
      else
        q59 n x.2 ⟨i.val - 2 ^ n, by
          have hi : i.val < 2 ^ (n + 1) := i.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩

private lemma q60 (n : ℕ) : Function.Injective (q59 n) := by
  induction n with
  | zero =>
    intro x y h
    exact congrFun h 0
  | succ n ih =>
    intro x y h
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    apply Prod.ext
    · apply ih
      funext i
      have hi : i.val < 2 ^ (n + 1) := by have := i.isLt; omega
      have h1 := congrFun h ⟨i.val, hi⟩
      simpa [q59, i.isLt] using h1
    · apply ih
      funext i
      have hi : i.val + 2 ^ n < 2 ^ (n + 1) := by have := i.isLt; omega
      have h2 := congrFun h ⟨i.val + 2 ^ n, hi⟩
      have hnot : ¬(i.val + 2 ^ n < 2 ^ n) := by omega
      simp only [q59, hnot, ↓reduceDIte] at h2
      have hsub : (⟨i.val + 2 ^ n - 2 ^ n, by omega⟩ : Fin (2 ^ n)) = i := by
        ext
        exact Nat.add_sub_cancel i.val (2 ^ n)
      simpa [hsub] using h2

private lemma q61 (n : ℕ) (i : Fin (2 ^ n)) : q59 n 0 i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q59]
    split_ifs with h
    · exact ih _
    · exact ih _

private lemma q62 (n : ℕ) (x y : CayleyDickson n) (i : Fin (2 ^ n)) :
    q59 n (x + y) i = q59 n x i + q59 n y i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q59]
    split_ifs with h
    · exact ih x.1 y.1 _
    · exact ih x.2 y.2 _

private lemma q63 (n : ℕ) (r : ℝ) (x : CayleyDickson n) (i : Fin (2 ^ n)) :
    q59 n (r • x) i = r * q59 n x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q59]
    split_ifs with h
    · exact ih x.1 _
    · exact ih x.2 _

private lemma q64 {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → CayleyDickson n) (m : Fin (2 ^ n)) :
    q59 n (∑ i ∈ s, f i) m = ∑ i ∈ s, q59 n (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q61 n m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, q62, ih]

private lemma q65 (v : Fin 17 → CayleyDickson 4) :
    ∃ c : Fin 17 → ℝ, (∃ j : Fin 17, c j ≠ 0) ∧ ∑ i : Fin 17, c i • v i = 0 := by
  obtain ⟨c, hc, hsum⟩ := q58 16 (fun i => q59 4 (v i))
  refine ⟨c, hc, q60 4 ?_⟩
  funext m
  rw [q64, q61]
  have hsmul : ∀ i : Fin 17, q59 4 (c i • v i) m = c i * q59 4 (v i) m :=
    fun i => q63 4 (c i) (v i) m
  simp_rw [hsmul]
  exact hsum m

private lemma q66 {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (l : List α), l.Nodup → ∀ (k₀ : α) (f₁ f₂ f : α → CayleyDickson n),
      (∀ k ≠ k₀, f₁ k = f k ∧ f₂ k = f k) →
      k₀ ∈ l →
      q32 n (l.map fun k => if k = k₀ then f₁ k₀ + f₂ k₀ else f k) =
        q32 n (l.map f₁) + q32 n (l.map f₂) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ hmem; simp at hmem
  | cons a as ih =>
    intro hnd k₀ f₁ f₂ f heq hmem
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, has_nd⟩
    by_cases hak : a = k₀
    · subst hak
      have hmap1 : as.map (fun k => if k = a then f₁ a + f₂ a else f k) = as.map f₁ := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        simp [hne, (heq k hne).1]
      have hmap2 : as.map f₂ = as.map f₁ := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        rw [(heq k hne).1, (heq k hne).2]
      simp only [List.map_cons, ↓reduceIte, q32, hmap1, hmap2, q11]
    · have hmem' : k₀ ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact absurd rfl hak
        · exact hm
      simp only [List.map_cons, hak, ↓reduceIte, q32]
      rw [ih has_nd k₀ f₁ f₂ f heq hmem']
      rw [(heq a hak).1, (heq a hak).2, q12]

private lemma q67 {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (l : List α), l.Nodup → ∀ (k₀ : α) (r : ℝ) (f : α → CayleyDickson n),
      k₀ ∈ l →
      q32 n (l.map fun k => if k = k₀ then r • f k₀ else f k) =
        r • q32 n (l.map f) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hmem; simp at hmem
  | cons a as ih =>
    intro hnd k₀ r f hmem
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, has_nd⟩
    by_cases hak : a = k₀
    · subst hak
      have hmap : as.map (fun k => if k = a then r • f a else f k) = as.map f := by
        apply List.map_congr_left
        intro k hk
        have hne : k ≠ a := fun h => ha_not (h ▸ hk)
        simp [hne]
      simp only [List.map_cons, ↓reduceIte, q32, hmap, q13]
    · have hmem' : k₀ ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact absurd rfl hak
        · exact hm
      simp only [List.map_cons, hak, ↓reduceIte, q32]
      rw [ih has_nd k₀ r f hmem', q14]

private noncomputable def q68 (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (w : Fin 17 → CayleyDickson 4) : CayleyDickson 4 :=
  ∑ σ : Equiv.Perm (Fin 17),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      q32 4 ((List.finRange 17).map fun k => L k (w (σ k)))

private lemma q69 (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (w : Fin 17 → CayleyDickson 4) {i j : Fin 17} (hij : i ≠ j) (hw : w i = w j) :
    q68 L w = 0 := by
  have hneg : q68 L w = -q68 L w := by
    unfold q68
    rw [← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))]
    apply Finset.sum_congr rfl
    intro σ _
    have hval : ∀ k : Fin 17, w ((Equiv.swap i j * σ) k) = w (σ k) := by
      intro k
      change w (Equiv.swap i j (σ k)) = w (σ k)
      by_cases h1 : σ k = i
      · rw [h1, Equiv.swap_apply_left, hw]
      · by_cases h2 : σ k = j
        · rw [h2, Equiv.swap_apply_right, hw]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsign : ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) =
        -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    change ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) •
        q32 4 ((List.finRange 17).map fun k => L k (w ((Equiv.swap i j * σ) k))) = _
    simp only [hsign, hval, neg_smul]
  have h2 : (2 : ℝ) • q68 L w = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (q68 L w)]
    rw [← hneg]
  have h1 := congrArg (fun z => ((2 : ℝ)⁻¹) • z) h2
  simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_zero] at h1
  exact h1

private lemma q70 (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLadd : ∀ k x y, L k (x + y) = L k x + L k y)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (u v : CayleyDickson 4) :
    q68 L (Function.update w j (u + v)) =
      q68 L (Function.update w j u) + q68 L (Function.update w j v) := by
  unfold q68
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← smul_add]
  congr 1
  let k₀ : Fin 17 := σ.symm j
  have hk₀ : σ k₀ = j := σ.apply_symm_apply j
  have hrew : ((List.finRange 17).map fun k => L k (Function.update w j (u + v) (σ k))) =
      ((List.finRange 17).map fun k =>
        if k = k₀ then L k₀ u + L k₀ v else L k (w (σ k))) := by
    apply List.map_congr_left
    intro k _
    by_cases hkk : k = k₀
    · subst hkk
      simp [hk₀, hLadd]
    · have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [hkk, Function.update_of_ne hne]
  rw [hrew]
  have hlin := q66 4 (List.finRange 17) (List.nodup_finRange 17) k₀
    (fun k => L k (Function.update w j u (σ k)))
    (fun k => L k (Function.update w j v (σ k)))
    (fun k => L k (w (σ k)))
    (fun k hkk => by
      have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [Function.update_of_ne hne])
    (List.mem_finRange k₀)
  simpa [hk₀] using hlin

private lemma q71 (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (r : ℝ) (u : CayleyDickson 4) :
    q68 L (Function.update w j (r • u)) = r • q68 L (Function.update w j u) := by
  unfold q68
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_comm]
  congr 1
  let k₀ : Fin 17 := σ.symm j
  have hk₀ : σ k₀ = j := σ.apply_symm_apply j
  have hrew : ((List.finRange 17).map fun k => L k (Function.update w j (r • u) (σ k))) =
      ((List.finRange 17).map fun k =>
        if k = k₀ then r • L k₀ (Function.update w j u (σ k₀))
        else L k (Function.update w j u (σ k))) := by
    apply List.map_congr_left
    intro k _
    by_cases hkk : k = k₀
    · subst hkk
      simp [hk₀, hLsmul]
    · have hne : σ k ≠ j := fun h => hkk (σ.injective (h.trans hk₀.symm))
      simp [hkk, Function.update_of_ne hne]
  rw [hrew]
  exact q67 4 (List.finRange 17) (List.nodup_finRange 17) k₀ r
    (fun k => L k (Function.update w j u (σ k))) (List.mem_finRange k₀)

private lemma q72 {ι : Type*} (s : Finset ι)
    (L : Fin 17 → CayleyDickson 4 → CayleyDickson 4)
    (hLadd : ∀ k x y, L k (x + y) = L k x + L k y)
    (hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x)
    (w : Fin 17 → CayleyDickson 4) (j : Fin 17) (f : ι → CayleyDickson 4) :
    q68 L (Function.update w j (∑ i ∈ s, f i)) =
      ∑ i ∈ s, q68 L (Function.update w j (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : CayleyDickson 4) = (0 : ℝ) • (0 : CayleyDickson 4) := (zero_smul ℝ _).symm
    conv_lhs => rw [h0]
    rw [q71 L hLsmul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, q70 L hLadd, ih]

private lemma q73 : IsIdentity 4 q48.1 q48.2 := by
  intro a
  rw [← q42 4 a q48, q57]
  let L : Fin 17 → CayleyDickson 4 → CayleyDickson 4 :=
    fun k x => q51 4 (a 17) (a 18) (a (19 + k.val)) x
  let v : Fin 17 → CayleyDickson 4 := fun i => a i.val
  change q68 L v = 0
  have hLadd : ∀ k x y, L k (x + y) = L k x + L k y := fun k x y => q54 4 _ _ _ x y
  have hLsmul : ∀ k (r : ℝ) x, L k (r • x) = r • L k x := fun k r x => q55 4 _ _ _ r x
  obtain ⟨c, ⟨j, hj⟩, hsum⟩ := q65 v
  have hvj : v j = ∑ i ∈ Finset.univ.erase j, (-(c i / c j)) • v i := by
    have hsplit : c j • v j + ∑ i ∈ Finset.univ.erase j, c i • v i = 0 :=
      (Finset.add_sum_erase Finset.univ (fun i => c i • v i) (Finset.mem_univ j)).trans hsum
    have heq : c j • v j = -(∑ i ∈ Finset.univ.erase j, c i • v i) := eq_neg_of_add_eq_zero_left hsplit
    have hmul := congrArg (fun z => (c j)⁻¹ • z) heq
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hmul
    rw [hmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← neg_smul]
    congr 1
    field_simp [hj]
  have hupd : Function.update v j (v j) = v := Function.update_eq_self j v
  rw [← hupd, hvj, q72 _ L hLadd hLsmul]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  rw [q71 L hLsmul]
  have hzero : q68 L (Function.update v j (v i)) = 0 := by
    apply q69 L _ hij
    simp [Function.update_of_ne hij]
  rw [hzero, smul_zero]

/-! ### Part 5: `¬ IsIdentity 5 q48.1 q48.2` via explicit orthonormal q96 -/

private noncomputable def q74 : (n : ℕ) → CayleyDickson n → ℝ
  | 0, x => x
  | n + 1, x => q74 n x.1

private noncomputable def q75 : (n : ℕ) → CayleyDickson n → CayleyDickson n → ℝ
  | 0, x, y => x * y
  | n + 1, x, y => q75 n x.1 y.1 + q75 n x.2 y.2

private lemma q76 (n : ℕ) : q74 n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma q77 (n : ℕ) : q74 n (cdOne n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma q78 (n : ℕ) (r : ℝ) (x : CayleyDickson n) :
    q74 n (r • x) = r * q74 n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma q79 (n : ℕ) (x y : CayleyDickson n) :
    q74 n (x + y) = q74 n x + q74 n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1 y.1

private lemma q80 (n : ℕ) (x : CayleyDickson n) :
    q74 n (-x) = -q74 n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma q81 (n : ℕ) (x y : CayleyDickson n) : q75 n x y = q75 n y x := by
  induction n with
  | zero => exact mul_comm x y
  | succ n ih => simp only [q75, ih x.1 y.1, ih x.2 y.2]

private lemma q82 (n : ℕ) (x y : CayleyDickson n) :
    q75 n (-x) y = -q75 n x y := by
  induction n with
  | zero => exact neg_mul x y
  | succ n ih =>
    change q75 n (-x.1) y.1 + q75 n (-x.2) y.2 = -(q75 n x.1 y.1 + q75 n x.2 y.2)
    rw [ih, ih]
    ring

private lemma q83 (n : ℕ) (x y : CayleyDickson n) :
    q75 n x (-y) = -q75 n x y := by
  rw [q81, q82, q81]

private lemma q84 (n : ℕ) (x y : CayleyDickson n) :
    q75 n (cdConjugate n x) (cdConjugate n y) = q75 n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q75 n (cdConjugate n x.1) (cdConjugate n y.1) +
        q75 n (cdNeg n x.2) (cdNeg n y.2) = q75 n x.1 y.1 + q75 n x.2 y.2
    rw [ih, q5, q5, q82, q83, neg_neg]

private lemma q85 (n : ℕ) (x y : CayleyDickson n) :
    q74 n (cdMul n x y) = q75 n x (cdConjugate n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q74 n (cdAdd n (cdMul n x.1 y.1) (cdNeg n (cdMul n (cdConjugate n y.2) x.2))) =
      q75 n x.1 (cdConjugate n y.1) + q75 n x.2 (cdNeg n y.2)
    rw [q4, q5, q5, q79, q80, ih, ih,
      q84, q81 n y.2 x.2, q83]

private noncomputable def q86 : (n : ℕ) → CayleyDickson (n + 1)
  | 0 => (0, 1)
  | n + 1 => (q86 n, cdZero (n + 1))

private noncomputable def q87 : (n : ℕ) → CayleyDickson (n + 2)
  | 0 => ((0, 0), (1, 0))
  | n + 1 => (q87 n, cdZero (n + 2))

private noncomputable def q88 : (n : ℕ) → CayleyDickson 1 → CayleyDickson (n + 1)
  | 0, z => z
  | n + 1, z => (q88 n z, cdZero (n + 1))

private noncomputable def q89 : (n : ℕ) → CayleyDickson (n + 1) → CayleyDickson 1
  | 0, z => z
  | n + 1, z => q89 n z.1

private lemma q90 (n : ℕ) (x : CayleyDickson (n + 1)) :
    (q89 n x).1 = q74 (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih x.1

private lemma q91 (n : ℕ) : cdConjugate (n + 1) (q86 n) = -q86 n := by
  induction n with
  | zero =>
    apply Prod.ext <;> simp [q86, cdConjugate, cdNeg]
  | succ n ih =>
    apply Prod.ext ih
    change cdNeg (n + 1) (cdZero (n + 1)) = -(cdZero (n + 1))
    rw [q5]

private lemma q92 (n : ℕ) (x : CayleyDickson (n + 1)) :
    cdMul (n + 1) (cdMul (n + 1) x (q86 n)) (q86 n) = -x := by
  induction n with
  | zero =>
    rcases x with ⟨a, b⟩
    apply Prod.ext <;> simp [cdMul, cdAdd, cdNeg, cdConjugate, q86]
  | succ n ih =>
    have hstep : ∀ y : CayleyDickson (n + 2),
        cdMul (n + 2) y (q86 (n + 1)) = (cdMul (n + 1) y.1 (q86 n), -cdMul (n + 1) y.2 (q86 n)) := by
      intro y
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) y.1 (q86 n))
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) (cdZero (n + 1))) y.2)) = _
        rw [q4, q5, q3, q8, q15, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) (cdZero (n + 1)) y.1)
            (cdMul (n + 1) y.2 (cdConjugate (n + 1) (q86 n))) = _
        rw [q4, q3, q15, zero_add, q91, q18]
    rw [hstep x, hstep]
    apply Prod.ext
    · exact ih x.1
    · change -cdMul (n + 1) (-cdMul (n + 1) x.2 (q86 n)) (q86 n) = -x.2
      rw [q17, neg_neg, ih x.2]

private lemma q93 (n : ℕ) (x : CayleyDickson (n + 1)) :
    q49 (n + 1) (q86 n) x = (2 : ℝ) • q88 n (q89 n x) := by
  induction n with
  | zero =>
    rcases x with ⟨a, b⟩
    apply Prod.ext <;> (simp [q49, cdMul, cdAdd, cdNeg, cdConjugate, q86, q88, q89]; ring)
  | succ n ih =>
    have hmulR : cdMul (n + 2) x (q86 (n + 1)) =
        (cdMul (n + 1) x.1 (q86 n), -cdMul (n + 1) x.2 (q86 n)) := by
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) x.1 (q86 n))
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) (cdZero (n + 1))) x.2)) = _
        rw [q4, q5, q3, q8, q15, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) (cdZero (n + 1)) x.1)
            (cdMul (n + 1) x.2 (cdConjugate (n + 1) (q86 n))) = _
        rw [q4, q3, q15, zero_add, q91, q18]
    have hmulL : ∀ y : CayleyDickson (n + 2),
        cdMul (n + 2) (q86 (n + 1)) y = (cdMul (n + 1) (q86 n) y.1, cdMul (n + 1) y.2 (q86 n)) := by
      intro y
      apply Prod.ext
      · change cdAdd (n + 1) (cdMul (n + 1) (q86 n) y.1)
            (cdNeg (n + 1) (cdMul (n + 1) (cdConjugate (n + 1) y.2) (cdZero (n + 1)))) = _
        rw [q4, q5, q3, q16, neg_zero, add_zero]
      · change cdAdd (n + 1) (cdMul (n + 1) y.2 (q86 n))
            (cdMul (n + 1) (cdZero (n + 1)) (cdConjugate (n + 1) y.1)) = _
        rw [q4, q3, q15, add_zero]
    unfold q49
    rw [hmulR, hmulL]
    apply Prod.ext
    · exact ih x.1
    · change x.2 - cdMul (n + 1) (-cdMul (n + 1) x.2 (q86 n)) (q86 n) = (2 : ℝ) • cdZero (n + 1)
      rw [q17, q92, neg_neg, sub_self, q3, smul_zero]

private lemma q94 (n : ℕ) (z : CayleyDickson 1) :
    q49 (n + 2) (q87 n) (q88 (n + 1) z) = (2 * z.1) • cdOne (n + 2) := by
  induction n with
  | zero =>
    rcases z with ⟨a, b⟩
    apply Prod.ext
    · apply Prod.ext
      · simp [q49, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, q87, q88]; ring
      · simp [q49, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, q87, q88]
    · apply Prod.ext <;>
        simp [q49, cdMul, cdAdd, cdNeg, cdConjugate, cdOne, cdZero, q87, q88]
  | succ n ih =>
    have hmul0 : ∀ a b : CayleyDickson (n + 2),
        cdMul (n + 3) (a, cdZero (n + 2)) (b, cdZero (n + 2)) = (cdMul (n + 2) a b, cdZero (n + 2)) := by
      intro a b
      apply Prod.ext
      · change cdAdd (n + 2) (cdMul (n + 2) a b)
            (cdNeg (n + 2) (cdMul (n + 2) (cdConjugate (n + 2) (cdZero (n + 2))) (cdZero (n + 2)))) = _
        rw [q4, q5, q3, q16, neg_zero, add_zero]
      · change cdAdd (n + 2) (cdMul (n + 2) (cdZero (n + 2)) a)
            (cdMul (n + 2) (cdZero (n + 2)) (cdConjugate (n + 2) b)) = cdZero (n + 2)
        rw [q4, q3, q15, q15, add_zero]
    unfold q49
    change (q88 (n + 1) z, cdZero (n + 2)) -
        cdMul (n + 3) (q87 n, cdZero (n + 2))
          (cdMul (n + 3) (q88 (n + 1) z, cdZero (n + 2)) (q87 n, cdZero (n + 2))) = _
    rw [hmul0, hmul0]
    apply Prod.ext
    · exact ih
    · change cdZero (n + 2) - cdZero (n + 2) = (2 * z.1) • cdZero (n + 2)
      rw [q3, sub_self, smul_zero]

private lemma q95 (n : ℕ) (x : CayleyDickson (n + 2)) :
    q50 (n + 2) (q86 (n + 1)) (q87 n) x = (4 * q74 (n + 2) x) • cdOne (n + 2) := by
  unfold q50
  rw [q93 (n + 1) x, q53, q94 n (q89 (n + 1) x), smul_smul, q90]
  congr 1
  ring

private noncomputable def q96 : (n : ℕ) → Fin (2 ^ n) → CayleyDickson n
  | 0, _ => 1
  | n + 1, k =>
      if h : k.val < 2 ^ n then
        (q96 n ⟨k.val, h⟩, cdZero n)
      else
        (cdZero n, q96 n ⟨k.val - 2 ^ n, by
          have hk : k.val < 2 ^ (n + 1) := k.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩)

private lemma q97 (n : ℕ) (y : CayleyDickson n) : q75 n 0 y = 0 := by
  induction n with
  | zero => exact zero_mul y
  | succ n ih =>
    change q75 n 0 y.1 + q75 n 0 y.2 = 0
    rw [ih, ih, add_zero]

private lemma q98 (n : ℕ) (x : CayleyDickson n) : q75 n x 0 = 0 := by
  rw [q81, q97]

private lemma q99 (n : ℕ) (i j : Fin (2 ^ n)) :
    q75 n (q96 n i) (q96 n j) = if i = j then 1 else 0 := by
  induction n with
  | zero =>
    have hij : i = j := by ext; omega
    simp [hij, q96, q75]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases hi : i.val < 2 ^ n
    · by_cases hj : j.val < 2 ^ n
      · simp only [q96, hi, hj, ↓reduceDIte, q75, q3, q97, add_zero, ih]
        have hiff : (⟨i.val, hi⟩ : Fin (2 ^ n)) = ⟨j.val, hj⟩ ↔ i = j := by
          simp [Fin.ext_iff]
        simp only [hiff]
      · simp only [q96, hi, hj, ↓reduceDIte, q75, q3, q97,
          q98, add_zero]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
    · by_cases hj : j.val < 2 ^ n
      · simp only [q96, hi, hj, ↓reduceDIte, q75, q3, q97,
          q98, add_zero]
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hne]
      · simp only [q96, hi, hj, ↓reduceDIte, q75, q3, q97, zero_add, ih]
        have hiff : (⟨i.val - 2 ^ n, by have := i.isLt; omega⟩ : Fin (2 ^ n)) =
            ⟨j.val - 2 ^ n, by have := j.isLt; omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]
          omega
        simp only [hiff]

private lemma q100 (n : ℕ) (k : Fin (2 ^ n)) :
    cdConjugate n (q96 n k) = if k.val = 0 then q96 n k else -q96 n k := by
  induction n with
  | zero =>
    have hk : k.val = 0 := by omega
    simp [q96, cdConjugate]
  | succ n ih =>
    by_cases h : k.val < 2 ^ n
    · by_cases hk : k.val = 0
      · have h0 : 0 < 2 ^ n := by omega
        simp only [q96, hk, h0, ↓reduceDIte, ↓reduceIte]
        apply Prod.ext
        · change cdConjugate n (q96 n ⟨0, h0⟩) = q96 n ⟨0, h0⟩
          simpa using ih ⟨0, h0⟩
        · change cdNeg n (cdZero n) = cdZero n
          rw [q5, q3, neg_zero]
      · simp only [q96, h, hk, ↓reduceDIte, ↓reduceIte]
        apply Prod.ext
        · change cdConjugate n (q96 n ⟨k.val, h⟩) = -q96 n ⟨k.val, h⟩
          simpa [hk] using ih ⟨k.val, h⟩
        · change cdNeg n (cdZero n) = -cdZero n
          rw [q5]
    · have hk : k.val ≠ 0 := by
        have hpos : 0 < 2 ^ n := by positivity
        omega
      simp only [q96, h, hk, ↓reduceDIte, ↓reduceIte]
      apply Prod.ext
      · change cdConjugate n (cdZero n) = -cdZero n
        rw [q3, q8, neg_zero]
      · change cdNeg n (q96 n _) = -q96 n _
        rw [q5]

private lemma q101 (n : ℕ) (i j : Fin (2 ^ n)) :
    q74 n (cdMul n (q96 n i) (q96 n j)) =
      if i = j then (if j.val = 0 then 1 else -1) else 0 := by
  rw [q85, q100]
  split_ifs with hj hij hij
  · rw [q99, if_pos hij]
  · rw [q99, if_neg hij]
  · rw [q83, q99, if_pos hij]
  · rw [q83, q99, if_neg hij, neg_zero]

private lemma q102 (n : ℕ) :
    ∀ L : List (CayleyDickson n), (0 : CayleyDickson n) ∈ L → q32 n L = 0 := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact q15 n _
    · rw [q32, ih hmem, q16]

private lemma q103 (n : ℕ) :
    ∀ L : List ℝ, q32 n (L.map fun r => r • cdOne n) = L.prod • cdOne n := by
  intro L
  induction L with
  | nil => simp [q32]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, q32, ih, q13, q14,
      q20, smul_smul, mul_comm]

private lemma q104 : ∀ L : List ℝ, (∀ r ∈ L, r ≠ 0) → L.prod ≠ 0
  | [], _ => one_ne_zero
  | r :: rs, h => by
    rw [List.prod_cons]
    exact mul_ne_zero (h r (List.mem_cons_self ..))
      (q104 rs fun x hx => h x (List.mem_cons_of_mem r hx))

private lemma q105 : ¬ IsIdentity 5 q48.1 q48.2 := by
  intro hid
  let emb : Fin 17 → Fin (2 ^ 5) := fun k => ⟨k.val, by omega⟩
  let a₀ : ℕ → CayleyDickson 5 := fun m =>
    if h1 : m < 17 then q96 5 ⟨m, by omega⟩
    else if m = 17 then q86 4
    else if m = 18 then q87 3
    else if h2 : 19 ≤ m ∧ m < 36 then q96 5 ⟨m - 19, by omega⟩
    else 0
  have ha_x : ∀ k : Fin 17, a₀ k.val = q96 5 (emb k) := fun k => by
    simp [a₀, emb, k.isLt]
  have ha_17 : a₀ 17 = q86 4 := by simp [a₀]
  have ha_18 : a₀ 18 = q87 3 := by simp [a₀]
  have ha_y : ∀ k : Fin 17, a₀ (19 + k.val) = q96 5 (emb k) := fun k => by
    have h1 : ¬(19 + k.val < 17) := by omega
    have h2 : 19 + k.val ≠ 17 := by omega
    have h3 : 19 + k.val ≠ 18 := by omega
    have h4 : 19 ≤ 19 + k.val ∧ 19 + k.val < 36 := by omega
    simp [a₀, emb, h1, h2, h3, h4]
  have hzero : q22 5 a₀ q48 = 0 := (q42 5 a₀ q48).mpr (hid a₀)
  rw [q57] at hzero
  have hP : ∀ (σ : Equiv.Perm (Fin 17)) (k : Fin 17),
      q51 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ (σ k).val) =
        (if σ k = k then (if k.val = 0 then (4 : ℝ) else -4) else 0) • cdOne 5 := by
    intro σ k
    rw [ha_17, ha_18, ha_y, ha_x]
    unfold q51
    rw [q95 3, q101]
    have hemb : emb (σ k) = emb k ↔ σ k = k := by simp [emb, Fin.ext_iff]
    have hval : (emb k).val = k.val := rfl
    simp only [hemb, hval]
    split_ifs <;> congr 1 <;> norm_num
  have hne1 : ∀ σ : Equiv.Perm (Fin 17), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) : ℝ) •
        q32 5 ((List.finRange 17).map fun k =>
          q51 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ (σ k).val)) = 0 := by
    intro σ hσ
    have hex : ∃ k : Fin 17, σ k ≠ k := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨k, hk⟩ := hex
    have hmem : (0 : CayleyDickson 5) ∈
        ((List.finRange 17).map fun j =>
          q51 5 (a₀ 17) (a₀ 18) (a₀ (19 + j.val)) (a₀ (σ j).val)) := by
      rw [List.mem_map]
      refine ⟨k, List.mem_finRange k, ?_⟩
      rw [hP σ k, if_neg hk, zero_smul]
    rw [q102 5 _ hmem, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 17)) (fun σ _ hσ => hne1 σ hσ) (by simp)] at hzero
  simp only [map_one, Units.val_one, Int.cast_one, one_smul] at hzero
  have hmap1 :
      ((List.finRange 17).map fun k =>
        q51 5 (a₀ 17) (a₀ 18) (a₀ (19 + k.val)) (a₀ ((1 : Equiv.Perm (Fin 17)) k).val)) =
      ((List.finRange 17).map fun k =>
        (if k.val = 0 then (4 : ℝ) else -4) • cdOne 5) := by
    apply List.map_congr_left
    intro k _
    simpa using hP 1 k
  have hcomp :
      ((List.finRange 17).map fun k : Fin 17 =>
        (if k.val = 0 then (4 : ℝ) else -4) • cdOne 5) =
      ((List.finRange 17).map fun k : Fin 17 =>
        if k.val = 0 then (4 : ℝ) else -4).map (fun r : ℝ => r • cdOne 5) := by
    rw [List.map_map]
    rfl
  rw [hmap1, hcomp, q103] at hzero
  have hrp := congrArg (q74 5) hzero
  rw [q78, q77, mul_one, q76] at hrp
  have hprod_ne : ((List.finRange 17).map fun k : Fin 17 =>
      if k.val = 0 then (4 : ℝ) else -4).prod ≠ 0 := by
    apply q104
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨k, _, rfl⟩
    split_ifs <;> norm_num
  exact hprod_ne hrp

theorem main_disproof :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ left right : Term,
      IsIdentity n left right ↔ IsIdentity 4 left right) := by
  intro h
  exact q105 ((h 5 (by omega) q48.1 q48.2).mpr q73)

end OMA_mo_347002

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347002.main) := OMA_mo_347002.main_disproof
