import OMAStatements.S_mo_243480
import Mathlib

namespace OMA.P_mo_243480

open OMA.S_mo_243480

lemma indicator_pos {P : Prop} (h : P) : indicator P = 1 := by
  unfold indicator
  simp [h]

lemma indicator_neg {P : Prop} (h : ¬ P) : indicator P = 0 := by
  unfold indicator
  simp [h]

lemma endpt_cons (η : ℝ) (b : Bool) (bs : List Bool) :
    endpt η (b :: bs) = (1 + η) * endpt η bs + (if b then η else -η) := rfl

lemma endpt_true (η : ℝ) (bs : List Bool) :
    endpt η (true :: bs) = (1 + η) * endpt η bs + η := by
  simp [endpt]

lemma endpt_false (η : ℝ) (bs : List Bool) :
    endpt η (false :: bs) = (1 + η) * endpt η bs - η := by
  simp [endpt, sub_eq_add_neg]

lemma avg_succ (n : ℕ) (F : List Bool → ℝ) :
    avg (n + 1) F = avg n (fun bs => (F (true :: bs) + F (false :: bs)) / 2) := rfl

lemma step_ge (η : ℝ) (hη : 0 < η) (x : ℝ) (b : Bool) (hx : 1 ≤ |x|) :
    1 ≤ |(1 + η) * x + (if b then η else -η)| := by
  rcases le_abs.mp hx with h | h
  · apply le_abs.mpr
    left
    have h1 : 0 ≤ η * (x - 1) := mul_nonneg hη.le (sub_nonneg.mpr h)
    cases b <;> simp <;> nlinarith
  · apply le_abs.mpr
    right
    have h1 : 0 ≤ η * (-x - 1) := mul_nonneg hη.le (by linarith)
    cases b <;> simp <;> nlinarith

lemma step_gt (η : ℝ) (hη : 0 < η) (x : ℝ) (b : Bool) (hx : 1 < |x|) :
    1 < |(1 + η) * x + (if b then η else -η)| := by
  rcases lt_abs.mp hx with h | h
  · apply lt_abs.mpr
    left
    have h1 : 0 < η * (x - 1) := mul_pos hη (sub_pos.mpr h)
    cases b <;> simp <;> nlinarith
  · apply lt_abs.mpr
    right
    have h1 : 0 < η * (-x - 1) := mul_pos hη (by linarith)
    cases b <;> simp <;> nlinarith

lemma lemmaA (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => simp [hasHit, endpt]
  | cons b bs ih =>
    simp only [hasHit]
    constructor
    · rintro (h | h)
      · exact h
      · rw [endpt_cons]
        exact step_ge η hη _ b (ih.mp h)
    · intro h
      exact Or.inl h

lemma L1 (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => |x| = 1) η bs → 1 ≤ |endpt η bs| := by
  induction bs with
  | nil =>
    intro h
    simp [hasHit] at h
  | cons b bs ih =>
    intro h
    simp only [hasHit] at h
    rcases h with h | h
    · exact h.ge
    · rw [endpt_cons]
      exact step_ge η hη _ b (ih h)

lemma L2 (η : ℝ) (bs : List Bool) :
    |endpt η bs| = 1 → hasHit (fun x => |x| = 1) η bs := by
  intro h
  cases bs with
  | nil => simp [endpt] at h
  | cons b bs =>
    simp only [hasHit]
    exact Or.inl h

lemma L3 (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    (indicator (|endpt η (true :: bs)| = 1 ∧
        ¬ hasHit (fun x => |x| = 1) η (true :: bs).tail) +
      indicator (|endpt η (false :: bs)| = 1 ∧
        ¬ hasHit (fun x => |x| = 1) η (false :: bs).tail)) / 2 =
    (indicator (|endpt η (true :: bs)| = 1) + indicator (|endpt η (false :: bs)| = 1)) / 2 -
      indicator (|endpt η bs| = 1) / 2 := by
  simp only [List.tail_cons]
  by_cases hx : |endpt η bs| = 1
  · have hh := L2 η bs hx
    have a1 : ¬ (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) :=
      fun h => h.2 hh
    have a2 : ¬ (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) :=
      fun h => h.2 hh
    rw [indicator_neg a1, indicator_neg a2, indicator_pos hx]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h1 | h1
    · have e1 : endpt η (true :: bs) = 1 + 2 * η := by
        rw [endpt_true, h1]; ring
      have e2 : endpt η (false :: bs) = 1 := by
        rw [endpt_false, h1]; ring
      have ht : ¬ |endpt η (true :: bs)| = 1 := by
        rw [e1, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * η)]
        intro h
        linarith
      have hf : |endpt η (false :: bs)| = 1 := by
        rw [e2]; simp
      rw [indicator_neg ht, indicator_pos hf]
      norm_num
    · have e1 : endpt η (true :: bs) = -1 := by
        rw [endpt_true, h1]; ring
      have e2 : endpt η (false :: bs) = -(1 + 2 * η) := by
        rw [endpt_false, h1]; ring
      have ht : |endpt η (true :: bs)| = 1 := by
        rw [e1]; simp
      have hf : ¬ |endpt η (false :: bs)| = 1 := by
        rw [e2, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * η)]
        intro h
        linarith
      rw [indicator_pos ht, indicator_neg hf]
      norm_num
  · have key : ∀ b : Bool,
        (|endpt η (b :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) ↔
          |endpt η (b :: bs)| = 1 := by
      intro b
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun hh => ?_⟩
        have h1 := L1 η hη bs hh
        have h2 : 1 < |endpt η bs| := lt_of_le_of_ne h1 (Ne.symm hx)
        have h3 := step_gt η hη _ b h2
        rw [endpt_cons] at h
        linarith
    rw [propext (key true), propext (key false), indicator_neg hx]
    ring

lemma avg_lin : ∀ (n : ℕ) (F G : List Bool → ℝ) (a b : ℝ),
    avg n (fun bs => a * F bs + b * G bs) = a * avg n F + b * avg n G := by
  intro n
  induction n with
  | zero =>
    intro F G a b
    simp [avg]
  | succ n ih =>
    intro F G a b
    rw [avg_succ, avg_succ, avg_succ, ← ih]
    congr 1
    funext bs
    ring

lemma part1 (η : ℝ) (hη : 0 < η) (n : ℕ) :
    avg (n + 1) (fun bs => indicator (|endpt η bs| = 1 ∧
      ¬ hasHit (fun x => |x| = 1) η bs.tail)) = boundary η (n + 1) - boundary η n / 2 := by
  have e1 : avg (n + 1) (fun bs => indicator (|endpt η bs| = 1 ∧
        ¬ hasHit (fun x => |x| = 1) η bs.tail)) =
      avg n (fun bs => 1 * ((indicator (|endpt η (true :: bs)| = 1) +
        indicator (|endpt η (false :: bs)| = 1)) / 2) +
        (-1 / 2) * indicator (|endpt η bs| = 1)) := by
    rw [avg_succ]
    congr 1
    funext bs
    have h := L3 η hη bs
    linarith
  rw [e1, avg_lin]
  unfold boundary
  rw [avg_succ]
  ring

lemma part2 (η : ℝ) (hη : 0 < η) (n : ℕ) :
    avg n (fun bs => indicator (hasHit (fun x => 1 ≤ |x|) η bs)) =
      avg n (fun bs => indicator (1 ≤ |endpt η bs|)) := by
  congr 1
  funext bs
  rw [propext (lemmaA η hη bs)]

end OMA.P_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  exact ⟨OMA.P_mo_243480.part1 η hη n, OMA.P_mo_243480.part2 η hη n⟩
