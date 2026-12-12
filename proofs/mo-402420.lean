import OMAStatements.S_mo_402420
import Mathlib

/-!
Part 1: induction on the list of poles; when the head is the pole `a0`, the tail has no
pole at `a0` (distinctness), so `mlOmit` agrees with `mlSum` on it.
Part 2: if the sum of residues is nonzero then both quasi-periods vanish, contradicting
the Legendre relation.
Part 3: `dotG g h h` is a sum of squares; induction on `g`.
-/

open OMA.S_mo_402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  have hom : ∀ (a0 z : Rat) (ps : List (Rat × Rat)), (∀ p ∈ ps, p.1 ≠ a0) →
      mlOmit a0 ps z = mlSum ps z := by
    intro a0 z ps
    induction ps with
    | nil => intro _; simp [mlOmit, mlSum]
    | cons p ps ih =>
      obtain ⟨a, c⟩ := p
      intro h
      have ha : a ≠ a0 := h (a, c) List.mem_cons_self
      have ih' := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have h1 : mlOmit a0 ((a, c) :: ps) z = c / (z - a) + mlOmit a0 ps z := by
        simp [mlOmit, ha]
      rw [h1, ih']
      simp only [mlSum]
  have p1 : ∀ ps : List (Rat × Rat), distinctPoles ps →
      ∀ a0 c0 : Rat, (a0, c0) ∈ ps → ∀ z : Rat,
        mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z := by
    intro ps
    induction ps with
    | nil => intro _ _ _ h; exact absurd h List.not_mem_nil
    | cons p ps ih =>
      obtain ⟨a, c⟩ := p
      intro hd a0 c0 hmem z
      simp only [distinctPoles] at hd
      obtain ⟨hd1, hd2⟩ := hd
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have e1 : a0 = a := (Prod.mk.inj heq).1
        have e2 : c0 = c := (Prod.mk.inj heq).2
        rw [e1, e2]
        have h1 : mlOmit a ((a, c) :: ps) z = mlOmit a ps z := by
          simp [mlOmit]
        rw [h1, hom a z ps hd1]
        simp only [mlSum]
      · have hne : a ≠ a0 := fun e => hd1 (a0, c0) hmem' e.symm
        have h1 : mlOmit a0 ((a, c) :: ps) z = c / (z - a) + mlOmit a0 ps z := by
          simp [mlOmit, hne]
        rw [h1]
        have h2 := ih hd2 a0 c0 hmem' z
        simp only [mlSum]
        rw [h2]
        ring
  have nn : ∀ g : Nat, ∀ h : Fin g → Int, 0 ≤ dotG g h h := by
    intro g
    induction g with
    | zero => intro h; simp [dotG]
    | succ k ih =>
      intro h
      simp only [dotG]
      exact add_nonneg (mul_self_nonneg _) (ih _)
  have z : ∀ g : Nat, ∀ h : Fin g → Int, dotG g h h = 0 → ∀ i : Fin g, h i = 0 := by
    intro g
    induction g with
    | zero => intro _ _ i; exact i.elim0
    | succ k ih =>
      intro h hz i
      simp only [dotG] at hz
      have h1 := mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
      have h2 := nn k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have h3 : h ⟨k, Nat.lt_succ_self k⟩ * h ⟨k, Nat.lt_succ_self k⟩ = 0 := by linarith
      have h4 : dotG k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = 0 := by linarith
      have h5 := ih _ h4
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
      · exact h5 ⟨i.1, hi⟩
      · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        rw [hik]
        exact mul_self_eq_zero.mp h3
  have zr : ∀ g : Nat, ∀ h ω : Fin g → Int, (∀ i, h i = 0) → dotG g h ω = 0 := by
    intro g
    induction g with
    | zero => intro h ω _; simp [dotG]
    | succ k ih =>
      intro h ω hz
      simp only [dotG]
      rw [hz, ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩) _ (fun i => hz _)]
      ring
  refine ⟨⟨p1, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨nn, ?_, ?_⟩⟩
  · intro _ _ a0 _ _ p _ hne
    exact sub_ne_zero.mpr (Ne.symm hne)
  · intro ω1 ω2 η1 η2 hL cs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hs
      have e1 : η1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
      have e2 : η2 = 0 := (mul_eq_zero.mp h2).resolve_left hs
      exact hL (by rw [e1, e2]; ring)
    · intro h
      exact ⟨by rw [h, zero_mul], by rw [h, zero_mul]⟩
  · intro c hc
    simp only [sumInt]
    rw [add_zero]
    exact hc
  · intro c
    simp only [sumInt]
    ring
  · intro g h
    exact ⟨z g h, fun hz => zr g h h hz⟩
  · intro g h
    exact ⟨fun hω => z g h (hω h), fun hz ω => zr g h ω hz⟩
