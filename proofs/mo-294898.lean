import OMAStatements.S_mo_294898
import Mathlib

open Configuration

theorem OMA.mo294898_count (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] [∀ (p : P) (l : L), Decidable (p ∈ l)] (l : L) :
    ((Finset.univ.filter (fun p : P => p ∈ l)).card : ℝ) = (ProjectivePlane.order P L : ℝ) + 1 := by
  have h := ProjectivePlane.pointCount_eq P l
  rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [h]
  push_cast
  ring

theorem OMA.mo294898_inter (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] [∀ (p : P) (l : L), Decidable (p ∈ l)] (l l' : L) (hl : l ≠ l') :
    (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
  obtain ⟨p, hp, huniq⟩ := HasPoints.existsUnique_point P L l l' hl
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hq => huniq q hq, fun hq => hq ▸ hp⟩

theorem OMA.mo294898_inner (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] [∀ (p : P) (l : L), Decidable (p ∈ l)] (l l' : L) :
    ∑ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p =
      ((Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card : ℝ) /
        ((ProjectivePlane.order P L : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hs : Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) *
      Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) = (ProjectivePlane.order P L : ℝ) + 1 :=
    Real.mul_self_sqrt hpos.le
  have hterm : ∀ p : P, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p =
      if (p ∈ l ∧ p ∈ l') then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
    intro p
    unfold OMA.S_mo_294898.vec
    by_cases h1 : p ∈ l
    · by_cases h2 : p ∈ l'
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, div_mul_div_comm, one_mul, hs]
      · simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hself : ∀ l : L, ∑ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l p = 1 := by
    intro l
    rw [OMA.mo294898_inner]
    have : (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l)) =
        Finset.univ.filter (fun p : P => p ∈ l) := by
      ext q; simp
    rw [this, OMA.mo294898_count]
    field_simp
  have hother : ∀ l l' : L, l ≠ l' → ∑ p, OMA.S_mo_294898.vec P L l p *
      OMA.S_mo_294898.vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    intro l l' hl
    rw [OMA.mo294898_inner, OMA.mo294898_inter P L l l' hl]
    simp
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, ?_, hother⟩
  · intro l l' hll'
    by_contra hne
    have h1 := hother l l' hne
    rw [← hll', hself l] at h1
    have h2 := ProjectivePlane.one_lt_order P L
    have h3 : (1 : ℝ) < (ProjectivePlane.order P L : ℝ) := by exact_mod_cast h2
    rw [eq_div_iff hpos.ne'] at h1
    linarith
  · intro l
    rw [← hself l]
    exact Finset.sum_congr rfl (fun p _ => sq _)
