import OMAStatements.S_mo_360524
import Mathlib

-- Problem: How does Conway's proposed compromise for constructing the real numbers in ONAG actually work?
-- Upstream: formal-conjectures statements/mo-360524.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_360524_Proof

open OMA.S_mo_360524

private lemma opt_eq (x y : ℝ) (a b : ℚ) :
    opt x y a b = x * y - (x - (a : ℝ)) * (y - (b : ℝ)) := by
  simp only [opt, Rat.smul_def, Rat.cast_mul]
  ring

private lemma lower_lt_mul {x y t : ℝ} (ht : lower x y t) : t < x * y := by
  rcases ht with ⟨a, b, hab, rfl⟩
  rw [opt_eq]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · nlinarith
  · nlinarith

private lemma mul_lt_upper {x y t : ℝ} (ht : upper x y t) : x * y < t := by
  rcases ht with ⟨a, b, hab, rfl⟩
  rw [opt_eq]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · nlinarith
  · nlinarith

private lemma exists_lower_gt {x y u : ℝ} (hu : u < x * y) :
    ∃ t, lower x y t ∧ u < t := by
  let δ : ℝ := Real.sqrt (x * y - u)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = x * y - u := Real.sq_sqrt (by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (by linarith : x - δ < x)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (by linarith : y - δ < y)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb2⟩, rfl⟩, ?_⟩
  rw [opt_eq]
  have hprod : (x - (a : ℝ)) * (y - (b : ℝ)) < δ * δ :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

private lemma exists_upper_lt {x y u : ℝ} (hu : x * y < u) :
    ∃ t, upper x y t ∧ t < u := by
  let δ : ℝ := Real.sqrt (u - x * y)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = u - x * y := Real.sq_sqrt (by linarith)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (by linarith : x - δ < x)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (by linarith : y < y + δ)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb1⟩, rfl⟩, ?_⟩
  rw [opt_eq]
  have hprod : (x - (a : ℝ)) * ((b : ℝ) - y) < δ * δ :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

private lemma conwayMul_eq_mul (x y : ℝ) : conwayMul x y = x * y := by
  unfold conwayMul
  have hne : {t | lower x y t}.Nonempty := by
    obtain ⟨t, ht, _⟩ := exists_lower_gt (x := x) (y := y) (u := x * y - 1) (by linarith)
    exact ⟨t, ht⟩
  have hbdd : BddAbove {t | lower x y t} := ⟨x * y, fun t ht => le_of_lt (lower_lt_mul ht)⟩
  apply le_antisymm
  · exact csSup_le hne (fun t ht => le_of_lt (lower_lt_mul ht))
  · by_contra hlt
    push Not at hlt
    obtain ⟨t, ht, hgt⟩ := exists_lower_gt hlt
    have hle : t ≤ sSup {t | lower x y t} := le_csSup hbdd ht
    linarith

private lemma represents_mul (x y : ℝ) : Represents x y (x * y) := by
  intro q
  constructor
  · constructor
    · intro hq
      exact exists_lower_gt hq
    · rintro ⟨t, ht, hqt⟩
      exact lt_trans hqt (lower_lt_mul ht)
  · constructor
    · intro hq
      exact exists_upper_lt hq
    · rintro ⟨t, ht, htq⟩
      exact lt_trans (mul_lt_upper ht) htq

private lemma represents_iff (x y z : ℝ) : Represents x y z ↔ z = conwayMul x y := by
  rw [conwayMul_eq_mul]
  constructor
  · intro hrep
    rcases lt_trichotomy z (x * y) with hlt | heq | hgt
    · obtain ⟨q, hzq, hqxy⟩ := exists_rat_btwn hlt
      obtain ⟨t, ht, htq⟩ := (hrep q).2.mp hzq
      have hmul := mul_lt_upper ht
      linarith
    · exact heq
    · obtain ⟨q, hxyq, hqz⟩ := exists_rat_btwn hgt
      obtain ⟨t, ht, hqt⟩ := (hrep q).1.mp hqz
      have hmul := lower_lt_mul ht
      linarith
  · rintro rfl
    exact represents_mul x y

private theorem main_proof :
    (∀ x y, Represents x y (conwayMul x y)) ∧
    (∀ x y z, Represents x y z ↔ z = conwayMul x y) ∧
    (∀ x y z, conwayMul (conwayMul x y) z = conwayMul x (conwayMul y z)) := by
  refine ⟨?_, represents_iff, ?_⟩
  · intro x y
    rw [conwayMul_eq_mul]
    exact represents_mul x y
  · intro x y z
    simp only [conwayMul_eq_mul, mul_assoc]

end OMA_mo_360524_Proof

theorem OMA.solution : type_of% @OMA.S_mo_360524.main :=
  OMA_mo_360524_Proof.main_proof
