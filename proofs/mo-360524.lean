import OMAStatements.S_mo_360524
import Mathlib
open OMA.S_mo_360524
private theorem err (x y : ℝ) (a b : ℚ) : x*y - opt x y a b = (x-a)*(y-b) := by simp [opt, Rat.smul_def]; ring
private theorem lb {x y t} (h : lower x y t) : t < x*y := by
  obtain ⟨a,b,h,rfl⟩ := h
  have : 0 < (x-a)*(y-b) := by rcases h with ⟨h,k⟩|⟨h,k⟩; exact mul_pos (sub_pos.mpr h) (sub_pos.mpr k); exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr k)
  linarith [err x y a b]
private theorem ub {x y t} (h : upper x y t) : x*y < t := by
  obtain ⟨a,b,h,rfl⟩ := h
  have : (x-a)*(y-b) < 0 := by rcases h with ⟨h,k⟩|⟨h,k⟩; exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr k); exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr k)
  linarith [err x y a b]
private theorem rep (x y : ℝ) : Represents x y (x*y) := by
  intro q
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-1<x by linarith)
  constructor
  · constructor
    · intro h
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show y-(x*y-q)<y by linarith)
      refine ⟨_, ⟨a,b,Or.inl ⟨ha',hb'⟩,rfl⟩, ?_⟩
      have := mul_lt_mul_of_pos_right (show x-a<1 by linarith) (sub_pos.mpr hb')
      linarith [err x y a b]
    · rintro ⟨t,ht,h⟩; exact h.trans (lb ht)
  · constructor
    · intro h
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show y<y+(q-x*y) by linarith)
      refine ⟨_, ⟨a,b,Or.inl ⟨ha',hb⟩,rfl⟩, ?_⟩
      have := mul_lt_mul_of_pos_right (show x-a<1 by linarith) (sub_pos.mpr hb)
      nlinarith [err x y a b]
    · rintro ⟨t,ht,h⟩; exact (ub ht).trans h
private theorem unique_rep : ∀ x y z, Represents x y z ↔ z = x*y := by
  intro x y z
  constructor
  · intro h
    rcases lt_trichotomy z (x*y) with hl|he|hg
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
      exact False.elim (not_lt_of_ge hq.le ((h q).1.mpr (((rep x y q).1).mp hq')))
    · exact he
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hg
      exact False.elim (not_lt_of_ge hq.le ((rep x y q).1.mpr ((h q).1.mp hq')))
  · rintro rfl; exact rep x y
private theorem constructed (x y : ℝ) : conwayMul x y = x*y := by
  have bd : BddAbove {t | lower x y t} := ⟨x*y, fun t ht => (lb ht).le⟩
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-1<x by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show y-1<y by linarith)
  have ne : Set.Nonempty {t | lower x y t} := ⟨_,a,b,Or.inl ⟨ha',hb'⟩,rfl⟩
  apply le_antisymm
  · exact csSup_le ne (fun t ht => (lb ht).le)
  · apply le_of_not_gt
    intro h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    obtain ⟨t,ht,hqt⟩ := (rep x y q).1.mp hq'
    have : t ≤ conwayMul x y := le_csSup bd ht
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; rw [constructed]; exact rep x y
  · intro x y z; rw [constructed]; exact unique_rep x y z
  · intro x y z
    simp only [constructed, mul_assoc]
