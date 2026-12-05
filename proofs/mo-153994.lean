import OMAStatements.S_mo_153994
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

open Polynomial

namespace ReflexiveCheck

private noncomputable def flip (p : ℝ[X]) := p.comp (-X)

private theorem flip_coeff (p : ℝ[X]) (n : ℕ) :
    (flip p).coeff n = p.coeff n * (-1)^n := by
  have h : (-X : ℝ[X]) = C (-1) * X := by simp
  unfold flip
  rw [h, comp_C_mul_X_coeff]

private theorem flip_deg (p : ℝ[X]) : (flip p).natDegree = p.natDegree := by
  simp [flip, natDegree_comp]

private theorem flip_lc (p : ℝ[X]) :
    (flip p).leadingCoeff = p.leadingCoeff * (-1)^p.natDegree := by
  simp only [leadingCoeff, flip_deg, flip_coeff]

private theorem flip_erase (p : ℝ[X]) : (flip p).eraseLead = flip p.eraseLead := by
  ext i
  simp only [eraseLead_coeff, flip_deg, flip_coeff]
  split <;> simp_all

private theorem flip_ne {p : ℝ[X]} (hp : p ≠ 0) : flip p ≠ 0 := by
  intro h
  have hl := flip_lc p
  rw [h] at hl
  simpa [hp] using hl

private theorem budget (p : ℝ[X]) (hp : p ≠ 0) (z : ℕ)
    (hz : ∀ i < z, p.coeff i = 0) :
    p.signVariations + (flip p).signVariations + z ≤ p.natDegree := by
  have hfp := flip_ne hp
  have htop : z ≤ p.natDegree := by
    by_contra! h
    exact (leadingCoeff_ne_zero.mpr hp) (hz _ h)
  rw [signVariations_eq_eraseLead_add_ite hp, signVariations_eq_eraseLead_add_ite hfp, flip_erase]
  by_cases he : p.eraseLead = 0
  · have hzero : flip 0 = 0 := by simp [flip]
    simpa [he, hzero, hp, hfp] using htop
  have ih := budget p.eraseLead he z (by
    intro i hi
    simp [eraseLead_coeff, hz i hi])
  have hd : p.eraseLead.natDegree < p.natDegree := by
    simpa [degree_eq_natDegree hp, degree_eq_natDegree he] using p.degree_eraseLead_lt hp
  by_cases adj : p.natDegree = p.eraseLead.natDegree + 1
  · have hl := leadingCoeff_ne_zero.mpr hp
    have hr := leadingCoeff_ne_zero.mpr he
    simp only [flip_lc, adj, pow_succ]
    rcases neg_one_pow_eq_or ℝ p.eraseLead.natDegree with h | h <;>
      rw [h] <;> simp only [mul_neg_one, mul_one, neg_neg, Left.sign_neg] <;>
      split_ifs <;> first | omega | exfalso; grind [sign_eq_zero_iff, SignType.neg_eq_self_iff]
  · split_ifs <;> omega
termination_by p.support.card
decreasing_by have := p.card_support_eraseLead_add_one hp; omega


private theorem partition (s : Multiset ℝ) :
    s.countP (0 < ·) + s.countP (· < 0) + s.count 0 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy a 0 with h | h | h <;>
      simp [Multiset.countP_cons, *, ne_of_lt, ne_of_gt] <;> (try split_ifs) <;> first | omega | linarith

private theorem exactCount (p : ℝ[X]) (full : p.roots.card = p.natDegree)
    (bound : p.signVariations + (p.comp (-X)).signVariations + p.natTrailingDegree ≤ p.natDegree) :
    p.roots.countP (0 < ·) = p.signVariations := by
  have h₁ := p.roots_countP_pos_le_signVariations
  have h₂ := (p.comp (-X)).roots_countP_pos_le_signVariations
  simp only [roots_comp_neg_X, Multiset.countP_map, neg_pos, ← Multiset.countP_eq_card_filter] at h₂
  have h₃ := partition p.roots
  rw [p.count_roots, rootMultiplicity_eq_natTrailingDegree', full] at h₃
  omega

private theorem shifted (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let p := (G.adjMatrix ℝ).charpoly
    let q := p.comp (X + C 2)
    q.roots.card = q.natDegree ∧ q.roots.countP (0 < ·) = p.roots.countP (fun x => 2 < x) := by
  let p := (G.adjMatrix ℝ).charpoly
  have sym : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have full : p.roots.card = p.natDegree := sym.splits_charpoly.natDegree_eq_card_roots.symm
  have hr : (p.comp (X + C 2)).roots = p.roots.map (fun x => x-2) := by
    simpa using p.roots_comp_C_mul_X_add_C 1 2 isUnit_one
  change (p.comp (X + C 2)).roots.card = _ ∧ (p.comp (X + C 2)).roots.countP _ = _
  rw [hr]
  constructor
  · simp [full, p, natDegree_comp]
  · rw [Multiset.countP_map]
    simp [← Multiset.countP_eq_card_filter, p]

end ReflexiveCheck
open ReflexiveCheck

theorem OMA.solution : type_of% @OMA.S_mo_153994.main := by
  intro n G inst
  let p := (G.adjMatrix ℝ).charpoly
  let q := p.comp (X + C 2)
  have hq : q ≠ 0 := by
    exact comp_X_add_C_eq_zero_iff.not.mpr (Matrix.charpoly_monic _).ne_zero
  obtain ⟨full, shift⟩ := shifted n G
  have hb := budget q hq q.natTrailingDegree (fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hc := exactCount q full hb
  change p.roots.countP (fun x => 2 < x) = 1 ↔ q.signVariations = 1
  rw [← hc, ← shift]
