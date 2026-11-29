import OMAStatements.S_mo_486019
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# Counterexample to a lower-degree equation for a real plane variety

Source: https://mathoverflow.net/questions/486019/finding-lower-degree-h-with-mathrmvarf-mathrmvarg-cap-mathrmvar
Counterexample: Matt F.'s answer https://mathoverflow.net/a/489182, which credits
its discovery to discussion with Claude. This formalizes that known example;
it makes no claim of research novelty or first-ever Lean formalization.

The witness is f = x^2 (x^2 - 4)^2 + y^2 and
 g = y (y - 1 - x) (y - 1 + x) (y - 3 - x) (y - 3 + x).
If V(f) = V(g) intersect V(h), then h has one common strict sign at
(-3,0), (-1,0), (1,0), (3,0), by continuity along the four diagonal lines
of V(g). It vanishes at (-2,0), (0,0), (2,0). The sixth finite difference
of a univariate polynomial of degree at most 5 then gives a contradiction.
This is a finite-difference version of the source's multiplicity argument.
-/

namespace VarietyCounterexample

open MvPolynomial

private noncomputable def ev (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  MvPolynomial.eval (Fin.cons x (fun _ : Fin 1 => y)) p

private noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 * (X 0 ^ 2 - C 4) ^ 2 + X 1 ^ 2

private noncomputable def g : MvPolynomial (Fin 2) ℝ :=
  X 1 * (X 1 - C 1 - X 0) * (X 1 - C 1 + X 0) *
    (X 1 - C 3 - X 0) * (X 1 - C 3 + X 0)

private lemma ev_f (x y : ℝ) :
    ev f x y = (x * (x - 2) * (x + 2)) ^ 2 + y ^ 2 := by
  simp [ev, f]
  ring

private lemma ev_g (x y : ℝ) :
    ev g x y = y * (y - 1 - x) * (y - 1 + x) * (y - 3 - x) * (y - 3 + x) := by
  simp [ev, g]

private lemma f_zero (x y : ℝ) :
    ev f x y = 0 ↔ y = 0 ∧ (x = -2 ∨ x = 0 ∨ x = 2) := by
  rw [ev_f, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

private noncomputable def restriction : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  (Polynomial.mapRingHom (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)))).comp
    (MvPolynomial.finSuccEquiv ℝ 1).toRingHom

private lemma restriction_eval (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (restriction p).eval x = ev p x 0 := by
  exact (MvPolynomial.eval_eq_eval_mv_eval' (fun _ : Fin 1 => (0 : ℝ)) x p).symm

private lemma restriction_degree (p : MvPolynomial (Fin 2) ℝ) :
    (restriction p).natDegree ≤ p.totalDegree := by
  change (Polynomial.map _ (MvPolynomial.finSuccEquiv ℝ 1 p)).natDegree ≤ _
  exact (Polynomial.natDegree_map_le).trans (by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree p 0)

private lemma restriction_X0 : restriction (X 0) = Polynomial.X := by
  simp [restriction, MvPolynomial.finSuccEquiv_X_zero]

private lemma restriction_X1 : restriction (X 1) = 0 := by
  change Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℝ)))
    (MvPolynomial.finSuccEquiv ℝ 1 (X (Fin.succ (0 : Fin 1)))) = 0
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp

private lemma restriction_C (r : ℝ) : restriction (C r) = Polynomial.C r := by
  simp [restriction, MvPolynomial.finSuccEquiv_apply]

private lemma restriction_f : restriction f =
    Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C 4) ^ 2 := by
  simp [f, restriction_X0, restriction_X1, restriction_C]

private lemma f_degree_lower : 6 ≤ f.totalDegree := by
  have hd : (restriction f).natDegree = 6 := by
    rw [restriction_f, Polynomial.natDegree_mul
      (pow_ne_zero 2 Polynomial.X_ne_zero)
      (pow_ne_zero 2 (Polynomial.monic_X_pow_sub_C (4 : ℝ) (by decide : 2 ≠ 0)).ne_zero)]
    simp [Polynomial.natDegree_pow]
  exact hd ▸ restriction_degree f

private lemma degree_mul_le (p q : MvPolynomial (Fin 2) ℝ) (m n : ℕ)
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p * q).totalDegree ≤ m + n :=
  (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq)

private lemma f_degree_upper : f.totalDegree ≤ 6 := by
  have hsub : (X 0 ^ 2 - C (4 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    calc
      _ ≤ (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree :=
        MvPolynomial.totalDegree_sub_C_le _ _
      _ = 2 := MvPolynomial.totalDegree_X_pow 0 2
  have hsq : ((X 0 ^ 2 - C (4 : ℝ)) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have hprod : (X 0 ^ 2 * (X 0 ^ 2 - C (4 : ℝ)) ^ 2 :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 6 :=
    degree_mul_le _ _ 2 4 (by simp) hsq
  change (X 0 ^ 2 * (X 0 ^ 2 - C (4 : ℝ)) ^ 2 + X 1 ^ 2 :
    MvPolynomial (Fin 2) ℝ).totalDegree ≤ 6
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hprod (by simp))

private lemma f_degree : f.totalDegree = 6 :=
  Nat.le_antisymm f_degree_upper f_degree_lower

private lemma g_degree_upper : g.totalDegree ≤ 5 := by
  have hsub (r : ℝ) : (X 1 - C r : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    simpa using MvPolynomial.totalDegree_sub_C_le (X (1 : Fin 2)) r
  have hminus (r : ℝ) : (X 1 - C r - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hsub r) (by simp))
  have hplus (r : ℝ) : (X 1 - C r + X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hsub r) (by simp))
  exact degree_mul_le _ _ 4 1
    (degree_mul_le _ _ 3 1
      (degree_mul_le _ _ 2 1
        (degree_mul_le _ _ 1 1 (by simp) (hminus 1)) (hplus 1)) (hminus 3)) (hplus 3)

private lemma continuous_nonzero_same_sign (u : ℝ → ℝ) (hu : Continuous u)
    (hne : ∀ t, u t ≠ 0) (a b : ℝ) : 0 < u a * u b := by
  rcases lt_or_gt_of_ne (hne a) with ha | ha
  · have hb : u b < 0 := by
      by_contra hb
      obtain ⟨t, ht⟩ := intermediate_value_univ a b hu ⟨ha.le, le_of_not_gt hb⟩
      exact hne t ht
    exact mul_pos_of_neg_of_neg ha hb
  · have hb : 0 < u b := by
      by_contra hb
      obtain ⟨t, ht⟩ := intermediate_value_univ b a hu ⟨le_of_not_gt hb, ha.le⟩
      exact hne t ht
    exact mul_pos ha hb

private lemma positive_product_trans {a b c : ℝ} (hab : 0 < a * b) (hbc : 0 < b * c) :
    0 < a * c := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_pos ha (pos_of_mul_pos_right hbc hb.le)
  · exact mul_pos_of_neg_of_neg ha (neg_of_mul_pos_right hbc hb.le)

private lemma continuous_line (h : MvPolynomial (Fin 2) ℝ) (c m : ℝ) :
    Continuous (fun x : ℝ => ev h x (c + m * x)) := by
  apply (MvPolynomial.continuous_eval h).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

private lemma line_nonzero (h : MvPolynomial (Fin 2) ℝ)
    (H : ∀ x y, ev f x y = 0 ↔ ev g x y = 0 ∧ ev h x y = 0)
    (c m : ℝ) (hc : c = 1 ∨ c = 3) (hm : m = 1 ∨ m = -1) (x : ℝ) :
    ev h x (c + m * x) ≠ 0 := by
  intro hh
  have hg : ev g x (c + m * x) = 0 := by
    rcases hc with rfl | rfl <;> rcases hm with rfl | rfl <;> rw [ev_g] <;> ring
  obtain ⟨hy, hx⟩ := (f_zero x (c + m * x)).mp ((H x (c + m * x)).mpr ⟨hg, hh⟩)
  rcases hc with rfl | rfl <;> rcases hm with rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> norm_num at hy

private lemma line_same_sign (h : MvPolynomial (Fin 2) ℝ)
    (H : ∀ x y, ev f x y = 0 ↔ ev g x y = 0 ∧ ev h x y = 0)
    (c m : ℝ) (hc : c = 1 ∨ c = 3) (hm : m = 1 ∨ m = -1) (a b : ℝ) :
    0 < ev h a (c + m * a) * ev h b (c + m * b) :=
  continuous_nonzero_same_sign _ (continuous_line h c m) (line_nonzero h H c m hc hm) a b

private lemma common_sign (h : MvPolynomial (Fin 2) ℝ)
    (H : ∀ x y, ev f x y = 0 ↔ ev g x y = 0 ∧ ev h x y = 0) :
    0 < ev h (-3) 0 * ev h (-1) 0 ∧
      0 < ev h (-1) 0 * ev h 1 0 ∧ 0 < ev h 1 0 * ev h 3 0 := by
  have hA : 0 < ev h (-3) 0 * ev h 0 3 := by
    simpa using line_same_sign h H 3 1 (Or.inr rfl) (Or.inl rfl) (-3) 0
  have hH : 0 < ev h 0 3 * ev h 1 2 := by
    have hs := line_same_sign h H 3 (-1) (Or.inr rfl) (Or.inr rfl) 0 1
    norm_num at hs
    exact hs
  have hB : 0 < ev h (-1) 0 * ev h 1 2 := by
    have hs := line_same_sign h H 1 1 (Or.inl rfl) (Or.inl rfl) (-1) 1
    norm_num at hs
    exact hs
  have hC : 0 < ev h 1 0 * ev h 0 1 := by
    simpa using line_same_sign h H 1 (-1) (Or.inl rfl) (Or.inr rfl) 1 0
  have hF : 0 < ev h 0 1 * ev h 1 2 := by
    have hs := line_same_sign h H 1 1 (Or.inl rfl) (Or.inl rfl) 0 1
    norm_num at hs
    exact hs
  have hD : 0 < ev h 3 0 * ev h 1 2 := by
    have hs := line_same_sign h H 3 (-1) (Or.inr rfl) (Or.inr rfl) 3 1
    norm_num at hs
    exact hs
  have hAE := positive_product_trans hA hH
  have hCE := positive_product_trans hC hF
  exact ⟨positive_product_trans hAE (by simpa [mul_comm] using hB),
    positive_product_trans hB (by simpa [mul_comm] using hCE),
    positive_product_trans hCE (by simpa [mul_comm] using hD)⟩

private lemma sixth_difference (p : Polynomial ℝ) (hdeg : p.natDegree ≤ 5) :
    p.eval (-3) - 6 * p.eval (-2) + 15 * p.eval (-1) - 20 * p.eval 0 +
      15 * p.eval 1 - 6 * p.eval 2 + p.eval 3 = 0 := by
  have hd : p.natDegree < 6 := by omega
  simp only [Polynomial.eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

private theorem impossible_common_sign (p : Polynomial ℝ) (hdeg : p.natDegree ≤ 5)
    (hminus : p.eval (-2) = 0) (hzero : p.eval 0 = 0) (hplus : p.eval 2 = 0)
    (h1 : 0 < p.eval (-3) * p.eval (-1))
    (h2 : 0 < p.eval (-1) * p.eval 1)
    (h3 : 0 < p.eval 1 * p.eval 3) : False := by
  have hs := sixth_difference p hdeg
  rw [hminus, hzero, hplus] at hs
  rcases mul_pos_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hc := pos_of_mul_pos_right h2 hb.le
    have hd := pos_of_mul_pos_right h3 hc.le
    linarith
  · have hc := neg_of_mul_pos_right h2 hb.le
    have hd := neg_of_mul_pos_right h3 hc.le
    linarith


private lemma no_low_degree (h : MvPolynomial (Fin 2) ℝ) (hd : h.totalDegree ≤ 5)
    (H : ∀ x y, ev f x y = 0 ↔ ev g x y = 0 ∧ ev h x y = 0) : False := by
  have hz (x : ℝ) (hx : x = -2 ∨ x = 0 ∨ x = 2) : ev h x 0 = 0 :=
    ((H x 0).mp ((f_zero x 0).mpr ⟨rfl, hx⟩)).2
  obtain ⟨h1, h2, h3⟩ := common_sign h H
  apply impossible_common_sign (restriction h) ((restriction_degree h).trans hd)
  · rw [restriction_eval]
    exact hz (-2) (Or.inl rfl)
  · rw [restriction_eval]
    exact hz 0 (Or.inr (Or.inl rfl))
  · rw [restriction_eval]
    exact hz 2 (Or.inr (Or.inr rfl))
  · simpa only [restriction_eval] using h1
  · simpa only [restriction_eval] using h2
  · simpa only [restriction_eval] using h3

private def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {v | MvPolynomial.eval v p = 0}

private lemma coordinates (v : Fin 2 → ℝ) :
    v = Fin.cons (v 0) (fun _ : Fin 1 => v 1) := by
  funext i
  fin_cases i <;> rfl

private lemma zeros_subset : zeroSet f ⊆ zeroSet g := by
  intro v hv
  rw [coordinates v] at hv ⊢
  change ev f (v 0) (v 1) = 0 at hv
  change ev g (v 0) (v 1) = 0
  have hy := ((f_zero (v 0) (v 1)).mp hv).1
  rw [ev_g, hy]
  ring

set_option maxHeartbeats 1000000 in
private theorem not_target : ¬ (∀ p q : MvPolynomial (Fin 2) ℝ,
    q.totalDegree < p.totalDegree → zeroSet p ⊆ zeroSet q →
      ∃ h : MvPolynomial (Fin 2) ℝ, h.totalDegree < p.totalDegree ∧
        zeroSet p = zeroSet q ∩ zeroSet h) := by
  intro hall
  have hgf : g.totalDegree < f.totalDegree := by
    calc
      g.totalDegree ≤ 5 := g_degree_upper
      _ < 6 := by decide
      _ = f.totalDegree := f_degree.symm
  obtain ⟨h, hd, H⟩ := hall f g hgf zeros_subset
  apply no_low_degree h (Nat.le_of_lt_succ (lt_of_lt_of_eq hd f_degree))
  intro x y
  change (Fin.cons x (fun _ : Fin 1 => y)) ∈ zeroSet f ↔
    (Fin.cons x (fun _ : Fin 1 => y)) ∈ zeroSet g ∩ zeroSet h
  exact Set.ext_iff.mp H _

end VarietyCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019.main) :=
  VarietyCounterexample.not_target
