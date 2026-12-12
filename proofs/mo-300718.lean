import OMAStatements.S_mo_300718
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_300718 Set

namespace Frame300718

private lemma identity (r : Triple) (G : Coeff) (h : Skew G) :
    contraction r G = -obstruction r (twist G) := by
  simp [contraction, Fin.sum_univ_three, cotton, off, sch, obstruction, twist]
  rw [h 0 2 1, h 1 0 2, h 2 1 0]
  ring

private theorem criterionProof : Criterion := by
  refine ⟨identity, ?_, ?_⟩
  · intro r G h heq hne
    rw [identity r G h]
    unfold obstruction
    rw [← heq]
    simp [sub_ne_zero.mpr hne]
  · intro X _ _ r G W hr hW hframe
    have dense : Dense (regular r) := by
      unfold regular
      refine dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite fun j =>
        isClosed_frontier.isOpen_compl) ?_
      intro i
      refine dense_iInter_of_isOpen (fun j => isClosed_frontier.isOpen_compl) ?_
      intro j
      exact interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (isClosed_eq (hr i) (hr j)))
    have iffReg (p : X) (hp : p ∈ regular r) :
        W p = 0 ↔ obstruction (r p) (twist (G p)) = 0 := by
      obtain ⟨hs, he⟩ := hframe p hp
      rw [he, identity _ _ hs, abs_neg, abs_eq_zero]
    refine ⟨dense, fun h p hp => (iffReg p hp).mp (h p), ?_⟩
    intro h
    have sub : regular r ⊆ {p | W p = 0} := fun p hp => (iffReg p hp).mpr (h p hp)
    intro p
    exact closure_minimal sub (isClosed_eq hW continuous_const) (dense p)

noncomputable section

private def b (c : ℝ) : Coeff := bracket ![1, 2, c]
private def G (c : ℝ) : Coeff := koszul (b c)
private def eig (c : ℝ) : Triple :=
  ![(1-(2-c)^2)/2, (4-(c-1)^2)/2, (c^2-1)/2]

private lemma skewG (c : ℝ) : Skew (G c) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [G, koszul, b, bracket] <;> ring

private lemma entry2 {α : Type} (x y z : α) : ![x,y,z] (2 : Fin 3) = z := rfl

private lemma n01 : (0 : Fin 3) ≠ 1 := by decide
private lemma n02 : (0 : Fin 3) ≠ 2 := by decide
private lemma n12 : (1 : Fin 3) ≠ 2 := by decide

private lemma cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma twistG (c : ℝ) : twist (G c) = ![1,2,c] := by
  funext i
  rcases cases3 i with rfl | rfl | rfl <;>
    simp only [n01, n02, n12, n01.symm, n02.symm, n12.symm,
      ne_eq, not_false_eq_true, true_and, twist, G, koszul, b, bracket, entry2,
      Matrix.cons_val_one, Matrix.cons_val_zero, ite_true] <;> ring

set_option maxHeartbeats 1500000 in
private lemma ricciG (c : ℝ) (i j : Fin 3) :
    ricci (b c) (G c) i j = if i = j then eig c i else 0 := by
  rcases cases3 i with rfl | rfl | rfl <;>
    rcases cases3 j with rfl | rfl | rfl <;>
    simp only [n01, n02, n12, n01.symm, n02.symm, n12.symm,
      ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false,
      ricci, Fin.sum_univ_three, G, koszul, b, bracket, eig,
      entry2, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true, ite_false] <;> ring

private def polynomial (c : ℝ) := obstruction (eig c) ![1,2,c]

private lemma root : ∃ c : ℝ, -2 < c ∧ c < -1 ∧ polynomial c = 0 := by
  have h : Continuous polynomial := by
    unfold polynomial
    simp [obstruction, eig]
    fun_prop
  have hleft : polynomial (-2) < 0 := by norm_num [polynomial, obstruction, eig, entry2]
  have hright : 0 < polynomial (-1) := by norm_num [polynomial, obstruction, eig, entry2]
  obtain ⟨c, hc, h0⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1)
    h.continuousOn (show (0 : ℝ) ∈ Icc (polynomial (-2)) (polynomial (-1)) from
      ⟨hleft.le, hright.le⟩)
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_, h0⟩
  · rintro rfl
    exact hleft.ne h0
  · rintro rfl
    exact hright.ne' h0






private lemma rescale (c : ℝ) (hc : c < -1) :
    ∃ s : Triple, (∀ i, 0 < s i) ∧
      ∀ i j k, b c i j k = s i * s j / s k * bracket ![1,1,-1] i j k := by
  let x := Real.sqrt (-c)
  let y := Real.sqrt 2
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hy : 0 < y := Real.sqrt_pos.mpr (by norm_num)
  have hxx : x^2 = -c := Real.sq_sqrt (by linarith)
  have hyy : y^2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : x*y / (x*y) = 1 := div_self (by positivity)
  have h2 : y*(x*y)/x = 2 := by
    apply (div_eq_iff hx.ne').mpr
    rw [← hyy]
    ring
  have h3 : (x*y)*x/y = -c := by
    apply (div_eq_iff hy.ne').mpr
    rw [← hxx]
    ring
  refine ⟨![x*y, x, y], ?_, ?_⟩
  · intro i
    rcases cases3 i with rfl | rfl | rfl <;>
      simp only [entry2, Matrix.cons_val_one, Matrix.cons_val_zero] <;> positivity
  · intro i j k
    rcases cases3 i with rfl | rfl | rfl <;>
      rcases cases3 j with rfl | rfl | rfl <;>
      rcases cases3 k with rfl | rfl | rfl <;>
      simp only [n01, n02, n12, n01.symm, n02.symm, n12.symm,
      ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false,
      b, bracket, entry2, Matrix.cons_val_one,
        Matrix.cons_val_zero, ite_true, ite_false, mul_zero, mul_one,
        h1, h2, h3, show y*x / (x*y) = 1 by rw [mul_comm y, h1],
        show (x*y)*y/x = 2 by rw [mul_comm (x*y), h2],
        show x*(x*y)/y = -c by rw [mul_comm x, h3]] <;> ring

private lemma ordering (c : ℝ) (hc : c < -1) :
    eig c 0 < eig c 1 ∧ eig c 1 < eig c 2 := by
  simp only [eig, entry2, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · linarith
  · nlinarith [mul_pos_of_neg_of_neg (show c-2 < 0 by linarith)
      (show c+1 < 0 by linarith)]

private lemma nonflat (c : ℝ) (hc : c < -1) : 0 < cotton (eig c) (G c) 2 := by
  obtain ⟨h01, h12⟩ := ordering c hc
  have pos1 := mul_pos_of_neg_of_neg (sub_neg.mpr h12) (show (1+c)/2 < 0 by linarith)
  have pos2 := mul_pos_of_neg_of_neg (sub_neg.mpr (h01.trans h12))
    (show (c-1)/2 < 0 by linarith)
  apply lt_of_lt_of_eq (add_pos pos1 pos2)
  simp only [n01, n02, n12, n01.symm, n02.symm, n12.symm,
      ne_eq, not_false_eq_true, true_and, cotton, off, sch, G, koszul, b,
    bracket, entry2, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true]
  ring

private theorem exampleProof : ExampleMetric := by
  obtain ⟨c, hlo, hhi, hz⟩ := root
  obtain ⟨s, hs, hbr⟩ := rescale c hhi
  obtain ⟨h01, h12⟩ := ordering c hhi
  refine ⟨c, s, eig c, hlo, hhi, hs, hbr, skewG c, ricciG c, h01, h12,
    ?_, nonflat c hhi, ?_⟩
  · intro i
    change twist (G c) i ≠ 0
    rw [twistG]
    rcases cases3 i with rfl | rfl | rfl <;>
      norm_num [entry2]
    linarith
  · change contraction (eig c) (G c) = 0
    rw [identity _ _ (skewG c), twistG, neg_eq_zero]
    exact hz

end

end Frame300718

theorem OMA.solution : type_of% @OMA.S_mo_300718.main := by
  exact ⟨Frame300718.criterionProof, Frame300718.exampleProof⟩
