import OMAStatements.S_mo_349009
import Mathlib

open OMA.S_mo_349009

namespace OMA.P_mo_349009

lemma sumFin_eq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]

lemma dot_sym {n : Nat} (x y : Vec n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_lin {n m : Nat} (c : Fin m → Int) (B : Fin m → Vec n) (x : Vec n) :
    dot (linComb c B) x = ∑ i, c i * dot (B i) x := by
  simp only [dot, linComb, sumFin_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma dot_std {n : Nat} (x : Vec n) (j : Fin n) : dot (stdBasis j) x = x j := by
  simp only [dot, stdBasis, sumFin_eq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma eval_pair {n : Nat} {A B : Fin n → Vec n}
    (h : ∀ i j, i ≠ j → dot (A i) (B j) = 0)
    (c : Fin n → Int) (j : Fin n) :
    dot (linComb c A) (B j) = c j * dot (A j) (B j) := by
  rw [dot_lin, Finset.sum_eq_single j]
  · intro i _ hi
    simp [h i j hi]
  · simp

lemma reverse_pair {n : Nat} {A B : Fin n → Vec n}
    (h : DualEdgeConormalPair A B) : DualEdgeConormalPair B A := by
  constructor
  · intro i j hij
    rw [dot_sym]
    exact h.1 j i (Ne.symm hij)
  · intro i
    rw [dot_sym]
    exact h.2 i

lemma separate {n : Nat} {A : Fin n → Vec n} (hA : IsZBasis A)
    {x y : Vec n} (h : ∀ i, dot (A i) x = dot (A i) y) : x = y := by
  funext j
  obtain ⟨c, hc, _⟩ := hA (stdBasis j)
  calc
    x j = dot (stdBasis j) x := (dot_std x j).symm
    _ = dot (linComb c A) x := by rw [hc]
    _ = dot (linComb c A) y := by simp only [dot_lin, h]
    _ = dot (stdBasis j) y := by rw [hc]
    _ = y j := dot_std y j

lemma transfer {n : Nat} (A B : Fin n → Vec n) (hA : IsZBasis A)
    (hB : ∀ j, IsPrimitive (B j)) (h : DualEdgeConormalPair A B) :
    (∀ j, dot (A j) (B j) = 1) ∧ IsZBasis B := by
  have hd : ∀ j, dot (A j) (B j) = 1 := by
    intro j
    obtain ⟨x, hx⟩ := hB j
    obtain ⟨c, hc, _⟩ := hA x
    have he := eval_pair h.1 c j
    rw [hc, dot_sym x (B j), hx] at he
    apply Int.eq_one_of_dvd_one (le_of_lt (h.2 j))
    exact ⟨c j, by rw [mul_comm]; exact he⟩
  refine ⟨hd, ?_⟩
  have ev (c : Fin n → Int) (j : Fin n) :
      dot (A j) (linComb c B) = c j := by
    rw [dot_sym, eval_pair (reverse_pair h).1, dot_sym (B j), hd, mul_one]
  intro x
  refine ⟨fun j => dot (A j) x, ?_, ?_⟩
  · apply separate hA
    intro j
    rw [ev]
  · intro c hc
    funext j
    rw [← ev c j, hc]

lemma witness_pair : DualEdgeConormalPair witnessU witnessV := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [dot, sumFin_eq, Fin.sum_univ_two, witnessU, witnessV] at *
  · intro i
    fin_cases i <;> norm_num [dot, sumFin_eq, Fin.sum_univ_two, witnessU, witnessV]

lemma witness_diag (i : Fin 2) : dot (witnessU i) (witnessV i) = 1 := by
  fin_cases i <;> norm_num [dot, sumFin_eq, Fin.sum_univ_two, witnessU, witnessV]

lemma witness_basis : IsZBasis witnessU := by
  intro x
  let c : Fin 2 → Int := fun i => if i = 0 then x 0 else x 1 - x 0
  have hc : linComb c witnessU = x := by
    funext j
    fin_cases j <;> norm_num [c, linComb, sumFin_eq, Fin.sum_univ_two, witnessU]
    <;> omega
  refine ⟨c, hc, ?_⟩
  intro c' hc'
  funext j
  have h1 := eval_pair witness_pair.1 c' j
  have h2 := eval_pair witness_pair.1 c j
  rw [hc', witness_diag, mul_one] at h1
  rw [hc, witness_diag, mul_one] at h2
  exact h1.symm.trans h2

end OMA.P_mo_349009

open OMA.P_mo_349009

theorem OMA.solution : type_of% @OMA.S_mo_349009.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n U V hU hV h
    obtain ⟨hd, hb⟩ := transfer U V hU hV h
    refine ⟨hd, hb, ?_⟩
    intro k f hf
    exact ⟨f, V, hf, hb, fun a => rfl⟩
  · intro n U V hV hU h
    obtain ⟨hd, hb⟩ := transfer V U hV hU (reverse_pair h)
    exact ⟨fun i => (dot_sym (U i) (V i)).trans (hd i), hb⟩
  · have hU : ∀ i, IsPrimitive (witnessU i) := fun i => ⟨witnessV i, witness_diag i⟩
    have hV : ∀ i, IsPrimitive (witnessV i) :=
      fun i => ⟨witnessU i, (dot_sym _ _).trans (witness_diag i)⟩
    exact ⟨witness_basis, (transfer _ _ witness_basis hV witness_pair).2,
      witness_pair, hU, hV⟩
