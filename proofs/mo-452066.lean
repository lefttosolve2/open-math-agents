import OMAStatements.S_mo_452066
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_452066

theorem x8_foldl_sum (h : ℕ → ℚ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + h i) 0 = ∑ i ∈ Finset.range n, h i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

theorem x8_qInt_eq (q : ℚ) (n : ℕ) : qInt q n = ∑ j ∈ Finset.range n, q ^ j := by
  unfold qInt; exact x8_foldl_sum _ n

theorem x8_qInt_zero (q : ℚ) : qInt q 0 = 0 := by simp [x8_qInt_eq]

theorem x8_qInt_succ (q : ℚ) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  simp [x8_qInt_eq, Finset.sum_range_succ]

theorem x8_qInt_geom (q : ℚ) (n : ℕ) : (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [x8_qInt_zero]
  | succ n ih => rw [x8_qInt_succ, pow_succ]; linear_combination ih

theorem x8_qInt_add (q : ℚ) (a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction b with
  | zero => simp [x8_qInt_zero]
  | succ b ih => rw [← add_assoc, x8_qInt_succ, ih, x8_qInt_succ]; ring

theorem x8_polyMul_eq (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f g k = ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
  unfold polyMul; exact x8_foldl_sum _ _

theorem x8_polyMul_monom (n : ℕ) (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    polyMul (polyMonom n c) f k = if n ≤ k then c * f (k - n) else 0 := by
  rw [x8_polyMul_eq]
  simp only [polyMonom, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  by_cases h : n ≤ k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem x8_leibniz (q : ℚ) (f g : ℕ → ℚ) (k : ℕ) :
    qDeriv q (polyMul f g) k =
      polyAdd (polyMul (qDeriv q f) g) (polyMul (qDilate q f) (qDeriv q g)) k := by
  simp only [qDeriv, polyAdd, qDilate, x8_polyMul_eq]
  rw [Finset.mul_sum]
  have hsplit : ∀ i ∈ Finset.range (k + 1 + 1),
      qInt q (k + 1) * (f i * g (k + 1 - i)) =
        qInt q i * f i * g (k + 1 - i) +
          q ^ i * f i * (qInt q (k + 1 - i) * g (k + 1 - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show qInt q (k + 1) = qInt q i + q ^ i * qInt q (k + 1 - i) by
      rw [← x8_qInt_add]; congr 1; omega]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp [x8_qInt_zero]
  · rw [Finset.sum_range_succ]
    simp [x8_qInt_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have : k + 1 - i = k - i + 1 := by omega
    rw [this]

theorem x8_qInt_nonneg (q : ℚ) (hq : 0 < q) (n : ℕ) : 0 ≤ qInt q n := by
  rw [x8_qInt_eq]; exact Finset.sum_nonneg (fun j _ => by positivity)

theorem x8_qInt_pos (q : ℚ) (hq : 0 < q) (n : ℕ) (hn : 1 ≤ n) : 0 < qInt q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [x8_qInt_succ]
  have := x8_qInt_nonneg q hq m
  positivity

theorem x8_qInt_neg_even (k : ℕ) : qInt (-1) (2 * k) = 0 := by
  induction k with
  | zero => simp [x8_qInt_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, x8_qInt_succ, x8_qInt_succ, ih, pow_succ,
      pow_mul]
    simp

def x8P (q : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | m + 1, k => qInt q (k + 1) * x8P q m (k + 1)

theorem x8P_succ' (q : ℚ) (m : ℕ) : ∀ k, x8P q (m + 1) k = x8P q m k * qInt q (k + m + 1) := by
  induction m with
  | zero => intro k; simp [x8P]
  | succ m ih =>
    intro k
    rw [x8P, ih (k + 1), x8P]
    rw [show k + 1 + m + 1 = k + (m + 1) + 1 by ring]
    ring

theorem x8P_zero (q : ℚ) (m : ℕ) : x8P q m 0 = qFact q m := by
  induction m with
  | zero => simp [x8P, qFact]
  | succ m ih => rw [x8P_succ', ih, qFact]; simp; ring

theorem x8_iter (q : ℚ) (f : ℕ → ℚ) (m : ℕ) :
    ∀ k, qDerivIter q m f k = x8P q m k * f (k + m) := by
  induction m with
  | zero => intro k; simp [qDerivIter, x8P]
  | succ m ih =>
    intro k
    rw [qDerivIter, qDeriv, ih (k + 1), x8P]
    rw [show k + 1 + m = k + (m + 1) by ring]
    ring

theorem x8_qFact_pos (q : ℚ) (hq : 0 < q) (d : ℕ) : 0 < qFact q d := by
  induction d with
  | zero => simp [qFact]
  | succ d ih => rw [qFact]; exact mul_pos (x8_qInt_pos q hq _ (by omega)) ih

theorem x8_t2 (q : ℚ) :
      let opOne : List (ℕ → ℚ) := [polyMonom 0 1]
      let opX : List (ℕ → ℚ) := [polyMonom 1 1]
      let opD : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 1]
      let opSigma : List (ℕ → ℚ) := [polyMonom 0 1, polyMonom 1 (q - 1)]
      qOpEq (qOpAdd (qOpMul q opD opX) (qOpScale (polyMonom 0 (-q)) (qOpMul q opX opD))) opOne ∧
      (∀ (f : ℕ → ℚ) (k : ℕ), qOpApply q opSigma f k = qDilate q f k) ∧
      qOpEq (qOpMul q opSigma opX) (qOpScale (polyMonom 0 q) (qOpMul q opX opSigma)) ∧
      qOpEq (qOpMul q opD opSigma) (qOpScale (polyMonom 0 q) (qOpMul q opSigma opD)) := by
  intro opOne opX opD opSigma
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k
    simp [opOne, opX, opD, qOpMul, qOpAdd, qOpScale, qOpLeftD]
    rcases j with _|_|_|j <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none] <;>
      simp only [polyAdd, x8_polyMul_monom, qDeriv, qDilate] <;>
      simp [polyMonom] <;>
      rcases k with _|_|_|k <;> simp [x8_qInt_zero, x8_qInt_succ] <;> ring_nf
  · intro f k
    simp [opSigma, qOpApply, polyAdd, x8_polyMul_monom, qDeriv]
    rcases k with _|k
    · simp [polyMonom, qDilate]
    · simp [polyMonom, qDilate]
      have h := x8_qInt_geom q (k + 1)
      linear_combination f (k + 1) * h
  · intro j k
    simp [opSigma, opX, qOpMul, qOpAdd, qOpScale, qOpLeftD]
    rcases j with _|_|_|_|j <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none] <;>
      simp only [polyAdd, x8_polyMul_monom, qDeriv, qDilate] <;>
      simp [polyMonom] <;>
      rcases k with _|_|_|k <;> simp [x8_qInt_zero, x8_qInt_succ] <;> ring_nf
  · intro j k
    simp [opSigma, opD, qOpMul, qOpAdd, qOpScale, qOpLeftD]
    rcases j with _|_|_|_|j <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none] <;>
      simp only [polyAdd, x8_polyMul_monom, qDeriv, qDilate] <;>
      simp [polyMonom] <;>
      rcases k with _|_|_|k <;> simp [x8_qInt_zero, x8_qInt_succ] <;> ring_nf

theorem x8_t5 :
    (let opX : List (ℕ → ℚ) := [polyMonom 1 1]
      let opD : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 1]
      let opX2 : List (ℕ → ℚ) := [polyMonom 2 1]
      let opD2 : List (ℕ → ℚ) := [polyMonom 0 0, polyMonom 0 0, polyMonom 0 1]
      qOpEq (qOpMul (-1) opX2 opD) (qOpMul (-1) opD opX2) ∧
      qOpEq (qOpMul (-1) opD2 opX) (qOpMul (-1) opX opD2)) := by
  intro opX opD opX2 opD2
  refine ⟨?_, ?_⟩
  · intro j k
    simp [opX2, opD, qOpMul, qOpAdd, qOpScale, qOpLeftD]
    rcases j with _|_|_|_|j <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none] <;>
      simp only [polyAdd, x8_polyMul_monom, qDeriv, qDilate] <;>
      simp [polyMonom] <;>
      rcases k with _|_|_|_|k <;> simp [x8_qInt_zero, x8_qInt_succ] <;> ring_nf
  · intro j k
    simp [opX, opD2, qOpMul, qOpAdd, qOpScale, qOpLeftD]
    rcases j with _|_|_|_|_|j <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none] <;>
      simp only [polyAdd, x8_polyMul_monom, qDeriv, qDilate] <;>
      simp [polyMonom] <;>
      rcases k with _|_|_|_|k <;> simp [x8_qInt_zero, x8_qInt_succ] <;> ring_nf

theorem x8_iter2 (f : ℕ → ℚ) (k : ℕ) : qDerivIter (-1) 2 f k = 0 := by
  rw [x8_iter]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [x8P, x8P, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, x8_qInt_neg_even]; simp
  · rw [x8P, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, x8_qInt_neg_even]; simp

end OMA.S_mo_452066

theorem OMA.solution : type_of% @OMA.S_mo_452066.main := by
  open OMA.S_mo_452066 in
  refine ⟨⟨x8_qInt_geom, ?_, x8_qInt_neg_even, fun q n hq hn => x8_qInt_pos q hq n hn, ?_, x8_leibniz⟩, x8_t2, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [x8_qInt_zero]
    | succ n ih => rw [x8_qInt_succ, ih]; push_cast; ring
  · intro q n k
    simp only [qDeriv, polyMonom]
    by_cases h : k = n
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]; simp
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, b, h⟩; ring_nf at h; norm_num at h
    · intro q hq
      have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      refine ⟨1, (1 - q)⁻¹, ?_, ?_⟩
      · field_simp
      · field_simp; ring
  · intro q hq
    refine ⟨x8_qFact_pos q hq, ?_⟩
    intro d f hd hz
    refine ⟨?_, mul_ne_zero (x8_qFact_pos q hq d).ne' hd⟩
    intro k
    rw [x8_iter]
    rcases k with _|k
    · simp [polyMonom, x8P_zero]
    · rw [hz _ (by omega)]; simp [polyMonom]
  · refine ⟨x8_t5, x8_iter2, ?_⟩
    intro k f hf
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [x8_polyMul_monom]
      split_ifs with h
      · rw [hf _ (by omega)]; simp
      · rfl
    · intro i hi
      simp only [qDeriv]
      by_cases h : i + 1 < 2 * k
      · rw [hf _ h]; simp
      · rw [show i + 1 = 2 * k by omega, x8_qInt_neg_even]; simp
