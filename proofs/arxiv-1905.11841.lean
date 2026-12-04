import OMAStatements.S_arxiv_1905_11841
import Mathlib

open OMA.S_arxiv_1905_11841

namespace OMA.ArXiv190511841

-- The dimension pairs are those of Marczinzik's counterexample (arXiv:2205.00947).
private abbrev src : Fin 6 → Fin 7 := ![1, 2, 3, 4, 5, 2]
private abbrev tgt : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]

private theorem dynkinE7 : dynkin src tgt := by
  right
  right
  constructor
  · decide
  · intro e
    fin_cases e <;> decide

private theorem ofScalarEndomorphisms {d : Fin 7 → ℕ}
    {R : Arrows ℂ src tgt d} (v : Fin 7) (i : Fin (d v))
    (h : ∀ E : (v : Fin 7) → Square ℂ (d v),
      (∀ e, E (tgt e) * R e = R e * E (src e)) →
      ∃ c : ℂ, ∀ v, E v = c • (1 : Square ℂ (d v))) :
    indecomposable R := by
  intro E he hid
  obtain ⟨c, hc⟩ := h E he
  have hv := hid v
  rw [hc v] at hv
  have hv' := congrArg (fun A : Square ℂ (d v) => A i i) hv
  have hs : c * c = c := by
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] using hv'
  have hz : c * (c - 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hz with hzero | hone
  · exact Or.inl fun v => by simp [hc v, hzero]
  · have hc1 : c = 1 := sub_eq_zero.mp hone
    exact Or.inr fun v => by simp [hc v, hc1]

private theorem commuteEntry {a b : ℕ}
    {X : Square ℂ b} {Y : Square ℂ a} {A : Matrix (Fin b) (Fin a) ℂ}
    (h : X * A = A * Y) (i : Fin b) (j : Fin a) :
    (∑ k : Fin b, X i k * A k j) = ∑ k : Fin a, A i k * Y k j := by
  simpa only [Matrix.mul_apply] using congrArg (fun M => M i j) h

private theorem scalarEntry {n : ℕ} (c : ℂ) (i j : Fin n) :
    (c • (1 : Square ℂ n)) i j = if i = j then c else 0 := by
  by_cases h : i = j <;> simp [Matrix.smul_apply, h, smul_eq_mul]

private theorem slopeOfBlock {d : Fin 7 → ℕ} {R : Arrows ℂ src tgt d}
    {w : Fin 7 → ℤ} (hs : stable R w) (b : Fin 7 → ℕ)
    (hbd : ∀ v, b v ≤ d v) (hb : 0 < ∑ v, b v)
    (hproper : (∑ v, b v) < ∑ v, d v)
    (hblock : ∀ e (i : Fin (d (tgt e))) (j : Fin (d (src e))),
      b (tgt e) ≤ i.val → j.val < b (src e) → R e i j = 0) :
    (∑ v, w v * (b v : ℤ)) * (∑ v, (d v : ℤ)) <
    (∑ v, w v * (d v : ℤ)) * (∑ v, (b v : ℤ)) := by
  apply hs b hbd hb hproper (fun _ => 1)
  intro e i j hi hj
  simpa using hblock e i j hi hj

private abbrev d1 : Fin 7 → ℕ := ![1, 1, 2, 2, 2, 1, 1]
private abbrev b1 : Fin 7 → ℕ := ![0, 0, 1, 1, 1, 0, 1]
private def R1 : Arrows ℂ src tgt d1 := fun e => Matrix.of fun i j =>
  match e.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 1, 0, 1 => 1
  | 2, 0, 0 => 1
  | 2, 1, 1 => 1
  | 3, 0, 0 => 1
  | 3, 1, 1 => 1
  | 4, 1, 0 => 1
  | 5, 0, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem indecomp1 : indecomposable R1 := by
  apply ofScalarEndomorphisms 2 ⟨0, by decide⟩
  intro E he
  have h000 := commuteEntry (a := 1) (b := 1) (he 0) 0 0
  have h100 := commuteEntry (a := 2) (b := 1) (he 1) 0 0
  have h101 := commuteEntry (a := 2) (b := 1) (he 1) 0 1
  have h200 := commuteEntry (a := 2) (b := 2) (he 2) 0 0
  have h201 := commuteEntry (a := 2) (b := 2) (he 2) 0 1
  have h210 := commuteEntry (a := 2) (b := 2) (he 2) 1 0
  have h211 := commuteEntry (a := 2) (b := 2) (he 2) 1 1
  have h300 := commuteEntry (a := 2) (b := 2) (he 3) 0 0
  have h301 := commuteEntry (a := 2) (b := 2) (he 3) 0 1
  have h310 := commuteEntry (a := 2) (b := 2) (he 3) 1 0
  have h311 := commuteEntry (a := 2) (b := 2) (he 3) 1 1
  have h400 := commuteEntry (a := 1) (b := 2) (he 4) 0 0
  have h410 := commuteEntry (a := 1) (b := 2) (he 4) 1 0
  have h500 := commuteEntry (a := 2) (b := 1) (he 5) 0 0
  have h501 := commuteEntry (a := 2) (b := 1) (he 5) 0 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h000 h100 h101 h200 h201 h210 h211 h300 h301 h310 h311 h400 h410 h500 h501
  change E 0 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 1 (0 : Fin 1) (0 : Fin 1) at h000
  change E 1 (0 : Fin 1) (0 : Fin 1) * 0 =
    0 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h100
  change E 1 (0 : Fin 1) (0 : Fin 1) * 1 =
    0 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h101
  change E 2 (0 : Fin 2) (0 : Fin 2) * 1 + E 2 (0 : Fin 2) (1 : Fin 2) * 0 =
    1 * E 3 (0 : Fin 2) (0 : Fin 2) + 0 * E 3 (1 : Fin 2) (0 : Fin 2) at h200
  change E 2 (0 : Fin 2) (0 : Fin 2) * 0 + E 2 (0 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 3 (0 : Fin 2) (1 : Fin 2) + 0 * E 3 (1 : Fin 2) (1 : Fin 2) at h201
  change E 2 (1 : Fin 2) (0 : Fin 2) * 1 + E 2 (1 : Fin 2) (1 : Fin 2) * 0 =
    0 * E 3 (0 : Fin 2) (0 : Fin 2) + 1 * E 3 (1 : Fin 2) (0 : Fin 2) at h210
  change E 2 (1 : Fin 2) (0 : Fin 2) * 0 + E 2 (1 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 3 (0 : Fin 2) (1 : Fin 2) + 1 * E 3 (1 : Fin 2) (1 : Fin 2) at h211
  change E 3 (0 : Fin 2) (0 : Fin 2) * 1 + E 3 (0 : Fin 2) (1 : Fin 2) * 0 =
    1 * E 4 (0 : Fin 2) (0 : Fin 2) + 0 * E 4 (1 : Fin 2) (0 : Fin 2) at h300
  change E 3 (0 : Fin 2) (0 : Fin 2) * 0 + E 3 (0 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 4 (0 : Fin 2) (1 : Fin 2) + 0 * E 4 (1 : Fin 2) (1 : Fin 2) at h301
  change E 3 (1 : Fin 2) (0 : Fin 2) * 1 + E 3 (1 : Fin 2) (1 : Fin 2) * 0 =
    0 * E 4 (0 : Fin 2) (0 : Fin 2) + 1 * E 4 (1 : Fin 2) (0 : Fin 2) at h310
  change E 3 (1 : Fin 2) (0 : Fin 2) * 0 + E 3 (1 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 4 (0 : Fin 2) (1 : Fin 2) + 1 * E 4 (1 : Fin 2) (1 : Fin 2) at h311
  change E 4 (0 : Fin 2) (0 : Fin 2) * 0 + E 4 (0 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 5 (0 : Fin 1) (0 : Fin 1) at h400
  change E 4 (1 : Fin 2) (0 : Fin 2) * 0 + E 4 (1 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 5 (0 : Fin 1) (0 : Fin 1) at h410
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h500
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h501
  simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at h000 h100 h101 h200 h201 h210 h211 h300 h301 h310 h311 h400 h410 h500 h501
  refine ⟨E 2 ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  intro v
  apply Matrix.ext
  intro i j
  simp only [scalarEntry]
  fin_cases v <;> fin_cases i <;> fin_cases j
  all_goals simp
  · linear_combination h000 - h100 + h101 - h201 - h301 - h400 + h500 - h501
  · linear_combination -h100 + h101 - h201 - h301 - h400 + h500 - h501
  · linear_combination h201 + h301 + h400
  · linear_combination -h100
  · linear_combination -h100 - h201 - h301 - h400 + h500 - h501
  · linear_combination -h200
  · linear_combination h301 + h400
  · linear_combination -h100 - h210
  · linear_combination -h100 - h201 - h211 - h301 - h400 + h500 - h501
  · linear_combination -h200 - h300
  · linear_combination h400
  · linear_combination -h100 - h210 - h310
  · linear_combination -h100 - h201 - h211 - h301 - h311 - h400 + h500 - h501
  · linear_combination -h100 - h201 - h211 - h301 - h311 - h400 - h410 + h500 - h501
  · linear_combination -h100 + h500

private theorem block1 (e : Fin 6) (i : Fin (d1 (tgt e)))
    (j : Fin (d1 (src e))) (hi : b1 (tgt e) ≤ i.val)
    (hj : j.val < b1 (src e)) : R1 e i j = 0 := by
  fin_cases e <;> fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert hi hj; decide)

private abbrev d2 : Fin 7 → ℕ := ![0, 1, 2, 2, 1, 0, 1]
private abbrev b2 : Fin 7 → ℕ := ![0, 1, 1, 1, 0, 0, 0]
private def R2 : Arrows ℂ src tgt d2 := fun e => Matrix.of fun i j =>
  match e.val, i.val, j.val with
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 2, 0, 0 => 1
  | 2, 1, 1 => 1
  | 3, 1, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem indecomp2 : indecomposable R2 := by
  apply ofScalarEndomorphisms 2 ⟨0, by decide⟩
  intro E he
  have h100 := commuteEntry (a := 2) (b := 1) (he 1) 0 0
  have h101 := commuteEntry (a := 2) (b := 1) (he 1) 0 1
  have h200 := commuteEntry (a := 2) (b := 2) (he 2) 0 0
  have h201 := commuteEntry (a := 2) (b := 2) (he 2) 0 1
  have h210 := commuteEntry (a := 2) (b := 2) (he 2) 1 0
  have h211 := commuteEntry (a := 2) (b := 2) (he 2) 1 1
  have h300 := commuteEntry (a := 1) (b := 2) (he 3) 0 0
  have h310 := commuteEntry (a := 1) (b := 2) (he 3) 1 0
  have h500 := commuteEntry (a := 2) (b := 1) (he 5) 0 0
  have h501 := commuteEntry (a := 2) (b := 1) (he 5) 0 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h100 h101 h200 h201 h210 h211 h300 h310 h500 h501
  change E 1 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h100
  change E 1 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h101
  change E 2 (0 : Fin 2) (0 : Fin 2) * 1 + E 2 (0 : Fin 2) (1 : Fin 2) * 0 =
    1 * E 3 (0 : Fin 2) (0 : Fin 2) + 0 * E 3 (1 : Fin 2) (0 : Fin 2) at h200
  change E 2 (0 : Fin 2) (0 : Fin 2) * 0 + E 2 (0 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 3 (0 : Fin 2) (1 : Fin 2) + 0 * E 3 (1 : Fin 2) (1 : Fin 2) at h201
  change E 2 (1 : Fin 2) (0 : Fin 2) * 1 + E 2 (1 : Fin 2) (1 : Fin 2) * 0 =
    0 * E 3 (0 : Fin 2) (0 : Fin 2) + 1 * E 3 (1 : Fin 2) (0 : Fin 2) at h210
  change E 2 (1 : Fin 2) (0 : Fin 2) * 0 + E 2 (1 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 3 (0 : Fin 2) (1 : Fin 2) + 1 * E 3 (1 : Fin 2) (1 : Fin 2) at h211
  change E 3 (0 : Fin 2) (0 : Fin 2) * 0 + E 3 (0 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 4 (0 : Fin 1) (0 : Fin 1) at h300
  change E 3 (1 : Fin 2) (0 : Fin 2) * 0 + E 3 (1 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 4 (0 : Fin 1) (0 : Fin 1) at h310
  change E 6 (0 : Fin 1) (0 : Fin 1) * 0 =
    0 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h500
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    0 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h501
  simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at h100 h101 h200 h201 h210 h211 h300 h310 h500 h501
  refine ⟨E 2 ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  intro v
  apply Matrix.ext
  intro i j
  simp only [scalarEntry]
  fin_cases v <;> fin_cases i <;> fin_cases j
  all_goals simp
  · linear_combination h100 - h500
  · linear_combination h201 + h300
  · linear_combination -h500
  · linear_combination h100 - h101 - h201 - h300 - h500
  · linear_combination -h200
  · linear_combination h300
  · linear_combination -h210 - h500
  · linear_combination h100 - h101 - h201 - h211 - h300 - h500
  · linear_combination h100 - h101 - h201 - h211 - h300 - h310 - h500
  · linear_combination h100 - h101 - h201 - h300 - h500 + h501

private theorem block2 (e : Fin 6) (i : Fin (d2 (tgt e)))
    (j : Fin (d2 (src e))) (hi : b2 (tgt e) ≤ i.val)
    (hj : j.val < b2 (src e)) : R2 e i j = 0 := by
  fin_cases e <;> fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert hi hj; decide)

private abbrev d3 : Fin 7 → ℕ := ![0, 0, 1, 1, 0, 0, 0]
private abbrev b3 : Fin 7 → ℕ := ![0, 0, 1, 0, 0, 0, 0]
private def R3 : Arrows ℂ src tgt d3 := fun e => Matrix.of fun i j =>
  match e.val, i.val, j.val with
  | 2, 0, 0 => 1
  | _, _, _ => 0

private theorem indecomp3 : indecomposable R3 := by
  apply ofScalarEndomorphisms 2 ⟨0, by decide⟩
  intro E he
  have h200 := commuteEntry (a := 1) (b := 1) (he 2) 0 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h200
  change E 2 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 3 (0 : Fin 1) (0 : Fin 1) at h200
  simp only [mul_one, one_mul] at h200
  refine ⟨E 2 ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  intro v
  apply Matrix.ext
  intro i j
  simp only [scalarEntry]
  fin_cases v <;> fin_cases i <;> fin_cases j
  all_goals simp
  · linear_combination -h200

private theorem block3 (e : Fin 6) (i : Fin (d3 (tgt e)))
    (j : Fin (d3 (src e))) (hi : b3 (tgt e) ≤ i.val)
    (hj : j.val < b3 (src e)) : R3 e i j = 0 := by
  fin_cases e <;> fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert hi hj; decide)

private abbrev d4 : Fin 7 → ℕ := ![0, 1, 2, 1, 0, 0, 1]
private abbrev b4 : Fin 7 → ℕ := ![0, 1, 1, 0, 0, 0, 0]
private def R4 : Arrows ℂ src tgt d4 := fun e => Matrix.of fun i j =>
  match e.val, i.val, j.val with
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 2, 1, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem indecomp4 : indecomposable R4 := by
  apply ofScalarEndomorphisms 2 ⟨0, by decide⟩
  intro E he
  have h100 := commuteEntry (a := 2) (b := 1) (he 1) 0 0
  have h101 := commuteEntry (a := 2) (b := 1) (he 1) 0 1
  have h200 := commuteEntry (a := 1) (b := 2) (he 2) 0 0
  have h210 := commuteEntry (a := 1) (b := 2) (he 2) 1 0
  have h500 := commuteEntry (a := 2) (b := 1) (he 5) 0 0
  have h501 := commuteEntry (a := 2) (b := 1) (he 5) 0 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h100 h101 h200 h210 h500 h501
  change E 1 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h100
  change E 1 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h101
  change E 2 (0 : Fin 2) (0 : Fin 2) * 0 + E 2 (0 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 3 (0 : Fin 1) (0 : Fin 1) at h200
  change E 2 (1 : Fin 2) (0 : Fin 2) * 0 + E 2 (1 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 3 (0 : Fin 1) (0 : Fin 1) at h210
  change E 6 (0 : Fin 1) (0 : Fin 1) * 0 =
    0 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h500
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    0 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h501
  simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add] at h100 h101 h200 h210 h500 h501
  refine ⟨E 2 ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  intro v
  apply Matrix.ext
  intro i j
  simp only [scalarEntry]
  fin_cases v <;> fin_cases i <;> fin_cases j
  all_goals simp
  · linear_combination h100 - h500
  · linear_combination h200
  · linear_combination -h500
  · linear_combination h100 - h101 - h200 - h500
  · linear_combination h100 - h101 - h200 - h210 - h500
  · linear_combination h100 - h101 - h200 - h500 + h501

private theorem block4 (e : Fin 6) (i : Fin (d4 (tgt e)))
    (j : Fin (d4 (src e))) (hi : b4 (tgt e) ≤ i.val)
    (hj : j.val < b4 (src e)) : R4 e i j = 0 := by
  fin_cases e <;> fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert hi hj; decide)

private abbrev d5 : Fin 7 → ℕ := ![1, 2, 2, 1, 1, 1, 1]
private abbrev b5 : Fin 7 → ℕ := ![1, 1, 1, 1, 1, 1, 1]
private def R5 : Arrows ℂ src tgt d5 := fun e => Matrix.of fun i j =>
  match e.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 1, 0, 0 => 1
  | 1, 1, 1 => 1
  | 2, 0, 0 => 1
  | 3, 0, 0 => 1
  | 4, 0, 0 => 1
  | 5, 0, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem indecomp5 : indecomposable R5 := by
  apply ofScalarEndomorphisms 2 ⟨0, by decide⟩
  intro E he
  have h000 := commuteEntry (a := 2) (b := 1) (he 0) 0 0
  have h001 := commuteEntry (a := 2) (b := 1) (he 0) 0 1
  have h100 := commuteEntry (a := 2) (b := 2) (he 1) 0 0
  have h101 := commuteEntry (a := 2) (b := 2) (he 1) 0 1
  have h110 := commuteEntry (a := 2) (b := 2) (he 1) 1 0
  have h111 := commuteEntry (a := 2) (b := 2) (he 1) 1 1
  have h200 := commuteEntry (a := 1) (b := 2) (he 2) 0 0
  have h210 := commuteEntry (a := 1) (b := 2) (he 2) 1 0
  have h300 := commuteEntry (a := 1) (b := 1) (he 3) 0 0
  have h400 := commuteEntry (a := 1) (b := 1) (he 4) 0 0
  have h500 := commuteEntry (a := 2) (b := 1) (he 5) 0 0
  have h501 := commuteEntry (a := 2) (b := 1) (he 5) 0 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h000 h001 h100 h101 h110 h111 h200 h210 h300 h400 h500 h501
  change E 0 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 1 (0 : Fin 2) (0 : Fin 2) + 0 * E 1 (1 : Fin 2) (0 : Fin 2) at h000
  change E 0 (0 : Fin 1) (0 : Fin 1) * 0 =
    1 * E 1 (0 : Fin 2) (1 : Fin 2) + 0 * E 1 (1 : Fin 2) (1 : Fin 2) at h001
  change E 1 (0 : Fin 2) (0 : Fin 2) * 1 + E 1 (0 : Fin 2) (1 : Fin 2) * 0 =
    1 * E 2 (0 : Fin 2) (0 : Fin 2) + 0 * E 2 (1 : Fin 2) (0 : Fin 2) at h100
  change E 1 (0 : Fin 2) (0 : Fin 2) * 0 + E 1 (0 : Fin 2) (1 : Fin 2) * 1 =
    1 * E 2 (0 : Fin 2) (1 : Fin 2) + 0 * E 2 (1 : Fin 2) (1 : Fin 2) at h101
  change E 1 (1 : Fin 2) (0 : Fin 2) * 1 + E 1 (1 : Fin 2) (1 : Fin 2) * 0 =
    0 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h110
  change E 1 (1 : Fin 2) (0 : Fin 2) * 0 + E 1 (1 : Fin 2) (1 : Fin 2) * 1 =
    0 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h111
  change E 2 (0 : Fin 2) (0 : Fin 2) * 1 + E 2 (0 : Fin 2) (1 : Fin 2) * 0 =
    1 * E 3 (0 : Fin 1) (0 : Fin 1) at h200
  change E 2 (1 : Fin 2) (0 : Fin 2) * 1 + E 2 (1 : Fin 2) (1 : Fin 2) * 0 =
    0 * E 3 (0 : Fin 1) (0 : Fin 1) at h210
  change E 3 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 4 (0 : Fin 1) (0 : Fin 1) at h300
  change E 4 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 5 (0 : Fin 1) (0 : Fin 1) at h400
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (0 : Fin 2) + 1 * E 2 (1 : Fin 2) (0 : Fin 2) at h500
  change E 6 (0 : Fin 1) (0 : Fin 1) * 1 =
    1 * E 2 (0 : Fin 2) (1 : Fin 2) + 1 * E 2 (1 : Fin 2) (1 : Fin 2) at h501
  simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at h000 h001 h100 h101 h110 h111 h200 h210 h300 h400 h500 h501
  refine ⟨E 2 ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  intro v
  apply Matrix.ext
  intro i j
  simp only [scalarEntry]
  fin_cases v <;> fin_cases i <;> fin_cases j
  all_goals simp
  · linear_combination h000 + h100
  · linear_combination h100
  · linear_combination -h001
  · linear_combination h110 + h210
  · linear_combination h001 + h101 + h111 + h210 + h500 - h501
  · linear_combination -h001 - h101
  · linear_combination h210
  · linear_combination h001 + h101 + h210 + h500 - h501
  · linear_combination -h200
  · linear_combination -h200 - h300
  · linear_combination -h200 - h300 - h400
  · linear_combination h210 + h500

private theorem block5 (e : Fin 6) (i : Fin (d5 (tgt e)))
    (j : Fin (d5 (src e))) (hi : b5 (tgt e) ≤ i.val)
    (hj : j.val < b5 (src e)) : R5 e i j = 0 := by
  fin_cases e <;> fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; revert hi hj; decide)

private theorem noWeights : ¬ (type_of% @OMA.S_arxiv_1905_11841.main) := by
  intro h
  obtain ⟨w, hw⟩ := h ℂ 6 src tgt dynkinE7
  have hs1 := (hw d1 R1 (by decide)).2 indecomp1
  have h1 := slopeOfBlock hs1 b1 (by decide) (by decide) (by decide) block1
  have hs2 := (hw d2 R2 (by decide)).2 indecomp2
  have h2 := slopeOfBlock hs2 b2 (by decide) (by decide) (by decide) block2
  have hs3 := (hw d3 R3 (by decide)).2 indecomp3
  have h3 := slopeOfBlock hs3 b3 (by decide) (by decide) (by decide) block3
  have hs4 := (hw d4 R4 (by decide)).2 indecomp4
  have h4 := slopeOfBlock hs4 b4 (by decide) (by decide) (by decide) block4
  have hs5 := (hw d5 R5 (by decide)).2 indecomp5
  have h5 := slopeOfBlock hs5 b5 (by decide) (by decide) (by decide) block5
  norm_num [Fin.sum_univ_succ, d1, d2, d3, d4, d5, b1, b2, b3, b4, b5] at h1 h2 h3 h4 h5
  -- The five slope differences sum to zero with coefficients 1, 2, 4, 2, 2.
  linarith only [h1, h2, h3, h4, h5]

end OMA.ArXiv190511841

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_11841.main) := by
  exact OMA.ArXiv190511841.noWeights
