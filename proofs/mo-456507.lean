import OMAStatements.S_mo_456507
import Mathlib

open PowerSeries Finset OMA.S_mo_456507

namespace OMA.Am50

def mulL (n : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (n+1)).map fun i => ∑ j ∈ range (i+1), a.getD j 0 * b.getD (i-j) 0

noncomputable def trunc (n : ℕ) (f : PowerSeries ℤ) : List ℤ :=
  (List.range (n+1)).map fun i => coeff i f

lemma trunc_getD (n : ℕ) (f : PowerSeries ℤ) {j : ℕ} (hj : j ≤ n) :
    (trunc n f).getD j 0 = coeff j f := by
  simp [trunc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    Nat.lt_succ_of_le hj]

lemma trunc_mul (n : ℕ) (f g : PowerSeries ℤ) :
    trunc n (f * g) = mulL n (trunc n f) (trunc n g) := by
  unfold trunc mulL
  apply List.map_congr_left
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : j ≤ n := le_trans hj' hi'
  have h2 : i - j ≤ n := le_trans (Nat.sub_le _ _) hi'
  have := trunc_getD n f h1
  have := trunc_getD n g h2
  simp_all [trunc]

def lin (n k : ℕ) : List ℤ :=
  (List.range (n+1)).map fun i => (if i = 0 then 1 else 0) - (if i = k then 1 else 0)

lemma trunc_lin (n k : ℕ) : trunc n (1 - X ^ k : PowerSeries ℤ) = lin n k := by
  unfold trunc lin
  apply List.map_congr_left
  intro i _
  simp [coeff_one, coeff_X_pow]

def onel (n : ℕ) : List ℤ := (List.range (n+1)).map fun i => if i = 0 then 1 else 0
def xl (n : ℕ) : List ℤ := (List.range (n+1)).map fun i => if i = 1 then 1 else 0

lemma trunc_one (n : ℕ) : trunc n (1 : PowerSeries ℤ) = onel n := by
  unfold trunc onel
  apply List.map_congr_left
  intro i _
  simp [coeff_one]

lemma trunc_X (n : ℕ) : trunc n (X : PowerSeries ℤ) = xl n := by
  unfold trunc xl
  apply List.map_congr_left
  intro i _
  simp [coeff_X]

lemma trunc_fac (n k : ℕ) :
    trunc n ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2 : PowerSeries ℤ) =
      mulL n (mulL n (lin n k) (lin n k)) (mulL n (lin n (11*k)) (lin n (11*k))) := by
  rw [trunc_mul, pow_two, pow_two, trunc_mul, trunc_mul, trunc_lin, trunc_lin]

def prodL (n m : ℕ) : List ℤ :=
  (List.range m).foldl (fun acc k =>
    mulL n acc (mulL n (mulL n (lin n (k+1)) (lin n (k+1)))
      (mulL n (lin n (11*(k+1))) (lin n (11*(k+1)))))) (onel n)

lemma trunc_prod (n m : ℕ) :
    trunc n (∏ k ∈ range m, ((1 - X ^ (k+1)) ^ 2 * (1 - X ^ (11 * (k+1))) ^ 2 : PowerSeries ℤ))
      = prodL n m := by
  induction m with
  | zero => simp [prodL, trunc_one]
  | succ m ih =>
    rw [Finset.prod_range_succ, trunc_mul, ih, trunc_fac]
    unfold prodL
    rw [List.range_succ, List.foldl_append]
    simp

def NL (p : ℕ) : ℤ :=
  (mulL p (xl p) (prodL p p)).getD p 0

lemma N_eq (p : ℕ) : N p = NL p := by
  have h1 : (∏ k ∈ Icc 1 p, ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2 : PowerSeries ℤ)) =
      ∏ k ∈ range p, ((1 - X ^ (k+1)) ^ 2 * (1 - X ^ (11 * (k+1))) ^ 2 : PowerSeries ℤ) := by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (fun k => ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2 : PowerSeries ℤ))]
    rfl
  unfold N NL
  rw [h1, ← trunc_getD p _ le_rfl, trunc_mul, trunc_prod, trunc_X]

end OMA.Am50

lemma v3 : OMA.Am50.NL 3 = -1 := by unfold OMA.Am50.NL; decide +kernel
lemma m3 : M 3 = 4 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v5 : OMA.Am50.NL 5 = 1 := by unfold OMA.Am50.NL; decide +kernel
lemma m5 : M 5 = 4 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v7 : OMA.Am50.NL 7 = -2 := by unfold OMA.Am50.NL; decide +kernel
lemma m7 : M 7 = 9 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v11 : OMA.Am50.NL 11 = 1 := by unfold OMA.Am50.NL; decide +kernel
lemma m11 : M 11 = 10 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v13 : OMA.Am50.NL 13 = 4 := by unfold OMA.Am50.NL; decide +kernel
lemma m13 : M 13 = 9 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v17 : OMA.Am50.NL 17 = -2 := by unfold OMA.Am50.NL; decide +kernel
lemma m17 : M 17 = 19 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v19 : OMA.Am50.NL 19 = 0 := by unfold OMA.Am50.NL; decide +kernel
lemma m19 : M 19 = 19 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v23 : OMA.Am50.NL 23 = -1 := by unfold OMA.Am50.NL; decide +kernel
lemma m23 : M 23 = 24 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v29 : OMA.Am50.NL 29 = 0 := by unfold OMA.Am50.NL; decide +kernel
lemma m29 : M 29 = 29 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel
lemma v31 : OMA.Am50.NL 31 = 7 := by unfold OMA.Am50.NL; decide +kernel
lemma m31 : M 31 = 24 := by
  unfold M; rw [Nat.card_eq_fintype_card]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_456507.main := by
  intro p hp h2 hle
  rw [OMA.Am50.N_eq]
  interval_cases p <;> first | (norm_num at hp; done) | (exact absurd rfl h2) | skip
  · rw [m3, v3]; norm_num
  · rw [m5, v5]; norm_num
  · rw [m7, v7]; norm_num
  · rw [m11, v11]; norm_num
  · rw [m13, v13]; norm_num
  · rw [m17, v17]; norm_num
  · rw [m19, v19]; norm_num
  · rw [m23, v23]; norm_num
  · rw [m29, v29]; norm_num
  · rw [m31, v31]; norm_num
