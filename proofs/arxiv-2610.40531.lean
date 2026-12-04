import OMAStatements.S_arxiv_2610_40531
import Mathlib

open Finset Matrix
open OMA.S_arxiv_2610_40531

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531.main := by
  classical
  intro n K hn A D z
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let S (i : Fin n) := (Finset.univ : Finset (Fin n)).erase i
  let r (i : Fin n) : ℝ := D i - ∑ j ∈ S i, A i j
  let e (i : Fin n) : ℝ := r i / ((n : ℝ) - 1)
  have hc (i j : Fin n) : corr A D i j = if i = j then 0 else A i j + e i := rfl
  have hc_off {i j : Fin n} (h : j ∈ S i) : corr A D i j = A i j + e i := by
    rw [hc, if_neg (mem_erase.mp h).1.symm]
  have hc_diag (i : Fin n) : corr A D i i = 0 := by simp [hc]
  have hsum (i : Fin n) (v : Fin n → ℝ) :
      ∑ j, v j = ∑ j ∈ S i, v j + v i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hcount (i : Fin n) : ((S i).card : ℝ) = (n : ℝ) - 1 := by
    simp only [S, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hrows (i : Fin n) : ∑ j, corr A D i j = D i := by
    rw [hsum i, hc_diag, add_zero]
    simp_rw [sum_congr rfl (fun j hj => hc_off hj)]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcount]
    dsimp [e, r]
    field_simp
    <;> ring
  have hblocks (i : Fin n) (l : Fin K) :
      blockCount (corr A D) z i l - blockCount A z i l =
        (((univ.filter (fun j => z j = l)).card : ℝ) - (if z i = l then 1 else 0)) /
          ((n : ℝ) - 1) * r i := by
    let T := univ.filter (fun j => z j = l)
    have hT : univ.filter (fun j => j ≠ i ∧ z j = l) = T.erase i := by
      ext j
      simp [T, and_comm]
    have hcard : ((T.erase i).card : ℝ) = (T.card : ℝ) - if z i = l then 1 else 0 := by
      by_cases hz : z i = l
      · have hi : i ∈ T := by simp [T, hz]
        have hpos : 1 ≤ T.card := card_pos.mpr ⟨i,hi⟩
        rw [card_erase_of_mem hi, Nat.cast_sub hpos]
        simp [hz]
      · have hi : i ∉ T := by simp [T, hz]
        simp [erase_eq_of_notMem hi, hz]
    unfold blockCount
    rw [hT]
    have hp : ∑ j ∈ T.erase i, corr A D i j =
        ∑ j ∈ T.erase i, (A i j + e i) :=
      sum_congr rfl (fun j hj => hc_off (mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩))
    rw [hp, sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
    change _ = ((T.card : ℝ) - (if z i = l then 1 else 0)) / ((n : ℝ)-1) * r i
    dsimp [e]
    ring
  refine ⟨hc_diag, hrows, hblocks, ?_, ?_, ?_⟩
  · intro i
    have hfilter (j : Fin n) : ∑ l : Fin K,
        (if j ≠ i ∧ z j = l then corr A D i j else 0) = corr A D i j := by
      by_cases hj : j = i
      · subst j
        simp [hc_diag]
      · simp [hj, Finset.sum_ite_eq']
    simp only [blockCount, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [hfilter]
    exact hrows i
  · intro w i
    let a := (∑ j ∈ S i, w j) / ((n : ℝ) - 1)
    change (corr A D).mulVec w i =
      A.mulVec (fun j => w j - a) i + D i*a - A i i * (w i-a)
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum i (fun j => corr A D i j * w j), hsum i (fun j => A i j * (w j-a)),
      hc_diag, zero_mul, add_zero]
    have he : ∑ j ∈ S i, corr A D i j * w j =
        ∑ j ∈ S i, (A i j + e i) * w j :=
      sum_congr rfl (fun j hj => by rw [hc_off hj])
    rw [he]
    simp_rw [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    dsimp [a, e, r]
    ring
  · intro i j
    have hs : A.mulVec (fun _ => 1) i = (∑ j ∈ S i, A i j) + A i i := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact hsum i _
    rw [hc, hs]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      field_simp
      <;> ring
    · rw [if_neg hij, if_neg hij]
      dsimp [e,r]
      field_simp
      <;> ring
