import OMAStatements.S_mo_227246
import Mathlib

/-! A row of three binary entries has an equal pair. Choose many rows
witnessing the same pair, and append the same later columns to both choices.
For user76479's MathOverflow question 227246. -/
open OMA.S_mo_227246
namespace Submatrix227246

private def cols {m r : ℕ} (hm : r + 3 ≤ m) (b : Fin 3) : Fin r ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun j : Fin r => (⟨if j.val = 0 then b.val else j.val+2, by
      have := j.isLt; have := b.isLt; split <;> omega⟩ : Fin m)) (by
      intro j k hjk
      have hjk' : j.val < k.val := hjk
      change (if j.val = 0 then b.val else j.val+2) < (if k.val = 0 then b.val else k.val+2)
      have := b.isLt
      split <;> split <;> omega)

private theorem cols_val {m r : ℕ} (hm : r + 3 ≤ m) (b : Fin 3) (j : Fin r) :
    (cols hm b j).val = (if j.val = 0 then b.val else j.val + 2) := rfl

private theorem sizeBound (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (hb : Binary A) (hD : DistinctFrom A r) : m ≤ 3*r+3 := by
  classical
  by_contra! hm
  let inc : Fin 3 → Fin m := fun j => ⟨j.val, by have := j.isLt; omega⟩
  let pairL : Fin 3 → Fin 3 := ![0,0,1]
  let pairR : Fin 3 → Fin 3 := ![1,2,2]
  let pick (i : Fin m) : Fin 3 := if A i (inc 0) = A i (inc 1) then 0
    else if A i (inc 0) = A i (inc 2) then 1 else 2
  have rel (i : Fin m) : A i (inc (pairL (pick i))) = A i (inc (pairR (pick i))) := by
    by_cases h : A i (inc 0) = A i (inc 1)
    · simpa [pick, h, pairL, pairR] using h
    by_cases h' : A i (inc 0) = A i (inc 2)
    · have hpick : pick i = 1 := by simp only [pick, if_neg h, if_pos h']
      rw [hpick]; exact h'
    simp [pick, h, h', pairL, pairR]
    rcases hb i (inc 0) with hz | hz <;> rcases hb i (inc 1) with hx | hx <;>
      rcases hb i (inc 2) with hy | hy <;> grind
  obtain ⟨t, ht⟩ := Fintype.exists_le_card_fiber_of_mul_le_card pick (n := r) (by simp; omega)
  let rows := (Finset.univ.filter (fun x => pick x = t)).orderEmbOfCardLe ht
  have hrow (x : Fin r) : pick (rows x) = t :=
    (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ht x)).2
  have hsize : r + 3 ≤ m := by omega
  have hs : A.submatrix rows (cols hsize (pairL t)) = A.submatrix rows (cols hsize (pairR t)) := by
    ext i j
    by_cases h : j.val = 0
    · have hh := rel (rows i)
      rw [hrow i] at hh
      have hc (b : Fin 3) : cols hsize b j = inc b := Fin.ext (by simp [cols_val,h,inc])
      simpa only [Matrix.submatrix_apply, hc] using hh
    · have hc : cols hsize (pairL t) j = cols hsize (pairR t) j := Fin.ext (by simp [cols_val,h])
      simp only [Matrix.submatrix_apply, hc]
  have he := (hD r le_rfl rows _ rows _ hs).2
  have hv := congrArg (fun e : Fin r ↪o Fin m => (e ⟨0,hr⟩).val) he
  have hd : (pairL t).val = (pairR t).val := by simpa [cols_val] using hv
  fin_cases t <;> simp [pairL,pairR] at hd

open Filter


theorem eventually3ceil (γ : ℝ) (hγ : 0 < γ) (h1 : γ < 1) :
    ∀ᶠ n : ℕ in atTop, 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 < n := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h1)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (10 : ℝ), eventually_ge_atTop (1 : ℕ)]
    with n hn hn1
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp := Real.one_le_rpow hx hγ.le
  have hmul : (10 : ℝ) * (n : ℝ) ^ γ ≤ n := by
    calc
      (10 : ℝ) * (n : ℝ) ^ γ ≤ (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (n : ℝ) ^ ((1 - γ) + γ) := (Real.rpow_add (by linarith) _ _).symm
      _ = n := by rw [sub_add_cancel, Real.rpow_one]
  have hc : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hr : (3 : ℝ) * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) + 3 < n := by linarith
  exact_mod_cast hr



end Submatrix227246

open Filter Submatrix227246

theorem OMA.solution : type_of% @OMA.S_mo_227246.main := by
  refine ⟨sizeBound, ?_⟩
  intro γ hγ h1
  filter_upwards [eventually3ceil γ hγ h1, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rintro ⟨m, A, hrank, hb, hd⟩
  have hnm : n ≤ m := by simpa [hrank] using A.rank_le_card_width
  have hpos : 0 < ⌈(n : ℝ)^γ⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _)
  have hh := sizeBound m _ A hpos hb hd
  omega
