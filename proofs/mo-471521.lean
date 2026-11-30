import OMAStatements.S_mo_471521
import Mathlib

open OMA.S_mo_471521

namespace OMA.P_mo_471521

def N : ℕ := 49

def tl (f : ℕ → ℚ) : List ℚ := (List.range N).map f

def mulL (x y : List ℚ) : List ℚ :=
  (List.range N).map (fun n => ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0)

def Rep (x : List ℚ) (f : PowerSeries ℚ) : Prop := ∀ i < N, x.getD i 0 = PowerSeries.coeff i f

theorem getD_map_range (h : ℕ → ℚ) (n : ℕ) (hn : n < N) :
    ((List.range N).map h).getD n 0 = h n := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hn]

theorem rep_tl (f : ℕ → ℚ) : Rep (tl f) (PowerSeries.mk f) := by
  intro i hi
  rw [tl, getD_map_range _ _ hi, PowerSeries.coeff_mk]

theorem rep_mul (x y : List ℚ) (f g : PowerSeries ℚ) (hx : Rep x f) (hy : Rep y g) :
    Rep (mulL x y) (f * g) := by
  intro n hn
  rw [mulL, getD_map_range _ _ hn, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hx i (by omega), hy (n - i) (by omega)]

def pw24 (x : List ℚ) : List ℚ :=
  let x2 := mulL x x
  let x4 := mulL x2 x2
  let x8 := mulL x4 x4
  mulL (mulL x8 x8) x8

theorem rep_pw24 (x : List ℚ) (f : PowerSeries ℚ) (hx : Rep x f) : Rep (pw24 x) (f ^ 24) := by
  have e : f ^ 24 = ((f * f * (f * f)) * (f * f * (f * f)) * ((f * f * (f * f)) * (f * f * (f * f))))
      * ((f * f * (f * f)) * (f * f * (f * f))) := by ring
  rw [e]
  unfold pw24
  exact rep_mul _ _ _ _ (rep_mul _ _ _ _ (rep_mul _ _ _ _ (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx)
    (rep_mul _ _ _ _ hx hx)) (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx) (rep_mul _ _ _ _ hx hx)))
    (rep_mul _ _ _ _ (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx) (rep_mul _ _ _ _ hx hx))
      (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx) (rep_mul _ _ _ _ hx hx))))
    (rep_mul _ _ _ _ (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx) (rep_mul _ _ _ _ hx hx))
      (rep_mul _ _ _ _ (rep_mul _ _ _ _ hx hx) (rep_mul _ _ _ _ hx hx)))

def XA : List ℚ := pw24 (tl (hypCoeff (1 / 12) (5 / 12)))
def XB : List ℚ := pw24 (tl (hypCoeff (1 / 12) (7 / 12)))

def D : List ℚ := (List.range N).map (fun n => XA.getD n 0 - XB.getD n 0)

theorem key : ∀ p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    (D.getD (p - 1) 0).num % (p : ℤ) = 0 := by
  decide +kernel

end OMA.P_mo_471521

open OMA.P_mo_471521 in
theorem OMA.solution : type_of% @OMA.S_mo_471521.main := by
  intro p hp h5 h50
  have hlt : p - 1 < N := by unfold N; omega
  have hA := rep_pw24 _ _ (rep_tl (hypCoeff (1 / 12) (5 / 12))) (p - 1) hlt
  have hB := rep_pw24 _ _ (rep_tl (hypCoeff (1 / 12) (7 / 12))) (p - 1) hlt
  have hD : D.getD (p - 1) 0 = XA.getD (p - 1) 0 - XB.getD (p - 1) 0 := by
    unfold D; rw [getD_map_range _ _ hlt]
  rw [map_sub, F, F, ← hA, ← hB]
  apply Int.dvd_of_emod_eq_zero
  change (XA.getD (p - 1) 0 - XB.getD (p - 1) 0).num % (p : ℤ) = 0
  rw [← hD]
  interval_cases p <;> first
    | (exfalso; revert hp; decide)
    | (apply key; simp)
