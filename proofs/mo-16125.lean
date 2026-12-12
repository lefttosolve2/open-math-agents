import OMAStatements.S_mo_16125
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_16125 MeasureTheory Set
namespace Scales
variable {n : ℕ}

lemma finite (h x : ℝ) : Integrable (box h x) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

lemma two (h x y : ℝ) : (fun t => box h x t * box h y t) =
    (Icc (max x y) (min (x+h) (y+h))).indicator (fun _ => (1:ℝ)) := by
  rw [← Icc_inter_Icc]
  ext t
  by_cases a : t ∈ Icc x (x+h) <;> by_cases b : t ∈ Icc y (y+h) <;>
    simp [box,indicator,a,b]

lemma finite2 (h x y : ℝ) : Integrable (fun t => box h x t * box h y t) := by
  rw [two]
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

lemma pair (h x y : ℝ) :
    (∫ t, box h x t * box h y t) = max (h - |x-y|) 0 := by
  rw [two,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul,mul_one]
  congr 1
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma mass (hn : 0 < n) (x : Fin n → ℝ) (h : ℝ) (hh : 0 < h) :
    (∫ t, density x h t) = 1 := by
  unfold density
  rw [integral_div,integral_finsetSum _ (fun i _ => finite h (x i))]
  have one (i) : (∫ t, box h (x i) t) = h := by
    rw [box,integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,smul_eq_mul]
    simp [hh.le]
  simp_rw [one]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_self (by positivity)]

lemma sqr (x : Fin n → ℝ) (h : ℝ) :
    (∫ t, density x h t ^ 2) = overlap x h / (n*h)^2 := by
  have e (t : ℝ) : density x h t ^ 2 =
      (∑ i, ∑ j, box h (x i) t * box h (x j) t) / (n*h)^2 := by
    rw [density, div_pow,sq (∑ i, box h (x i) t),Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [e]
  rw [integral_div,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => finite2 h (x i) (x j)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => finite2 h (x i) (x j))]
  simp_rw [pair]


lemma bounds (x : Fin n → ℝ) (h : ℝ) (hh : 0 < h) :
    (n:ℝ)*h ≤ overlap x h ∧ overlap x h ≤ (n:ℝ)^2*h := by
  constructor
  · have d (i : Fin n) : h ≤ ∑ j, max (h - |x i - x j|) 0 := by
      have u := Finset.single_le_sum (s := Finset.univ)
        (f := fun j => max (h - |x i - x j|) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      simpa [hh.le] using u
    simpa [overlap] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => d i)
  · have d (i j : Fin n) : max (h - |x i - x j|) 0 ≤ h :=
      max_le (sub_le_self _ (abs_nonneg _)) hh.le
    have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => d i j))
    simpa [overlap,pow_two,mul_assoc] using u

lemma unlog (hn : 0 < n) (x : Fin n → ℝ) (h : ℝ) (hh : 0 < h) :
    Real.exp (-score x h) = overlap x h / ((n:ℝ)^2*h) := by
  have hl : 0 < overlap x h := (show 0 < (n:ℝ)*h by positivity).trans_le (bounds x h hh).1
  unfold score
  rw [neg_neg,Real.exp_log (by positivity)]

lemma diff (x : Fin n → ℝ) (h d : ℝ) (hd : 0 < d)
    (gap : ∀ i j, |x i - x j| ≤ h ∨ h+d ≤ |x i - x j|) :
    overlap x (h+d) - overlap x h =
      d * ∑ i, ∑ j, if |x i - x j| ≤ h then (1:ℝ) else 0 := by
  unfold overlap
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases gap i j with a|a
  · rw [if_pos a,max_eq_left (by linarith),max_eq_left (by linarith)];ring
  · rw [if_neg (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)];ring
end Scales
open Scales

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro n hn x h hh
  have nn : 0 < (n:ℝ) := by positivity
  obtain ⟨lo,hi⟩ := bounds x h hh
  have pos : 0 < overlap x h := (mul_pos nn hh).trans_le lo
  refine ⟨mass hn x h hh,?_,?_,?_,?_⟩
  · rw [unlog hn x h hh,sqr]
    field_simp
  · unfold score
    exact neg_nonneg.mpr (Real.log_nonpos (by positivity)
      ((div_le_one (by positivity)).mpr hi))
  · have u : 1 / (n:ℝ) ≤ overlap x h / ((n:ℝ)^2*h) := by
      field_simp
      exact lo
    have r := Real.log_le_log (by positivity) u
    rw [Real.log_div one_ne_zero nn.ne',Real.log_one,zero_sub] at r
    unfold score
    linarith
  · intro d hd hg
    rw [unlog hn _ _ (by positivity),unlog hn _ _ hh]
    have r := diff x h d hd hg
    field_simp
    linarith

