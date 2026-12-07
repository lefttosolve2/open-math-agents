import OMAStatements.S_arxiv_2007_15160
import Mathlib

namespace P200715160
open OMA.S_arxiv_2007_15160 Asymptotics Filter

theorem count_eq (a σ : ℝ) (ha : 0 < a) :
    countFamily a σ = ((⌈σ / a⌉₊ - 1 : ℕ) : ℝ) := by
  unfold countFamily
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ↑(Finset.Ioo 0 ⌈σ / a⌉₊) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_Ioo, Set.mem_Ioo]
    rw [Nat.lt_ceil, lt_div_iff₀ ha]
  rw [hset, Set.ncard_coe_finset, Nat.card_Ioo]
  simp

theorem count_bound (a : ℝ) (ha : 0 < a) :
    (fun σ : ℝ => countFamily a σ - σ / a) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  rw [count_eq a σ ha]
  have ht : 0 < σ / a := div_pos hσ ha
  have hc : 0 < ⌈σ / a⌉₊ := Nat.ceil_pos.2 ht
  have h1 := Nat.le_ceil (σ / a)
  have h2 := Nat.ceil_lt_add_one ht.le
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_one, norm_one, one_mul, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

theorem sine_pos (q m : ℕ) (hm : m ∈ Finset.range (q / 2)) : 0 < cornerSine q m := by
  rw [Finset.mem_range] at hm
  unfold cornerSine
  have h1 : ((2 * m + 1 : ℕ) : ℝ) < 2 * q := by exact_mod_cast (by omega : 2 * m + 1 < 2 * q)
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  push_cast at h1
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · calc (2 * (m : ℝ) + 1) * (Real.pi / (2 * q)) = Real.pi * ((2 * m + 1) / (2 * q)) := by ring
      _ < Real.pi * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 h1) Real.pi_pos
      _ = Real.pi := mul_one _

end P200715160

open OMA.S_arxiv_2007_15160 Asymptotics Filter P200715160 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  have key : ∀ σ : ℝ, edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)) =
      (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
        (∑ m ∈ Finset.range (q / 2),
          (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M))) +
        ∑ m ∈ Finset.range (r / 2),
          (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M)) := by
    intro σ
    have e1 : ∀ c : ℝ, σ / (c / M) = M * σ / c := fun c => by
      rw [div_div_eq_mul_div, mul_comm]
    simp only [edgeCount, Finset.sum_sub_distrib, e1]
    ring
  rw [show (fun σ : ℝ => edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m))) = _ from funext key]
  have hq2 : (fun σ : ℝ => ∑ m ∈ Finset.range (q / 2),
      (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have h := IsBigO.sum (fun m (hm : m ∈ Finset.range (q / 2)) =>
      count_bound (Real.pi * cornerSine q m / M)
        (div_pos (mul_pos Real.pi_pos (sine_pos q m hm)) hM))
    exact h.congr_left (fun σ => Finset.sum_apply σ _ _)
  have hr2 : (fun σ : ℝ => ∑ m ∈ Finset.range (r / 2),
      (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M)))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have h := IsBigO.sum (fun m (hm : m ∈ Finset.range (r / 2)) =>
      count_bound (Real.pi * cornerSine r m / M)
        (div_pos (mul_pos Real.pi_pos (sine_pos r m hm)) hM))
    exact h.congr_left (fun σ => Finset.sum_apply σ _ _)
  exact (((count_bound _ (div_pos Real.pi_pos hM)).const_mul_left _).add hq2).add hr2
