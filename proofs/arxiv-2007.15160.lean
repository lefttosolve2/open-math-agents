import OMAStatements.S_arxiv_2007_15160
import Mathlib

open OMA.S_arxiv_2007_15160 Filter Asymptotics

lemma OMA.aux2007_count {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : 0 < σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = ↑(Finset.Ioo 0 ⌈σ / a⌉₊) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_Ioo, Set.mem_Ioo]
    rw [Nat.lt_ceil, lt_div_iff₀ ha]
  unfold countFamily
  rw [hset, Set.ncard_coe_finset, Nat.card_Ioo]
  have hx : 0 < σ / a := div_pos hσ ha
  have h1 : 1 ≤ ⌈σ / a⌉₊ := Nat.ceil_pos.mpr hx
  have h2 := Nat.le_ceil (σ / a)
  have h3 := Nat.ceil_lt_add_one hx.le
  have h4 : ((⌈σ / a⌉₊ - 0 - 1 : ℕ) : ℝ) = (⌈σ / a⌉₊ : ℝ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub h1, Nat.cast_one]
  rw [h4, abs_le]
  constructor <;> linarith

lemma OMA.aux2007_sine {q m : ℕ} (hm : m < q / 2) : 0 < cornerSine q m := by
  have hq : 2 * m + 1 ≤ q := by omega
  have hq' : (2 * (m : ℝ) + 1) ≤ q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hqpos : (0 : ℝ) < q := by linarith
  unfold cornerSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have h1 : (2 * (m : ℝ) + 1) * (Real.pi / (2 * q)) ≤ q * (Real.pi / (2 * q)) :=
      mul_le_mul_of_nonneg_right hq' (by positivity)
    have h2 : (q : ℝ) * (Real.pi / (2 * q)) = Real.pi / 2 := by field_simp
    linarith [Real.pi_pos]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  have hA : ∀ a : ℝ, 0 < a →
      (fun σ : ℝ => countFamily a σ - σ / a) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    intro a ha
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [Real.norm_eq_abs, norm_one, mul_one]
    exact OMA.aux2007_count ha hσ
  have hfun : (fun σ : ℝ => edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)))
      = fun σ : ℝ => (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
        (∑ m ∈ Finset.range (q / 2), (countFamily (Real.pi * cornerSine q m / M) σ
          - σ / (Real.pi * cornerSine q m / M))) +
        ∑ m ∈ Finset.range (r / 2), (countFamily (Real.pi * cornerSine r m / M) σ
          - σ / (Real.pi * cornerSine r m / M)) := by
    funext σ
    unfold edgeCount
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have e1 : ∀ s : ℝ, σ / (Real.pi * s / M) = M * σ / (Real.pi * s) := by
      intro s; rw [div_div_eq_mul_div, mul_comm]
    have e0 : σ / (Real.pi / M) = M * σ / Real.pi := by rw [div_div_eq_mul_div, mul_comm]
    simp only [e1, e0]
    ring
  rw [hfun]
  have h0 : 0 < Real.pi / M := div_pos Real.pi_pos hM
  have h1 : ∀ (q : ℕ), ∀ m ∈ Finset.range (q / 2), 0 < Real.pi * cornerSine q m / M := by
    intro q m hm
    exact div_pos (mul_pos Real.pi_pos (OMA.aux2007_sine (Finset.mem_range.mp hm))) hM
  have hs : ∀ q : ℕ, (fun σ : ℝ => ∑ m ∈ Finset.range (q / 2),
      (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)))
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    intro q
    have e : (fun σ : ℝ => ∑ m ∈ Finset.range (q / 2),
        (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)))
        = ∑ m ∈ Finset.range (q / 2), fun σ : ℝ =>
          (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)) := by
      funext σ
      rw [Finset.sum_apply]
    rw [e]
    exact IsBigO.sum (fun m hm => hA _ (h1 q m hm))
  exact (((hA _ h0).const_mul_left _).add (hs q)).add (hs r)
