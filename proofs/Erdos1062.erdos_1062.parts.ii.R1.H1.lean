import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1
import Mathlib

open Filter
open scoped Topology

lemma erdos1062_f_mono : Monotone Erdos1062.f := by
  classical
  intro m n hmn
  unfold Erdos1062.f
  apply Nat.findGreatest_mono
  · intro k hk
    obtain ⟨A, hA, hF, hcard⟩ := hk
    exact ⟨A, hA.trans (Set.Icc_subset_Icc_right hmn), hF, hcard⟩
  · exact hmn

lemma erdos1062_low_bound (a : ℕ → ℝ) (ha0 : ∀ x, 0 ≤ a x)
    (hm : ∀ x y, x ≤ y → a x ≤ a y) (k x : ℕ) (hk : 1 ≤ k)
    (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2) :
    a (k ^ 2) / (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      a x / (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by
    have h3 : 0 < x := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h3
  have h2' : (x : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2.le
  have hax : a (k ^ 2) ≤ a x := hm _ _ h1
  have e : a (k ^ 2) / (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      a (k ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    field_simp
  rw [e]
  calc a (k ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ a x / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right hax (by positivity)
    _ ≤ a x / (x : ℝ) := div_le_div_of_nonneg_left (ha0 x) hx0 h2'

lemma erdos1062_upp_bound (a : ℕ → ℝ) (ha0 : ∀ x, 0 ≤ a x)
    (hm : ∀ x y, x ≤ y → a x ≤ a y) (k x : ℕ) (hk : 1 ≤ k)
    (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2) :
    a x / (x : ℝ) ≤
      a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 *
        (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  have hx0 : (0 : ℝ) < x := by
    have h3 : 0 < x := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h3
  have h1' : (k : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast h1
  have hax : a x ≤ a ((k + 1) ^ 2) := hm _ _ h2.le
  have e : a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 *
      (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) = a ((k + 1) ^ 2) / (k : ℝ) ^ 2 := by
    field_simp
  rw [e]
  calc a x / (x : ℝ) ≤ a ((k + 1) ^ 2) / (x : ℝ) := by
        apply div_le_div_of_nonneg_right hax hx0.le
    _ ≤ a ((k + 1) ^ 2) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (le_trans (ha0 x) hax) (by positivity) h1'

lemma erdos1062_tendsto_of_sq (a : ℕ → ℝ) (ha0 : ∀ x, 0 ≤ a x)
    (hm : ∀ x y, x ≤ y → a x ≤ a y) {l : ℝ}
    (h : Tendsto (fun k : ℕ => a (k ^ 2) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 l) := by
  have hg : Tendsto (fun k : ℕ => a (k ^ 2) / (k : ℝ) ^ 2) atTop (𝓝 l) := by
    refine Tendsto.congr (fun k => ?_) h
    push_cast
    rfl
  have hg1 : Tendsto (fun k : ℕ => a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).2 hg
  have hr0 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hr1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h3 := hr0.pow 2
    rw [one_pow] at h3
    refine Tendsto.congr (fun k => ?_) h3
    push_cast
    rw [div_pow]
  have hr2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) atTop (𝓝 1) := by
    have h3 := hr1.inv₀ one_ne_zero
    rw [inv_one] at h3
    refine Tendsto.congr (fun k => ?_) h3
    rw [inv_div]
  have hsq : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b ^ 2, fun x hx => Nat.le_sqrt'.2 hx⟩
  have hlow : Tendsto (fun x : ℕ =>
      a ((Nat.sqrt x) ^ 2) / ((Nat.sqrt x : ℕ) : ℝ) ^ 2 *
        (((Nat.sqrt x : ℕ) : ℝ) ^ 2 / ((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 l) := by
    have h3 := (hg.comp hsq).mul (hr1.comp hsq)
    rw [mul_one] at h3
    exact h3
  have hupp : Tendsto (fun x : ℕ =>
      a ((Nat.sqrt x + 1) ^ 2) / ((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2 *
        (((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2 / ((Nat.sqrt x : ℕ) : ℝ) ^ 2)) atTop (𝓝 l) := by
    have h3 := (hg1.comp hsq).mul (hr2.comp hsq)
    rw [mul_one] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hk : 1 ≤ Nat.sqrt x := Nat.le_sqrt'.2 (by simpa using hx)
    exact erdos1062_low_bound a ha0 hm (Nat.sqrt x) x hk (Nat.sqrt_le' x) (Nat.lt_succ_sqrt' x)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hk : 1 ≤ Nat.sqrt x := Nat.le_sqrt'.2 (by simpa using hx)
    exact erdos1062_upp_bound a ha0 hm (Nat.sqrt x) x hk (Nat.sqrt_le' x) (Nat.lt_succ_sqrt' x)

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1.H1 := by
  rintro ⟨l, hl, hirr⟩
  refine ⟨l, ?_, hirr⟩
  exact erdos1062_tendsto_of_sq (fun n => (Erdos1062.f n : ℝ)) (fun n => Nat.cast_nonneg _)
    (fun x y hxy => by exact_mod_cast erdos1062_f_mono hxy) hl
