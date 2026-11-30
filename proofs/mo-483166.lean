import OMAStatements.S_mo_483166
import Mathlib

namespace OMA.P483166

noncomputable def g (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1 + 1)

theorem g_pos (n : ℕ) : 0 < g n := by unfold g; positivity

theorem g_summable : Summable g := by
  have : g = fun n => (1 / 4 : ℝ) * (1 / 2) ^ n := by
    funext n; simp only [g]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem g_sum : ∑' n, g n = 1 / 2 := by
  have : g = fun n => (1 / 2 : ℝ) / 2 / 2 ^ n := by
    funext n; simp only [g]; rw [one_div_pow]; field_simp; ring
  rw [this, tsum_geometric_two']

noncomputable def f (A : Set ℕ) (n : ℕ) : ℝ :=
  A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)

theorem f_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ f A n := by
  unfold f; apply Set.indicator_nonneg; intro _ _; positivity

theorem f_le (A : Set ℕ) (n : ℕ) : f A n ≤ g n := by
  unfold f g
  by_cases h : n + 1 ∈ A
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; positivity

theorem all_of_eq (A : Set ℕ) (h : ∑' n, f A n = 1 / 2) : ∀ n, n + 1 ∈ A := by
  intro m
  by_contra hm
  have hlt : f A m < g m := by
    unfold f; rw [Set.indicator_of_notMem hm]; exact g_pos m
  have := Summable.tsum_lt_tsum_of_nonneg (f_nonneg A) (f_le A) hlt g_summable
  rw [h, g_sum] at this
  exact lt_irrefl _ this

theorem none_of_eq (A : Set ℕ) (h : ∑' n, f A n = 0) : ∀ n, n + 1 ∉ A := by
  intro m hm
  have hlt : (fun _ : ℕ => (0 : ℝ)) m < f A m := by
    unfold f; rw [Set.indicator_of_mem hm]; positivity
  have := Summable.tsum_lt_tsum_of_nonneg (fun _ => le_refl 0) (f_nonneg A) hlt
    (.of_nonneg_of_le (f_nonneg A) (f_le A) g_summable)
  rw [h, tsum_zero] at this
  exact lt_irrefl _ this

end OMA.P483166

open OMA.S_mo_483166 in
theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A hA
  have hsplit : μ₀ A + μ₀ Aᶜ = 1 := by
    rw [← hadd A Aᶜ disjoint_compl_right, Set.union_compl_self, huniv]
  unfold mu at hA
  change μ₀ A / 2 + ∑' n, OMA.P483166.f A n = 1 / 2 at hA
  rcases h01 A with h | h
  · rw [h] at hA
    have hs : ∑' n, OMA.P483166.f A n = 1 / 2 := by linarith
    have hall := OMA.P483166.all_of_eq A hs
    have hsub : Aᶜ ⊆ {0} := by
      intro x hx
      rcases x with _ | n
      · rfl
      · exact absurd (hall n) hx
    have := hfin Aᶜ ((Set.finite_singleton 0).subset hsub)
    linarith
  · rw [h] at hA
    have hs : ∑' n, OMA.P483166.f A n = 0 := by linarith
    have hnone := OMA.P483166.none_of_eq A hs
    have hsub : A ⊆ {0} := by
      intro x hx
      rcases x with _ | n
      · rfl
      · exact absurd hx (hnone n)
    have := hfin A ((Set.finite_singleton 0).subset hsub)
    linarith
