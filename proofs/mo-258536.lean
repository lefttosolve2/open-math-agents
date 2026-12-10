import OMAStatements.S_mo_258536
import Mathlib

theorem sn_sinsq_perm (n : ℕ) :
    ∏ l ∈ Finset.Icc 1 n, Real.sin (Real.pi * (2 * (l : ℝ)) / (2 * n + 1)) ^ 2
      = ∏ l ∈ Finset.Icc 1 n, Real.sin (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2 := by
  let σ : ℕ → ℕ := fun l => if 2 * l ≤ n then 2 * l else 2 * n + 1 - 2 * l
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have key : ∀ l ∈ Finset.Icc 1 n,
      Real.sin (Real.pi * (2 * (l : ℝ)) / (2 * n + 1)) ^ 2
        = Real.sin (Real.pi * (σ l : ℝ) / (2 * n + 1)) ^ 2 := by
    intro l hl
    have hl2 := Finset.mem_Icc.mp hl
    by_cases h : 2 * l ≤ n
    · simp only [σ, if_pos h]; push_cast; rfl
    · simp only [σ, if_neg h]
      have : ((2 * n + 1 - 2 * l : ℕ) : ℝ) = 2 * n + 1 - 2 * l := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]
      have : Real.pi * (2 * (n : ℝ) + 1 - 2 * l) / (2 * n + 1)
          = Real.pi - Real.pi * (2 * (l : ℝ)) / (2 * n + 1) := by
        field_simp
      rw [this, Real.sin_pi_sub]
  rw [Finset.prod_congr rfl key]
  refine Finset.prod_bij (fun l _ => σ l) ?_ ?_ ?_ ?_
  · intro l hl
    have := Finset.mem_Icc.mp hl
    simp only [σ]; rw [Finset.mem_Icc]; split_ifs <;> omega
  · intro a ha b hb hab
    have := Finset.mem_Icc.mp ha
    have := Finset.mem_Icc.mp hb
    simp only [σ] at hab; split_ifs at hab <;> omega
  · intro m hm
    have := Finset.mem_Icc.mp hm
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · simp only [σ]; split_ifs <;> omega
    · refine ⟨n - k, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · simp only [σ]; split_ifs <;> omega
  · intro l hl; rfl

theorem sn_prod (n : ℕ) :
    ∏ l ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2 = 1 := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hs : ∀ l ∈ Finset.Icc 1 n, Real.sin (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2 ≠ 0 := by
    intro l hl
    have := Finset.mem_Icc.mp hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast this.1
    have hl2 : (l : ℝ) ≤ n := by exact_mod_cast this.2
    have : 0 < Real.sin (Real.pi * (l : ℝ) / (2 * n + 1)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hN]; nlinarith [Real.pi_pos]
    positivity
  have h1 : ∀ l ∈ Finset.Icc 1 n,
      4 * Real.cos (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2
        = Real.sin (Real.pi * (2 * (l : ℝ)) / (2 * n + 1)) ^ 2
          / Real.sin (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2 := by
    intro l hl
    rw [eq_div_iff (hs l hl)]
    have : Real.pi * (2 * (l : ℝ)) / (2 * n + 1) = 2 * (Real.pi * (l : ℝ) / (2 * n + 1)) := by ring
    rw [this, Real.sin_two_mul]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, sn_sinsq_perm]
  exact div_self (Finset.prod_ne_zero_iff.mpr hs)

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  unfold OMA.S_mo_258536.K
  refine Eq.trans ?_ (sn_prod n)
  refine Finset.prod_nbij' (fun l => l 0) (fun x _ => x) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have := Fintype.mem_piFinset.mp hl 0
    exact this
  · intro x hx
    exact Fintype.mem_piFinset.mpr (fun _ => hx)
  · intro l hl
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl
  · intro x hx; rfl
  · intro l hl
    simp
