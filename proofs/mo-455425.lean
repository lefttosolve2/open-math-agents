import OMAStatements.S_mo_455425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨⟨fun x y h => by simpa using h, fun y => ⟨y - 1, by ring⟩⟩, ?_⟩
  have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
    intro x y hxy
    have h1 : x ^ 101 < y ^ 101 := (Odd.strictMono_pow (by decide)) hxy
    have h2 : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide)) hxy
    simp only; linarith
  refine ⟨hmono.injective, ?_⟩
  have hc : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
  apply hc.surjective
  · apply Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun x : ℝ => x)
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with x hx
      have h1 : x ≤ x ^ 101 := by
        calc x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ 101 := pow_le_pow_right₀ hx (by norm_num)
      have h2 : 0 ≤ x ^ 3 := by positivity
      linarith
    · exact Filter.tendsto_id
  · refine Filter.tendsto_atBot_mono' Filter.atBot ?_ (Filter.tendsto_atBot_add_const_right _ (17:ℝ) Filter.tendsto_id)
    · filter_upwards [Filter.eventually_le_atBot (-1:ℝ)] with x hx
      have hx0 : x < 0 := by linarith
      have h100 : 1 ≤ x ^ 100 := by
        have : x ^ 100 = (x ^ 2) ^ 50 := by ring
        rw [this]
        apply one_le_pow₀
        nlinarith
      have h1 : x ^ 101 ≤ x := by
        have : x ^ 101 = x * x ^ 100 := by ring
        rw [this]; nlinarith
      have h2 : x ^ 3 ≤ 0 := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg x]
      show x ^ 101 + x ^ 3 + 17 ≤ x + 17
      linarith

noncomputable def product (n : ℕ) : ℚ :=
  ∏ p ∈ Finset.range (n+1), if p.Prime then (1-1/(p:ℚ))⁻¹ else 1
