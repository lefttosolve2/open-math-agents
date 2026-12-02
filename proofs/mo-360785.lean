import OMAStatements.S_mo_360785

namespace OMA.MazeProof

open OMA.S_mo_360785 Filter
open scoped BigOperators Topology

private theorem translate_injective {a w N : ℕ} (h : a+w ≤ N+1) (z : Cell a) :
    Function.Injective (translate h z) := by
  intro p q he
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.add_left_cancel (congrArg (fun r : Cell N => r.1.val) he)
  · exact Nat.add_left_cancel (congrArg (fun r : Cell N => r.2.val) he)

private theorem occurs_mean {k N : ℕ} (f : Fin k → Cell N) (hf : Function.Injective f)
    (w : Fin k → Bool) :
    (𝔼 g : Cell N → Bool, occurs g f w) = 1 / (2:ℝ)^k := by
  classical
  let C := {p : Cell N // p ∉ Set.range f}
  let split : Fin k ⊕ C ≃ Cell N :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl C)).trans (Equiv.sumCompl (· ∈ Set.range f))
  let grids : (Cell N → Bool) ≃ (Fin k → Bool) × (C → Bool) :=
    (split.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hg (g : Cell N → Bool) : (grids g).1 = g ∘ f := rfl
  calc
    _ = 𝔼 t : (Fin k → Bool) × (C → Bool), (if t.1 = w then (1:ℝ) else 0) := by
      apply Fintype.expect_equiv grids
      intro g
      rw [hg]
      rfl
    _ = 𝔼 t : Fin k → Bool, (if t = w then (1:ℝ) else 0) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro t _
      exact Fintype.expect_const (ι := C → Bool) (if t = w then (1:ℝ) else 0)
    _ = _ := by
      rw [Fintype.expect_ite_eq']
      simp [NNRat.smul_def, one_div]

private theorem diamond_mean (n : ℕ) :
    (𝔼 g, diamonds n g) = ((n : ℝ) + 1)^2 / 16 := by
  classical
  unfold diamonds
  rw [Finset.expect_sum_comm]
  have h : Function.Injective diamondOffset := by decide
  simp_rw [occurs_mean _ ((translate_injective _ _).comp h)]
  simp [Cell]
  ring

private theorem domino_mean (n : ℕ) :
    (𝔼 g, dominoes n g) = (n : ℝ)^2 / 64 := by
  classical
  unfold dominoes
  rw [Finset.expect_sum_comm]
  have h : Function.Injective dominoOffset := by decide
  have hm : Function.Injective mirror := by decide
  simp_rw [Finset.expect_add_distrib, occurs_mean _ ((translate_injective _ _).comp h),
    occurs_mean _ ((translate_injective _ _).comp (hm.comp h))]
  simp [Cell]
  ring

end OMA.MazeProof

open OMA.MazeProof OMA.S_mo_360785 Filter
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_360785.main := by
  simp_rw [diamond_mean, domino_mean]
  have h₁ : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n+2)) atTop (𝓝 1) := by
    simpa [add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (1:ℝ) 2 1 (d := 1) one_ne_zero)
  have h₂ := tendsto_natCast_div_add_atTop (2 : ℝ)
  constructor
  · convert (h₁.pow 2).div_const 16 using 1
    · funext n
      simp only [div_pow]
      ring
    · norm_num
  · convert (h₂.pow 2).div_const 64 using 1
    · funext n
      simp only [div_pow]
      ring
    · norm_num
