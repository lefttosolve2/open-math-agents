import OMAStatements.S_mo_430415
import Mathlib

-- Credit: @Oceanswave
/-! Disproof of `mo-430415`: a smooth generating functional has symmetric second Fréchet
derivative (`ContDiffAt.isSymmSndFDerivAt`), so it cannot realize a non-symmetric two-point
Dirac kernel at two distinct points `p ≠ q`. Choosing smooth compactly supported bump functions
separating `p` and `q` gives `1 = 0` on the swapped coordinate directions. -/

open scoped ContDiff
open OMA.S_mo_430415

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro hmain
  let p : Space := 0
  let q : Space := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hdpq : dist p q = 1 := by
    simp [p, q]
  have hdqp : dist q p = 1 := by
    rw [dist_comm, hdpq]
  let a : (n : ℕ) → Fin n → Space := fun _ i => if i.val = 0 then p else q
  obtain ⟨Z, _, hZ⟩ := hmain a
  let b₀ : ContDiffBump p := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b₁ : ContDiffBump q := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : Fin 2 → Space → ℝ := fun j => if j = 0 then (b₀ : Space → ℝ) else (b₁ : Space → ℝ)
  have hf0 : f 0 = (b₀ : Space → ℝ) := if_pos rfl
  have hf1 : f 1 = (b₁ : Space → ℝ) := if_neg (by decide)
  have hf_test : ∀ j : Fin 2, Test (f j) := by
    intro j
    fin_cases j
    · change Test (f 0)
      rw [hf0]
      exact ⟨b₀.contDiff, b₀.hasCompactSupport⟩
    · change Test (f 1)
      rw [hf1]
      exact ⟨b₁.contDiff, b₁.hasCompactSupport⟩
  obtain ⟨hcd, hderiv⟩ := hZ 2 f hf_test
  have hsymm : IsSymmSndFDerivAt ℝ (normalizedCylinder Z f) 0 :=
    hcd.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  let e₀ : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun j => if j = 1 then 1 else 0
  have heq : iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 ![e₀, e₁] =
      iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 ![e₁, e₀] :=
    hsymm.iteratedFDeriv_cons
  rw [hderiv 2 ![e₀, e₁], hderiv 2 ![e₁, e₀]] at heq
  have ha0 : a 2 0 = p := rfl
  have ha1 : a 2 1 = q := rfl
  have hf0p : f 0 p = 1 := by
    rw [hf0]
    exact b₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hf0q : f 0 q = 0 := by
    rw [hf0]
    exact b₀.zero_of_le_dist (by rw [hdqp]; norm_num)
  have hf1p : f 1 p = 0 := by
    rw [hf1]
    exact b₁.zero_of_le_dist (by rw [hdpq]; norm_num)
  have hf1q : f 1 q = 1 := by
    rw [hf1]
    exact b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  simp [Fin.prod_univ_two, Fin.sum_univ_two, ha0, ha1, hf0p, hf0q, hf1p, hf1q, e₀, e₁] at heq
