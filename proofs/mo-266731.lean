import OMAStatements.S_mo_266731

/-!
# Characterization of Feasible Trace-Separation Dimensions

We prove that `Feasible n m` holds if and only if `n = 1` and `1 < m`.

- For `n = 1` and `1 < m`, every map `Fin 1 → Fin 1` is bijective, so `nonPermutations 1 = ∅`
  and `defect` vanishes. Taking `ε = 1 / 2` and constant identity matrices witnesses feasibility.
- Conversely, if `Feasible n m`, then `n = 0` is impossible because the empty sum has zero real
  part while `defect ≥ 0`. For `n ≥ 2`, two distinct indices `i ≠ j` yield two distinct
  non-permutations `f₁, f₂` whose scores sum to `score Φ Ψ 1 + score Φ Ψ (Equiv.swap i j)`.
  Bounding this sum by `defect Φ Ψ` contradicts `defect Φ Ψ < ε * (score Φ Ψ σ).re` for `ε < 1`.
-/

open scoped BigOperators

namespace OMA.S_mo_266731

private lemma defect_nonneg {n m : ℕ} (Φ Ψ : Fin n → Square m) : 0 ≤ defect Φ Ψ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma feasible_one {m : ℕ} (hm : 1 < m) : Feasible 1 m := by
  refine ⟨hm, 1 / 2, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun σ => ?_⟩
  have hnp : nonPermutations 1 = ∅ := by
    classical
    rw [nonPermutations, Finset.filter_eq_empty_iff]
    intro f _
    exact not_not.mpr ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  have hdef : defect (fun _ : Fin 1 => (1 : Square m)) (fun _ => 1) = 0 := by
    simp [defect, hnp]
  have hsc : score (fun _ : Fin 1 => (1 : Square m)) (fun _ => 1) σ = (m : ℂ) := by
    simp [score]
  rw [hdef, hsc]
  refine ⟨by simp, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [Complex.natCast_re]
  linarith

private lemma not_feasible_zero {m : ℕ} : ¬ Feasible 0 m := by
  rintro ⟨_, ε, _, _, Φ, Ψ, hσ⟩
  have h0 := (hσ (Equiv.refl (Fin 0))).2
  have hsc : score Φ Ψ (Equiv.refl (Fin 0)) = 0 := by simp [score]
  have hdef := defect_nonneg Φ Ψ
  rw [hsc] at h0
  simp at h0
  linarith

private lemma not_feasible_ge_two {n m : ℕ} (hn : 2 ≤ n) : ¬ Feasible n m := by
  rintro ⟨_, ε, hε0, hε1, Φ, Ψ, hσ⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let σ₁ : Equiv.Perm (Fin n) := Equiv.refl (Fin n)
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap i j
  let f₁ : Fin n → Fin n := Function.update (fun k => k) i j
  let f₂ : Fin n → Fin n := Function.update (fun k => k) j i
  have hf₁ : f₁ ∈ nonPermutations n := by
    classical
    simp only [nonPermutations, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hbij
    exact hij (hbij.1 (by simp [f₁, hij.symm]))
  have hf₂ : f₂ ∈ nonPermutations n := by
    classical
    simp only [nonPermutations, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hbij
    exact hij (hbij.1 (by simp [f₂, hij]))
  have hf12 : f₁ ≠ f₂ := by
    intro h
    have hval := congr_fun h i
    simp [f₁, f₂, hij] at hval
    exact hij.symm hval
  have hscore_eq : score Φ Ψ f₁ + score Φ Ψ f₂ = score Φ Ψ σ₁ + score Φ Ψ σ₂ := by
    simp only [score, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      simp [f₁, f₂, σ₁, σ₂, hij, add_comm]
    · by_cases hkj : k = j
      · subst hkj
        simp [f₁, f₂, σ₁, σ₂, hij.symm]
      · simp [f₁, f₂, σ₁, σ₂, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hF_mem : ({f₁, f₂} : Finset (Fin n → Fin n)) ∈ (nonPermutations n).powerset := by
    rw [Finset.mem_powerset]
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hf₁
    · rw [Finset.mem_singleton.mp hf]
      exact hf₂
  have hle : ‖∑ f ∈ ({f₁, f₂} : Finset (Fin n → Fin n)), score Φ Ψ f‖ ≤ defect Φ Ψ :=
    Finset.single_le_sum (f := fun F => ‖∑ f ∈ F, score Φ Ψ f‖)
      (fun _ _ => norm_nonneg _) hF_mem
  rw [Finset.sum_pair hf12, hscore_eq] at hle
  have hre_le : (score Φ Ψ σ₁).re + (score Φ Ψ σ₂).re ≤ defect Φ Ψ := by
    calc (score Φ Ψ σ₁).re + (score Φ Ψ σ₂).re
        = (score Φ Ψ σ₁ + score Φ Ψ σ₂).re := by simp
      _ ≤ ‖score Φ Ψ σ₁ + score Φ Ψ σ₂‖ := Complex.re_le_norm _
      _ ≤ defect Φ Ψ := hle
  have h1 := (hσ σ₁).2
  have h2 := (hσ σ₂).2
  have hdef := defect_nonneg Φ Ψ
  nlinarith

end OMA.S_mo_266731

theorem OMA.solution : type_of% @OMA.S_mo_266731.main := by
  intro n m
  constructor
  · intro h
    have hn0 : n ≠ 0 := fun h0 => OMA.S_mo_266731.not_feasible_zero (h0 ▸ h)
    have hn2 : ¬ 2 ≤ n := fun h2 => OMA.S_mo_266731.not_feasible_ge_two h2 h
    have hn1 : n = 1 := by omega
    exact ⟨hn1, hn1 ▸ h.1⟩
  · rintro ⟨rfl, hm⟩
    exact OMA.S_mo_266731.feasible_one hm
