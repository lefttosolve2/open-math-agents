import OMAStatements.S_arxiv_2006_08012
import Mathlib

namespace OMA.W290D
open OMA.S_arxiv_2006_08012

theorem marginal_sum {n k : ℕ} (Q : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal Q i l = ∑ j, Q j := by
  unfold marginal
  exact Finset.sum_fiberwise Finset.univ (fun j : Fin k → Fin n => j i) Q

theorem marginal_add_smul {n k : ℕ} (P D : (Fin k → Fin n) → ℝ) (t : ℝ) (i : Fin k) (l : Fin n) :
    marginal (fun j => P j + t * D j) i l = marginal P i l + t * marginal D i l := by
  unfold marginal
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem marginal_zero_of {n' k' : ℕ} (D : (Fin (k' + 1) → Fin (n' + 1)) → ℝ)
    (h0 : ∀ l, marginal D 0 l = 0) (h1 : ∀ (i : Fin k') (l : Fin n'), marginal D i.succ l.succ = 0) :
    ∀ i l, marginal D i l = 0 := by
  intro i l
  cases i using Fin.cases with
  | zero => exact h0 l
  | succ i =>
    cases l using Fin.cases with
    | succ l => exact h1 i l
    | zero =>
      have hs := marginal_sum D i.succ
      rw [← marginal_sum D 0, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
      simp only [h0, h1, Finset.sum_const_zero, add_zero] at hs
      exact hs

noncomputable def extL {α : Type} [DecidableEq α] (S : Finset α) : (S → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun d := fun j => if h : j ∈ S then d ⟨j, h⟩ else 0
  map_add' d e := by
    funext j
    by_cases h : j ∈ S <;> simp [h]
  map_smul' c d := by
    funext j
    by_cases h : j ∈ S <;> simp [h]

noncomputable def margL (n' k' : ℕ) :
    ((Fin (k' + 1) → Fin (n' + 1)) → ℝ) →ₗ[ℝ] (Fin (n' + 1) → ℝ) × (Fin k' × Fin n' → ℝ) where
  toFun D := (fun l => marginal D 0 l, fun p => marginal D p.1.succ p.2.succ)
  map_add' D E := by
    ext <;> simp [marginal, Finset.sum_add_distrib]
  map_smul' c D := by
    ext <;> simp [marginal, Finset.mul_sum]

theorem key (n' k' : ℕ) (μ : Fin (k' + 1) → Fin (n' + 1) → ℝ) (P : (Fin (k' + 1) → Fin (n' + 1)) → ℝ)
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) :
    (Finset.univ.filter (fun j => P j ≠ 0)).card ≤ (n' + 1) + k' * n' := by
  classical
  set S := Finset.univ.filter (fun j : Fin (k' + 1) → Fin (n' + 1) => P j ≠ 0) with hSdef
  by_contra hlt
  push Not at hlt
  let f := (margL n' k').comp (extL S)
  have hrank : Module.finrank ℝ ((Fin (n' + 1) → ℝ) × (Fin k' × Fin n' → ℝ)) <
      Module.finrank ℝ (S → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    exact hlt
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := f) hrank
  obtain ⟨d, hdker, hd0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hdker
  set D := extL S d with hD
  have hDout : ∀ j, j ∉ S → D j = 0 := by
    intro j hj
    simp [hD, extL, hj]
  have hDne : ∃ j, D j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hd0
    funext ⟨j, hj⟩
    have := hall j
    simpa [hD, extL, hj] using this
  have hmD : ∀ i l, marginal D i l = 0 := by
    apply marginal_zero_of
    · intro l
      have := congrArg Prod.fst hdker
      exact congrFun this l
    · intro i l
      have := congrArg Prod.snd hdker
      exact congrFun this (i, l)
  have hPmem := hP.1
  obtain ⟨hPnn, hPm⟩ := hPmem
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  set δ := S.inf' hSne P with hδ
  have hδpos : 0 < δ := by
    rw [hδ, Finset.lt_inf'_iff]
    intro j hj
    have : P j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact lt_of_le_of_ne (hPnn j) (Ne.symm this)
  set M := ∑ j, |D j| + 1 with hM
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j, |D j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    linarith
  set ε := δ / M with hε
  have hεpos : 0 < ε := div_pos hδpos hMpos
  have hbound : ∀ j, ε * |D j| ≤ P j := by
    intro j
    by_cases hj : j ∈ S
    · have h1 : |D j| ≤ M := by
        have : |D j| ≤ ∑ j, |D j| :=
          Finset.single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have h2 : δ ≤ P j := Finset.inf'_le _ hj
      calc ε * |D j| ≤ ε * M := mul_le_mul_of_nonneg_left h1 hεpos.le
        _ = δ := by rw [hε]; field_simp
        _ ≤ P j := h2
    · rw [hDout j hj]; simp [hPnn j]
  have hmem : ∀ t : ℝ, |t| ≤ ε → (fun j => P j + t * D j) ∈ transportPolytope μ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · intro j
      have h1 : |t * D j| ≤ ε * |D j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      have h2 := neg_abs_le (t * D j)
      linarith [hbound j]
    · intro i l
      rw [marginal_add_smul, hmD, hPm]; ring
  have hseg : P ∈ openSegment ℝ (fun j => P j + (-ε) * D j) (fun j => P j + ε * D j) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hext := (hP.2 (hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])) (hmem ε (by rw [abs_of_pos hεpos]))
    hseg)
  obtain ⟨j, hj⟩ := hDne
  have := congrFun hext j
  have : ε * D j = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact hj h

end OMA.W290D

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  rcases k with _ | k'
  · calc _ ≤ (Finset.univ : Finset (Fin 0 → Fin n)).card := Finset.card_le_univ _
      _ = 1 := by simp
      _ ≤ _ := by simp
  rcases n with _ | n'
  · calc _ ≤ (Finset.univ : Finset (Fin (k' + 1) → Fin 0)).card := Finset.card_le_univ _
      _ = 0 := by simp
      _ ≤ _ := Nat.zero_le _
  have := OMA.W290D.key n' k' μ P hP
  have e : (n' + 1) * (k' + 1) - (k' + 1) + 1 = (n' + 1) + k' * n' := by
    rw [show (n' + 1) * (k' + 1) = (n' + k' * n' + 1) + k' by ring]
    omega
  rw [e]; exact this
