import OMAStatements.S_arxiv_1910_11149
import Mathlib

open Module OMA.S_arxiv_1910_11149

theorem OMA.aux_line_1910b (m : ℕ) :
    firstLine m = (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ((Fin m → ℝ) × ℝ)) := by
  ext ⟨a, w⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    rw [← hc]
    simp [Submodule.mem_prod]
  · intro h
    have h2 : w = 0 := (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 h).2
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    rw [h2]
    refine Prod.ext ?_ ?_ <;> simp

theorem OMA.aux_G_1910b (m : ℕ) (M : Submodule ℝ (Fin m → ℝ)) (U : Submodule ℝ (Ambient m))
    (hL : firstLine m ≤ U) :
    finrank ℝ ↥(U ⊓ (⊤ : Submodule ℝ ℝ).prod (M.prod ⊥)) ≤
        finrank ℝ ↥(U ⊓ (⊥ : Submodule ℝ ℝ).prod (M.prod ⊤)) + 1 ∧
    (U ≤ lastHyperplane m →
      finrank ℝ ↥(U ⊓ (⊥ : Submodule ℝ ℝ).prod (M.prod ⊤)) + 1 ≤
        finrank ℝ ↥(U ⊓ (⊤ : Submodule ℝ ℝ).prod (M.prod ⊥))) := by
  have hLL := OMA.aux_line_1910b m
  have hL1 : finrank ℝ ↥(firstLine m) = 1 := finrank_span_singleton (by simp)
  have hEsup : (⊤ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) =
      firstLine m ⊔ (⊥ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) := by
    rw [hLL, Submodule.prod_sup_prod]
    simp
  have hLC : firstLine m ⊓ (⊥ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) = ⊥ := by
    rw [hLL, Submodule.prod_inf_prod]
    simp
  have hCO : (⊥ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) ≤
      (⊥ : Submodule ℝ ℝ).prod (M.prod (⊤ : Submodule ℝ ℝ)) :=
    Submodule.prod_mono le_rfl (Submodule.prod_mono le_rfl le_top)
  have hOH : (⊥ : Submodule ℝ ℝ).prod (M.prod (⊤ : Submodule ℝ ℝ)) ⊓ lastHyperplane m =
      (⊥ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) := by
    rw [lastHyperplane, Submodule.prod_inf_prod, Submodule.prod_inf_prod]
    simp
  rw [hEsup]
  generalize (⊥ : Submodule ℝ ℝ).prod (M.prod (⊥ : Submodule ℝ ℝ)) = C at hLC hCO hOH ⊢
  generalize (⊥ : Submodule ℝ ℝ).prod (M.prod (⊤ : Submodule ℝ ℝ)) = O at hCO hOH ⊢
  generalize firstLine m = L at hL hL1 hLC ⊢
  constructor
  · have e1 : U ⊓ (L ⊔ C) = L ⊔ C ⊓ U := by
      rw [inf_comm, sup_inf_assoc_of_le _ hL]
    have h2 : finrank ℝ ↥(L ⊔ C ⊓ U) ≤ finrank ℝ ↥L + finrank ℝ ↥(C ⊓ U) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h3 : finrank ℝ ↥(C ⊓ U) ≤ finrank ℝ ↥(U ⊓ O) :=
      Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans hCO))
    rw [e1]
    omega
  · intro hH
    have hW : U ⊓ O ≤ C := by
      rw [← hOH]
      exact le_inf inf_le_right (inf_le_left.trans hH)
    have h1 : L ⊔ U ⊓ O ≤ U ⊓ (L ⊔ C) :=
      sup_le (le_inf hL le_sup_left) (le_inf inf_le_left (hW.trans le_sup_right))
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq L (U ⊓ O)
    have h3 : L ⊓ (U ⊓ O) = ⊥ := by
      apply le_bot_iff.1
      rw [← hLC]
      exact inf_le_inf_left _ hW
    rw [h3, finrank_bot] at h2
    have h4 := Submodule.finrank_mono h1
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  have hL1 : finrank ℝ ↥(firstLine m) = 1 := finrank_span_singleton (by simp)
  have hLH : firstLine m ≤ lastHyperplane m := by
    rw [OMA.aux_line_1910b, lastHyperplane]
    exact Submodule.prod_mono le_rfl bot_le
  constructor
  · rintro ⟨hU, hL, hH, hO⟩
    refine ⟨hU, ?_, fun i => ?_⟩
    · rw [inf_eq_right.2 hL, hL1]
    · have h : finrank ℝ ↥(U ⊓ oppositeFlag m ((I i).val + 1)) + 1 ≤
          finrank ℝ ↥(U ⊓ exchangedFlag m ((I i).val + 1)) :=
        (OMA.aux_G_1910b m (middleFlag m ((I i).val + 1)) U hL).2 hH
      have h' := hO i
      omega
  · rintro ⟨hU, h1, hE⟩
    have hL : firstLine m ≤ U := by
      have e : U ⊓ firstLine m = firstLine m :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hL1]; exact h1)
      rw [← e]
      exact inf_le_left
    have hH : U ≤ lastHyperplane m := by
      by_cases ht : t = 0
      · have hU1 : finrank ℝ ↥U = 1 := by rw [hU, ht]
        have e : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hL (by rw [hU1, hL1])
        rw [← e]
        exact hLH
      · have hlt : t - 1 < t := by omega
        have h : (t - 1) + 2 ≤
            finrank ℝ ↥(U ⊓ exchangedFlag m ((I ⟨t - 1, hlt⟩).val + 1)) := hE ⟨t - 1, hlt⟩
        have hle : finrank ℝ ↥U ≤
            finrank ℝ ↥(U ⊓ exchangedFlag m ((I ⟨t - 1, hlt⟩).val + 1)) := by
          rw [hU]
          omega
        have e : U ⊓ exchangedFlag m ((I ⟨t - 1, hlt⟩).val + 1) = U :=
          Submodule.eq_of_le_of_finrank_le inf_le_left hle
        rw [← e]
        exact inf_le_right.trans
          (Submodule.prod_mono le_rfl (Submodule.prod_mono le_top le_rfl))
    refine ⟨hU, hL, hH, fun i => ?_⟩
    have h : finrank ℝ ↥(U ⊓ exchangedFlag m ((I i).val + 1)) ≤
        finrank ℝ ↥(U ⊓ oppositeFlag m ((I i).val + 1)) + 1 :=
      (OMA.aux_G_1910b m (middleFlag m ((I i).val + 1)) U hL).1
    have h' := hE i
    omega
