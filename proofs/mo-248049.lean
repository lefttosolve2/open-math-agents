import OMAStatements.S_mo_248049
import Mathlib

open OMA.S_mo_248049 in
theorem OMA.aux_bool (p q r : Bool) :
    (binary r ≤ binary p ∧ binary r ≤ binary q ∧ binary p + binary q - 1 ≤ binary r) ↔
      r = (p && q) := by
  cases p <;> cases q <;> cases r <;> norm_num [binary]

open OMA.S_mo_248049 in
theorem OMA.aux_feas {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  unfold feasible
  exact forall_congr' fun i => forall_congr' fun j => OMA.aux_bool (z i) (z j) (w i j)

open OMA.S_mo_248049 in
theorem OMA.aux_binary_and (p q : Bool) : binary (p && q) = binary p * binary q := by
  cases p <;> cases q <;> simp [binary]

open OMA.S_mo_248049 in
theorem OMA.aux_lin {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool)
    (w : Fin m → Fin m → Bool) (h : feasible z w) : linear a w = quadratic a z := by
  rw [OMA.aux_feas] at h
  unfold linear quadratic
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j, OMA.aux_binary_and, mul_assoc]

open OMA.S_mo_248049 in
theorem OMA.aux_feas_self {m : ℕ} (z : Fin m → Bool) :
    feasible z (fun i j => z i && z j) :=
  (OMA.aux_feas z _).2 fun _ _ => rfl

open OMA.S_mo_248049 in
theorem OMA.aux_lin_self {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) :
    linear a (fun i j => z i && z j) = quadratic a z :=
  OMA.aux_lin a z _ (OMA.aux_feas_self z)

open OMA.S_mo_248049 in
theorem OMA.aux_max {m : ℕ} (a b : Fin m → Fin m → ℝ)
    (h₀ : ∃ z, 0 < quadratic a z ∧ 0 < quadratic b z) :
    ∃ zOpt : Fin m → Bool, (0 < quadratic a zOpt ∧ 0 < quadratic b zOpt) ∧
      ∀ z, 0 < quadratic a z → 0 < quadratic b z →
        quadratic a z / quadratic b z ≤ quadratic a zOpt / quadratic b zOpt := by
  classical
  obtain ⟨z₀, hz₀a, hz₀b⟩ := h₀
  have hne : (Finset.univ.filter (fun z : Fin m → Bool =>
      0 < quadratic a z ∧ 0 < quadratic b z)).Nonempty :=
    ⟨z₀, by simp [hz₀a, hz₀b]⟩
  obtain ⟨zOpt, hzOpt, hmax⟩ := Finset.exists_max_image _
    (fun z => quadratic a z / quadratic b z) hne
  have hAB : 0 < quadratic a zOpt ∧ 0 < quadratic b zOpt := by simpa using hzOpt
  exact ⟨zOpt, hAB, fun z h1 h2 => hmax z (by simp [h1, h2])⟩

theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ha _hb h₀
  refine ⟨fun z w => OMA.aux_feas z w, ?_⟩
  obtain ⟨zOpt, ⟨hA, hB⟩, hmax⟩ := OMA.aux_max a b h₀
  refine ⟨zOpt, ⟨hA, hB⟩, ?_⟩
  intro optimum t
  have hopt : optimum =
      OMA.S_mo_248049.quadratic a zOpt / OMA.S_mo_248049.quadratic b zOpt := rfl
  rw [hopt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ht
    refine ⟨zOpt, _, OMA.aux_feas_self zOpt, ?_, ?_, ?_⟩
    · rw [OMA.aux_lin_self]; exact hA
    · rw [OMA.aux_lin_self]; exact hB
    · rw [OMA.aux_lin_self, OMA.aux_lin_self]
      rw [lt_div_iff₀ hB] at ht
      linarith
  · rintro ⟨z, w, hf, ha, hb, hlt⟩
    rw [OMA.aux_lin a z w hf] at ha hlt
    rw [OMA.aux_lin b z w hf] at hb hlt
    have h1 : t < OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z := by
      rw [lt_div_iff₀ hb]; linarith
    exact lt_of_lt_of_le h1 (hmax z ha hb)
  · intro ht
    refine ⟨⟨zOpt, _, OMA.aux_feas_self zOpt, ?_, ?_, ?_⟩, ?_⟩
    · rw [OMA.aux_lin_self]; exact hA
    · rw [OMA.aux_lin_self]; exact hB
    · rw [OMA.aux_lin_self, OMA.aux_lin_self, ht, div_mul_cancel₀ _ hB.ne', sub_self]
    · intro z w hf ha hb
      rw [OMA.aux_lin a z w hf] at ha ⊢
      rw [OMA.aux_lin b z w hf] at hb ⊢
      have h1 := hmax z ha hb
      rw [div_le_iff₀ hb] at h1
      rw [ht]
      linarith
  · rintro ⟨⟨z, w, hf, ha, hb, heq⟩, hall⟩
    rw [OMA.aux_lin a z w hf] at ha heq
    rw [OMA.aux_lin b z w hf] at hb heq
    have h1 : t = OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z := by
      rw [eq_div_iff hb.ne']; linarith
    have h2 : t ≤ OMA.S_mo_248049.quadratic a zOpt / OMA.S_mo_248049.quadratic b zOpt := by
      rw [h1]; exact hmax z ha hb
    have h3 := hall zOpt _ (OMA.aux_feas_self zOpt)
      (by rw [OMA.aux_lin_self]; exact hA) (by rw [OMA.aux_lin_self]; exact hB)
    rw [OMA.aux_lin_self, OMA.aux_lin_self] at h3
    have h4 : OMA.S_mo_248049.quadratic a zOpt / OMA.S_mo_248049.quadratic b zOpt ≤ t := by
      rw [div_le_iff₀ hB]; linarith
    exact le_antisymm h2 h4
