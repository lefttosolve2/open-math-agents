import OMAStatements.S_mo_248049
import Mathlib

/-!
Feasibility of (z, w) forces w i j = z i && z j, so the linear objective equals the quadratic one.
Take zOpt maximizing the ratio over the finite set of z with both quadratics positive; every claim
then reduces to comparing qa z - t * qb z with 0 via the maximality of zOpt.
-/

open OMA.S_mo_248049 in
theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ _ h₀
  have hb : ∀ x y v : Bool, (binary v ≤ binary x ∧ binary v ≤ binary y ∧
      binary x + binary y - 1 ≤ binary v) ↔ v = (x && y) := by
    intro x y v
    cases x <;> cases y <;> cases v <;> norm_num [binary]
  have H1 : ∀ z w, feasible (m := m) z w ↔ ∀ i j, w i j = (z i && z j) := by
    intro z w
    unfold feasible
    exact forall_congr' fun i => forall_congr' fun j => hb _ _ _
  have H2 : ∀ x y : Bool, binary (x && y) = binary x * binary y := by
    intro x y
    cases x <;> cases y <;> norm_num [binary]
  have H3 : ∀ (c : Fin m → Fin m → ℝ) z w, feasible z w → linear c w = quadratic c z := by
    intro c z w h
    have hw := (H1 z w).1 h
    unfold linear quadratic
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hw i j, H2, mul_assoc]
  have H4 : ∀ z, feasible (m := m) z (fun i j => z i && z j) := fun z => (H1 z _).2 fun _ _ => rfl
  obtain ⟨z0, hz0a, hz0b⟩ := h₀
  have hne : (Finset.univ.filter
      (fun z : Fin m → Bool => 0 < quadratic a z ∧ 0 < quadratic b z)).Nonempty :=
    ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0a, hz0b⟩⟩
  obtain ⟨zOpt, hzS, hmax⟩ :=
    Finset.exists_max_image _ (fun z => quadratic a z / quadratic b z) hne
  obtain ⟨-, hoa, hob⟩ := Finset.mem_filter.mp hzS
  have hmem : ∀ z, 0 < quadratic a z → 0 < quadratic b z →
      quadratic a z / quadratic b z ≤ quadratic a zOpt / quadratic b zOpt :=
    fun z h1 h2 => hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have e1 := H3 a _ _ (H4 zOpt)
  have e2 := H3 b _ _ (H4 zOpt)
  refine ⟨H1, zOpt, ⟨hoa, hob⟩, ?_⟩
  dsimp only
  intro t
  refine ⟨⟨fun ht => ?_, ?_⟩, ⟨fun ht => ?_, ?_⟩⟩
  · have h := (lt_div_iff₀ hob).1 ht
    refine ⟨zOpt, fun i j => zOpt i && zOpt j, H4 zOpt, ?_, ?_, ?_⟩
    · rw [e1]; exact hoa
    · rw [e2]; exact hob
    · rw [e1, e2]; linarith
  · rintro ⟨z, w, hf, h1, h2, h3⟩
    rw [H3 a z w hf] at h1 h3
    rw [H3 b z w hf] at h2 h3
    have hz := hmem z h1 h2
    have : t < quadratic a z / quadratic b z := (lt_div_iff₀ h2).2 (by linarith)
    linarith
  · subst ht
    refine ⟨⟨zOpt, fun i j => zOpt i && zOpt j, H4 zOpt, ?_, ?_, ?_⟩, ?_⟩
    · rw [e1]; exact hoa
    · rw [e2]; exact hob
    · rw [e1, e2, div_mul_cancel₀ _ hob.ne', sub_self]
    · intro z w hf h1 h2
      rw [H3 a z w hf, H3 b z w hf] at *
      have := (div_le_iff₀ h2).1 (hmem z h1 h2)
      linarith
  · rintro ⟨⟨z, w, hf, h1, h2, h3⟩, hall⟩
    rw [H3 a z w hf] at h1 h3
    rw [H3 b z w hf] at h2 h3
    have hz := hmem z h1 h2
    have htz : t = quadratic a z / quadratic b z := by
      rw [eq_div_iff h2.ne']; linarith
    have h4 := hall zOpt (fun i j => zOpt i && zOpt j) (H4 zOpt) (by rw [e1]; exact hoa)
      (by rw [e2]; exact hob)
    rw [e1, e2] at h4
    have : quadratic a zOpt / quadratic b zOpt ≤ t := (div_le_iff₀ hob).2 (by linarith)
    linarith
