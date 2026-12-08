import OMAStatements.S_mo_177746
import Mathlib

-- Problem: mo-177746
-- Upstream: https://mathoverflow.net/questions/177746
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux177746

open OMA.S_mo_177746

theorem swap_rel {N : ℕ} (s : Setoid (Fin N)) {x y : Fin N} (h : s x y) (u v : Fin N) :
    s (Equiv.swap x y u) (Equiv.swap x y v) ↔ s u v := by
  have key : ∀ w, s (Equiv.swap x y w) w := by
    intro w
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact s.symm h
    · subst h2; exact h
    · exact s.refl w
  constructor
  · intro H
    exact s.trans (s.symm (key u)) (s.trans H (key v))
  · intro H
    exact s.trans (key u) (s.trans H (s.symm (key v)))

theorem comap_swap {N : ℕ} (s : Setoid (Fin N)) {x y : Fin N} (h : s x y)
    (σ : Equiv.Perm (Fin N)) :
    Setoid.comap (⇑(σ * Equiv.swap x y)⁻¹) s = Setoid.comap (⇑σ⁻¹) s := by
  ext a b
  simp only [Setoid.comap_rel, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul,
    Function.comp_apply]
  exact swap_rel s h _ _

theorem colSum_single {r N : ℕ} {l : Fin r → ℕ} (t : Cell l ≃ Fin N) (s : Setoid (Fin N))
    (c : ℂ) {x y : Fin N} (hxy : x ≠ y) (hs : s x y)
    (hcol : ((t.symm x).2 : ℕ) = (t.symm y).2) :
    colSum t (Finsupp.single s c) = 0 := by
  classical
  unfold colSum
  rw [LinearMap.sum_apply]
  refine Finset.sum_involution (fun σ _ => σ * Equiv.swap x y) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [LinearMap.smul_apply, act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [comap_swap s hs σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    simp
  · intro σ _ _ h
    have h1 : Equiv.swap x y = 1 := by simpa using h
    exact hxy (Equiv.swap_eq_one_iff.mp h1)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro w
    rw [Equiv.Perm.mul_apply, hσ]
    rcases eq_or_ne w x with rfl | h1
    · rw [Equiv.swap_apply_left]; exact hcol.symm
    rcases eq_or_ne w y with rfl | h2
    · rw [Equiv.swap_apply_right]; exact hcol
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro σ _
    simp [mul_assoc]

theorem exists_pair {k n r : ℕ} (l : Fin r → ℕ) (hl : ∀ i, 0 < l i) (hnr : n < r)
    (t : Cell l ≃ Fin (k * n)) (s : Setoid (Fin (k * n))) (hs : IsUniform k n s) :
    ∃ x y : Fin (k * n), x ≠ y ∧ s x y ∧ ((t.symm x).2 : ℕ) = (t.symm y).2 := by
  classical
  let _ : Fintype (Quotient s) := Fintype.ofFinite _
  have hc : Fintype.card (Quotient s) < Fintype.card (Fin r) := by
    rw [← Nat.card_eq_fintype_card, hs.1, Fintype.card_fin]; exact hnr
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin r => (Quotient.mk s (t ⟨i, ⟨0, hl i⟩⟩))) hc
  refine ⟨t ⟨i, ⟨0, hl i⟩⟩, t ⟨j, ⟨0, hl j⟩⟩, ?_, Quotient.exact h, ?_⟩
  · intro e
    have := t.injective e
    exact hij (congrArg Sigma.fst this)
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end OMA.Aux177746

theorem OMA.solution : type_of% @OMA.S_mo_177746.main := by
  intro k n r l hl _ _ hnr t
  have hbot : Submodule.map (OMA.S_mo_177746.rowSum t ∘ₗ OMA.S_mo_177746.colSum t)
      (Finsupp.supported ℂ ℂ {s : Setoid (Fin (k * n)) | OMA.S_mo_177746.IsUniform k n s}) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_bot, LinearMap.comp_apply]
    have hz : OMA.S_mo_177746.colSum t v = 0 := by
      have h := Finsupp.sum_single v
      rw [← h, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hu : OMA.S_mo_177746.IsUniform k n a :=
        (Finsupp.mem_supported ℂ v).mp hv ha
      obtain ⟨x, y, hxy, hs, hcol⟩ := OMA.Aux177746.exists_pair l hl hnr t a hu
      exact OMA.Aux177746.colSum_single t a _ hxy hs hcol
    rw [hz, map_zero]
  rw [hbot, finrank_bot]
