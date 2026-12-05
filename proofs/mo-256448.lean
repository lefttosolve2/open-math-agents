import OMAStatements.S_mo_256448
import Mathlib

theorem OMA.aux_exists_prime {A : Type} [BooleanAlgebra A] (c : A) (hc : c ≠ ⊤) :
    ∃ J : Order.Ideal A, J.IsPrime ∧ c ∈ J := by
  have hp : (Order.Ideal.principal c).IsProper := Order.Ideal.isProper_principal_iff.2 hc
  obtain ⟨J, hJ, hmax⟩ := hp.exists_le_maximal
  exact ⟨J, inferInstance, Order.Ideal.principal_le_iff.1 hJ⟩

theorem OMA.aux_inf {B : Type} [BooleanAlgebra B] (p q r s b : B) :
    (p ⊓ bᶜ ⊔ q ⊓ b) ⊓ (r ⊓ bᶜ ⊔ s ⊓ b) = (p ⊓ r) ⊓ bᶜ ⊔ (q ⊓ s) ⊓ b := by
  rw [inf_sup_left, inf_sup_right, inf_sup_right, inf_inf_inf_comm p bᶜ r bᶜ,
    inf_inf_inf_comm q b r bᶜ, inf_inf_inf_comm p bᶜ s b, inf_inf_inf_comm q b s b]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hz⟩
    have h0 : g (x \ y) = ⊥ := by
      rw [map_sdiff', sdiff_eq_bot_iff]
      exact hg
    refine ⟨?_, ?_⟩
    · intro htop
      rw [htop, map_top] at h0
      exact top_ne_bot h0
    · have h1 := hz (x \ y)
      rw [h0, symmDiff_bot] at h1
      exact h1
  · rintro ⟨hc, hb⟩
    obtain ⟨J, hJ, hcJ⟩ := OMA.aux_exists_prime (x \ y) hc
    classical
    let χ : A → B := fun z => if z ∈ J then ⊥ else ⊤
    have hsup : ∀ z w, χ (z ⊔ w) = χ z ⊔ χ w := by
      intro z w
      simp only [χ, Order.Ideal.sup_mem_iff]
      by_cases hz : z ∈ J <;> by_cases hw : w ∈ J <;> simp [hz, hw]
    have hinf : ∀ z w, χ (z ⊓ w) = χ z ⊓ χ w := by
      intro z w
      have hiff : z ⊓ w ∈ J ↔ z ∈ J ∨ w ∈ J :=
        ⟨hJ.mem_or_mem, fun h => h.elim (fun h => J.lower inf_le_left h)
          (fun h => J.lower inf_le_right h)⟩
      simp only [χ, hiff]
      by_cases hz : z ∈ J <;> by_cases hw : w ∈ J <;> simp [hz, hw]
    have htop : χ ⊤ = ⊤ := by
      have hnot : (⊤ : A) ∉ J := hJ.toIsProper.top_notMem
      simp [χ, hnot]
    have hbot : χ ⊥ = ⊥ := by simp [χ, J.bot_mem]
    have hχc : χ (x \ y) = ⊥ := by simp [χ, hcJ]
    let g : BoundedLatticeHom A B :=
      { toFun := fun z => (h z ⊓ bᶜ) ⊔ (χ z ⊓ b)
        map_sup' := by
          intro z w
          rw [map_sup, hsup, inf_sup_right, inf_sup_right, sup_sup_sup_comm]
        map_inf' := by
          intro z w
          rw [map_inf, hinf, OMA.aux_inf]
        map_top' := by
          rw [map_top, htop]
          simp
        map_bot' := by
          rw [map_bot, hbot]
          simp }
    have hgz : ∀ z, g z = (h z ⊓ bᶜ) ⊔ (χ z ⊓ b) := fun z => rfl
    have hgc : g (x \ y) = ⊥ := by
      rw [hgz, hχc, ← sdiff_eq, sdiff_eq_bot_iff.2 hb]
      simp
    refine ⟨g, ?_, ?_⟩
    · rw [← sdiff_eq_bot_iff, ← map_sdiff']
      exact hgc
    · intro z
      rw [← sdiff_eq_bot_iff, sdiff_eq, inf_symmDiff_distrib_right]
      have hgb : g z ⊓ bᶜ = h z ⊓ bᶜ := by
        rw [hgz, inf_sup_right, inf_assoc, inf_assoc]
        simp
      rw [hgb, symmDiff_self]
