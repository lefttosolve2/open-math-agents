import OMAStatements.S_mo_476276
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  constructor
  · intro n B hB hT
    have h : (Finset.univ.sigma (fun i : Fin r => Finset.powersetCard l (B i))).card ≤
        (Finset.powersetCard l (Finset.univ : Finset (Fin n))).card := by
      apply Finset.card_le_card_of_injOn (fun x => x.2)
      · intro x hx
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_powersetCard] at hx ⊢
        exact ⟨Finset.subset_univ _, hx.2⟩
      · rintro ⟨i, T⟩ hx ⟨j, T'⟩ hy (e : T = T')
        subst e
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_powersetCard] at hx hy
        have := hT T hx.2 i j hx.1 hy.1
        subst this; rfl
    rw [Finset.card_sigma] at h
    simpa [hB, Finset.card_powersetCard] using h
  · refine ⟨fun i => Finset.univ.image (fun j : Fin k => finProdFinEquiv (i, j)), ?_, ?_⟩
    · intro i
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b e
        have := finProdFinEquiv.injective e
        simpa using this
    · intro T hT i j hi hj
      have : T.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨x, hx⟩ := this
      have h1 := hi hx
      have h2 := hj hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have := finProdFinEquiv.injective (ha.trans hb.symm)
      exact (Prod.mk.inj this).1
