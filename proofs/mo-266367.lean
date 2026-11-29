import OMAStatements.S_mo_266367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266367.main := by
  refine ⟨?_, ?_⟩
  · intro n S hS hcard p
    classical
    set φ : Fin n × Fin n → Fin n × Fin n := fun a => (p a.1, p a.2) with hφ
    have hφinj : Function.Injective φ := by
      intro a b h
      simp only [hφ, Prod.mk.injEq] at h
      exact Prod.ext (p.injective h.1) (p.injective h.2)
    set T : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag with hT
    have hST : S ⊆ T := by
      intro x hx
      simp only [hT, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact hS x hx
    have hIT : S.image φ ⊆ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [hT, Finset.mem_offDiag, Finset.mem_univ, true_and, hφ]
      intro h
      exact hS x hx (p.injective h)
    have hTc : T.card = n ^ 2 - n := by
      rw [hT, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, sq]
    have himc : (S.image φ).card = S.card := Finset.card_image_of_injective _ hφinj
    have hlt : T.card < S.card + (S.image φ).card := by
      rw [hTc, himc]; omega
    obtain ⟨b, hb⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hST hIT hlt
    obtain ⟨hbS, hbI⟩ := Finset.mem_inter.mp hb
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hbI
    exact ⟨a, haS, (p a.1, p a.2), hbS, rfl, rfl⟩
  · intro n p
    by_cases h0 : p 0 = 0
    · have h1 : p 1 ≠ 0 := by
        intro h
        have : (1 : Fin (n + 2)) = 0 := p.injective (h.trans h0.symm)
        exact absurd this (by simp)
      refine ⟨(0, 1), (0, p 1), Or.inl ⟨rfl, by simp⟩, Or.inl ⟨rfl, h1⟩, h0, rfl⟩
    · have hinv : p.symm 0 ≠ 0 := by
        intro h
        apply h0
        have := congrArg p h
        simpa using this.symm
      refine ⟨(0, p.symm 0), (p 0, 0), Or.inl ⟨rfl, hinv⟩, Or.inr ⟨rfl, h0⟩, rfl, by simp⟩
