import OMAStatements.S_mo_315973
import Mathlib

theorem OMA.mo315973_avoid (p m : ℕ) [NeZero p] (hm : m < p) (g : Fin m → ZMod p) :
    ∃ z : ZMod p, ∀ a : Fin m, g a ≠ z := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Finset.univ.image g := by
    intro x _
    obtain ⟨a, ha⟩ := h x
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (Finset.univ.image g).card ≤ m := by
    calc (Finset.univ.image g).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  rw [Finset.card_univ, ZMod.card] at h1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : p - 1 < p := by have := hp.two_le; omega
  refine ⟨?_, ?_, ?_⟩
  · intro n _ f
    have hz : ∀ i : Fin n, ∃ z : ZMod p, ∀ a : Fin (p - 1), f (finProdFinEquiv (a, i)) ≠ z :=
      fun i => OMA.mo315973_avoid p (p - 1) hp1 _
    choose z hz using hz
    refine ⟨z, fun j => ?_⟩
    have hsum : (∑ k : Fin n, OMA.S_mo_315973.basisFamily p n j k * z k)
        = z (finProdFinEquiv.symm j).2 := by
      unfold OMA.S_mo_315973.basisFamily
      simp [Pi.single_apply]
    rw [hsum]
    have := hz (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact fun h => this h.symm
  · refine ⟨fun _ _ => 1, fun f => ?_⟩
    obtain ⟨z0, hz0⟩ := OMA.mo315973_avoid p (p - 1) hp1 f
    refine ⟨fun _ => z0, fun j => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact fun h => hz0 j h.symm
  · intro N hN v hv
    obtain ⟨z, hz⟩ := hv (fun j => v j 0 * ((j : ℕ) : ZMod p))
    have hlt : (z 0).val < N := lt_of_lt_of_le (ZMod.val_lt _) hN
    have := hz ⟨(z 0).val, hlt⟩
    apply this
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    rw [ZMod.natCast_zmod_val]
