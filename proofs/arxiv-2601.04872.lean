import OMAStatements.S_arxiv_2601_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  change Nat.card (Γ ⧸ H) = Nat.card (J ⧸ (H ⊓ J).subgroupOf J)
  let φ : J ⧸ (H ⊓ J).subgroupOf J →* Γ ⧸ H :=
    QuotientGroup.lift ((H ⊓ J).subgroupOf J) ((QuotientGroup.mk' H).comp J.subtype) fun j hj => by
      change (j.1 : Γ ⧸ H) = 1
      rw [QuotientGroup.eq_one_iff]
      exact hj.1
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    refine QuotientGroup.induction_on q (fun j hj => ?_) hq
    change (j.1 : Γ ⧸ H) = 1 at hj
    rw [QuotientGroup.eq_one_iff] at hj
    change (j : J ⧸ (H ⊓ J).subgroupOf J) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨hj, j.2⟩
  have hφsurj : Function.Surjective φ := by
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    obtain ⟨h, hh⟩ := hsurj (g : Γ ⧸ J)
    have hmem : h.1⁻¹ * g ∈ J := QuotientGroup.eq.mp hh
    refine ⟨QuotientGroup.mk' ((H ⊓ J).subgroupOf J) ⟨h.1⁻¹ * g, hmem⟩, ?_⟩
    change QuotientGroup.mk' H (h.1⁻¹ * g) = QuotientGroup.mk' H g
    rw [map_mul, map_inv]
    have h1 : QuotientGroup.mk' H h.1 = 1 := (QuotientGroup.eq_one_iff h.1).mpr h.2
    rw [h1, inv_one, one_mul]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hφsurj⟩).symm
