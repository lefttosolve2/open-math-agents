import OMAStatements.S_mo_419631
import Mathlib

/-! Number the m cosets of H by Fin m with H itself numbered 0; the action of G on the cosets becomes a
homomorphism ρ_H : G → Perm (Fin m), and H is the stabilizer of 0, so H ↦ ρ_H is injective. A homomorphism is
determined by its values on the generators, so there are at most (m!)^r of them. The images φ^k(H), k ≤ (m!)^r,
are (m!)^r + 1 subgroups of index m, so two coincide, and cancelling gives φ^n(H) = H with 0 < n ≤ (m!)^r. -/

namespace OMA.P_mo_419631

variable {G : Type} [Group G]

/-- A numbering of the cosets of `H` by `Fin m` that gives the coset `H` the number `0`. -/
noncomputable def cosetEquiv (H : Subgroup G) [H.FiniteIndex] (m : ℕ) (hm : 0 < m) (hH : H.index = m) :
    G ⧸ H ≃ Fin m :=
  ((Finite.equivFin (G ⧸ H)).trans (finCongr hH)).trans
    (Equiv.swap (((Finite.equivFin (G ⧸ H)).trans (finCongr hH)) (QuotientGroup.mk 1)) ⟨0, hm⟩)

lemma cosetEquiv_one (H : Subgroup G) [H.FiniteIndex] (m : ℕ) (hm : 0 < m) (hH : H.index = m) :
    cosetEquiv H m hm hH (QuotientGroup.mk 1) = ⟨0, hm⟩ := by
  simp only [cosetEquiv, Equiv.trans_apply, Equiv.swap_apply_left]

/-- The action of `G` on the cosets of `H`, read through the numbering. -/
noncomputable def rep (H : Subgroup G) [H.FiniteIndex] (m : ℕ) (hm : 0 < m) (hH : H.index = m) :
    G →* Equiv.Perm (Fin m) where
  toFun g := ((cosetEquiv H m hm hH).symm.trans (MulAction.toPerm g)).trans (cosetEquiv H m hm hH)
  map_one' := Equiv.ext fun x => by simp
  map_mul' a b := Equiv.ext fun x => by simp [mul_smul]

lemma rep_zero_iff (H : Subgroup G) [H.FiniteIndex] (m : ℕ) (hm : 0 < m) (hH : H.index = m) (g : G) :
    rep H m hm hH g ⟨0, hm⟩ = ⟨0, hm⟩ ↔ g ∈ H := by
  rw [← cosetEquiv_one H m hm hH]
  show cosetEquiv H m hm hH (g • (cosetEquiv H m hm hH).symm (cosetEquiv H m hm hH (QuotientGroup.mk 1))) =
    cosetEquiv H m hm hH (QuotientGroup.mk 1) ↔ g ∈ H
  rw [Equiv.symm_apply_apply, (cosetEquiv H m hm hH).injective.eq_iff, MulAction.Quotient.smul_mk,
    smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

lemma rep_inj (H K : Subgroup G) [H.FiniteIndex] [K.FiniteIndex] (m : ℕ) (hm : 0 < m) (hH : H.index = m)
    (hK : K.index = m) (h : rep H m hm hH = rep K m hm hK) : H = K := by
  ext g
  rw [← rep_zero_iff H m hm hH g, ← rep_zero_iff K m hm hK g, h]

end OMA.P_mo_419631

theorem OMA.solution : type_of% @OMA.S_mo_419631.main := by
  intro G _ S hS m hm
  classical
  have hfi : ∀ H : Subgroup G, H.index = m → H.FiniteIndex := fun H hH => ⟨by omega⟩
  let F : {H : Subgroup G | H.index = m} → (S → Equiv.Perm (Fin m)) := fun H s =>
    @OMA.P_mo_419631.rep G _ H.1 (hfi H.1 H.2) m hm H.2 s
  have hF : Function.Injective F := by
    intro H K hHK
    apply Subtype.ext
    apply @OMA.P_mo_419631.rep_inj G _ H.1 K.1 (hfi H.1 H.2) (hfi K.1 K.2) m hm H.2 K.2
    apply MonoidHom.eq_of_eqOn_dense hS
    intro s hs
    exact congrFun hHK ⟨s, hs⟩
  have hfinT : Finite {H : Subgroup G | H.index = m} := Finite.of_injective F hF
  have hcard : Nat.card {H : Subgroup G | H.index = m} ≤ (Nat.factorial m) ^ S.card := by
    calc Nat.card {H : Subgroup G | H.index = m} ≤ Nat.card (S → Equiv.Perm (Fin m)) :=
          Nat.card_le_card_of_injective F hF
      _ = (Nat.factorial m) ^ S.card := by
          first
            | rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
                Fintype.card_coe]
            | simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
                Fintype.card_coe]
            | simp [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm]
  refine ⟨Set.finite_coe_iff.mp hfinT, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact hcard
  · intro H hH φ
    let f : Fin ((Nat.factorial m) ^ S.card + 1) → {H : Subgroup G | H.index = m} := fun k =>
      ⟨H.map (φ ^ (k : ℕ)).toMonoidHom, (Subgroup.index_map_equiv (H := H) (φ ^ (k : ℕ))).trans hH⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have h1 := Nat.card_le_card_of_injective f hinj
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      omega
    simp only [Function.Injective, not_forall, _root_.not_imp] at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    have hmap : H.map (φ ^ (a : ℕ)).toMonoidHom = H.map (φ ^ (b : ℕ)).toMonoidHom :=
      congrArg Subtype.val hab
    have key : ∀ i j : ℕ, i < j → j ≤ (Nat.factorial m) ^ S.card →
        H.map (φ ^ i).toMonoidHom = H.map (φ ^ j).toMonoidHom →
        ∃ n : ℕ, 0 < n ∧ n ≤ (Nat.factorial m) ^ S.card ∧ H.map (φ ^ n).toMonoidHom = H := by
      intro i j hij hjN h
      refine ⟨j - i, by omega, by omega, ?_⟩
      have hsplit : (φ ^ j).toMonoidHom = (φ ^ i).toMonoidHom.comp (φ ^ (j - i)).toMonoidHom := by
        ext x
        simp only [MulEquiv.coe_toMonoidHom, MonoidHom.coe_comp, Function.comp_apply]
        rw [← MulAut.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
      rw [hsplit, ← Subgroup.map_map] at h
      exact (Subgroup.map_injective (f := (φ ^ i).toMonoidHom) (φ ^ i).injective h).symm
    have ha := a.isLt
    have hb := b.isLt
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact key a b hlt (by omega) hmap
    · exact key b a hlt (by omega) hmap.symm
