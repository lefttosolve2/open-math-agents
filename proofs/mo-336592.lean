import OMAStatements.S_mo_336592

open Subgroup

private theorem normalizer_eq_of_maximal {G : Type} [Group G] [IsSimpleGroup G]
    {H : Subgroup G} (hH : IsCoatom H) (hne : H ≠ ⊥) : normalizer H = H := by
  by_contra h
  have htop := hH.lt_iff.mp (lt_of_le_of_ne le_normalizer (Ne.symm h))
  exact (normalizer_eq_top_iff.mp htop).eq_bot_or_eq_top.elim hne hH.ne_top

private theorem factors_not_conjugate {G : Type} [Group G] {A B : Subgroup G}
    (hne : A ≠ B) (hBA : ∀ g : G, ∃ b ∈ B, ∃ a ∈ A, b * a = g) (g : G) :
    A.map (MulAut.conj g) ≠ B := by
  obtain ⟨b, hb, a, ha, rfl⟩ := hBA g
  intro h
  have hA := mem_normalizer_iff_map_conj_eq.mp (le_normalizer ha)
  have hB := mem_normalizer_iff_map_conj_eq.mp (le_normalizer hb)
  have hcomp : (↑(MulAut.conj (b * a)) : G →* G) =
      (↑(MulAut.conj b) : G →* G).comp (MulAut.conj a) := by
    ext x
    change MulAut.conj (b * a) x = MulAut.conj b (MulAut.conj a x)
    rw [map_mul, MulAut.mul_apply]
  rw [hcomp, ← Subgroup.map_map, hA, ← hB] at h
  exact hne ((MulAut.conj b).mapSubgroup.injective h)

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hAB hcover
  have hsup : A ⊔ B = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    have hleA : A ≤ A ⊔ B := le_sup_left
    have hleB : B ≤ A ⊔ B := le_sup_right
    exact (A ⊔ B).mul_mem (hleA ha) (hleB hb)
  have hne : A ≠ B := by
    intro h
    subst B
    exact hA.ne_top (by simpa using hsup)
  have hNA := normalizer_eq_of_maximal hA (by
    intro h
    exact hB.ne_top (by simpa [h] using hsup))
  have hNB := normalizer_eq_of_maximal hB (by
    intro h
    exact hA.ne_top (by simpa [h] using hsup))
  have hBA (g : G) : ∃ b ∈ B, ∃ a ∈ A, b * a = g := by
    obtain ⟨a, ha, b, hb, hab⟩ := hAB g⁻¹
    exact ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, by
      simpa using (congrArg Inv.inv hab)⟩
  have hinfA : A ⊓ B < A := by
    refine lt_of_le_of_ne inf_le_left (fun h => hne ?_)
    have hle : A ≤ B := by rw [← h]; exact inf_le_right
    exact ((hA.le_iff_eq hB.ne_top).mp hle).symm
  have hinfB : A ⊓ B < B := by
    refine lt_of_le_of_ne inf_le_right (fun h => hne ?_)
    have hle : B ≤ A := by rw [← h]; exact inf_le_left
    exact (hB.le_iff_eq hA.ne_top).mp hle
  have hN : normalizer (A ⊓ B : Subgroup G) = A ⊓ B := by
    refine le_antisymm ?_ le_normalizer
    intro g hg
    have hfix := mem_normalizer_iff_map_conj_eq.mp hg
    let e := (MulAut.conj g).mapSubgroup
    have hmA := e.strictMono hinfA
    have hmB := e.strictMono hinfB
    change e (A ⊓ B) = A ⊓ B at hfix
    rw [hfix] at hmA hmB
    have hfixA : e A = A :=
      (hcover _ hmA (by simpa using e.strictMono hA.lt_top)).resolve_right
        (factors_not_conjugate hne hBA g)
    have hfixB : e B = B :=
      ((hcover _ hmB (by simpa using e.strictMono hB.lt_top)).symm).resolve_right
        (factors_not_conjugate hne.symm hAB g)
    have ha : g ∈ normalizer A := mem_normalizer_iff_map_conj_eq.mpr hfixA
    have hb : g ∈ normalizer B := mem_normalizer_iff_map_conj_eq.mpr hfixB
    rw [hNA] at ha
    rw [hNB] at hb
    exact ⟨ha, hb⟩
  refine ⟨hN, ?_⟩
  intro p hp hP
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hle⟩ := hP.exists_le_sylow
  let _ : Group.IsNilpotent ↥P := P.isPGroup'.isNilpotent
  have hlocal : normalizer ((A ⊓ B : Subgroup G).subgroupOf P) =
      (A ⊓ B : Subgroup G).subgroupOf P := by
    rw [← subgroupOf_normalizer_eq hle, hN]
  have htop := normalizerCondition_iff_only_full_group_self_normalizing.mp
    (Group.normalizerCondition_of_isNilpotent (G := ↥P)) _ hlocal
  exact ⟨P, le_antisymm (subgroupOf_eq_top.mp htop) hle⟩
