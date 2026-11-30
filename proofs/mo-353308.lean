import OMAStatements.S_mo_353308

open OMA.S_mo_353308

private theorem map_eq_iff_preserves_adj {n : ℕ} (p : Equiv.Perm (Fin n))
    (G H : SimpleGraph (Fin n)) :
    G.map p = H ↔ ∀ u v, G.Adj u v ↔ H.Adj (p u) (p v) := by
  let e := SimpleGraph.Iso.map p G
  constructor
  · rintro rfl
    intro u v
    exact (e.map_adj_iff (v := u) (w := v)).symm
  · intro h
    apply SimpleGraph.ext
    funext x y
    apply propext
    obtain ⟨u, rfl⟩ := p.surjective x
    obtain ⟨v, rfl⟩ := p.surjective y
    exact (e.map_adj_iff (v := u) (w := v)).trans (h u v)

private noncomputable abbrev relabelAction (n D : ℕ) : MulAction (Equiv.Perm (Fin n)) (Graphs n D) where
  smul p G := by
    classical
    let e := SimpleGraph.Iso.map p G.val
    have h : G.val.Connected ∧ G.val.maxDegree = D := G.property
    let _ : DecidableRel (G.val.map p).Adj := fun _ _ => Classical.propDecidable _
    exact ⟨G.val.map p, e.connected_iff.mp h.1, e.maxDegree_eq.symm.trans h.2⟩
  one_smul G := by
    apply Subtype.ext
    change G.val.map id = G.val
    exact SimpleGraph.map_id G.val
  mul_smul p q G := by
    apply Subtype.ext
    change G.val.map (p ∘ q) = (G.val.map q).map p
    exact (SimpleGraph.map_map G.val q p).symm

theorem OMA.solution : type_of% @OMA.S_mo_353308.main := by
  intro n D
  classical
  let P := Equiv.Perm (Fin n)
  let X := Graphs n D
  let _ : MulAction P X := relabelAction n D
  let _ : Fintype X := Fintype.ofFinite X
  let _ : ∀ p : P, Fintype (MulAction.fixedBy X p) := fun p => Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient P X) := Fintype.ofFinite _
  have horbit : isoRel n D = MulAction.orbitRel P X := by
    apply Setoid.ext
    intro G H
    change Nonempty (G.val ≃g H.val) ↔ MulAction.orbitRel P X G H
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨e⟩
      refine ⟨e.symm.toEquiv, Subtype.ext ?_⟩
      exact (map_eq_iff_preserves_adj e.symm.toEquiv H.val G.val).mpr
        fun u v => (e.symm.map_adj_iff (v := u) (w := v)).symm
    · rintro ⟨p, hp⟩
      have hmap : H.val.map p = G.val := congrArg Subtype.val hp
      have e : H.val ≃g G.val := by
        rw [← hmap]
        exact SimpleGraph.Iso.map p H.val
      exact ⟨e.symm⟩
  have hfix (p : P) : fixedCount D p = Fintype.card (MulAction.fixedBy X p) := by
    let s := Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      eligible D G ∧ ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)
    let e : MulAction.fixedBy X p ≃ (s : Type) :=
      { toFun := fun G => ⟨G.val.val, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, G.val.property,
            (map_eq_iff_preserves_adj p G.val.val G.val.val).mp
              (congrArg Subtype.val (MulAction.mem_fixedBy.mp G.property))⟩⟩
        invFun := fun G => by
          have hG := (Finset.mem_filter.mp G.property).2
          exact ⟨⟨G.val, hG.1⟩, MulAction.mem_fixedBy.mpr
            (Subtype.ext ((map_eq_iff_preserves_adj p G.val G.val).mpr hG.2))⟩
        left_inv := fun G => Subtype.ext (Subtype.ext rfl)
        right_inv := fun G => Subtype.ext rfl }
    change s.card = _
    rw [← Fintype.card_coe, ← Fintype.card_congr e]
  have hsum : (∑ p : P, fixedCount D p) =
      Fintype.card (MulAction.orbitRel.Quotient P X) * n.factorial := by
    simp_rw [hfix]
    rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group P X,
      Fintype.card_perm, Fintype.card_fin]
  rw [horbit, Nat.card_eq_fintype_card, hsum,
    Nat.mul_div_cancel _ (Nat.factorial_pos n)]
