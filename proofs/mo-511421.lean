import OMAStatements.S_mo_511421
open OMA.S_mo_511421 Set

theorem OMA.solution : type_of% @OMA.S_mo_511421.main := by
  constructor
  · intro A _ _ c K ne comp cont sep
    have ok (n) : (stage c K n).Nonempty ∧ IsCompact (stage c K n) := by
      induction n with
      | zero => exact ⟨ne, comp⟩
      | succ n ih =>
        obtain ⟨x, hx, eq⟩ := ih.2.exists_sInf_image_eq ih.1 (cont n).continuousOn
        exact ⟨⟨x,hx,eq.symm⟩, ih.2.inter_right (isClosed_eq (cont n) continuous_const)⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (stage c K) (fun _ => inter_subset_left) (fun n => (ok n).1) comp
      (fun n => (ok n).2.isClosed)
    rw [mem_iInter] at hx
    refine ⟨x,hx, fun y hy => sep y x ?_⟩
    intro n
    exact (hy (n+1)).2.trans (hx (n+1)).2.symm
  · rintro G X _ _ _ _ _ _ _ _ p q F free start finish nontrivial ⟨s, orbit, inv⟩
    choose r hr using orbit
    have cr : Continuous r := by
      rw [continuous_iff_isClosed]
      intro B hB
      have eq : r ⁻¹' B = Prod.fst ''
          ({z : X × G | z.2 • z.1 = s z.1} ∩ Prod.snd ⁻¹' B) := by
        ext x
        constructor
        · intro hx
          exact ⟨(x, r x), ⟨hr x, hx⟩, rfl⟩
        · rintro ⟨⟨y,g⟩,⟨he,hg⟩,rfl⟩
          have h : g • y = s y := he
          have e : r y = g := free y ((hr y).trans h.symm)
          change r y ∈ B
          rw [e]
          exact hg
      rw [eq]
      exact isClosedMap_fst_of_compactSpace _
        ((isClosed_eq (continuous_snd.smul continuous_fst)
          (s.continuous.comp continuous_fst)).inter (hB.preimage continuous_snd))
    have law (g : G) : r (g • p) * g = r p := by
      apply free p
      change (r (g • p) * g) • p = r p • p
      rw [mul_smul, hr, inv, hr]
    apply nontrivial ((r q)⁻¹ * r p)
    refine ⟨{ toFun := fun z => (r (F z))⁻¹ * r p
              continuous_toFun := (cr.comp F.continuous).inv.mul continuous_const
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro g
      change (r (F (0,g)))⁻¹ * r p = g
      rw [start, inv_mul_eq_iff_eq_mul]
      exact (law g).symm
    · intro g
      change (r (F (1,g)))⁻¹ * r p = _
      rw [finish]
      rfl
