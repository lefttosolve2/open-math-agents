import OMAStatements.S_mo_124261

open OMA.S_mo_124261

private theorem factorInverse {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    (factor R p)⁻¹ = factor R (p.1, p.2.1, !p.2.2) := by
  rcases p with ⟨w, j, bit⟩
  cases bit <;> simp [factor]

private theorem cert_exists {n r : ℕ} (R : Fin r → Word n) (v : FreeGroup (Fin n))
    (hv : v ∈ Subgroup.normalClosure (rels R)) :
    ∃ L : List (Factor n r), (L.map (factor R)).prod = v := by
  apply Subgroup.closure_induction (p := fun v _ => ∃ L : List (Factor n r),
    (L.map (factor R)).prod = v) _ _ _ _ hv
  · intro u hu
    obtain ⟨_, ⟨j, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hu
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    obtain ⟨w, rfl⟩ : ∃ w : Word n, FreeGroup.mk w = g := Quot.exists_rep g
    refine ⟨[(w, j, true)], ?_⟩
    simpa [factor, ← mul_assoc] using hg
  · exact ⟨[], rfl⟩
  · intro x y _ _ hx hy
    obtain ⟨L, rfl⟩ := hx
    obtain ⟨M, rfl⟩ := hy
    exact ⟨L ++ M, by simp [List.prod_append]⟩
  · intro x _ hx
    obtain ⟨L, rfl⟩ := hx
    refine ⟨(L.map (fun p => (p.1, p.2.1, !p.2.2))).reverse, ?_⟩
    simp only [List.map_reverse, List.map_map, List.prod_inv_reverse, Function.comp_def, factorInverse]

private theorem cert_sound {n r : ℕ} (R : Fin r → Word n) (L : List (Factor n r)) :
    PresentedGroup.mk (rels R) (L.map (factor R)).prod = 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h : PresentedGroup.mk (rels R) (FreeGroup.mk (R p.2.1)) = 1 :=
      PresentedGroup.one_of_mem ⟨p.2.1, rfl⟩
    rcases p with ⟨w, j, b⟩
    change PresentedGroup.mk (rels R) (FreeGroup.mk (R j)) = 1 at h
    simp only [List.map_cons, List.prod_cons, map_mul, ih, mul_one, factor]
    cases b <;> simp only [Prod.fst, Prod.snd, Bool.false_eq_true, if_false, if_true,
      map_mul, map_inv, h, inv_one, mul_one, mul_inv_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  let e := FreeGroup.lift (fun j => FreeGroup.mk (forward j))
  let π := PresentedGroup.mk (rels R)
  have hcomm (v : FreeGroup (Fin n)) : π (e v) = φ (π v) := by
    have heq : π.comp e = φ.toMonoidHom.comp π := by
      ext j
      simpa [e, π, PresentedGroup.of] using (hφ j).symm
    exact DFunLike.congr_fun heq v
  have hpre : ∃ w : Word n, π (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by
    obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective (rels R) (φ.symm (PresentedGroup.of i))
    obtain ⟨w, rfl⟩ : ∃ w : Word n, FreeGroup.mk w = v := Quot.exists_rep v
    exact ⟨w, hv⟩
  constructor
  · obtain ⟨w, hw⟩ := hpre
    have hv : e (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
      apply PresentedGroup.mk_eq_one_iff.mp
      change π (e (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1
      rw [map_mul, map_inv, hcomm, hw, MulEquiv.apply_symm_apply]
      exact mul_inv_cancel _
    obtain ⟨L, hL⟩ := cert_exists R _ hv
    refine ⟨Encodable.encode (w, L), ?_⟩
    have heq : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
        (FreeGroup.of i)⁻¹ = (L.map (factor R)).prod := hL.symm
    simp only [candidate, Encodable.encodek, heq, if_true, Option.isSome_some]
  · intro k w hk
    unfold candidate at hk
    generalize hd : (Encodable.decode k : Option (Word n × List (Factor n r))) = c at hk
    rcases c with _ | ⟨v, L⟩
    · simp at hk
    · dsimp only at hk
      split at hk
      next h =>
        injection hk with he
        subst v
        change e (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ = _ at h
        have hr := congrArg π h
        rw [map_mul, map_inv, hcomm, cert_sound] at hr
        apply φ.injective
        rw [MulEquiv.apply_symm_apply]
        exact eq_of_mul_inv_eq_one hr
      next _ => simp at hk
