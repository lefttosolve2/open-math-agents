import OMAStatements.S_mo_277239

open OMA.S_mo_277239

instance mo277239_decLe : DecidableRel P.le := fun x y => by
  unfold P.le
  infer_instance

theorem mo277239_le_refl (x : P) : P.le x x := Or.inl rfl

theorem mo277239_le_trans {x y z : P} : P.le x y → P.le y z → P.le x z := by
  cases x <;> cases y <;> cases z <;> decide

theorem mo277239_cont_of_mono (f : P → P) (hf : ∀ x y, P.le x y → P.le (f x) (f y)) :
    Continuous f := by
  rw [continuous_def]
  intro U hU x hx y hxy
  exact hU (f x) hx (f y) (hf x y hxy)

theorem mo277239_mono_of_cont (m : P → P → P) (hm : Continuous (fun p : P × P => m p.1 p.2))
    {x y x' y' : P} (h1 : P.le x x') (h2 : P.le y y') : P.le (m x y) (m x' y') := by
  have hU : IsOpen {z : P | P.le (m x y) z} := fun a ha b hab => mo277239_le_trans ha hab
  have h := hm.isOpen_preimage _ hU
  rw [isOpen_prod_iff] at h
  obtain ⟨u, v, hu, hv, hxu, hyv, hsub⟩ := h x y (mo277239_le_refl _)
  exact hsub (Set.mk_mem_prod (hu x hxu x' h1) (hv y hyv y' h2))

theorem mo277239_homotopic (f g : C(P, P)) (h : ∀ x, P.le (f x) (g x)) : f.Homotopic g := by
  let H : unitInterval × P → P := fun p => if p.1 = 0 then f p.2 else g p.2
  have hc : Continuous H := by
    rw [continuous_def]
    intro U hU
    have hset : H ⁻¹' U = ((fun p : unitInterval × P => p.2) ⁻¹' (f ⁻¹' U)) ∪
        (((fun p : unitInterval × P => p.2) ⁻¹' (g ⁻¹' U)) ∩
          ((fun p : unitInterval × P => p.1) ⁻¹' {t | t ≠ 0})) := by
      ext ⟨t, x⟩
      by_cases ht : t = 0
      · simp only [H, ht, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          if_true, ne_eq, not_true_eq_false, and_false, or_false]
      · simp only [H, ht, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          if_false, ne_eq, not_false_eq_true, and_true]
        constructor
        · intro hg; exact Or.inr hg
        · rintro (hf | hg)
          · exact hU (f x) hf (g x) (h x)
          · exact hg
    rw [hset]
    refine IsOpen.union ?_ ?_
    · exact (hU.preimage f.continuous).preimage continuous_snd
    · exact ((hU.preimage g.continuous).preimage continuous_snd).inter
        ((isOpen_ne).preimage continuous_fst)
  exact ⟨{ toFun := fun p => H p
           continuous_toFun := hc
           map_zero_left := fun x => by simp [H]
           map_one_left := fun x => by simp [H] }⟩

theorem mo277239_contractible : ContractibleSpace P := by
  rw [contractible_iff_id_nullhomotopic]
  let g1 : C(P, P) := ⟨fun x => if x.rank < 2 then P.p2 else x,
    mo277239_cont_of_mono _ (by intro x y; cases x <;> cases y <;> decide)⟩
  let c : C(P, P) := ContinuousMap.const P P.p2
  have h1 : (ContinuousMap.id P).Homotopic g1 :=
    mo277239_homotopic _ _ (by intro x; cases x <;> decide)
  have h2 : c.Homotopic g1 :=
    mo277239_homotopic _ _ (by intro x; cases x <;> decide)
  exact ⟨P.p2, h1.trans h2.symm⟩

theorem mo277239_nounit (m : P → P → P) (hm : Continuous (fun p : P × P => m p.1 p.2))
    (e : P) (he : ∀ x : P, m e x = x ∧ m x e = x) : False := by
  cases e
  · have h1 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p4) (x' := P.p3) (y' := P.p4)
      (by decide) (mo277239_le_refl _)
    have h2 := mo277239_mono_of_cont m hm (x := P.p3) (y := P.p0) (x' := P.p3) (y' := P.p4)
      (mo277239_le_refl _) (by decide)
    rw [(he P.p4).1] at h1
    rw [(he P.p3).2] at h2
    revert h1 h2
    generalize m P.p3 P.p4 = z
    cases z <;> decide
  · have h1 := mo277239_mono_of_cont m hm (x := P.p1) (y := P.p4) (x' := P.p3) (y' := P.p4)
      (by decide) (mo277239_le_refl _)
    have h2 := mo277239_mono_of_cont m hm (x := P.p3) (y := P.p1) (x' := P.p3) (y' := P.p4)
      (mo277239_le_refl _) (by decide)
    rw [(he P.p4).1] at h1
    rw [(he P.p3).2] at h2
    revert h1 h2
    generalize m P.p3 P.p4 = z
    cases z <;> decide
  · have h1 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p2) (y' := P.p1)
      (by decide) (mo277239_le_refl _)
    have h2 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p0) (y' := P.p2)
      (mo277239_le_refl _) (by decide)
    rw [(he P.p1).1] at h1
    rw [(he P.p0).2] at h2
    revert h1 h2
    generalize m P.p0 P.p1 = z
    cases z <;> decide
  · have h1 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p3) (y' := P.p1)
      (by decide) (mo277239_le_refl _)
    have h2 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p0) (y' := P.p3)
      (mo277239_le_refl _) (by decide)
    rw [(he P.p1).1] at h1
    rw [(he P.p0).2] at h2
    revert h1 h2
    generalize m P.p0 P.p1 = z
    cases z <;> decide
  · have h1 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p4) (y' := P.p1)
      (by decide) (mo277239_le_refl _)
    have h2 := mo277239_mono_of_cont m hm (x := P.p0) (y := P.p1) (x' := P.p0) (y' := P.p4)
      (mo277239_le_refl _) (by decide)
    rw [(he P.p1).1] at h1
    rw [(he P.p0).2] at h2
    revert h1 h2
    generalize m P.p0 P.p1 = z
    cases z <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_277239.main := by
  refine ⟨mo277239_contractible, ?_⟩
  intro m hm e he
  exact mo277239_nounit m hm e he
