import OMAStatements.S_mo_491856

namespace OMA.P_mo_491856

open OMA.S_mo_491856

/-! ## Part 1: Full subcategory of bifibrant objects of a Quillen model category -/

/-- In a model category, any morphism having the LLP against all trivial
    fibrations is a cofibration (Quillen's retract argument). -/
private theorem cof_of_llp_trivFib (M : ModelCategory) {A B : M.Obj} (f : M.Hom A B)
    (hllp : ∀ {E F : M.Obj} (q : M.Hom E F), M.Fib q → M.W q → HasLLP M.toCat f q) :
    M.Cof f := by
  rcases M.factor_cof_trivFib f with ⟨Z, i, p, hpi, hi_cof, hp_fib, hp_w⟩
  rcases hllp p hp_fib hp_w i (M.id B) (by rw [hpi, M.id_comp]) with ⟨h, hhf, hph⟩
  have hret : IsRetract M.toCat f i :=
    ⟨M.id A, M.id A, h, p, M.id_comp (M.id A), hph,
      by rw [M.comp_id, hhf],
      by rw [M.comp_id, hpi]⟩
  exact M.cof_retract hret hi_cof

/-- Dual retract argument: any morphism having the RLP against all trivial
    cofibrations is a fibration. -/
private theorem fib_of_rlp_trivCof (M : ModelCategory) {X Y : M.Obj} (f : M.Hom X Y)
    (hrlp : ∀ {A B : M.Obj} (j : M.Hom A B), M.Cof j → M.W j → HasLLP M.toCat j f) :
    M.Fib f := by
  rcases M.factor_trivCof_fib f with ⟨Z, j, q, hqj, hj_cof, hj_w, hq_fib⟩
  rcases hrlp j hj_cof hj_w (M.id X) q (by rw [M.comp_id, hqj]) with ⟨h, hhj, hfh⟩
  have hret : IsRetract M.toCat f q :=
    ⟨j, h, M.id Y, M.id Y, hhj, M.id_comp (M.id Y),
      by rw [hqj, M.id_comp],
      by rw [hfh, M.id_comp]⟩
  exact M.fib_retract hret hq_fib

/-- If `X` is cofibrant, then `X + X` is cofibrant. -/
private theorem coprod_self_cofibrant (M : ModelCategory) {X : M.Obj}
    (hX : IsCofibrant M X) : IsCofibrant M (M.coprod X X) := by
  apply cof_of_llp_trivFib M (M.initHom (M.coprod X X))
  intro E F q hq_fib hq_w u v _
  have h0 : M.comp q u = M.comp (M.comp v M.inl) (M.initHom X) := by
    rw [M.initHom_uniq (M.comp q u), M.initHom_uniq (M.comp (M.comp v M.inl) (M.initHom X))]
  have h1 : M.comp q u = M.comp (M.comp v M.inr) (M.initHom X) := by
    rw [M.initHom_uniq (M.comp q u), M.initHom_uniq (M.comp (M.comp v M.inr) (M.initHom X))]
  rcases M.lift_cof_trivFib hX hq_fib hq_w u (M.comp v M.inl) h0 with ⟨k0, _, hqk0⟩
  rcases M.lift_cof_trivFib hX hq_fib hq_w u (M.comp v M.inr) h1 with ⟨k1, _, hqk1⟩
  refine ⟨M.coprodDesc k0 k1, ?_, ?_⟩
  · rw [M.initHom_uniq (M.comp (M.coprodDesc k0 k1) (M.initHom (M.coprod X X))), M.initHom_uniq u]
  · rw [M.coprodDesc_uniq (M.comp q (M.coprodDesc k0 k1)),
        M.comp_assoc, M.coprodDesc_inl, hqk0,
        M.comp_assoc, M.coprodDesc_inr, hqk1,
        ← M.coprodDesc_uniq v]

/-- If `X` is cofibrant, then `inl : X -> X + X` is a cofibration. -/
private theorem inl_cof (M : ModelCategory) {X : M.Obj} (hX : IsCofibrant M X) :
    M.Cof (M.inl (X := X) (Y := X)) := by
  apply cof_of_llp_trivFib M M.inl
  intro E F q hq_fib hq_w u v huv
  have h1 : M.comp q (M.initHom E) = M.comp (M.comp v M.inr) (M.initHom X) := by
    rw [M.initHom_uniq (M.comp q (M.initHom E)),
        M.initHom_uniq (M.comp (M.comp v M.inr) (M.initHom X))]
  rcases M.lift_cof_trivFib hX hq_fib hq_w (M.initHom E) (M.comp v M.inr) h1 with ⟨k1, _, hqk1⟩
  refine ⟨M.coprodDesc u k1, M.coprodDesc_inl u k1, ?_⟩
  rw [M.coprodDesc_uniq (M.comp q (M.coprodDesc u k1)),
      M.comp_assoc, M.coprodDesc_inl, huv,
      M.comp_assoc, M.coprodDesc_inr, hqk1,
      ← M.coprodDesc_uniq v]

/-- If `X` is cofibrant, then `inr : X -> X + X` is a cofibration. -/
private theorem inr_cof (M : ModelCategory) {X : M.Obj} (hX : IsCofibrant M X) :
    M.Cof (M.inr (X := X) (Y := X)) := by
  apply cof_of_llp_trivFib M M.inr
  intro E F q hq_fib hq_w u v huv
  have h0 : M.comp q (M.initHom E) = M.comp (M.comp v M.inl) (M.initHom X) := by
    rw [M.initHom_uniq (M.comp q (M.initHom E)),
        M.initHom_uniq (M.comp (M.comp v M.inl) (M.initHom X))]
  rcases M.lift_cof_trivFib hX hq_fib hq_w (M.initHom E) (M.comp v M.inl) h0 with ⟨k0, _, hqk0⟩
  refine ⟨M.coprodDesc k0 u, M.coprodDesc_inr k0 u, ?_⟩
  rw [M.coprodDesc_uniq (M.comp q (M.coprodDesc k0 u)),
      M.comp_assoc, M.coprodDesc_inl, hqk0,
      M.comp_assoc, M.coprodDesc_inr, huv,
      ← M.coprodDesc_uniq v]

/-- If `Y` is fibrant, then `Y x Y` is fibrant. -/
private theorem prod_self_fibrant (M : ModelCategory) {Y : M.Obj}
    (hY : IsFibrant M Y) : IsFibrant M (M.prod Y Y) := by
  apply fib_of_rlp_trivCof M (M.termHom (M.prod Y Y))
  intro A B j hj_cof hj_w u v _
  have h0 : M.comp (M.termHom Y) (M.comp M.fst u) = M.comp v j := by
    rw [M.termHom_uniq (M.comp (M.termHom Y) (M.comp M.fst u)), M.termHom_uniq (M.comp v j)]
  have h1 : M.comp (M.termHom Y) (M.comp M.snd u) = M.comp v j := by
    rw [M.termHom_uniq (M.comp (M.termHom Y) (M.comp M.snd u)), M.termHom_uniq (M.comp v j)]
  rcases M.lift_trivCof_fib hj_cof hj_w hY (M.comp M.fst u) v h0 with ⟨k0, hk0j, _⟩
  rcases M.lift_trivCof_fib hj_cof hj_w hY (M.comp M.snd u) v h1 with ⟨k1, hk1j, _⟩
  refine ⟨M.prodLift k0 k1, ?_, ?_⟩
  · rw [M.prodLift_uniq (M.comp (M.prodLift k0 k1) j),
        ← M.comp_assoc, M.fst_prodLift, hk0j,
        ← M.comp_assoc, M.snd_prodLift, hk1j,
        ← M.prodLift_uniq u]
  · rw [M.termHom_uniq (M.comp (M.termHom (M.prod Y Y)) (M.prodLift k0 k1)), M.termHom_uniq v]

/-- If `Y` is fibrant, then `fst : Y x Y -> Y` is a fibration. -/
private theorem fst_fib (M : ModelCategory) {Y : M.Obj} (hY : IsFibrant M Y) :
    M.Fib (M.fst (X := Y) (Y := Y)) := by
  apply fib_of_rlp_trivCof M M.fst
  intro A B j hj_cof hj_w u v huv
  have h1 : M.comp (M.termHom Y) (M.comp M.snd u) = M.comp (M.termHom B) j := by
    rw [M.termHom_uniq (M.comp (M.termHom Y) (M.comp M.snd u)),
        M.termHom_uniq (M.comp (M.termHom B) j)]
  rcases M.lift_trivCof_fib hj_cof hj_w hY (M.comp M.snd u) (M.termHom B) h1 with ⟨k1, hk1j, _⟩
  refine ⟨M.prodLift v k1, ?_, M.fst_prodLift v k1⟩
  rw [M.prodLift_uniq (M.comp (M.prodLift v k1) j),
      ← M.comp_assoc, M.fst_prodLift, ← huv,
      ← M.comp_assoc, M.snd_prodLift, hk1j,
      ← M.prodLift_uniq u]

/-- If `Y` is fibrant, then `snd : Y x Y -> Y` is a fibration. -/
private theorem snd_fib (M : ModelCategory) {Y : M.Obj} (hY : IsFibrant M Y) :
    M.Fib (M.snd (X := Y) (Y := Y)) := by
  apply fib_of_rlp_trivCof M M.snd
  intro A B j hj_cof hj_w u v huv
  have h0 : M.comp (M.termHom Y) (M.comp M.fst u) = M.comp (M.termHom B) j := by
    rw [M.termHom_uniq (M.comp (M.termHom Y) (M.comp M.fst u)),
        M.termHom_uniq (M.comp (M.termHom B) j)]
  rcases M.lift_trivCof_fib hj_cof hj_w hY (M.comp M.fst u) (M.termHom B) h0 with ⟨k0, hk0j, _⟩
  refine ⟨M.prodLift k0 v, ?_, M.snd_prodLift k0 v⟩
  rw [M.prodLift_uniq (M.comp (M.prodLift k0 v) j),
      ← M.comp_assoc, M.fst_prodLift, hk0j,
      ← M.comp_assoc, M.snd_prodLift, ← huv,
      ← M.prodLift_uniq u]

/-- The full subcategory of bifibrant objects of any Quillen model category
    satisfies `IsBifibrantCat`. -/
private theorem model_bifibrant_isBifibrantCat (M : ModelCategory) :
    IsBifibrantCat (bifibrantSubcat M)
      (fun f => M.W f) (fun f => M.Cof f) (fun f => M.Fib f) where
  w_id X := M.w_id X.1
  w_comp hf hg := M.w_comp hf hg
  w_of_comp_left hg hgf := M.w_of_comp_left hg hgf
  w_of_comp_right hf hgf := M.w_of_comp_right hf hgf
  w_retract hret hg := M.w_retract hret hg
  lift_trivCof_fib hi_cof hi_w hp_fib := M.lift_trivCof_fib hi_cof hi_w hp_fib
  factor_cof_trivFib {X Y} f := by
    rcases M.factor_cof_trivFib f with ⟨Z, i, p, hpi, hi_cof, hp_fib, hp_w⟩
    have hZ_cof : IsCofibrant M Z := by
      have h := M.cof_comp X.2.1 hi_cof
      rwa [M.initHom_uniq (M.comp i (M.initHom X.1))] at h
    have hZ_fib : IsFibrant M Z := by
      have h := M.fib_comp hp_fib Y.2.2
      rwa [M.termHom_uniq (M.comp (M.termHom Y.1) p)] at h
    exact ⟨⟨Z, hZ_cof, hZ_fib⟩, i, p, hpi, hi_cof, hp_fib, hp_w⟩
  factor_trivCof_fib {X Y} f := by
    rcases M.factor_trivCof_fib f with ⟨Z, i, p, hpi, hi_cof, hi_w, hp_fib⟩
    have hZ_cof : IsCofibrant M Z := by
      have h := M.cof_comp X.2.1 hi_cof
      rwa [M.initHom_uniq (M.comp i (M.initHom X.1))] at h
    have hZ_fib : IsFibrant M Z := by
      have h := M.fib_comp hp_fib Y.2.2
      rwa [M.termHom_uniq (M.comp (M.termHom Y.1) p)] at h
    exact ⟨⟨Z, hZ_cof, hZ_fib⟩, i, p, hpi, hi_cof, hi_w, hp_fib⟩
  cofibrant_section {X Y} p hp_fib hp_w := by
    have hcomm : M.comp p (M.initHom X.1) = M.comp (M.id Y.1) (M.initHom Y.1) := by
      rw [M.initHom_uniq (M.comp p (M.initHom X.1)),
          M.initHom_uniq (M.comp (M.id Y.1) (M.initHom Y.1))]
    rcases M.lift_cof_trivFib Y.2.1 hp_fib hp_w (M.initHom X.1) (M.id Y.1) hcomm with ⟨s, _, hps⟩
    exact ⟨s, hps⟩
  fibrant_retraction {X Y} i hi_cof hi_w := by
    have hcomm : M.comp (M.termHom X.1) (M.id X.1) = M.comp (M.termHom Y.1) i := by
      rw [M.termHom_uniq (M.comp (M.termHom X.1) (M.id X.1)),
          M.termHom_uniq (M.comp (M.termHom Y.1) i)]
    rcases M.lift_trivCof_fib hi_cof hi_w X.2.2 (M.id X.1) (M.termHom Y.1) hcomm with ⟨r, hri, _⟩
    exact ⟨r, hri⟩
  has_cyl X := by
    let codiag : M.Hom (M.coprod X.1 X.1) X.1 := M.coprodDesc (M.id X.1) (M.id X.1)
    rcases M.factor_cof_trivFib codiag with ⟨I, i, p, hpi, hi_cof, hp_fib, hp_w⟩
    have hI_cof : IsCofibrant M I := by
      have h := M.cof_comp (coprod_self_cofibrant M X.2.1) hi_cof
      rwa [M.initHom_uniq (M.comp i (M.initHom (M.coprod X.1 X.1)))] at h
    have hI_fib : IsFibrant M I := by
      have h := M.fib_comp hp_fib X.2.2
      rwa [M.termHom_uniq (M.comp (M.termHom X.1) p)] at h
    let Iobj : BifibrantObj M := ⟨I, hI_cof, hI_fib⟩
    have hp_i0 : M.comp p (M.comp i M.inl) = M.id X.1 := by
      rw [← M.comp_assoc, hpi, M.coprodDesc_inl]
    have hp_i1 : M.comp p (M.comp i M.inr) = M.id X.1 := by
      rw [← M.comp_assoc, hpi, M.coprodDesc_inr]
    have hi0_cof : M.Cof (M.comp i M.inl) := M.cof_comp (inl_cof M X.2.1) hi_cof
    have hi1_cof : M.Cof (M.comp i M.inr) := M.cof_comp (inr_cof M X.2.1) hi_cof
    have hi0_w : M.W (M.comp i M.inl) := M.w_of_comp_left hp_w (by rw [hp_i0]; exact M.w_id X.1)
    have hi1_w : M.W (M.comp i M.inr) := M.w_of_comp_left hp_w (by rw [hp_i1]; exact M.w_id X.1)
    refine ⟨{
      cyl := Iobj
      i0 := M.comp i M.inl
      i1 := M.comp i M.inr
      p := p
      p_i0 := hp_i0
      p_i1 := hp_i1
      i0_cof := hi0_cof
      i0_w := hi0_w
      i1_cof := hi1_cof
      i1_w := hi1_w
      p_fib := hp_fib
      p_w := hp_w
      joint_llp := ?_
    }⟩
    refine fun {E B : BifibrantObj M} (q : M.Hom E.1 B.1) hq_fib hq_w (u0 u1 : M.Hom X.1 E.1) (v : M.Hom I B.1) h0 h1 => ?_
    have h0' : M.comp q u0 = M.comp v (M.comp i M.inl) := h0
    have h1' : M.comp q u1 = M.comp v (M.comp i M.inr) := h1
    have hsq : M.comp q (M.coprodDesc u0 u1) = M.comp v i := by
      rw [M.coprodDesc_uniq (M.comp q (M.coprodDesc u0 u1)),
          M.comp_assoc, M.coprodDesc_inl, h0',
          M.comp_assoc, M.coprodDesc_inr, h1',
          ← M.comp_assoc, ← M.comp_assoc, ← M.coprodDesc_uniq (M.comp v i)]
    rcases M.lift_cof_trivFib hi_cof hq_fib hq_w (M.coprodDesc u0 u1) v hsq with ⟨h, hhi, hqh⟩
    refine ⟨h, ?_, ?_, hqh⟩
    · change M.comp h (M.comp i M.inl) = u0
      rw [← M.comp_assoc, hhi, M.coprodDesc_inl]
    · change M.comp h (M.comp i M.inr) = u1
      rw [← M.comp_assoc, hhi, M.coprodDesc_inr]
  has_path Y := by
    let diag : M.Hom Y.1 (M.prod Y.1 Y.1) := M.prodLift (M.id Y.1) (M.id Y.1)
    rcases M.factor_trivCof_fib diag with ⟨P, s, q, hqs, hs_cof, hs_w, hq_fib⟩
    have hP_cof : IsCofibrant M P := by
      have h := M.cof_comp Y.2.1 hs_cof
      rwa [M.initHom_uniq (M.comp s (M.initHom Y.1))] at h
    have hP_fib : IsFibrant M P := by
      have h := M.fib_comp hq_fib (prod_self_fibrant M Y.2.2)
      rwa [M.termHom_uniq (M.comp (M.termHom (M.prod Y.1 Y.1)) q)] at h
    let Pobj : BifibrantObj M := ⟨P, hP_cof, hP_fib⟩
    have hd0_s : M.comp (M.comp M.fst q) s = M.id Y.1 := by
      rw [M.comp_assoc, hqs, M.fst_prodLift]
    have hd1_s : M.comp (M.comp M.snd q) s = M.id Y.1 := by
      rw [M.comp_assoc, hqs, M.snd_prodLift]
    have hd0_fib : M.Fib (M.comp M.fst q) := M.fib_comp hq_fib (fst_fib M Y.2.2)
    have hd1_fib : M.Fib (M.comp M.snd q) := M.fib_comp hq_fib (snd_fib M Y.2.2)
    have hd0_w : M.W (M.comp M.fst q) := M.w_of_comp_right hs_w (by rw [hd0_s]; exact M.w_id Y.1)
    have hd1_w : M.W (M.comp M.snd q) := M.w_of_comp_right hs_w (by rw [hd1_s]; exact M.w_id Y.1)
    refine ⟨{
      path := Pobj
      s := s
      d0 := M.comp M.fst q
      d1 := M.comp M.snd q
      d0_s := hd0_s
      d1_s := hd1_s
      s_cof := hs_cof
      s_w := hs_w
      d0_fib := hd0_fib
      d0_w := hd0_w
      d1_fib := hd1_fib
      d1_w := hd1_w
      joint_rlp := ?_
    }⟩
    refine fun {A B : BifibrantObj M} (j : M.Hom A.1 B.1) hj_cof hj_w (u : M.Hom A.1 P) (v0 v1 : M.Hom B.1 Y.1) h0 h1 => ?_
    have h0' : M.comp (M.comp M.fst q) u = M.comp v0 j := h0
    have h1' : M.comp (M.comp M.snd q) u = M.comp v1 j := h1
    have hsq : M.comp q u = M.comp (M.prodLift v0 v1) j := by
      calc
        M.comp q u = M.prodLift (M.comp M.fst (M.comp q u)) (M.comp M.snd (M.comp q u)) :=
          M.prodLift_uniq (M.comp q u)
        _ = M.prodLift (M.comp v0 j) (M.comp v1 j) := by
          rw [← M.comp_assoc, h0', ← M.comp_assoc, h1']
        _ = M.prodLift (M.comp M.fst (M.comp (M.prodLift v0 v1) j))
              (M.comp M.snd (M.comp (M.prodLift v0 v1) j)) := by
          rw [← M.comp_assoc, M.fst_prodLift, ← M.comp_assoc, M.snd_prodLift]
        _ = M.comp (M.prodLift v0 v1) j :=
          (M.prodLift_uniq (M.comp (M.prodLift v0 v1) j)).symm
    rcases M.lift_trivCof_fib hj_cof hj_w hq_fib u (M.prodLift v0 v1) hsq with ⟨h, hhj, hqh⟩
    refine ⟨h, hhj, ?_, ?_⟩
    · change M.comp (M.comp M.fst q) h = v0
      rw [M.comp_assoc, hqh, M.fst_prodLift]
    · change M.comp (M.comp M.snd q) h = v1
      rw [M.comp_assoc, hqh, M.snd_prodLift]

/-! ## Part 2: Homotopy equivalence relations, coincidence, and congruence -/

section Bifibrant

variable {C : Cat} {W Cof Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}

/-- Swapping `i0` and `i1` of a cylinder object yields another cylinder object. -/
private def cylSwap {X : C.Obj} (I : CylObj C W Cof Fib X) : CylObj C W Cof Fib X where
  cyl := I.cyl
  i0 := I.i1
  i1 := I.i0
  p := I.p
  p_i0 := I.p_i1
  p_i1 := I.p_i0
  i0_cof := I.i1_cof
  i0_w := I.i1_w
  i1_cof := I.i0_cof
  i1_w := I.i0_w
  p_fib := I.p_fib
  p_w := I.p_w
  joint_llp q hq_fib hq_w u0 u1 v h0 h1 := by
    rcases I.joint_llp q hq_fib hq_w u1 u0 v h1 h0 with ⟨h, hh1, hh0, hqh⟩
    exact ⟨h, hh0, hh1, hqh⟩

/-- Any left homotopy yields a right homotopy using any chosen path object of `Y`. -/
private theorem left_to_right_via {X Y : C.Obj} {f g : C.Hom X Y}
    (hL : LeftHomotopy C W Cof Fib f g) (P : PathObj C W Cof Fib Y) :
    ∃ K : C.Hom X P.path, C.comp P.d0 K = f ∧ C.comp P.d1 K = g := by
  rcases hL with ⟨I, H, hH0, hH1⟩
  have h0 : C.comp P.d0 (C.comp P.s f) = C.comp (C.comp f I.p) I.i0 := by
    rw [← C.comp_assoc, P.d0_s, C.id_comp, C.comp_assoc, I.p_i0, C.comp_id]
  have h1 : C.comp P.d1 (C.comp P.s f) = C.comp H I.i0 := by
    rw [← C.comp_assoc, P.d1_s, C.id_comp, hH0]
  rcases P.joint_rlp I.i0 I.i0_cof I.i0_w (C.comp P.s f) (C.comp f I.p) H h0 h1 with
    ⟨L, _, hLd0, hLd1⟩
  refine ⟨C.comp L I.i1, ?_, ?_⟩
  · rw [← C.comp_assoc, hLd0, C.comp_assoc, I.p_i1, C.comp_id]
  · rw [← C.comp_assoc, hLd1, hH1]

/-- Any right homotopy yields a left homotopy using any chosen cylinder object of `X`. -/
private theorem right_to_left_via {X Y : C.Obj} {f g : C.Hom X Y}
    (hR : RightHomotopy C W Cof Fib f g) (I : CylObj C W Cof Fib X) :
    ∃ H : C.Hom I.cyl Y, C.comp H I.i0 = f ∧ C.comp H I.i1 = g := by
  rcases hR with ⟨P, K, hK0, hK1⟩
  have h0 : C.comp P.d0 (C.comp P.s f) = C.comp (C.comp f I.p) I.i0 := by
    rw [← C.comp_assoc, P.d0_s, C.id_comp, C.comp_assoc, I.p_i0, C.comp_id]
  have h1 : C.comp P.d0 K = C.comp (C.comp f I.p) I.i1 := by
    rw [hK0, C.comp_assoc, I.p_i1, C.comp_id]
  rcases I.joint_llp P.d0 P.d0_fib P.d0_w (C.comp P.s f) K (C.comp f I.p) h0 h1 with
    ⟨L, hLi0, hLi1, _⟩
  refine ⟨C.comp P.d1 L, ?_, ?_⟩
  · rw [C.comp_assoc, hLi0, ← C.comp_assoc, P.d1_s, C.id_comp]
  · rw [C.comp_assoc, hLi1, hK1]

/-- Left homotopy and right homotopy coincide in any bifibrant category. -/
private theorem left_iff_right (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    (f g : C.Hom X Y) :
    LeftHomotopy C W Cof Fib f g ↔ RightHomotopy C W Cof Fib f g := by
  constructor
  · intro hL
    exact (hB.has_path Y).elim fun P =>
      let ⟨K, h0, h1⟩ := left_to_right_via hL P
      ⟨P, K, h0, h1⟩
  · intro hR
    exact (hB.has_cyl X).elim fun I =>
      let ⟨H, h0, h1⟩ := right_to_left_via hR I
      ⟨I, H, h0, h1⟩

private theorem left_refl (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    (f : C.Hom X Y) : LeftHomotopy C W Cof Fib f f :=
  (hB.has_cyl X).elim fun I =>
    ⟨I, C.comp f I.p,
      by rw [C.comp_assoc, I.p_i0, C.comp_id],
      by rw [C.comp_assoc, I.p_i1, C.comp_id]⟩

private theorem left_symm {X Y : C.Obj} {f g : C.Hom X Y}
    (h : LeftHomotopy C W Cof Fib f g) : LeftHomotopy C W Cof Fib g f := by
  rcases h with ⟨I, H, h0, h1⟩
  exact ⟨cylSwap I, H, h1, h0⟩

/-- Transitivity via cylinder-vs-path lifting (no pushouts required). -/
private theorem left_trans (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    {f g h : C.Hom X Y}
    (hfg : LeftHomotopy C W Cof Fib f g) (hgh : LeftHomotopy C W Cof Fib g h) :
    LeftHomotopy C W Cof Fib f h := by
  rcases (left_iff_right hB f g).mp hfg with ⟨P, K1, hK10, hK11⟩
  rcases hgh with ⟨I, H2, hH20, hH21⟩
  have h0 : C.comp P.d0 K1 = C.comp (C.comp f I.p) I.i0 := by
    rw [hK10, C.comp_assoc, I.p_i0, C.comp_id]
  have h1 : C.comp P.d1 K1 = C.comp H2 I.i0 := by
    rw [hK11, hH20]
  rcases P.joint_rlp I.i0 I.i0_cof I.i0_w K1 (C.comp f I.p) H2 h0 h1 with
    ⟨L, _, hLd0, hLd1⟩
  apply (left_iff_right hB f h).mpr
  refine ⟨P, C.comp L I.i1, ?_, ?_⟩
  · rw [← C.comp_assoc, hLd0, C.comp_assoc, I.p_i1, C.comp_id]
  · rw [← C.comp_assoc, hLd1, hH21]

private theorem left_equiv (hB : IsBifibrantCat C W Cof Fib) (X Y : C.Obj) :
    Equivalence (@LeftHomotopy C W Cof Fib X Y) where
  refl := left_refl hB
  symm := left_symm
  trans := left_trans hB

private theorem right_equiv (hB : IsBifibrantCat C W Cof Fib) (X Y : C.Obj) :
    Equivalence (@RightHomotopy C W Cof Fib X Y) where
  refl f := (left_iff_right hB f f).mp (left_refl hB f)
  symm h := (left_iff_right hB _ _).mp (left_symm ((left_iff_right hB _ _).mpr h))
  trans h1 h2 := (left_iff_right hB _ _).mp
    (left_trans hB ((left_iff_right hB _ _).mpr h1) ((left_iff_right hB _ _).mpr h2))

private theorem left_comp_left {X Y Z : C.Obj} (k : C.Hom Y Z) {f g : C.Hom X Y}
    (h : LeftHomotopy C W Cof Fib f g) :
    LeftHomotopy C W Cof Fib (C.comp k f) (C.comp k g) := by
  rcases h with ⟨I, H, h0, h1⟩
  exact ⟨I, C.comp k H, by rw [C.comp_assoc, h0], by rw [C.comp_assoc, h1]⟩

private theorem left_comp_right (hB : IsBifibrantCat C W Cof Fib) {X Y Z : C.Obj}
    {f g : C.Hom Y Z} (h : LeftHomotopy C W Cof Fib f g) (l : C.Hom X Y) :
    LeftHomotopy C W Cof Fib (C.comp f l) (C.comp g l) := by
  rcases (left_iff_right hB f g).mp h with ⟨P, K, h0, h1⟩
  apply (left_iff_right hB _ _).mpr
  exact ⟨P, C.comp K l, by rw [← C.comp_assoc, h0], by rw [← C.comp_assoc, h1]⟩

/-! ## Part 3: Quotient category, Whitehead's theorem, and localization -/

/-- Exactness of `Quot` for an equivalence relation. -/
private theorem quot_mk_eq_iff (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    (f g : C.Hom X Y) :
    (Quot.mk (@LeftHomotopy C W Cof Fib X Y) f = Quot.mk _ g) ↔
      LeftHomotopy C W Cof Fib f g := by
  constructor
  · intro heq
    have hLift : Quot.lift (fun x => LeftHomotopy C W Cof Fib f x)
        (fun _ _ h => propext
          ⟨fun h1 => left_trans hB h1 h, fun h2 => left_trans hB h2 (left_symm h)⟩)
        (Quot.mk _ f) := left_refl hB f
    rw [heq] at hLift
    exact hLift
  · exact Quot.sound

/-- Well-defined composition on homotopy classes of morphisms. -/
private def mkQuotientCatStruct (hB : IsBifibrantCat C W Cof Fib) :
    QuotientCatStruct C W Cof Fib where
  comp {X Y Z} qg qf :=
    Quot.lift
      (fun g => Quot.lift
        (fun f => Quot.mk (@LeftHomotopy C W Cof Fib X Z) (C.comp g f))
        (fun _ _ hf => Quot.sound (left_comp_left g hf))
        qf)
      (fun _ _ hg => Quot.inductionOn qf fun f => Quot.sound (left_comp_right hB hg f))
      qg
  comp_mk _ _ := rfl
  id_comp qf := Quot.inductionOn qf (fun f => by show Quot.mk _ (C.comp (C.id _) f) = _; rw [C.id_comp])
  comp_id qf := Quot.inductionOn qf (fun f => by show Quot.mk _ (C.comp f (C.id _)) = _; rw [C.comp_id])
  comp_assoc qh qg qf :=
    Quot.inductionOn qh fun h =>
      Quot.inductionOn qg fun g =>
        Quot.inductionOn qf fun f => by
          show Quot.mk _ (C.comp (C.comp h g) f) = Quot.mk _ (C.comp h (C.comp g f))
          rw [C.comp_assoc]

/-- Weak equivalences are invariant under homotopy. -/
private theorem w_of_leftHomotopy (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    {f g : C.Hom X Y} (hfg : LeftHomotopy C W Cof Fib f g) (hf : W f) : W g := by
  rcases hfg with ⟨I, H, h0, h1⟩
  have hH : W H := hB.w_of_comp_right I.i0_w (by rw [h0]; exact hf)
  rw [← h1]
  exact hB.w_comp I.i1_w hH

/-- Every trivial cofibration becomes an isomorphism in the homotopy category. -/
private theorem trivCof_iso (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    (i : C.Hom X Y) (hi_cof : Cof i) (hi_w : W i) :
    IsIso (mkQuotientCatStruct hB).toCat ((mkQuotientCatStruct hB).quotientFunctor.map i) := by
  rcases hB.fibrant_retraction i hi_cof hi_w with ⟨r, hri⟩
  refine ⟨Quot.mk _ r, ?_, ?_⟩
  · change (mkQuotientCatStruct hB).comp (Quot.mk _ r) (Quot.mk _ i) = Quot.mk _ (C.id X)
    rw [(mkQuotientCatStruct hB).comp_mk, hri]
  · change (mkQuotientCatStruct hB).comp (Quot.mk _ i) (Quot.mk _ r) = Quot.mk _ (C.id Y)
    rw [(mkQuotientCatStruct hB).comp_mk]
    apply Quot.sound
    apply (left_iff_right hB _ _).mpr
    exact (hB.has_path Y).elim fun P => by
      have h0 : C.comp P.d0 (C.comp P.s i) = C.comp (C.comp i r) i := by
        rw [← C.comp_assoc, P.d0_s, C.id_comp, C.comp_assoc, hri, C.comp_id]
      have h1 : C.comp P.d1 (C.comp P.s i) = C.comp (C.id Y) i := by
        rw [← C.comp_assoc, P.d1_s, C.id_comp]
      rcases P.joint_rlp i hi_cof hi_w (C.comp P.s i) (C.comp i r) (C.id Y) h0 h1 with
        ⟨K, _, hK0, hK1⟩
      exact ⟨P, K, hK0, hK1⟩

/-- Every trivial fibration becomes an isomorphism in the homotopy category. -/
private theorem trivFib_iso (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj}
    (p : C.Hom X Y) (hp_fib : Fib p) (hp_w : W p) :
    IsIso (mkQuotientCatStruct hB).toCat ((mkQuotientCatStruct hB).quotientFunctor.map p) := by
  rcases hB.cofibrant_section p hp_fib hp_w with ⟨s, hps⟩
  refine ⟨Quot.mk _ s, ?_, ?_⟩
  · change (mkQuotientCatStruct hB).comp (Quot.mk _ s) (Quot.mk _ p) = Quot.mk _ (C.id X)
    rw [(mkQuotientCatStruct hB).comp_mk]
    apply Quot.sound
    exact (hB.has_cyl X).elim fun I => by
      have h0 : C.comp p (C.comp s p) = C.comp (C.comp p I.p) I.i0 := by
        rw [← C.comp_assoc, hps, C.id_comp, C.comp_assoc, I.p_i0, C.comp_id]
      have h1 : C.comp p (C.id X) = C.comp (C.comp p I.p) I.i1 := by
        rw [C.comp_id, C.comp_assoc, I.p_i1, C.comp_id]
      rcases I.joint_llp p hp_fib hp_w (C.comp s p) (C.id X) (C.comp p I.p) h0 h1 with
        ⟨H, hH0, hH1, _⟩
      exact ⟨I, H, hH0, hH1⟩
  · change (mkQuotientCatStruct hB).comp (Quot.mk _ p) (Quot.mk _ s) = Quot.mk _ (C.id Y)
    rw [(mkQuotientCatStruct hB).comp_mk, hps]

/-- Composition of isomorphisms in any category is an isomorphism. -/
private theorem isIso_comp {D : Cat} {X Y Z : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z}
    (hf : IsIso D f) (hg : IsIso D g) : IsIso D (D.comp g f) := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hg with ⟨gi, hgi1, hgi2⟩
  refine ⟨D.comp fi gi, ?_, ?_⟩
  · rw [D.comp_assoc, ← D.comp_assoc gi g f, hgi1, D.id_comp, hfi1]
  · rw [D.comp_assoc, ← D.comp_assoc f fi gi, hfi2, D.id_comp, hgi2]

/-- If `f` and `g ∘ f` are isomorphisms, then `g` is an isomorphism. -/
private theorem isIso_of_comp_right {D : Cat} {X Y Z : D.Obj} {f : D.Hom X Y} {g : D.Hom Y Z}
    (hf : IsIso D f) (hgf : IsIso D (D.comp g f)) : IsIso D g := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hgf with ⟨h, hh1, hh2⟩
  refine ⟨D.comp f h, ?_, ?_⟩
  · calc
      D.comp (D.comp f h) g = D.comp (D.comp (D.comp f h) g) (D.id Y) := (D.comp_id _).symm
      _ = D.comp (D.comp (D.comp f h) g) (D.comp f fi) := by rw [hfi2]
      _ = D.comp (D.comp f (D.comp h g)) (D.comp f fi) := by rw [D.comp_assoc f h g]
      _ = D.comp f (D.comp (D.comp h g) (D.comp f fi)) := D.comp_assoc _ _ _
      _ = D.comp f (D.comp (D.comp (D.comp h g) f) fi) := by rw [← D.comp_assoc (D.comp h g) f fi]
      _ = D.comp f (D.comp (D.comp h (D.comp g f)) fi) := by rw [D.comp_assoc h g f]
      _ = D.comp f (D.comp (D.id X) fi) := by rw [hh1]
      _ = D.comp f fi := by rw [D.id_comp]
      _ = D.id Y := hfi2
  · rw [← D.comp_assoc, hh2]

/-- Whitehead's theorem for bifibrant categories: `f` is a weak equivalence iff
    its homotopy class is an isomorphism in `C / ~`. -/
private theorem whitehead (hB : IsBifibrantCat C W Cof Fib) {X Y : C.Obj} (f : C.Hom X Y) :
    W f ↔ IsIso (mkQuotientCatStruct hB).toCat ((mkQuotientCatStruct hB).quotientFunctor.map f) := by
  let S := mkQuotientCatStruct hB
  constructor
  · intro hf
    rcases hB.factor_cof_trivFib f with ⟨Z, i, p, hpi, hi_cof, hp_fib, hp_w⟩
    have hi_w : W i := hB.w_of_comp_left hp_w (by rw [hpi]; exact hf)
    have hIso := isIso_comp (trivCof_iso hB i hi_cof hi_w) (trivFib_iso hB p hp_fib hp_w)
    rw [← S.quotientFunctor.map_comp, hpi] at hIso
    exact hIso
  · intro hiso
    rcases hB.factor_trivCof_fib f with ⟨Z, i, p, hpi, hi_cof, hi_w, hp_fib⟩
    have hi_iso := trivCof_iso hB i hi_cof hi_w
    have hpi_iso : IsIso S.toCat (S.toCat.comp (S.quotientFunctor.map p) (S.quotientFunctor.map i)) := by
      rw [← S.quotientFunctor.map_comp, hpi]
      exact hiso
    have hp_iso : IsIso S.toCat (S.quotientFunctor.map p) := isIso_of_comp_right hi_iso hpi_iso
    rcases hp_iso with ⟨qs, hsp_q, hps_q⟩
    change Quot (@LeftHomotopy C W Cof Fib Y Z) at qs
    have hp_w : W p := Quot.inductionOn qs (fun (s : C.Hom Y Z) hsp hps => by
      have hsp' : Quot.mk (@LeftHomotopy C W Cof Fib Z Z) (C.comp s p) = Quot.mk _ (C.id Z) := by
        simpa [QuotientCatStruct.toCat, QuotientCatStruct.quotientFunctor, S.comp_mk] using hsp
      have hps' : Quot.mk (@LeftHomotopy C W Cof Fib Y Y) (C.comp p s) = Quot.mk _ (C.id Y) := by
        simpa [QuotientCatStruct.toCat, QuotientCatStruct.quotientFunctor, S.comp_mk] using hps
      have hsp_h : LeftHomotopy C W Cof Fib (C.comp s p) (C.id Z) :=
        (quot_mk_eq_iff hB _ _).mp hsp'
      have hps_h : LeftHomotopy C W Cof Fib (C.comp p s) (C.id Y) :=
        (quot_mk_eq_iff hB _ _).mp hps'
      rcases hps_h with ⟨I, H, hH0, hH1⟩
      rcases hB.lift_trivCof_fib I.i0_cof I.i0_w hp_fib s H hH0.symm with ⟨Ht, hHt0, hpHt⟩
      let s' : C.Hom Y Z := C.comp Ht I.i1
      have hps' : C.comp p s' = C.id Y := by
        show C.comp p (C.comp Ht I.i1) = C.id Y
        rw [← C.comp_assoc, hpHt, hH1]
      have hs_s' : LeftHomotopy C W Cof Fib s s' := ⟨I, Ht, hHt0, rfl⟩
      have hs'p_id : LeftHomotopy C W Cof Fib (C.id Z) (C.comp s' p) :=
        left_trans hB (left_symm hsp_h) (left_comp_right hB hs_s' p)
      have hs'p_w : W (C.comp s' p) := w_of_leftHomotopy hB hs'p_id (hB.w_id Z)
      have hret : IsRetract C p (C.comp s' p) :=
        ⟨C.id Z, C.id Z, s', p,
          C.id_comp (C.id Z), hps',
          by rw [C.comp_id],
          by rw [C.comp_id, ← C.comp_assoc, hps', C.id_comp]⟩
      exact hB.w_retract hret hs'p_w) hsp_q hps_q
    rw [← hpi]
    exact hB.w_comp hi_w hp_w

/-- Any functor inverting `W` sends left-homotopic morphisms to equal morphisms. -/
private theorem functor_inverts_respects_left {D : Cat} (F : Functor C D)
    (hF : Inverts C W F) {X Y : C.Obj} {f g : C.Hom X Y}
    (hfg : LeftHomotopy C W Cof Fib f g) : F.map f = F.map g := by
  rcases hfg with ⟨I, H, h0, h1⟩
  rcases hF I.p I.p_w with ⟨pi, hpi_left, _⟩
  have heq : D.comp (F.map I.p) (F.map I.i0) = D.comp (F.map I.p) (F.map I.i1) := by
    rw [← F.map_comp, ← F.map_comp, I.p_i0, I.p_i1]
  have hi01 : F.map I.i0 = F.map I.i1 := by
    calc
      F.map I.i0 = D.comp (D.id _) (F.map I.i0) := (D.id_comp _).symm
      _ = D.comp (D.comp pi (F.map I.p)) (F.map I.i0) := by rw [hpi_left]
      _ = D.comp pi (D.comp (F.map I.p) (F.map I.i0)) := D.comp_assoc _ _ _
      _ = D.comp pi (D.comp (F.map I.p) (F.map I.i1)) := by rw [heq]
      _ = D.comp (D.comp pi (F.map I.p)) (F.map I.i1) := (D.comp_assoc _ _ _).symm
      _ = D.comp (D.id _) (F.map I.i1) := by rw [hpi_left]
      _ = F.map I.i1 := D.id_comp _
  rw [← h0, ← h1, F.map_comp, F.map_comp, hi01]

/-- Exact categorical localization theorem: `Q : C -> C / ~` is `C[W^{-1}]`. -/
private theorem quotient_isLocalization (hB : IsBifibrantCat C W Cof Fib) :
    IsLocalization C W (mkQuotientCatStruct hB).toCat
      (mkQuotientCatStruct hB).quotientFunctor := by
  let S := mkQuotientCatStruct hB
  refine ⟨?_, ?_⟩
  · intro X Y w hw
    exact (whitehead hB w).mp hw
  · intro D F hF
    let Fbar : Functor S.toCat D := {
      obj := F.obj
      map := fun q => Quot.lift F.map (fun _ _ h => functor_inverts_respects_left F hF h) q
      map_id := fun X => F.map_id X
      map_comp := fun {X Y Z : C.Obj} (qg : Quot _) (qf : Quot _) =>
        Quot.inductionOn qg fun g => Quot.inductionOn qf fun f => F.map_comp g f
    }
    have hcomp : Functor.comp Fbar S.quotientFunctor = F := by
      cases F with
      | mk Fobj Fmap Fid Fcomp =>
        rfl
    refine ⟨Fbar, hcomp, ?_⟩
    intro G hG
    have hEq : Functor.comp G S.quotientFunctor = Functor.comp Fbar S.quotientFunctor :=
      hG.trans hcomp.symm
    cases G with
    | mk Gobj Gmap Gid Gcomp =>
      have hObj : Gobj = F.obj := congrArg Functor.obj hEq
      subst hObj
      have hMap : @Gmap = @Fbar.map := by
        funext X Y q
        refine Quot.inductionOn q fun f => ?_
        have hEqMap :
            (fun {A B : C.Obj} (m : C.Hom A B) => @Gmap A B (Quot.mk _ m)) =
            (fun {A B : C.Obj} (m : C.Hom A B) => @Fbar.map A B (Quot.mk _ m)) := by
          injection hEq
        exact congrFun (congrFun (congrFun hEqMap X) Y) f
      cases hMap
      rfl

end Bifibrant

private theorem main_proof : type_of% @OMA.S_mo_491856.main := by
  refine ⟨model_bifibrant_isBifibrantCat, ?_⟩
  intro C W Cof Fib hB
  refine ⟨?_, ?_⟩
  · intro X Y
    exact ⟨left_equiv hB X Y, right_equiv hB X Y, left_iff_right hB⟩
  · exact ⟨mkQuotientCatStruct hB, whitehead hB, quotient_isLocalization hB⟩

end OMA.P_mo_491856

theorem OMA.solution : type_of% @OMA.S_mo_491856.main :=
  OMA.P_mo_491856.main_proof
