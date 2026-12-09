import OMAStatements.S_mo_171629

namespace OMA.P_mo_171629

open OMA.S_mo_171629

/-! ## Part 1: Basic Frame and FrameHom Lemmas -/

private theorem frame_inf_comm (L : Frame) (a b : L.Carrier) :
    L.inf a b = L.inf b a :=
  L.le_antisymm
    (L.le_inf (L.inf_le_right a b) (L.inf_le_left a b))
    (L.le_inf (L.inf_le_right b a) (L.inf_le_left b a))

private theorem frame_inf_self (L : Frame) (a : L.Carrier) :
    L.inf a a = a :=
  L.le_antisymm (L.inf_le_left a a) (L.le_inf (L.le_refl a) (L.le_refl a))

private theorem frame_inf_le_inf (L : Frame) {a₁ a₂ b₁ b₂ : L.Carrier}
    (ha : L.le a₁ a₂) (hb : L.le b₁ b₂) :
    L.le (L.inf a₁ b₁) (L.inf a₂ b₂) :=
  L.le_inf (L.le_trans (L.inf_le_left a₁ b₁) ha) (L.le_trans (L.inf_le_right a₁ b₁) hb)

private theorem frame_sSup_empty (L : Frame) (f : Empty → L.Carrier) :
    L.sSup f = L.bot :=
  L.le_antisymm (L.sSup_le f L.bot fun e => Empty.elim e) (L.bot_le _)

private theorem frame_sSup_bot (L : Frame) {α : Type} (f : α → L.Carrier)
    (hf : ∀ x, f x = L.bot) : L.sSup f = L.bot :=
  L.le_antisymm
    (L.sSup_le f L.bot fun x => by rw [hf x]; exact L.le_refl L.bot)
    (L.bot_le _)

private theorem frameHom_map_bot {L M : Frame} (φ : FrameHom L M) :
    φ.toFun L.bot = M.bot := by
  have h1 : L.bot = L.sSup Empty.elim := (frame_sSup_empty L Empty.elim).symm
  rw [h1, φ.map_sSup]
  exact frame_sSup_empty M (fun e => φ.toFun (Empty.elim e))

private theorem frameHom_monotone {L M : Frame} (φ : FrameHom L M)
    {a b : L.Carrier} (h : L.le a b) : M.le (φ.toFun a) (φ.toFun b) := by
  have hinf : L.inf a b = a :=
    L.le_antisymm (L.inf_le_left a b) (L.le_inf (L.le_refl a) h)
  have hmap : M.inf (φ.toFun a) (φ.toFun b) = φ.toFun a := by
    rw [← φ.map_inf, hinf]
  rw [← hmap]
  exact M.inf_le_right (φ.toFun a) (φ.toFun b)

private theorem frameHom_ext {L M : Frame} {f g : FrameHom L M}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem nonDegenerate_of_hom {L M : Frame} (φ : FrameHom L M)
    (hM : NonDegenerate M) : NonDegenerate L := by
  intro hbot
  apply hM
  calc
    M.bot = φ.toFun L.bot := (frameHom_map_bot φ).symm
    _ = φ.toFun L.top := congrArg φ.toFun hbot
    _ = M.top := φ.map_top

/-! ## Part 2: The `C`-Ideal Frame Colimit (Constructive, Zero Choice) -/

private theorem cIdeal_ext {I : DirectedPoset} {S : FrameDirSys I}
    {U V : CIdeal S} (h : ∀ i a, U.mem i a ↔ V.mem i a) : U = V := by
  cases U
  cases V
  have hmem : _ = _ := funext fun i => funext fun a => propext (h i a)
  cases hmem
  rfl

/-- Compatibility residue `C`-ideal: elements `x` at index `m` whose meet with
`(k, d)` eventually lands in `W`. -/
private def cIdealResidue {I : DirectedPoset} (S : FrameDirSys I)
    (W : CIdeal S) (k : I.Idx) (d : (S.frm k).Carrier) : CIdeal S where
  mem m x := ∀ (n : I.Idx) (hkn : I.le k n) (hmn : I.le m n),
    W.mem n ((S.frm n).inf ((S.trans hkn).toFun d) ((S.trans hmn).toFun x))
  down {m x₁ x₂} hle hx n hkn hmn :=
    W.down
      (frame_inf_le_inf (S.frm n) ((S.frm n).le_refl _) (frameHom_monotone (S.trans hmn) hle))
      (hx n hkn hmn)
  compat {m m'} h x := by
    constructor
    · intro hx n hkn hmn
      rcases I.directed n m' with ⟨p, hnp, hm'p⟩
      have hkp : I.le k p := I.le_trans hkn hnp
      have hmp : I.le m p := I.le_trans hmn hnp
      have h1 : W.mem p ((S.frm p).inf ((S.trans hkp).toFun d)
          ((S.trans hm'p).toFun ((S.trans h).toFun x))) :=
        hx p hkp hm'p
      rw [S.trans_comp h hm'p x] at h1
      have h2 : (S.trans hnp).toFun
          ((S.frm n).inf ((S.trans hkn).toFun d) ((S.trans hmn).toFun x)) =
          (S.frm p).inf ((S.trans hkp).toFun d) ((S.trans hmp).toFun x) := by
        rw [(S.trans hnp).map_inf, S.trans_comp hkn hnp d, S.trans_comp hmn hnp x]
      exact (W.compat hnp _).mp (h2.symm ▸ h1)
    · intro hx n hkn hm'n
      have hmn : I.le m n := I.le_trans h hm'n
      rw [S.trans_comp h hm'n x]
      exact hx n hkn hmn
  join_closed m _ f hf n hkn hmn := by
    rw [(S.trans hmn).map_sSup]
    refine W.down ((S.frm n).inf_sSup ((S.trans hkn).toFun d) (fun t => (S.trans hmn).toFun (f t))) ?_
    exact W.join_closed n (fun t => (S.frm n).inf ((S.trans hkn).toFun d) ((S.trans hmn).toFun (f t)))
      (fun t => hf t n hkn hmn)

/-- Implication / Heyting quotient `U ⇒ W` in the `C`-ideal frame. -/
private def cIdealQuot {I : DirectedPoset} (S : FrameDirSys I)
    (U W : CIdeal S) : CIdeal S where
  mem m x := ∀ (k : I.Idx) (d : (S.frm k).Carrier),
    U.mem k d → (cIdealResidue S W k d).mem m x
  down hle hx k d hd := (cIdealResidue S W k d).down hle (hx k d hd)
  compat h x :=
    ⟨fun hx k d hd => ((cIdealResidue S W k d).compat h x).mp (hx k d hd),
     fun hx k d hd => ((cIdealResidue S W k d).compat h x).mpr (hx k d hd)⟩
  join_closed m _ f hf k d hd :=
    (cIdealResidue S W k d).join_closed m f (fun t => hf t k d hd)

private def cIdealTop {I : DirectedPoset} (S : FrameDirSys I) : CIdeal S where
  mem _ _ := True
  down _ _ := trivial
  compat _ _ := Iff.rfl
  join_closed _ _ _ _ := trivial

private def cIdealBot {I : DirectedPoset} (S : FrameDirSys I) : CIdeal S where
  mem i a := ∀ W : CIdeal S, W.mem i a
  down hle ha W := W.down hle (ha W)
  compat h a := ⟨fun ha W => (W.compat h a).mp (ha W), fun ha W => (W.compat h a).mpr (ha W)⟩
  join_closed i _ f hf W := W.join_closed i f (fun x => hf x W)

private def cIdealInf {I : DirectedPoset} (S : FrameDirSys I)
    (U V : CIdeal S) : CIdeal S where
  mem i a := U.mem i a ∧ V.mem i a
  down hle h := ⟨U.down hle h.1, V.down hle h.2⟩
  compat h a :=
    ⟨fun h' => ⟨(U.compat h a).mp h'.1, (V.compat h a).mp h'.2⟩,
     fun h' => ⟨(U.compat h a).mpr h'.1, (V.compat h a).mpr h'.2⟩⟩
  join_closed i _ f hf :=
    ⟨U.join_closed i f (fun x => (hf x).1), V.join_closed i f (fun x => (hf x).2)⟩

private def cIdealSup {I : DirectedPoset} (S : FrameDirSys I)
    {α : Type} (f : α → CIdeal S) : CIdeal S where
  mem i a := ∀ W : CIdeal S, (∀ x j b, (f x).mem j b → W.mem j b) → W.mem i a
  down hle ha W hW := W.down hle (ha W hW)
  compat h a :=
    ⟨fun ha W hW => (W.compat h a).mp (ha W hW),
     fun ha W hW => (W.compat h a).mpr (ha W hW)⟩
  join_closed i _ g hg W hW := W.join_closed i g (fun y => hg y W hW)

/-- The frame of `C`-ideals of `S`, serving as the strict colimit `lim_→ S` in `Frm`. -/
private def cIdealFrame {I : DirectedPoset} (S : FrameDirSys I) : Frame where
  Carrier := CIdeal S
  le U V := ∀ i a, U.mem i a → V.mem i a
  le_refl _ _ _ h := h
  le_trans h1 h2 i a ha := h2 i a (h1 i a ha)
  le_antisymm h1 h2 := cIdeal_ext fun i a => ⟨h1 i a, h2 i a⟩
  top := cIdealTop S
  le_top _ _ _ _ := trivial
  bot := cIdealBot S
  bot_le U i a ha := ha U
  inf := cIdealInf S
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf h1 h2 i a ha := ⟨h1 i a ha, h2 i a ha⟩
  sSup := cIdealSup S
  le_sSup _ x i a ha W hW := hW x i a ha
  sSup_le _ _ h i a ha := ha _ h
  inf_sSup U f i a ha := by
    let W := cIdealSup S (fun x => cIdealInf S U (f x))
    let R := cIdealQuot S U W
    have hle : ∀ x j b, (f x).mem j b → R.mem j b := by
      intro x j b hb k d hd n hkn hjn
      have hd' : U.mem n ((S.trans hkn).toFun d) := (U.compat hkn d).mpr hd
      have hb' : (f x).mem n ((S.trans hjn).toFun b) := ((f x).compat hjn b).mpr hb
      have hinf : (cIdealInf S U (f x)).mem n
          ((S.frm n).inf ((S.trans hkn).toFun d) ((S.trans hjn).toFun b)) :=
        ⟨U.down ((S.frm n).inf_le_left _ _) hd',
         (f x).down ((S.frm n).inf_le_right _ _) hb'⟩
      exact fun Z hZ => hZ x n _ hinf
    have hRa : R.mem i a := ha.2 R hle
    have hself := hRa i a ha.1 i (I.le_refl i) (I.le_refl i)
    rw [S.trans_refl i a, frame_inf_self (S.frm i) a] at hself
    exact hself

/-- Principal `C`-ideal generated by `a ∈ S.frm i`. -/
private def principalCIdeal {I : DirectedPoset} (S : FrameDirSys I)
    (i : I.Idx) (a : (S.frm i).Carrier) : CIdeal S where
  mem j b := ∀ W : CIdeal S, W.mem i a → W.mem j b
  down hle hb W hW := W.down hle (hb W hW)
  compat h b :=
    ⟨fun hb W hW => (W.compat h b).mp (hb W hW),
     fun hb W hW => (W.compat h b).mpr (hb W hW)⟩
  join_closed j _ f hf W hW := W.join_closed j f (fun x => hf x W hW)

private def colimLeg {I : DirectedPoset} (S : FrameDirSys I) (i : I.Idx) :
    FrameHom (S.frm i) (cIdealFrame S) where
  toFun a := principalCIdeal S i a
  map_top := by
    apply cIdeal_ext
    intro j b
    constructor
    · intro _; trivial
    · intro _ W hW
      rcases I.directed i j with ⟨k, hik, hjk⟩
      have htop : W.mem k (S.frm k).top := by
        have h1 := (W.compat hik (S.frm i).top).mpr hW
        rw [(S.trans hik).map_top] at h1
        exact h1
      have hbk : W.mem k ((S.trans hjk).toFun b) :=
        W.down ((S.frm k).le_top _) htop
      exact (W.compat hjk b).mp hbk
  map_inf a b := by
    apply cIdeal_ext
    intro j c
    constructor
    · intro hc
      exact ⟨fun W hWa => hc W (W.down ((S.frm i).inf_le_left a b) hWa),
             fun W hWb => hc W (W.down ((S.frm i).inf_le_right a b) hWb)⟩
    · intro ⟨hca, hcb⟩ W hWab
      let V₁ := cIdealResidue S W i a
      have hV₁b : V₁.mem i b := by
        intro n hin hin'
        have h1 : (S.frm n).inf ((S.trans hin).toFun a) ((S.trans hin').toFun b) =
            (S.trans hin).toFun ((S.frm i).inf a b) := by
          rw [(S.trans hin).map_inf]
        rw [h1]
        exact (W.compat hin _).mpr hWab
      have hV₁c : V₁.mem j c := hcb V₁ hV₁b
      let V₂ := cIdealResidue S W j c
      have hV₂a : V₂.mem i a := by
        intro n hjn hin
        rw [frame_inf_comm (S.frm n)]
        exact hV₁c n hin hjn
      have hV₂c : V₂.mem j c := hca V₂ hV₂a
      have hself := hV₂c j (I.le_refl j) (I.le_refl j)
      rw [S.trans_refl j c, frame_inf_self (S.frm j) c] at hself
      exact hself
  map_sSup f := by
    apply cIdeal_ext
    intro j c
    constructor
    · intro hc W hW
      have hWf : ∀ x, W.mem i (f x) :=
        fun x => hW x i (f x) (fun Z hZ => hZ)
      exact hc W (W.join_closed i f hWf)
    · intro hc W hWs
      exact hc W (fun x k b hb => hb W (W.down ((S.frm i).le_sSup f x) hWs))

private def colimCocone {I : DirectedPoset} (S : FrameDirSys I) :
    FrameCocone S (cIdealFrame S) where
  leg i := colimLeg S i
  comm h a := by
    apply cIdeal_ext
    intro k c
    constructor
    · intro hc W hW
      exact hc W ((W.compat h a).mpr hW)
    · intro hc W hW
      exact hc W ((W.compat h a).mp hW)

private theorem cIdeal_eq_sSup_principal {I : DirectedPoset} (S : FrameDirSys I)
    (U : CIdeal S) :
    U = (cIdealFrame S).sSup
      (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
        (colimLeg S p.1).toFun p.2.1) := by
  apply cIdeal_ext
  intro i a
  constructor
  · intro ha W hW
    exact hW ⟨i, ⟨a, ha⟩⟩ i a (fun Z hZ => hZ)
  · intro ha
    exact ha U (fun p j b hb => hb U p.2.2)

private theorem colimCocone_isColimit {I : DirectedPoset} (S : FrameDirSys I) :
    IsFrameColimit S (cIdealFrame S) (colimCocone S) := by
  intro M ψ
  let uFun : CIdeal S → M.Carrier := fun U =>
    M.sSup (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
      (ψ.leg p.1).toFun p.2.1)
  let u : FrameHom (cIdealFrame S) M :=
    { toFun := uFun
      map_top := by
        apply M.le_antisymm (M.le_top _)
        rcases I.nonempty with ⟨i₀⟩
        have hle : M.le ((ψ.leg i₀).toFun (S.frm i₀).top) (uFun (cIdealTop S)) :=
          M.le_sSup (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // (cIdealTop S).mem i a }) =>
            (ψ.leg p.1).toFun p.2.1) ⟨i₀, ⟨(S.frm i₀).top, trivial⟩⟩
        rw [(ψ.leg i₀).map_top] at hle
        exact hle
      map_inf := fun U V => by
        apply M.le_antisymm
        · refine M.le_inf ?_ ?_
          · refine M.sSup_le _ _ fun p => ?_
            exact M.le_sSup
              (fun q : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
                (ψ.leg q.1).toFun q.2.1) ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩
          · refine M.sSup_le _ _ fun p => ?_
            exact M.le_sSup
              (fun q : (Σ i : I.Idx, { a : (S.frm i).Carrier // V.mem i a }) =>
                (ψ.leg q.1).toFun q.2.1) ⟨p.1, ⟨p.2.1, p.2.2.2⟩⟩
        · have h1 : M.le (M.inf (uFun U) (uFun V))
              (M.sSup (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
                M.inf (uFun V) ((ψ.leg p.1).toFun p.2.1))) := by
            rw [frame_inf_comm M]
            exact M.inf_sSup (uFun V) _
          refine M.le_trans h1 (M.sSup_le _ _ fun p => ?_)
          have h2 : M.le (M.inf (uFun V) ((ψ.leg p.1).toFun p.2.1))
              (M.sSup (fun q : (Σ j : I.Idx, { b : (S.frm j).Carrier // V.mem j b }) =>
                M.inf ((ψ.leg p.1).toFun p.2.1) ((ψ.leg q.1).toFun q.2.1))) := by
            rw [frame_inf_comm M]
            exact M.inf_sSup ((ψ.leg p.1).toFun p.2.1) _
          refine M.le_trans h2 (M.sSup_le _ _ fun q => ?_)
          rcases I.directed p.1 q.1 with ⟨k, hpk, hqk⟩
          let c := (S.frm k).inf ((S.trans hpk).toFun p.2.1) ((S.trans hqk).toFun q.2.1)
          have hcU : U.mem k c :=
            U.down ((S.frm k).inf_le_left _ _) ((U.compat hpk p.2.1).mpr p.2.2)
          have hcV : V.mem k c :=
            V.down ((S.frm k).inf_le_right _ _) ((V.compat hqk q.2.1).mpr q.2.2)
          have heq : M.inf ((ψ.leg p.1).toFun p.2.1) ((ψ.leg q.1).toFun q.2.1) =
              (ψ.leg k).toFun c := by
            rw [← ψ.comm hpk p.2.1, ← ψ.comm hqk q.2.1, ← (ψ.leg k).map_inf]
          rw [heq]
          exact M.le_sSup
            (fun r : (Σ i : I.Idx, { a : (S.frm i).Carrier // (cIdealInf S U V).mem i a }) =>
              (ψ.leg r.1).toFun r.2.1) ⟨k, ⟨c, ⟨hcU, hcV⟩⟩⟩
      map_sSup := fun f => by
        apply M.le_antisymm
        · let b := M.sSup (fun x => uFun (f x))
          let W : CIdeal S :=
            { mem := fun i a => M.le ((ψ.leg i).toFun a) b
              down := fun hle ha => M.le_trans (frameHom_monotone (ψ.leg _) hle) ha
              compat := fun h a => by rw [ψ.comm h a]
              join_closed := fun i _ g hg => by
                rw [(ψ.leg i).map_sSup]
                exact M.sSup_le _ b hg }
          have hW : ∀ x j a, (f x).mem j a → W.mem j a := fun x j a ha =>
            M.le_trans
              (M.le_sSup
                (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // (f x).mem i a }) =>
                  (ψ.leg p.1).toFun p.2.1) ⟨j, ⟨a, ha⟩⟩)
              (M.le_sSup (fun x => uFun (f x)) x)
          exact M.sSup_le _ b fun p => p.2.2 W hW
        · refine M.sSup_le _ _ fun x => M.sSup_le _ _ fun p => ?_
          have hmem : (cIdealSup S f).mem p.1 p.2.1 := fun W hW => hW x p.1 p.2.1 p.2.2
          exact M.le_sSup
            (fun q : (Σ i : I.Idx, { a : (S.frm i).Carrier // (cIdealSup S f).mem i a }) =>
              (ψ.leg q.1).toFun q.2.1) ⟨p.1, ⟨p.2.1, hmem⟩⟩ }
  have hu_comm : ∀ (i : I.Idx) (a : (S.frm i).Carrier),
      u.toFun ((colimCocone S).leg i |>.toFun a) = (ψ.leg i).toFun a := by
    intro i a
    apply M.le_antisymm
    · let W : CIdeal S :=
        { mem := fun j c => M.le ((ψ.leg j).toFun c) ((ψ.leg i).toFun a)
          down := fun hle hc => M.le_trans (frameHom_monotone (ψ.leg _) hle) hc
          compat := fun h c => by rw [ψ.comm h c]
          join_closed := fun j _ g hg => by
            rw [(ψ.leg j).map_sSup]
            exact M.sSup_le _ _ hg }
      have hWa : W.mem i a := M.le_refl _
      exact M.sSup_le _ _ fun p => p.2.2 W hWa
    · exact M.le_sSup
        (fun p : (Σ j : I.Idx, { b : (S.frm j).Carrier // (principalCIdeal S i a).mem j b }) =>
          (ψ.leg p.1).toFun p.2.1) ⟨i, ⟨a, fun _ h => h⟩⟩
  refine ⟨u, hu_comm, ?_⟩
  intro v hv
  apply frameHom_ext
  intro U
  have hU := cIdeal_eq_sSup_principal S U
  calc
    v.toFun U
      = v.toFun ((cIdealFrame S).sSup
          (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
            (colimLeg S p.1).toFun p.2.1)) := congrArg v.toFun hU
    _ = M.sSup (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
          v.toFun ((colimLeg S p.1).toFun p.2.1)) := v.map_sSup _
    _ = M.sSup (fun p : (Σ i : I.Idx, { a : (S.frm i).Carrier // U.mem i a }) =>
          (ψ.leg p.1).toFun p.2.1) := by
            congr
            funext p
            exact hv p.1 p.2.1
    _ = u.toFun U := rfl

/-! ## Part 3: Non-Degeneracy Criteria -/

private theorem cIdealFrame_nonDegenerate_iff_cocone {I : DirectedPoset} (S : FrameDirSys I) :
    NonDegenerate (cIdealFrame S) ↔
      ∃ M : Frame, NonDegenerate M ∧ Nonempty (FrameCocone S M) := by
  constructor
  · intro hnd
    exact ⟨cIdealFrame S, hnd, ⟨colimCocone S⟩⟩
  · rintro ⟨M, hM, ⟨ψ⟩⟩
    rcases colimCocone_isColimit S M ψ with ⟨u, _, _⟩
    exact nonDegenerate_of_hom u hM

private theorem cIdealFrame_nonDegenerate_iff_cIdeal {I : DirectedPoset} (S : FrameDirSys I) :
    NonDegenerate (cIdealFrame S) ↔
      ¬ ∀ (i : I.Idx) (U : CIdeal S), U.mem i (S.frm i).top := by
  constructor
  · intro hnd hall
    apply hnd
    apply cIdeal_ext
    intro i a
    constructor
    · intro _; trivial
    · intro _ U
      exact U.down ((S.frm i).le_top a) (hall i U)
  · intro hnot heq
    apply hnot
    intro i U
    have heq' : cIdealBot S = cIdealTop S := heq
    have hmem : (cIdealBot S).mem i (S.frm i).top :=
      (congrArg (fun C : CIdeal S => C.mem i (S.frm i).top) heq').mpr trivial
    exact hmem U

private theorem dense_transitions_nonDegenerate {I : DirectedPoset} (S : FrameDirSys I)
    (hnd : ∀ i : I.Idx, NonDegenerate (S.frm i))
    (hdense : HasDenseTransitions S)
    (L : Frame) (κ : FrameCocone S L) (hcolim : IsFrameColimit S L κ) :
    NonDegenerate L := by
  let botIdeal : CIdeal S :=
    { mem := fun i a => a = (S.frm i).bot
      down := fun {i a b} hle hb =>
        (S.frm i).le_antisymm (hb ▸ hle) ((S.frm i).bot_le a)
      compat := fun {i j} h a =>
        ⟨fun ha => hdense h a ha,
         fun ha => by rw [ha]; exact frameHom_map_bot (S.trans h)⟩
      join_closed := fun i _ f hf => frame_sSup_bot (S.frm i) f hf }
  have hcolim_nd : NonDegenerate (cIdealFrame S) := by
    rw [cIdealFrame_nonDegenerate_iff_cIdeal]
    intro hall
    rcases I.nonempty with ⟨i₀⟩
    have htop : (S.frm i₀).top = (S.frm i₀).bot := hall i₀ botIdeal
    exact hnd i₀ htop.symm
  rcases hcolim (cIdealFrame S) (colimCocone S) with ⟨u, _, _⟩
  exact nonDegenerate_of_hom u hcolim_nd

/-! ## Part 4: Positive Witness (`denseNatSystem`) and Negative Witness (`tailNatSystem`) -/

private theorem denseNatSystem_vertices_nonDegenerate (n : Nat) :
    NonDegenerate (denseNatSystem.frm n) := by
  intro heq
  let z : Fin (2 ^ n) := ⟨0, Nat.pow_pos (by decide)⟩
  have hz : (denseNatSystem.frm n).bot z = (denseNatSystem.frm n).top z :=
    congrFun heq z
  exact hz.mpr trivial

private theorem denseNatSystem_dense : HasDenseTransitions denseNatSystem := by
  intro (n : Nat) (m : Nat) hnm U hU
  funext x
  apply propext
  constructor
  · intro hx
    have hpow : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hnm
    let y : Fin (2 ^ m) := ⟨x.1, Nat.lt_of_lt_of_le x.2 hpow⟩
    have hmod : (⟨y.1 % 2 ^ n, Nat.mod_lt y.1 (Nat.pow_pos (by decide))⟩ : Fin (2 ^ n)) = x :=
      Fin.ext (Nat.mod_eq_of_lt x.2)
    have hUy : ((denseNatSystem.trans hnm).toFun U) y = False := congrFun hU y
    have h1 : ((denseNatSystem.trans hnm).toFun U) y := by
      change U ⟨y.1 % 2 ^ n, Nat.mod_lt y.1 (Nat.pow_pos (by decide))⟩
      rw [hmod]
      exact hx
    exact hUy.mp h1
  · intro hf
    exact False.elim hf

private theorem tailNatSystem_vertices_nonDegenerate (n : Nat) :
    NonDegenerate (tailNatSystem.frm n) := by
  intro heq
  let z : { k : Nat // n ≤ k } := ⟨n, Nat.le_refl n⟩
  have hz : (tailNatSystem.frm n).bot z = (tailNatSystem.frm n).top z :=
    congrFun heq z
  exact hz.mpr trivial

private theorem tailNatSystem_colimit_degenerate (L : Frame) (κ : FrameCocone tailNatSystem L)
    (_ : IsFrameColimit tailNatSystem L κ) : ¬ NonDegenerate L := by
  intro hnd
  let i0 : natPoset.Idx := (0 : Nat)
  let f : Nat → (tailNatSystem.frm i0).Carrier := fun k x => x.1 = k
  have hsup_top : (tailNatSystem.frm i0).sSup f = (tailNatSystem.frm i0).top := by
    funext x
    apply propext
    exact ⟨fun _ => trivial, fun _ => ⟨x.1, rfl⟩⟩
  have hleg_bot : ∀ k : Nat, (κ.leg i0).toFun (f k) = L.bot := by
    intro k
    let ik : natPoset.Idx := (k + 1 : Nat)
    have h0k : natPoset.le i0 ik := Nat.zero_le (k + 1)
    have htrans_bot : (tailNatSystem.trans h0k).toFun (f k) = (tailNatSystem.frm ik).bot := by
      funext y
      apply propext
      constructor
      · intro hy
        have hlt : k < y.1 := y.2
        have hEq : y.1 = k := hy
        rw [hEq] at hlt
        exact Nat.lt_irrefl k hlt
      · intro hf
        exact False.elim hf
    calc
      (κ.leg i0).toFun (f k)
        = (κ.leg ik).toFun ((tailNatSystem.trans h0k).toFun (f k)) :=
            (κ.comm h0k (f k)).symm
      _ = (κ.leg ik).toFun (tailNatSystem.frm ik).bot :=
            congrArg (κ.leg ik).toFun htrans_bot
      _ = L.bot := frameHom_map_bot (κ.leg ik)
  have htop_bot : L.top = L.bot := by
    calc
      L.top = (κ.leg i0).toFun (tailNatSystem.frm i0).top := (κ.leg i0).map_top.symm
      _ = (κ.leg i0).toFun ((tailNatSystem.frm i0).sSup f) := congrArg (κ.leg i0).toFun hsup_top.symm
      _ = L.sSup (fun k => (κ.leg i0).toFun (f k)) := (κ.leg i0).map_sSup f
      _ = L.bot := frame_sSup_bot L (fun k => (κ.leg i0).toFun (f k)) hleg_bot
  exact hnd htop_bot.symm

end OMA.P_mo_171629

theorem OMA.solution : type_of% @OMA.S_mo_171629.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I S
    exact ⟨OMA.P_mo_171629.cIdealFrame S, OMA.P_mo_171629.colimCocone S,
      OMA.P_mo_171629.colimCocone_isColimit S,
      OMA.P_mo_171629.cIdealFrame_nonDegenerate_iff_cocone S,
      OMA.P_mo_171629.cIdealFrame_nonDegenerate_iff_cIdeal S⟩
  · intro I S hnd hdense L κ hcolim
    exact OMA.P_mo_171629.dense_transitions_nonDegenerate S hnd hdense L κ hcolim
  · refine ⟨OMA.P_mo_171629.denseNatSystem_vertices_nonDegenerate,
      OMA.P_mo_171629.denseNatSystem_dense, ?_⟩
    exact ⟨OMA.P_mo_171629.cIdealFrame OMA.S_mo_171629.denseNatSystem,
      OMA.P_mo_171629.colimCocone OMA.S_mo_171629.denseNatSystem,
      OMA.P_mo_171629.colimCocone_isColimit OMA.S_mo_171629.denseNatSystem,
      OMA.P_mo_171629.dense_transitions_nonDegenerate OMA.S_mo_171629.denseNatSystem
        OMA.P_mo_171629.denseNatSystem_vertices_nonDegenerate
        OMA.P_mo_171629.denseNatSystem_dense
        (OMA.P_mo_171629.cIdealFrame OMA.S_mo_171629.denseNatSystem)
        (OMA.P_mo_171629.colimCocone OMA.S_mo_171629.denseNatSystem)
        (OMA.P_mo_171629.colimCocone_isColimit OMA.S_mo_171629.denseNatSystem)⟩
  · exact ⟨OMA.P_mo_171629.tailNatSystem_vertices_nonDegenerate,
      OMA.P_mo_171629.tailNatSystem_colimit_degenerate⟩
