import OMAStatements.S_mo_264294

namespace OMA.P_mo_264294

open OMA.S_mo_264294

/-! ### Helper lemmas for the simplicial isomorphism `N(Tw(C)) ≅ Tw(N(C))` -/

private theorem nerveSimplex_ext {C : SmallCat} {n : Nat} {F G : NerveSimplex C n}
    (hobj : ∀ i, F.obj i = G.obj i)
    (hmap : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      HEq (F.map hij) (G.map hij)) : F = G := by
  cases F with | mk objF mapF _ _ =>
  cases G with | mk objG mapG _ _ =>
  have ho : objF = objG := funext hobj
  subst ho
  congr
  funext i j hij
  exact eq_of_heq (hmap i j hij)

/-- Bridge morphism `(G.obj a).src → (G.obj b).tgt` induced by an `n`-simplex `G` in `Tw(C)`. -/
private def twBridge {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    (a b : Fin (n + 1)) : C.Hom (G.obj a).src (G.obj b).tgt :=
  if h : a.val ≤ b.val then
    C.comp (G.obj a).mor (G.map h).v
  else
    C.comp (G.map (Nat.le_of_not_le h)).u (G.obj b).mor

private theorem twBridge_eq_right {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    {a b : Fin (n + 1)} (h : a.val ≤ b.val) :
    twBridge G a b = C.comp (G.obj a).mor (G.map h).v := by
  dsimp [twBridge]
  rw [dif_pos h]

private theorem twBridge_eq_left {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    {a b : Fin (n + 1)} (h : b.val ≤ a.val) :
    twBridge G a b = C.comp (G.map h).u (G.obj b).mor := by
  dsimp [twBridge]
  by_cases hab : a.val ≤ b.val
  · have heq : a = b := Fin.ext (Nat.le_antisymm hab h)
    subst heq
    rw [dif_pos hab, G.map_id]
    dsimp [twArrCat]
    rw [C.comp_id, C.id_comp]
  · rw [dif_neg hab]

private theorem twBridge_diag {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    (a : Fin (n + 1)) : twBridge G a a = (G.obj a).mor := by
  rw [twBridge_eq_right G (Nat.le_refl a.val), G.map_id]
  dsimp [twArrCat]
  exact C.comp_id _

private theorem twBridge_precomp {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    {a2 a1 : Fin (n + 1)} (h21 : a2.val ≤ a1.val) (b : Fin (n + 1)) :
    C.comp (G.map h21).u (twBridge G a2 b) = twBridge G a1 b := by
  by_cases h1b : a1.val ≤ b.val
  · have h2b : a2.val ≤ b.val := Nat.le_trans h21 h1b
    rw [twBridge_eq_right G h2b, twBridge_eq_right G h1b]
    have hcomp := congrArg TwHom.v (G.map_comp h21 h1b)
    dsimp [twArrCat] at hcomp
    rw [hcomp, ← C.comp_assoc, ← C.comp_assoc, (G.map h21).comm]
  · have hb1 : b.val ≤ a1.val := Nat.le_of_not_le h1b
    rw [twBridge_eq_left G hb1]
    by_cases h2b : a2.val ≤ b.val
    · rw [twBridge_eq_right G h2b]
      have hcomp := congrArg TwHom.u (G.map_comp h2b hb1)
      dsimp [twArrCat] at hcomp
      rw [hcomp, C.comp_assoc, ← C.comp_assoc (G.map h2b).u, (G.map h2b).comm]
    · have hb2 : b.val ≤ a2.val := Nat.le_of_not_le h2b
      rw [twBridge_eq_left G hb2]
      have hcomp := congrArg TwHom.u (G.map_comp hb2 h21)
      dsimp [twArrCat] at hcomp
      rw [← C.comp_assoc, ← hcomp]

private theorem twBridge_postcomp {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    (a : Fin (n + 1)) {b1 b2 : Fin (n + 1)} (h12 : b1.val ≤ b2.val) :
    C.comp (twBridge G a b1) (G.map h12).v = twBridge G a b2 := by
  by_cases hab1 : a.val ≤ b1.val
  · have hab2 : a.val ≤ b2.val := Nat.le_trans hab1 h12
    rw [twBridge_eq_right G hab1, twBridge_eq_right G hab2]
    have hcomp := congrArg TwHom.v (G.map_comp hab1 h12)
    dsimp [twArrCat] at hcomp
    rw [C.comp_assoc, ← hcomp]
  · have hb1a : b1.val ≤ a.val := Nat.le_of_not_le hab1
    rw [twBridge_eq_left G hb1a]
    by_cases hab2 : a.val ≤ b2.val
    · rw [twBridge_eq_right G hab2]
      have hcomp := congrArg TwHom.v (G.map_comp hb1a hab2)
      dsimp [twArrCat] at hcomp
      rw [hcomp, ← C.comp_assoc, (G.map hb1a).comm]
    · have hb2a : b2.val ≤ a.val := Nat.le_of_not_le hab2
      rw [twBridge_eq_left G hb2a]
      have hcomp := congrArg TwHom.u (G.map_comp h12 hb2a)
      dsimp [twArrCat] at hcomp
      rw [hcomp, C.comp_assoc (G.map hb2a).u, C.comp_assoc (G.map hb2a).u, (G.map h12).comm]

private def lowIdx {n : Nat} (k : Fin (2 * n + 1 + 1)) : Fin (n + 1) :=
  ⟨n - k.val, Nat.lt_succ_of_le (Nat.sub_le n k.val)⟩

private def highIdx {n : Nat} (k : Fin (2 * n + 1 + 1)) (h : ¬ k.val ≤ n) : Fin (n + 1) :=
  ⟨k.val - (n + 1), subShiftLt k h⟩

private def lowerFin {n : Nat} (i : Fin (n + 1)) : Fin (2 * n + 1 + 1) :=
  ⟨n - i.val, Nat.lt_of_le_of_lt (Nat.sub_le n i.val) (by
    have h1 : n < n + 1 := Nat.lt_succ_self n
    have h2 : n + 1 ≤ 2 * n + 1 + 1 := by
      rw [Nat.two_mul]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right n n) 1) (Nat.le_succ _)
    exact Nat.lt_of_lt_of_le h1 h2)⟩

private def upperFin {n : Nat} (i : Fin (n + 1)) : Fin (2 * n + 1 + 1) :=
  ⟨n + 1 + i.val, addShiftLt i⟩

/-- Split `Fin (2*n+2)` into lower (`Sum.inl a`, reversed) and upper (`Sum.inr b`, forward) halves. -/
private def splitIdx {n : Nat} (k : Fin (2 * n + 1 + 1)) : Fin (n + 1) ⊕ Fin (n + 1) :=
  if h : k.val ≤ n then Sum.inl (lowIdx k) else Sum.inr (highIdx k h)

private def splitLe {n : Nat} : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1) → Prop
  | Sum.inl a1, Sum.inl a2 => a2.val ≤ a1.val
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b1, Sum.inr b2 => b1.val ≤ b2.val

private theorem splitIdx_mono {n : Nat} {k1 k2 : Fin (2 * n + 1 + 1)} (hle : k1.val ≤ k2.val) :
    splitLe (splitIdx k1) (splitIdx k2) := by
  dsimp [splitIdx]
  by_cases h1 : k1.val ≤ n
  · by_cases h2 : k2.val ≤ n
    · rw [dif_pos h1, dif_pos h2]
      exact Nat.sub_le_sub_left hle n
    · rw [dif_pos h1, dif_neg h2]
      trivial
  · have h2 : ¬ k2.val ≤ n := fun h2n => h1 (Nat.le_trans hle h2n)
    rw [dif_neg h1, dif_neg h2]
    exact Nat.sub_le_sub_right hle (n + 1)

private def twToSubdivObj {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n) :
    Fin (n + 1) ⊕ Fin (n + 1) → C.Obj
  | Sum.inl a => (G.obj a).src
  | Sum.inr b => (G.obj b).tgt

private def twToSubdivMap {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n) :
    ∀ {s1 s2 : Fin (n + 1) ⊕ Fin (n + 1)}, splitLe s1 s2 →
      C.Hom (twToSubdivObj G s1) (twToSubdivObj G s2)
  | Sum.inl _, Sum.inl _, h => (G.map h).u
  | Sum.inl a, Sum.inr b, _ => twBridge G a b
  | Sum.inr _, Sum.inl _, h => False.elim h
  | Sum.inr _, Sum.inr _, h => (G.map h).v

private theorem twToSubdivMap_id {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    (s : Fin (n + 1) ⊕ Fin (n + 1)) (h : splitLe s s) :
    twToSubdivMap G h = C.id (twToSubdivObj G s) := by
  cases s with
  | inl a =>
    have hid := congrArg TwHom.u (G.map_id a)
    dsimp [twArrCat] at hid
    exact hid
  | inr b =>
    have hid := congrArg TwHom.v (G.map_id b)
    dsimp [twArrCat] at hid
    exact hid

private theorem twToSubdivMap_comp {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    (s1 s2 s3 : Fin (n + 1) ⊕ Fin (n + 1))
    (h12 : splitLe s1 s2) (h23 : splitLe s2 s3) (h13 : splitLe s1 s3) :
    twToSubdivMap G h13 = C.comp (twToSubdivMap G h12) (twToSubdivMap G h23) := by
  cases s1 with
  | inl a1 =>
    cases s2 with
    | inl a2 =>
      cases s3 with
      | inl a3 =>
        have hcomp := congrArg TwHom.u (G.map_comp h23 h12)
        dsimp [twArrCat] at hcomp
        exact hcomp
      | inr b3 =>
        exact (twBridge_precomp G h12 b3).symm
    | inr b2 =>
      cases s3 with
      | inl _ => exact False.elim h23
      | inr b3 =>
        exact (twBridge_postcomp G a1 h23).symm
  | inr b1 =>
    cases s2 with
    | inl _ => exact False.elim h12
    | inr b2 =>
      cases s3 with
      | inl _ => exact False.elim h23
      | inr b3 =>
        have hcomp := congrArg TwHom.v (G.map_comp h12 h23)
        dsimp [twArrCat] at hcomp
        exact hcomp

/-- Forward map `Φ_n : N(Tw(C))_n → N(C)_{2n+1}`. -/
private def twToSubdiv {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n) :
    NerveSimplex C (2 * n + 1) where
  obj := fun k => twToSubdivObj G (splitIdx k)
  map := fun hle => twToSubdivMap G (splitIdx_mono hle)
  map_id := fun k => twToSubdivMap_id G (splitIdx k) _
  map_comp := fun _ _ => twToSubdivMap_comp G _ _ _ _ _ _

/-- Backward map `Ψ_n : N(C)_{2n+1} → N(Tw(C))_n`. -/
private def subdivToTw {C : SmallCat} {n : Nat} (F : NerveSimplex C (2 * n + 1)) :
    NerveSimplex (twArrCat C) n where
  obj := fun i =>
    { src := F.obj (lowerFin i)
      tgt := F.obj (upperFin i)
      mor := F.map (Nat.le_trans (Nat.sub_le n i.val)
        (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) i.val)) :
        (lowerFin i).val ≤ (upperFin i).val) }
  map := fun {i j} hij =>
    { u := F.map (Nat.sub_le_sub_left hij n : (lowerFin j).val ≤ (lowerFin i).val)
      v := F.map (Nat.add_le_add_left hij (n + 1) : (upperFin i).val ≤ (upperFin j).val)
      comm := by
        have h1 : F.map (i := lowerFin j) (j := upperFin i)
            (Nat.le_trans (Nat.sub_le_sub_left hij n)
              (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) i.val)))) =
            C.comp (F.map (i := lowerFin j) (j := lowerFin i) (Nat.sub_le_sub_left hij n))
                   (F.map (i := lowerFin i) (j := upperFin i)
                     (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) i.val)))) :=
          F.map_comp (i := lowerFin j) (j := lowerFin i) (k := upperFin i) _ _
        have h2 : F.map (i := lowerFin j) (j := upperFin j)
            (Nat.le_trans (Nat.sub_le n j.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) j.val))) =
            C.comp (F.map (i := lowerFin j) (j := upperFin i)
                     (Nat.le_trans (Nat.sub_le_sub_left hij n)
                       (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) i.val)))))
                   (F.map (i := upperFin i) (j := upperFin j) (Nat.add_le_add_left hij (n + 1))) :=
          F.map_comp (i := lowerFin j) (j := upperFin i) (k := upperFin j) _ _
        exact (congrArg (fun u => C.comp u _) h1.symm).trans h2.symm }
  map_id := fun i => by
    dsimp [twArrCat]
    congr 1
    · exact F.map_id (lowerFin i)
    · exact F.map_id (upperFin i)
  map_comp := fun {i j k} hij hjk => by
    dsimp [twArrCat]
    congr 1
    · exact F.map_comp (Nat.sub_le_sub_left hjk n : (lowerFin k).val ≤ (lowerFin j).val)
                       (Nat.sub_le_sub_left hij n : (lowerFin j).val ≤ (lowerFin i).val)
    · exact F.map_comp (Nat.add_le_add_left hij (n + 1) : (upperFin i).val ≤ (upperFin j).val)
                       (Nat.add_le_add_left hjk (n + 1) : (upperFin j).val ≤ (upperFin k).val)

private theorem lowIdx_lowerFin {n : Nat} (i : Fin (n + 1)) :
    lowIdx (lowerFin i) = i := by
  apply Fin.ext
  exact Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)

private theorem lowerFin_lowIdx {n : Nat} {k : Fin (2 * n + 1 + 1)} (hk : k.val ≤ n) :
    lowerFin (lowIdx k) = k := by
  apply Fin.ext
  exact Nat.sub_sub_self hk

private theorem highIdx_upperFin {n : Nat} (i : Fin (n + 1))
    (h : ¬ (upperFin i).val ≤ n) : highIdx (upperFin i) h = i := by
  apply Fin.ext
  exact Nat.add_sub_cancel_left (n + 1) i.val

private theorem upperFin_highIdx {n : Nat} {k : Fin (2 * n + 1 + 1)} (hk : ¬ k.val ≤ n) :
    upperFin (highIdx k hk) = k := by
  apply Fin.ext
  exact Nat.add_sub_cancel' (Nat.succ_le_of_lt (Nat.gt_of_not_le hk))

private theorem lowerFin_le {n : Nat} (i : Fin (n + 1)) : (lowerFin i).val ≤ n :=
  Nat.sub_le n i.val

private theorem upperFin_not_le {n : Nat} (i : Fin (n + 1)) : ¬ (upperFin i).val ≤ n :=
  fun h => Nat.not_lt_of_le h (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) i.val))

private theorem splitIdx_lowerFin {n : Nat} (i : Fin (n + 1)) :
    splitIdx (lowerFin i) = Sum.inl i := by
  dsimp [splitIdx]
  rw [dif_pos (lowerFin_le i), lowIdx_lowerFin i]

private theorem splitIdx_upperFin {n : Nat} (i : Fin (n + 1)) :
    splitIdx (upperFin i) = Sum.inr i := by
  dsimp [splitIdx]
  rw [dif_neg (upperFin_not_le i), highIdx_upperFin i (upperFin_not_le i)]

private theorem twObj_of_split {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    {s1 s2 : Fin (n + 1) ⊕ Fin (n + 1)} (i : Fin (n + 1))
    (h1 : s1 = Sum.inl i) (h2 : s2 = Sum.inr i) (hle : splitLe s1 s2) :
    ({ src := twToSubdivObj G s1, tgt := twToSubdivObj G s2, mor := twToSubdivMap G hle } : TwObj C) =
      G.obj i := by
  cases h1; cases h2
  dsimp [twToSubdivObj, twToSubdivMap]
  rw [twBridge_diag G i]
  rfl

private theorem twHom_of_split {C : SmallCat} {n : Nat} (G : NerveSimplex (twArrCat C) n)
    {s1 s2 t1 t2 : Fin (n + 1) ⊕ Fin (n + 1)} (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (hs1 : s1 = Sum.inl i) (hs2 : s2 = Sum.inl j)
    (ht1 : t1 = Sum.inr i) (ht2 : t2 = Sum.inr j)
    (hu : splitLe s2 s1) (hv : splitLe t1 t2)
    (hf : splitLe s1 t1) (hg : splitLe s2 t2)
    (hc : C.comp (C.comp (twToSubdivMap G hu) (twToSubdivMap G hf)) (twToSubdivMap G hv) = twToSubdivMap G hg) :
    HEq ({ u := twToSubdivMap G hu, v := twToSubdivMap G hv, comm := hc } :
          TwHom { src := twToSubdivObj G s1, tgt := twToSubdivObj G t1, mor := twToSubdivMap G hf }
                { src := twToSubdivObj G s2, tgt := twToSubdivObj G t2, mor := twToSubdivMap G hg })
        (G.map hij) := by
  cases hs1; cases hs2; cases ht1; cases ht2
  dsimp [twToSubdivObj, twToSubdivMap] at hc ⊢
  have haux : ∀ {f g : TwObj C} (α : TwHom f g)
      {mf : C.Hom f.src f.tgt} {mg : C.Hom g.src g.tgt}
      (hmf : mf = f.mor) (hmg : mg = g.mor)
      (hcomm : C.comp (C.comp α.u mf) α.v = mg),
      HEq ({ u := α.u, v := α.v, comm := hcomm } :
            TwHom { src := f.src, tgt := f.tgt, mor := mf }
                  { src := g.src, tgt := g.tgt, mor := mg })
          α := by
    intro f g α mf mg hmf hmg hcomm
    cases hmf; cases hmg; exact HEq.rfl
  exact haux (G.map hij) (twBridge_diag G i) (twBridge_diag G j) hc

private theorem subdivToTw_twToSubdiv {C : SmallCat} {n : Nat}
    (G : NerveSimplex (twArrCat C) n) : subdivToTw (twToSubdiv G) = G := by
  apply nerveSimplex_ext
  · intro i
    exact twObj_of_split G i (splitIdx_lowerFin i) (splitIdx_upperFin i) _
  · intro i j hij
    exact twHom_of_split G i j hij
      (splitIdx_lowerFin i) (splitIdx_lowerFin j)
      (splitIdx_upperFin i) (splitIdx_upperFin j) _ _ _ _ _

private theorem nerveMap_heq_of_idx {C : SmallCat} {N : Nat} (F : NerveSimplex C N)
    {a1 a2 b1 b2 : Fin (N + 1)} (ha : a1 = a2) (hb : b1 = b2)
    (h1 : a1.val ≤ b1.val) (h2 : a2.val ≤ b2.val) :
    HEq (F.map h1) (F.map h2) := by
  cases ha
  cases hb
  exact HEq.rfl

private theorem twToSubdiv_map_subdivToTw {C : SmallCat} {n : Nat}
    (F : NerveSimplex C (2 * n + 1)) {k1 k2 : Fin (2 * n + 1 + 1)}
    (s1 s2 : Fin (n + 1) ⊕ Fin (n + 1))
    (h1 : splitIdx k1 = s1) (h2 : splitIdx k2 = s2)
    (hsl : splitLe s1 s2) (hle : k1.val ≤ k2.val) :
    HEq (twToSubdivMap (subdivToTw F) hsl) (F.map hle) := by
  cases s1 with
  | inl a1 =>
    have hk1 : k1.val ≤ n := by
      by_contra hnot
      dsimp [splitIdx] at h1
      rw [dif_neg hnot] at h1
      cases h1
    have ha1 : lowerFin a1 = k1 := by
      dsimp [splitIdx] at h1
      rw [dif_pos hk1] at h1
      have : lowIdx k1 = a1 := Sum.inl.inj h1
      rw [← this]
      exact lowerFin_lowIdx hk1
    cases s2 with
    | inl a2 =>
      have hk2 : k2.val ≤ n := by
        by_contra hnot
        dsimp [splitIdx] at h2
        rw [dif_neg hnot] at h2
        cases h2
      have ha2 : lowerFin a2 = k2 := by
        dsimp [splitIdx] at h2
        rw [dif_pos hk2] at h2
        have : lowIdx k2 = a2 := Sum.inl.inj h2
        rw [← this]
        exact lowerFin_lowIdx hk2
      exact nerveMap_heq_of_idx F ha1 ha2 _ hle
    | inr b2 =>
      have hk2 : ¬ k2.val ≤ n := by
        intro hle2
        dsimp [splitIdx] at h2
        rw [dif_pos hle2] at h2
        cases h2
      have hb2 : upperFin b2 = k2 := by
        dsimp [splitIdx] at h2
        rw [dif_neg hk2] at h2
        have : highIdx k2 hk2 = b2 := Sum.inr.inj h2
        rw [← this]
        exact upperFin_highIdx hk2
      dsimp [twToSubdivMap, twBridge, subdivToTw]
      by_cases hab : a1.val ≤ b2.val
      · rw [dif_pos hab]
        have hc := (F.map_comp (i := lowerFin a1) (j := upperFin a1) (k := upperFin b2)
          (Nat.le_trans (Nat.sub_le n a1.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) a1.val)))
          (Nat.add_le_add_left hab (n + 1))).symm
        exact (heq_of_eq hc).trans (nerveMap_heq_of_idx F ha1 hb2 _ hle)
      · rw [dif_neg hab]
        have hc := (F.map_comp (i := lowerFin a1) (j := lowerFin b2) (k := upperFin b2)
          (Nat.sub_le_sub_left (Nat.le_of_not_le hab) n)
          (Nat.le_trans (Nat.sub_le n b2.val) (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right (n + 1) b2.val)))).symm
        exact (heq_of_eq hc).trans (nerveMap_heq_of_idx F ha1 hb2 _ hle)
  | inr b1 =>
    have hk1 : ¬ k1.val ≤ n := by
      intro hle1
      dsimp [splitIdx] at h1
      rw [dif_pos hle1] at h1
      cases h1
    have hb1 : upperFin b1 = k1 := by
      dsimp [splitIdx] at h1
      rw [dif_neg hk1] at h1
      have : highIdx k1 hk1 = b1 := Sum.inr.inj h1
      rw [← this]
      exact upperFin_highIdx hk1
    cases s2 with
    | inl _ => exact False.elim hsl
    | inr b2 =>
      have hk2 : ¬ k2.val ≤ n := fun h2n => hk1 (Nat.le_trans hle h2n)
      have hb2 : upperFin b2 = k2 := by
        dsimp [splitIdx] at h2
        rw [dif_neg hk2] at h2
        have : highIdx k2 hk2 = b2 := Sum.inr.inj h2
        rw [← this]
        exact upperFin_highIdx hk2
      exact nerveMap_heq_of_idx F hb1 hb2 _ hle

private theorem twToSubdiv_subdivToTw {C : SmallCat} {n : Nat}
    (F : NerveSimplex C (2 * n + 1)) : twToSubdiv (subdivToTw F) = F := by
  apply nerveSimplex_ext
  · intro k
    dsimp [twToSubdiv, splitIdx]
    by_cases hk : k.val ≤ n
    · rw [dif_pos hk]
      dsimp [twToSubdivObj, subdivToTw]
      rw [lowerFin_lowIdx hk]
    · rw [dif_neg hk]
      dsimp [twToSubdivObj, subdivToTw]
      rw [upperFin_highIdx hk]
  · intro k1 k2 hle
    exact twToSubdiv_map_subdivToTw F (splitIdx k1) (splitIdx k2) rfl rfl (splitIdx_mono hle) hle

private theorem edgewiseMap_lower {m n : Nat} (α : MonoMap m n) (i : Fin (m + 1)) :
    (edgewiseMap α).fn (lowerFin i) = lowerFin (α.fn i) := by
  dsimp [edgewiseMap]
  rw [dif_pos (lowerFin_le i)]
  apply Fin.ext
  dsimp [lowerFin]
  exact congrArg (fun u => n - (α.fn u).val) (Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)))

private theorem edgewiseMap_upper {m n : Nat} (α : MonoMap m n) (i : Fin (m + 1)) :
    (edgewiseMap α).fn (upperFin i) = upperFin (α.fn i) := by
  dsimp [edgewiseMap]
  rw [dif_neg (upperFin_not_le i)]
  apply Fin.ext
  dsimp [upperFin]
  exact congrArg (fun u => n + 1 + (α.fn u).val) (Fin.ext (Nat.add_sub_cancel_left (m + 1) i.val))

private theorem twObj_eq_of_idx {C : SmallCat} {N : Nat} (F : NerveSimplex C N)
    {a1 a2 b1 b2 : Fin (N + 1)} (ha : a1 = a2) (hb : b1 = b2)
    (h1 : a1.val ≤ b1.val) (h2 : a2.val ≤ b2.val) :
    ({ src := F.obj a1, tgt := F.obj b1, mor := F.map h1 } : TwObj C) =
      { src := F.obj a2, tgt := F.obj b2, mor := F.map h2 } := by
  cases ha
  cases hb
  rfl

private theorem twHom_heq_of_idx {C : SmallCat} {N : Nat} (F : NerveSimplex C N)
    {a1 a2 b1 b2 c1 c2 d1 d2 : Fin (N + 1)}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
    (hu1 : b1.val ≤ a1.val) (hv1 : c1.val ≤ d1.val)
    (hu2 : b2.val ≤ a2.val) (hv2 : c2.val ≤ d2.val)
    (hf1 : a1.val ≤ c1.val) (hg1 : b1.val ≤ d1.val)
    (hf2 : a2.val ≤ c2.val) (hg2 : b2.val ≤ d2.val)
    (hc1 : C.comp (C.comp (F.map hu1) (F.map hf1)) (F.map hv1) = F.map hg1)
    (hc2 : C.comp (C.comp (F.map hu2) (F.map hf2)) (F.map hv2) = F.map hg2) :
    HEq ({ u := F.map hu1, v := F.map hv1, comm := hc1 } :
          TwHom { src := F.obj a1, tgt := F.obj c1, mor := F.map hf1 }
                { src := F.obj b1, tgt := F.obj d1, mor := F.map hg1 })
        ({ u := F.map hu2, v := F.map hv2, comm := hc2 } :
          TwHom { src := F.obj a2, tgt := F.obj c2, mor := F.map hf2 }
                { src := F.obj b2, tgt := F.obj d2, mor := F.map hg2 }) := by
  cases ha; cases hb; cases hc; cases hd
  exact HEq.rfl

private theorem subdivToTw_nat {C : SmallCat} {m n : Nat} (α : MonoMap m n)
    (F : NerveSimplex C (2 * n + 1)) :
    subdivToTw ((simpTwArr (nerve C)).map α F) = (nerve (twArrCat C)).map α (subdivToTw F) := by
  apply nerveSimplex_ext
  · intro i
    exact twObj_eq_of_idx F (edgewiseMap_lower α i) (edgewiseMap_upper α i) _ _
  · intro i j hij
    exact twHom_heq_of_idx F
      (edgewiseMap_lower α i) (edgewiseMap_lower α j)
      (edgewiseMap_upper α i) (edgewiseMap_upper α j)
      _ _ _ _ _ _ _ _ _ _

/-- Clause 1: Exact simplicial isomorphism `N(Tw(C)) ≅ Tw(N(C))`. -/
private def nerveTwArrIso (C : SmallCat) :
    SSetIso (nerve (twArrCat C)) (simpTwArr (nerve C)) where
  equiv := fun n =>
    { toFun := twToSubdiv
      invFun := subdivToTw
      left_inv := subdivToTw_twToSubdiv
      right_inv := twToSubdiv_subdivToTw }
  naturality := fun α G => by
    have h1 : subdivToTw ((simpTwArr (nerve C)).map α (twToSubdiv G)) = (nerve (twArrCat C)).map α G := by
      rw [subdivToTw_nat α (twToSubdiv G), subdivToTw_twToSubdiv G]
    exact (congrArg twToSubdiv h1).symm.trans (twToSubdiv_subdivToTw ((simpTwArr (nerve C)).map α (twToSubdiv G)))

/-- Clause 2: Discrete simplicial categories have `StrictTwHom C f g ≃ HtpyTwHom C f g`. -/
private def discrete_equiv (C : SimpCat1) (hDisc : IsDiscreteSimpCat C)
    {X Y X' Y' : C.Obj} (f : (C.Map X Y).V) (g : (C.Map X' Y').V) :
    StrictTwHom C f g ≃ HtpyTwHom C f g where
  toFun := strictToHtpy C
  invFun := fun β =>
    { u := β.u
      v := β.v
      eq_strict := by
        have hdeg : β.h = (C.Map X' Y').s0 ((C.Map X' Y').d0 β.h) := hDisc X' Y' β.h
        have h1 : (C.Map X' Y').d1 β.h = (C.Map X' Y').d0 β.h :=
          (congrArg (C.Map X' Y').d1 hdeg).trans ((C.Map X' Y').d1_s0 _)
        exact β.h_src.symm.trans (h1.trans β.h_tgt) }
  left_inv := fun α => by cases α; rfl
  right_inv := fun β => by
    cases β with | mk u v h hsrc htgt =>
    dsimp [strictToHtpy]
    congr 1
    have hdeg : h = (C.Map X' Y').s0 ((C.Map X' Y').d0 h) := hDisc X' Y' h
    rw [htgt] at hdeg
    exact hdeg.symm

/-- Clause 3: Non-discrete counterexample `intervalSimpCat`. -/
private theorem interval_counterexample :
    (StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true → False) ∧
    Nonempty (HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true) ∧
    ¬ (∀ y : HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true,
         ∃ x : StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true,
           strictToHtpy intervalSimpCat x = y) := by
  have hEmpty : StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true → False := by
    intro α
    exact Bool.noConfusion α.eq_strict
  let y0 : HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true :=
    { u := PUnit.unit
      v := PUnit.unit
      h := none
      h_src := rfl
      h_tgt := rfl }
  refine ⟨hEmpty, ⟨y0⟩, ?_⟩
  intro hSurj
  rcases hSurj y0 with ⟨x, _⟩
  exact hEmpty x

/-- Clause 4: Concrete non-degenerate positive witness on `arrowCat`. -/
private theorem arrowCat_witness :
    ∃ (f g : TwObj arrowCat) (_ : TwHom f g), f ≠ g := by
  let f : TwObj arrowCat := { src := false, tgt := false, mor := PUnit.unit }
  let g : TwObj arrowCat := { src := false, tgt := true, mor := PUnit.unit }
  let α : TwHom f g := { u := PUnit.unit, v := PUnit.unit, comm := rfl }
  refine ⟨f, g, α, ?_⟩
  intro h
  have ht := congrArg TwObj.tgt h
  exact Bool.noConfusion ht

end OMA.P_mo_264294

theorem OMA.solution : type_of% @OMA.S_mo_264294.main :=
  ⟨fun C => ⟨OMA.P_mo_264294.nerveTwArrIso C⟩,
   fun C hD _ _ _ _ f g => ⟨OMA.P_mo_264294.discrete_equiv C hD f g⟩,
   OMA.P_mo_264294.interval_counterexample,
   OMA.P_mo_264294.arrowCat_witness⟩
