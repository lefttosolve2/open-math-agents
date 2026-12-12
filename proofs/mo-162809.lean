import OMAStatements.S_mo_162809

namespace OMA.S_mo_162809

/-! ### Part 1: Gunnar implies Weibel -/

private theorem gunnar_implies_weibel (W : WaldhausenCat) (C : CylinderData W)
    (hG : IsGunnarCylinder W C) : IsWeibelCylinder W C := by
  rcases hG with ⟨hWedge, hWeqP, hWeqMap, hIso⟩
  refine ⟨hWedge, hWeqP, hWeqMap, ?_, ?_⟩
  · intro f f' α ha hb
    rcases W.pushout_exists α.srcMap (C.j1 f) ha with ⟨P1, qA', u1, hP1, hu1⟩
    rcases W.pushout_exists α.dstMap (W.cat.comp (C.j2 f) u1) hb with ⟨P2, qB', u2, hP2, hu2⟩
    let iA' : W.cat.Hom f'.src P2 := W.cat.comp qA' u2
    let iT : W.cat.Hom (C.T f) P2 := W.cat.comp u1 u2
    let iB' : W.cat.Hom f'.dst P2 := qB'
    have hQ : IsRelCylPushout W C α iA' iT iB' := by
      refine ⟨?_, ?_, ?_⟩
      · show W.cat.comp α.srcMap (W.cat.comp qA' u2) = W.cat.comp (C.j1 f) (W.cat.comp u1 u2)
        rw [← W.cat.assoc, hP1.1, W.cat.assoc]
      · show W.cat.comp α.dstMap qB' = W.cat.comp (C.j2 f) (W.cat.comp u1 u2)
        rw [hP2.1, W.cat.assoc]
      · intro R u w v hu hv
        rcases hP1.2 u w hu with ⟨h1, h1A, h1T, h1uniq⟩
        have hv1 : W.cat.comp α.dstMap v = W.cat.comp (W.cat.comp (C.j2 f) u1) h1 := by
          rw [hv, W.cat.assoc, h1T]
        rcases hP2.2 v h1 hv1 with ⟨h2, h2B, h2P1, h2uniq⟩
        refine ⟨h2, ?_, ?_, h2B, ?_⟩
        · show W.cat.comp (W.cat.comp qA' u2) h2 = u
          rw [W.cat.assoc, h2P1, h1A]
        · show W.cat.comp (W.cat.comp u1 u2) h2 = w
          rw [W.cat.assoc, h2P1, h1T]
        · intro h2' h2'A h2'T h2'B
          have hcomp : W.cat.comp u2 h2' = h1 := by
            apply h1uniq
            · rw [← W.cat.assoc]; exact h2'A
            · rw [← W.cat.assoc]; exact h2'T
          exact h2uniq h2' h2'B hcomp
    rcases hQ.2.2 (C.j1 f') (C.TMap α) (C.j2 f') (C.j1_nat α) (C.j2_nat α) with
      ⟨κ, hκA, hκT, hκB, _⟩
    have hκIso : IsIso W.cat κ := hIso α iA' iT iB' κ hQ hκA hκT hκB
    have hκCof : W.Cof κ := W.cof_of_iso hκIso
    have hu12Cof : W.Cof iT := W.cof_comp hu1 hu2
    rw [← hκT]
    exact W.cof_comp hu12Cof hκCof
  · intro f f' α Q iA' iT iB' κ _ _ hQ hκA hκT hκB
    exact W.cof_of_iso (hIso α iA' iT iB' κ hQ hκA hκT hκB)

/-! ### Part 2: Waldhausen implies Weibel -/

private theorem waldhausen_implies_weibel (W : WaldhausenCat) (C : CylinderData W)
    (hW : IsWaldhausenCylinder W C) : IsWeibelCylinder W C := by
  rcases hW with ⟨h1, h2, h3, h4, h5, _⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Part 3: Concrete counterexample in `FinSet_*` with `T(f : A -> B) = A × B` -/

private structure PtMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  map_zero : toFun ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ n⟩

private theorem PtMap.ext {m n : Nat} {f g : PtMap m n}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private def ptId (n : Nat) : PtMap n n :=
  ⟨fun x => x, rfl⟩

private def ptComp {a b c : Nat} (f : PtMap a b) (g : PtMap b c) : PtMap a c :=
  ⟨fun x => g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero]⟩

private def finPtCat : SmallCat where
  Obj := Nat
  Hom := PtMap
  id := ptId
  comp := ptComp
  id_comp := fun _ => PtMap.ext fun _ => rfl
  comp_id := fun _ => PtMap.ext fun _ => rfl
  assoc := fun _ _ _ => PtMap.ext fun _ => rfl

private def finPtToZero (n : Nat) : PtMap n 0 :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, rfl⟩

private def finPtFromZero (n : Nat) : PtMap 0 n :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, rfl⟩

/-! #### Constructive pushouts along injections in `FinSet_*` -/

private def findPreAux {z x : Nat} (f : PtMap z x) (b : Fin (x + 1)) :
    (k : Nat) → k ≤ z + 1 → Option (Fin (z + 1))
  | 0, _ => none
  | k + 1, hk =>
    let a : Fin (z + 1) := ⟨k, hk⟩
    if f.toFun a = b then some a else findPreAux f b k (Nat.le_of_succ_le hk)

private theorem findPreAux_some {z x : Nat} (f : PtMap z x) (b : Fin (x + 1))
    (k : Nat) (hk : k ≤ z + 1) (a : Fin (z + 1))
    (h : findPreAux f b k hk = some a) : f.toFun a = b := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold findPreAux at h
    dsimp only at h
    split at h
    · rename_i heq
      cases h
      exact heq
    · exact ih (Nat.le_of_succ_le hk) h

private theorem findPreAux_none {z x : Nat} (f : PtMap z x) (b : Fin (x + 1))
    (k : Nat) (hk : k ≤ z + 1) (h : findPreAux f b k hk = none)
    (a : Fin (z + 1)) (ha : a.val < k) : f.toFun a ≠ b := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold findPreAux at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      by_cases heq : a.val = k
      · have : a = ⟨k, hk⟩ := Fin.ext heq
        rw [this]
        exact hne
      · exact ih (Nat.le_of_succ_le hk) h (by omega)

private def findPre {z x : Nat} (f : PtMap z x) (b : Fin (x + 1)) : Option (Fin (z + 1)) :=
  findPreAux f b (z + 1) (Nat.le_refl _)

private theorem findPre_some {z x : Nat} (f : PtMap z x) (b : Fin (x + 1)) (a : Fin (z + 1))
    (h : findPre f b = some a) : f.toFun a = b :=
  findPreAux_some f b (z + 1) (Nat.le_refl _) a h

private theorem findPre_none {z x : Nat} (f : PtMap z x) (b : Fin (x + 1))
    (h : findPre f b = none) (a : Fin (z + 1)) : f.toFun a ≠ b :=
  findPreAux_none f b (z + 1) (Nat.le_refl _) h a a.isLt

private def countNonImg {z x : Nat} (f : PtMap z x) : (k : Nat) → k ≤ x + 1 → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countNonImg f k (Nat.le_of_succ_le hk) +
      match findPre f ⟨k, hk⟩ with
      | none => 1
      | some _ => 0

private def nonImgAt {z x : Nat} (f : PtMap z x) :
    (k : Nat) → (hk : k ≤ x + 1) → (idx : Nat) → idx < countNonImg f k hk → Fin (x + 1)
  | 0, _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | k + 1, hk, idx, _ =>
    if hlt : idx < countNonImg f k (Nat.le_of_succ_le hk) then
      nonImgAt f k (Nat.le_of_succ_le hk) idx hlt
    else
      ⟨k, hk⟩

private theorem nonImgAt_lt {z x : Nat} (f : PtMap z x)
    (k : Nat) (hk : k ≤ x + 1) (idx : Nat) (hidx : idx < countNonImg f k hk) :
    (nonImgAt f k hk idx hidx).val < k := by
  induction k with
  | zero => exact absurd hidx (Nat.not_lt_zero _)
  | succ k ih =>
    unfold nonImgAt
    split
    · rename_i hlt
      exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hk) hlt)
    · exact Nat.lt_succ_self k

private theorem nonImgAt_none {z x : Nat} (f : PtMap z x)
    (k : Nat) (hk : k ≤ x + 1) (idx : Nat) (hidx : idx < countNonImg f k hk) :
    findPre f (nonImgAt f k hk idx hidx) = none := by
  induction k with
  | zero => exact absurd hidx (Nat.not_lt_zero _)
  | succ k ih =>
    unfold nonImgAt
    split
    · rename_i hlt
      exact ih (Nat.le_of_succ_le hk) hlt
    · rename_i hge
      unfold countNonImg at hidx
      cases hfp : findPre f ⟨k, hk⟩ with
      | none => rfl
      | some _ =>
        rw [hfp] at hidx
        dsimp only at hidx
        omega

private theorem countNonImg_mono {z x : Nat} (f : PtMap z x)
    {k₁ k₂ : Nat} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ x + 1) :
    countNonImg f k₁ (Nat.le_trans h12 hk₂) ≤ countNonImg f k₂ hk₂ := by
  induction h12 with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
    have hm : m ≤ x + 1 := Nat.le_of_succ_le hk₂
    have hstep : countNonImg f m hm ≤ countNonImg f (m + 1) hk₂ := by
      change countNonImg f m hm ≤ countNonImg f m hm + _
      exact Nat.le_add_right _ _
    exact Nat.le_trans (ih hm) hstep

private theorem nonImgAt_eq_of_lt {z x : Nat} (f : PtMap z x)
    {k₁ k₂ : Nat} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ x + 1)
    (idx : Nat) (hidx₁ : idx < countNonImg f k₁ (Nat.le_trans h12 hk₂)) :
    nonImgAt f k₂ hk₂ idx (Nat.lt_of_lt_of_le hidx₁ (countNonImg_mono f h12 hk₂)) =
      nonImgAt f k₁ (Nat.le_trans h12 hk₂) idx hidx₁ := by
  induction h12 with
  | refl => rfl
  | @step m hle ih =>
    have hm : m ≤ x + 1 := Nat.le_of_succ_le hk₂
    have hlt : idx < countNonImg f m hm :=
      Nat.lt_of_lt_of_le hidx₁ (countNonImg_mono f hle hm)
    change (if hlt' : idx < countNonImg f m hm then nonImgAt f m hm idx hlt' else ⟨m, hk₂⟩) = _
    rw [dif_pos hlt]
    exact ih hm hidx₁

private theorem nonImgAt_self {z x : Nat} (f : PtMap z x)
    (b : Fin (x + 1)) (hb : findPre f b = none) :
    ∃ hlt : countNonImg f b.val (Nat.le_of_lt b.isLt) < countNonImg f (x + 1) (Nat.le_refl _),
      nonImgAt f (x + 1) (Nat.le_refl _) (countNonImg f b.val (Nat.le_of_lt b.isLt)) hlt = b := by
  have hb1 : b.val + 1 ≤ x + 1 := b.isLt
  have hstep : countNonImg f b.val (Nat.le_of_lt b.isLt) < countNonImg f (b.val + 1) hb1 := by
    change countNonImg f b.val (Nat.le_of_lt b.isLt) <
      countNonImg f b.val (Nat.le_of_lt b.isLt) +
        match findPre f ⟨b.val, hb1⟩ with | none => 1 | some _ => 0
    have hbeq : (⟨b.val, hb1⟩ : Fin (x + 1)) = b := Fin.ext rfl
    rw [hbeq, hb]
    exact Nat.lt_succ_self _
  have hlt : countNonImg f b.val (Nat.le_of_lt b.isLt) < countNonImg f (x + 1) (Nat.le_refl _) :=
    Nat.lt_of_lt_of_le hstep (countNonImg_mono f hb1 (Nat.le_refl _))
  refine ⟨hlt, ?_⟩
  rw [nonImgAt_eq_of_lt f hb1 (Nat.le_refl _) _ hstep]
  unfold nonImgAt
  rw [dif_neg (Nat.lt_irrefl _)]

private theorem nonImgAt_countNonImg_val {z x : Nat} (f : PtMap z x)
    (k : Nat) (hk : k ≤ x + 1) (idx : Nat) (hidx : idx < countNonImg f k hk) :
    countNonImg f (nonImgAt f k hk idx hidx).val
      (Nat.le_of_lt (nonImgAt f k hk idx hidx).isLt) = idx := by
  induction k with
  | zero => exact absurd hidx (Nat.not_lt_zero _)
  | succ k ih =>
    unfold nonImgAt
    split
    · rename_i hlt
      exact ih (Nat.le_of_succ_le hk) hlt
    · rename_i hge
      unfold countNonImg at hidx
      cases hfp : findPre f ⟨k, hk⟩ with
      | none =>
        rw [hfp] at hidx
        dsimp only at hidx ⊢
        omega
      | some _ =>
        rw [hfp] at hidx
        dsimp only at hidx
        omega

private theorem finPt_pushout_exists {z x y : Nat} (f : PtMap z x) (g : PtMap z y)
    (hf : ∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂) :
    ∃ (P : Nat) (iX : PtMap x P) (iY : PtMap y P),
      IsPushout finPtCat f g iX iY ∧ (∀ c₁ c₂, iY.toFun c₁ = iY.toFun c₂ → c₁ = c₂) := by
  let K : Nat := countNonImg f (x + 1) (Nat.le_refl _)
  let P : Nat := y + K
  let iY : PtMap y P := ⟨fun c => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.add_le_add_right (Nat.le_add_right y K) 1)⟩, rfl⟩
  let iXFun : Fin (x + 1) → Fin (P + 1) := fun b =>
    match hfp : findPre f b with
    | some a => iY.toFun (g.toFun a)
    | none =>
      let idx := countNonImg f b.val (Nat.le_of_lt b.isLt)
      have hidx : idx < K := (nonImgAt_self f b hfp).1
      ⟨y + 1 + idx, by omega⟩
  have hiX0 : iXFun ⟨0, Nat.zero_lt_succ x⟩ = ⟨0, Nat.zero_lt_succ P⟩ := by
    dsimp only [iXFun]
    split
    · rename_i a hfp
      have hfa : f.toFun a = ⟨0, Nat.zero_lt_succ x⟩ := findPre_some f _ a hfp
      have ha0 : a = ⟨0, Nat.zero_lt_succ z⟩ := hf a ⟨0, Nat.zero_lt_succ z⟩ (hfa.trans f.map_zero.symm)
      rw [ha0, g.map_zero]
    · rename_i hfp
      exact absurd f.map_zero (findPre_none f _ hfp ⟨0, Nat.zero_lt_succ z⟩)
  let iX : PtMap x P := ⟨iXFun, hiX0⟩
  have hcomm : ptComp f iX = ptComp g iY := by
    apply PtMap.ext
    intro a
    change iXFun (f.toFun a) = iY.toFun (g.toFun a)
    dsimp only [iXFun]
    split
    · rename_i a' hfp
      have hfa' : f.toFun a' = f.toFun a := findPre_some f (f.toFun a) a' hfp
      have ha' : a' = a := hf a' a hfa'
      rw [ha']
    · rename_i hfp
      exact absurd rfl (findPre_none f (f.toFun a) hfp a)
  refine ⟨P, iX, iY, ⟨hcomm, ?_⟩, ?_⟩
  · intro Q u v huv
    dsimp only [finPtCat] at Q u v huv
    let hFun : Fin (P + 1) → Fin (Q + 1) := fun t =>
      if ht : t.val < y + 1 then
        v.toFun ⟨t.val, ht⟩
      else
        have hidx : t.val - (y + 1) < K := by omega
        u.toFun (nonImgAt f (x + 1) (Nat.le_refl _) (t.val - (y + 1)) hidx)
    have hh0 : hFun ⟨0, Nat.zero_lt_succ P⟩ = ⟨0, Nat.zero_lt_succ Q⟩ := by
      dsimp only [hFun]
      rw [dif_pos (Nat.zero_lt_succ y)]
      exact v.map_zero
    let h : PtMap P Q := ⟨hFun, hh0⟩
    have hiYh : ptComp iY h = v := by
      apply PtMap.ext
      intro c
      change hFun (iY.toFun c) = v.toFun c
      dsimp only [hFun, iY]
      rw [dif_pos c.isLt]
    have hiXh : ptComp iX h = u := by
      apply PtMap.ext
      intro b
      change hFun (iXFun b) = u.toFun b
      dsimp only [iXFun]
      split
      · rename_i a hfp
        have hfa : f.toFun a = b := findPre_some f b a hfp
        have h1 : hFun (iY.toFun (g.toFun a)) = v.toFun (g.toFun a) := by
          dsimp only [hFun, iY]
          rw [dif_pos (g.toFun a).isLt]
        rw [h1]
        have huv' : u.toFun (f.toFun a) = v.toFun (g.toFun a) := by
          have := congrArg (fun m : PtMap z Q => m.toFun a) huv
          exact this
        rw [← huv', hfa]
      · rename_i hfp
        dsimp only [hFun]
        have hnotlt : ¬ (y + 1 + countNonImg f b.val (Nat.le_of_lt b.isLt) < y + 1) := by omega
        rw [dif_neg hnotlt]
        have hcntlt : countNonImg f b.val (Nat.le_of_lt b.isLt) < K := (nonImgAt_self f b hfp).1
        have hsub : y + 1 + countNonImg f b.val (Nat.le_of_lt b.isLt) - (y + 1) =
            countNonImg f b.val (Nat.le_of_lt b.isLt) := by omega
        have hbEq : nonImgAt f (x + 1) (Nat.le_refl _)
            (y + 1 + countNonImg f b.val (Nat.le_of_lt b.isLt) - (y + 1)) (by omega) = b := by
          have hself := (nonImgAt_self f b hfp).2
          simpa [hsub] using hself
        rw [hbEq]
    refine ⟨h, hiXh, hiYh, ?_⟩
    intro h' hh'X hh'Y
    apply PtMap.ext
    intro t
    by_cases ht : t.val < y + 1
    · have htEq : t = iY.toFun ⟨t.val, ht⟩ := Fin.ext rfl
      rw [htEq]
      have h1 := congrArg (fun m : PtMap y Q => m.toFun ⟨t.val, ht⟩) hh'Y
      have h2 := congrArg (fun m : PtMap y Q => m.toFun ⟨t.val, ht⟩) hiYh
      exact h1.trans h2.symm
    · have hidx : t.val - (y + 1) < K := by omega
      let b : Fin (x + 1) := nonImgAt f (x + 1) (Nat.le_refl _) (t.val - (y + 1)) hidx
      have hfp : findPre f b = none := nonImgAt_none f (x + 1) (Nat.le_refl _) (t.val - (y + 1)) hidx
      have hcnt : countNonImg f b.val (Nat.le_of_lt b.isLt) = t.val - (y + 1) :=
        nonImgAt_countNonImg_val f (x + 1) (Nat.le_refl _) (t.val - (y + 1)) hidx
      have hiXb : iX.toFun b = t := by
        change iXFun b = t
        dsimp only [iXFun]
        split
        · rename_i a hsome
          rw [hfp] at hsome
          cases hsome
        · apply Fin.ext
          dsimp only
          omega
      rw [← hiXb]
      have h1 := congrArg (fun m : PtMap x Q => m.toFun b) hh'X
      have h2 := congrArg (fun m : PtMap x Q => m.toFun b) hiXh
      exact h1.trans h2.symm
  · intro c₁ c₂ hc
    have hv := congrArg Fin.val hc
    exact Fin.ext hv

private def finPtWaldhausen : WaldhausenCat where
  cat := finPtCat
  zero := (0 : Nat)
  toZero := finPtToZero
  fromZero := finPtFromZero
  toZero_unique := fun f => PtMap.ext fun x => Fin.ext (by
    have := (f.toFun x).isLt
    omega)
  fromZero_unique := fun f => PtMap.ext fun x => by
    have hx : x = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := x.isLt; omega)
    rw [hx, f.map_zero]
    rfl
  Cof := fun f => ∀ x y, f.toFun x = f.toFun y → x = y
  Weq := fun _ => True
  cof_of_iso := fun {A B} {f} ⟨g, hfg, _⟩ x y hxy => by
    have hx : g.toFun (f.toFun x) = x := congrArg (fun m : PtMap A A => m.toFun x) hfg
    have hy : g.toFun (f.toFun y) = y := congrArg (fun m : PtMap A A => m.toFun y) hfg
    rw [← hx, ← hy, hxy]
  cof_comp := fun hf hg x y hxy => hf x y (hg _ _ hxy)
  cof_fromZero := fun _ x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega)
  weq_of_iso := fun _ => trivial
  weq_comp := fun _ _ => trivial
  pushout_exists := fun f g hf => finPt_pushout_exists f g hf
  gluing := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-! #### Product cylinder functor `T(f : A -> B) = A × B` on `FinSet_*` -/

private def prodObj (a b : Nat) : Nat := a * (b + 1) + b

private theorem prodObj_succ (a b : Nat) : prodObj a b + 1 = (a + 1) * (b + 1) := by
  unfold prodObj
  rw [Nat.succ_mul]
  omega

private def encodePair (a b : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) : Fin (prodObj a b + 1) :=
  ⟨i.val * (b + 1) + j.val, by
    rw [prodObj_succ]
    have hi : i.val ≤ a := Nat.le_of_lt_succ i.isLt
    have hmul : i.val * (b + 1) ≤ a * (b + 1) := Nat.mul_le_mul_right (b + 1) hi
    have hadd : (a + 1) * (b + 1) = a * (b + 1) + (b + 1) := Nat.succ_mul a (b + 1)
    omega⟩

private def decodeFst (a b : Nat) (k : Fin (prodObj a b + 1)) : Fin (a + 1) :=
  ⟨k.val / (b + 1), by
    have hk : k.val < (b + 1) * (a + 1) := by
      rw [Nat.mul_comm, ← prodObj_succ]
      exact k.isLt
    exact Nat.div_lt_of_lt_mul hk⟩

private def decodeSnd (a b : Nat) (k : Fin (prodObj a b + 1)) : Fin (b + 1) :=
  ⟨k.val % (b + 1), Nat.mod_lt _ (Nat.zero_lt_succ b)⟩

private theorem decodeFst_encode (a b : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    decodeFst a b (encodePair a b i j) = i := by
  apply Fin.ext
  change (i.val * (b + 1) + j.val) / (b + 1) = i.val
  rw [Nat.mul_comm i.val (b + 1), Nat.mul_add_div (Nat.zero_lt_succ b), Nat.div_eq_of_lt j.isLt,
    Nat.add_zero]

private theorem decodeSnd_encode (a b : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    decodeSnd a b (encodePair a b i j) = j := by
  apply Fin.ext
  change (i.val * (b + 1) + j.val) % (b + 1) = j.val
  rw [Nat.mul_comm i.val (b + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem encode_decode (a b : Nat) (k : Fin (prodObj a b + 1)) :
    encodePair a b (decodeFst a b k) (decodeSnd a b k) = k := by
  apply Fin.ext
  change k.val / (b + 1) * (b + 1) + k.val % (b + 1) = k.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem encodePair_inj {a b : Nat} {i₁ i₂ : Fin (a + 1)} {j₁ j₂ : Fin (b + 1)}
    (h : encodePair a b i₁ j₁ = encodePair a b i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · have := congrArg (decodeFst a b) h
    rwa [decodeFst_encode, decodeFst_encode] at this
  · have := congrArg (decodeSnd a b) h
    rwa [decodeSnd_encode, decodeSnd_encode] at this

private theorem encodePair_congr {a b : Nat} {i₁ i₂ : Fin (a + 1)} {j₁ j₂ : Fin (b + 1)}
    (hi : i₁ = i₂) (hj : j₁ = j₂) : encodePair a b i₁ j₁ = encodePair a b i₂ j₂ := by
  subst hi; subst hj; rfl

private def prodCyl : CylinderData finPtWaldhausen where
  T f := prodObj f.src f.dst
  TMap := fun {f f'} α =>
    ⟨fun k => encodePair f'.src f'.dst (α.srcMap.toFun (decodeFst f.src f.dst k))
        (α.dstMap.toFun (decodeSnd f.src f.dst k)),
      by
        have h1 : decodeFst f.src f.dst ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ :=
          Fin.ext (Nat.zero_div _)
        have h2 : decodeSnd f.src f.dst ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ :=
          Fin.ext (Nat.zero_mod _)
        exact (encodePair_congr ((congrArg α.srcMap.toFun h1).trans α.srcMap.map_zero)
          ((congrArg α.dstMap.toFun h2).trans α.dstMap.map_zero)).trans
          (Fin.ext (by simp [encodePair]))⟩
  TMap_id f := PtMap.ext fun k => encode_decode f.src f.dst k
  TMap_comp := fun {f g h} α β => PtMap.ext fun k =>
    encodePair_congr
      (congrArg β.srcMap.toFun
        (decodeFst_encode g.src g.dst (α.srcMap.toFun (decodeFst f.src f.dst k))
          (α.dstMap.toFun (decodeSnd f.src f.dst k))).symm)
      (congrArg β.dstMap.toFun
        (decodeSnd_encode g.src g.dst (α.srcMap.toFun (decodeFst f.src f.dst k))
          (α.dstMap.toFun (decodeSnd f.src f.dst k))).symm)
  j1 f := ⟨fun i => encodePair f.src f.dst i (f.mor.toFun i), by
    rw [f.mor.map_zero]; apply Fin.ext; simp [encodePair]⟩
  j2 f := ⟨fun j => encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ j, by
    apply Fin.ext; simp [encodePair]⟩
  p f := ⟨fun k => decodeSnd f.src f.dst k, by
    apply Fin.ext; exact Nat.zero_mod _⟩
  p_j1 f := PtMap.ext fun i => decodeSnd_encode f.src f.dst i (f.mor.toFun i)
  p_j2 f := PtMap.ext fun j => decodeSnd_encode f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ j
  j1_nat := fun {f f'} α => PtMap.ext fun i => by
    have hc : α.dstMap.toFun (f.mor.toFun i) = f'.mor.toFun (α.srcMap.toFun i) :=
      congrArg (fun m : PtMap f.src f'.dst => m.toFun i) α.comm
    exact encodePair_congr
      (congrArg α.srcMap.toFun (decodeFst_encode f.src f.dst i (f.mor.toFun i)).symm)
      (hc.symm.trans (congrArg α.dstMap.toFun (decodeSnd_encode f.src f.dst i (f.mor.toFun i)).symm))
  j2_nat := fun {f f'} α => PtMap.ext fun j =>
    encodePair_congr
      (α.srcMap.map_zero.symm.trans
        (congrArg α.srcMap.toFun
          (decodeFst_encode f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ j).symm))
      (congrArg α.dstMap.toFun
        (decodeSnd_encode f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ j).symm)
  p_nat α := PtMap.ext fun k => decodeSnd_encode _ _ _ _
  zero_iso A := PtMap.ext fun k => by
    let n : Nat := A
    apply Fin.ext
    change 0 * (n + 1) + k.val % (n + 1) = k.val
    have hk : k.val < n + 1 :=
      Nat.lt_of_lt_of_eq k.isLt (by change 0 * (n + 1) + n + 1 = n + 1; omega)
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hk]

/-! #### Joint surjectivity of pushouts in `FinSet_*` via test object `Fin 2` -/

private theorem finPt_pushout_joint_surj {Z X Y P : Nat}
    {f : PtMap Z X} {g : PtMap Z Y} {iX : PtMap X P} {iY : PtMap Y P}
    (hP : IsPushout finPtCat f g iX iY) (t : Fin (P + 1)) :
    (∃ a : Fin (X + 1), iX.toFun a = t) ∨ (∃ b : Fin (Y + 1), iY.toFun b = t) := by
  by_cases hcov : (∃ a : Fin (X + 1), iX.toFun a = t) ∨ (∃ b : Fin (Y + 1), iY.toFun b = t)
  · exact hcov
  · exfalso
    have ht0 : t ≠ ⟨0, Nat.zero_lt_succ P⟩ := by
      intro h0
      apply hcov
      exact Or.inl ⟨⟨0, Nat.zero_lt_succ X⟩, iX.map_zero.trans h0.symm⟩
    let h1 : PtMap P 1 := ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
    let h2 : PtMap P 1 := ⟨fun s => if s = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2),
      by rw [if_neg ht0.symm]⟩
    have hX1 : ptComp iX h1 = ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ := PtMap.ext fun _ => rfl
    have hY1 : ptComp iY h1 = ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ := PtMap.ext fun _ => rfl
    have hX2 : ptComp iX h2 = ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ := PtMap.ext fun a => by
      change (if iX.toFun a = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = _
      rw [if_neg (fun he => hcov (Or.inl ⟨a, he⟩))]
    have hY2 : ptComp iY h2 = ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ := PtMap.ext fun b => by
      change (if iY.toFun b = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = _
      rw [if_neg (fun he => hcov (Or.inr ⟨b, he⟩))]
    rcases hP.2 ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
        ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ (PtMap.ext fun _ => rfl) with ⟨h, _, _, huniq⟩
    have heq : h1 = h2 := (huniq h1 hX1 hY1).trans (huniq h2 hX2 hY2).symm
    have hval := congrArg (fun m : PtMap P 1 => (m.toFun t).val) heq
    simp [h1, h2] at hval

private theorem finPt_relCyl_joint_surj {f f' : Arrow finPtCat}
    {α : ArrowHom finPtCat f f'} {Q : Nat}
    {iA' : PtMap f'.src Q} {iT : PtMap (prodCyl.T f) Q} {iB' : PtMap f'.dst Q}
    (hQ : IsRelCylPushout finPtWaldhausen prodCyl α iA' iT iB') (t : Fin (Q + 1)) :
    (∃ a' : Fin (Nat.succ f'.src), iA'.toFun a' = t) ∨
    (∃ k : Fin (prodObj f.src f.dst + 1), iT.toFun k = t) ∨
    (∃ b' : Fin (Nat.succ f'.dst), iB'.toFun b' = t) := by
  by_cases hcov : (∃ a' : Fin (Nat.succ f'.src), iA'.toFun a' = t) ∨
      (∃ k : Fin (prodObj f.src f.dst + 1), iT.toFun k = t) ∨
      (∃ b' : Fin (Nat.succ f'.dst), iB'.toFun b' = t)
  · exact hcov
  · exfalso
    have ht0 : t ≠ ⟨0, Nat.zero_lt_succ Q⟩ := by
      intro h0
      apply hcov
      exact Or.inl ⟨⟨0, Nat.zero_lt_succ _⟩, iA'.map_zero.trans h0.symm⟩
    let z1 : ∀ n, PtMap n 1 := fun _ => ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
    let h1 : PtMap Q 1 := z1 Q
    let h2 : PtMap Q 1 := ⟨fun s => if s = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2),
      by rw [if_neg ht0.symm]⟩
    have hA1 : ptComp iA' h1 = z1 f'.src := PtMap.ext fun _ => rfl
    have hT1 : ptComp iT h1 = z1 (prodObj f.src f.dst) := PtMap.ext fun _ => rfl
    have hB1 : ptComp iB' h1 = z1 f'.dst := PtMap.ext fun _ => rfl
    have hA2 : ptComp iA' h2 = z1 f'.src := PtMap.ext fun a' => by
      change (if iA'.toFun a' = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = _
      rw [if_neg (fun he => hcov (Or.inl ⟨a', he⟩))]
    have hT2 : ptComp iT h2 = z1 (prodObj f.src f.dst) := PtMap.ext fun k => by
      change (if iT.toFun k = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = _
      rw [if_neg (fun he => hcov (Or.inr (Or.inl ⟨k, he⟩)))]
    have hB2 : ptComp iB' h2 = z1 f'.dst := PtMap.ext fun b' => by
      change (if iB'.toFun b' = t then (⟨1, by omega⟩ : Fin 2) else (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2)) = _
      rw [if_neg (fun he => hcov (Or.inr (Or.inr ⟨b', he⟩)))]
    rcases hQ.2.2 (z1 f'.src) (z1 (prodObj f.src f.dst)) (z1 f'.dst)
        (PtMap.ext fun _ => rfl) (PtMap.ext fun _ => rfl) with ⟨h, _, _, _, huniq⟩
    have heq : h1 = h2 := (huniq h1 hA1 hT1 hB1).trans (huniq h2 hA2 hT2 hB2).symm
    have hval := congrArg (fun m : PtMap Q 1 => (m.toFun t).val) heq
    simp [h1, h2, z1] at hval

/-! #### `prodCyl` satisfies Weibel's axioms -/

private theorem prodCyl_isWeibel : IsWeibelCylinder finPtWaldhausen prodCyl := by
  refine ⟨?_, fun _ => trivial, fun _ _ _ => trivial, ?_, ?_⟩
  · intro f P iA iB k hP hkA hkB x y hxy
    rcases finPt_pushout_joint_surj hP x with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases finPt_pushout_joint_surj hP y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · have h1 : k.toFun (iA.toFun a₁) = (prodCyl.j1 f).toFun a₁ :=
        congrArg (fun m : PtMap _ _ => m.toFun a₁) hkA
      have h2 : k.toFun (iA.toFun a₂) = (prodCyl.j1 f).toFun a₂ :=
        congrArg (fun m : PtMap _ _ => m.toFun a₂) hkA
      have hj : encodePair f.src f.dst a₁ (f.mor.toFun a₁) =
          encodePair f.src f.dst a₂ (f.mor.toFun a₂) := h1.symm.trans (hxy.trans h2)
      rw [(encodePair_inj hj).1]
    · have h1 : k.toFun (iA.toFun a₁) = (prodCyl.j1 f).toFun a₁ :=
        congrArg (fun m : PtMap _ _ => m.toFun a₁) hkA
      have h2 : k.toFun (iB.toFun b₂) = (prodCyl.j2 f).toFun b₂ :=
        congrArg (fun m : PtMap _ _ => m.toFun b₂) hkB
      have hj : encodePair f.src f.dst a₁ (f.mor.toFun a₁) =
          encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ b₂ := h1.symm.trans (hxy.trans h2)
      rcases encodePair_inj hj with ⟨ha0, hb0⟩
      rw [ha0] at hb0 ⊢
      rw [f.mor.map_zero] at hb0
      rw [← hb0, iA.map_zero, iB.map_zero]
    · have h1 : k.toFun (iB.toFun b₁) = (prodCyl.j2 f).toFun b₁ :=
        congrArg (fun m : PtMap _ _ => m.toFun b₁) hkB
      have h2 : k.toFun (iA.toFun a₂) = (prodCyl.j1 f).toFun a₂ :=
        congrArg (fun m : PtMap _ _ => m.toFun a₂) hkA
      have hj : encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ b₁ =
          encodePair f.src f.dst a₂ (f.mor.toFun a₂) := h1.symm.trans (hxy.trans h2)
      rcases encodePair_inj hj with ⟨ha0, hb0⟩
      rw [← ha0] at hb0 ⊢
      rw [f.mor.map_zero] at hb0
      rw [hb0, iA.map_zero, iB.map_zero]
    · have h1 : k.toFun (iB.toFun b₁) = (prodCyl.j2 f).toFun b₁ :=
        congrArg (fun m : PtMap _ _ => m.toFun b₁) hkB
      have h2 : k.toFun (iB.toFun b₂) = (prodCyl.j2 f).toFun b₂ :=
        congrArg (fun m : PtMap _ _ => m.toFun b₂) hkB
      have hj : encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ b₁ =
          encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ b₂ := h1.symm.trans (hxy.trans h2)
      rw [(encodePair_inj hj).2]
  · intro f f' α ha hb k₁ k₂ hk
    rcases encodePair_inj hk with ⟨h1, h2⟩
    have hfst : decodeFst f.src f.dst k₁ = decodeFst f.src f.dst k₂ := ha _ _ h1
    have hsnd : decodeSnd f.src f.dst k₁ = decodeSnd f.src f.dst k₂ := hb _ _ h2
    rw [← encode_decode f.src f.dst k₁, ← encode_decode f.src f.dst k₂, hfst, hsnd]
  · intro f f' α Q iA' iT iB' κ ha hb hQ hκA hκT hκB x y hxy
    have hκA_at : ∀ a', κ.toFun (iA'.toFun a') = encodePair f'.src f'.dst a' (f'.mor.toFun a') :=
      fun a' => congrArg (fun m : PtMap _ _ => m.toFun a') hκA
    have hκT_at : ∀ k, κ.toFun (iT.toFun k) =
        encodePair f'.src f'.dst (α.srcMap.toFun (decodeFst f.src f.dst k))
          (α.dstMap.toFun (decodeSnd f.src f.dst k)) :=
      fun k => congrArg (fun m : PtMap _ _ => m.toFun k) hκT
    have hκB_at : ∀ b', κ.toFun (iB'.toFun b') =
        encodePair f'.src f'.dst ⟨0, Nat.zero_lt_succ f'.src⟩ b' :=
      fun b' => congrArg (fun m : PtMap _ _ => m.toFun b') hκB
    have hQ1 : ∀ a, iA'.toFun (α.srcMap.toFun a) = iT.toFun (encodePair f.src f.dst a (f.mor.toFun a)) :=
      fun a => congrArg (fun m : PtMap _ _ => m.toFun a) hQ.1
    have hQ2 : ∀ b, iB'.toFun (α.dstMap.toFun b) =
        iT.toFun (encodePair f.src f.dst ⟨0, Nat.zero_lt_succ f.src⟩ b) :=
      fun b => congrArg (fun m : PtMap _ _ => m.toFun b) hQ.2.1
    have hcross_AT : ∀ a' k, κ.toFun (iA'.toFun a') = κ.toFun (iT.toFun k) →
        iA'.toFun a' = iT.toFun k := by
      intro a' k heq
      have heq' := (hκA_at a').symm.trans (heq.trans (hκT_at k))
      rcases encodePair_inj heq' with ⟨h1, h2⟩
      have hc : α.dstMap.toFun (f.mor.toFun (decodeFst f.src f.dst k)) =
          f'.mor.toFun (α.srcMap.toFun (decodeFst f.src f.dst k)) :=
        congrArg (fun m : PtMap _ _ => m.toFun (decodeFst f.src f.dst k)) α.comm
      rw [h1] at h2 ⊢
      have hsnd : f.mor.toFun (decodeFst f.src f.dst k) = decodeSnd f.src f.dst k :=
        hb _ _ (hc.trans h2)
      rw [hQ1, hsnd]
      exact congrArg iT.toFun (encode_decode f.src f.dst k)
    have hcross_BT : ∀ b' k, κ.toFun (iB'.toFun b') = κ.toFun (iT.toFun k) →
        iB'.toFun b' = iT.toFun k := by
      intro b' k heq
      have heq' := (hκB_at b').symm.trans (heq.trans (hκT_at k))
      rcases encodePair_inj heq' with ⟨h1, h2⟩
      have hfst : decodeFst f.src f.dst k = ⟨0, Nat.zero_lt_succ f.src⟩ :=
        ha _ _ (h1.symm.trans α.srcMap.map_zero.symm)
      rw [h2, hQ2, ← hfst]
      exact congrArg iT.toFun (encode_decode f.src f.dst k)
    have hcross_AB : ∀ a' b', κ.toFun (iA'.toFun a') = κ.toFun (iB'.toFun b') →
        iA'.toFun a' = iB'.toFun b' := by
      intro a' b' heq
      have heq' := (hκA_at a').symm.trans (heq.trans (hκB_at b'))
      rcases encodePair_inj heq' with ⟨h1, h2⟩
      rw [h1] at h2 ⊢
      rw [f'.mor.map_zero] at h2
      rw [← h2, iA'.map_zero, iB'.map_zero]
    rcases finPt_relCyl_joint_surj hQ x with ⟨a₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases finPt_relCyl_joint_surj hQ y with ⟨a₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨b₂, rfl⟩
    · have hxy' := (hκA_at a₁).symm.trans (hxy.trans (hκA_at a₂))
      exact congrArg iA'.toFun (encodePair_inj hxy').1
    · exact hcross_AT a₁ k₂ hxy
    · exact hcross_AB a₁ b₂ hxy
    · exact (hcross_AT a₂ k₁ hxy.symm).symm
    · have hxy' := (hκT_at k₁).symm.trans (hxy.trans (hκT_at k₂))
      rcases encodePair_inj hxy' with ⟨h1, h2⟩
      have hfst := ha _ _ h1
      have hsnd := hb _ _ h2
      rw [← encode_decode f.src f.dst k₁, ← encode_decode f.src f.dst k₂, hfst, hsnd]
    · exact (hcross_BT b₂ k₁ hxy.symm).symm
    · exact (hcross_AB a₂ b₁ hxy.symm).symm
    · exact hcross_BT b₁ k₂ hxy
    · have hxy' := (hκB_at b₁).symm.trans (hxy.trans (hκB_at b₂))
      exact congrArg iB'.toFun (encodePair_inj hxy').2

/-! #### `prodCyl` fails Gunnar's axioms -/

private theorem prodCyl_not_gunnar : ¬ IsGunnarCylinder finPtWaldhausen prodCyl := by
  intro hG
  rcases hG with ⟨_, _, _, hIso⟩
  let f0 : Arrow finPtCat := { src := (0 : Nat), dst := (0 : Nat), mor := ptId 0 }
  let f2 : Arrow finPtCat := { src := (2 : Nat), dst := (2 : Nat), mor := ptId 2 }
  let α : ArrowHom finPtCat f0 f2 :=
    { srcMap := finPtFromZero 2, dstMap := finPtFromZero 2, comm := PtMap.ext fun _ => rfl }
  let iA' : PtMap 2 4 := ⟨fun i => ⟨i.val, by omega⟩, rfl⟩
  let iT : PtMap 0 4 := ⟨fun _ => ⟨0, by omega⟩, rfl⟩
  let iB' : PtMap 2 4 :=
    ⟨fun j => if j.val = 0 then (⟨0, by omega⟩ : Fin 5) else (⟨j.val + 2, by omega⟩ : Fin 5), rfl⟩
  have hQ : IsRelCylPushout finPtWaldhausen prodCyl α iA' iT iB' := by
    refine ⟨PtMap.ext fun _ => rfl, PtMap.ext fun _ => rfl, ?_⟩
    intro R u w v _ _
    dsimp only [finPtWaldhausen, finPtCat, prodCyl, prodObj, f0, f2] at R u w v
    let h : PtMap 4 R :=
      ⟨fun t =>
        if ht : t.val < 3 then u.toFun ⟨t.val, ht⟩
        else v.toFun ⟨t.val - 2, by omega⟩,
       by dsimp only; rw [dif_pos (by omega)]; exact u.map_zero⟩
    refine ⟨h, PtMap.ext fun a => ?_, PtMap.ext fun k => ?_, PtMap.ext fun b => ?_, ?_⟩
    · change (if ht : a.val < 3 then u.toFun ⟨a.val, ht⟩ else _) = u.toFun a
      rw [dif_pos a.isLt]
    · have hk0 : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by change k.val = 0; have hkl : k.val < 1 := k.isLt; omega)
      change h.toFun (iT.toFun k) = w.toFun k
      rw [hk0]
      exact (congrArg h.toFun iT.map_zero).trans (h.map_zero.trans w.map_zero.symm)
    · have hblt : b.val < 3 := b.isLt
      by_cases hb : b.val = 0
      · have hb0 : b = ⟨0, by omega⟩ := Fin.ext hb
        change h.toFun (iB'.toFun b) = v.toFun b
        rw [hb0, iB'.map_zero, h.map_zero, v.map_zero]
      · change h.toFun (if b.val = 0 then (⟨0, by omega⟩ : Fin 5) else (⟨b.val + 2, by omega⟩ : Fin 5)) = v.toFun b
        rw [if_neg hb]
        dsimp only [h]
        rw [dif_neg (by omega)]
        exact congrArg v.toFun (Fin.ext (by change b.val + 2 - 2 = b.val; omega))
    · intro h' hh'A _ hh'B
      apply PtMap.ext
      intro t
      by_cases ht : t.val < 3
      · have : t = iA'.toFun ⟨t.val, ht⟩ := Fin.ext rfl
        rw [this]
        have h1 : h'.toFun (iA'.toFun ⟨t.val, ht⟩) = u.toFun ⟨t.val, ht⟩ :=
          congrArg (fun m : PtMap 2 R => m.toFun ⟨t.val, ht⟩) hh'A
        change h'.toFun (iA'.toFun ⟨t.val, ht⟩) = h.toFun (iA'.toFun ⟨t.val, ht⟩)
        rw [h1]
        dsimp only [h, iA']
        rw [dif_pos ht]
      · have hb : t.val - 2 ≠ 0 := by omega
        have htB : t = iB'.toFun ⟨t.val - 2, by omega⟩ := by
          apply Fin.ext
          change t.val = (if t.val - 2 = 0 then (⟨0, by omega⟩ : Fin 5) else (⟨t.val - 2 + 2, by omega⟩ : Fin 5)).val
          rw [if_neg hb]
          dsimp only
          omega
        rw [htB]
        have h1 : h'.toFun (iB'.toFun ⟨t.val - 2, by omega⟩) = v.toFun ⟨t.val - 2, by omega⟩ :=
          congrArg (fun m : PtMap 2 R => m.toFun ⟨t.val - 2, by omega⟩) hh'B
        rw [h1]
        dsimp only [h, iB']
        rw [if_neg hb]
        dsimp only
        rw [dif_neg (by omega)]
        exact congrArg v.toFun (Fin.ext (by change t.val - 2 = t.val - 2 + 2 - 2; omega))
  rcases hQ.2.2 (prodCyl.j1 f2) (prodCyl.TMap α) (prodCyl.j2 f2)
      (prodCyl.j1_nat α) (prodCyl.j2_nat α) with ⟨κ, hκA, hκT, hκB, _⟩
  rcases hIso α iA' iT iB' κ hQ hκA hκT hκB with ⟨g, _, hκg⟩
  let target : Fin (prodObj 2 2 + 1) := encodePair 2 2 ⟨1, by omega⟩ ⟨2, by omega⟩
  have hhit : κ.toFun (g.toFun target) = target :=
    congrArg (fun m : PtMap (prodObj 2 2) (prodObj 2 2) => m.toFun target) hκg
  let q : Fin 5 := g.toFun target
  have hval : (κ.toFun q).val = 5 := by
    have := congrArg Fin.val hhit
    exact this
  have hno : ∀ s : Fin 5, (κ.toFun s).val ≠ 5 := by
    intro s
    by_cases hs : s.val < 3
    · have hsEq : s = iA'.toFun ⟨s.val, hs⟩ := Fin.ext rfl
      rw [hsEq]
      have h1 : (κ.toFun (iA'.toFun ⟨s.val, hs⟩)).val = s.val * 3 + s.val :=
        congrArg (fun m : PtMap 2 (prodObj 2 2) => (m.toFun ⟨s.val, hs⟩).val) hκA
      rw [h1]
      omega
    · have hsEq : s = iB'.toFun ⟨s.val - 2, by omega⟩ := by
        apply Fin.ext
        change s.val = (if s.val - 2 = 0 then (⟨0, by omega⟩ : Fin 5) else (⟨s.val - 2 + 2, by omega⟩ : Fin 5)).val
        rw [if_neg (by omega)]
        dsimp only
        omega
      rw [hsEq]
      have h1 : (κ.toFun (iB'.toFun ⟨s.val - 2, by omega⟩)).val = 0 * 3 + (s.val - 2) :=
        congrArg (fun m : PtMap 2 (prodObj 2 2) => (m.toFun ⟨s.val - 2, by omega⟩).val) hκB
      rw [h1]
      omega
  exact hno q hval

/-! #### `prodCyl` fails Waldhausen's axioms (does not preserve pushouts along cofibrations) -/

private theorem prodCyl_not_waldhausen : ¬ IsWaldhausenCylinder finPtWaldhausen prodCyl := by
  intro hW
  rcases hW with ⟨_, _, _, _, _, hPush⟩
  let f0 : Arrow finPtCat := { src := (0 : Nat), dst := (0 : Nat), mor := ptId 0 }
  let f1 : Arrow finPtCat := { src := (1 : Nat), dst := (1 : Nat), mor := ptId 1 }
  let f2 : Arrow finPtCat := { src := (1 : Nat), dst := (1 : Nat), mor := ptId 1 }
  let f3 : Arrow finPtCat := { src := (2 : Nat), dst := (2 : Nat), mor := ptId 2 }
  let m01 : PtMap 0 1 := finPtFromZero 1
  let m13 : PtMap 1 2 := ⟨fun i => ⟨i.val, by omega⟩, rfl⟩
  let m23 : PtMap 1 2 :=
    ⟨fun i => if i.val = 0 then (⟨0, by omega⟩ : Fin 3) else (⟨2, by omega⟩ : Fin 3), rfl⟩
  let α : ArrowHom finPtCat f0 f1 := { srcMap := m01, dstMap := m01, comm := PtMap.ext fun _ => rfl }
  let β : ArrowHom finPtCat f0 f2 := { srcMap := m01, dstMap := m01, comm := PtMap.ext fun _ => rfl }
  let γ : ArrowHom finPtCat f1 f3 := { srcMap := m13, dstMap := m13, comm := PtMap.ext fun _ => rfl }
  let δ : ArrowHom finPtCat f2 f3 := { srcMap := m23, dstMap := m23, comm := PtMap.ext fun _ => rfl }
  have hP0 : IsPushout finPtCat m01 m01 m13 m23 := by
    refine ⟨PtMap.ext fun _ => rfl, ?_⟩
    intro Q u v _
    dsimp only [finPtCat] at Q u v
    let h : PtMap 2 Q :=
      ⟨fun t =>
        if ht : t.val < 2 then u.toFun ⟨t.val, ht⟩
        else v.toFun ⟨1, by omega⟩,
       by dsimp only; rw [dif_pos (by omega)]; exact u.map_zero⟩
    refine ⟨h, PtMap.ext fun a => ?_, PtMap.ext fun b => ?_, ?_⟩
    · change (if ht : a.val < 2 then u.toFun ⟨a.val, ht⟩ else _) = u.toFun a
      rw [dif_pos a.isLt]
    · by_cases hb : b.val = 0
      · have hb0 : b = ⟨0, by omega⟩ := Fin.ext hb
        change h.toFun (m23.toFun b) = v.toFun b
        rw [hb0, m23.map_zero, h.map_zero, v.map_zero]
      · have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by change b.val = 1; have := b.isLt; omega)
        rw [hb1]
        rfl
    · intro h' hh'1 hh'2
      apply PtMap.ext
      intro t
      by_cases ht : t.val < 2
      · have : t = m13.toFun ⟨t.val, ht⟩ := Fin.ext rfl
        rw [this]
        have h1 : h'.toFun (m13.toFun ⟨t.val, ht⟩) = u.toFun ⟨t.val, ht⟩ :=
          congrArg (fun m : PtMap 1 Q => m.toFun ⟨t.val, ht⟩) hh'1
        change h'.toFun (m13.toFun ⟨t.val, ht⟩) = h.toFun (m13.toFun ⟨t.val, ht⟩)
        rw [h1]
        dsimp only [h, m13]
        rw [dif_pos ht]
      · have ht2 : t = m23.toFun ⟨1, by omega⟩ :=
          Fin.ext (by change t.val = 2; have := t.isLt; omega)
        rw [ht2]
        have h2 : h'.toFun (m23.toFun ⟨1, by omega⟩) = v.toFun ⟨1, by omega⟩ :=
          congrArg (fun m : PtMap 1 Q => m.toFun ⟨1, by omega⟩) hh'2
        rw [h2]
        rfl
  have hm01Cof : finPtWaldhausen.Cof m01 :=
    fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega)
  have hTPush : IsPushout finPtCat (prodCyl.TMap α) (prodCyl.TMap β)
      (prodCyl.TMap γ) (prodCyl.TMap δ) := hPush α β γ δ hm01Cof hm01Cof hP0 hP0
  let target : Fin (prodObj 2 2 + 1) := ⟨5, by decide⟩
  let z1 : ∀ n, PtMap n 1 := fun _ => ⟨fun _ => ⟨0, by omega⟩, rfl⟩
  let h1 : PtMap (prodObj 2 2) 1 := z1 (prodObj 2 2)
  let h2 : PtMap (prodObj 2 2) 1 :=
    ⟨fun s => if s = target then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2),
     by rw [if_neg (by intro he; have := congrArg Fin.val he; simp [target] at this)]⟩
  have hγ2 : ptComp (prodCyl.TMap γ) h2 = z1 (prodObj 1 1) := PtMap.ext fun k => by
    let k' : Fin (prodObj 2 2 + 1) := (prodCyl.TMap γ).toFun k
    change (if k' = target then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2)) = _
    rw [if_neg]
    intro he
    have hv := congrArg Fin.val he
    change (decodeFst 1 1 k).val * 3 + (decodeSnd 1 1 k).val = 5 at hv
    have h1lt := (decodeFst 1 1 k).isLt
    have h2lt := (decodeSnd 1 1 k).isLt
    omega
  have hδ2 : ptComp (prodCyl.TMap δ) h2 = z1 (prodObj 1 1) := PtMap.ext fun k => by
    let k' : Fin (prodObj 2 2 + 1) := (prodCyl.TMap δ).toFun k
    change (if k' = target then (⟨1, by omega⟩ : Fin 2) else (⟨0, by omega⟩ : Fin 2)) = _
    rw [if_neg]
    intro he
    have hv := congrArg Fin.val he
    change (m23.toFun (decodeFst 1 1 k)).val * 3 + (m23.toFun (decodeSnd 1 1 k)).val = 5 at hv
    have h1v : (m23.toFun (decodeFst 1 1 k)).val = 0 ∨ (m23.toFun (decodeFst 1 1 k)).val = 2 := by
      dsimp only [m23]; split <;> simp
    have h2v : (m23.toFun (decodeSnd 1 1 k)).val = 0 ∨ (m23.toFun (decodeSnd 1 1 k)).val = 2 := by
      dsimp only [m23]; split <;> simp
    omega
  rcases hTPush.2 (z1 (prodObj 1 1)) (z1 (prodObj 1 1)) (PtMap.ext fun _ => rfl) with
    ⟨h, _, _, huniq⟩
  have heq : h1 = h2 :=
    (huniq h1 (PtMap.ext fun _ => rfl) (PtMap.ext fun _ => rfl)).trans (huniq h2 hγ2 hδ2).symm
  have hval := congrArg (fun m : PtMap (prodObj 2 2) 1 => (m.toFun target).val) heq
  simp [h1, h2, z1] at hval

end OMA.S_mo_162809

theorem OMA.solution : type_of% @OMA.S_mo_162809.main :=
  ⟨OMA.S_mo_162809.gunnar_implies_weibel,
   OMA.S_mo_162809.waldhausen_implies_weibel,
   ⟨OMA.S_mo_162809.finPtWaldhausen, OMA.S_mo_162809.prodCyl,
    OMA.S_mo_162809.prodCyl_isWeibel,
    OMA.S_mo_162809.prodCyl_not_gunnar,
    OMA.S_mo_162809.prodCyl_not_waldhausen⟩⟩
