import OMAStatements.S_mo_445744

-- Crux, the spine interval composition invariant:
-- ∀ (C : StrictOmegaCat) (n : Nat) (s : SpineChain C n)
--   (i : Fin (n + 1)) (j k : Nat) (hj : j < n + 1) (hk : k < n + 1)
--   (hij : i.val ≤ j) (hjk : j ≤ k),
--   spinePath s i k hk (Nat.le_trans hij hjk) =
--     spineComp (spinePath s ⟨j, hj⟩ k hk hjk) (spinePath s i j hj hij).

namespace OMA.Mo445744
open OMA.S_mo_445744

private theorem sameSrc {C : StrictOmegaCat} {m k : Nat}
    (hC : IsMCat C m) (hk : m ≤ k) {x y : C.Cell (k + 1)}
    (h : C.src k x = C.src k y) : x = y :=
  (hC k hk x).trans ((congrArg (C.idCell k) h).trans (hC k hk y).symm)

private theorem tgtEqSrc {C : StrictOmegaCat} {m k : Nat}
    (hC : IsMCat C m) (hk : m ≤ k) (x : C.Cell (k + 1)) :
    C.tgt k x = C.src k x :=
  (congrArg (C.tgt k) (hC k hk x)).trans (C.tgt_id k _)

private theorem compCongr {C : StrictOmegaCat} {j d : Nat}
    {x x' y y' : C.Cell (j + d + 1)} (hx : x = x') (hy : y = y')
    {h : C.iterSrc j (d + 1) x = C.iterTgt j (d + 1) y}
    {h' : C.iterSrc j (d + 1) x' = C.iterTgt j (d + 1) y'} :
    C.comp j d x y h = C.comp j d x' y' h' := by
  cases hx
  cases hy
  rfl

private def SpineHom {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i j : Fin (n + 1)) :=
  {x : C.Cell 1 // C.src 0 x = s.v i ∧ C.tgt 0 x = s.v j}

private def spineId {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    {i j : Fin (n + 1)} (h : i = j) : SpineHom s i j :=
  ⟨C.idCell 0 (s.v i), C.src_id 0 _, (C.tgt_id 0 _).trans (congrArg s.v h)⟩

private def spineComp {C : StrictOmegaCat} {n : Nat}
    {s : SpineChain C n} {i j k : Fin (n + 1)}
    (x : SpineHom s j k) (y : SpineHom s i j) : SpineHom s i k :=
  let h := x.property.1.trans y.property.2.symm
  ⟨C.comp 0 0 x.val y.val h, (C.src_comp_zero 0 _ _ h).trans y.property.1,
    (C.tgt_comp_zero 0 _ _ h).trans x.property.2⟩

private theorem spineAssoc {C : StrictOmegaCat} {n : Nat} {s : SpineChain C n}
    {i j k l : Fin (n + 1)}
    (x : SpineHom s k l) (y : SpineHom s j k) (z : SpineHom s i j) :
    spineComp (spineComp x y) z = spineComp x (spineComp y z) := by
  apply Subtype.ext
  exact C.comp_assoc 0 0 x.val y.val z.val _ _ _ _

private theorem spineIdRight {C : StrictOmegaCat} {n : Nat} {s : SpineChain C n}
    {i j : Fin (n + 1)} (x : SpineHom s i j) :
    spineComp x (spineId s (rfl : i = i)) = x := by
  apply Subtype.ext
  change C.comp 0 0 x.val (C.idCell 0 (s.v i)) _ = x.val
  exact (compCongr rfl (congrArg (C.idCell 0) x.property.1.symm)).trans
    (C.comp_id_right 0 0 x.val (C.tgt_id 0 _).symm)

private theorem spineIdLeft {C : StrictOmegaCat} {n : Nat} {s : SpineChain C n}
    {i j : Fin (n + 1)} (x : SpineHom s i j) :
    spineComp (spineId s (rfl : j = j)) x = x := by
  apply Subtype.ext
  change C.comp 0 0 (C.idCell 0 (s.v j)) x.val _ = x.val
  exact (compCongr (congrArg (C.idCell 0) x.property.2.symm) rfl).trans
    (C.comp_id_left 0 0 x.val (C.src_id 0 _))

private def spineStep {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (k : Nat) (hk : k < n) :
    SpineHom s ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
  ⟨s.step ⟨k, hk⟩, s.step_src _, s.step_tgt _⟩

private def spinePath {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i : Fin (n + 1)) :
    (k : Nat) → (hk : k < n + 1) → i.val ≤ k → SpineHom s i ⟨k, hk⟩
  | 0, _, h => spineId s (Fin.ext (Nat.eq_zero_of_le_zero h))
  | k + 1, _, h =>
    if he : i.val = k + 1 then spineId s (Fin.ext he)
    else spineComp (spineStep s k (by omega)) (spinePath s i k (by omega) (by omega))

private theorem spinePathSelf {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i : Fin (n + 1)) :
    spinePath s i i.val i.isLt (Nat.le_refl _) = spineId s (rfl : i = i) := by
  cases i with
  | mk i hi =>
    cases i <;> simp [spinePath]

private theorem spinePathSucc {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i : Fin (n + 1)) (k : Nat) (hk : k < n) (hi : i.val ≤ k) :
    spinePath s i (k + 1) (by omega) (by omega) =
      spineComp (spineStep s k hk) (spinePath s i k (by omega) hi) := by
  simp only [spinePath, dif_neg (show i.val ≠ k + 1 by omega)]

private theorem spinePathStep {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (j : Nat) (hj : j < n) :
    spinePath s ⟨j, by omega⟩ (j + 1) (by omega) (Nat.le_succ j) = spineStep s j hj := by
  rw [spinePathSucc s ⟨j, by omega⟩ j hj (Nat.le_refl _),
    spinePathSelf s ⟨j, by omega⟩]
  exact spineIdRight _

private theorem spinePathSplit {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i : Fin (n + 1)) (j k : Nat) (hj : j < n + 1) (hk : k < n + 1)
    (hij : i.val ≤ j) (hjk : j ≤ k) :
    spinePath s i k hk (Nat.le_trans hij hjk) =
      spineComp (spinePath s ⟨j, hj⟩ k hk hjk) (spinePath s i j hj hij) := by
  induction k with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rw [spinePathSelf s ⟨0, hj⟩]
    exact (spineIdLeft _).symm
  | succ k ih =>
    by_cases he : j = k + 1
    · subst j
      rw [spinePathSelf s ⟨k + 1, hj⟩]
      exact (spineIdLeft _).symm
    · have hjk' : j ≤ k := by omega
      have hkn : k < n := by omega
      rw [spinePathSucc s i k hkn (Nat.le_trans hij hjk'),
        spinePathSucc s ⟨j, hj⟩ k hkn hjk',
        ih (by omega) hjk', spineAssoc]

private def simplexSpine {C : StrictOmegaCat} {n : Nat} (t : Trunc1Simplex C n) :
    SpineChain C n where
  v := t.v
  step i := t.e ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.lt_succ_self _)
  step_src i := t.e_src ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ _ _
  step_tgt i := t.e_tgt _ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ _

private def simplexEdge {C : StrictOmegaCat} {n : Nat} (t : Trunc1Simplex C n)
    (i j : Fin (n + 1)) (h : i.val < j.val) : SpineHom (simplexSpine t) i j :=
  ⟨t.e i j h, t.e_src i j h, t.e_tgt i j h⟩

private theorem simplexEdgeComp {C : StrictOmegaCat} {n : Nat} (hC : IsMCat C 1)
    (t : Trunc1Simplex C n) (i j k : Fin (n + 1))
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    spineComp (simplexEdge t j k hjk) (simplexEdge t i j hij) =
      simplexEdge t i k (Nat.lt_trans hij hjk) := by
  apply Subtype.ext
  exact (t.face_src i j k hij hjk).symm.trans
    ((tgtEqSrc hC (Nat.le_refl 1) _).symm.trans (t.face_tgt i j k hij hjk))

private theorem spinePathRecoversEdge {C : StrictOmegaCat} {n : Nat} (hC : IsMCat C 1)
    (t : Trunc1Simplex C n) (i : Fin (n + 1)) (k : Nat) (hk : k < n + 1)
    (hi : i.val < k) :
    spinePath (simplexSpine t) i k hk (Nat.le_of_lt hi) = simplexEdge t i ⟨k, hk⟩ hi := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hkn : k < n := by omega
    by_cases he : i.val = k
    · obtain ⟨a, ha⟩ := i
      change a = k at he
      subst a
      rw [spinePathStep (simplexSpine t) k hkn]
      rfl
    · have hik : i.val < k := by omega
      rw [spinePathSucc (simplexSpine t) i k hkn (Nat.le_of_lt hik), ih (by omega) hik]
      exact simplexEdgeComp hC t i ⟨k, by omega⟩ ⟨k + 1, hk⟩ hik (Nat.lt_succ_self k)

private def spineSimplex {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n) :
    Trunc1Simplex C n where
  v := s.v
  e i j h := (spinePath s i j.val j.isLt (Nat.le_of_lt h)).val
  e_src i j h := (spinePath s i j.val j.isLt (Nat.le_of_lt h)).property.1
  e_tgt i j h := (spinePath s i j.val j.isLt (Nat.le_of_lt h)).property.2
  face i j k hij hjk := C.idCell 1 (spinePath s i k.val k.isLt (Nat.le_of_lt (Nat.lt_trans hij hjk))).val
  face_src i j k hij hjk := by
    rw [C.src_id]
    exact congrArg Subtype.val (spinePathSplit s i j.val k.val j.isLt k.isLt (Nat.le_of_lt hij) (Nat.le_of_lt hjk))
  face_tgt _ _ _ _ _ := C.tgt_id 1 _

private theorem trunc1Ext {C : StrictOmegaCat} {n : Nat} {x y : Trunc1Simplex C n}
    (hv : x.v = y.v) (he : x.e = y.e) (hf : x.face = y.face) : x = y := by
  cases x
  cases y
  cases hv
  cases he
  cases hf
  rfl

private theorem spineExt {C : StrictOmegaCat} {n : Nat} {x y : SpineChain C n}
    (hv : x.v = y.v) (hs : x.step = y.step) : x = y := by
  cases x
  cases y
  cases hv
  cases hs
  rfl

private def trunc1Bijection {C : StrictOmegaCat} (hC : IsMCat C 1) (n : Nat) :
    Bijection (Trunc1Simplex C n) (SpineChain C n) where
  toFun := simplexSpine
  invFun := spineSimplex
  left_inv t := by
    have he : (spineSimplex (simplexSpine t)).e = t.e := by
      funext i j h
      exact congrArg Subtype.val (spinePathRecoversEdge hC t i j.val j.isLt h)
    refine trunc1Ext (x := spineSimplex (simplexSpine t)) (y := t) rfl he ?_
    funext i j k hij hjk
    apply sameSrc hC (Nat.le_refl 1)
    rw [Trunc1Simplex.face_src, Trunc1Simplex.face_src]
    exact compCongr (congrFun (congrFun (congrFun he j) k) hjk)
      (congrFun (congrFun (congrFun he i) j) hij)
  right_inv s := by
    refine spineExt (x := simplexSpine (spineSimplex s)) (y := s) rfl ?_
    funext i
    exact congrArg Subtype.val (spinePathStep s i.val i.isLt)

private def bijTrans {A B D : Type} (f : Bijection A B) (g : Bijection B D) :
    Bijection A D where
  toFun a := g.toFun (f.toFun a)
  invFun d := f.invFun (g.invFun d)
  left_inv a := (congrArg f.invFun (g.left_inv (f.toFun a))).trans (f.left_inv a)
  right_inv d := (congrArg g.toFun (f.right_inv (g.invFun d))).trans (g.right_inv d)

private def bijRefl (A : Type) : Bijection A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

private def subtypeForget {A : Type} {P : A → Prop} (h : ∀ a, P a) :
    Bijection {a // P a} A :=
  ⟨Subtype.val, fun a => ⟨a, h a⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

private def subtypeChange {A : Type} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    Bijection {a // P a} {a // Q a} :=
  ⟨fun a => ⟨a.val, (h a.val).mp a.property⟩,
   fun a => ⟨a.val, (h a.val).mpr a.property⟩,
   fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩

private def towerStep (T : SimplicialOrientalTower) (n m k : Nat) (C : StrictOmegaCat)
    (hC : IsMCat C m) (hk : m ≤ k) :
    Bijection (OmegaFunctor (T.skel n (k + 1)) C)
      {f : OmegaFunctor (T.skel n k) C //
        ∀ σ : T.Simplex n (k + 1), T.hemiSrc n k σ C f = T.hemiTgt n k σ C f} := by
  refine bijTrans (T.attach_step n k C) ?_
  refine
    { toFun := fun p => ⟨p.val.1, ?_⟩
      invFun := fun f => ⟨(f.val, fun σ => C.idCell k (T.hemiSrc n k σ C f.val)), ?_⟩
      left_inv := ?_
      right_inv := fun _ => Subtype.ext rfl }
  · intro σ
    exact (p.property σ).1.symm.trans ((tgtEqSrc hC hk _).symm.trans (p.property σ).2)
  · intro σ
    exact ⟨C.src_id k _, (C.tgt_id k _).trans (f.property σ)⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext σ
      exact ((hC k hk (p.val.2 σ)).trans (congrArg (C.idCell k) (p.property σ).1)).symm

private def towerHighStep (T : SimplicialOrientalTower) (n m k : Nat) (C : StrictOmegaCat)
    (hC : IsMCat C m) (hk : m + 1 ≤ k) :
    Bijection (OmegaFunctor (T.skel n (k + 1)) C) (OmegaFunctor (T.skel n k) C) := by
  cases k with
  | zero => omega
  | succ k =>
    refine bijTrans (towerStep T n m (k + 1) C hC (by omega)) (subtypeForget ?_)
    intro f σ
    exact sameSrc hC (show m ≤ k by omega) (T.hemi_parallel_src n k σ C f)

private theorem towerAbove (T : SimplicialOrientalTower) (n m k : Nat) (C : StrictOmegaCat)
    (hC : IsMCat C m) (hk : m + 1 ≤ k) :
    Nonempty (Bijection (OmegaFunctor (T.skel n k) C) (OmegaFunctor (T.skel n (m + 1)) C)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : m + 1 ≤ k
    · obtain ⟨f⟩ := ih h
      exact ⟨bijTrans (towerHighStep T n m k C hC h) f⟩
    · have he : k = m := by omega
      subst k
      exact ⟨bijRefl _⟩

private theorem towerBijection (T : SimplicialOrientalTower) (n m : Nat) (hm : m < n)
    (C : StrictOmegaCat) (hC : IsMCat C m) :
    Nonempty (Bijection (OmegaFunctor (T.O n) C)
      {f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1), f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ)}) := by
  rw [← T.skel_top n]
  obtain ⟨f⟩ := towerAbove T n m n C hC hm
  refine ⟨bijTrans (bijTrans f (towerStep T n m m C hC (Nat.le_refl m))) (subtypeChange ?_)⟩
  intro g
  exact forall_congr' (fun σ => T.hem_eq_iff n m σ C hC g)

private theorem trunc0Ext {C : StrictOmegaCat} {n : Nat} {x y : Trunc0Simplex C n}
    (hv : x.v = y.v) (he : x.e = y.e) : x = y := by
  cases x
  cases y
  cases hv
  cases he
  rfl

private theorem trunc0Vertex {C : StrictOmegaCat} {n : Nat} (hC : IsMCat C 0)
    (t : Trunc0Simplex C n) (i : Fin (n + 1)) : t.v i = t.v 0 := by
  by_cases h : i = 0
  · exact congrArg t.v h
  · have hp : (0 : Fin (n + 1)).val < i.val := by
      change 0 < i.val
      exact Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
    exact (t.e_tgt 0 i hp).symm.trans ((tgtEqSrc hC (Nat.le_refl 0) _).trans (t.e_src 0 i hp))

private def trunc0Bijection {C : StrictOmegaCat} (hC : IsMCat C 0) (n : Nat) :
    Bijection (Trunc0Simplex C n) (C.Cell 0) where
  toFun t := t.v 0
  invFun v :=
    { v := fun _ => v
      e := fun _ _ _ => C.idCell 0 v
      e_src := fun _ _ _ => C.src_id 0 v
      e_tgt := fun _ _ _ => C.tgt_id 0 v }
  left_inv t := by
    apply trunc0Ext
    · funext i
      exact (trunc0Vertex hC t i).symm
    · funext i j h
      exact sameSrc hC (Nat.le_refl 0)
        ((C.src_id 0 _).trans ((trunc0Vertex hC t i).symm.trans (t.e_src i j h).symm))
  right_inv _ := rfl

private theorem trunc2Ext {C : StrictOmegaCat} {x y : Trunc2O3Diagram C}
    (hb : x.bdry = y.bdry) (hc : x.cell3 = y.cell3) : x = y := by
  cases x
  cases y
  cases hb
  cases hc
  rfl

private def trunc2Bijection {C : StrictOmegaCat} (hC : IsMCat C 2) :
    Bijection (Trunc2O3Diagram C) {d : BdryO3Diagram C // d.hemiNeg = d.hemiPos} where
  toFun t := ⟨t.bdry,
    t.cell3_src.symm.trans ((tgtEqSrc hC (Nat.le_refl 2) t.cell3).symm.trans t.cell3_tgt)⟩
  invFun d :=
    { bdry := d.val
      cell3 := C.idCell 2 d.val.hemiNeg
      cell3_src := C.src_id 2 _
      cell3_tgt := (C.tgt_id 2 _).trans d.property }
  left_inv t := trunc2Ext rfl (sameSrc hC (Nat.le_refl 2) ((C.src_id 2 _).trans t.cell3_src.symm))
  right_inv _ := Subtype.ext rfl

private abbrev ModelCell (k : Nat) := {a : Nat // k < 2 → a = 0}

private def modelBoundary (k : Nat) (x : ModelCell (k + 1)) : ModelCell k :=
  ⟨if k < 2 then 0 else x.val, by intro h; simp [h]⟩

private def modelId (k : Nat) (x : ModelCell k) : ModelCell (k + 1) :=
  ⟨x.val, fun h => x.property (by omega)⟩

private theorem modelBoundaryId (k : Nat) (x : ModelCell k) :
    modelBoundary k (modelId k x) = x := by
  apply Subtype.ext
  change (if k < 2 then 0 else x.val) = x.val
  by_cases h : k < 2
  · simp [h, x.property h]
  · simp [h]

private abbrev modelGlob : GlobularSet where
  Cell := ModelCell
  src := modelBoundary
  tgt := modelBoundary
  idCell := modelId
  src_id := modelBoundaryId
  tgt_id := modelBoundaryId
  glob_src := by intros; rfl
  glob_tgt := by intros; rfl

private theorem modelIterSrc (j d : Nat) (x : ModelCell (j + d)) :
    (modelGlob.iterSrc j d x).val = if j < 2 then 0 else x.val := by
  induction d with
  | zero =>
    change x.val = _
    by_cases hj : j < 2
    · simp [hj, x.property hj]
    · simp [hj]
  | succ d ih =>
    change (modelGlob.iterSrc j d (modelBoundary (j + d) x)).val = _
    rw [ih]
    by_cases hj : j < 2
    · simp [hj]
    · have h : ¬j + d < 2 := by omega
      simp [hj, modelBoundary, h]

private theorem modelIterSrcTgt (j d : Nat) (x : ModelCell (j + d)) :
    modelGlob.iterSrc j d x = modelGlob.iterTgt j d x := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (modelBoundary (j + d) x)

private theorem modelIterTgt (j d : Nat) (x : ModelCell (j + d)) :
    (modelGlob.iterTgt j d x).val = if j < 2 then 0 else x.val := by
  rw [← modelIterSrcTgt, modelIterSrc]

private theorem modelIterId (j d : Nat) (x : ModelCell j) :
    (modelGlob.iterId j d x).val = x.val := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

private def modelCompValue (j x y : Nat) : Nat :=
  if j < 2 then x + y else x

private def modelComp (j d : Nat) (x y : ModelCell (j + d + 1)) : ModelCell (j + d + 1) :=
  ⟨modelCompValue j x.val y.val, by
    intro h
    simp [modelCompValue, x.property h, y.property h]⟩

private theorem modelBoundaryComp (j d : Nat) (x y : ModelCell (j + (d + 1) + 1)) :
    modelBoundary (j + d + 1) (modelComp j (d + 1) x y) =
      modelComp j d (modelBoundary (j + d + 1) x) (modelBoundary (j + d + 1) y) := by
  apply Subtype.ext
  change (if j + d + 1 < 2 then 0 else modelCompValue j x.val y.val) =
    modelCompValue j (if j + d + 1 < 2 then 0 else x.val)
      (if j + d + 1 < 2 then 0 else y.val)
  by_cases h : j + d + 1 < 2
  · simp [h, modelCompValue]
  · simp [h]

private def modelCat : StrictOmegaCat where
  toGlobularSet := modelGlob
  comp j d x y _ := modelComp j d x y
  src_comp_zero j x y h := by
    apply Subtype.ext
    change (if j < 2 then 0 else modelCompValue j x.val y.val) =
      (if j < 2 then 0 else y.val)
    by_cases hj : j < 2
    · simp [hj]
    · have hv := congrArg Subtype.val h
      simpa [modelCompValue, hj, modelIterSrc, modelIterTgt] using hv
  tgt_comp_zero j x y _ := by
    apply Subtype.ext
    change (if j < 2 then 0 else modelCompValue j x.val y.val) =
      (if j < 2 then 0 else x.val)
    by_cases hj : j < 2 <;> simp [modelCompValue, hj]
  src_comp_succ j d x y _ _ := modelBoundaryComp j d x y
  tgt_comp_succ j d x y _ _ := modelBoundaryComp j d x y
  comp_id_left j d x _ := by
    apply Subtype.ext
    change modelCompValue j (modelGlob.iterId j (d + 1) (modelGlob.iterTgt j (d + 1) x)).val x.val =
      x.val
    rw [modelIterId, modelIterTgt]
    by_cases hj : j < 2 <;> simp [modelCompValue, hj]
  comp_id_right j d x _ := by
    apply Subtype.ext
    change modelCompValue j x.val (modelGlob.iterId j (d + 1) (modelGlob.iterSrc j (d + 1) x)).val =
      x.val
    rw [modelIterId, modelIterSrc]
    by_cases hj : j < 2 <;> simp [modelCompValue, hj]
  comp_assoc j d x y z _ _ _ _ := by
    apply Subtype.ext
    change modelCompValue j (modelCompValue j x.val y.val) z.val =
      modelCompValue j x.val (modelCompValue j y.val z.val)
    by_cases hj : j < 2 <;> simp [modelCompValue, hj, Nat.add_assoc]
  comp_idCell j d x y _ _ := by
    apply Subtype.ext
    rfl
  interchange_2 x1 x2 y1 y2 _ _ _ _ _ _ := by
    apply Subtype.ext
    change (x1.val + y1.val) + (x2.val + y2.val) =
      (x1.val + x2.val) + (y1.val + y2.val)
    ac_rfl

private theorem modelIs2 : IsMCat modelCat 2 := by
  intro k hk x
  apply Subtype.ext
  change x.val = (if k < 2 then 0 else x.val)
  simp [Nat.not_lt_of_ge hk]

private def modelZero (k : Nat) : modelCat.Cell k := ⟨0, fun _ => rfl⟩

private def modelDiagram : BdryO3Diagram modelCat where
  v0 := modelZero 0
  v1 := modelZero 0
  v2 := modelZero 0
  v3 := modelZero 0
  e01 := modelZero 1
  e02 := modelZero 1
  e03 := modelZero 1
  e12 := modelZero 1
  e13 := modelZero 1
  e23 := modelZero 1
  e01_src := rfl
  e01_tgt := rfl
  e02_src := rfl
  e02_tgt := rfl
  e03_src := rfl
  e03_tgt := rfl
  e12_src := rfl
  e12_tgt := rfl
  e13_src := rfl
  e13_tgt := rfl
  e23_src := rfl
  e23_tgt := rfl
  f012 := ⟨1, by omega⟩
  f013 := modelZero 2
  f023 := modelZero 2
  f123 := modelZero 2
  f012_src := rfl
  f012_tgt := rfl
  f013_src := rfl
  f013_tgt := rfl
  f023_src := rfl
  f023_tgt := rfl
  f123_src := rfl
  f123_tgt := rfl

private theorem modelUnequal : modelDiagram.hemiNeg ≠ modelDiagram.hemiPos := by
  intro h
  exact Nat.one_ne_zero (congrArg Subtype.val h)

end OMA.Mo445744

open OMA.S_mo_445744 OMA.Mo445744 in
theorem OMA.solution : type_of% @OMA.S_mo_445744.main := by
  refine ⟨?_, towerBijection, ?_, ?_, ?_, ⟨modelCat, modelIs2, modelDiagram, modelUnequal⟩⟩
  · intro C m hC
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      constructor
      · rintro ⟨x, hs, ht⟩
        exact hs.symm.trans ((tgtEqSrc hC (Nat.le_refl m) x).symm.trans ht)
      · intro he
        exact ⟨C.idCell m u, C.src_id m u, (C.tgt_id m u).trans he⟩
    · intro u x hs _
      exact (hC m (Nat.le_refl m) x).trans (congrArg (C.idCell m) hs)
    · intro k hk u v hs
      have he := sameSrc hC hk hs
      refine ⟨he, C.idCell (k + 1) u, C.src_id (k + 1) u,
        (C.tgt_id (k + 1) u).trans he, ?_⟩
      intro y hy _
      exact (hC (k + 1) (Nat.le_succ_of_le hk) y).trans (congrArg (C.idCell (k + 1)) hy)
  · intro C hC n
    exact ⟨trunc0Bijection hC n⟩
  · intro C hC n
    exact ⟨trunc1Bijection hC n⟩
  · intro C hC
    exact ⟨trunc2Bijection hC⟩
