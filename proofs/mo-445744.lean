import OMAStatements.S_mo_445744
import Mathlib

open OMA.S_mo_445744
namespace OMA.P_mo_445744

theorem collapse {C : StrictOmegaCat} {m k : Nat} (h : IsMCat C m) (hk : m ≤ k)
    (x : C.Cell (k + 1)) : C.tgt k x = C.src k x := by
  conv_lhs => rw [h k hk x, C.tgt_id]

theorem uniqueCell {C : StrictOmegaCat} {m k : Nat} (h : IsMCat C m) (hk : m ≤ k)
    {x y : C.Cell (k + 1)} (e : C.src k x = C.src k y) : x = y :=
  (h k hk x).trans ((congrArg (C.idCell k) e).trans (h k hk y).symm)

def Bijection.trans {A B D : Type} (e : Bijection A B) (f : Bijection B D) : Bijection A D :=
  ⟨fun a => f.toFun (e.toFun a), fun d => e.invFun (f.invFun d),
    fun a => by rw [f.left_inv, e.left_inv], fun d => by rw [e.right_inv, f.right_inv]⟩

def attach (T : SimplicialOrientalTower) (C : StrictOmegaCat) (n m k : Nat)
    (h : IsMCat C m) (hk : m ≤ k) :
    Bijection (OmegaFunctor (T.skel n (k + 1)) C)
      {f : OmegaFunctor (T.skel n k) C // ∀ σ, T.hemiSrc n k σ C f = T.hemiTgt n k σ C f} :=
  Bijection.trans (T.attach_step n k C) {
    toFun := fun p => ⟨p.val.1, fun σ =>
      (p.property σ).1.symm.trans ((collapse h hk (p.val.2 σ)).symm.trans (p.property σ).2)⟩
    invFun := fun f => ⟨(f.val, fun σ => C.idCell k (T.hemiSrc n k σ C f.val)), fun σ =>
      ⟨C.src_id _ _, (C.tgt_id _ _).trans (f.property σ)⟩⟩
    left_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext σ
        apply uniqueCell h hk
        exact (C.src_id _ _).trans (p.property σ).1.symm
    right_inv := fun _ => rfl }

def higher (T : SimplicialOrientalTower) (C : StrictOmegaCat) (n m k : Nat)
    (h : IsMCat C m) (hk : m ≤ k) :
    Bijection (OmegaFunctor (T.skel n (k + 1)) C) (OmegaFunctor (T.skel n (m + 1)) C) := by
  induction k with
  | zero =>
    have e : m = 0 := by omega
    subst m
    exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    by_cases e : m = k + 1
    · subst m
      exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    · have hmk : m ≤ k := by omega
      refine Bijection.trans (Bijection.trans (attach T C n m (k + 1) h hk) ?_) (ih hmk)
      exact ⟨Subtype.val, fun f => ⟨f, fun σ =>
        uniqueCell h hmk (T.hemi_parallel_src n k σ C f)⟩, fun _ => rfl, fun _ => rfl⟩

def zeroB (C : StrictOmegaCat) (h : IsMCat C 0) (n : Nat) :
    Bijection (Trunc0Simplex C n) (C.Cell 0) where
  toFun d := d.v 0
  invFun x := ⟨fun _ => x, fun _ _ _ => C.idCell 0 x, fun _ _ _ => C.src_id _ _,
    fun _ _ _ => C.tgt_id _ _⟩
  left_inv d := by
    have hv (i : Fin (n + 1)) : d.v 0 = d.v i := by
      by_cases hi : i = 0
      · rw [hi]
      · have hp : (0 : Fin (n + 1)).val < i.val := by
          have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
          change 0 < i.val
          omega
        exact (d.e_src 0 i hp).symm.trans
          ((collapse h (Nat.le_refl _) (d.e 0 i hp)).symm.trans (d.e_tgt 0 i hp))
    cases d with
    | mk v e es et =>
      congr
      · exact funext hv
      · funext i j p
        exact (congrArg (C.idCell 0) ((hv i).trans (es i j p).symm)).trans (h 0 (by omega) _).symm
  right_inv _ := rfl

def twoB (C : StrictOmegaCat) (h : IsMCat C 2) :
    Bijection (Trunc2O3Diagram C) {d : BdryO3Diagram C // d.hemiNeg = d.hemiPos} where
  toFun d := ⟨d.bdry, d.cell3_src.symm.trans
    ((collapse h (Nat.le_refl _) d.cell3).symm.trans d.cell3_tgt)⟩
  invFun d := ⟨d.val, C.idCell 2 d.val.hemiNeg, C.src_id _ _, (C.tgt_id _ _).trans d.property⟩
  left_inv d := by
    cases d
    congr
    exact uniqueCell h (Nat.le_refl _) ((C.src_id _ _).trans (by symm; assumption))
  right_inv _ := rfl

def chainEdge {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n) (i : Fin (n + 1)) :
    (j : Nat) → (hj : j < n + 1) → i.val < j →
      {e : C.Cell 1 // C.src 0 e = s.v i ∧ C.tgt 0 e = s.v ⟨j, hj⟩}
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | j + 1, hj, h =>
    let a := s.step ⟨j, by omega⟩
    if p : i.val < j then
      let b := chainEdge s i j (by omega) p
      let q := (s.step_src ⟨j, by omega⟩).trans b.property.2.symm
      ⟨C.comp 0 0 a b.val q, (C.src_comp_zero 0 a b.val q).trans b.property.1,
        (C.tgt_comp_zero 0 a b.val q).trans (s.step_tgt _)⟩
    else
      ⟨a, (s.step_src _).trans (congrArg s.v (Fin.ext (show j = i.val by omega))), s.step_tgt _⟩

theorem compCongr {C : StrictOmegaCat} {a b a' b' : C.Cell 1} (x : a = a') (y : b = b')
    (p : C.src 0 a = C.tgt 0 b) (q : C.src 0 a' = C.tgt 0 b') :
    C.comp 0 0 a b p = C.comp 0 0 a' b' q := by
  subst a'; subst b'; rfl

theorem edgeSplit {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n)
    (i j : Fin (n + 1)) (ij : i.val < j.val) (k : Nat) (hk : k < n + 1) (jk : j.val < k) :
    C.comp 0 0 (chainEdge s j k hk jk).val (chainEdge s i j.val j.isLt ij).val
      ((chainEdge s j k hk jk).property.1.trans (chainEdge s i j.val j.isLt ij).property.2.symm) =
    (chainEdge s i k hk (by omega)).val := by
  induction k with
  | zero => omega
  | succ k ih =>
    have ik : i.val < k := by omega
    have hkn : k < n + 1 := by omega
    rw [chainEdge, chainEdge]
    by_cases p : j.val < k
    · simp only [dif_pos p, dif_pos ik]
      let a := s.step ⟨k, by omega⟩
      let b := chainEdge s j k hkn p
      let c := chainEdge s i j.val j.isLt ij
      let e := chainEdge s i k hkn ik
      have hab : C.src 0 a = C.tgt 0 b.val := (s.step_src _).trans b.property.2.symm
      have hbc : C.src 0 b.val = C.tgt 0 c.val := b.property.1.trans c.property.2.symm
      have hleft : C.src 0 (C.comp 0 0 a b.val hab) = C.tgt 0 c.val :=
        (C.src_comp_zero 0 a b.val hab).trans hbc
      have hae : C.src 0 a = C.tgt 0 e.val := (s.step_src _).trans e.property.2.symm
      have hright : C.src 0 a = C.tgt 0 (C.comp 0 0 b.val c.val hbc) :=
        hab.trans (C.tgt_comp_zero 0 b.val c.val hbc).symm
      exact (C.comp_assoc 0 0 a b.val c.val hab hbc hleft hright).trans
        (compCongr rfl (ih hkn p) hright hae)
    · simp only [dif_neg p, dif_pos ik]
      have e : j.val = k := by omega
      cases j with
      | mk j hj =>
        dsimp at e
        subst j
        rfl

def fromSpine {C : StrictOmegaCat} {n : Nat} (s : SpineChain C n) : Trunc1Simplex C n where
  v := s.v
  e i j p := (chainEdge s i j.val j.isLt p).val
  e_src i j p := (chainEdge s i j.val j.isLt p).property.1
  e_tgt i j p := (chainEdge s i j.val j.isLt p).property.2
  face i j k p q := C.idCell 1 (chainEdge s i k.val k.isLt (Nat.lt_trans p q)).val
  face_src i j k p q := (C.src_id _ _).trans (edgeSplit s i j p k.val k.isLt q).symm
  face_tgt _ _ _ _ _ := C.tgt_id _ _

def toSpine {C : StrictOmegaCat} {n : Nat} (d : Trunc1Simplex C n) : SpineChain C n where
  v := d.v
  step i := d.e ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Nat.lt_succ_self _)
  step_src _ := d.e_src _ _ _
  step_tgt _ := d.e_tgt _ _ _

theorem edgeRecover {C : StrictOmegaCat} (h : IsMCat C 1) {n : Nat} (d : Trunc1Simplex C n)
    (i : Fin (n + 1)) (j : Nat) (hj : j < n + 1) (p : i.val < j) :
    (chainEdge (toSpine d) i j hj p).val = d.e i ⟨j, hj⟩ p := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [chainEdge]
    by_cases q : i.val < j
    · simp only [dif_pos q]
      let j' : Fin (n + 1) := ⟨j, by omega⟩
      let k' : Fin (n + 1) := ⟨j + 1, hj⟩
      have jk : j'.val < k'.val := Nat.lt_succ_self _
      refine (compCongr rfl (ih j'.isLt q) _ ((d.e_src j' k' jk).trans (d.e_tgt i j' q).symm)).trans ?_
      exact (d.face_src i j' k' q jk).symm.trans
        ((collapse h (Nat.le_refl _) _).symm.trans (d.face_tgt _ _ _ _ _))
    · simp only [dif_neg q]
      have e : i.val = j := by omega
      cases i with
      | mk i hi =>
        dsimp at e
        subst i
        rfl

def oneB (C : StrictOmegaCat) (h : IsMCat C 1) (n : Nat) :
    Bijection (Trunc1Simplex C n) (SpineChain C n) where
  toFun := toSpine
  invFun := fromSpine
  left_inv d := by
    have he : (fromSpine (toSpine d)).e = d.e := by
      funext i j p
      exact edgeRecover h d i j.val j.isLt p
    have hf : (fromSpine (toSpine d)).face = d.face := by
      funext i j k p q
      apply uniqueCell h (Nat.le_refl _)
      rw [(fromSpine (toSpine d)).face_src, d.face_src]
      exact compCongr (congrFun (congrFun (congrFun he j) k) q)
        (congrFun (congrFun (congrFun he i) j) p) _ _
    have hv : (fromSpine (toSpine d)).v = d.v := rfl
    generalize fromSpine (toSpine d) = d' at he hf hv ⊢
    cases d
    cases d'
    dsimp at he hf hv
    cases hv
    cases he
    cases hf
    rfl
  right_inv s := by
    have hs : (toSpine (fromSpine s)).step = s.step := by
      funext i
      change (chainEdge s ⟨i.val, _⟩ (i.val + 1) _ _).val = s.step i
      rw [chainEdge, dif_neg (Nat.lt_irrefl _)]
    have hv : (toSpine (fromSpine s)).v = s.v := rfl
    generalize toSpine (fromSpine s) = s' at hs hv ⊢
    cases s
    cases s'
    dsimp at hs hv
    cases hv
    cases hs
    rfl


abbrev WCell (k : Nat) := {x : ZMod 2 // k < 2 → x = 0}

def wz (k : Nat) : WCell k := ⟨0, fun _ => rfl⟩

def down (k : Nat) (x : WCell (k + 1)) : WCell k :=
  ⟨if k < 2 then 0 else x.val, fun h => if_pos h⟩

def up (k : Nat) (x : WCell k) : WCell (k + 1) :=
  ⟨x.val, fun h => x.property (by omega)⟩

theorem downUp (k : Nat) (x : WCell k) : down k (up k x) = x := by
  apply Subtype.ext
  change (if k < 2 then 0 else x.val) = x.val
  split_ifs with h
  · exact (x.property h).symm
  · rfl

abbrev WGlob : GlobularSet :=
  ⟨WCell, down, down, up, downUp, downUp, fun _ _ => rfl, fun _ _ => rfl⟩

def wcomp (j d : Nat) (x y : WCell (j + d + 1)) : WCell (j + d + 1) :=
  ⟨if j < 2 then x.val + y.val else x.val, fun h => by
    rw [if_pos (show j < 2 by omega), x.property h, y.property h, zero_add]⟩

theorem wdownComp (j d : Nat) (x y : WCell (j + d + 2)) :
    down (j + d + 1) (wcomp j (d + 1) x y) =
      wcomp j d (down (j + d + 1) x) (down (j + d + 1) y) := by
  by_cases h : j + d + 1 < 2
  · exact Subtype.ext ((down _ _).property h |>.trans ((wcomp _ _ _ _).property h).symm)
  · apply Subtype.ext
    simp [down, wcomp, h]

theorem wsrc (j d : Nat) (hj : ¬ j < 2) (x : WCell (j + d)) :
    (WGlob.iterSrc j d x).val = x.val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (WGlob.iterSrc j d (down (j + d) x)).val = x.val
    rw [ih]
    simp [down, show ¬ j + d < 2 by omega]

theorem wtgt (j d : Nat) (x : WCell (j + d)) :
    WGlob.iterTgt j d x = WGlob.iterSrc j d x := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih (down (j + d) x)

theorem wid (j d : Nat) (x : WCell j) : (WGlob.iterId j d x).val = x.val := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

def WCat : StrictOmegaCat where
  toGlobularSet := WGlob
  comp j d x y _ := wcomp j d x y
  src_comp_zero := by
    intro j x y h
    change down j (wcomp j 0 x y) = down j y
    by_cases hj : j < 2
    · exact Subtype.ext ((down _ _).property hj |>.trans ((down _ _).property hj).symm)
    · change down j x = down j y at h
      apply Subtype.ext
      simpa [down, wcomp, hj] using congrArg (fun a : WCell j => a.val) h
  tgt_comp_zero := by
    intro j x y _
    change down j (wcomp j 0 x y) = down j x
    by_cases hj : j < 2
    · exact Subtype.ext ((down _ _).property hj |>.trans ((down _ _).property hj).symm)
    · apply Subtype.ext
      simp [down, wcomp, hj]
  src_comp_succ := fun j d x y _ _ => wdownComp j d x y
  tgt_comp_succ := fun j d x y _ _ => wdownComp j d x y
  comp_id_left := by
    intro j d x _
    apply Subtype.ext
    change (wcomp j d (WGlob.iterId j (d + 1) (WGlob.iterTgt j (d + 1) x)) x).val = x.val
    by_cases hj : j < 2
    · simp only [wcomp, if_pos hj]
      let y := WGlob.iterTgt j (d + 1) x
      exact (congrArg (fun z : ZMod 2 => z + x.val) ((wid j (d + 1) y).trans (y.property hj))).trans
        (zero_add _)
    · simp only [wcomp, if_neg hj]
      exact (wid j (d + 1) _).trans
        ((congrArg (fun y : WCell j => y.val) (wtgt j (d + 1) x)).trans (wsrc j (d + 1) hj x))
  comp_id_right := by
    intro j d x _
    apply Subtype.ext
    change (wcomp j d x (WGlob.iterId j (d + 1) (WGlob.iterSrc j (d + 1) x))).val = x.val
    by_cases hj : j < 2
    · simp only [wcomp, if_pos hj]
      let y := WGlob.iterSrc j (d + 1) x
      exact (congrArg (fun z : ZMod 2 => x.val + z) ((wid j (d + 1) y).trans (y.property hj))).trans
        (add_zero _)
    · simp [wcomp, hj]
  comp_assoc := by
    intro j d x y z _ _ _ _
    apply Subtype.ext
    change (wcomp j d (wcomp j d x y) z).val = (wcomp j d x (wcomp j d y z)).val
    by_cases h : j < 2 <;> simp [wcomp, h, add_assoc]
  comp_idCell := by
    intro j d x y _ _
    apply Subtype.ext
    rfl
  interchange_2 := by
    intro x1 x2 y1 y2 _ _ _ _ _ _
    apply Subtype.ext
    exact add_add_add_comm (G := ZMod 2) x1.val y1.val x2.val y2.val

def exampleDiagram : BdryO3Diagram WCat where
  v0 := wz 0; v1 := wz 0; v2 := wz 0; v3 := wz 0
  e01 := wz 1; e02 := wz 1; e03 := wz 1; e12 := wz 1; e13 := wz 1; e23 := wz 1
  e01_src := rfl; e01_tgt := rfl; e02_src := rfl; e02_tgt := rfl
  e03_src := rfl; e03_tgt := rfl; e12_src := rfl; e12_tgt := rfl
  e13_src := rfl; e13_tgt := rfl; e23_src := rfl; e23_tgt := rfl
  f012 := ⟨1, fun h => (Nat.lt_irrefl _ h).elim⟩
  f013 := wz 2; f023 := wz 2; f123 := wz 2
  f012_src := by apply Subtype.ext; change (0 : ZMod 2) = 0 + 0; simp
  f012_tgt := rfl
  f013_src := by apply Subtype.ext; change (0 : ZMod 2) = 0 + 0; simp
  f013_tgt := rfl
  f023_src := by apply Subtype.ext; change (0 : ZMod 2) = 0 + 0; simp
  f023_tgt := rfl
  f123_src := by apply Subtype.ext; change (0 : ZMod 2) = 0 + 0; simp
  f123_tgt := rfl

end OMA.P_mo_445744

open OMA.P_mo_445744

theorem OMA.solution : type_of% @OMA.S_mo_445744.main := by
  refine ⟨?_, ?_, fun C h n => ⟨zeroB C h n⟩, fun C h n => ⟨oneB C h n⟩,
    fun C h => ⟨twoB C h⟩, ?_⟩
  · intro C m h
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      constructor
      · rintro ⟨x, hs, ht⟩
        exact hs.symm.trans ((collapse h (Nat.le_refl _) x).symm.trans ht)
      · rintro rfl
        exact ⟨C.idCell m u, C.src_id _ _, C.tgt_id _ _⟩
    · intro u x hs _
      exact (h m (Nat.le_refl _) x).trans (congrArg (C.idCell m) hs)
    · intro k hk u v he
      have e := uniqueCell h hk he
      subst v
      exact ⟨rfl, C.idCell (k + 1) u, C.src_id _ _, C.tgt_id _ _, fun y hs _ =>
        (h (k + 1) (by omega) y).trans (congrArg (C.idCell (k + 1)) hs)⟩
  · intro T n m hmn C h
    have e := T.skel_top n
    rw [← e]
    have hn : n - 1 + 1 = n := by omega
    generalize n - 1 = k at hn
    have hb := Bijection.trans (higher T C n m k h (by omega)) (attach T C n m m h (Nat.le_refl _))
    rw [hn] at hb
    refine ⟨Bijection.trans hb ⟨?_, ?_, ?_, ?_⟩⟩
    · exact fun f => ⟨f.val, fun σ => (T.hem_eq_iff n m σ C h f.val).mp (f.property σ)⟩
    · exact fun f => ⟨f.val, fun σ => (T.hem_eq_iff n m σ C h f.val).mpr (f.property σ)⟩
    · exact fun _ => rfl
    · exact fun _ => rfl
  · refine ⟨WCat, ?_, exampleDiagram, ?_⟩
    · intro k hk x
      apply Subtype.ext
      change x.val = (if k < 2 then 0 else x.val)
      rw [if_neg (by omega)]
    · intro e
      have eq := congrArg (fun x : WCell 2 => x.val) e
      change (0 + (0 + 1) : ZMod 2) = 0 + (0 + 0) at eq
      exact one_ne_zero (by simpa using eq : (1 : ZMod 2) = 0)
