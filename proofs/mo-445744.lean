import OMAStatements.S_mo_445744
import Mathlib

-- Problem: mo-445744
-- Upstream: https://mathoverflow.net/questions/445744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_445744
open OMA.S_mo_445744

def cells (k : Nat) := { b : Bool // k < 2 → b = false }

def down (k : Nat) (x : cells (k+1)) : cells k :=
  ⟨if k < 2 then false else x.val, by intro h; simp [h]⟩

def up (k : Nat) (x : cells k) : cells (k+1) :=
  ⟨x.val, fun h => x.property (by omega)⟩

theorem du (k : Nat) (x : cells k) : down k (up k x) = x := by
  apply Subtype.ext
  change (if k < 2 then false else x.val) = x.val
  split
  · exact (x.property ‹_›).symm
  · rfl

def G : GlobularSet where
  Cell := cells
  src := down
  tgt := down
  idCell := up
  src_id := du
  tgt_id := du
  glob_src := by intros; rfl
  glob_tgt := by intros; rfl

def val {k : Nat} (x : G.Cell k) : Bool := x.val

theorem ext {k} {x y : G.Cell k} (h : val x = val y) : x = y := Subtype.ext h

def mul (j d : Nat) (x y : G.Cell (j+d+1)) : G.Cell (j+d+1) :=
  ⟨if j < 2 then xor (val x) (val y) else val x, by
    intro h
    rw [show val x = false from x.property h, show val y = false from y.property h]
    simp⟩

theorem vs (j d : Nat) (x : G.Cell (j+d)) :
    val (G.iterSrc j d x) = if j < 2 then false else val x := by
  induction d with
  | zero =>
    split
    · exact x.property ‹_›
    · rfl
  | succ d ih =>
    rw [GlobularSet.iterSrc, ih]
    by_cases h : j < 2
    · simp [h]
    · simp [h, G, down, val, show ¬ j+d < 2 by omega]

theorem vt (j d : Nat) (x : G.Cell (j+d)) :
    val (G.iterTgt j d x) = if j < 2 then false else val x := by
  induction d with
  | zero =>
    split
    · exact x.property ‹_›
    · rfl
  | succ d ih =>
    rw [GlobularSet.iterTgt, ih]
    by_cases h : j < 2
    · simp [h]
    · simp [h, G, down, val, show ¬ j+d < 2 by omega]

theorem vi (j d : Nat) (x : G.Cell j) : val (G.iterId j d x) = val x := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem vm (j d : Nat) (x y : G.Cell (j+d+1)) :
    val (mul j d x y) = if j < 2 then xor (val x) (val y) else val x := rfl

theorem vd (k : Nat) (x : G.Cell (k+1)) :
    val (G.src k x) = if k < 2 then false else val x := rfl

theorem step (j d : Nat) (x y : G.Cell (j+d+2)) :
    G.src (j+d+1) (mul j (d+1) x y) =
      mul j d (G.src (j+d+1) x) (G.src (j+d+1) y) := by
  apply ext
  rw [vd, vm, vm, vd, vd]
  split <;> simp_all

def exampleCat : StrictOmegaCat where
  toGlobularSet := G
  comp j d x y _ := mul j d x y
  src_comp_zero := by
    intro j x y h
    change G.src j x = G.src j y at h
    apply ext
    rw [vd, vm, ← h, vd]
    split <;> simp_all
  tgt_comp_zero := by
    intro j x y _
    apply ext
    change val (G.src j (mul j 0 x y)) = val (G.src j x)
    rw [vd, vm, vd]
    split <;> simp_all
  src_comp_succ := fun j d x y _ _ => step j d x y
  tgt_comp_succ := fun j d x y _ _ => step j d x y
  comp_id_left := by
    intro j d x _
    apply ext
    rw [vm, vi, vt]
    split <;> simp
  comp_id_right := by
    intro j d x _
    apply ext
    rw [vm, vi, vs]
    split <;> simp
  comp_assoc := by
    intro j d x y z _ _ _ _
    apply ext
    simp only [vm]
    split <;> simp
  comp_idCell := by intros; apply ext; rfl
  interchange_2 := by
    intro a b c d _ _ _ _ _ _
    apply ext
    simp only [vm, Nat.zero_lt_succ, Nat.lt_succ_self, if_true]
    cases val a <;> cases val b <;> cases val c <;> cases val d <;> rfl

def bad : BdryO3Diagram exampleCat :=
  let a : exampleCat.Cell 0 := ⟨false, fun _ => rfl⟩
  let b : exampleCat.Cell 1 := ⟨false, fun _ => rfl⟩
  let c : exampleCat.Cell 2 := ⟨false, fun _ => rfl⟩
  let t : exampleCat.Cell 2 := ⟨true, by omega⟩
  ⟨a,a,a,a,b,b,b,b,b,b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
   t,c,c,c,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sep : bad.hemiNeg ≠ bad.hemiPos := by
  intro h
  exact Bool.noConfusion (show true = false from congrArg (@val 2) h)

variable {C : StrictOmegaCat} {m k n : Nat}

theorem st (H : IsMCat C m) (hk : m ≤ k) (x : C.Cell (k+1)) :
    C.src k x = C.tgt k x :=
  ((C.tgt_id k _).symm.trans (congrArg (C.tgt k) (H k hk x).symm))

theorem uniq (H : IsMCat C m) (hk : m ≤ k) {x y : C.Cell (k+1)}
    (h : C.src k x = C.src k y) : x = y :=
  (H k hk x).trans ((congrArg (C.idCell k) h).trans (H k hk y).symm)

def bij {A B : Type} (e : A ≃ B) : Bijection A B :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

def attach (T : SimplicialOrientalTower) (n k : Nat) (H : IsMCat C m) (hk : m ≤ k)
    (P : OmegaFunctor (T.skel n k) C → Prop)
    (hp : ∀ f, P f ↔ ∀ σ, T.hemiSrc n k σ C f = T.hemiTgt n k σ C f) :
    OmegaFunctor (T.skel n (k+1)) C ≃ {f // P f} := by
  let e := T.attach_step n k C
  refine Equiv.trans (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv) ?_
  refine ⟨fun p => ⟨p.val.1, (hp _).mpr fun σ =>
    (p.property σ).1.symm.trans ((st H hk _).trans (p.property σ).2)⟩,
    fun f => ⟨(f.val, fun σ => C.idCell k (T.hemiSrc n k σ C f.val)),
      fun σ => ⟨C.src_id k _, (C.tgt_id k _).trans ((hp _).mp f.property σ)⟩⟩,
    ?_, fun _ => rfl⟩
  intro p
  apply Subtype.ext
  apply Prod.ext
  · rfl
  funext σ
  exact uniq H hk ((C.src_id k _).trans (p.property σ).1.symm)

theorem tower (T : SimplicialOrientalTower) (n : Nat) (H : IsMCat C m)
    (hk : m < k) : Nonempty (OmegaFunctor (T.skel n k) C ≃
      { f : OmegaFunctor (T.skel n m) C // ∀ σ, f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) }) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨attach T n m H le_rfl _ fun f =>
      forall_congr' fun σ => (T.hem_eq_iff n m σ C H f).symm⟩
  | succ k hk ih =>
    obtain ⟨e⟩ := ih
    refine ⟨(attach T n k H (by omega) (fun _ => True) ?_).trans
      ((Equiv.subtypeUnivEquiv (fun _ => trivial)).trans e)⟩
    intro f
    cases k with
    | zero => omega
    | succ r =>
      exact iff_of_true trivial fun σ =>
        uniq H (by omega) (T.hemi_parallel_src n r σ C f)

abbrev Edge (C : StrictOmegaCat) (a b : C.Cell 0) :=
  {x : C.Cell 1 // C.src 0 x = a ∧ C.tgt 0 x = b}

variable {a b c d : C.Cell 0}

def joinE (x : Edge C b c) (y : Edge C a b) : Edge C a c :=
  ⟨C.comp 0 0 x.val y.val (x.property.1.trans y.property.2.symm),
   (C.src_comp_zero 0 _ _ _).trans y.property.1,
   (C.tgt_comp_zero 0 _ _ _).trans x.property.2⟩

theorem assocE (x : Edge C c d) (y : Edge C b c) (z : Edge C a b) :
    joinE x (joinE y z) = joinE (joinE x y) z := by
  apply Subtype.ext
  exact (C.comp_assoc 0 0 x.val y.val z.val _ _ _ _).symm

variable (s : SpineChain C n)

def path (i j : Fin (n+1)) (h : i.val < j.val) : Edge C (s.v i) (s.v j) :=
  let r : Fin n := ⟨i.val, by omega⟩
  let l : Fin (n+1) := ⟨i.val+1, by omega⟩
  if e : i.val+1 = j.val then
    ⟨s.step r, s.step_src r, (s.step_tgt r).trans (congrArg s.v (Fin.ext e))⟩
  else
    joinE (path l j (by dsimp [l]; omega)) ⟨s.step r, s.step_src r, s.step_tgt r⟩
termination_by j.val - i.val
decreasing_by omega

theorem pathJoin (i j k : Fin (n+1)) (h : i.val < j.val) (g : j.val < k.val) :
    joinE (path s j k g) (path s i j h) = path s i k (h.trans g) := by
  rw [path.eq_1 s i k, path.eq_1 s i j]
  simp only [dif_neg (show i.val+1 ≠ k.val by omega)]
  split
  next e =>
    obtain ⟨j, hj⟩ := j
    change i.val+1 = j at e
    subst j
    rfl
  next e =>
    rw [assocE, pathJoin _ j k]
termination_by j.val - i.val
decreasing_by omega

def fill : Trunc1Simplex C n where
  v := s.v
  e i j h := (path s i j h).val
  e_src i j h := (path s i j h).property.1
  e_tgt i j h := (path s i j h).property.2
  face i _j k h g := C.idCell 1 (path s i k (h.trans g)).val
  face_src i j k h g := (C.src_id 1 _).trans (congrArg Subtype.val (pathJoin s i j k h g).symm)
  face_tgt _ _ _ _ _ := C.tgt_id 1 _

def spine (t : Trunc1Simplex C n) : SpineChain C n where
  v := t.v
  step i := t.e i.castSucc i.succ (by simp)
  step_src i := t.e_src i.castSucc i.succ _
  step_tgt i := t.e_tgt i.castSucc i.succ _

theorem spineFill : spine (fill s) = s := by
  have he : (spine (fill s)).step = s.step := by
    funext i
    change (path s i.castSucc i.succ _).val = _
    rw [path]
    simp
  cases s
  simp only [spine, fill] at he ⊢
  rw [SpineChain.mk.injEq]
  exact ⟨rfl, he⟩

def edge (t : Trunc1Simplex C n) (i j : Fin (n+1)) (h : i.val < j.val) :
    Edge C (t.v i) (t.v j) := ⟨t.e i j h, t.e_src i j h, t.e_tgt i j h⟩

theorem recover (H : IsMCat C 1) (t : Trunc1Simplex C n)
    (i j : Fin (n+1)) (h : i.val < j.val) :
    path (spine t) i j h = edge t i j h := by
  rw [path]
  split
  next e =>
    obtain ⟨j, hj⟩ := j
    change i.val+1 = j at e
    subst j
    rfl
  next e =>
    let l : Fin (n+1) := ⟨i.val+1, by omega⟩
    have g : l.val < j.val := by dsimp [l]; omega
    rw [recover H t l j g]
    apply Subtype.ext
    exact (t.face_src i l j (Nat.lt_succ_self _) g).symm.trans
      ((st H le_rfl _).trans (t.face_tgt i l j _ g))
termination_by j.val - i.val
decreasing_by omega

theorem fillSpine (H : IsMCat C 1) (t : Trunc1Simplex C n) :
    fill (spine t) = t := by
  have he : (fill (spine t)).e = t.e :=
    funext fun i => funext fun j => funext fun h => congrArg Subtype.val (recover H t i j h)
  have hf : (fill (spine t)).face = t.face := by
    funext i j k h g
    apply uniq H le_rfl
    rw [st H le_rfl, st H le_rfl (t.face i j k h g), Trunc1Simplex.face_tgt,
      Trunc1Simplex.face_tgt, he]
  cases t
  rw [show ∀ x y : Trunc1Simplex C n, x = y ↔ x.v = y.v ∧ x.e = y.e ∧ x.face = y.face by
    rintro ⟨⟩ ⟨⟩; exact Trunc1Simplex.mk.injEq .. |>.to_iff]
  exact ⟨rfl, he, hf⟩

def const0 (n : Nat) (x : C.Cell 0) : Trunc0Simplex C n :=
  ⟨fun _ => x, fun _ _ _ => C.idCell 0 x, fun _ _ _ => C.src_id 0 x,
    fun _ _ _ => C.tgt_id 0 x⟩

theorem rec0 (H : IsMCat C 0) (t : Trunc0Simplex C n) : const0 n (t.v 0) = t := by
  have hv : ∀ i, t.v 0 = t.v i := by
    intro i
    by_cases h : i = 0
    · rw [h]
    have g : (0 : Fin (n+1)).val < i.val := Fin.pos_of_ne_zero h
    exact (t.e_src 0 i g).symm.trans ((st H le_rfl _).trans (t.e_tgt 0 i g))
  have he : (const0 n (t.v 0)).e = t.e := by
    funext i j h
    exact uniq H le_rfl ((C.src_id 0 _).trans ((hv i).trans (t.e_src i j h).symm))
  cases t
  unfold const0
  rw [Trunc0Simplex.mk.injEq]
  exact ⟨funext hv, he⟩

end OMA.Aux_mo_445744

open OMA.S_mo_445744 OMA.Aux_mo_445744

theorem OMA.solution : type_of% @OMA.S_mo_445744.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C m H
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      constructor
      · rintro ⟨x, rfl, rfl⟩
        exact st H le_rfl x
      · rintro rfl
        exact ⟨_, C.src_id m u, C.tgt_id m u⟩
    · rintro _ x rfl _
      exact H m le_rfl x
    · intro k hk u v h
      obtain rfl := uniq H hk h
      exact ⟨rfl, _, C.src_id _ u, C.tgt_id _ u,
        fun y hy _ => (H _ (by omega) y).trans (congrArg _ hy)⟩
  · intro T n m h C H
    rw [← T.skel_top n]
    obtain ⟨e⟩ := tower T n H h
    exact ⟨bij e⟩
  · intro C H n
    exact ⟨⟨fun t => t.v 0, const0 n, rec0 H, fun _ => rfl⟩⟩
  · intro C H n
    exact ⟨⟨spine, fill, fillSpine H, spineFill⟩⟩
  · intro C H
    refine ⟨⟨fun t => ⟨t.bdry, t.cell3_src.symm.trans ((st H le_rfl _).trans t.cell3_tgt)⟩,
      fun d => ⟨d.val, C.idCell 2 d.val.hemiNeg, C.src_id 2 _,
        (C.tgt_id 2 _).trans d.property⟩, ?_, fun _ => rfl⟩⟩
    rintro ⟨d,x,h,_⟩
    simp only [Trunc2O3Diagram.mk.injEq, true_and]
    exact ((H 2 le_rfl x).trans (congrArg _ h)).symm
  · refine ⟨exampleCat, ?_, bad, sep⟩
    intro k hk x
    apply OMA.Aux_mo_445744.ext
    change val x = val (G.src k x)
    exact (vd k x |>.trans (if_neg (by omega))).symm
