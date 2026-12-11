import OMAStatements.S_mo_51099
import Mathlib

open OMA.S_mo_51099

namespace OMA.P_mo_51099

abbrev D := stdSimplex 1

lemma hext {X Y : SimpSet} {f g : SimpHom X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have hh : f.app = g.app := funext fun n => funext (h n)
  cases f; cases g; cases hh; rfl

lemma mext {m n : Nat} {f g : MonoMap m n} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  have hh : f.fn = g.fn := funext h
  cases f; cases g; cases hh; rfl

lemma oext {S : SimpSet} {p q : Over S} {f g : OverHom p q} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def cm {m n : Nat} (b : Fin (n+1)) : MonoMap m n := ⟨fun _ => b, fun _ => le_rfl⟩

lemma zero_unique {n : Nat} (x y : (stdSimplex 0).obj n) : x = y :=
  mext fun i => Fin.ext (by have hx := (x.fn i).isLt; have hy := (y.fn i).isLt; omega)

def zeroHom (X : SimpSet) : SimpHom X (stdSimplex 0) :=
  ⟨fun _ _ => cm 0, fun _ _ => rfl⟩

def rep {X : SimpSet} {n : Nat} (x : X.obj n) : SimpHom (stdSimplex n) X :=
  ⟨fun _ f => X.map f x, fun f g => X.map_comp g f x⟩

lemma rep_eq {X : SimpSet} {n : Nat} (f : SimpHom (stdSimplex n) X) :
    f = rep (f.app n (MonoMap.id n)) := by
  apply hext
  intro m x
  exact f.nat x (MonoMap.id n)

lemma eval_inj {X : SimpSet} {n : Nat} {f g : SimpHom (stdSimplex n) X}
    (h : f.app n (MonoMap.id n) = g.app n (MonoMap.id n)) : f = g := by
  rw [rep_eq f, rep_eq g, h]

def ae (A : SimpAdjWithCounit) (n : Nat) (X : SimpSet) :
    TypeIso (SimpHom (A.SdObj (stdSimplex n)) X) ((A.ExObj X).obj n) where
  toFun f := ((A.adj (stdSimplex n) X).toFun f).app n (MonoMap.id n)
  invFun x := (A.adj (stdSimplex n) X).invFun (rep x)
  left_inv f := by rw [← rep_eq, (A.adj _ _).left_inv]
  right_inv x := by rw [(A.adj _ _).right_inv]; exact (A.ExObj X).map_id n x

lemma ae_right (A : SimpAdjWithCounit) {X Y : SimpSet} {n : Nat} (p : SimpHom X Y)
    (f : SimpHom (A.SdObj (stdSimplex n)) X) :
    (ae A n Y).toFun (SimpHom.comp p f) = (A.ExMap p).app n ((ae A n X).toFun f) := by
  change ((A.adj _ _).toFun (SimpHom.comp p f)).app n (MonoMap.id n) = _
  rw [A.adj_nat_right]
  rfl

lemma ae_eps (A : SimpAdjWithCounit) {X : SimpSet} {n : Nat} (s : X.obj n) :
    (ae A n X).toFun (SimpHom.comp (rep s) (A.eps (stdSimplex n))) = (A.eta X).app n s := by
  change ((A.adj _ _).toFun (SimpHom.comp (rep s) (A.eps (stdSimplex n)))).app n (MonoMap.id n) = _
  rw [← A.eps_nat, A.adj_nat_left]
  exact congrArg ((A.eta X).app n) (X.map_id n s)

def adjForward (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (f : OverHom (naiveSdOver A S q) p) : OverHom q (naiveExOver A S p) := by
  let g := (A.adj q.dom p.dom).toFun f.hom
  have h : SimpHom.comp (A.ExMap p.proj) g = SimpHom.comp (A.eta S) q.proj := by
    calc
      _ = (A.adj q.dom S).toFun (SimpHom.comp p.proj f.hom) := (A.adj_nat_right p.proj f.hom).symm
      _ = (A.adj q.dom S).toFun (SimpHom.comp (A.eps S) (A.SdMap q.proj)) := congrArg (A.adj q.dom S).toFun f.comm
      _ = _ := A.adj_nat_left q.proj (A.eps S)
  exact ⟨⟨fun n x => ⟨(q.proj.app n x, g.app n x), (congrArg (fun t => t.app n x) h).symm⟩,
    fun f x => Subtype.ext (Prod.ext (q.proj.nat f x) (g.nat f x))⟩, rfl⟩

def second {A : SimpAdjWithCounit} {S : SimpSet} {q p : Over S}
    (f : OverHom q (naiveExOver A S p)) : SimpHom q.dom (A.ExObj p.dom) :=
  ⟨fun n x => (f.hom.app n x).1.2, fun u x => congrArg (fun y => y.1.2) (f.hom.nat u x)⟩

def adjBackward (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (f : OverHom q (naiveExOver A S p)) : OverHom (naiveSdOver A S q) p := by
  let g := (A.adj q.dom p.dom).invFun (second f)
  refine ⟨g, ?_⟩
  have inj := (A.adj q.dom S).left_inv
  apply Function.LeftInverse.injective inj
  change (A.adj q.dom S).toFun (SimpHom.comp p.proj g) =
    (A.adj q.dom S).toFun (SimpHom.comp (A.eps S) (A.SdMap q.proj))
  rw [A.adj_nat_right, A.adj_nat_left, (A.adj _ _).right_inv]
  apply hext
  intro n x
  have h := congrArg (fun t => t.app n x) f.comm
  exact (f.hom.app n x).2.symm.trans (congrArg ((A.eta S).app n) h)

lemma adj_result (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S) :
    Nonempty (TypeIso (OverHom (naiveSdOver A S q) p) (OverHom q (naiveExOver A S p))) := by
  refine ⟨⟨adjForward A S q p, adjBackward A S q p, ?_, ?_⟩⟩
  · intro f; apply oext
    change (A.adj _ _).invFun ((A.adj _ _).toFun f.hom) = f.hom
    exact (A.adj _ _).left_inv _
  · intro f; apply oext; apply hext
    intro n x
    apply Subtype.ext; apply Prod.ext
    · exact (congrArg (fun t => t.app n x) f.comm).symm
    · change ((A.adj _ _).toFun ((A.adj _ _).invFun (second f))).app n x = _
      rw [(A.adj _ _).right_inv]; rfl

def vertexOver (b : Fin 2) : Over D := ⟨stdSimplex 0, ⟨fun _ _ => cm b, fun _ _ => rfl⟩⟩

structure Point (p : Over D) (b : Fin 2) where
  pt : ∀ n, p.dom.obj n
  uniq : ∀ n (x y : p.dom.obj n), x = y
  proj_eq : ∀ n (x : p.dom.obj n), p.proj.app n x = cm b

def pointVertex (b : Fin 2) : Point (vertexOver b) b := ⟨fun _ => cm 0, fun _ => zero_unique, fun _ _ => rfl⟩

def constPoint {p : Over D} {b : Fin 2} (h : Point p b) (X : SimpSet) : SimpHom X p.dom :=
  ⟨fun n _ => h.pt n, fun _ _ => h.uniq _ _ _⟩

def pointIso {p : Over D} {b : Fin 2} (h : Point p b) : OverIso p (vertexOver b) :=
  ⟨⟨zeroHom p.dom, hext fun n x => (h.proj_eq n x).symm⟩,
   ⟨constPoint h _, hext fun n _ => h.proj_eq n _⟩, (fun n x => h.uniq n _ _), fun _ _ => zero_unique _ _⟩

def hornZero (b : Fin 2) := zeroHom (horn 1 b.val)

lemma horn_factor (b : Fin 2) : SimpHom.comp (vertexOver b).proj (hornZero b) = hornIncl 1 b.val := by
  apply hext; intro n x; apply mext; intro i
  obtain ⟨j, hj, hj'⟩ := x.2
  change b = x.1.fn i
  apply Fin.ext
  have hne : (x.1.fn i).val ≠ j.val := fun h => hj' i (Fin.ext h)
  have := (x.1.fn i).isLt; have := j.isLt; have := b.isLt
  omega

def hornSection (b : Fin 2) : SimpHom (stdSimplex 0) (horn 1 b.val) where
  app := fun _ _ => ⟨cm b, by
    have hb := b.isLt
    refine ⟨⟨1-b.val, by omega⟩, ?_, ?_⟩
    · change 1-b.val ≠ b.val; omega
    ·
      intro i h; have hh := congrArg Fin.val h
      change b.val = 1-b.val at hh; omega⟩
  nat := fun _ _ => rfl

lemma bad {p : Over D} {b : Fin 2} (h : Point p b) : ¬ HasLLP (hornIncl 1 b.val) p.proj := by
  intro lift
  obtain ⟨l, _, hl⟩ := lift (constPoint h _) (SimpHom.id D) (by
    rw [← horn_factor]; exact hext fun n _ => h.proj_eq n _)
  have hh := congrArg (fun f => f.app 1 (MonoMap.id 1)) hl
  change p.proj.app 1 (l.app 1 (MonoMap.id 1)) = MonoMap.id 1 at hh
  rw [h.proj_eq] at hh
  have h0 := congrArg (fun f : MonoMap 1 1 => (f.fn 0).val) hh
  have h1 := congrArg (fun f : MonoMap 1 1 => (f.fn 1).val) hh
  change b.val = 0 at h0; change b.val = 1 at h1; omega

lemma badRight {p : Over D} (h : Point p 1) : ¬ RightFib p :=
  fun hr => bad h (hr 1 1 (by decide) (by decide))

lemma liftVertex (b : Fin 2) (n k : Nat) (a j : Fin (n+1)) (hj : j.val ≠ k)
    (haj : a ≠ j) (hex : ∀ t : MonoMap n 1, t.fn a = b → ∀ i, t.fn i = b) :
    HasLLP (hornIncl n k) (vertexOver b).proj := by
  intro u v h
  let t := v.app n (MonoMap.id n)
  let z : (horn n k).obj 0 := ⟨cm a, ⟨j, hj, fun _ => haj⟩⟩
  have hh := congrArg (fun f => (f.app 0 z).fn 0) h
  change b = (v.app 0 (cm a)).fn 0 at hh
  rw [rep_eq v] at hh
  change b = t.fn a at hh
  refine ⟨zeroHom _, hext fun _ _ => zero_unique _ _, ?_⟩
  apply hext; intro m x; apply mext; intro i
  rw [rep_eq v]
  exact (hex t hh.symm (x.fn i)).symm

lemma right0 : RightFib i0Over := by
  intro n k hk hkn
  apply liftVertex 0 n k ⟨n, by omega⟩ 0 (by simpa using Nat.ne_of_lt hk) (by
    intro h; have e := congrArg Fin.val h; simp at e; omega)
  intro t ht i; apply Fin.ext
  have hh := t.mono (i := i) (j := ⟨n, by omega⟩) (Nat.le_of_lt_succ i.isLt)
  rw [ht] at hh; exact Nat.le_zero.mp hh

lemma left1 : LeftFib i1Over := by
  intro n k hk
  apply liftVertex 1 n k 0 ⟨n, by omega⟩ (by change n ≠ k; omega) (by
    intro h; have e := congrArg Fin.val h; change 0 = n at e; omega)
  intro t ht i; apply Fin.ext
  have hh := t.mono (show (0 : Fin (n+1)).val ≤ i.val from by simp)
  rw [ht] at hh; change 1 ≤ (t.fn i).val at hh
  change (t.fn i).val = 1; have := (t.fn i).isLt; omega

def generalPoint (A : SimpAdjWithCounit)
    (hs : ∀ y : D.obj 0, ∃ x : (A.SdObj D).obj 0, (A.eps D).app 0 x = y)
    {p : Over D} (h : Point p 1) : Point (naiveExOver A D p) 1 := by
  have hu : ∀ n (x y : (A.ExObj p.dom).obj n), x = y := by
    intro n x y
    have eq : (ae A n p.dom).invFun x = (ae A n p.dom).invFun y := hext fun n _ => h.uniq n _ _
    exact Function.LeftInverse.injective (ae A n p.dom).right_inv eq
  have hp : ∀ n (x : (naiveExOver A D p).dom.obj n), x.1.1 = cm 1 := by
    intro n x
    let s := x.1.1
    let f := (ae A n p.dom).invFun x.1.2
    have eq : SimpHom.comp (rep s) (A.eps (stdSimplex n)) = SimpHom.comp p.proj f := by
      apply Function.LeftInverse.injective (ae A n D).left_inv
      rw [ae_eps, ae_right, (ae A n p.dom).right_inv]
      exact x.2
    apply mext; intro i
    let v : SimpHom D (stdSimplex n) := ⟨fun _ _ => cm i, fun _ _ => rfl⟩
    obtain ⟨z, hz⟩ := hs (cm 0)
    have ez := congrArg (fun g => g.app 0 z) (A.eps_nat v)
    change (A.eps (stdSimplex n)).app 0 ((A.SdMap v).app 0 z) = v.app 0 ((A.eps D).app 0 z) at ez
    rw [hz] at ez
    have ee := congrArg (fun g => g.app 0 ((A.SdMap v).app 0 z)) eq
    change MonoMap.comp s ((A.eps (stdSimplex n)).app 0 ((A.SdMap v).app 0 z)) = p.proj.app 0 _ at ee
    rw [ez, h.proj_eq] at ee
    exact congrArg (fun g : MonoMap 0 1 => g.fn 0) ee
  refine ⟨fun n => ⟨(cm 1, (ae A n p.dom).toFun (constPoint h _)), ?_⟩, ?_, hp⟩
  · rw [← ae_eps, ← ae_right]
    congr 1
    exact hext fun n x => (h.proj_eq n _).symm
  · intro n x y; exact Subtype.ext (Prod.ext ((hp n x).trans (hp n y).symm) (hu n _ _))

lemma mask_mem {n : Nat} (m : Fin (n+1) → Bool) (h : ∃ i, m i = true) : m (maxOfMask m h) = true := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := h
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    rw [hi0] at hi
    exact hi
  | succ n ih =>
    unfold maxOfMask
    split
    · assumption
    · exact ih (fun i => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _

def kanPoint {p : Over D} (h : Point p 1) : Point (kanExOver D p) 1 := by
  have hp : ∀ n (x : (kanExOver D p).dom.obj n), x.1.1 = cm 1 := by
    intro n x; apply mext; intro i
    let s : NESubset n := ⟨fun j => decide (j = i), ⟨i, by simp⟩⟩
    let c : (sdSimplex n).obj 0 := ⟨fun _ => s, fun _ _ ha => ha⟩
    have hm : maxOfMask s.mask s.nonempty = i := by
      have hmem := mask_mem s.mask s.nonempty
      change decide (maxOfMask s.mask s.nonempty = i) = true at hmem
      exact of_decide_eq_true hmem
    have eq := congrArg (fun f => f.app 0 c) x.2
    change MonoMap.comp x.1.1 ((kanLastVertex n).app 0 c) = p.proj.app 0 _ at eq
    rw [h.proj_eq] at eq
    have e := congrArg (fun g : MonoMap 0 1 => g.fn 0) eq
    change x.1.1.fn (maxOfMask s.mask s.nonempty) = 1 at e
    rwa [hm] at e
  refine ⟨fun n => ⟨(cm 1, constPoint h _), ?_⟩, ?_, hp⟩
  · exact hext fun n _ => (h.proj_eq n _).symm
  · intro n x y; exact Subtype.ext (Prod.ext ((hp n x).trans (hp n y).symm) (hext fun n _ => h.uniq n _ _))

def iterK (k : Nat) : Point (iterKanExOver D k i1Over) 1 := by
  induction k with
  | zero => exact pointVertex 1
  | succ k ih => exact kanPoint ih

def iterG (A : SimpAdjWithCounit) (hs : ∀ y : D.obj 0, ∃ x : (A.SdObj D).obj 0, (A.eps D).app 0 x = y)
    (k : Nat) : Point (iterNaiveExOver A D k i1Over) 1 := by
  induction k with
  | zero => exact pointVertex 1
  | succ k ih => exact generalPoint A hs ih

def htLeft (b : Fin 2) : SimpHomotopy (SimpHom.comp (zeroHom D) (vertexOver b).proj) (SimpHom.id (stdSimplex 0)) :=
  ⟨zeroHom _, fun _ _ => zero_unique _ _, fun _ _ => zero_unique _ _⟩

def ht0 : SimpHomotopy (SimpHom.comp i0Over.proj (zeroHom D)) (SimpHom.id D) where
  hom := ⟨fun n p => ⟨fun i => min (p.1.fn i) (p.2.fn i), fun h => min_le_min (p.1.mono h) (p.2.mono h)⟩, fun _ _ => rfl⟩
  at_zero := fun _ _ => mext fun _ => by simp [SimpHom.comp, i0Over]
  at_one := fun _ _ => mext fun i => by
    change min _ (1 : Fin 2) = _
    exact min_eq_left (by omega)

def ht1 : SimpHomotopy (SimpHom.id D) (SimpHom.comp i1Over.proj (zeroHom D)) where
  hom := ⟨fun n p => ⟨fun i => max (p.1.fn i) (p.2.fn i), fun h => max_le_max (p.1.mono h) (p.2.mono h)⟩, fun _ _ => rfl⟩
  at_zero := fun _ _ => mext fun i => by
    change max _ (0 : Fin 2) = _
    exact max_eq_left (by omega)
  at_one := fun _ _ => mext fun i => by
    change max _ (1 : Fin 2) = _
    exact max_eq_right (by omega)

lemma lift1 (E : Over D) (he : RightFib E) : HasLLP i1ToId.hom E.proj := by
  intro u v h
  obtain ⟨l, hl, hv⟩ := he 1 1 (by decide) (by decide) (SimpHom.comp u (hornZero 1)) v (by
    apply hext; intro n x
    have hh := congrArg (fun f => f.app n ((hornZero 1).app n x)) h
    have hh' := congrArg (fun f => f.app n x) (horn_factor 1)
    change E.proj.app n (u.app n ((hornZero 1).app n x)) = v.app n x.1
    exact hh.trans (congrArg (v.app n) hh'))
  refine ⟨l, ?_, hv⟩
  apply hext; intro n x
  have e := congrArg (fun f => f.app n ((hornSection 1).app n x)) hl
  change l.app n (cm 1) = u.app n (cm 0) at e
  change l.app n (cm 1) = u.app n x
  rwa [zero_unique (cm 0) x] at e

end OMA.P_mo_51099

open OMA.P_mo_51099

theorem OMA.solution : type_of% @OMA.S_mo_51099.main := by
  refine ⟨adj_result, ⟨?_, ?_⟩, ⟨⟨right0, ?_⟩, ⟨left1, badRight (pointVertex 1)⟩⟩, ?_⟩
  · exact fun k => ⟨⟨pointIso (iterK k)⟩, badRight (iterK k)⟩
  · exact fun A hs k => ⟨⟨pointIso (iterG A hs k)⟩, badRight (iterG A hs k)⟩
  · exact fun h => bad (pointVertex 0) (h 1 0 (by decide))
  · refine ⟨⟨⟨zeroHom D, Sum.inl (htLeft 0), Sum.inl ht0⟩⟩, ⟨⟨zeroHom D, Sum.inl (htLeft 1), Sum.inr ht1⟩⟩, ?_, lift1, ?_⟩
    · intro n k hk hkn u v h; exact ⟨v, h.symm, rfl⟩
    · intro h
      obtain ⟨l, _, hl⟩ := h i0Over right0 (SimpHom.id _) (SimpHom.id D) rfl
      have e := congrArg (fun f => (f.app 1 (MonoMap.id 1)).fn 1) hl
      change (0 : Fin 2) = 1 at e
      contradiction
