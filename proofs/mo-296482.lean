import OMAStatements.S_mo_296482
import Mathlib

open OMA.S_mo_296482

namespace OMA.P_mo_296482

theorem hom_ext {M : MonoidBialg} {V W : ActMod M} {f g : ActHom V W}
    (h : ∀ v, f.fn v = g.fn v) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def curry {M : MonoidBialg} {U V W : ActMod M}
    (f : ActHom (tensorMod U V) W) : ActHom U (ihomMod V W) where
  fn u := {
    fn := fun p => f.fn (U.act p.1 u, p.2)
    map_act := by
      intro m p
      change M.Carrier × V.Carrier at p
      change f.fn (U.act (M.mul m p.1) u, V.act m p.2) = _
      rw [U.act_mul]
      exact f.map_act m (U.act p.1 u, p.2) }
  map_act m u := by
    apply hom_ext
    rintro ⟨a,v⟩
    change M.Carrier at a
    change f.fn (U.act a (U.act m u), v) = f.fn (U.act (M.mul a m) u, v)
    rw [U.act_mul]

def uncurry {M : MonoidBialg} {U V W : ActMod M}
    (f : ActHom U (ihomMod V W)) : ActHom (tensorMod U V) W where
  fn p := (f.fn p.1).fn (M.one, p.2)
  map_act m p := by
    change (f.fn (U.act m p.1)).fn (M.one, V.act m p.2) = _
    rw [f.map_act]
    change (f.fn p.1).fn (M.mul M.one m, V.act m p.2) = _
    rw [M.one_mul]
    have h := (f.fn p.1).map_act m (M.one, p.2)
    change (f.fn p.1).fn (M.mul m M.one, V.act m p.2) = _ at h
    rwa [M.mul_one] at h

theorem adjunction (M : MonoidBialg) (U V W : ActMod M) :
    Nonempty (ActHom (tensorMod U V) W ≃ ActHom U (ihomMod V W)) := by
  refine ⟨⟨curry, uncurry, ?_, ?_⟩⟩
  · intro f
    apply hom_ext
    rintro ⟨u,v⟩
    change f.fn (U.act M.one u, v) = f.fn (u,v)
    rw [U.act_one]
  · intro f
    apply hom_ext
    intro u
    apply hom_ext
    rintro ⟨a,v⟩
    change M.Carrier at a
    change (f.fn (U.act a u)).fn (M.one, v) = _
    rw [f.map_act]
    change (f.fn u).fn (M.mul M.one a, v) = _
    rw [M.one_mul]

theorem inv_unique (M : MonoidBialg) {a b c : M.Carrier}
    (h : M.mul b a = M.one) (k : M.mul a c = M.one) : b = c := by
  calc
    b = M.mul b M.one := (M.mul_one b).symm
    _ = M.mul b (M.mul a c) := congrArg (M.mul b) k.symm
    _ = M.mul (M.mul b a) c := (M.mul_assoc b a c).symm
    _ = c := by rw [h, M.one_mul]

theorem of_right (M : MonoidBialg) (h : ∀ m, ∃ n, M.mul m n = M.one) :
    HasAntipode M := by
  classical
  choose S hS using h
  refine ⟨S, ?_, hS⟩
  intro m
  have e := inv_unique M (hS m) (hS (S m))
  exact (congrArg (M.mul (S m)) e).trans (hS (S m))

theorem inv_mul (M : MonoidBialg) (S : M.Carrier → M.Carrier) (h : IsAntipode M S)
    (m n : M.Carrier) : S (M.mul m n) = M.mul (S n) (S m) := by
  apply inv_unique M (h.1 _)
  rw [M.mul_assoc, ← M.mul_assoc n (S n) (S m), h.2, M.one_mul, h.2]

def liftFun (M : MonoidBialg) (S : M.Carrier → M.Carrier) (h : IsAntipode M S)
    (V W : ActMod M) (g : V.Carrier → W.Carrier) : (ihomMod V W).Carrier where
  fn p := W.act p.1 (g (V.act (S p.1) p.2))
  map_act m p := by
    rcases p with ⟨a,v⟩
    change M.Carrier at a
    change W.act (M.mul m a) (g (V.act (S (M.mul m a)) (V.act m v))) = _
    rw [inv_mul M S h, V.act_mul, ← V.act_mul (S m), h.1, V.act_one, W.act_mul]

theorem lift_left (M : MonoidBialg) (S : M.Carrier → M.Carrier) (h : IsAntipode M S)
    (V W : ActMod M) (f : (ihomMod V W).Carrier) :
    liftFun M S h V W (fiberComp V W f) = f := by
  change ActHom (tensorMod (regMod M) V) W at f
  apply hom_ext
  rintro ⟨a,v⟩
  change M.Carrier at a
  have e := f.map_act a (M.one, V.act (S a) v)
  change f.fn (M.mul a M.one, V.act a (V.act (S a) v)) = _ at e
  rw [M.mul_one, ← V.act_mul, h.2, V.act_one] at e
  exact e.symm

theorem lift_right (M : MonoidBialg) (S : M.Carrier → M.Carrier) (h : IsAntipode M S)
    (V W : ActMod M) (g : V.Carrier → W.Carrier) :
    fiberComp V W (liftFun M S h V W g) = g := by
  have e := h.2 M.one
  rw [M.one_mul] at e
  funext v
  change W.act M.one (g (V.act (S M.one) v)) = g v
  rw [e, V.act_one, W.act_one]

theorem hopf_fiber (M : MonoidBialg) (h : HasAntipode M) : FiberFunctorClosed M := by
  obtain ⟨S, hS⟩ := h
  intro V W
  exact ⟨liftFun M S hS V W, lift_left M S hS V W, lift_right M S hS V W⟩

theorem fiber_hopf (M : MonoidBialg) (h : FiberFunctorClosed M) : HasAntipode M := by
  let V := regMod M
  let W := freeMod M M.Carrier
  obtain ⟨g, _, hg⟩ := h V W
  let f := g (fun v => (M.one, v))
  let k : ActHom (tensorMod V V) (tensorMod V V) := {
    fn := fun p => ((f.fn p).1, M.mul (f.fn p).1 (f.fn p).2)
    map_act := by
      intro m p
      have e := f.map_act m p
      change f.fn (M.mul m p.1, M.mul m p.2) = (M.mul m (f.fn p).1, (f.fn p).2) at e
      change ((f.fn (M.mul m p.1, M.mul m p.2)).1, M.mul (f.fn (M.mul m p.1, M.mul m p.2)).1 (f.fn (M.mul m p.1, M.mul m p.2)).2) = _
      rw [e]
      change (_, M.mul (M.mul m (f.fn p).1) (f.fn p).2) = (_, M.mul m (M.mul (f.fn p).1 (f.fn p).2))
      rw [M.mul_assoc]
      rfl }
  let i : ActHom (tensorMod V V) (tensorMod V V) := ⟨id, fun _ _ => rfl⟩
  obtain ⟨j, hj, _⟩ := h V (tensorMod V V)
  have eq : fiberComp V (tensorMod V V) k = fiberComp V (tensorMod V V) i := by
    funext v
    have e := congrFun (hg (fun v => (M.one, v))) v
    change f.fn (M.one, v) = (M.one, v) at e
    change ((f.fn (M.one, v)).1, M.mul (f.fn (M.one, v)).1 (f.fn (M.one, v)).2) = (M.one, v)
    rw [e, M.one_mul]
    rfl
  have eki : k = i := (hj k).symm.trans ((congrArg j eq).trans (hj i))
  apply of_right M
  intro m
  have e := congrArg (fun t : ActHom (tensorMod V V) (tensorMod V V) => t.fn (m, M.one)) eki
  change ((f.fn (m, M.one)).1, M.mul (f.fn (m, M.one)).1 (f.fn (m, M.one)).2) = (m, M.one) at e
  have ea : (f.fn (m, M.one)).1 = m := congrArg Prod.fst e
  exact ⟨(f.fn (m, M.one)).2, (congrArg (fun a => M.mul a (f.fn (m, M.one)).2) ea.symm).trans (congrArg Prod.snd e)⟩

theorem hopf_proj (M : MonoidBialg) (h : HasAntipode M) : ProjectionFormula M := by
  obtain ⟨S, hS⟩ := h
  intro V X
  refine ⟨fun p => (p.2.1, V.act (S p.2.1) p.1, p.2.2), ?_, ?_⟩
  · rintro ⟨m,v,x⟩
    change (m, V.act (S m) (V.act m v), x) = (m,v,x)
    rw [← V.act_mul, hS.1, V.act_one]
  · rintro ⟨v,m,x⟩
    change (V.act m (V.act (S m) v), m,x) = (v,m,x)
    rw [← V.act_mul, hS.2, V.act_one]

theorem proj_hopf (M : MonoidBialg) (h : ProjectionFormula M) : HasAntipode M := by
  obtain ⟨g, _, hg⟩ := h (regMod M) Unit
  apply of_right M
  intro m
  have e := hg (M.one,m,())
  change (M.mul (g (M.one,m,())).1 (g (M.one,m,())).2.1,
    (g (M.one,m,())).1, (g (M.one,m,())).2.2) = (M.one,m,()) at e
  have ea : (g (M.one,m,())).1 = m := congrArg (fun p => p.2.1) e
  exact ⟨(g (M.one,m,())).2.1, (congrArg (fun a => M.mul a (g (M.one,m,())).2.1) ea.symm).trans (congrArg Prod.fst e)⟩

theorem hopf_fusion (M : MonoidBialg) (h : HasAntipode M) : FusionOpsBijective M := by
  obtain ⟨S, hS⟩ := h
  constructor <;> intro X Y
  · refine ⟨fun p => (p.1.1,p.1.2,M.mul (S p.1.1) p.2.1,p.2.2), ?_, ?_⟩
    · rintro ⟨m,x,n,y⟩
      simp [leftFusion, ← M.mul_assoc, hS.1, M.one_mul]
    · rintro ⟨⟨m,x⟩,n,y⟩
      simp [leftFusion, ← M.mul_assoc, hS.2, M.one_mul]
  · refine ⟨fun p => (p.2.1,(M.mul (S p.2.1) p.1.1,p.1.2),p.2.2), ?_, ?_⟩
    · rintro ⟨m,⟨n,x⟩,y⟩
      simp [rightFusion, ← M.mul_assoc, hS.1, M.one_mul]
    · rintro ⟨⟨n,x⟩,m,y⟩
      simp [rightFusion, ← M.mul_assoc, hS.2, M.one_mul]

theorem fusion_hopf (M : MonoidBialg) (h : FusionOpsBijective M) : HasAntipode M := by
  obtain ⟨g, _, hg⟩ := h.1 Unit Unit
  apply of_right M
  intro m
  have e := hg ((m,()),(M.one,()))
  change (( (g ((m,()),(M.one,()))).1, _), (M.mul (g ((m,()),(M.one,()))).1 (g ((m,()),(M.one,()))).2.2.1, _)) = _ at e
  have ea : (g ((m,()),(M.one,()))).1 = m := congrArg (fun p => p.1.1) e
  exact ⟨(g ((m,()),(M.one,()))).2.2.1, (congrArg (fun a => M.mul a (g ((m,()),(M.one,()))).2.2.1) ea.symm).trans (congrArg (fun p => p.2.1) e)⟩

theorem hopf_galois (M : MonoidBialg) (h : HasAntipode M) : GaloisMapsBijective M := by
  obtain ⟨S, hS⟩ := h
  constructor
  · refine ⟨fun p => (p.1,M.mul (S p.1) p.2), ?_, ?_⟩
    · rintro ⟨m,n⟩
      simp [leftGalois, ← M.mul_assoc, hS.1, M.one_mul]
    · rintro ⟨m,n⟩
      simp [leftGalois, ← M.mul_assoc, hS.2, M.one_mul]
  · refine ⟨fun p => (p.2,M.mul (S p.2) p.1), ?_, ?_⟩
    · rintro ⟨m,n⟩
      simp [rightGalois, ← M.mul_assoc, hS.1, M.one_mul]
    · rintro ⟨n,m⟩
      simp [rightGalois, ← M.mul_assoc, hS.2, M.one_mul]

theorem galois_hopf (M : MonoidBialg) (h : GaloisMapsBijective M) : HasAntipode M := by
  obtain ⟨g, _, hg⟩ := h.1
  apply of_right M
  intro m
  have e := hg (m,M.one)
  change ((g (m,M.one)).1, M.mul (g (m,M.one)).1 (g (m,M.one)).2) = _ at e
  have ea : (g (m,M.one)).1 = m := congrArg Prod.fst e
  exact ⟨(g (m,M.one)).2, (congrArg (fun a => M.mul a (g (m,M.one)).2) ea.symm).trans (congrArg Prod.snd e)⟩

theorem iso_adj (M : MonoidBialg) (S : M.Carrier → M.Carrier) (h : IsAntipode M S) (V W : ActMod M) :
    ∃ e : ActIso (ihomMod V W) (adjHomMod M S h V W), e.toHom.fn = fiberComp V W := by
  let t : ActHom (ihomMod V W) (adjHomMod M S h V W) := {
    fn := fiberComp V W
    map_act := by
      intro m f
      funext v
      change f.fn (M.mul M.one m,v) = W.act m (f.fn (M.one,V.act (S m) v))
      rw [M.one_mul]
      have e := f.map_act m (M.one,V.act (S m) v)
      change f.fn (M.mul m M.one,V.act m (V.act (S m) v)) = _ at e
      rwa [M.mul_one, ← V.act_mul, h.2, V.act_one] at e }
  let s : ActHom (adjHomMod M S h V W) (ihomMod V W) := {
    fn := liftFun M S h V W
    map_act := by
      intro m g
      have e := lift_left M S h V W
      apply (Function.LeftInverse.injective e)
      change fiberComp V W (liftFun M S h V W ( (adjHomMod M S h V W).act m g)) =
        fiberComp V W ((ihomMod V W).act m (liftFun M S h V W g))
      exact (lift_right M S h V W ((adjHomMod M S h V W).act m g)).trans
        (((t.map_act m (liftFun M S h V W g)).trans
        (congrArg ((adjHomMod M S h V W).act m) (lift_right M S h V W g))).symm) }
  exact ⟨⟨t,s,lift_left M S h V W,lift_right M S h V W⟩,rfl⟩

end OMA.P_mo_296482

open OMA.P_mo_296482

theorem OMA.solution : type_of% @OMA.S_mo_296482.main := by
  refine ⟨adjunction, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨⟨hopf_fiber M,fiber_hopf M⟩,
      ⟨fun h => hopf_proj M (fiber_hopf M h),fun h => hopf_fiber M (proj_hopf M h)⟩,
      ⟨fun h => hopf_fusion M (proj_hopf M h),fun h => hopf_proj M (fusion_hopf M h)⟩,
      ⟨fun h => hopf_galois M (fusion_hopf M h),fun h => hopf_fusion M (galois_hopf M h)⟩⟩
  · intro M S h
    refine ⟨?_, ?_, inv_mul M S h, ?_, iso_adj M S h⟩
    · intro T k
      funext m
      exact inv_unique M (k.1 m) (h.2 m)
    · have e := h.2 M.one
      rwa [M.one_mul] at e
    · intro m
      exact inv_unique M (h.1 (S m)) (h.1 m)
  · refine ⟨⟨true,false,by change true ≠ false; decide⟩,id,?_,?_⟩ <;> intro m <;> cases m <;> rfl
  · have hn : ¬ HasAntipode boolAndBialg := by
      rintro ⟨S,h⟩
      have e := h.2 false
      change false = true at e
      contradiction
    refine ⟨hn,fun h => hn (fiber_hopf _ h),?_⟩
    rintro ⟨f,hf⟩
    have e1 := f.map_act false (true,true)
    have e2 := f.map_act false (true,false)
    have et := congrFun hf true
    have ef := congrFun hf false
    change f.fn (false,false) = f.fn (true,true) at e1
    change f.fn (false,false) = f.fn (true,false) at e2
    change f.fn (true,true) = true at et
    change f.fn (true,false) = false at ef
    exact Bool.noConfusion (et.symm.trans (e1.symm.trans (e2.trans ef)))
  · have hn : ¬ HasAntipode natAddBialg := by
      rintro ⟨S,h⟩
      have e := h.2 (1 : Nat)
      change Nat.add 1 (S (1 : Nat)) = 0 at e
      exact Nat.succ_ne_zero _ ((Nat.add_comm 1 (S (1 : Nat))).symm.trans e)
    refine ⟨?_,hn,fun h => hn (fiber_hopf _ h)⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a,Nat.add a b) = (c,Nat.add c d) at h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    change a = c at e1
    change Nat.add a b = Nat.add c d at e2
    have e3 : b = d := Nat.add_left_cancel (e2.trans (congrArg (fun k : Nat => Nat.add k d) e1.symm))
    simp [e1,e3]
