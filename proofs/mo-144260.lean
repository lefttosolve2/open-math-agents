import OMAStatements.S_mo_144260
import Mathlib

-- Problem: mo-144260
-- Upstream: https://mathoverflow.net/questions/144260
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_144260

open OMA.S_mo_144260 LieModule.Cohomology

section General
variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

theorem d01_eval (m : M) (x : L) : d01 R L M m x = ⁅x, m⁆ := rfl

theorem c1_eval (f : M →ₗ⁅R,L⁆ N) (a : oneCochain R L M) (x : L) :
    cochainMap1 f a x = f (a x) := rfl

theorem c2_eval (f : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) (x y : L) :
    cochainMap2 f a x y = f (a x y) := rfl

omit [LieRingModule L M] [LieModule R L M] in
theorem c2_ext {a b : twoCochain R L M} (h : ∀ x y, a x y = b x y) : a = b := by
  apply Subtype.ext
  ext x y
  exact h x y

theorem natural0 (f : M →ₗ⁅R,L⁆ N) :
    cochainMap1 f ∘ₗ d01 R L M = d01 R L N ∘ₗ f.toLinearMap := by
  ext m x
  exact f.map_lie x m

theorem natural1 (f : M →ₗ⁅R,L⁆ N) :
    cochainMap2 f ∘ₗ d₁₂ R L M = d₁₂ R L N ∘ₗ cochainMap1 f := by
  apply LinearMap.ext
  intro a
  apply c2_ext
  intro x y
  simp only [LinearMap.comp_apply, c2_eval, d₁₂_apply_apply, c1_eval, map_sub,
    LieModuleHom.map_lie]

theorem natural2 (f : M →ₗ⁅R,L⁆ N) (a : twoCochain R L M) (x y z : L) :
    f (d₂₃ R L M a x y z) = d₂₃ R L N (cochainMap2 f a) x y z := by
  simp only [d₂₃_apply, c2_eval, map_add, map_sub, LieModuleHom.map_lie]

theorem dd0 (m : M) : d₁₂ R L M (d01 R L M m) = 0 := by
  apply c2_ext
  intro x y
  simp only [d₁₂_apply_apply, d01_eval]
  rw [leibniz_lie x y m]
  change _ = (0 : L →ₗ[R] L →ₗ[R] M) x y
  simp

theorem dd1 (a : oneCochain R L M) : d₂₃ R L M (d₁₂ R L M a) = 0 := by
  exact LinearMap.congr_fun (d₂₃_comp_d₁₂ R L M) a

theorem alt_inj : Function.Injective (twoCochainToAlt R L M) := by
  intro a b h
  apply c2_ext
  intro x y
  exact congrArg (fun c : L [⋀^Fin 2]→ₗ[R] M => c ![x,y]) h

end General

section Exact
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (P : LieIdeal K L)

theorem inc_inj : Function.Injective (LieSubmodule.incl P) := Subtype.val_injective

theorem quo_surj : Function.Surjective (LieSubmodule.Quotient.mk' P) :=
  Submodule.Quotient.mk_surjective P.toSubmodule

theorem exact0 : LinearMap.range (LieSubmodule.incl P).toLinearMap = LinearMap.ker (LieSubmodule.Quotient.mk' P).toLinearMap := by
  ext x
  change (∃ z : P, (z : L) = x) ↔ (LieSubmodule.Quotient.mk' P) x = 0
  rw [LieSubmodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨z,h⟩ => h ▸ z.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem c1_inj : Function.Injective (cochainMap1 (LieSubmodule.incl P)) := by
  intro a b h
  apply LinearMap.ext
  intro x
  apply inc_inj P
  exact LinearMap.congr_fun h x

theorem c2_inj : Function.Injective (cochainMap2 (LieSubmodule.incl P)) := by
  intro a b h
  apply c2_ext
  intro x y
  apply inc_inj P
  exact congrArg (fun c : twoCochain K L L => c x y) h

theorem c1_surj : Function.Surjective (cochainMap1 (LieSubmodule.Quotient.mk' P)) := by
  obtain ⟨s,hs⟩ := (LieSubmodule.Quotient.mk' P).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (quo_surj P))
  intro a
  refine ⟨s ∘ₗ a, ?_⟩
  ext x
  exact LinearMap.congr_fun hs (a x)

theorem c2_surj : Function.Surjective (cochainMap2 (LieSubmodule.Quotient.mk' P)) := by
  obtain ⟨s,hs⟩ := (LieSubmodule.Quotient.mk' P).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (quo_surj P))
  intro a
  let g : twoCochain K L L := ⟨a.val.compr₂ s, fun x => by
    change s (a x x) = 0
    rw [twoCochain_alt, map_zero]⟩
  refine ⟨g, ?_⟩
  apply c2_ext
  intro x y
  exact LinearMap.congr_fun hs (a x y)

theorem exact1 : LinearMap.range (cochainMap1 (LieSubmodule.incl P)) = LinearMap.ker (cochainMap1 (LieSubmodule.Quotient.mk' P)) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext x
    exact (LieSubmodule.Quotient.mk_eq_zero P).mpr (b x).property
  · intro ha
    have h (x : L) : a x ∈ P := (LieSubmodule.Quotient.mk_eq_zero P).mp
      (LinearMap.congr_fun (LinearMap.mem_ker.mp ha) x)
    refine ⟨a.codRestrict P.toSubmodule h, ?_⟩
    ext x
    rfl

theorem exact2 : LinearMap.range (cochainMap2 (LieSubmodule.incl P)) = LinearMap.ker (cochainMap2 (LieSubmodule.Quotient.mk' P)) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply c2_ext
    intro x y
    exact (LieSubmodule.Quotient.mk_eq_zero P).mpr (b x y).property
  · intro ha
    have h (x y : L) : a x y ∈ P := (LieSubmodule.Quotient.mk_eq_zero P).mp
      (congrArg (fun c : twoCochain K L (L ⧸ P) => c x y) (LinearMap.mem_ker.mp ha))
    let b : L →ₗ[K] L →ₗ[K] P :=
      { toFun := fun x => (a x).codRestrict P.toSubmodule (h x)
        map_add' := by intro x y; ext z; exact LinearMap.congr_fun (map_add a x y) z
        map_smul' := by intro r x; ext z; exact LinearMap.congr_fun (map_smul a r x) z }
    refine ⟨⟨b, fun x => Subtype.ext (twoCochain_alt a x)⟩, ?_⟩
    apply c2_ext
    intro x y
    rfl

end Exact

end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260

section Linear

variable {K : Type} [Field K]

structure Row (K : Type) [Field K] where
  A : ModuleCat K
  B : ModuleCat K
  C : ModuleCat K
  i : A →ₗ[K] B
  p : B →ₗ[K] C
  inj : Function.Injective i
  surj : Function.Surjective p
  ex : Function.Exact i p

structure Arrow (r s : Row K) where
  a : r.A →ₗ[K] s.A
  b : r.B →ₗ[K] s.B
  c : r.C →ₗ[K] s.C
  ia : ∀ x, s.i (a x) = b (r.i x)
  pc : ∀ x, s.p (b x) = c (r.p x)

variable {r s t u : Row K}

theorem row_zero (r : Row K) (x : r.A) : r.p (r.i x) = 0 :=
  (r.ex _).mpr ⟨x,rfl⟩

noncomputable def split (r : Row K) : r.C →ₗ[K] r.B :=
  (r.p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr r.surj)).choose

theorem split_spec (r : Row K) (x : r.C) : r.p (split r x) = x :=
  LinearMap.congr_fun (r.p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.surj)).choose_spec x

noncomputable def retract (r : Row K) : r.B →ₗ[K] r.A :=
  (r.i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr r.inj)).choose

theorem retract_spec (r : Row K) (x : r.A) : retract r (r.i x) = x :=
  LinearMap.congr_fun (r.i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.inj)).choose_spec x

theorem lift_spec (r : Row K) (x : r.B) (h : r.p x = 0) :
    r.i (retract r x) = x := by
  obtain ⟨a,rfl⟩ := (r.ex x).mp h
  rw [retract_spec]

abbrev Cyc {X Y : ModuleCat K} (d : X →ₗ[K] Y) := LinearMap.ker d
abbrev Bound {W X Y : ModuleCat K} (d : W →ₗ[K] X) (e : X →ₗ[K] Y) :=
  (LinearMap.range d).comap (LinearMap.ker e).subtype
abbrev Coh {W X Y : ModuleCat K} (d : W →ₗ[K] X) (e : X →ₗ[K] Y) :=
  Cyc e ⧸ Bound d e

def cycMap {X Y X' Y' : ModuleCat K} {d : X →ₗ[K] Y} {d' : X' →ₗ[K] Y'}
    (f : X →ₗ[K] X') (g : Y →ₗ[K] Y') (h : ∀ x, d' (f x) = g (d x)) :
    Cyc d →ₗ[K] Cyc d' :=
  (f.comp (Cyc d).subtype).codRestrict _ (fun x => by
    change d' (f x) = 0
    rw [h, LinearMap.mem_ker.mp x.property, map_zero])

def cohMap {W X Y W' X' Y' : ModuleCat K} {d : W →ₗ[K] X} {e : X →ₗ[K] Y}
    {d' : W' →ₗ[K] X'} {e' : X' →ₗ[K] Y'}
    (f : W →ₗ[K] W') (g : X →ₗ[K] X') (h : Y →ₗ[K] Y')
    (hd : ∀ x, d' (f x) = g (d x)) (he : ∀ x, e' (g x) = h (e x)) :
    Coh d e →ₗ[K] Coh d' e' :=
  (Bound d e).mapQ (Bound d' e') (cycMap g h he) (by
    rintro x ⟨y,hy⟩
    exact ⟨f y, by change d' (f y) = g x; rw [hd,hy]; rfl⟩)

theorem cohMap_mk {W X Y W' X' Y' : ModuleCat K} {d : W →ₗ[K] X} {e : X →ₗ[K] Y}
    {d' : W' →ₗ[K] X'} {e' : X' →ₗ[K] Y'} (f : W →ₗ[K] W')
    (g : X →ₗ[K] X') (h : Y →ₗ[K] Y') (hd : ∀ x, d' (f x) = g (d x))
    (he : ∀ x, e' (g x) = h (e x)) (x : Cyc e) :
    cohMap f g h hd he (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (cycMap g h he x) := rfl

def incH (d : Arrow r s) (e : Arrow s t) : Coh d.a e.a →ₗ[K] Coh d.b e.b :=
  cohMap r.i s.i t.i (fun x => (d.ia x).symm) (fun x => (e.ia x).symm)

def projH (d : Arrow r s) (e : Arrow s t) : Coh d.b e.b →ₗ[K] Coh d.c e.c :=
  cohMap r.p s.p t.p (fun x => (d.pc x).symm) (fun x => (e.pc x).symm)

noncomputable def conn0 (d : Arrow r s) (e : Arrow s t)
    (hdb : ∀ x, e.b (d.b x) = 0) : Cyc d.c →ₗ[K] Coh d.a e.a :=
  (Bound d.a e.a).mkQ.comp
    ((retract s ∘ₗ d.b ∘ₗ split r ∘ₗ (Cyc d.c).subtype).codRestrict _ (by
      intro x
      change e.a (retract s (d.b (split r x))) = 0
      apply t.inj
      rw [e.ia, map_zero, lift_spec s]
      · exact hdb _
      · rw [d.pc, split_spec]
        exact x.property))

theorem conn0_spec (d : Arrow r s) (e : Arrow s t) (hdb : ∀ x, e.b (d.b x) = 0)
    (x : Cyc d.c) (y : r.B) (z : Cyc e.a)
    (hy : r.p y = x) (hz : s.i z = d.b y) :
    conn0 d e hdb x = Submodule.Quotient.mk z := by
  change Submodule.Quotient.mk _ = _
  apply (Submodule.Quotient.eq _).mpr
  change ∃ w, d.a w = retract s (d.b (split r x)) - z
  obtain ⟨w,hw⟩ := (r.ex (split r x - y)).mp (by rw [map_sub,split_spec,hy,sub_self])
  refine ⟨w, s.inj ?_⟩
  rw [d.ia, map_sub, hz, lift_spec s, ← map_sub,hw]
  rw [d.pc, split_spec]
  exact x.property

noncomputable def conn (d : Arrow r s) (e : Arrow s t) (f : Arrow t u)
    (he : ∀ x, e.b (d.b x) = 0) (hf : ∀ x, f.b (e.b x) = 0) :
    Coh d.c e.c →ₗ[K] Coh e.a f.a :=
  (Bound d.c e.c).liftQ (conn0 e f hf) (by
    rintro x ⟨y,hy⟩
    change conn0 e f hf x = 0
    have h : s.p (d.b (split r y)) = x := by rw [d.pc,split_spec,hy]; rfl
    exact (conn0_spec e f hf x (d.b (split r y)) 0 h
      (by rw [Submodule.coe_zero,map_zero]; exact (he _).symm)).trans rfl)

theorem conn_spec (d : Arrow r s) (e : Arrow s t) (f : Arrow t u)
    (he : ∀ x, e.b (d.b x) = 0) (hf : ∀ x, f.b (e.b x) = 0)
    (x : Cyc e.c) (y : s.B) (z : Cyc f.a) (hy : s.p y = x)
    (hz : t.i z = e.b y) :
    conn d e f he hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk z :=
  conn0_spec e f hf x y z hy hz

end Linear
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
section LinearExact
variable {K : Type} [Field K] {r s t u : Row K}

theorem mk_zero_iff {W X Y : ModuleCat K} {d : W →ₗ[K] X} {e : X →ₗ[K] Y}
    (x : Cyc e) : (Submodule.Quotient.mk x : Coh d e) = 0 ↔ ∃ y, d y = (x : X) :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_iff {W X Y : ModuleCat K} {d : W →ₗ[K] X} {e : X →ₗ[K] Y}
    (x y : Cyc e) : (Submodule.Quotient.mk x : Coh d e) = Submodule.Quotient.mk y ↔
      ∃ w, d w = (x : X) - y :=
  Submodule.Quotient.eq _

theorem conn0_inc_exact (d : Arrow r s) (e : Arrow s t)
    (hb : ∀ x, e.b (d.b x) = 0) : Function.Exact (conn0 d e hb) (incH d e) := by
  intro q
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.a e.a) q
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (mk_zero_iff (d := d.b) (cycMap s.i t.i (fun z => (e.ia z).symm) x)).mp h
    change d.b y = s.i x at hy
    have hcy : d.c (r.p y) = 0 := by rw [← d.pc,hy,row_zero]
    refine ⟨⟨r.p y,hcy⟩, ?_⟩
    exact conn0_spec d e hb _ y x rfl hy.symm
  · rintro ⟨y,hy⟩
    have hz : s.p (d.b (split r y)) = 0 := by
      rw [d.pc,split_spec]
      exact y.property
    let z : Cyc e.a := ⟨retract s (d.b (split r y)), by
      change e.a _ = 0
      apply t.inj
      rw [e.ia, map_zero, lift_spec s _ hz, hb]⟩
    have hspec := conn0_spec d e hb y (split r y) z (split_spec r y) (lift_spec s _ hz)
    rw [hspec] at hy
    rw [← hy]
    apply (mk_zero_iff (d := d.b) _).mpr
    exact ⟨split r y, (lift_spec s _ hz).symm⟩

theorem inc_proj_exact (d : Arrow r s) (e : Arrow s t)
    (hb : ∀ x, e.b (d.b x) = 0) : Function.Exact (incH d e) (projH d e) := by
  intro q
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.b e.b) q
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (mk_zero_iff (d := d.c) (cycMap s.p t.p (fun z => (e.pc z).symm) x)).mp h
    change d.c y = s.p x at hy
    have hz : s.p ((x : s.B) - d.b (split r y)) = 0 := by
      rw [map_sub,d.pc,split_spec,hy,sub_self]
    obtain ⟨z,hz⟩ := (s.ex _).mp hz
    have hcy : e.a z = 0 := by
      apply t.inj
      rw [e.ia, hz, map_sub, hb, sub_zero, map_zero]
      exact x.property
    refine ⟨Submodule.Quotient.mk ⟨z,hcy⟩, ?_⟩
    apply (mk_eq_iff (d := d.b) _ _).mpr
    refine ⟨-split r y, ?_⟩
    change d.b (-split r y) = s.i z - x
    rw [hz,map_neg]
    abel
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.a e.a) y
    rw [← hy]
    apply (mk_zero_iff (d := d.c) _).mpr
    refine ⟨0, ?_⟩
    change d.c 0 = s.p (s.i z)
    rw [map_zero,row_zero]

theorem proj_conn_exact (d : Arrow r s) (e : Arrow s t) (f : Arrow t u)
    (he : ∀ x, e.b (d.b x) = 0) (hf : ∀ x, f.b (e.b x) = 0) :
    Function.Exact (projH d e) (conn d e f he hf) := by
  intro q
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.c e.c) q
  constructor
  · intro h
    have hz : t.p (e.b (split s x)) = 0 := by
      rw [e.pc,split_spec]
      exact x.property
    let z : Cyc f.a := ⟨retract t (e.b (split s x)), by
      change f.a _ = 0
      apply u.inj
      rw [f.ia, map_zero, lift_spec t _ hz, hf]⟩
    rw [conn_spec d e f he hf x (split s x) z (split_spec s x) (lift_spec t _ hz)] at h
    obtain ⟨w,hw⟩ := (mk_zero_iff (d := e.a) z).mp h
    have hcy : e.b (split s x - s.i w) = 0 := by
      rw [map_sub, ← e.ia, hw]
      exact sub_eq_zero.mpr (lift_spec t _ hz).symm
    refine ⟨Submodule.Quotient.mk ⟨_,hcy⟩, ?_⟩
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change s.p (split s x - s.i w) = _
    rw [map_sub,split_spec,row_zero,sub_zero]
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.b e.b) y
    rw [← hy]
    exact (conn_spec d e f he hf _ z 0 rfl (by
      rw [Submodule.coe_zero,map_zero]
      exact z.property.symm)).trans rfl

theorem conn_inc_exact (d : Arrow r s) (e : Arrow s t) (f : Arrow t u)
    (he : ∀ x, e.b (d.b x) = 0) (hf : ∀ x, f.b (e.b x) = 0) :
    Function.Exact (conn d e f he hf) (incH e f) := by
  intro q
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (conn0_inc_exact e f hf q).mp h
    exact ⟨Submodule.Quotient.mk x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (Bound d.c e.c) x
    exact (conn0_inc_exact e f hf q).mpr ⟨y,hx⟩

theorem conn0_inj (d : Arrow r s) (e : Arrow s t)
    (hb : ∀ x, e.b (d.b x) = 0) (hp : ∀ x, d.b x = 0 → r.p x = 0) :
    Function.Injective (conn0 d e hb) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change conn0 d e hb x = 0 at hx
  have hz : s.p (d.b (split r x)) = 0 := by
    rw [d.pc,split_spec]
    exact x.property
  let z : Cyc e.a := ⟨retract s (d.b (split r x)), by
    change e.a _ = 0
    apply t.inj
    rw [e.ia,map_zero,lift_spec s _ hz,hb]⟩
  rw [conn0_spec d e hb x (split r x) z (split_spec r x) (lift_spec s _ hz)] at hx
  obtain ⟨w,hw⟩ := (mk_zero_iff (d := d.a) z).mp hx
  have hcy : d.b (split r x - r.i w) = 0 := by
    rw [map_sub,← d.ia,hw]
    exact sub_eq_zero.mpr (lift_spec s _ hz).symm
  have hp' := hp _ hcy
  rw [map_sub,split_spec,row_zero,sub_zero] at hp'
  change x = 0
  exact Subtype.ext hp'

end LinearExact
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
open OMA.S_mo_144260 LieModule.Cohomology

section LieRows
variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
variable (P : LieIdeal K L)

abbrev row0 : Row K where
  A := ModuleCat.of K P
  B := ModuleCat.of K L
  C := ModuleCat.of K (L ⧸ P)
  i := (LieSubmodule.incl P).toLinearMap
  p := (LieSubmodule.Quotient.mk' P).toLinearMap
  inj := inc_inj P
  surj := quo_surj P
  ex := LinearMap.exact_iff.mpr (exact0 P).symm

abbrev row1 : Row K where
  A := ModuleCat.of K (oneCochain K L P)
  B := ModuleCat.of K (oneCochain K L L)
  C := ModuleCat.of K (oneCochain K L (L ⧸ P))
  i := cochainMap1 (LieSubmodule.incl P)
  p := cochainMap1 (LieSubmodule.Quotient.mk' P)
  inj := c1_inj P
  surj := c1_surj P
  ex := LinearMap.exact_iff.mpr (exact1 P).symm

abbrev row2 : Row K where
  A := ModuleCat.of K (twoCochain K L P)
  B := ModuleCat.of K (twoCochain K L L)
  C := ModuleCat.of K (twoCochain K L (L ⧸ P))
  i := cochainMap2 (LieSubmodule.incl P)
  p := cochainMap2 (LieSubmodule.Quotient.mk' P)
  inj := c2_inj P
  surj := c2_surj P
  ex := LinearMap.exact_iff.mpr (exact2 P).symm

abbrev arrow0 : Arrow (row0 P) (row1 P) where
  a := d01 K L P
  b := d01 K L L
  c := d01 K L (L ⧸ P)
  ia := fun x => LinearMap.congr_fun (natural0 (LieSubmodule.incl P)) x
  pc := fun x => LinearMap.congr_fun (natural0 (LieSubmodule.Quotient.mk' P)) x

abbrev arrow1 : Arrow (row1 P) (row2 P) where
  a := d₁₂ K L P
  b := d₁₂ K L L
  c := d₁₂ K L (L ⧸ P)
  ia := fun x => LinearMap.congr_fun (natural1 (LieSubmodule.incl P)) x
  pc := fun x => LinearMap.congr_fun (natural1 (LieSubmodule.Quotient.mk' P)) x

abbrev rowHom (r : Row K) : Row K where
  A := ModuleCat.of K (L →ₗ[K] r.A)
  B := ModuleCat.of K (L →ₗ[K] r.B)
  C := ModuleCat.of K (L →ₗ[K] r.C)
  i := LinearMap.llcomp K L r.A r.B r.i
  p := LinearMap.llcomp K L r.B r.C r.p
  inj := by
    intro a b h
    apply LinearMap.ext
    intro x
    apply r.inj
    exact LinearMap.congr_fun h x
  surj := by
    intro a
    refine ⟨split r ∘ₗ a, ?_⟩
    ext x
    exact split_spec r (a x)
  ex := by
    intro x
    constructor
    · intro hx
      refine ⟨retract r ∘ₗ x, ?_⟩
      ext y
      exact lift_spec r (x y) (LinearMap.congr_fun hx y)
    · rintro ⟨y,rfl⟩
      ext z
      exact row_zero r (y z)

abbrev row3 := rowHom (L := L) (rowHom (L := L) (rowHom (L := L) (row0 P)))

abbrev arrow2 : Arrow (row2 P) (row3 P) where
  a := d₂₃ K L P
  b := d₂₃ K L L
  c := d₂₃ K L (L ⧸ P)
  ia := fun a => by
    change (_ : L →ₗ[K] L →ₗ[K] L →ₗ[K] L) = _
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    exact natural2 (LieSubmodule.incl P) a x y z
  pc := fun a => by
    change (_ : L →ₗ[K] L →ₗ[K] L →ₗ[K] (L ⧸ P)) = _
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    exact natural2 (LieSubmodule.Quotient.mk' P) a x y z

theorem dd01 (x : (row0 P).B) : (arrow1 P).b ((arrow0 P).b x) = 0 := dd0 (R := K) (L := L) (M := L) x
theorem dd12 (x : (row1 P).B) : (arrow2 P).b ((arrow1 P).b x) = 0 := dd1 (R := K) (L := L) (M := L) x

end LieRows

section H2
variable {K L M : Type} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

noncomputable def cycAlt : twoCocycle K L M ≃ₗ[K] Z2 K L M :=
  Submodule.equivMapOfInjective (twoCochainToAlt K L M) alt_inj (twoCocycle K L M)

theorem cycAlt_apply (x : twoCocycle K L M) :
    (cycAlt x : L [⋀^Fin 2]→ₗ[K] M) = twoCochainToAlt K L M x := rfl

noncomputable def h2equiv :
    Coh (W := ModuleCat.of K (oneCochain K L M))
      (X := ModuleCat.of K (twoCochain K L M))
      (Y := ModuleCat.of K (L →ₗ[K] L →ₗ[K] L →ₗ[K] M))
      (d₁₂ K L M) (d₂₃ K L M) ≃ₗ[K] H2 K L M :=
  Submodule.Quotient.equiv _ _ cycAlt (by
    ext x
    change (∃ y : twoCocycle K L M, y ∈ _ ∧ cycAlt y = x) ↔
      (x : L [⋀^Fin 2]→ₗ[K] M) ∈ B2 K L M
    constructor
    · rintro ⟨y,⟨w,hw⟩,rfl⟩
      exact ⟨_,⟨w,hw⟩,rfl⟩
    · rintro ⟨a,⟨w,hw⟩,ha⟩
      subst a
      refine ⟨⟨d₁₂ K L M w,dd1 w⟩,⟨w,rfl⟩,Subtype.ext ha⟩)

theorem h2equiv_mk (x : twoCocycle K L M) :
    h2equiv (K := K) (L := L) (M := M) (Submodule.Quotient.mk x) = Submodule.Quotient.mk (cycAlt x) := rfl

theorem alt_mem_cyc (a : twoCochain K L M) (ha : twoCochainToAlt K L M a ∈ Z2 K L M) :
    a ∈ twoCocycle K L M := by
  obtain ⟨b,hb,h⟩ := ha
  exact alt_inj h ▸ hb

end H2
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
section Criteria
variable {K : Type*} [Field K] {A B C : Type*}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

theorem exact_range {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : Function.Exact f g) :
    LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp h).symm

theorem inj_iff_zero {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : Function.Exact f g) :
    Function.Injective g ↔ f = 0 := by
  rw [← LinearMap.ker_eq_bot, ← exact_range h]
  exact LinearMap.range_eq_bot

theorem surj_iff_zero {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : Function.Exact f g) :
    Function.Surjective f ↔ g = 0 := by
  rw [← LinearMap.range_eq_top, exact_range h]
  exact LinearMap.ker_eq_top

end Criteria

open OMA.S_mo_144260 LieModule.Cohomology

section Center
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem z0_center : Z0 R L (LieAlgebra.center R L) = ⊤ := by
  apply top_unique
  intro x _
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext; intro y
  change ⁅y,x⁆ = 0
  exact trivial_lie_zero L _ y x

theorem b1_center : B1 R L (LieAlgebra.center R L) = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  change ⁅y,x⁆ = 0
  exact trivial_lie_zero L _ y x

theorem z0_self_iff (x : L) : x ∈ Z0 R L L ↔ x ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  · intro hx
    apply LinearMap.mem_ker.mpr
    ext y
    exact hx y

theorem center_perfect (hp : ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ = ⊤) :
    Subsingleton (H1 R L (LieAlgebra.center R L)) := by
  have hzero (f : Z1 R L (LieAlgebra.center R L)) : f = 0 := by
    have hlie (x y : L) : f.val ⁅x,y⁆ = 0 := by
      have h := congrArg (fun c : twoCochain R L (LieAlgebra.center R L) => c x y)
        (LinearMap.mem_ker.mp f.property)
      change d₁₂ R L (LieAlgebra.center R L) f.val x y = 0 at h
      rw [d₁₂_apply_apply_ofTrivial,neg_eq_zero] at h
      exact h
    let P : LieIdeal R L :=
      { f.val.ker with lie_mem := by intros; exact hlie _ _ }
    have hP : (⊤ : LieIdeal R L) ≤ P := by
      rw [← hp]
      exact (LieSubmodule.lie_le_iff _ _ _).mpr (fun x _ y _ => hlie x y)
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact hP (show x ∈ (⊤ : LieIdeal R L) from trivial)
  have : Subsingleton (Z1 R L (LieAlgebra.center R L)) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  infer_instance

theorem centerless (h : LieAlgebra.center R L = ⊥) :
    Subsingleton (Z0 R L (LieAlgebra.center R L)) ∧
    Subsingleton (H1 R L (LieAlgebra.center R L)) ∧
    Subsingleton (H2 R L (LieAlgebra.center R L)) := by
  have : Subsingleton (LieAlgebra.center R L) := by
    rw [h]
    infer_instance
  have : Subsingleton (L [⋀^Fin 2]→ₗ[R] LieAlgebra.center R L) :=
    ⟨fun a b => AlternatingMap.ext (fun _ => Subsingleton.elim _ _)⟩
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end Center
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
open OMA.S_mo_144260 LieModule.Cohomology

section Les
variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
variable (P : LieIdeal K L)

def inc0 : Z0 K L P →ₗ[K] Z0 K L L :=
  cycMap (row0 P).i (row1 P).i (fun x => ((arrow0 P).ia x).symm)

def proj0 : Z0 K L L →ₗ[K] Z0 K L (L ⧸ P) :=
  cycMap (row0 P).p (row1 P).p (fun x => ((arrow0 P).pc x).symm)

noncomputable def delta0 : Z0 K L (L ⧸ P) →ₗ[K] H1 K L P :=
  conn0 (arrow0 P) (arrow1 P) (dd01 P)

def inc1 : H1 K L P →ₗ[K] H1 K L L := incH (arrow0 P) (arrow1 P)

def proj1 : H1 K L L →ₗ[K] H1 K L (L ⧸ P) := projH (arrow0 P) (arrow1 P)

noncomputable def delta1 : H1 K L (L ⧸ P) →ₗ[K] H2 K L P :=
  (h2equiv (K := K) (L := L) (M := P)).toLinearMap ∘ₗ
    conn (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P)

noncomputable def inc2 : H2 K L P →ₗ[K] H2 K L L :=
  (h2equiv (K := K) (L := L) (M := L)).toLinearMap ∘ₗ
    incH (arrow1 P) (arrow2 P) ∘ₗ (h2equiv (K := K) (L := L) (M := P)).symm.toLinearMap

theorem delta0_spec (q : Z0 K L (L ⧸ P)) (x : L) (c : Z1 K L P)
    (hx : LieSubmodule.Quotient.mk' P x = q.val)
    (hc : cochainMap1 (LieSubmodule.incl P) c.val = d01 K L L x) :
    delta0 P q = Submodule.Quotient.mk c :=
  conn0_spec (arrow0 P) (arrow1 P) (dd01 P) q x c hx hc

theorem inc1_spec (f : Z1 K L P) (hf : cochainMap1 (LieSubmodule.incl P) f.val ∈ Z1 K L L) :
    inc1 P (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨cochainMap1 (LieSubmodule.incl P) f.val,hf⟩ := rfl

theorem proj1_spec (f : Z1 K L L) (hf : cochainMap1 (LieSubmodule.Quotient.mk' P) f.val ∈ Z1 K L (L ⧸ P)) :
    proj1 P (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨cochainMap1 (LieSubmodule.Quotient.mk' P) f.val,hf⟩ := rfl

theorem delta1_spec (f : Z1 K L (L ⧸ P)) (g : oneCochain K L L) (c : twoCochain K L P)
    (hc : twoCochainToAlt K L P c ∈ Z2 K L P)
    (hg : cochainMap1 (LieSubmodule.Quotient.mk' P) g = f.val)
    (hcg : cochainMap2 (LieSubmodule.incl P) c = d₁₂ K L L g) :
    delta1 P (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨twoCochainToAlt K L P c,hc⟩ := by
  change h2equiv (K := K) (L := L) (M := P)
    (conn (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P) (Submodule.Quotient.mk f)) = _
  rw [conn_spec (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P)
    f g ⟨c,alt_mem_cyc c hc⟩ hg hcg]
  rfl

theorem inc2_spec (a : twoCochain K L P) (ha : twoCochainToAlt K L P a ∈ Z2 K L P)
    (ha' : twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl P) a) ∈ Z2 K L L) :
    inc2 P (Submodule.Quotient.mk ⟨twoCochainToAlt K L P a,ha⟩) =
      Submodule.Quotient.mk ⟨twoCochainToAlt K L L (cochainMap2 (LieSubmodule.incl P) a),ha'⟩ := by
  have h := h2equiv_mk (K := K) (L := L) (M := P) ⟨a,alt_mem_cyc a ha⟩
  change h2equiv (K := K) (L := L) (M := P) _ =
    Submodule.Quotient.mk ⟨twoCochainToAlt K L P a,ha⟩ at h
  rw [← h]
  change h2equiv (K := K) (L := L) (M := L)
    (incH (arrow1 P) (arrow2 P) ((h2equiv (K := K) (L := L) (M := P)).symm
    (h2equiv (K := K) (L := L) (M := P) (Submodule.Quotient.mk ⟨a,alt_mem_cyc a ha⟩)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem exact_delta0_inc1 : Function.Exact (delta0 P) (inc1 P) :=
  conn0_inc_exact (arrow0 P) (arrow1 P) (dd01 P)

theorem exact_inc1_proj1 : Function.Exact (inc1 P) (proj1 P) :=
  inc_proj_exact (arrow0 P) (arrow1 P) (dd01 P)

theorem exact_proj1_delta1 : Function.Exact (proj1 P) (delta1 P) := by
  intro x
  have h := proj_conn_exact (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P)
  change h2equiv (K := K) (L := L) (M := P) (conn (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P) x) = 0 ↔ _
  rw [← (h2equiv (K := K) (L := L) (M := P)).map_zero,
    (h2equiv (K := K) (L := L) (M := P)).injective.eq_iff]
  exact h x

theorem exact_delta1_inc2 : Function.Exact (delta1 P) (inc2 P) := by
  intro x
  let e := h2equiv (K := K) (L := L) (M := P)
  let e' := h2equiv (K := K) (L := L) (M := L)
  let f := conn (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P)
  let g := incH (arrow1 P) (arrow2 P)
  have h := conn_inc_exact (arrow0 P) (arrow1 P) (arrow2 P) (dd01 P) (dd12 P) (e.symm x)
  change e' (g (e.symm x)) = 0 ↔ ∃ y, e (f y) = x
  constructor
  · intro hx
    have hz : g (e.symm x) = 0 := e'.injective (hx.trans e'.map_zero.symm)
    obtain ⟨y,hy⟩ := h.mp hz
    exact ⟨y,(congrArg e hy).trans (e.apply_symm_apply x)⟩
  · rintro ⟨y,hy⟩
    have hz : f y = e.symm x := e.injective (hy.trans (e.apply_symm_apply x).symm)
    exact (congrArg e' (h.mpr ⟨y,hz⟩)).trans e'.map_zero

theorem inc0_bij : Function.Bijective (inc0 (LieAlgebra.center K L)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Z0 K L L => (z : L)) h
  · intro x
    have hx := (z0_self_iff x.val).mp x.property
    exact ⟨⟨⟨x.val,hx⟩,by rw [z0_center]; trivial⟩,Subtype.ext rfl⟩

theorem proj0_zero : proj0 (LieAlgebra.center K L) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (LieSubmodule.Quotient.mk_eq_zero _).mpr ((z0_self_iff x.val).mp x.property)

theorem delta0_inj : Function.Injective (delta0 (LieAlgebra.center K L)) :=
  conn0_inj (arrow0 _) (arrow1 _) (dd01 _) (fun x hx =>
    (LieSubmodule.Quotient.mk_eq_zero _).mpr ((z0_self_iff (R := K) (L := L) x).mp hx))

end Les
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
open OMA.S_mo_144260 LieModule.Cohomology

section Heisenberg

abbrev Heis := ℚ × ℚ × ℚ

local instance heisRing : LieRing Heis where
  toAddCommGroup := inferInstanceAs (AddCommGroup (ℚ × ℚ × ℚ))
  bracket x y := (0,0,x.1 * y.2.1 - y.1 * x.2.1)
  add_lie x y z := by
    apply Prod.ext
    · change (0 : ℚ) = 0 + 0
      simp
    · apply Prod.ext
      · change (0 : ℚ) = 0 + 0
        simp
      · change (x.1+y.1)*z.2.1-z.1*(x.2.1+y.2.1) =
          (x.1*z.2.1-z.1*x.2.1)+(y.1*z.2.1-z.1*y.2.1)
        ring
  lie_add x y z := by
    apply Prod.ext
    · change (0 : ℚ) = 0 + 0
      simp
    · apply Prod.ext
      · change (0 : ℚ) = 0 + 0
        simp
      · change x.1*(y.2.1+z.2.1)-(y.1+z.1)*x.2.1 =
          (x.1*y.2.1-y.1*x.2.1)+(x.1*z.2.1-z.1*x.2.1)
        ring
  lie_self x := by change (0,0,x.1*x.2.1-x.1*x.2.1) = (0,0,0); simp
  leibniz_lie x y z := by
    apply Prod.ext
    · change (0 : ℚ) = 0 + 0
      simp
    · apply Prod.ext
      · change (0 : ℚ) = 0 + 0
        simp
      · change x.1*0-0*x.2.1 =
          (0*z.2.1-z.1*0)+(y.1*0-0*y.2.1)
        simp

local instance heisAlg : LieAlgebra ℚ Heis where
  toModule := inferInstanceAs (Module ℚ (ℚ × ℚ × ℚ))
  lie_smul t x y := by
    change (0,0,x.1*(t*y.2.1)-(t*y.1)*x.2.1) =
      (t*0,t*0,t*(x.1*y.2.1-y.1*x.2.1))
    simp
    ring

abbrev heisZ := LieAlgebra.center ℚ Heis
abbrev heisQ := Heis ⧸ heisZ
abbrev ex1 : Heis := (1,0,0)
abbrev ex2 : Heis := (0,1,0)
abbrev ex3 : Heis := (0,0,1)

theorem heis_bracket (x y : Heis) :
    ⁅x,y⁆ = (0,0,x.1*y.2.1-y.1*x.2.1) := rfl

theorem heis_center_iff (x : Heis) : x ∈ heisZ ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h
    have h1 := congrArg (fun x : Heis => x.2.2) (h ex1)
    have h2 := congrArg (fun x : Heis => x.2.2) (h ex2)
    change 1*x.2.1-x.1*0 = 0 at h1
    change 0*x.2.1-x.1*1 = 0 at h2
    simp at h1 h2
    exact ⟨h2,h1⟩
  · rintro ⟨h1,h2⟩ y
    rw [heis_bracket,h1,h2]
    simp

def zvec : heisZ := ⟨ex3,(heis_center_iff _).mpr ⟨rfl,rfl⟩⟩

theorem zvec_ne : zvec ≠ 0 := by
  intro h
  have h' := congrArg (fun x : heisZ => x.val.2.2) h
  norm_num [zvec] at h'

theorem heisZ_ne : heisZ ≠ ⊥ := by
  intro h
  have hz : ex3 ∈ heisZ := zvec.property
  rw [h,LieSubmodule.mem_bot] at hz
  exact zvec_ne (Subtype.ext hz)

theorem heis_quo_lie (x : Heis) (q : heisQ) : ⁅x,q⁆ = 0 := by
  obtain ⟨y,rfl⟩ := quo_surj heisZ q
  rw [← LieModuleHom.map_lie]
  apply (LieSubmodule.Quotient.mk_eq_zero heisZ).mpr
  exact (heis_center_iff _).mpr ⟨rfl,rfl⟩

local instance : LieModule.IsTrivial Heis heisQ :=
  ⟨heis_quo_lie⟩

theorem heis_lie12 : ⁅ex1,ex2⁆ = ex3 := by
  rw [heis_bracket]
  norm_num

theorem heis_decomp (x : Heis) :
    x.1 • ex1 + x.2.1 • ex2 + x.2.2 • ex3 = x := by
  rcases x with ⟨a,b,c⟩
  change (a*1+b*0+c*0,a*0+b*1+c*0,a*0+b*0+c*1) = (a,b,c)
  simp

theorem heis_map_decomp {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Heis →ₗ[ℚ] M) (x : Heis) :
    f x = x.1 • f ex1 + x.2.1 • f ex2 + x.2.2 • f ex3 := by
  conv_lhs => rw [← heis_decomp x]
  rw [map_add,map_add,map_smul,map_smul,map_smul]

theorem heis_cyc_kill {M : Type*} [AddCommGroup M] [Module ℚ M]
    [LieRingModule Heis M] [LieModule ℚ Heis M] [LieModule.IsTrivial Heis M]
    (f : Z1 ℚ Heis M) : f.val ex3 = 0 := by
  have h := congrArg (fun c : twoCochain ℚ Heis M => c ex1 ex2)
    (LinearMap.mem_ker.mp f.property)
  change d₁₂ ℚ Heis M f.val ex1 ex2 = 0 at h
  rw [d₁₂_apply_apply_ofTrivial,heis_lie12,neg_eq_zero] at h
  exact h

theorem heis_center_cyc_inner (f : Z1 ℚ Heis heisZ) :
    ∃ m : Heis, d01 ℚ Heis Heis m = cochainMap1 (LieSubmodule.incl heisZ) f.val := by
  let u := (f.val ex1).val
  let v := (f.val ex2).val
  have hu := (heis_center_iff u).mp (f.val ex1).property
  have hv := (heis_center_iff v).mp (f.val ex2).property
  refine ⟨(-v.2.2,u.2.2,0), ?_⟩
  apply LinearMap.ext
  intro x
  rw [d01_eval,c1_eval,heis_map_decomp f.val x,heis_cyc_kill f,smul_zero,add_zero]
  change (0,0,x.1*u.2.2-(-v.2.2)*x.2.1) =
    (x.1*u.1+x.2.1*v.1,x.1*u.2.1+x.2.1*v.2.1,x.1*u.2.2+x.2.1*v.2.2)
  rw [hu.1,hu.2,hv.1,hv.2]
  simp
  ring

theorem heis_inc1_zero : inc1 heisZ = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨m,hm⟩ := heis_center_cyc_inner f
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m,hm⟩

def heis_map (u v w : Heis) : Heis →ₗ[ℚ] Heis where
  toFun x := x.1 • u + x.2.1 • v + x.2.2 • w
  map_add' x y := by
    change (x.1+y.1) • u + (x.2.1+y.2.1) • v + (x.2.2+y.2.2) • w =
      (x.1 • u + x.2.1 • v + x.2.2 • w) + (y.1 • u + y.2.1 • v + y.2.2 • w)
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r*x.1) • u + (r*x.2.1) • v + (r*x.2.2) • w =
      r • (x.1 • u + x.2.1 • v + x.2.2 • w)
    simp only [mul_smul,smul_add]

theorem heis_map_cyc (u v : Heis) :
    heis_map u v (0,0,u.1+v.2.1) ∈ Z1 ℚ Heis Heis := by
  apply LinearMap.mem_ker.mpr
  apply c2_ext
  intro x y
  rw [d₁₂_apply_apply]
  change ⁅x, heis_map u v (0,0,u.1+v.2.1) y⁆ -
    ⁅y, heis_map u v (0,0,u.1+v.2.1) x⁆ -
    heis_map u v (0,0,u.1+v.2.1) ⁅x,y⁆ = 0
  simp only [heis_bracket]
  change
    (0-0-(0*u.1+0*v.1+(x.1*y.2.1-y.1*x.2.1)*0),
      0-0-(0*u.2.1+0*v.2.1+(x.1*y.2.1-y.1*x.2.1)*0),
      (x.1*(y.1*u.2.1+y.2.1*v.2.1+y.2.2*0) -
        (y.1*u.1+y.2.1*v.1+y.2.2*0)*x.2.1) -
      (y.1*(x.1*u.2.1+x.2.1*v.2.1+x.2.2*0) -
        (x.1*u.1+x.2.1*v.1+x.2.2*0)*y.2.1) -
      (0*u.2.2+0*v.2.2+(x.1*y.2.1-y.1*x.2.1)*(u.1+v.2.1))) = (0,0,0)
  congr 2 <;> ring

theorem heis_proj1_surj : Function.Surjective (proj1 heisZ) := by
  intro x
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u,hu⟩ := quo_surj heisZ (f.val ex1)
  obtain ⟨v,hv⟩ := quo_surj heisZ (f.val ex2)
  let w : Heis := (0,0,u.1+v.2.1)
  let g : Z1 ℚ Heis Heis := ⟨heis_map u v w,heis_map_cyc u v⟩
  refine ⟨Submodule.Quotient.mk g, ?_⟩
  change Submodule.Quotient.mk _ = _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  change LieSubmodule.Quotient.mk' heisZ (y.1 • u + y.2.1 • v + y.2.2 • w) = f.val y
  rw [map_add,map_add,map_smul,map_smul,map_smul,hu,hv,
    (LieSubmodule.Quotient.mk_eq_zero heisZ).mpr ((heis_center_iff w).mpr ⟨rfl,rfl⟩),
    heis_map_decomp f.val y,heis_cyc_kill f]

theorem heis_h1_nontriv : Nontrivial (H1 ℚ Heis heisZ) := by
  let q : Z0 ℚ Heis heisQ := ⟨LieSubmodule.Quotient.mk' heisZ ex1, by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext; intro y
    change ⁅y, LieSubmodule.Quotient.mk' heisZ ex1⁆ = 0
    exact heis_quo_lie y _⟩
  have hq : q ≠ 0 := by
    intro h
    have h' : LieSubmodule.Quotient.mk' heisZ ex1 = 0 := congrArg Subtype.val h
    have h'' := (heis_center_iff ex1).mp ((LieSubmodule.Quotient.mk_eq_zero heisZ).mp h')
    norm_num at h''
  exact ⟨⟨delta0 heisZ q,delta0 heisZ 0,fun h => hq (delta0_inj h)⟩⟩

end Heisenberg
end OMA.Aux_mo_144260

namespace OMA.Aux_mo_144260
open OMA.S_mo_144260 LieModule.Cohomology

section HeisH2
local instance : LieRing Heis := heisRing
local instance : LieAlgebra ℚ Heis := heisAlg

def heis_form_aux (x : Heis) : Heis →ₗ[ℚ] heisZ where
  toFun y := (x.1 * y.2.2 - y.1 * x.2.2) • zvec
  map_add' := by
    intro y z
    change (x.1*(y.2.2+z.2.2)-(y.1+z.1)*x.2.2) • zvec =
      (x.1*y.2.2-y.1*x.2.2) • zvec + (x.1*z.2.2-z.1*x.2.2) • zvec
    rw [← add_smul]
    congr 1
    ring
  map_smul' := by
    intro r y
    change (x.1*(r*y.2.2)-(r*y.1)*x.2.2) • zvec = r • ((x.1*y.2.2-y.1*x.2.2) • zvec)
    rw [← mul_smul]
    congr 1
    ring

def heis_form_bilin : Heis →ₗ[ℚ] Heis →ₗ[ℚ] heisZ where
  toFun := heis_form_aux
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change ((x.1+y.1)*z.2.2-z.1*(x.2.2+y.2.2)) • zvec =
      (x.1*z.2.2-z.1*x.2.2) • zvec + (y.1*z.2.2-z.1*y.2.2) • zvec
    rw [← add_smul]
    congr 1
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    change ((r*x.1)*y.2.2-y.1*(r*x.2.2)) • zvec = r • ((x.1*y.2.2-y.1*x.2.2) • zvec)
    rw [← mul_smul]
    congr 1
    ring

def heis_form : twoCochain ℚ Heis heisZ :=
  ⟨heis_form_bilin, by intro x; change (x.1*x.2.2-x.1*x.2.2) • zvec = 0; simp⟩

theorem heis_form_eval (x y : Heis) :
    heis_form x y = (x.1*y.2.2-y.1*x.2.2) • zvec := rfl

theorem heis_form_cyc : heis_form ∈ twoCocycle ℚ Heis heisZ := by
  rw [mem_twoCocycle_iff]
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  rw [d₂₃_apply]
  change _ = (0 : heisZ)
  simp only [trivial_lie_zero,sub_self,add_zero,zero_sub,heis_form_eval,heis_bracket]
  rw [← neg_smul,← add_smul,← sub_smul]
  convert zero_smul ℚ zvec using 2
  ring

theorem heis_h2_nontriv : Nontrivial (H2 ℚ Heis heisZ) := by
  let a : Z2 ℚ Heis heisZ := ⟨twoCochainToAlt ℚ Heis heisZ heis_form,⟨heis_form,heis_form_cyc,rfl⟩⟩
  refine ⟨⟨Submodule.Quotient.mk a,0,?_⟩⟩
  intro h
  have h' := (Submodule.Quotient.mk_eq_zero _).mp h
  change (a : Heis [⋀^Fin 2]→ₗ[ℚ] heisZ) ∈ B2 ℚ Heis heisZ at h'
  obtain ⟨b,⟨f,hf⟩,hb⟩ := h'
  have heq : d₁₂ ℚ Heis heisZ f = heis_form :=
    hf.trans (alt_inj hb)
  have hval := congrArg (fun c : twoCochain ℚ Heis heisZ => c ex1 ex3) heq
  change d₁₂ ℚ Heis heisZ f ex1 ex3 = heis_form ex1 ex3 at hval
  rw [d₁₂_apply_apply_ofTrivial,heis_form_eval] at hval
  have hz : ⁅ex1,ex3⁆ = 0 := by rw [heis_bracket]; norm_num
  rw [hz,map_zero,neg_zero] at hval
  change 0 = (1*1-0*0 : ℚ) • zvec at hval
  norm_num at hval
  exact zvec_ne hval.symm

end HeisH2
end OMA.Aux_mo_144260

open OMA.S_mo_144260 OMA.Aux_mo_144260 LieModule.Cohomology in
theorem OMA.solution : type_of% @OMA.S_mo_144260.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro R L _ _ _
    exact ⟨inferInstance,z0_center,b1_center,d₁₂_apply_apply_ofTrivial R L _⟩
  · intro K L _ _ _
    dsimp only
    refine ⟨inc_inj _,quo_surj _,exact0 _,c1_inj _,c1_surj _,exact1 _,
      c2_inj _,c2_surj _,exact2 _,natural0 _,natural0 _,natural1 _,natural1 _,?_,?_⟩
    · exact natural2 _
    · exact natural2 _
  · intro K L _ _ _
    dsimp only
    let P := LieAlgebra.center K L
    refine ⟨inc0 P,proj0 P,delta0 P,inc1 P,proj1 P,delta1 P,inc2 P,
      ?_,?_,delta0_spec P,inc1_spec P,proj1_spec P,delta1_spec P,inc2_spec P,
      inc0_bij,proj0_zero,delta0_inj,exact_range (exact_delta0_inc1 P),
      exact_range (exact_inc1_proj1 P),exact_range (exact_proj1_delta1 P),
      exact_range (exact_delta1_inc2 P),?_,?_⟩
    · intro z
      rfl
    · intro x
      rfl
    · change Function.Injective (proj1 P) ∧ Function.Surjective (proj1 P) ↔
        Function.Surjective (delta0 P) ∧ Function.Injective (inc2 P)
      rw [inj_iff_zero (exact_inc1_proj1 P),surj_iff_zero (exact_proj1_delta1 P),
        surj_iff_zero (exact_delta0_inc1 P),inj_iff_zero (exact_delta1_inc2 P)]
    · change Function.Injective (proj1 P) ∧ Function.Surjective (proj1 P) ↔
        inc1 P = 0 ∧ delta1 P = 0
      rw [inj_iff_zero (exact_inc1_proj1 P),surj_iff_zero (exact_proj1_delta1 P)]
  · intro K L _ _ _
    exact centerless
  · intro K L _ _ _
    exact center_perfect
  · let _ := heisRing
    let _ := heisAlg
    refine ⟨Heis,heisRing,heisAlg,heisZ_ne,heis_h1_nontriv,heis_h2_nontriv,
      delta0 heisZ,inc1 heisZ,proj1 heisZ,delta1 heisZ,
      inc1_spec heisZ,proj1_spec heisZ,?_,heis_inc1_zero,?_,?_⟩
    · exact ⟨delta0_inj,(surj_iff_zero (exact_delta0_inc1 heisZ)).mpr heis_inc1_zero⟩
    · exact (surj_iff_zero (exact_proj1_delta1 heisZ)).mp heis_proj1_surj
    · exact ⟨(inj_iff_zero (exact_inc1_proj1 heisZ)).mpr heis_inc1_zero,heis_proj1_surj⟩
