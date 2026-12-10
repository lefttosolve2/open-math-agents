import OMAStatements.S_mo_514150
import Mathlib

-- Problem: mo-514150
-- Upstream: https://mathoverflow.net/questions/514150
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

theorem factor (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X)
    (α : C.Hom pc.syz ih.cosyz) :
    (FactorsThroughInj C α ↔ FactorsThroughProj C α) ∧
    (FactorsThroughInj C α ↔ ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι)) := by
  have hI : FactorsThroughInj C α ↔ ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι) := by
    constructor
    · rintro ⟨E, he, u, v, rfl⟩
      obtain ⟨u', hu⟩ := he pc.ι pc.exact.mono u
      obtain ⟨ψ, hψ⟩ := pc.proj ih.q ih.exact.epi (C.comp v u')
      exact ⟨ψ, by rw [C.comp_assoc, hψ, ← C.comp_assoc, hu]⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨ih.I, ih.inj, C.comp ψ pc.ι, ih.q, rfl⟩
  have hP : FactorsThroughProj C α ↔ ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι) := by
    constructor
    · rintro ⟨Q, hQ, u, v, rfl⟩
      obtain ⟨v', hv⟩ := hQ ih.q ih.exact.epi v
      obtain ⟨ψ, hψ⟩ := ih.inj pc.ι pc.exact.mono (C.comp v' u)
      exact ⟨ψ, by rw [hψ, C.comp_assoc, hv]⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨pc.P, pc.proj, pc.ι, C.comp ih.q ψ, C.comp_assoc _ _ _⟩
  exact ⟨hI.trans hP.symm, hI⟩

theorem add_zero' (C : ModCat) {A B} (f : C.Hom A B) :
    C.add f (C.zero A B) = f := by rw [C.add_comm, C.zero_add]

theorem neg_add' (C : ModCat) {A B} (f : C.Hom A B) :
    C.add (C.neg f) f = C.zero A B := by rw [C.add_comm, C.add_neg]

theorem neg_unique (C : ModCat) {A B} (f g : C.Hom A B)
    (h : C.add f g = C.zero A B) : g = C.neg f := by
  calc
    g = C.add (C.zero A B) g := (C.zero_add g).symm
    _ = C.add (C.add (C.neg f) f) g := by rw [neg_add']
    _ = C.neg f := by rw [C.add_assoc, h, add_zero']

theorem orbit (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X) :
    IsIRigid C X pc ih ↔ OrbitDiffSurj C X pc ih := by
  constructor
  · rintro ⟨he, hn⟩ ψ
    have hh := hn (C.comp ih.q (C.comp ψ pc.ι)) ⟨ih.I, ih.inj, C.comp ψ pc.ι, ih.q, rfl⟩
    obtain ⟨w, hw⟩ := ih.exact.ker_univ (C.comp ψ pc.ι) hh
    obtain ⟨u, hu⟩ := he w
    obtain ⟨a, ha⟩ := pc.proj pc.π pc.exact.epi u
    let k := C.comp (canonicalMap C pc ih) a
    have hk : C.comp k pc.ι = C.comp ψ pc.ι := by
      unfold k canonicalMap
      rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc pc.π, ha, hu, hw]
    have hzero : C.comp (C.add ψ (C.neg k)) pc.ι = C.zero pc.syz ih.I := by
      rw [C.add_comp, ← hk]
      exact (C.add_comp k (C.neg k) pc.ι).symm.trans (by rw [C.add_neg, C.zero_comp])
    obtain ⟨v, hv⟩ := pc.exact.coker_univ (C.add ψ (C.neg k)) hzero
    obtain ⟨b, hb⟩ := ih.inj ih.j ih.exact.mono v
    refine ⟨a, b, ?_⟩
    unfold canonicalMap
    rw [C.comp_assoc, hb, hv]
    change ψ = C.add (C.add ψ (C.neg k)) k
    rw [C.add_assoc, neg_add', add_zero']
  · intro h
    constructor
    · intro w
      obtain ⟨ψ, hψ⟩ := ih.inj pc.ι pc.exact.mono (C.comp ih.j w)
      obtain ⟨a, b, hab⟩ := h ψ
      refine ⟨C.comp pc.π a, ih.exact.mono pc.syz _ _ ?_⟩
      rw [← hψ, hab, C.add_comp]
      unfold canonicalMap
      rw [← C.comp_assoc b, ← C.comp_assoc ih.j, pc.exact.comp_eq_zero,
        C.comp_zero, C.comp_zero, C.zero_add]
      simp only [C.comp_assoc]
    · intro α hα
      obtain ⟨ψ, rfl⟩ := ((factor C X pc ih α).2.mp hα)
      obtain ⟨a, b, hab⟩ := h ψ
      rw [hab, C.add_comp, C.comp_add]
      unfold canonicalMap
      rw [← C.comp_assoc b, ← C.comp_assoc ih.j, pc.exact.comp_eq_zero,
        C.comp_zero, C.comp_zero, C.comp_zero, C.zero_add]
      simp only [C.comp_assoc]
      rw [ih.exact.comp_eq_zero, C.zero_comp, C.zero_comp, C.zero_comp]

theorem zero_id_exact (C : ModCat) (Z X : C.Obj) (hz : IsZeroObj C Z) :
    ShortExact C (C.zero Z X) (C.id X) where
  mono := fun W u v _ => (hz.2 W u).trans (hz.2 W v).symm
  epi := fun W u v h => by simpa only [C.comp_id] using h
  comp_eq_zero := C.id_comp _
  ker_univ := by
    intro W u hu
    exact ⟨C.zero W Z, by rw [C.comp_zero, ← hu, C.id_comp]⟩
  coker_univ := fun v _ => ⟨v, C.comp_id _⟩

theorem id_zero_exact (C : ModCat) (Z X : C.Obj) (hz : IsZeroObj C Z) :
    ShortExact C (C.id X) (C.zero X Z) where
  mono := fun W u v h => by simpa only [C.id_comp] using h
  epi := fun W u v _ => (hz.1 W u).trans (hz.1 W v).symm
  comp_eq_zero := C.comp_id _
  ker_univ := fun u _ => ⟨u, C.id_comp _⟩
  coker_univ := by
    intro W v hv
    exact ⟨C.zero Z W, by rw [C.zero_comp, ← hv, C.comp_id]⟩

theorem projInj (C : ModCat) (Z : C.Obj) (hz : IsZeroObj C Z) :
    (∀ (X : C.Obj), IsProj C X → ∀ (ih : InjHull C X),
      ∃ pc : ProjCover C X, pc.syz = Z ∧ pc.P = X ∧ IsIRigid C X pc ih) ∧
    (∀ (X : C.Obj), IsInj C X → ∀ (pc : ProjCover C X),
      ∃ ih : InjHull C X, ih.I = X ∧ ih.cosyz = Z ∧ IsIRigid C X pc ih) := by
  constructor
  · intro X hp ih
    refine ⟨⟨Z, X, C.zero Z X, C.id X, hp, zero_id_exact C Z X hz⟩, rfl, rfl, ?_⟩
    exact ⟨fun w => ⟨C.zero X X, (C.comp_zero _).trans (hz.1 X w).symm⟩,
      fun α _ => hz.1 _ α⟩
  · intro X hi pc
    refine ⟨⟨X, Z, C.id X, C.zero X Z, hi, id_zero_exact C Z X hz⟩, rfl, rfl, ?_⟩
    exact ⟨hi pc.ι pc.exact.mono, fun α _ => hz.2 _ α⟩

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

abbrev K := ZMod 2
abbrev V (n : Nat) := Fin n → K

def b2 (b : Bool) : K := if b then 1 else 0
def k2 (k : K) : Bool := k ≠ 0

theorem bk (k : K) : b2 (k2 k) = k := by
  revert k
  decide

theorem kb (b : Bool) : k2 (b2 b) = b := by
  cases b <;> decide

theorem badd (b c : Bool) : b2 (xor b c) = b2 b + b2 c := by
  cases b <;> cases c <;> decide

theorem kadd (b c : K) : k2 (b + c) = xor (k2 b) (k2 c) := by
  revert b c
  decide

def enc {n} (x : Fin n → Bool) : V n := fun i => b2 (x i)
def dec {n} (x : V n) : Fin n → Bool := fun i => k2 (x i)

theorem enc_dec {n} (x : V n) : enc (dec x) = x := by
  funext i; exact bk _
theorem dec_enc {n} (x : Fin n → Bool) : dec (enc x) = x := by
  funext i; exact kb _
theorem enc_add {n} (x y : Fin n → Bool) : enc (xorVec x y) = enc x + enc y := by
  funext i; exact badd _ _
theorem dec_add {n} (x y : V n) : dec (x + y) = xorVec (dec x) (dec y) := by
  funext i; exact kadd _ _

def toL {m n} (f : F2Lin m n) : V m →ₗ[K] V n where
  toFun x := enc (f.toFun (dec x))
  map_add' x y := by rw [dec_add, f.map_add, enc_add]
  map_smul' c x := by
    have hh : ∀ c : K, c = 0 ∨ c = 1 := by decide
    rcases hh c with rfl | rfl
    · rw [zero_smul, RingHom.id_apply, zero_smul]
      have h : enc (f.toFun (dec (0 : V m))) + enc (f.toFun (dec 0)) =
          enc (f.toFun (dec 0)) := by
        rw [← enc_add, ← f.map_add, ← dec_add, add_zero]
      exact add_left_cancel (h.trans (add_zero _).symm)
    · simp

def ofL {m n} (f : V m →ₗ[K] V n) : F2Lin m n where
  toFun x := dec (f (enc x))
  map_add x y := by rw [enc_add, map_add, dec_add]

theorem of_to {m n} (f : F2Lin m n) : ofL (toL f) = f := by
  cases f
  simp only [ofL, toL, F2Lin.mk.injEq, LinearMap.coe_mk, AddHom.coe_mk]
  funext x
  rw [dec_enc, dec_enc]

theorem to_of {m n} (f : V m →ₗ[K] V n) : toL (ofL f) = f := by
  apply LinearMap.ext; intro x; funext i
  change enc (dec (f (enc (dec x)))) i = f x i
  rw [enc_dec, enc_dec]

theorem toL_inj {m n} : Function.Injective (@toL m n) := by
  intro f g h
  rw [← of_to f, ← of_to g, h]

theorem to_comp {m n k} (g : F2Lin n k) (f : F2Lin m n) :
    toL (f2LinComp g f) = (toL g).comp (toL f) := by
  apply LinearMap.ext; intro x; funext i
  change enc (g.toFun (f.toFun (dec x))) i = enc (g.toFun (dec (enc (f.toFun (dec x))))) i
  rw [dec_enc]

theorem to_id (n) : toL (f2LinId n) = LinearMap.id := by
  apply LinearMap.ext; intro x; funext i
  change enc (dec x) i = x i
  rw [enc_dec]

theorem to_zero (m n) : toL (f2LinZero m n) = 0 := by
  apply LinearMap.ext; intro x; funext i
  rfl

theorem hom_ext {M N : RepA3} (f g : RepA3Hom M N)
    (h1 : toL f.f1 = toL g.f1) (h2 : toL f.f2 = toL g.f2)
    (h3 : toL f.f3 = toL g.f3) : f = g := by
  cases f; cases g
  simp only [RepA3Hom.mk.injEq]
  exact ⟨toL_inj h1, toL_inj h2, toL_inj h3⟩

theorem commL1 {M N : RepA3} (f : RepA3Hom M N) :
    (toL f.f2).comp (toL M.a1) = (toL N.a1).comp (toL f.f1) := by
  rw [← to_comp, ← to_comp]
  congr 1
  cases f with
  | mk f1 f2 f3 c1 c2 =>
    simp only [f2LinComp, F2Lin.mk.injEq]
    exact funext c1

theorem commL2 {M N : RepA3} (f : RepA3Hom M N) :
    (toL f.f3).comp (toL M.a2) = (toL N.a2).comp (toL f.f2) := by
  rw [← to_comp, ← to_comp]
  congr 1
  cases f with
  | mk f1 f2 f3 c1 c2 =>
    simp only [f2LinComp, F2Lin.mk.injEq]
    exact funext c2

def mkHom {M N : RepA3} (f1 : V M.d1 →ₗ[K] V N.d1)
    (f2 : V M.d2 →ₗ[K] V N.d2) (f3 : V M.d3 →ₗ[K] V N.d3)
    (h1 : f2.comp (toL M.a1) = (toL N.a1).comp f1)
    (h2 : f3.comp (toL M.a2) = (toL N.a2).comp f2) : RepA3Hom M N where
  f1 := ofL f1
  f2 := ofL f2
  f3 := ofL f3
  comm1 x := by
    have h := congrArg (fun f : V M.d1 →ₗ[K] V N.d2 => dec (f (enc x))) h1
    change dec (f2 (enc (M.a1.toFun (dec (enc x))))) =
      dec (enc (N.a1.toFun (dec (f1 (enc x))))) at h
    rw [dec_enc, dec_enc] at h
    exact h
  comm2 x := by
    have h := congrArg (fun f : V M.d2 →ₗ[K] V N.d3 => dec (f (enc x))) h2
    change dec (f3 (enc (M.a2.toFun (dec (enc x))))) =
      dec (enc (N.a2.toFun (dec (f2 (enc x))))) at h
    rw [dec_enc, dec_enc] at h
    exact h

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

abbrev C := repA3Cat
abbrev H (M N : RepA3) := RepA3Hom M N
abbrev L1 {M N : RepA3} (f : H M N) := toL f.f1
abbrev L2 {M N : RepA3} (f : H M N) := toL f.f2
abbrev L3 {M N : RepA3} (f : H M N) := toL f.f3
abbrev A1 (M : RepA3) := toL M.a1
abbrev A2 (M : RepA3) := toL M.a2

theorem Lcomp1 {M N O : RepA3} (g : H N O) (f : H M N) :
    L1 (C.comp g f) = (L1 g).comp (L1 f) := to_comp _ _
theorem Lcomp2 {M N O : RepA3} (g : H N O) (f : H M N) :
    L2 (C.comp g f) = (L2 g).comp (L2 f) := to_comp _ _
theorem Lcomp3 {M N O : RepA3} (g : H N O) (f : H M N) :
    L3 (C.comp g f) = (L3 g).comp (L3 f) := to_comp _ _
theorem Lid1 (M : RepA3) : L1 (C.id M) = LinearMap.id := to_id _
theorem Lid2 (M : RepA3) : L2 (C.id M) = LinearMap.id := to_id _
theorem Lid3 (M : RepA3) : L3 (C.id M) = LinearMap.id := to_id _
theorem Lzero1 (M N : RepA3) : L1 (C.zero M N) = 0 := to_zero _ _
theorem Lzero2 (M N : RepA3) : L2 (C.zero M N) = 0 := to_zero _ _
theorem Lzero3 (M N : RepA3) : L3 (C.zero M N) = 0 := to_zero _ _

theorem mk1 {M N : RepA3} {f1 f2 f3} {h1 h2} :
    L1 (@mkHom M N f1 f2 f3 h1 h2) = f1 := to_of _
theorem mk2 {M N : RepA3} {f1 f2 f3} {h1 h2} :
    L2 (@mkHom M N f1 f2 f3 h1 h2) = f2 := to_of _
theorem mk3 {M N : RepA3} {f1 f2 f3} {h1 h2} :
    L3 (@mkHom M N f1 f2 f3 h1 h2) = f3 := to_of _

theorem comp_eq_components {M N O : RepA3} (g : H N O) (f : H M N) (h : H M O) :
    C.comp g f = h ↔
      (L1 g).comp (L1 f) = L1 h ∧ (L2 g).comp (L2 f) = L2 h ∧
      (L3 g).comp (L3 f) = L3 h := by
  constructor
  · intro he
    rw [← Lcomp1, ← Lcomp2, ← Lcomp3, he]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1,h2,h3⟩
    exact hom_ext _ _ ((Lcomp1 g f).trans h1) ((Lcomp2 g f).trans h2) ((Lcomp3 g f).trans h3)

theorem zdimOut {n} (f : V 0 →ₗ[K] V n) : f = 0 := by
  apply LinearMap.ext
  intro x
  have h : x = 0 := Subsingleton.elim _ _
  rw [h, map_zero, LinearMap.zero_apply]

theorem zdimIn {n} (f : V n →ₗ[K] V 0) : f = 0 := Subsingleton.elim _ _

def vecMap {n} (v : V n) : V 1 →ₗ[K] V n where
  toFun x := x 0 • v
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul]

theorem vecMap_apply {n} (v : V n) : vecMap v (fun _ => 1) = v := by
  simp [vecMap]

theorem vecMap_comp {m n} (f : V m →ₗ[K] V n) (v : V m) :
    f.comp (vecMap v) = vecMap (f v) := by
  apply LinearMap.ext; intro x; simp [vecMap]

theorem vecMap_zero {n} : vecMap (0 : V n) = 0 := by
  apply LinearMap.ext; intro x; simp [vecMap]

def funMap {n} (f : V n →ₗ[K] K) : V n →ₗ[K] V 1 where
  toFun x := fun _ => f x
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

theorem funMap_comp {m n} (f : V n →ₗ[K] K) (g : V m →ₗ[K] V n) :
    (funMap f).comp g = funMap (f.comp g) := rfl

theorem funMap_zero {n} : funMap (0 : V n →ₗ[K] K) = 0 := rfl

theorem mono_components {M N : RepA3} (f : H M N) (hf : IsMono C f) :
    Function.Injective (L1 f) ∧ Function.Injective (L2 f) ∧ Function.Injective (L3 f) := by
  have aux1 : ∀ v : V M.d1, L1 f v = 0 → v = 0 := by
    intro v hv
    let g : H repP1 M := @mkHom repP1 M (vecMap v) (vecMap (A1 M v))
        (vecMap (A2 M (A1 M v))) (by
            change (vecMap (A1 M v)).comp (toL (f2LinId 1)) = _
            rw [to_id, LinearMap.comp_id]
            exact (vecMap_comp (A1 M) (v)).symm)
        (by
            change (vecMap (A2 M (A1 M v))).comp (toL (f2LinId 1)) = _
            rw [to_id, LinearMap.comp_id]
            exact (vecMap_comp (A2 M) (A1 M v)).symm)
    have hfg : C.comp f g = C.zero repP1 N := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      have h1 := LinearMap.congr_fun (commL1 f) v
      have h2 := LinearMap.congr_fun (commL2 f) (A1 M v)
      change L2 f (A1 M v) = A1 N (L1 f v) at h1
      change L3 f (A2 M (A1 M v)) = A2 N (L2 f (A1 M v)) at h2
      rw [hv, map_zero] at h1
      rw [h1, map_zero] at h2
      refine ⟨?_, ?_, ?_⟩
      · change (L1 f).comp (toL (ofL (vecMap v))) = _
        rw [to_of, vecMap_comp, hv, vecMap_zero]; rfl
      · change (L2 f).comp (toL (ofL (vecMap (A1 M v)))) = _
        rw [to_of, vecMap_comp, h1, vecMap_zero]; rfl
      · change (L3 f).comp (toL (ofL (vecMap (A2 M (A1 M v))))) = _
        rw [to_of, vecMap_comp, h2, vecMap_zero]; rfl
    have hg := hf repP1 g (C.zero repP1 M) (hfg.trans (C.comp_zero f).symm)
    have hh := congrArg (fun h : H repP1 M => L1 h (fun _ => 1)) hg
    change (toL (ofL (vecMap v))) (fun _ => 1) =
      (toL (f2LinZero 1 M.d1)) (fun _ => 1) at hh
    rw [to_of, vecMap_apply, to_zero, LinearMap.zero_apply] at hh
    exact hh
  have aux2 : ∀ v : V M.d2, L2 f v = 0 → v = 0 := by
    intro v hv
    let g : H repP2 M := @mkHom repP2 M 0 (vecMap v) (vecMap (A2 M v))
        (by
            change (vecMap v).comp (toL (f2LinZero 0 1)) = (A1 M).comp (0 : V 0 →ₗ[K] V M.d1)
            rw [to_zero, LinearMap.comp_zero, LinearMap.comp_zero])
        (by
            change (vecMap (A2 M v)).comp (toL (f2LinId 1)) = _
            rw [to_id, LinearMap.comp_id]
            exact (vecMap_comp (A2 M) (v)).symm)
    have hfg : C.comp f g = C.zero repP2 N := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      have h2 := LinearMap.congr_fun (commL2 f) v
      change L3 f (A2 M v) = A2 N (L2 f v) at h2
      rw [hv, map_zero] at h2
      refine ⟨?_, ?_, ?_⟩
      · change (L1 f).comp (toL (ofL (0 : V 0 →ₗ[K] V M.d1))) = _
        rw [to_of, LinearMap.comp_zero]; rfl
      · change (L2 f).comp (toL (ofL (vecMap v))) = _
        rw [to_of, vecMap_comp, hv, vecMap_zero]; rfl
      · change (L3 f).comp (toL (ofL (vecMap (A2 M v)))) = _
        rw [to_of, vecMap_comp, h2, vecMap_zero]; rfl
    have hg := hf repP2 g (C.zero repP2 M) (hfg.trans (C.comp_zero f).symm)
    have hh := congrArg (fun h : H repP2 M => L2 h (fun _ => 1)) hg
    change (toL (ofL (vecMap v))) (fun _ => 1) =
      (toL (f2LinZero 1 M.d2)) (fun _ => 1) at hh
    rw [to_of, vecMap_apply, to_zero, LinearMap.zero_apply] at hh
    exact hh
  have aux3 : ∀ v : V M.d3, L3 f v = 0 → v = 0 := by
    intro v hv
    let g : H repS3 M := @mkHom repS3 M 0 0 (vecMap v)
        (by
            change (0 : V 0 →ₗ[K] V M.d2).comp (toL (f2LinZero 0 0)) = (A1 M).comp 0
            rw [LinearMap.zero_comp, LinearMap.comp_zero])
        (by
            change (vecMap v).comp (toL (f2LinZero 0 1)) = (A2 M).comp 0
            rw [to_zero, LinearMap.comp_zero, LinearMap.comp_zero])
    have hfg : C.comp f g = C.zero repS3 N := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      refine ⟨?_, ?_, ?_⟩
      · change (L1 f).comp (toL (ofL (0 : V 0 →ₗ[K] V M.d1))) = _
        rw [to_of, LinearMap.comp_zero]; rfl
      · change (L2 f).comp (toL (ofL (0 : V 0 →ₗ[K] V M.d2))) = _
        rw [to_of, LinearMap.comp_zero]; rfl
      · change (L3 f).comp (toL (ofL (vecMap v))) = _
        rw [to_of, vecMap_comp, hv, vecMap_zero]; rfl
    have hg := hf repS3 g (C.zero repS3 M) (hfg.trans (C.comp_zero f).symm)
    have hh := congrArg (fun h : H repS3 M => L3 h (fun _ => 1)) hg
    change (toL (ofL (vecMap v))) (fun _ => 1) =
      (toL (f2LinZero 1 M.d3)) (fun _ => 1) at hh
    rw [to_of, vecMap_apply, to_zero, LinearMap.zero_apply] at hh
    exact hh
  exact ⟨(LinearMap.ker_eq_bot.mp (le_antisymm (fun v hv => (Submodule.mem_bot _).mpr (aux1 v hv)) bot_le)),
    (LinearMap.ker_eq_bot.mp (le_antisymm (fun v hv => (Submodule.mem_bot _).mpr (aux2 v hv)) bot_le)),
    (LinearMap.ker_eq_bot.mp (le_antisymm (fun v hv => (Submodule.mem_bot _).mpr (aux3 v hv)) bot_le))⟩

theorem epi_components {M N : RepA3} (f : H M N) (hf : IsEpi C f) :
    Function.Surjective (L1 f) ∧ Function.Surjective (L2 f) ∧ Function.Surjective (L3 f) := by
  classical
  have aux1 : Function.Surjective (L1 f) := by
    intro v
    by_contra hh
    obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem
      (p := (L1 f).range) (v := v) hh
    have hlf : l.comp (L1 f) = 0 := LinearMap.range_le_ker_iff.mp hk
    let g : H N repS1 := @mkHom N repS1 (funMap l) 0 0
      (by
          change (0 : V N.d2 →ₗ[K] V 0).comp (A1 N) = (toL (f2LinZero 1 0)).comp (funMap l)
          rw [to_zero, LinearMap.zero_comp, LinearMap.zero_comp])
      (by
          change (0 : V N.d3 →ₗ[K] V 0).comp (A2 N) = (toL (f2LinZero 0 0)).comp 0
          rw [to_zero, LinearMap.zero_comp, LinearMap.zero_comp])
    have hgf : C.comp g f = C.zero M repS1 := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      refine ⟨?_, ?_, ?_⟩
      · change (toL (ofL (funMap l))).comp (L1 f) = _
        rw [to_of, funMap_comp, hlf, funMap_zero]; rfl
      · change (toL (ofL (0 : V N.d2 →ₗ[K] V 0))).comp (L2 f) = _
        rw [to_of, LinearMap.zero_comp]; rfl
      · change (toL (ofL (0 : V N.d3 →ₗ[K] V 0))).comp (L3 f) = _
        rw [to_of, LinearMap.zero_comp]; rfl
    have hg := hf repS1 g (C.zero N repS1) (hgf.trans (C.zero_comp f).symm)
    have hh := congrArg (fun h : H N repS1 => L1 h v (0 : Fin 1)) hg
    change (toL (ofL (funMap l))) v (0 : Fin 1) =
      (toL (f2LinZero N.d1 1)) v (0 : Fin 1) at hh
    rw [to_of, to_zero] at hh
    exact hl hh
  have aux2 : Function.Surjective (L2 f) := by
    intro v
    by_contra hh
    obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem
      (p := (L2 f).range) (v := v) hh
    have hlf : l.comp (L2 f) = 0 := LinearMap.range_le_ker_iff.mp hk
    let g : H N repI2 := @mkHom N repI2 ((funMap l).comp (A1 N)) (funMap l) 0
      (by
          change (funMap l).comp (A1 N) = (toL (f2LinId 1)).comp ((funMap l).comp (A1 N))
          rw [to_id, LinearMap.id_comp])
      (by
          change (0 : V N.d3 →ₗ[K] V 0).comp (A2 N) = (toL (f2LinZero 1 0)).comp (funMap l)
          rw [to_zero, LinearMap.zero_comp, LinearMap.zero_comp])
    have hgf : C.comp g f = C.zero M repI2 := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      refine ⟨?_, ?_, ?_⟩
      · change (toL (ofL ((funMap l).comp (A1 N)))).comp (L1 f) = _
        rw [to_of, LinearMap.comp_assoc, ← commL1 f, ← LinearMap.comp_assoc, funMap_comp, hlf, funMap_zero, LinearMap.zero_comp]; rfl
      · change (toL (ofL (funMap l))).comp (L2 f) = _
        rw [to_of, funMap_comp, hlf, funMap_zero]; rfl
      · change (toL (ofL (0 : V N.d3 →ₗ[K] V 0))).comp (L3 f) = _
        rw [to_of, LinearMap.zero_comp]; rfl
    have hg := hf repI2 g (C.zero N repI2) (hgf.trans (C.zero_comp f).symm)
    have hh := congrArg (fun h : H N repI2 => L2 h v (0 : Fin 1)) hg
    change (toL (ofL (funMap l))) v (0 : Fin 1) =
      (toL (f2LinZero N.d2 1)) v (0 : Fin 1) at hh
    rw [to_of, to_zero] at hh
    exact hl hh
  have aux3 : Function.Surjective (L3 f) := by
    intro v
    by_contra hh
    obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem
      (p := (L3 f).range) (v := v) hh
    have hlf : l.comp (L3 f) = 0 := LinearMap.range_le_ker_iff.mp hk
    let g : H N repP1 := @mkHom N repP1 (((funMap l).comp (A2 N)).comp (A1 N))
      ((funMap l).comp (A2 N)) (funMap l)
      (by
          change ((funMap l).comp (A2 N)).comp (A1 N) = (toL (f2LinId 1)).comp _
          rw [to_id, LinearMap.id_comp])
      (by
          change (funMap l).comp (A2 N) = (toL (f2LinId 1)).comp _
          rw [to_id, LinearMap.id_comp])
    have hgf : C.comp g f = C.zero M repP1 := by
      apply (comp_eq_components _ _ _).2
      rw [Lzero1, Lzero2, Lzero3]
      have h2 : ((funMap l).comp (A2 N)).comp (L2 f) = 0 := by
        rw [LinearMap.comp_assoc, ← commL2 f, ← LinearMap.comp_assoc, funMap_comp, hlf,
          funMap_zero, LinearMap.zero_comp]
      have h1 : (((funMap l).comp (A2 N)).comp (A1 N)).comp (L1 f) = 0 := by
        rw [LinearMap.comp_assoc, ← commL1 f, ← LinearMap.comp_assoc, h2, LinearMap.zero_comp]
      refine ⟨?_, ?_, ?_⟩
      · change (toL (ofL (((funMap l).comp (A2 N)).comp (A1 N)))).comp (L1 f) = _
        rw [to_of, h1]; rfl
      · change (toL (ofL ((funMap l).comp (A2 N)))).comp (L2 f) = _
        rw [to_of, h2]; rfl
      · change (toL (ofL (funMap l))).comp (L3 f) = _
        rw [to_of, funMap_comp, hlf, funMap_zero]; rfl
    have hg := hf repP1 g (C.zero N repP1) (hgf.trans (C.zero_comp f).symm)
    have hh := congrArg (fun h : H N repP1 => L3 h v (0 : Fin 1)) hg
    change (toL (ofL (funMap l))) v (0 : Fin 1) =
      (toL (f2LinZero N.d3 1)) v (0 : Fin 1) at hh
    rw [to_of, to_zero] at hh
    exact hl hh
  exact ⟨aux1, aux2, aux3⟩

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

theorem lift_step {a b m n o : Nat} (p : V a →ₗ[K] V b)
    (s : V m →ₗ[K] V n) (g : V n →ₗ[K] V o)
    (h : V a →ₗ[K] V m) (f : V b →ₗ[K] V o)
    (hp : Function.Injective p) (hg : Function.Surjective g)
    (hc : g.comp (s.comp h) = f.comp p) :
    ∃ t : V b →ₗ[K] V n, t.comp p = s.comp h ∧ g.comp t = f := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective p (LinearMap.ker_eq_bot.mpr hp)
  obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective g (LinearMap.range_eq_top.mpr hg)
  refine ⟨(s.comp h).comp r + (l.comp f).comp (LinearMap.id - p.comp r), ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have he : r (p x) = x := LinearMap.congr_fun hr x
    simp [he]
  · apply LinearMap.ext
    intro x
    have he : g (l (f (x - p (r x)))) = f (x - p (r x)) := LinearMap.congr_fun hl _
    have hc' : g (s (h (r x))) = f (p (r x)) := LinearMap.congr_fun hc _
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, hc']
    rw [he, map_sub]
    abel

theorem extend_step {a b m n o : Nat} (p : V a →ₗ[K] V b)
    (s : V m →ₗ[K] V n) (g : V o →ₗ[K] V m)
    (h : V n →ₗ[K] V b) (f : V o →ₗ[K] V a)
    (hp : Function.Surjective p) (hg : Function.Injective g)
    (hc : p.comp f = h.comp (s.comp g)) :
    ∃ t : V m →ₗ[K] V a, p.comp t = h.comp s ∧ t.comp g = f := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  refine ⟨f.comp l + r.comp ((h.comp s).comp (LinearMap.id - g.comp l)), ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have he : p (r (h (s (x - g (l x))))) = h (s (x - g (l x))) := LinearMap.congr_fun hr _
    have hc' : p (f (l x)) = h (s (g (l x))) := LinearMap.congr_fun hc _
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, hc']
    rw [he, map_sub, map_sub]
    abel
  · apply LinearMap.ext
    intro x
    have he : l (g x) = x := LinearMap.congr_fun hl x
    simp [he]

theorem proj_of_inj (P : RepA3) (h1 : Function.Injective (A1 P))
    (h2 : Function.Injective (A2 P)) : IsProj C P := by
  intro M N g hg f
  change RepA3 at M N
  change H M N at g
  change H P N at f
  obtain ⟨e1,e2,e3⟩ := epi_components g hg
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective (L1 g) (LinearMap.range_eq_top.mpr e1)
  let t1 := r.comp (L1 f)
  have ht1 : (L1 g).comp t1 = L1 f := by
    dsimp [t1]
    rw [← LinearMap.comp_assoc, hr, LinearMap.id_comp]
  have hc1 : (L2 g).comp ((A1 M).comp t1) = (L2 f).comp (A1 P) := by
    rw [← LinearMap.comp_assoc, commL1 g, LinearMap.comp_assoc, ht1, commL1 f]
  obtain ⟨t2, ht2a, ht2b⟩ := lift_step (A1 P) (A1 M) (L2 g) t1 (L2 f) h1 e2 hc1
  have hc2 : (L3 g).comp ((A2 M).comp t2) = (L3 f).comp (A2 P) := by
    rw [← LinearMap.comp_assoc, commL2 g, LinearMap.comp_assoc, ht2b, commL2 f]
  obtain ⟨t3, ht3a, ht3b⟩ := lift_step (A2 P) (A2 M) (L3 g) t2 (L3 f) h2 e3 hc2
  refine ⟨mkHom t1 t2 t3 ht2a ht3a, (comp_eq_components _ _ _).2 ?_⟩
  exact ⟨(congrArg ((L1 g).comp) (to_of t1)).trans ht1,
    (congrArg ((L2 g).comp) (to_of t2)).trans ht2b,
    (congrArg ((L3 g).comp) (to_of t3)).trans ht3b⟩

theorem inj_of_surj (I : RepA3) (h1 : Function.Surjective (A1 I))
    (h2 : Function.Surjective (A2 I)) : IsInj C I := by
  intro M N g hg f
  change RepA3 at M N
  change H M N at g
  change H M I at f
  obtain ⟨e1,e2,e3⟩ := mono_components g hg
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (L3 g) (LinearMap.ker_eq_bot.mpr e3)
  let t3 := (L3 f).comp r
  have ht3 : t3.comp (L3 g) = L3 f := by
    dsimp [t3]
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
  have hc2 : (A2 I).comp (L2 f) = t3.comp ((A2 N).comp (L2 g)) := by
    rw [← commL2 g, ← LinearMap.comp_assoc, ht3, commL2 f]
  obtain ⟨t2, ht2a, ht2b⟩ := extend_step (A2 I) (A2 N) (L2 g) t3 (L2 f) h2 e2 hc2
  have hc1 : (A1 I).comp (L1 f) = t2.comp ((A1 N).comp (L1 g)) := by
    rw [← commL1 g, ← LinearMap.comp_assoc, ht2b, commL1 f]
  obtain ⟨t1, ht1a, ht1b⟩ := extend_step (A1 I) (A1 N) (L1 g) t2 (L1 f) h1 e1 hc1
  refine ⟨mkHom t1 t2 t3 ht1a.symm ht2a.symm, (comp_eq_components _ _ _).2 ?_⟩
  exact ⟨(congrArg (fun l => l.comp (L1 g)) (to_of t1)).trans ht1b,
    (congrArg (fun l => l.comp (L2 g)) (to_of t2)).trans ht2b,
    (congrArg (fun l => l.comp (L3 g)) (to_of t3)).trans ht3⟩

theorem lin_exact_kernel {a b d w : Nat} (i : V a →ₗ[K] V b) (p : V b →ₗ[K] V d)
    (hi : Function.Injective i) (hex : i.range = p.ker)
    (u : V w →ₗ[K] V b) (hu : p.comp u = 0) :
    ∃ v : V w →ₗ[K] V a, i.comp v = u := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨r.comp u, ?_⟩
  apply LinearMap.ext
  intro x
  have h : u x ∈ p.ker := LinearMap.congr_fun hu x
  rw [← hex] at h
  obtain ⟨y, hy⟩ := h
  have he : r (i y) = y := LinearMap.congr_fun hr y
  change i (r (u x)) = u x
  rw [← hy, he]

theorem lin_exact_coker {a b d w : Nat} (i : V a →ₗ[K] V b) (p : V b →ₗ[K] V d)
    (hp : Function.Surjective p) (hex : i.range = p.ker)
    (u : V b →ₗ[K] V w) (hu : u.comp i = 0) :
    ∃ v : V d →ₗ[K] V w, v.comp p = u := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  refine ⟨u.comp r, ?_⟩
  apply LinearMap.ext
  intro x
  have he : p (r (p x)) = p x := LinearMap.congr_fun hr _
  have h : x - r (p x) ∈ p.ker := by
    change p (x - r (p x)) = 0
    rw [map_sub, he, sub_self]
  rw [← hex] at h
  obtain ⟨y, hy⟩ := h
  have h0 : u (i y) = 0 := LinearMap.congr_fun hu y
  rw [hy, map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem exact_of_components {A B D : RepA3} (i : H A B) (p : H B D)
    (hi1 : Function.Injective (L1 i)) (hi2 : Function.Injective (L2 i)) (hi3 : Function.Injective (L3 i))
    (hp1 : Function.Surjective (L1 p)) (hp2 : Function.Surjective (L2 p)) (hp3 : Function.Surjective (L3 p))
    (he1 : (L1 i).range = (L1 p).ker) (he2 : (L2 i).range = (L2 p).ker)
    (he3 : (L3 i).range = (L3 p).ker) : ShortExact C i p where
  mono := by
    intro W f g h
    change RepA3 at W
    change H W A at f g
    apply hom_ext
    · apply LinearMap.ext; intro x; apply hi1
      exact LinearMap.congr_fun ((Lcomp1 i f).symm.trans ((congrArg (fun t : H W B => L1 t) h).trans (Lcomp1 i g))) x
    · apply LinearMap.ext; intro x; apply hi2
      exact LinearMap.congr_fun ((Lcomp2 i f).symm.trans ((congrArg (fun t : H W B => L2 t) h).trans (Lcomp2 i g))) x
    · apply LinearMap.ext; intro x; apply hi3
      exact LinearMap.congr_fun ((Lcomp3 i f).symm.trans ((congrArg (fun t : H W B => L3 t) h).trans (Lcomp3 i g))) x
  epi := by
    intro W f g h
    change RepA3 at W
    change H D W at f g
    apply hom_ext
    · apply LinearMap.ext; intro x; obtain ⟨y,rfl⟩ := hp1 x
      exact LinearMap.congr_fun ((Lcomp1 f p).symm.trans ((congrArg (fun t : H B W => L1 t) h).trans (Lcomp1 g p))) y
    · apply LinearMap.ext; intro x; obtain ⟨y,rfl⟩ := hp2 x
      exact LinearMap.congr_fun ((Lcomp2 f p).symm.trans ((congrArg (fun t : H B W => L2 t) h).trans (Lcomp2 g p))) y
    · apply LinearMap.ext; intro x; obtain ⟨y,rfl⟩ := hp3 x
      exact LinearMap.congr_fun ((Lcomp3 f p).symm.trans ((congrArg (fun t : H B W => L3 t) h).trans (Lcomp3 g p))) y
  comp_eq_zero := (comp_eq_components _ _ _).2 ⟨
    (LinearMap.range_le_ker_iff.mp he1.le).trans (Lzero1 _ _).symm,
    (LinearMap.range_le_ker_iff.mp he2.le).trans (Lzero2 _ _).symm,
    (LinearMap.range_le_ker_iff.mp he3.le).trans (Lzero3 _ _).symm⟩
  ker_univ := by
    intro W u hu
    change RepA3 at W
    change H W B at u
    obtain ⟨h1,h2,h3⟩ := (comp_eq_components _ _ _).1 hu
    obtain ⟨v1,hv1⟩ := lin_exact_kernel (L1 i) (L1 p) hi1 he1 (L1 u) (h1.trans (Lzero1 _ _))
    obtain ⟨v2,hv2⟩ := lin_exact_kernel (L2 i) (L2 p) hi2 he2 (L2 u) (h2.trans (Lzero2 _ _))
    obtain ⟨v3,hv3⟩ := lin_exact_kernel (L3 i) (L3 p) hi3 he3 (L3 u) (h3.trans (Lzero3 _ _))
    have hc1 : v2.comp (A1 W) = (A1 A).comp v1 := by
      apply LinearMap.ext; intro x; apply hi2
      have h := LinearMap.congr_fun (commL1 i) (v1 x)
      have h' := LinearMap.congr_fun (commL1 u) x
      simp only [LinearMap.comp_apply] at h h' ⊢
      have hh1 := LinearMap.congr_fun hv1 x
      have hh2 := LinearMap.congr_fun hv2 (A1 W x)
      simp only [LinearMap.comp_apply] at hh1 hh2
      rw [h, hh1, hh2]
      exact h'
    have hc2 : v3.comp (A2 W) = (A2 A).comp v2 := by
      apply LinearMap.ext; intro x; apply hi3
      have h := LinearMap.congr_fun (commL2 i) (v2 x)
      have h' := LinearMap.congr_fun (commL2 u) x
      simp only [LinearMap.comp_apply] at h h' ⊢
      have hh2 := LinearMap.congr_fun hv2 x
      have hh3 := LinearMap.congr_fun hv3 (A2 W x)
      simp only [LinearMap.comp_apply] at hh2 hh3
      rw [h, hh2, hh3]
      exact h'
    refine ⟨mkHom v1 v2 v3 hc1 hc2, (comp_eq_components _ _ _).2 ?_⟩
    exact ⟨(congrArg ((L1 i).comp) (to_of v1)).trans hv1,
      (congrArg ((L2 i).comp) (to_of v2)).trans hv2,
      (congrArg ((L3 i).comp) (to_of v3)).trans hv3⟩
  coker_univ := by
    intro W u hu
    change RepA3 at W
    change H B W at u
    obtain ⟨h1,h2,h3⟩ := (comp_eq_components _ _ _).1 hu
    obtain ⟨v1,hv1⟩ := lin_exact_coker (L1 i) (L1 p) hp1 he1 (L1 u) (h1.trans (Lzero1 _ _))
    obtain ⟨v2,hv2⟩ := lin_exact_coker (L2 i) (L2 p) hp2 he2 (L2 u) (h2.trans (Lzero2 _ _))
    obtain ⟨v3,hv3⟩ := lin_exact_coker (L3 i) (L3 p) hp3 he3 (L3 u) (h3.trans (Lzero3 _ _))
    have hc1 : v2.comp (A1 D) = (A1 W).comp v1 := by
      apply LinearMap.ext; intro x
      obtain ⟨y,rfl⟩ := hp1 x
      have h := LinearMap.congr_fun (commL1 p) y
      have h' := LinearMap.congr_fun (commL1 u) y
      simp only [LinearMap.comp_apply] at h h' ⊢
      have hh1 := LinearMap.congr_fun hv1 y
      have hh2 := LinearMap.congr_fun hv2 (A1 B y)
      simp only [LinearMap.comp_apply] at hh1 hh2
      rw [← h, hh1, hh2]
      exact h'
    have hc2 : v3.comp (A2 D) = (A2 W).comp v2 := by
      apply LinearMap.ext; intro x
      obtain ⟨y,rfl⟩ := hp2 x
      have h := LinearMap.congr_fun (commL2 p) y
      have h' := LinearMap.congr_fun (commL2 u) y
      simp only [LinearMap.comp_apply] at h h' ⊢
      have hh2 := LinearMap.congr_fun hv2 y
      have hh3 := LinearMap.congr_fun hv3 (A2 B y)
      simp only [LinearMap.comp_apply] at hh2 hh3
      rw [← h, hh2, hh3]
      exact h'
    refine ⟨mkHom v1 v2 v3 hc1 hc2, (comp_eq_components _ _ _).2 ?_⟩
    exact ⟨(congrArg (fun l => l.comp (L1 p)) (to_of v1)).trans hv1,
      (congrArg (fun l => l.comp (L2 p)) (to_of v2)).trans hv2,
      (congrArg (fun l => l.comp (L3 p)) (to_of v3)).trans hv3⟩

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

theorem lin_inj {m n} (f : F2Lin m n) (hf : Function.Injective f.toFun) :
    Function.Injective (toL f) := by
  intro x y h
  change enc (f.toFun (dec x)) = enc (f.toFun (dec y)) at h
  have h' := congrArg dec h
  rw [dec_enc, dec_enc] at h'
  have hh := congrArg enc (hf h')
  simpa only [enc_dec] using hh

theorem lin_surj {m n} (f : F2Lin m n) (hf : Function.Surjective f.toFun) :
    Function.Surjective (toL f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (dec y)
  refine ⟨enc x, ?_⟩
  change enc (f.toFun (dec (enc x))) = y
  rw [dec_enc, hx, enc_dec]

theorem enc_zero (n : Nat) : enc (zeroVec n) = 0 := rfl

theorem dec_zero (n : Nat) : dec (0 : V n) = zeroVec n := rfl

theorem lin_range_ker {a b d} (i : F2Lin a b) (p : F2Lin b d)
    (h : ∀ x, (∃ y, i.toFun y = x) ↔ p.toFun x = zeroVec d) :
    (toL i).range = (toL p).ker := by
  ext x
  change (∃ y, enc (i.toFun (dec y)) = x) ↔ enc (p.toFun (dec x)) = 0
  constructor
  · rintro ⟨y, hy⟩
    have hh := congrArg dec hy
    rw [dec_enc] at hh
    rw [(h (dec x)).mp ⟨dec y, hh⟩, enc_zero]
  · intro hx
    have hh := congrArg dec hx
    rw [dec_enc, dec_zero] at hh
    obtain ⟨y, hy⟩ := (h (dec x)).mpr hh
    exact ⟨enc y, by rw [dec_enc, hy, enc_dec]⟩

theorem exact_of_B {A B D : RepA3} (i : H A B) (p : H B D)
    (hi1 : Function.Injective i.f1.toFun) (hi2 : Function.Injective i.f2.toFun)
    (hi3 : Function.Injective i.f3.toFun)
    (hp1 : Function.Surjective p.f1.toFun) (hp2 : Function.Surjective p.f2.toFun)
    (hp3 : Function.Surjective p.f3.toFun)
    (he1 : ∀ x, (∃ y, i.f1.toFun y = x) ↔ p.f1.toFun x = zeroVec D.d1)
    (he2 : ∀ x, (∃ y, i.f2.toFun y = x) ↔ p.f2.toFun x = zeroVec D.d2)
    (he3 : ∀ x, (∃ y, i.f3.toFun y = x) ↔ p.f3.toFun x = zeroVec D.d3) :
    ShortExact C i p :=
  exact_of_components i p (lin_inj _ hi1) (lin_inj _ hi2) (lin_inj _ hi3)
    (lin_surj _ hp1) (lin_surj _ hp2) (lin_surj _ hp3) (lin_range_ker _ _ he1)
    (lin_range_ker _ _ he2) (lin_range_ker _ _ he3)

def embFirst : F2Lin 1 2 where
  toFun x i := if i = 0 then x 0 else false
  map_add := by decide

def embSecond : F2Lin 1 2 where
  toFun x i := if i = 1 then x 0 else false
  map_add := by decide

def prFirst : F2Lin 2 1 where
  toFun x _ := x 0
  map_add := by decide

def prSecond : F2Lin 2 1 where
  toFun x _ := x 1
  map_add := by decide

def swap2 : F2Lin 2 2 where
  toFun x i := if i = 0 then x 1 else x 0
  map_add := by decide

-- These are elementary finite tests on explicit matrices.
theorem P2proj : IsProj C repP2 := by
  apply proj_of_inj <;> apply lin_inj
  · change Function.Injective (f2LinZero 0 1).toFun
    unfold Function.Injective
    decide
  · change Function.Injective (f2LinId 1).toFun
    unfold Function.Injective
    decide

theorem I2inj : IsInj C repI2 := by
  apply inj_of_surj <;> apply lin_surj
  · change Function.Surjective (f2LinId 1).toFun
    unfold Function.Surjective
    decide
  · change Function.Surjective (f2LinZero 1 0).toFun
    unfold Function.Surjective
    decide

theorem P1inj : IsInj C repP1 := by
  apply inj_of_surj <;> apply lin_surj <;> change Function.Surjective (f2LinId 1).toFun <;>
    unfold Function.Surjective <;> decide

theorem P1S3proj : IsProj C repP1S3 := by
  apply proj_of_inj <;> apply lin_inj
  · unfold Function.Injective
    decide
  · unfold Function.Injective
    decide

theorem S1P1inj : IsInj C repS1P1 := by
  apply inj_of_surj <;> apply lin_surj
  · unfold Function.Surjective
    decide
  · unfold Function.Surjective
    decide

theorem P1P2proj : IsProj C repP1P2 := by
  apply proj_of_inj <;> apply lin_inj
  · unfold Function.Injective
    decide
  · unfold Function.Injective
    decide

theorem P1I2inj : IsInj C repP1I2 := by
  apply inj_of_surj <;> apply lin_surj
  · unfold Function.Surjective
    decide
  · unfold Function.Surjective
    decide

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

def iS2 : H repS3 repP2 := ⟨f2LinZero 0 0, f2LinZero 0 1, f2LinId 1, by decide, by decide⟩
def pS2 : H repP2 repS2 := ⟨f2LinZero 0 0, f2LinId 1, f2LinZero 1 0, by decide, by decide⟩
def jS2 : H repS2 repI2 := ⟨f2LinZero 0 1, f2LinId 1, f2LinZero 0 0, by decide, by decide⟩
def qS2 : H repI2 repS1 := ⟨f2LinId 1, f2LinZero 1 0, f2LinZero 0 0, by decide, by decide⟩

def i13 : H repP2 repP1S3 := ⟨f2LinZero 0 1, f2LinId 1, embFirst, by decide, by decide⟩
def p13 : H repP1S3 repS1S3 := ⟨f2LinId 1, f2LinZero 1 0, prSecond, by decide, by decide⟩
def j13 : H repS1S3 repS1P1 := ⟨embFirst, f2LinZero 0 1, f2LinId 1, by decide, by decide⟩
def q13 : H repS1P1 repI2 := ⟨prSecond, f2LinId 1, f2LinZero 1 0, by decide, by decide⟩

def iY : H repS3 repP1P2 := ⟨f2LinZero 0 1, f2LinZero 0 2, embSecond, by decide, by decide⟩
def pY : H repP1P2 repP1S2 := ⟨f2LinId 1, f2LinId 2, prFirst, by decide, by decide⟩
def jY : H repP1S2 repP1I2 := ⟨embFirst, f2LinId 2, f2LinId 1, by decide, by decide⟩
def qY : H repP1I2 repS1 := ⟨prSecond, f2LinZero 2 0, f2LinZero 1 0, by decide, by decide⟩

def iZ : H repS3 repP1P2 := ⟨f2LinZero 0 1, f2LinZero 0 2, embFirst, by decide, by decide⟩
def pZ : H repP1P2 repP2I2 := ⟨f2LinId 1, swap2, prSecond, by decide, by decide⟩
def jZ : H repP2I2 repP1I2 := ⟨embSecond, f2LinId 2, f2LinId 1, by decide, by decide⟩
def qZ : H repP1I2 repS1 := ⟨prFirst, f2LinZero 2 0, f2LinZero 1 0, by decide, by decide⟩

def pc2 : ProjCover C repS2 :=
  ⟨repS3, repP2, iS2, pS2, P2proj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def ih2 : InjHull C repS2 :=
  ⟨repI2, repS1, jS2, qS2, I2inj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def pc13 : ProjCover C repS1S3 :=
  ⟨repP2, repP1S3, i13, p13, P1S3proj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def ih13 : InjHull C repS1S3 :=
  ⟨repS1P1, repI2, j13, q13, S1P1inj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def pcY : ProjCover C repP1S2 :=
  ⟨repS3, repP1P2, iY, pY, P1P2proj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def ihY : InjHull C repP1S2 :=
  ⟨repP1I2, repS1, jY, qY, P1I2inj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def pcZ : ProjCover C repP2I2 :=
  ⟨repS3, repP1P2, iZ, pZ, P1P2proj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩
def ihZ : InjHull C repP2I2 :=
  ⟨repP1I2, repS1, jZ, qZ, P1I2inj, by
    apply exact_of_B
    all_goals first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide) | decide⟩

end OMA.Aux_mo_514150

namespace OMA.Aux_mo_514150
open OMA.S_mo_514150

theorem f2ext {m n} (f g : F2Lin m n) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [F2Lin.mk.injEq]
  exact funext h

theorem homB_ext {M N : RepA3} (f g : H M N)
    (h1 : ∀ x, f.f1.toFun x = g.f1.toFun x)
    (h2 : ∀ x, f.f2.toFun x = g.f2.toFun x)
    (h3 : ∀ x, f.f3.toFun x = g.f3.toFun x) : f = g := by
  cases f; cases g
  simp only [RepA3Hom.mk.injEq]
  exact ⟨f2ext _ _ h1, f2ext _ _ h2, f2ext _ _ h3⟩

theorem Bzero {m n} (f : F2Lin m n) : f.toFun (zeroVec m) = zeroVec n := by
  have h : toL f 0 = 0 := map_zero _
  change enc (f.toFun (dec (0 : V m))) = 0 at h
  rw [dec_zero] at h
  have hh := congrArg dec h
  rw [dec_enc, dec_zero] at hh
  exact hh

theorem Bout0 {n} (f : F2Lin 0 n) (x : Fin 0 → Bool) : f.toFun x = zeroVec n := by
  have h : x = zeroVec 0 := Subsingleton.elim _ _
  rw [h, Bzero]

theorem Bin0 {m} (f : F2Lin m 0) (x : Fin m → Bool) : f.toFun x = zeroVec 0 :=
  Subsingleton.elim _ _

theorem hom31zero (w : H repS3 repS1) : w = C.zero repS3 repS1 := by
  apply homB_ext
  · exact Bout0 w.f1
  · exact Bout0 w.f2
  · exact Bin0 w.f3

theorem hom32zero (w : H repS3 repS2) : w = C.zero repS3 repS2 := by
  apply homB_ext
  · exact Bout0 w.f1
  · exact Bout0 w.f2
  · exact Bin0 w.f3

theorem homP213zero (w : H repP2 repS1S3) : w = C.zero repP2 repS1S3 := by
  apply homB_ext
  · exact Bout0 w.f1
  · exact Bin0 w.f2
  · intro x
    have h := w.comm2 x
    have h' : ∀ y : Fin repS1S3.d2 → Bool, repS1S3.a2.toFun y = zeroVec repS1S3.d3 := by decide
    change w.f3.toFun x = repS1S3.a2.toFun (w.f2.toFun x) at h
    exact h.trans (h' _)

theorem nonproj2 : ¬ IsProj C repS2 := by
  intro hp
  obtain ⟨s, hs⟩ := hp pS2 pc2.exact.epi (C.id repS2)
  change H repS2 repP2 at s
  have hc := s.comm2 (fun _ => true)
  change s.f3.toFun (zeroVec 0) = s.f2.toFun (fun _ => true) at hc
  have hz : s.f2.toFun (fun _ => true) = zeroVec 1 := hc.symm.trans (Bzero s.f3)
  have hd := congrArg (fun f : H repS2 repS2 => f.f2.toFun (fun _ => true) (0 : Fin 1)) hs
  change s.f2.toFun (fun _ => true) (0 : Fin 1) = true at hd
  -- contradiction from the evaluation of the alleged section
  exact Bool.false_ne_true ((congrFun hz (0 : Fin 1)).symm.trans hd)

theorem noninj2 : ¬ IsInj C repS2 := by
  intro hi
  obtain ⟨s, hs⟩ := hi jS2 ih2.exact.mono (C.id repS2)
  change H repI2 repS2 at s
  have hc := s.comm1 (fun _ => true)
  change s.f2.toFun (fun _ => true) = zeroVec 1 at hc
  have hd := congrArg (fun f : H repS2 repS2 => f.f2.toFun (fun _ => true) (0 : Fin 1)) hs
  change s.f2.toFun (fun _ => true) (0 : Fin 1) = true at hd
  exact Bool.false_ne_true ((congrFun hc (0 : Fin 1)).symm.trans hd)

theorem rigid2 : IsIRigid C repS2 pc2 ih2 := by
  constructor
  · intro w
    change H repS3 repS2 at w
    refine ⟨C.zero repP2 repS2, ?_⟩
    exact (C.zero_comp iS2).trans (hom32zero w).symm
  · intro α _
    exact hom31zero α

theorem ext13 : Ext1Zero C repS1S3 pc13 repS1S3 := by
  intro w
  change H repP2 repS1S3 at w
  exact ⟨C.zero repP1S3 repS1S3, (C.zero_comp i13).trans (homP213zero w).symm⟩

def f13a : H repP2 repP1 := ⟨f2LinZero 0 1, f2LinId 1, f2LinId 1, by decide, by decide⟩
def f13b : H repP1 repI2 := ⟨f2LinId 1, f2LinId 1, f2LinZero 1 0, by decide, by decide⟩

theorem notrigid13 : ¬ IsIRigid C repS1S3 pc13 ih13 := by
  intro h
  have he := h.2 (C.comp f13b f13a) ⟨repP1, P1inj, f13a, f13b, rfl⟩
  have hf := congrArg (fun f : H repP2 repI2 => f.f2.toFun (fun _ => true) (0 : Fin 1)) he
  exact Bool.false_ne_true hf.symm

theorem class11 (f : F2Lin 1 1) : f = f2LinZero 1 1 ∨ f = f2LinId 1 := by
  have h : ∀ x : Fin 1 → Bool, x = zeroVec 1 ∨ x = (fun _ => true) := by decide
  rcases h (f.toFun (fun _ => true)) with h0 | h1
  · left
    apply f2ext
    intro x
    rcases h x with hx | hx
    · rw [hx, Bzero]
      rfl
    · rw [hx, h0]
      rfl
  · right
    apply f2ext
    intro x
    rcases h x with hx | hx
    · rw [hx, Bzero]
      rfl
    · rw [hx, h1]
      rfl

def secondToFirst : F2Lin 2 2 where
  toFun x i := if i = 0 then x 1 else false
  map_add := by decide

def uY : H repP1P2 repP1S2 := ⟨f2LinZero 1 1, secondToFirst, prSecond, by decide, by decide⟩

theorem extY : Ext1Zero C repP1S2 pcY repP1S2 := by
  intro w
  change H repS3 repP1S2 at w
  have hw : w.f3 = f2LinZero 1 1 ∨ w.f3 = f2LinId 1 := class11 w.f3
  rcases hw with h0 | h1
  · refine ⟨C.zero repP1P2 repP1S2, ?_⟩
    change C.comp (C.zero repP1P2 repP1S2) iY = w
    refine (C.zero_comp iY).trans ?_
    symm
    apply homB_ext
    · exact Bout0 w.f1
    · exact Bout0 w.f2
    · intro x
      change w.f3.toFun x = (f2LinZero 1 1).toFun x
      exact congrArg (fun f : F2Lin 1 1 => f.toFun x) h0
  · refine ⟨uY, ?_⟩
    change C.comp uY iY = w
    symm
    apply homB_ext
    · intro x
      exact (Bout0 w.f1 x).trans (Bout0 (C.comp uY iY).f1 x).symm
    · intro x
      exact (Bout0 w.f2 x).trans (Bout0 (C.comp uY iY).f2 x).symm
    · intro x
      have h : ∀ x : Fin 1 → Bool, prSecond.toFun (embSecond.toFun x) = x := by decide
      exact (congrArg (fun f : F2Lin 1 1 => f.toFun x) h1).trans (h x).symm

theorem rigidY : IsIRigid C repP1S2 pcY ihY :=
  ⟨extY, fun α _ => hom31zero α⟩

def wZ : H repS3 repP2I2 := ⟨f2LinZero 0 1, f2LinZero 0 2, f2LinId 1, by decide, by decide⟩

theorem zCompositeZero : ∀ x, repP2I2.a2.toFun (repP2I2.a1.toFun x) = zeroVec repP2I2.d3 := by decide

theorem notrigidZ : ¬ IsIRigid C repP2I2 pcZ ihZ := by
  intro h
  obtain ⟨u, hu⟩ := h.1 wZ
  change H repP1P2 repP2I2 at u
  have hc1 := u.comm1 (fun _ => true)
  have hc2 := u.comm2 (repP1P2.a1.toFun (fun _ => true))
  rw [hc1, zCompositeZero] at hc2
  have hz : repP1P2.a2.toFun (repP1P2.a1.toFun (fun _ => true)) =
    embFirst.toFun (fun _ => true) := by
    funext i
    change Fin 2 at i
    fin_cases i <;> decide
  rw [hz] at hc2
  have he := congrArg (fun f : H repS3 repP2I2 => f.f3.toFun (fun _ => true) (0 : Fin 1)) hu
  change u.f3.toFun (embFirst.toFun (fun _ => true)) (0 : Fin 1) = true at he
  exact Bool.false_ne_true ((congrFun hc2 (0 : Fin 1)).symm.trans he)

theorem YZnoniso (f : H repP1S2 repP2I2) (g : H repP2I2 repP1S2) :
    C.comp g f ≠ C.id repP1S2 := by
  intro h
  have hc1 := f.comm1 (fun _ => true)
  have hc2 := f.comm2 (repP1S2.a1.toFun (fun _ => true))
  rw [hc1, zCompositeZero] at hc2
  have hz : repP1S2.a2.toFun (repP1S2.a1.toFun (fun _ => true)) = (fun _ => true) := by decide
  rw [hz] at hc2
  have he := congrArg (fun k : H repP1S2 repP1S2 => k.f3.toFun (fun _ => true) (0 : Fin 1)) h
  change g.f3.toFun (f.f3.toFun (fun _ => true)) (0 : Fin 1) = true at he
  rw [hc2] at he
  have hh := congrFun (Bzero g.f3) (0 : Fin 1)
  exact Bool.false_ne_true (hh.symm.trans he)

end OMA.Aux_mo_514150

open OMA.S_mo_514150 OMA.Aux_mo_514150 in
theorem OMA.solution : type_of% @OMA.S_mo_514150.main := by
  refine ⟨factor, orbit, projInj, ?_, ?_, ?_⟩
  · exact ⟨pc2, ih2, rfl, rfl, rfl, rfl, nonproj2, noninj2, rigid2⟩
  · exact ⟨pc13, ih13, rfl, rfl, rfl, rfl, ext13, notrigid13⟩
  · exact ⟨pcY, ihY, pcZ, ihZ, rfl, rfl, rfl, rfl, rigidY, notrigidZ, YZnoniso⟩
