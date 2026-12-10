import OMAStatements.S_mo_171417
import Mathlib

-- Problem: mo-171417
-- Upstream: https://mathoverflow.net/questions/171417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_171417
open OMA.S_mo_171417

theorem grp {G H : RawGrp} {φ : RawGrpAction G H}
    (g : IsGrp G) (h : IsGrp H) (a : IsGrpAction φ) :
    IsGrp (semidirectGrp φ) := by
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ ⟨r,k⟩
    simp only [semidirectGrp, a.act_mul, a.act_map_mul, h.mul_assoc, g.mul_assoc]
  · rintro ⟨p,i⟩
    simp [semidirectGrp, a.act_one, h.one_mul, g.one_mul]
  · rintro ⟨p,i⟩
    simp [semidirectGrp, a.act_map_one, h.mul_one, g.mul_one]
  · rintro ⟨p,i⟩
    simp only [semidirectGrp, ← a.act_map_mul, h.inv_mul, a.act_map_one, g.inv_mul]
  · rintro ⟨p,i⟩
    simp only [semidirectGrp, ← a.act_mul, g.mul_inv, a.act_one, h.mul_inv]

abbrev rawAddGroup {R : RawCommRing} {L : RawLieAlg R} (l : IsLieAlg L) : AddCommGroup L.car := by
  letI : Add L.car := ⟨L.add⟩
  letI : Neg L.car := ⟨L.neg⟩
  letI : Zero L.car := ⟨L.zero⟩
  letI : AddGroup L.car := AddGroup.ofLeftAxioms l.add_assoc l.zero_add
    (fun a => by change L.add (L.neg a) a = L.zero; rw [l.add_comm, l.add_neg])
  exact { (inferInstance : AddGroup L.car) with add_comm := l.add_comm }

theorem raw_add {R : RawCommRing} {L : RawLieAlg R} (l : IsLieAlg L) :
    L.add = @HAdd.hAdd L.car L.car L.car (@instHAdd L.car (rawAddGroup l).toAdd) := rfl

theorem raw_neg {R : RawCommRing} {L : RawLieAlg R} (l : IsLieAlg L) :
    L.neg = @Neg.neg L.car (rawAddGroup l).toNeg := rfl

theorem raw_zero {R : RawCommRing} {L : RawLieAlg R} (l : IsLieAlg L) :
    L.zero = @OfNat.ofNat L.car 0 (@Zero.toOfNat0 L.car (rawAddGroup l).toZero) := rfl

theorem mapZero {R : RawCommRing} {L M : RawLieAlg R}
    (l : IsLieAlg L) (m : IsLieAlg M) (f : L.car → M.car)
    (hf : ∀ x y, f (L.add x y) = M.add (f x) (f y)) :
    f L.zero = M.zero := by
  let := rawAddGroup l
  let := rawAddGroup m
  have hh := hf L.zero L.zero
  rw [l.zero_add] at hh
  change f L.zero = f L.zero + f L.zero at hh
  have hh' : f L.zero + 0 = f L.zero + f L.zero := by simpa only [add_zero] using hh
  exact (add_left_cancel hh').symm

theorem mapNeg {R : RawCommRing} {L M : RawLieAlg R}
    (l : IsLieAlg L) (m : IsLieAlg M) (f : L.car → M.car)
    (hf : ∀ x y, f (L.add x y) = M.add (f x) (f y)) (x : L.car) :
    f (L.neg x) = M.neg (f x) := by
  let := rawAddGroup m
  have hh := hf x (L.neg x)
  rw [l.add_neg, mapZero l m f hf] at hh
  change 0 = f x + f (L.neg x) at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

theorem skew {R : RawCommRing} {L : RawLieAlg R} (l : IsLieAlg L) (x y : L.car) :
    L.br x y = L.neg (L.br y x) := by
  let := rawAddGroup l
  have hh := l.br_self (L.add x y)
  simp only [l.br_add_left, l.br_add_right, l.br_self, l.zero_add] at hh
  change L.br x y + (L.br y x + 0) = 0 at hh
  rw [add_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh


theorem lie {R : RawCommRing} {g h : RawLieAlg R} {d : RawLieDerAction g h}
    (gg : IsLieAlg g) (hh : IsLieAlg h) (dd : IsLieDerAction d) :
    IsLieAlg (semidirectLie d) := by
  let := rawAddGroup hh
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp [semidirectLie, gg.add_assoc, hh.add_assoc]
  · rintro ⟨a,x⟩
    simp [semidirectLie, gg.zero_add, hh.zero_add]
  · rintro ⟨a,x⟩
    simp [semidirectLie, gg.add_neg, hh.add_neg]
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp [semidirectLie, gg.add_comm, hh.add_comm]
  · rintro r ⟨a,x⟩ ⟨b,y⟩
    simp [semidirectLie, gg.smul_add, hh.smul_add]
  · rintro r s ⟨a,x⟩
    simp [semidirectLie, gg.add_smul, hh.add_smul]
  · rintro r s ⟨a,x⟩
    simp [semidirectLie, gg.mul_smul, hh.mul_smul]
  · rintro ⟨a,x⟩
    simp [semidirectLie, gg.one_smul, hh.one_smul]
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp only [semidirectLie, lieSub, gg.br_add_left, hh.br_add_left,
      dd.act_add_left, dd.act_add_right, Prod.mk.injEq, and_true]
    simp only [raw_add hh, raw_neg hh]
    abel
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp only [semidirectLie, lieSub, gg.br_add_right, hh.br_add_right,
      dd.act_add_left, dd.act_add_right, Prod.mk.injEq, and_true]
    simp only [raw_add hh, raw_neg hh]
    abel
  · rintro r ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, lieSub, gg.br_smul_left, hh.br_smul_left,
      dd.act_smul_left, dd.act_smul_right,
      hh.smul_add, mapNeg hh hh (h.smul r) (hh.smul_add r)]
  · rintro r ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, lieSub, gg.br_smul_right, hh.br_smul_right,
      dd.act_smul_left, dd.act_smul_right,
      hh.smul_add, mapNeg hh hh (h.smul r) (hh.smul_add r)]
  · rintro ⟨a,x⟩
    simp [semidirectLie, lieSub, hh.br_self, gg.br_self, hh.zero_add, hh.add_neg]
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    simp only [semidirectLie, lieSub, gg.jacobi, Prod.mk.injEq, and_true,
      hh.br_add_right, mapNeg hh hh _ (hh.br_add_right _),
      dd.act_add_right, mapNeg hh hh _ (dd.act_add_right _), dd.act_der, dd.act_br]
    rw [skew hh (d.act x b) c, skew hh (d.act y c) a, skew hh (d.act z a) b]
    have hj := hh.jacobi a b c
    simp only [raw_add hh, raw_neg hh, raw_zero hh] at *
    calc
      _ = h.br a (h.br b c) + h.br b (h.br c a) + h.br c (h.br a b) := by abel
      _ = 0 := hj


theorem adHmap {D : RawSemidirectAdjointData} (v : IsValidAdjointData D) (h : D.H.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi)
      (fun p => (D.hLie.add (D.adH h p.1) (D.gamma h p.2), p.2)) := by
  let := rawAddGroup v.hLie_ok
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, (v.adH_hom h).map_add, v.gamma_add, Prod.mk.injEq, and_true]
    simp only [raw_add v.hLie_ok]
    abel
  · rintro r ⟨a,x⟩
    simp only [semidirectLie, (v.adH_hom h).map_smul, v.gamma_smul, v.hLie_ok.smul_add]
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, lieSub, (v.adH_hom h).map_add,
      (v.adH_hom h).map_br, mapNeg v.hLie_ok v.hLie_ok _ (v.adH_hom h).map_add,
      v.hLie_ok.br_add_left, v.hLie_ok.br_add_right, v.dphi_ok.act_add_right,
      Prod.mk.injEq, and_true]
    rw [← v.gamma_mc h x y, skew v.hLie_ok (D.adH h a) (D.gamma h y)]
    unfold lieSub
    have hx := v.gamma_br_mixed h x b
    have hy := v.gamma_br_mixed h y a
    simp only [raw_add v.hLie_ok, raw_neg v.hLie_ok] at *
    rw [← hx, ← hy]
    abel

theorem adGmap {D : RawSemidirectAdjointData} (v : IsValidAdjointData D) (g : D.G.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi)
      (fun p => (D.Phi g p.1, D.adG g p.2)) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, (v.Phi_hom g).map_add, (v.adG_hom g).map_add]
  · rintro r ⟨a,x⟩
    simp only [semidirectLie, (v.Phi_hom g).map_smul, (v.adG_hom g).map_smul]
  · rintro ⟨a,x⟩ ⟨b,y⟩
    simp only [semidirectLie, lieSub, (v.Phi_hom g).map_add,
      (v.Phi_hom g).map_br, (v.adG_hom g).map_br,
      mapNeg v.hLie_ok v.hLie_ok _ (v.Phi_hom g).map_add, v.Phi_dphi_equiv]

theorem adHom {D : RawSemidirectAdjointData} (v : IsValidAdjointData D)
    (hg : D.H.car × D.G.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi) (semidirectAdMap D hg) := by
  have a := adHmap v hg.1
  have b := adGmap v hg.2
  let f := fun p : (semidirectLie D.dphi).car =>
    (D.hLie.add (D.adH hg.1 p.1) (D.gamma hg.1 p.2), p.2)
  constructor
  · intro x y
    exact (congrArg f (b.map_add x y)).trans (a.map_add _ _)
  · intro r x
    exact (congrArg f (b.map_smul r x)).trans (a.map_smul _ _)
  · intro x y
    exact (congrArg f (b.map_br x y)).trans (a.map_br _ _)

theorem adOne {D : RawSemidirectAdjointData} (v : IsValidAdjointData D)
    (p : D.hLie.car × D.gLie.car) :
    semidirectAdMap D (semidirectGrp D.φ).one p = p := by
  rcases p with ⟨a,x⟩
  simp [semidirectAdMap, semidirectGrp, v.adG_one, v.Phi_one, v.adH_one, v.gamma_one,
    fun a => (v.hLie_ok.add_comm a D.hLie.zero).trans (v.hLie_ok.zero_add a)]

theorem adMul {D : RawSemidirectAdjointData} (v : IsValidAdjointData D)
    (p q : D.H.car × D.G.car) (yx : D.hLie.car × D.gLie.car) :
    semidirectAdMap D ((semidirectGrp D.φ).mul p q) yx =
      semidirectAdMap D p (semidirectAdMap D q yx) := by
  let := rawAddGroup v.hLie_ok
  rcases p with ⟨h,g⟩
  rcases q with ⟨k,j⟩
  rcases yx with ⟨a,x⟩
  simp only [semidirectAdMap, semidirectGrp, v.adG_mul, v.adH_mul, v.Phi_mul,
    v.gamma_cocycle, v.gamma_equiv, (v.Phi_hom g).map_add, (v.adH_hom h).map_add,
    v.Phi_adH_equiv, Prod.mk.injEq, and_true]
  simp only [raw_add v.hLie_ok]
  abel

theorem part2 : part2_canonical_adjoint := by
  intro D v
  have gr := grp v.G_ok v.H_ok v.φ_ok
  refine ⟨adHom v, adOne v, adMul v, ?_, ?_, ?_⟩
  · intro p yx
    constructor
    · exact (adMul v p ((semidirectGrp D.φ).inv p) yx).symm.trans
        ((congrArg (fun q : (semidirectGrp D.φ).car => semidirectAdMap D q yx)
          (gr.mul_inv p)).trans (adOne v yx))
    · exact (adMul v ((semidirectGrp D.φ).inv p) p yx).symm.trans
        ((congrArg (fun q : (semidirectGrp D.φ).car => semidirectAdMap D q yx)
          (gr.inv_mul p)).trans (adOne v yx))
  · intro A hm hh hg p yx
    have hp : (semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one,p.2) = p := by
      simp [semidirectGrp, v.φ_ok.act_map_one, v.H_ok.mul_one, v.G_ok.one_mul]
    calc
      A p yx = A (p.1, D.G.one) (A (D.H.one,p.2) yx) :=
        (congrArg (fun q => A q yx) hp).symm.trans (hm _ _ _)
      _ = semidirectAdMap D (p.1,D.G.one) (semidirectAdMap D (D.H.one,p.2) yx) := by rw [hg, hh]
      _ = semidirectAdMap D p yx :=
        (adMul v (p.1,D.G.one) (D.H.one,p.2) yx).symm.trans
          (congrArg (fun q => semidirectAdMap D q yx) hp)
  · intro hp hg h g y x
    simp [semidirectAdMap, hp, hg,
      fun a => (v.hLie_ok.add_comm a D.hLie.zero).trans (v.hLie_ok.zero_add a)]


theorem heisValid : IsValidAdjointData heisRawData := by
  repeat' (first | rfl | intro x | constructor)
  all_goals
    simp only [heisRawData, intRing, intAddGrp, int2AddGrp, heisGrpAction,
      intAbLie, int2AbLie, heisDerAction, lieSub, Prod.mk.injEq]
  all_goals (try simp [show Int.neg = (fun x : Int => -x) from rfl])
  all_goals (try constructor) <;> ring

theorem heisZeroValid : IsValidAdjointData heisZeroGammaRawData := by
  repeat' (first | rfl | intro x | constructor)
  all_goals
    simp only [heisZeroGammaRawData, intRing, intAddGrp, int2AddGrp, heisGrpAction,
      intAbLie, int2AbLie, heisDerAction, lieSub, Prod.mk.injEq]
  all_goals (try simp [show Int.neg = (fun x : Int => -x) from rfl])
  all_goals (try constructor) <;> ring

theorem part3 : part3_heisenberg_witnesses := by
  refine ⟨heisValid, heisZeroValid, ?_, ?_, ?_⟩
  · intro a b n y₁ y₂ x
    simp only [semidirectAdMap, heisRawData, int2AbLie, Prod.mk.injEq, and_true]
    constructor <;> ring
  · constructor
    · rfl
    · change (((1, 0), 0) : (Int × Int) × Int) ≠ ((0, 0), 0)
      decide
  · decide

end OMA.Aux_mo_171417

theorem OMA.solution : type_of% @OMA.S_mo_171417.main := by
  open OMA.Aux_mo_171417 in
  exact ⟨⟨fun _ _ _ => grp, fun _ _ _ _ _ => lie⟩, part2, part3⟩
