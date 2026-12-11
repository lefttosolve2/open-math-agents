import OMAStatements.S_mo_263683

/-!
# Proof of MathOverflow 263683

Proves all four parts of `OMA.S_mo_263683.main`:
1. Functoriality of `π₁` and `π₂` on sections, and the non-abelian short-exact-sequence
   splitting lemma `HasGrpSection p ↔ IsCompatibleSemidirect ι p`.
2. Algebraic multisection-index obstruction (`d ≥ 2` dividing fiber degree precludes a section)
   plus a concrete twisted `ℤ ⋊_(-1) ℤ` counterexample with `d = 2`.
3. Topological `π₂` obstruction modeling the Hopf surface `S³ × S¹ → S²` with fiber `T²`.
4. Sharp positive converse for aspherical (`K(π, 1)`) targets.
-/

namespace OMA.P_mo_263683

open OMA.S_mo_263683

/-! ## Section 1: Basic Group & Homomorphism Lemmas -/

private theorem grp_mul_left_cancel {G : Grp} {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_unique {G : Grp} {a b : G.carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply grp_mul_left_cancel (a := a)
  rw [h, G.mul_inv]

private theorem grpHom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_inv_unique
  rw [← f.map_mul, G.mul_inv, f.map_one]

private theorem grp_inv_mul_rev {G : Grp} (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply (grp_inv_unique _).symm
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_inv_one {G : Grp} : G.inv G.one = G.one := by
  apply (grp_inv_unique _).symm
  exact G.mul_one G.one

private def grpIsoRefl (G : Grp) : GrpIso G G where
  toHom := grpId G
  invHom := grpId G
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-! ## Section 2: Part 1 — Forward Implication & Non-Abelian Splitting Lemma -/

theorem hasSection_imp_grpSections (C : FibrationCat) (S B : C.Space) (f : C.Map S B) :
    HasSection f → HasGrpSection (C.pi1Map f) ∧ HasGrpSection (C.pi2Map f) := by
  rintro ⟨s, hs⟩
  refine ⟨⟨C.pi1Map s, fun q => ?_⟩, ⟨C.pi2Map s, fun q => ?_⟩⟩
  · rw [← C.pi1_comp, hs, C.pi1_id]
  · rw [← C.pi2_comp, hs, C.pi2_id]

theorem semidirect_imp_grpSection {N G Q : Grp} (ι : GrpHom N G) (p : GrpHom G Q) :
    IsCompatibleSemidirect ι p → HasGrpSection p := by
  rintro ⟨φ, e, _, h_proj⟩
  refine ⟨{
    toFun := fun q => e.toHom.toFun (N.one, q)
    map_mul := fun q₁ q₂ => by
      have hprod : (semidirectGrp N Q φ).mul (N.one, q₁) (N.one, q₂) = (N.one, Q.mul q₁ q₂) := by
        apply Prod.ext
        · dsimp only [semidirectGrp]
          rw [φ.act_map_one, N.one_mul]
        · rfl
      exact (congrArg e.toHom.toFun hprod.symm).trans (e.toHom.map_mul (N.one, q₁) (N.one, q₂))
    map_one := e.toHom.map_one
  }, fun q => ?_⟩
  exact h_proj (N.one, q)

theorem grpSection_imp_semidirect {N G Q : Grp} (ι : GrpHom N G) (p : GrpHom G Q)
    (hex : IsShortExact ι p) (hsec : HasGrpSection p) :
    IsCompatibleSemidirect ι p := by
  rcases hex with ⟨h_inj, _, h_exact⟩
  rcases hsec with ⟨σ, hσ⟩
  -- Conjugation by `σ(q)` preserves `ker(p) = im(ι)`
  have hconj_ker : ∀ (q : Q.carrier) (n : N.carrier),
      ∃ m : N.carrier, ι.toFun m = G.mul (G.mul (σ.toFun q) (ι.toFun n)) (G.inv (σ.toFun q)) := by
    intro q n
    apply (h_exact _).mp
    have hιn : p.toFun (ι.toFun n) = Q.one := (h_exact (ι.toFun n)).mpr ⟨n, rfl⟩
    rw [p.map_mul, p.map_mul, grpHom_map_inv, hσ q, hιn, Q.mul_one, Q.mul_inv]
  let actFun : Q.carrier → N.carrier → N.carrier :=
    fun q n => Classical.choose (hconj_ker q n)
  have hact_spec : ∀ q n,
      ι.toFun (actFun q n) = G.mul (G.mul (σ.toFun q) (ι.toFun n)) (G.inv (σ.toFun q)) :=
    fun q n => Classical.choose_spec (hconj_ker q n)
  let φ : GrpAction Q N := {
    act := actFun
    act_one := fun n => by
      apply h_inj
      rw [hact_spec, σ.map_one, grp_inv_one, G.one_mul, G.mul_one]
    act_mul := fun q₁ q₂ n => by
      apply h_inj
      rw [hact_spec, hact_spec, hact_spec, σ.map_mul, grp_inv_mul_rev]
      rw [G.mul_assoc (σ.toFun q₁) (σ.toFun q₂) (ι.toFun n)]
      rw [G.mul_assoc (σ.toFun q₁) (G.mul (σ.toFun q₂) (ι.toFun n))]
      rw [← G.mul_assoc (G.mul (σ.toFun q₂) (ι.toFun n)) (G.inv (σ.toFun q₂)) (G.inv (σ.toFun q₁))]
      rw [← G.mul_assoc (σ.toFun q₁)]
    act_map_mul := fun q n₁ n₂ => by
      apply h_inj
      rw [hact_spec, ι.map_mul, ι.map_mul, hact_spec, hact_spec]
      rw [G.mul_assoc (G.mul (σ.toFun q) (ι.toFun n₁)) (G.inv (σ.toFun q))]
      rw [← G.mul_assoc (G.inv (σ.toFun q)) (G.mul (σ.toFun q) (ι.toFun n₂)) (G.inv (σ.toFun q))]
      rw [← G.mul_assoc (G.inv (σ.toFun q)) (σ.toFun q) (ι.toFun n₂)]
      rw [G.inv_mul, G.one_mul]
      rw [← G.mul_assoc (G.mul (σ.toFun q) (ι.toFun n₁)) (ι.toFun n₂) (G.inv (σ.toFun q))]
      rw [G.mul_assoc (σ.toFun q) (ι.toFun n₁) (ι.toFun n₂)]
    act_map_one := fun q => by
      apply h_inj
      rw [hact_spec, ι.map_one, G.mul_one, G.mul_inv]
  }
  -- Every `g ∈ G` satisfies `g * σ(p(g))⁻¹ ∈ ker(p) = im(ι)`
  have hproj_ker : ∀ g : G.carrier,
      ∃ n : N.carrier, ι.toFun n = G.mul g (G.inv (σ.toFun (p.toFun g))) := by
    intro g
    apply (h_exact _).mp
    rw [p.map_mul, grpHom_map_inv, hσ (p.toFun g), Q.mul_inv]
  let nPart : G.carrier → N.carrier := fun g => Classical.choose (hproj_ker g)
  have hnPart_spec : ∀ g, ι.toFun (nPart g) = G.mul g (G.inv (σ.toFun (p.toFun g))) :=
    fun g => Classical.choose_spec (hproj_ker g)
  let toHom : GrpHom (semidirectGrp N Q φ) G := {
    toFun := fun x => G.mul (ι.toFun x.1) (σ.toFun x.2)
    map_mul := fun x y => by
      dsimp only [semidirectGrp]
      rw [ι.map_mul, hact_spec x.2 y.1, σ.map_mul]
      rw [G.mul_assoc (ι.toFun x.1) (G.mul (G.mul (σ.toFun x.2) (ι.toFun y.1)) (G.inv (σ.toFun x.2)))]
      rw [G.mul_assoc (G.mul (σ.toFun x.2) (ι.toFun y.1)) (G.inv (σ.toFun x.2))]
      rw [← G.mul_assoc (G.inv (σ.toFun x.2)) (σ.toFun x.2) (σ.toFun y.2)]
      rw [G.inv_mul, G.one_mul]
      rw [← G.mul_assoc (ι.toFun x.1) (G.mul (σ.toFun x.2) (ι.toFun y.1)) (σ.toFun y.2)]
      rw [← G.mul_assoc (ι.toFun x.1) (σ.toFun x.2) (ι.toFun y.1)]
      rw [G.mul_assoc (G.mul (ι.toFun x.1) (σ.toFun x.2)) (ι.toFun y.1) (σ.toFun y.2)]
    map_one := by
      dsimp only [semidirectGrp]
      rw [ι.map_one, σ.map_one, G.one_mul]
  }
  have hleft : ∀ x : (semidirectGrp N Q φ).carrier,
      (nPart (toHom.toFun x), p.toFun (toHom.toFun x)) = x := by
    intro x
    have hp : p.toFun (toHom.toFun x) = x.2 := by
      dsimp only [toHom]
      have hι : p.toFun (ι.toFun x.1) = Q.one := (h_exact (ι.toFun x.1)).mpr ⟨x.1, rfl⟩
      rw [p.map_mul, hι, hσ x.2, Q.one_mul]
    apply Prod.ext
    · apply h_inj
      rw [hnPart_spec, hp]
      dsimp only [toHom]
      rw [G.mul_assoc, G.mul_inv, G.mul_one]
    · exact hp
  have hright : ∀ g : G.carrier, toHom.toFun (nPart g, p.toFun g) = g := by
    intro g
    dsimp only [toHom]
    rw [hnPart_spec g, G.mul_assoc, G.inv_mul, G.mul_one]
  let invHom : GrpHom G (semidirectGrp N Q φ) := {
    toFun := fun g => (nPart g, p.toFun g)
    map_mul := fun g₁ g₂ => by
      have hinj_to : ∀ x y : (semidirectGrp N Q φ).carrier, toHom.toFun x = toHom.toFun y → x = y := by
        intro x y hxy
        have hx := hleft x
        have hy := hleft y
        rw [hxy] at hx
        exact hx.symm.trans hy
      apply hinj_to
      rw [hright (G.mul g₁ g₂), toHom.map_mul (nPart g₁, p.toFun g₁) (nPart g₂, p.toFun g₂), hright g₁, hright g₂]
    map_one := by
      have hinj_to : ∀ x y : (semidirectGrp N Q φ).carrier, toHom.toFun x = toHom.toFun y → x = y := by
        intro x y hxy
        have hx := hleft x
        have hy := hleft y
        rw [hxy] at hx
        exact hx.symm.trans hy
      apply hinj_to
      rw [hright G.one, toHom.map_one]
  }
  refine ⟨φ, ⟨toHom, invHom, hleft, hright⟩, ?_, ?_⟩
  · intro n
    dsimp only [toHom, semidirectInl]
    rw [σ.map_one, G.mul_one]
  · intro x
    dsimp only [toHom, semidirectProj]
    have hι : p.toFun (ι.toFun x.1) = Q.one := (h_exact (ι.toFun x.1)).mpr ⟨x.1, rfl⟩
    rw [p.map_mul, hι, hσ x.2, Q.one_mul]

/-! ## Section 3: Part 2 — Algebraic Multisection-Index Obstruction & Twisted Counterexample -/

theorem multisection_index_obstruction
    (C : FibrationCat) (S B : C.Space) (f : C.Map S B)
    (I : FibrationIntersectionData C S B f) (d : Nat)
    (hdiv : HasMultisectionIndexDiv I d) : ¬ HasSection f := by
  rcases hdiv with ⟨hd, hall⟩
  rintro ⟨s, hs⟩
  have h1 : I.degF (I.sectionClass s hs) = 1 := I.section_degF s hs
  rcases hall (I.sectionClass s hs) with ⟨k, hk⟩
  rw [h1] at hk
  have habs : (1 : Int).natAbs = (Int.ofNat d * k).natAbs := congrArg Int.natAbs hk
  rw [Int.natAbs_mul] at habs
  have hd_abs : (Int.ofNat d).natAbs = d := rfl
  rw [hd_abs] at habs
  have h1_abs : (1 : Int).natAbs = 1 := rfl
  rw [h1_abs] at habs
  cases hkn : k.natAbs with
  | zero =>
    rw [hkn, Nat.mul_zero] at habs
    exact Nat.noConfusion habs
  | succ m =>
    rw [hkn] at habs
    have hmul : 2 ≤ d * (m + 1) := Nat.le_trans hd (Nat.le_mul_of_pos_right d (Nat.succ_pos m))
    omega

/-- Three-object fibration diagram `F ─j→ S ─f→ B` with no morphism `B → S`. -/
private inductive Obj3 : Type
  | F
  | S
  | B

private inductive Map3 : Obj3 → Obj3 → Type
  | id (X : Obj3) : Map3 X X
  | j : Map3 .F .S
  | f : Map3 .S .B
  | fj : Map3 .F .B

private def compMap3 : {X Y Z : Obj3} → Map3 Y Z → Map3 X Y → Map3 X Z
  | _, _, _, .id _, g => g
  | _, _, _, g, .id _ => g
  | _, _, _, .f, .j => .fj

private theorem id_compMap3 : ∀ {X Y : Obj3} (g : Map3 X Y), compMap3 (.id Y) g = g := by
  intro X Y g
  cases g <;> rfl

private theorem compMap3_id : ∀ {X Y : Obj3} (g : Map3 X Y), compMap3 g (.id X) = g := by
  intro X Y g
  cases g <;> rfl

private def trivHom (G H : Grp) : GrpHom G H where
  toFun := fun _ => H.one
  map_mul := fun _ _ => (H.one_mul H.one).symm
  map_one := rfl

private def twistedPi1Obj : Obj3 → Grp
  | .F => intGrp
  | .S => semidirectGrp intGrp intGrp signAction
  | .B => intGrp

private def twistedPi1Map : {X Y : Obj3} → Map3 X Y → GrpHom (twistedPi1Obj X) (twistedPi1Obj Y)
  | _, _, .id X => grpId (twistedPi1Obj X)
  | _, _, .j => semidirectInl intGrp intGrp signAction
  | _, _, .f => semidirectProj intGrp intGrp signAction
  | _, _, .fj => trivHom intGrp intGrp

private def twistedCat : FibrationCat where
  Space := Obj3
  Map := Map3
  idMap := Map3.id
  compMap := compMap3
  id_comp := id_compMap3
  comp_id := compMap3_id
  pi1Obj := twistedPi1Obj
  pi1Map := twistedPi1Map
  pi1_id := fun _ _ => rfl
  pi1_comp := fun {X Y Z} g h x => by
    cases g <;> cases h <;> rfl
  pi2Obj := fun _ => trivialGrp
  pi2Map := fun _ => trivHom trivialGrp trivialGrp
  pi2_id := fun _ x => by cases x; rfl
  pi2_comp := fun _ _ _ => rfl

private def twistedIntersectionData :
    FibrationIntersectionData twistedCat .S .B Map3.f where
  NS := Int
  degF := fun k => 2 * k
  sectionClass := fun s => nomatch s
  section_degF := fun s => nomatch s

theorem part2_twisted_witness :
    ∃ (C : FibrationCat) (F S B : C.Space) (j : C.Map F S) (f : C.Map S B)
      (I : FibrationIntersectionData C S B f),
      C.pi1Obj F = intGrp ∧
      C.pi1Obj B = intGrp ∧
      C.pi1Obj S = semidirectGrp intGrp intGrp signAction ∧
      IsNoMultipleFiberExact (C.pi1Map j) (C.pi1Map f) ∧
      IsShortExact (C.pi1Map j) (C.pi1Map f) ∧
      IsCompatibleSemidirect (C.pi1Map j) (C.pi1Map f) ∧
      HasMultisectionIndexDiv I 2 ∧
      ¬ HasSection f := by
  refine ⟨twistedCat, .F, .S, .B, .j, .f, twistedIntersectionData,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsNoMultipleFiberExact
    refine ⟨fun q => ⟨((0 : Int), q), rfl⟩, fun x => ⟨fun hx => ⟨x.1, ?_⟩, ?_⟩⟩
    · apply Prod.ext
      · rfl
      · exact hx.symm
    · rintro ⟨n, hn⟩
      rw [← hn]
      rfl
  · -- IsShortExact
    refine ⟨fun n₁ n₂ h => congrArg Prod.fst h, fun q => ⟨((0 : Int), q), rfl⟩,
      fun x => ⟨fun hx => ⟨x.1, ?_⟩, ?_⟩⟩
    · apply Prod.ext
      · rfl
      · exact hx.symm
    · rintro ⟨n, hn⟩
      rw [← hn]
      rfl
  · -- IsCompatibleSemidirect
    exact ⟨signAction, grpIsoRefl _, fun _ => rfl, fun _ => rfl⟩
  · -- HasMultisectionIndexDiv I 2
    exact ⟨Nat.le_refl 2, fun k => ⟨k, rfl⟩⟩
  · -- ¬ HasSection f
    exact multisection_index_obstruction twistedCat .S .B .f twistedIntersectionData 2
      ⟨Nat.le_refl 2, fun k => ⟨k, rfl⟩⟩

/-! ## Section 4: Part 3 — Topological `π₂` Obstruction (Hopf Surface `S³ × S¹ → S²` Model) -/

private def int2FstHom : GrpHom int2Grp intGrp where
  toFun := fun p => p.1
  map_mul := fun _ _ => rfl
  map_one := rfl

private def hopfPi1Obj : Obj3 → Grp
  | .F => int2Grp
  | .S => intGrp
  | .B => trivialGrp

private def hopfPi1Map : {X Y : Obj3} → Map3 X Y → GrpHom (hopfPi1Obj X) (hopfPi1Obj Y)
  | _, _, .id X => grpId (hopfPi1Obj X)
  | _, _, .j => int2FstHom
  | _, _, .f => trivHom intGrp trivialGrp
  | _, _, .fj => trivHom int2Grp trivialGrp

private def hopfPi2Obj : Obj3 → Grp
  | .F => trivialGrp
  | .S => trivialGrp
  | .B => intGrp

private def hopfPi2Map : {X Y : Obj3} → Map3 X Y → GrpHom (hopfPi2Obj X) (hopfPi2Obj Y)
  | _, _, .id X => grpId (hopfPi2Obj X)
  | _, _, .j => grpId trivialGrp
  | _, _, .f => trivHom trivialGrp intGrp
  | _, _, .fj => trivHom trivialGrp intGrp

private def hopfCat : FibrationCat where
  Space := Obj3
  Map := Map3
  idMap := Map3.id
  compMap := compMap3
  id_comp := id_compMap3
  comp_id := compMap3_id
  pi1Obj := hopfPi1Obj
  pi1Map := hopfPi1Map
  pi1_id := fun _ _ => rfl
  pi1_comp := fun {X Y Z} g h x => by
    cases g <;> cases h <;> rfl
  pi2Obj := hopfPi2Obj
  pi2Map := hopfPi2Map
  pi2_id := fun _ _ => rfl
  pi2_comp := fun {X Y Z} g h x => by
    cases g <;> cases h <;> rfl

private def trivialAction (Q N : Grp) : GrpAction Q N where
  act := fun _ n => n
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_map_mul := fun _ _ _ => rfl
  act_map_one := fun _ => rfl

private def semidirectTrivialIso (N : Grp) :
    GrpIso (semidirectGrp N trivialGrp (trivialAction trivialGrp N)) N where
  toHom := {
    toFun := fun x => x.1
    map_mul := fun _ _ => rfl
    map_one := rfl
  }
  invHom := {
    toFun := fun n => (n, ())
    map_mul := fun _ _ => rfl
    map_one := rfl
  }
  left_inv := fun x => by
    cases x with
    | mk n u => cases u; rfl
  right_inv := fun _ => rfl

theorem part3_hopf_witness :
    ∃ (C : FibrationCat) (F S B : C.Space) (j : C.Map F S) (f : C.Map S B),
      C.pi1Obj F = int2Grp ∧
      C.pi1Obj S = intGrp ∧
      C.pi1Obj B = trivialGrp ∧
      C.pi2Obj S = trivialGrp ∧
      C.pi2Obj B = intGrp ∧
      IsNoMultipleFiberExact (C.pi1Map j) (C.pi1Map f) ∧
      IsCompatibleSemidirect (grpId (C.pi1Obj S)) (C.pi1Map f) ∧
      ¬ HasGrpSection (C.pi2Map f) ∧
      ¬ HasSection f := by
  have hno_pi2 : ¬ HasGrpSection (hopfCat.pi2Map Map3.f) := by
    rintro ⟨σ, hσ⟩
    have h1 : (0 : Int) = (1 : Int) := hσ (1 : Int)
    exact (by decide : (0 : Int) ≠ (1 : Int)) h1
  refine ⟨hopfCat, .F, .S, .B, .j, .f, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hno_pi2, ?_⟩
  · -- IsNoMultipleFiberExact
    refine ⟨fun u => ⟨(0 : Int), by cases u; rfl⟩, fun g => ⟨fun _ => ⟨(g, (0 : Int)), rfl⟩, fun _ => rfl⟩⟩
  · -- IsCompatibleSemidirect (grpId intGrp) (hopfCat.pi1Map .f)
    exact ⟨trivialAction trivialGrp intGrp, semidirectTrivialIso intGrp,
      fun _ => rfl, fun x => by cases x.2; rfl⟩
  · -- ¬ HasSection f via π₂ obstruction
    intro hsec
    exact hno_pi2 (hasSection_imp_grpSections hopfCat .S .B .f hsec).2

/-! ## Section 5: Part 4 — Sharp Positive Converse for Aspherical Fibrations -/

theorem part4_aspherical_converse
    (C : FibrationCat) (S B : C.Space) (f : C.Map S B) (V : Grp) (ι : GrpHom V (C.pi1Obj S))
    (hasph : IsAsphericalTarget S B)
    (_hex : IsShortExact ι (C.pi1Map f))
    (hsemi : IsCompatibleSemidirect ι (C.pi1Map f)) :
    HasSection f := by
  rcases hasph with ⟨h_lift, h_faith⟩
  rcases semidirect_imp_grpSection ι (C.pi1Map f) hsemi with ⟨σ, hσ⟩
  rcases h_lift σ with ⟨s, hs⟩
  refine ⟨s, h_faith (C.compMap f s) (C.idMap B) (fun q => ?_)⟩
  rw [C.pi1_comp, hs q, hσ q, C.pi1_id]

end OMA.P_mo_263683

theorem OMA.solution : type_of% @OMA.S_mo_263683.main := by
  refine ⟨⟨OMA.P_mo_263683.hasSection_imp_grpSections, fun N G Q ι p hex =>
    ⟨OMA.P_mo_263683.grpSection_imp_semidirect ι p hex,
     OMA.P_mo_263683.semidirect_imp_grpSection ι p⟩⟩,
    ⟨OMA.P_mo_263683.multisection_index_obstruction, OMA.P_mo_263683.part2_twisted_witness⟩,
    OMA.P_mo_263683.part3_hopf_witness,
    OMA.P_mo_263683.part4_aspherical_converse⟩
