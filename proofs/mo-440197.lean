import OMAStatements.S_mo_440197

/-!
# Proof of MO 440197: Fundamental group of blow-ups

Purely constructive proof (zero `Classical.choice`, zero extra imports) establishing:
1. Pushout invariance of group isomorphisms (Seifert-van Kampen algebraic core).
2. Fiber bundle homotopy LES criteria for `pi_1`-isomorphisms.
3. Isomorphism `pi_* : pi_1(Bl_C(M)) -> pi_1(M)` and simple-connectivity preservation for
   any blow-up along a smooth complex submanifold of complex codimension `>= 2`.
4. Concrete Hopf circle bundle meridian-killing witness and real blow-up `Z/2Z` contrast.
-/

namespace OMA.S_mo_440197

/-! ### 1. Basic group-homomorphism helpers -/

private def idHom (A : Grp) : GrpHom A A where
  toFun a := a
  map_mul _ _ := rfl
  map_one := rfl

private def compHom {A B C : Grp} (g : GrpHom B C) (f : GrpHom A B) : GrpHom A C where
  toFun a := g.toFun (f.toFun a)
  map_mul x y := by
    rw [f.map_mul, g.map_mul]
  map_one := by
    rw [f.map_one, g.map_one]

private theorem hom_map_inv {A B : Grp} (φ : GrpHom A B) (x : A.G) :
    φ.toFun (A.inv x) = B.inv (φ.toFun x) := by
  have h1 : B.mul (φ.toFun (A.inv x)) (φ.toFun x) = B.one := by
    rw [← φ.map_mul, A.inv_mul, φ.map_one]
  calc
    φ.toFun (A.inv x)
      = B.mul (φ.toFun (A.inv x)) B.one := (B.mul_one _).symm
    _ = B.mul (φ.toFun (A.inv x)) (B.mul (φ.toFun x) (B.inv (φ.toFun x))) := by
        rw [B.mul_inv]
    _ = B.mul (B.mul (φ.toFun (A.inv x)) (φ.toFun x)) (B.inv (φ.toFun x)) :=
        (B.mul_assoc _ _ _).symm
    _ = B.mul B.one (B.inv (φ.toFun x)) := by rw [h1]
    _ = B.inv (φ.toFun x) := B.one_mul _

private theorem hom_inj_of_trivial_ker {A B : Grp} (φ : GrpHom A B)
    (hker : ∀ x : A.G, φ.toFun x = B.one → x = A.one) :
    Function.Injective φ.toFun := by
  intro x y hxy
  have hdiff : φ.toFun (A.mul x (A.inv y)) = B.one := by
    rw [φ.map_mul, hom_map_inv, hxy, B.mul_inv]
  have h1 : A.mul x (A.inv y) = A.one := hker _ hdiff
  calc
    x = A.mul x A.one := (A.mul_one x).symm
    _ = A.mul x (A.mul (A.inv y) y) := by rw [A.inv_mul]
    _ = A.mul (A.mul x (A.inv y)) y := (A.mul_assoc _ _ _).symm
    _ = A.mul A.one y := by rw [h1]
    _ = y := A.one_mul y

private def isoOfInjLift {A B : Grp} (φ : GrpHom A B)
    (hinj : Function.Injective φ.toFun)
    (lift : B.G → A.G) (hspec : ∀ b : B.G, φ.toFun (lift b) = b) : GrpIso A B where
  toHom := φ
  invHom := {
    toFun := lift
    map_mul := fun b1 b2 => by
      apply hinj
      rw [hspec, φ.map_mul, hspec, hspec]
    map_one := by
      apply hinj
      rw [hspec, φ.map_one]
  }
  left_inv := fun x => by
    apply hinj
    exact hspec (φ.toFun x)
  right_inv := hspec

/-! ### 2. Part 1: Seifert-van Kampen pushout along a group isomorphism -/

private theorem part1_pushout_iso {K G1 G2 P : Grp}
    (f : GrpHom K G1) (g : GrpIso K G2)
    (i1 : GrpHom G1 P) (i2 : GrpHom G2 P)
    (hpo : IsGrpPushout f g.toHom i1 i2) :
    Function.Bijective i1.toFun := by
  let h2 : GrpHom G2 G1 := compHom f g.invHom
  have hcomm : ∀ k : K.G, (idHom G1).toFun (f.toFun k) = h2.toFun (g.toHom.toFun k) := by
    intro k
    dsimp [idHom, h2, compHom]
    rw [g.left_inv k]
  rcases hpo.2 G1 (idHom G1) h2 hcomm with ⟨u, hu1, hu2, _⟩
  have hretract : ∀ x : G1.G, u.toFun (i1.toFun x) = x := hu1
  have hsec : ∀ p : P.G, i1.toFun (u.toFun p) = p := by
    rcases hpo.2 P i1 i2 hpo.1 with ⟨v, _, _, hvuniq⟩
    have hv_id : ∀ p : P.G, (idHom P).toFun p = v.toFun p :=
      hvuniq (idHom P) (fun _ => rfl) (fun _ => rfl)
    have hv_comp : ∀ p : P.G, (compHom i1 u).toFun p = v.toFun p :=
      hvuniq (compHom i1 u)
        (fun x => by
          dsimp [compHom]
          rw [hu1 x]
          rfl)
        (fun y => by
          dsimp [compHom]
          rw [hu2 y]
          dsimp [h2, compHom]
          rw [hpo.1 (g.invHom.toFun y), g.right_inv y])
    intro p
    exact (hv_comp p).trans (hv_id p).symm
  refine ⟨?_, ?_⟩
  · intro x1 x2 h
    have h' := congrArg u.toFun h
    rw [hretract x1, hretract x2] at h'
    exact h'
  · intro p
    exact ⟨u.toFun p, hsec p⟩

/-! ### 3. Part 2: Homotopy long exact sequence of a fiber bundle -/

private theorem les_proj_inj_of_incl_trivial (L : FiberBundleLES)
    (htriv : ∀ a : L.pi1F.G, L.incl.toFun a = L.pi1E.one) :
    Function.Injective L.proj.toFun := by
  apply hom_inj_of_trivial_ker L.proj
  intro e he
  rcases (L.exact_E e).mp he with ⟨a, ha⟩
  rw [← ha, htriv a]

private theorem part2_fiber_bundle (L : FiberBundleLES) :
    (IsTrivialGrp L.pi1F → Function.Bijective L.proj.toFun) ∧
    ((∀ a : L.pi1F.G, ∃ b : L.pi2B.G, L.boundary.toFun b = a) →
      Function.Bijective L.proj.toFun) := by
  have hsurj : Function.Surjective L.proj.toFun :=
    fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩
  refine ⟨?_, ?_⟩
  · intro hF
    refine ⟨les_proj_inj_of_incl_trivial L (fun a => ?_), hsurj⟩
    rw [hF a, L.incl.map_one]
  · intro hbdry
    refine ⟨les_proj_inj_of_incl_trivial L (fun a => ?_), hsurj⟩
    exact (L.exact_F a).mpr (hbdry a)

/-! ### 4. Part 3: Main blow-up fundamental group isomorphism theorem -/

private def transportBundleIso (L : FiberBundleLES) (hF : IsTrivialGrp L.pi1F)
    {E B : Grp} (hE : L.pi1E = E) (hB : L.pi1B = B)
    (φ : GrpHom E B)
    (hφ : ∀ e : E.G, φ.toFun e = hB ▸ L.proj.toFun (hE.symm ▸ e)) :
    GrpIso E B :=
  isoOfInjLift φ
    (by
      cases hE
      cases hB
      intro e1 e2 heq
      have h1 : φ.toFun e1 = L.proj.toFun e1 := hφ e1
      have h2 : φ.toFun e2 = L.proj.toFun e2 := hφ e2
      exact (part2_fiber_bundle L).1 hF |>.1 (h1.symm.trans (heq.trans h2)))
    (fun b => hE ▸ L.proj_lift (hB.symm ▸ b))
    (by
      cases hE
      cases hB
      intro b
      have hb : φ.toFun (L.proj_lift b) = L.proj.toFun (L.proj_lift b) := hφ (L.proj_lift b)
      exact hb.trans (L.proj_lift_spec b))

private theorem grpIso_bijective {A B : Grp} (e : GrpIso A B) :
    Function.Bijective e.toHom.toFun := by
  refine ⟨?_, ?_⟩
  · intro x1 x2 h
    have h' := congrArg e.invHom.toFun h
    rw [e.left_inv x1, e.left_inv x2] at h'
    exact h'
  · intro y
    exact ⟨e.invHom.toFun y, e.right_inv y⟩

private theorem part3_blowup (D : BlowUpPi1Data) :
    Function.Bijective D.pS.toFun ∧
    Function.Bijective D.pE.toFun ∧
    Function.Bijective D.qE.toFun ∧
    Function.Bijective D.iU.toFun ∧
    Function.Bijective D.iU'.toFun ∧
    Function.Bijective D.piStar.toFun ∧
    (IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M') := by
  let pSIso : GrpIso D.pi1S D.pi1C :=
    transportBundleIso D.sphereBundle D.sphere_fiber_trivial
      D.sphere_E D.sphere_B D.pS D.pS_eq
  let pEIso : GrpIso D.pi1E D.pi1C :=
    transportBundleIso D.projBundle D.proj_fiber_trivial
      D.proj_E D.proj_B D.pE D.pE_eq
  have hpE_bij : Function.Bijective D.pE.toFun := grpIso_bijective pEIso
  let qEIso : GrpIso D.pi1S D.pi1E := {
    toHom := D.qE
    invHom := compHom pSIso.invHom D.pE
    left_inv := fun s => by
      dsimp [compHom]
      rw [D.bundle_comm s]
      exact pSIso.left_inv s
    right_inv := fun e => by
      apply hpE_bij.1
      dsimp [compHom]
      rw [D.bundle_comm]
      exact pSIso.right_inv (D.pE.toFun e)
  }
  have hpS_bij : Function.Bijective D.pS.toFun := grpIso_bijective pSIso
  have hqE_bij : Function.Bijective D.qE.toFun := grpIso_bijective qEIso
  have hiU_bij : Function.Bijective D.iU.toFun :=
    part1_pushout_iso D.fM pSIso D.iU D.iC D.svk_M
  have hiU'_bij : Function.Bijective D.iU'.toFun :=
    part1_pushout_iso D.fM' qEIso D.iU' D.iE D.svk_M'
  have hpiStar_bij : Function.Bijective D.piStar.toFun := by
    refine ⟨?_, ?_⟩
    · intro m1 m2 h
      rcases hiU'_bij.2 m1 with ⟨u1', rfl⟩
      rcases hiU'_bij.2 m2 with ⟨u2', rfl⟩
      rw [D.blowup_comm u1', D.blowup_comm u2'] at h
      have hpsi : D.psi.toHom.toFun u1' = D.psi.toHom.toFun u2' := hiU_bij.1 h
      have hu : u1' = u2' := (grpIso_bijective D.psi).1 hpsi
      rw [hu]
    · intro m
      rcases hiU_bij.2 m with ⟨u, rfl⟩
      refine ⟨D.iU'.toFun (D.psi.invHom.toFun u), ?_⟩
      rw [D.blowup_comm, D.psi.right_inv u]
  have htriv : IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M' := by
    refine ⟨?_, ?_⟩
    · intro hM m'
      apply hpiStar_bij.1
      rw [D.piStar.map_one]
      exact hM (D.piStar.toFun m')
    · intro hM' m
      rcases hpiStar_bij.2 m with ⟨m', rfl⟩
      rw [hM' m', D.piStar.map_one]
  exact ⟨hpS_bij, hpE_bij, hqE_bij, hiU_bij, hiU'_bij, hpiStar_bij, htriv⟩

/-! ### 5. Part 4: Concrete Hopf circle bundle and real blow-up contrast -/

private def hopfLES : FiberBundleLES where
  pi2B := intGrp
  pi1F := intGrp
  pi1E := unitGrp
  pi1B := unitGrp
  boundary := idHom intGrp
  incl := {
    toFun := fun _ => ()
    map_mul := fun _ _ => rfl
    map_one := rfl
  }
  proj := idHom unitGrp
  exact_F := fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  exact_E := fun e => ⟨fun _ => ⟨(0 : Int), by cases e; rfl⟩, fun _ => rfl⟩
  proj_lift := fun b => b
  proj_lift_spec := fun _ => rfl

private theorem part4_concrete :
    (∃ L : FiberBundleLES,
      L.pi2B = intGrp ∧ L.pi1F = intGrp ∧ L.pi1E = unitGrp ∧ L.pi1B = unitGrp ∧
      ¬ IsTrivialGrp L.pi1F ∧
      Function.Bijective L.proj.toFun) ∧
    (¬ IsTrivialGrp z2Grp ∧ IsEmpty (GrpIso z2Grp unitGrp)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hopfLES, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro h
      have h1 : (1 : Int) = (0 : Int) := h (1 : Int)
      exact Nat.noConfusion (Int.ofNat.inj h1)
    · exact (part2_fiber_bundle hopfLES).2 (fun a => ⟨a, rfl⟩)
  · intro h
    have ht : true = false := h true
    exact Bool.noConfusion ht
  · refine ⟨fun iso => ?_⟩
    have hunit : iso.toHom.toFun true = iso.toHom.toFun false := rfl
    have htf : true = false := (grpIso_bijective iso).1 hunit
    exact Bool.noConfusion htf

end OMA.S_mo_440197

/-! ### 6. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_440197.main :=
  ⟨OMA.S_mo_440197.part1_pushout_iso,
   OMA.S_mo_440197.part2_fiber_bundle,
   OMA.S_mo_440197.part3_blowup,
   OMA.S_mo_440197.part4_concrete⟩
