import OMAStatements.S_mo_352639

/-!
# Proof of MathOverflow 352639: Spin structure using flag manifolds instead of a Riemannian metric
-/

namespace OMA.P_mo_352639

open OMA.S_mo_352639
open Classical

private theorem grp_mul_right_cancel {G : Type} (gG : Grp G) (a b c : G)
    (h : gG.mul a c = gG.mul b c) : a = b := by
  have h1 := congrArg (fun x => gG.mul x (gG.inv c)) h
  rw [gG.mul_assoc, gG.mul_assoc, gG.mul_inv, gG.mul_one, gG.mul_one] at h1
  exact h1

private theorem incl_inj {G Gtilde : Type} {gG : Grp G} {gGt : Grp Gtilde}
    (ext : CentralZ2Ext G Gtilde gG gGt) {a b : Bool} (h : ext.incl a = ext.incl b) : a = b := by
  cases a <;> cases b
  · rfl
  · rw [ext.incl_false] at h
    exact absurd h.symm ext.incl_true_ne
  · rw [ext.incl_false] at h
    exact absurd h ext.incl_true_ne
  · rfl

private theorem w2_term_in_ker {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) {i j k : I} (h : cov.ov3 i j k) :
    ext.proj (gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k)))
      (gGt.inv (ext.sec (c.g i k)))) = gG.one := by
  rw [ext.proj_mul, ext.proj_mul, ext.proj_inv, ext.proj_sec, ext.proj_sec, ext.proj_sec]
  rw [c.cocycle i j k h, gG.mul_inv]

private noncomputable def w2Of {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) (i j k : I) : Bool :=
  if h : cov.ov3 i j k then
    Classical.choose (ext.ker_exact _ (w2_term_in_ker gG gGt ext c h))
  else false

private theorem w2Of_is_obstruction {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) : IsW2Obstruction gG gGt ext c (w2Of gG gGt ext c) := by
  intro i j k h
  dsimp [w2Of]
  rw [dif_pos h]
  exact (Classical.choose_spec (ext.ker_exact _ (w2_term_in_ker gG gGt ext c h))).symm

private theorem w2_sec_mul {G Gtilde : Type} {gG : Grp G} {gGt : Grp Gtilde}
    {ext : CentralZ2Ext G Gtilde gG gGt} {I : Type} {cov : CechCover I}
    {c : Cech1Cocycle gG cov} {w : I → I → I → Bool}
    (hw : IsW2Obstruction gG gGt ext c w) {i j k : I} (h : cov.ov3 i j k) :
    gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k)) =
      gGt.mul (ext.incl (w i j k)) (ext.sec (c.g i k)) := by
  have h0 := congrArg (fun x => gGt.mul x (ext.sec (c.g i k))) (hw i j k h)
  rw [gGt.mul_assoc, gGt.inv_mul, gGt.mul_one] at h0
  exact h0.symm

private theorem w2_is_cocycle {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) {w : I → I → I → Bool}
    (hw : IsW2Obstruction gG gGt ext c w) : IsZ2Cocycle cov w := by
  intro i j k l hjkl hikl hijl hijk
  have hLHS : gGt.mul (gGt.mul (ext.sec (c.g i j)) (ext.sec (c.g j k))) (ext.sec (c.g k l)) =
      gGt.mul (ext.incl (xor (w i j k) (w i k l))) (ext.sec (c.g i l)) := by
    rw [w2_sec_mul hw hijk, gGt.mul_assoc, w2_sec_mul hw hikl, ← gGt.mul_assoc, ext.incl_mul]
  have hRHS : gGt.mul (ext.sec (c.g i j)) (gGt.mul (ext.sec (c.g j k)) (ext.sec (c.g k l))) =
      gGt.mul (ext.incl (xor (w j k l) (w i j l))) (ext.sec (c.g i l)) := by
    rw [w2_sec_mul hw hjkl, ← gGt.mul_assoc, ← ext.incl_central, gGt.mul_assoc,
        w2_sec_mul hw hijl, ← gGt.mul_assoc, ext.incl_mul]
  have heq : gGt.mul (ext.incl (xor (w i j k) (w i k l))) (ext.sec (c.g i l)) =
      gGt.mul (ext.incl (xor (w j k l) (w i j l))) (ext.sec (c.g i l)) := by
    rw [← hLHS, ← hRHS, gGt.mul_assoc]
  have hinc := grp_mul_right_cancel gGt _ _ _ heq
  have hbool := incl_inj ext hinc
  cases hw1 : w j k l <;> cases hw2 : w i k l <;> cases hw3 : w i j l <;> cases hw4 : w i j k <;>
    simp_all

private theorem lift_iff_coboundary {G Gtilde : Type} (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) {w : I → I → I → Bool}
    (hw : IsW2Obstruction gG gGt ext c w) :
    Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w := by
  constructor
  · rintro ⟨L⟩
    have hker : ∀ i j : I, ext.proj (gGt.mul (L.gtilde i j) (gGt.inv (ext.sec (c.g i j)))) = gG.one := by
      intro i j
      rw [ext.proj_mul, ext.proj_inv, L.proj_eq, ext.proj_sec, gG.mul_inv]
    let b : I → I → Bool := fun i j => Classical.choose (ext.ker_exact _ (hker i j))
    have hb_eq : ∀ i j : I, L.gtilde i j = gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j)) := by
      intro i j
      have hs := Classical.choose_spec (ext.ker_exact _ (hker i j))
      have h0 := congrArg (fun x => gGt.mul x (ext.sec (c.g i j))) hs
      rw [gGt.mul_assoc, gGt.inv_mul, gGt.mul_one] at h0
      exact h0
    refine ⟨b, ?_, ?_⟩
    · intro i
      have h0 := hb_eq i i
      rw [L.diag i, c.diag i, ext.sec_one, gGt.mul_one, ← ext.incl_false] at h0
      exact (incl_inj ext h0).symm
    · intro i j k hov
      have hcoc := L.cocycle i j k hov
      rw [hb_eq i j, hb_eq j k, hb_eq i k] at hcoc
      have hL : gGt.mul (gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j)))
          (gGt.mul (ext.incl (b j k)) (ext.sec (c.g j k))) =
          gGt.mul (ext.incl (xor (xor (b i j) (b j k)) (w i j k))) (ext.sec (c.g i k)) := by
        rw [gGt.mul_assoc, ← gGt.mul_assoc (ext.sec (c.g i j)) (ext.incl (b j k)) (ext.sec (c.g j k))]
        rw [← ext.incl_central (b j k) (ext.sec (c.g i j))]
        rw [gGt.mul_assoc (ext.incl (b j k)) (ext.sec (c.g i j)) (ext.sec (c.g j k))]
        rw [← gGt.mul_assoc, ext.incl_mul, w2_sec_mul hw hov, ← gGt.mul_assoc, ext.incl_mul]
      rw [hL] at hcoc
      have hbool := incl_inj ext (grp_mul_right_cancel gGt _ _ _ hcoc)
      cases h1 : b j k <;> cases h2 : b i k <;> cases h3 : b i j <;> cases h4 : w i j k <;>
        simp_all
  · rintro ⟨b, hb_diag, hb_cob⟩
    refine ⟨{
      gtilde := fun i j => gGt.mul (ext.incl (b i j)) (ext.sec (c.g i j))
      proj_eq := fun i j => by rw [ext.proj_mul, ext.proj_incl, ext.proj_sec, gG.one_mul]
      diag := fun i => by rw [hb_diag i, ext.incl_false, c.diag i, ext.sec_one, gGt.one_mul]
      cocycle := fun i j k hov => by
        rw [gGt.mul_assoc, ← gGt.mul_assoc (ext.sec (c.g i j)) (ext.incl (b j k)) (ext.sec (c.g j k))]
        rw [← ext.incl_central (b j k) (ext.sec (c.g i j))]
        rw [gGt.mul_assoc (ext.incl (b j k)) (ext.sec (c.g i j)) (ext.sec (c.g j k))]
        rw [← gGt.mul_assoc, ext.incl_mul, w2_sec_mul hw hov, ← gGt.mul_assoc, ext.incl_mul]
        have hxor : xor (xor (b i j) (b j k)) (w i j k) = b i k := by
          rw [hb_cob i j k hov]
          cases b i j <;> cases b j k <;> cases b i k <;> rfl
        rw [hxor]
    }⟩

private theorem part1 :
    ∀ (G Gtilde : Type) (gG : Grp G) (gGt : Grp Gtilde)
        (ext : CentralZ2Ext G Gtilde gG gGt) (I : Type) (cov : CechCover I)
        (c : Cech1Cocycle gG cov),
      ∃ w : I → I → I → Bool,
        IsW2Obstruction gG gGt ext c w ∧
        IsZ2Cocycle cov w ∧
        (Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w) := by
  intro G Gtilde gG gGt ext I cov c
  refine ⟨w2Of gG gGt ext c, w2Of_is_obstruction gG gGt ext c, ?_, ?_⟩
  · exact w2_is_cocycle gG gGt ext c (w2Of_is_obstruction gG gGt ext c)
  · exact lift_iff_coboundary gG gGt ext c (w2Of_is_obstruction gG gGt ext c)

private theorem part2 :
    ∀ (GLP GLPt SO Spin BPlus : Type)
        (gGL : Grp GLP) (gGLt : Grp GLPt) (gSO : Grp SO) (gSpin : Grp Spin) (gB : Grp BPlus)
        (setup : MetricFreeFlagSetup GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB)
        (I : Type) (cov : CechCover I) (cSO : Cech1Cocycle gSO cov),
      let cGL : Cech1Cocycle gGL cov := {
        g := fun i j => setup.inclSO (cSO.g i j)
        diag := fun i => by rw [cSO.diag i, setup.inclSO_one]
        cocycle := fun i j k hov => by rw [← setup.inclSO_mul, cSO.cocycle i j k hov]
      }
      (∀ i j : I, setup.gsSO (cGL.g i j) = cSO.g i j) ∧
      (PrincipalSpinBundle gSO gSpin setup.extSO cSO →
        Nonempty (FlagDoubleCoverLift gGL gGLt setup.extGL cGL)) ∧
      (FlagDoubleCoverLift gSO gSpin setup.extSO cSO →
        Nonempty (PrincipalSpinBundle gSO gSpin setup.extSO cSO)) ∧
      (∀ (L1 L2 : FlagDoubleCoverLift gSO gSpin setup.extSO cSO),
        ∃ z : Cech1Cocycle z2Grp cov,
          (∀ i j : I, L2.gtilde i j = gSpin.mul (setup.extSO.incl (z.g i j)) (L1.gtilde i j)) ∧
          (LiftEquivalent gSO gSpin setup.extSO L1 L2 ↔
            ∃ b : I → Bool, ∀ i j : I, z.g i j = xor (b i) (b j))) := by
  intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact setup.gs_on_SO (cSO.g i j)
  · intro P
    refine ⟨{
      gtilde := fun i j => setup.inclSpin (P.trans i j)
      proj_eq := fun i j => by rw [setup.incl_compat, P.proj_trans]
      diag := fun i => by rw [P.diag, setup.inclSpin_one]
      cocycle := fun i j k hov => by rw [← setup.inclSpin_mul, P.cocycle i j k hov]
    }⟩
  · intro L
    refine ⟨{
      trans := L.gtilde
      proj_trans := L.proj_eq
      diag := L.diag
      cocycle := L.cocycle
      right_action_equivariant := fun _ _ x h => (gSpin.mul_assoc _ x h).symm
    }⟩
  · intro L1 L2
    have hker : ∀ i j : I,
        setup.extSO.proj (gSpin.mul (L2.gtilde i j) (gSpin.inv (L1.gtilde i j))) = gSO.one := by
      intro i j
      rw [setup.extSO.proj_mul, setup.extSO.proj_inv, L2.proj_eq, L1.proj_eq, gSO.mul_inv]
    let zfun : I → I → Bool := fun i j => Classical.choose (setup.extSO.ker_exact _ (hker i j))
    have hz_eq : ∀ i j : I,
        L2.gtilde i j = gSpin.mul (setup.extSO.incl (zfun i j)) (L1.gtilde i j) := by
      intro i j
      have hs := Classical.choose_spec (setup.extSO.ker_exact _ (hker i j))
      have h0 := congrArg (fun x => gSpin.mul x (L1.gtilde i j)) hs
      rw [gSpin.mul_assoc, gSpin.inv_mul, gSpin.mul_one] at h0
      exact h0
    let z : Cech1Cocycle z2Grp cov := {
      g := zfun
      diag := fun i => by
        have h0 := hz_eq i i
        rw [L2.diag i, L1.diag i, gSpin.mul_one, ← setup.extSO.incl_false] at h0
        exact (incl_inj setup.extSO h0).symm
      cocycle := fun i j k hov => by
        have hcoc := L2.cocycle i j k hov
        rw [hz_eq i j, hz_eq j k, hz_eq i k] at hcoc
        rw [gSpin.mul_assoc, ← gSpin.mul_assoc (L1.gtilde i j) (setup.extSO.incl (zfun j k)) (L1.gtilde j k)] at hcoc
        rw [← setup.extSO.incl_central (zfun j k) (L1.gtilde i j)] at hcoc
        rw [gSpin.mul_assoc (setup.extSO.incl (zfun j k)) (L1.gtilde i j) (L1.gtilde j k)] at hcoc
        rw [← gSpin.mul_assoc, setup.extSO.incl_mul, L1.cocycle i j k hov] at hcoc
        exact incl_inj setup.extSO (grp_mul_right_cancel gSpin _ _ _ hcoc)
    }
    refine ⟨z, hz_eq, ?_⟩
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, fun i j => ?_⟩
      have h1 := (hb i j).symm.trans (hz_eq i j)
      exact (incl_inj setup.extSO (grp_mul_right_cancel gSpin _ _ _ h1)).symm
    · rintro ⟨b, hb⟩
      refine ⟨b, fun i j => ?_⟩
      rw [← hb i j]
      exact hz_eq i j

private theorem part3 :
    ∀ (GLP GLPt W : Type) (gGL : Grp GLP) (gGLt : Grp GLPt) (gW : Grp W)
        (extGL : CentralZ2Ext GLP GLPt gGL gGLt)
        (rho : GLPt → W),
        rho gGLt.one = gW.one →
        (∀ a b : GLPt, rho (gGLt.mul a b) = gW.mul (rho a) (rho b)) →
        ∀ (I : Type) (cov : CechCover I) (cGL : Cech1Cocycle gGL cov)
        (L : FlagDoubleCoverLift gGL gGLt extGL cGL),
      ∃ cW : Cech1Cocycle gW cov, ∀ i j : I, cW.g i j = rho (L.gtilde i j) := by
  intro GLP GLPt W gGL gGLt gW extGL rho hrho_one hrho_mul I cov cGL L
  refine ⟨{
    g := fun i j => rho (L.gtilde i j)
    diag := fun i => by rw [L.diag i, hrho_one]
    cocycle := fun i j k hov => by rw [← hrho_mul, L.cocycle i j k hov]
  }, fun _ _ => rfl⟩

private def xorAll10 (f : Fin 6 → Fin 6 → Fin 6 → Bool) : Bool :=
  xor (f 0 1 2) (xor (f 0 2 3) (xor (f 0 3 4) (xor (f 0 4 5) (xor (f 0 1 5)
    (xor (f 1 2 4) (xor (f 2 3 5) (xor (f 1 3 4) (xor (f 2 4 5) (f 1 3 5)))))))))

private theorem rp2_w_unique (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    xorAll10 w = true := by
  have h012 : w 0 1 2 = false := by
    have h := hw 0 1 2 rfl
    cases hval : w 0 1 2
    · rfl
    · rw [hval] at h; revert h; decide
  have h023 : w 0 2 3 = false := by
    have h := hw 0 2 3 rfl
    cases hval : w 0 2 3
    · rfl
    · rw [hval] at h; revert h; decide
  have h034 : w 0 3 4 = true := by
    have h := hw 0 3 4 rfl
    cases hval : w 0 3 4
    · rw [hval] at h; revert h; decide
    · rfl
  have h045 : w 0 4 5 = false := by
    have h := hw 0 4 5 rfl
    cases hval : w 0 4 5
    · rfl
    · rw [hval] at h; revert h; decide
  have h015 : w 0 1 5 = false := by
    have h := hw 0 1 5 rfl
    cases hval : w 0 1 5
    · rfl
    · rw [hval] at h; revert h; decide
  have h124 : w 1 2 4 = false := by
    have h := hw 1 2 4 rfl
    cases hval : w 1 2 4
    · rfl
    · rw [hval] at h; revert h; decide
  have h235 : w 2 3 5 = false := by
    have h := hw 2 3 5 rfl
    cases hval : w 2 3 5
    · rfl
    · rw [hval] at h; revert h; decide
  have h134 : w 1 3 4 = false := by
    have h := hw 1 3 4 rfl
    cases hval : w 1 3 4
    · rfl
    · rw [hval] at h; revert h; decide
  have h245 : w 2 4 5 = false := by
    have h := hw 2 4 5 rfl
    cases hval : w 2 4 5
    · rfl
    · rw [hval] at h; revert h; decide
  have h135 : w 1 3 5 = false := by
    have h := hw 1 3 5 rfl
    cases hval : w 1 3 5
    · rfl
    · rw [hval] at h; revert h; decide
  dsimp [xorAll10]
  rw [h012, h023, h034, h045, h015, h124, h235, h134, h245, h135]
  rfl

private theorem coboundary_xorAll10 (b : Fin 6 → Fin 6 → Bool) :
    xorAll10 (fun i j k => xor (b j k) (xor (b i k) (b i j))) = false := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  let p (u v : Fin 6) : Bool := xor (b u v) (b u v)
  have hp : ∀ u v : Fin 6, p u v = false := fun u v => Bool.xor_self (b u v)
  have h_ac : xorAll10 (fun i j k => xor (b j k) (xor (b i k) (b i j))) =
      xor (p 0 1) (xor (p 0 2) (xor (p 0 3) (xor (p 0 4) (xor (p 0 5)
      (xor (p 1 2) (xor (p 1 3) (xor (p 1 4) (xor (p 1 5)
      (xor (p 2 3) (xor (p 2 4) (xor (p 2 5)
      (xor (p 3 4) (xor (p 3 5) (p 4 5)))))))))))))) := by
    dsimp [xorAll10, p]
    ac_rfl
  rw [h_ac]
  simp only [hp, Bool.xor_false]

private theorem part4 :
    Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle) ∧
    Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessSpinCocycle) ∧
    (∀ w : Fin 6 → Fin 6 → Fin 6 → Bool,
      IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w → ¬ IsZ2Coboundary rp2Cover w) ∧
    ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) ∧
    ¬ Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
  have h_spin_lift : Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle) :=
    ⟨{
      gtilde := fun _ _ => 0
      proj_eq := fun _ _ => rfl
      diag := fun _ => rfl
      cocycle := fun _ _ _ _ => rfl
    }⟩
  have h_spin_bundle : Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessSpinCocycle) :=
    ⟨{
      trans := fun _ _ => 0
      proj_trans := fun _ _ => rfl
      diag := fun _ => rfl
      cocycle := fun _ _ _ _ => rfl
      right_action_equivariant := fun _ _ x h => (z4Grp.mul_assoc _ x h).symm
    }⟩
  have h_non_cob : ∀ w : Fin 6 → Fin 6 → Fin 6 → Bool,
      IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w → ¬ IsZ2Coboundary rp2Cover w := by
    intro w hw ⟨b, _, hcob⟩
    have hw_true := rp2_w_unique w hw
    have h_eq : xorAll10 w = xorAll10 (fun i j k => xor (b j k) (xor (b i k) (b i j))) := by
      dsimp [xorAll10]
      rw [hcob 0 1 2 rfl, hcob 0 2 3 rfl, hcob 0 3 4 rfl, hcob 0 4 5 rfl, hcob 0 1 5 rfl,
          hcob 1 2 4 rfl, hcob 2 3 5 rfl, hcob 1 3 4 rfl, hcob 2 4 5 rfl, hcob 1 3 5 rfl]
    rw [hw_true, coboundary_xorAll10] at h_eq
    cases h_eq
  have h_non_lift : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
    intro hL
    obtain ⟨w, hw, _, hiff⟩ := part1 Bool (Fin 4) z2Grp z4Grp z4Ext (Fin 6) rp2Cover witnessNonSpinCocycle
    exact h_non_cob w hw (hiff.mp hL)
  have h_non_bundle : ¬ Nonempty (PrincipalSpinBundle z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
    intro ⟨P⟩
    apply h_non_lift
    exact ⟨{
      gtilde := P.trans
      proj_eq := P.proj_trans
      diag := P.diag
      cocycle := P.cocycle
    }⟩
  exact ⟨h_spin_lift, h_spin_bundle, h_non_cob, h_non_lift, h_non_bundle⟩

end OMA.P_mo_352639

theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  exact ⟨OMA.P_mo_352639.part1, OMA.P_mo_352639.part2, OMA.P_mo_352639.part3, OMA.P_mo_352639.part4⟩
