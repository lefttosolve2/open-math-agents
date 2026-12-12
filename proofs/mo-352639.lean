import OMAStatements.S_mo_352639
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_352639.Aux

open OMA.S_mo_352639

theorem cancel_right {G : Type} (g : Grp G) {a b c : G} (h : g.mul a c = g.mul b c) :
    a = b := by
  have := congrArg (fun x => g.mul x (g.inv c)) h
  simp only [g.mul_assoc, g.mul_inv, g.mul_one] at this
  exact this

theorem incl_inj {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    {a b : Bool} (h : ext.incl a = ext.incl b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.symm.trans ext.incl_false) ext.incl_true_ne
  · exact absurd (h.trans ext.incl_false) ext.incl_true_ne
  · rfl

theorem incl_cancel {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    {a b : Bool} {x : Gt} (h : gGt.mul (ext.incl a) x = gGt.mul (ext.incl b) x) : a = b :=
  incl_inj ext (cancel_right gGt h)

theorem decomp {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    (x y : Gt) (h : ext.proj x = ext.proj y) : ∃ z : Bool, x = gGt.mul (ext.incl z) y := by
  have hk : ext.proj (gGt.mul x (gGt.inv y)) = gG.one := by
    rw [ext.proj_mul, ext.proj_inv, h, gG.mul_inv]
  obtain ⟨z, hz⟩ := ext.ker_exact _ hk
  refine ⟨z, ?_⟩
  rw [← hz, gGt.mul_assoc, gGt.inv_mul, gGt.mul_one]

theorem incl_incl {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    (a b : Bool) (x : Gt) :
    gGt.mul (ext.incl a) (gGt.mul (ext.incl b) x) = gGt.mul (ext.incl (xor a b)) x := by
  rw [← gGt.mul_assoc, ext.incl_mul]

theorem four {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    (a b : Bool) (x y : Gt) :
    gGt.mul (gGt.mul (ext.incl a) x) (gGt.mul (ext.incl b) y) =
      gGt.mul (ext.incl (xor a b)) (gGt.mul x y) := by
  rw [gGt.mul_assoc, ← gGt.mul_assoc x, ← ext.incl_central, gGt.mul_assoc, incl_incl]

theorem incl_eq_one {G Gt : Type} {gG : Grp G} {gGt : Grp Gt} (ext : CentralZ2Ext G Gt gG gGt)
    {a : Bool} (h : ext.incl a = gGt.one) : a = false :=
  incl_inj ext (h.trans ext.incl_false.symm)

open Classical in
theorem part1 (G Gtilde : Type) (gG : Grp G) (gGt : Grp Gtilde)
    (ext : CentralZ2Ext G Gtilde gG gGt) (I : Type) (cov : CechCover I)
    (c : Cech1Cocycle gG cov) :
    ∃ w : I → I → I → Bool,
      IsW2Obstruction gG gGt ext c w ∧
      IsZ2Cocycle cov w ∧
      (Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w) := by
  set s : I → I → Gtilde := fun a b => ext.sec (c.g a b) with hs
  let w : I → I → I → Bool := fun i j k =>
    if h : ∃ z : Bool, gGt.mul (s i j) (s j k) = gGt.mul (ext.incl z) (s i k) then h.choose
    else false
  have hW : ∀ i j k, cov.ov3 i j k →
      gGt.mul (s i j) (s j k) = gGt.mul (ext.incl (w i j k)) (s i k) := by
    intro i j k hov
    have hex : ∃ z : Bool, gGt.mul (s i j) (s j k) = gGt.mul (ext.incl z) (s i k) := by
      apply decomp
      simp only [hs, ext.proj_mul, ext.proj_sec]
      exact c.cocycle i j k hov
    simp only [w, dif_pos hex]
    exact hex.choose_spec
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j k hov
    have := hW i j k hov
    show _ = gGt.mul (gGt.mul (s i j) (s j k)) (gGt.inv (s i k))
    rw [this, gGt.mul_assoc, gGt.mul_inv, gGt.mul_one]
  · intro i j k l h1 h2 h3 h4
    have e1 : gGt.mul (gGt.mul (s i j) (s j k)) (s k l) =
        gGt.mul (ext.incl (xor (w i j k) (w i k l))) (s i l) := by
      rw [hW i j k h4, gGt.mul_assoc, hW i k l h2, incl_incl]
    have e2 : gGt.mul (s i j) (gGt.mul (s j k) (s k l)) =
        gGt.mul (ext.incl (xor (w j k l) (w i j l))) (s i l) := by
      rw [hW j k l h1, ← gGt.mul_assoc, ← ext.incl_central, gGt.mul_assoc, hW i j l h3,
        incl_incl]
    rw [gGt.mul_assoc, e2] at e1
    have := incl_cancel ext e1
    revert this
    cases w i j k <;> cases w i k l <;> cases w j k l <;> cases w i j l <;> decide
  · constructor
    · rintro ⟨L⟩
      have hd : ∀ i j, ∃ z : Bool, L.gtilde i j = gGt.mul (ext.incl z) (s i j) := by
        intro i j
        apply decomp
        rw [L.proj_eq, hs, ext.proj_sec]
      choose b hb using hd
      refine ⟨b, ?_, ?_⟩
      · intro i
        have := hb i i
        rw [L.diag, hs] at this
        simp only [c.diag, ext.sec_one, gGt.mul_one] at this
        exact incl_eq_one ext this.symm
      · intro i j k hov
        have := L.cocycle i j k hov
        rw [hb, hb, hb, four, hW i j k hov, incl_incl] at this
        have := incl_cancel ext this
        revert this
        cases w i j k <;> cases b i j <;> cases b j k <;> cases b i k <;> decide
    · rintro ⟨b, hb0, hb⟩
      refine ⟨{ gtilde := fun i j => gGt.mul (ext.incl (b i j)) (s i j),
                proj_eq := ?_, diag := ?_, cocycle := ?_ }⟩
      · intro i j
        simp only [hs, ext.proj_mul, ext.proj_incl, ext.proj_sec, gG.one_mul]
      · intro i
        simp only [hs, hb0, ext.incl_false, gGt.one_mul, c.diag, ext.sec_one]
      · intro i j k hov
        show gGt.mul (gGt.mul (ext.incl (b i j)) (s i j)) (gGt.mul (ext.incl (b j k)) (s j k)) =
          gGt.mul (ext.incl (b i k)) (s i k)
        rw [four, hW i j k hov, incl_incl, hb i j k hov]
        congr 2
        cases b i j <;> cases b j k <;> cases b i k <;> decide

def liftOfPSB {SO Spin : Type} {gSO : Grp SO} {gSpin : Grp Spin}
    {extSO : CentralZ2Ext SO Spin gSO gSpin} {I : Type} {cov : CechCover I}
    {cSO : Cech1Cocycle gSO cov} (P : PrincipalSpinBundle gSO gSpin extSO cSO) :
    FlagDoubleCoverLift gSO gSpin extSO cSO where
  gtilde := P.trans
  proj_eq := P.proj_trans
  diag := P.diag
  cocycle := P.cocycle

def psbOfLift {SO Spin : Type} {gSO : Grp SO} {gSpin : Grp Spin}
    {extSO : CentralZ2Ext SO Spin gSO gSpin} {I : Type} {cov : CechCover I}
    {cSO : Cech1Cocycle gSO cov} (L : FlagDoubleCoverLift gSO gSpin extSO cSO) :
    PrincipalSpinBundle gSO gSpin extSO cSO where
  trans := L.gtilde
  proj_trans := L.proj_eq
  diag := L.diag
  cocycle := L.cocycle
  right_action_equivariant := fun _ _ _ _ => (gSpin.mul_assoc _ _ _).symm

theorem gauge {SO Spin : Type} {gSO : Grp SO} {gSpin : Grp Spin}
    (extSO : CentralZ2Ext SO Spin gSO gSpin) {I : Type} {cov : CechCover I}
    {cSO : Cech1Cocycle gSO cov} (L1 L2 : FlagDoubleCoverLift gSO gSpin extSO cSO) :
    ∃ z : Cech1Cocycle z2Grp cov,
      (∀ i j : I, L2.gtilde i j = gSpin.mul (extSO.incl (z.g i j)) (L1.gtilde i j)) ∧
      (LiftEquivalent gSO gSpin extSO L1 L2 ↔
        ∃ b : I → Bool, ∀ i j : I, z.g i j = xor (b i) (b j)) := by
  have hd : ∀ i j, ∃ z : Bool, L2.gtilde i j = gSpin.mul (extSO.incl z) (L1.gtilde i j) := by
    intro i j
    apply decomp
    rw [L1.proj_eq, L2.proj_eq]
  choose zz hz using hd
  refine ⟨{ g := zz, diag := ?_, cocycle := ?_ }, hz, ?_⟩
  · intro i
    have := hz i i
    rw [L1.diag, L2.diag, gSpin.mul_one] at this
    exact incl_eq_one extSO this.symm
  · intro i j k hov
    show xor (zz i j) (zz j k) = zz i k
    have := L2.cocycle i j k hov
    rw [hz, hz, hz, four, L1.cocycle i j k hov] at this
    exact incl_cancel extSO this
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, fun i j => ?_⟩
      have := (hz i j).symm.trans (hb i j)
      exact incl_cancel extSO this
    · rintro ⟨b, hb⟩
      refine ⟨b, fun i j => ?_⟩
      rw [hz i j]
      show gSpin.mul (extSO.incl (zz i j)) _ = _
      rw [show zz i j = _ from hb i j]

theorem tri {i j k : Fin 6} (h : rp2TriBool i j k = true) : rp2Cover.ov3 i j k := h

theorem xsl (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl

theorem nonspin_obs (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  rintro ⟨b, -, hb⟩
  have v1 : w 0 1 2 = false := by
    have := hw 0 1 2 (tri (by decide)); revert this; cases w 0 1 2 <;> decide
  have v2 : w 0 2 3 = false := by
    have := hw 0 2 3 (tri (by decide)); revert this; cases w 0 2 3 <;> decide
  have v3 : w 0 3 4 = true := by
    have := hw 0 3 4 (tri (by decide)); revert this; cases w 0 3 4 <;> decide
  have v4 : w 0 4 5 = false := by
    have := hw 0 4 5 (tri (by decide)); revert this; cases w 0 4 5 <;> decide
  have v5 : w 0 1 5 = false := by
    have := hw 0 1 5 (tri (by decide)); revert this; cases w 0 1 5 <;> decide
  have v6 : w 1 2 4 = false := by
    have := hw 1 2 4 (tri (by decide)); revert this; cases w 1 2 4 <;> decide
  have v7 : w 2 3 5 = false := by
    have := hw 2 3 5 (tri (by decide)); revert this; cases w 2 3 5 <;> decide
  have v8 : w 1 3 4 = false := by
    have := hw 1 3 4 (tri (by decide)); revert this; cases w 1 3 4 <;> decide
  have v9 : w 2 4 5 = false := by
    have := hw 2 4 5 (tri (by decide)); revert this; cases w 2 4 5 <;> decide
  have v10 : w 1 3 5 = false := by
    have := hw 1 3 5 (tri (by decide)); revert this; cases w 1 3 5 <;> decide
  have key : xor (w 0 1 2) (xor (w 0 2 3) (xor (w 0 3 4) (xor (w 0 4 5) (xor (w 0 1 5)
      (xor (w 1 2 4) (xor (w 2 3 5) (xor (w 1 3 4) (xor (w 2 4 5) (w 1 3 5))))))))) = false := by
    rw [hb 0 1 2 (tri (by decide)), hb 0 2 3 (tri (by decide)), hb 0 3 4 (tri (by decide)),
      hb 0 4 5 (tri (by decide)), hb 0 1 5 (tri (by decide)), hb 1 2 4 (tri (by decide)),
      hb 2 3 5 (tri (by decide)), hb 1 3 4 (tri (by decide)), hb 2 4 5 (tri (by decide)),
      hb 1 3 5 (tri (by decide))]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, xsl, Bool.xor_self,
      Bool.false_xor]
  rw [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] at key
  exact absurd key (by decide)

end OMA.S_mo_352639.Aux

open OMA.S_mo_352639 OMA.S_mo_352639.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO cGL
    refine ⟨fun i j => setup.gs_on_SO _, ?_, fun L => ⟨psbOfLift L⟩, fun L1 L2 => gauge _ L1 L2⟩
    intro P
    refine ⟨{ gtilde := fun i j => setup.inclSpin (P.trans i j)
              proj_eq := ?_
              diag := ?_
              cocycle := ?_ }⟩
    · intro i j
      rw [setup.incl_compat, P.proj_trans]
    · intro i
      rw [P.diag, setup.inclSpin_one]
    · intro i j k hov
      rw [← setup.inclSpin_mul, P.cocycle i j k hov]
  · intro GLP GLPt W gGL gGLt gW extGL rho h1 hm I cov cGL L
    refine ⟨{ g := fun i j => rho (L.gtilde i j), diag := ?_, cocycle := ?_ }, fun _ _ => rfl⟩
    · intro i
      rw [L.diag, h1]
    · intro i j k hov
      rw [← hm, L.cocycle i j k hov]
  · have hlift : Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle) :=
      ⟨{ gtilde := fun _ _ => 0, proj_eq := fun _ _ => rfl, diag := fun _ => rfl,
         cocycle := fun _ _ _ _ => rfl }⟩
    have hno : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
      obtain ⟨w, hw, -, hiff⟩ := part1 _ _ _ _ z4Ext _ _ witnessNonSpinCocycle
      rw [hiff]
      exact nonspin_obs w hw
    refine ⟨hlift, ⟨psbOfLift hlift.some⟩, nonspin_obs, hno, ?_⟩
    rintro ⟨P⟩
    exact hno ⟨liftOfPSB P⟩
