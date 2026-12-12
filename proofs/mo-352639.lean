import OMAStatements.S_mo_352639

/- Crux:
  ∀ b : Fin 6 → Fin 6 → Bool,
    xor (xor (b 1 2) (xor (b 0 2) (b 0 1))) (
    xor (xor (b 2 3) (xor (b 0 3) (b 0 2))) (
    xor (xor (b 3 4) (xor (b 0 4) (b 0 3))) (
    xor (xor (b 4 5) (xor (b 0 5) (b 0 4))) (
    xor (xor (b 1 5) (xor (b 0 5) (b 0 1))) (
    xor (xor (b 2 4) (xor (b 1 4) (b 1 2))) (
    xor (xor (b 3 5) (xor (b 2 5) (b 2 3))) (
    xor (xor (b 3 4) (xor (b 1 4) (b 1 3))) (
    xor (xor (b 4 5) (xor (b 2 5) (b 2 4))) (xor (b 3 5) (xor (b 1 5) (b 1 3))))))))))) = false.
  Each of the fifteen edges occurs twice in the ten face coboundaries.
-/

open OMA.S_mo_352639

private def edgeBoundary (b : Fin 6 → Fin 6 → Bool) (i j k : Fin 6) : Bool :=
  xor (b j k) (xor (b i k) (b i j))

private def faceParity (w : Fin 6 → Fin 6 → Fin 6 → Bool) : Bool :=
  xor (w 0 1 2) (
  xor (w 0 2 3) (
  xor (w 0 3 4) (
  xor (w 0 4 5) (
  xor (w 0 1 5) (
  xor (w 1 2 4) (
  xor (w 2 3 5) (
  xor (w 1 3 4) (
  xor (w 2 4 5) (w 1 3 5)))))))))

private theorem faceParity_boundary (b : Fin 6 → Fin 6 → Bool) :
    faceParity (edgeBoundary b) = false := by
  letI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  letI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  unfold faceParity edgeBoundary
  calc
    _ = xor (xor (b 0 1) (b 0 1)) (
        xor (xor (b 0 2) (b 0 2)) (
        xor (xor (b 0 3) (b 0 3)) (
        xor (xor (b 0 4) (b 0 4)) (
        xor (xor (b 0 5) (b 0 5)) (
        xor (xor (b 1 2) (b 1 2)) (
        xor (xor (b 1 3) (b 1 3)) (
        xor (xor (b 1 4) (b 1 4)) (
        xor (xor (b 1 5) (b 1 5)) (
        xor (xor (b 2 3) (b 2 3)) (
        xor (xor (b 2 4) (b 2 4)) (
        xor (xor (b 2 5) (b 2 5)) (
        xor (xor (b 3 4) (b 3 4)) (
        xor (xor (b 3 5) (b 3 5)) (xor (b 4 5) (b 4 5))))))))))))))) := by
          ac_rfl
    _ = false := by simp

private theorem incl_injective {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) : Function.Injective ext.incl := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (ext.incl_true_ne (h.symm.trans ext.incl_false)).elim
  · exact (ext.incl_true_ne (h.trans ext.incl_false)).elim
  · rfl

private theorem rp2_obstruction_not_coboundary (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  have hface (i j k : Fin 6) (v : Bool) (hov : rp2Cover.ov3 i j k)
      (hv : z4Ext.incl v =
        z4Grp.mul (z4Grp.mul (z4Ext.sec (witnessNonSpinCocycle.g i j))
          (z4Ext.sec (witnessNonSpinCocycle.g j k)))
          (z4Grp.inv (z4Ext.sec (witnessNonSpinCocycle.g i k)))) : w i j k = v :=
    incl_injective z4Ext ((hw i j k hov).trans hv.symm)
  have hodd : faceParity w = true := by
    rw [faceParity, hface 0 1 2 false rfl rfl, hface 0 2 3 false rfl rfl,
      hface 0 3 4 true rfl rfl, hface 0 4 5 false rfl rfl, hface 0 1 5 false rfl rfl,
      hface 1 2 4 false rfl rfl, hface 2 3 5 false rfl rfl, hface 1 3 4 false rfl rfl,
      hface 2 4 5 false rfl rfl, hface 1 3 5 false rfl rfl] <;> rfl
  rintro ⟨b, -, hb⟩
  have hparity : faceParity w = faceParity (edgeBoundary b) := by
    rw [faceParity, faceParity, hb 0 1 2 rfl, hb 0 2 3 rfl, hb 0 3 4 rfl,
      hb 0 4 5 rfl, hb 0 1 5 rfl, hb 1 2 4 rfl, hb 2 3 5 rfl, hb 1 3 4 rfl,
      hb 2 4 5 rfl, hb 1 3 5 rfl] <;> rfl
  exact Bool.false_ne_true ((faceParity_boundary b).symm.trans (hparity.symm.trans hodd))

private theorem mul_right_injective {G : Type} (g : Grp G) (c : G) :
    Function.Injective (fun a => g.mul a c) := by
  intro a b h
  have h' := congrArg (fun x => g.mul x (g.inv c)) h
  simpa only [g.mul_assoc, g.mul_inv, g.mul_one] using h'

private theorem fiber_factor {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {x y : Gt} (h : ext.proj y = ext.proj x) :
    ∃ b : Bool, y = gGt.mul (ext.incl b) x := by
  have hker : ext.proj (gGt.mul y (gGt.inv x)) = gG.one := by
    rw [ext.proj_mul, ext.proj_inv, h, gG.mul_inv]
  obtain ⟨b, hb⟩ := ext.ker_exact _ hker
  refine ⟨b, ?_⟩
  have h' := congrArg (fun u => gGt.mul u x) hb
  simpa only [gGt.mul_assoc, gGt.inv_mul, gGt.mul_one] using h'

private theorem factor_unique {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {a b : Bool} {x : Gt}
    (h : gGt.mul (ext.incl a) x = gGt.mul (ext.incl b) x) : a = b :=
  incl_injective ext (mul_right_injective gGt x h)

private theorem mul_factors {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) (a b : Bool) (x y : Gt) :
    gGt.mul (gGt.mul (ext.incl a) x) (gGt.mul (ext.incl b) y) =
      gGt.mul (ext.incl (xor a b)) (gGt.mul x y) := by
  rw [gGt.mul_assoc, ← gGt.mul_assoc x, ← ext.incl_central b x,
    gGt.mul_assoc (ext.incl b), ← gGt.mul_assoc (ext.incl a), ext.incl_mul]

private theorem twist_cocycle {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {x y z x' y' z' : Gt} {a b c d : Bool}
    (h : gGt.mul x y = gGt.mul (ext.incl d) z)
    (hx : x' = gGt.mul (ext.incl a) x) (hy : y' = gGt.mul (ext.incl b) y)
    (hz : z' = gGt.mul (ext.incl c) z) :
    gGt.mul x' y' = z' ↔ xor (xor a b) d = c := by
  rw [hx, hy, hz, mul_factors, h, ← gGt.mul_assoc, ext.incl_mul]
  exact ⟨factor_unique ext, fun heq => by rw [heq]⟩

private theorem xor_eq_coboundary {a b c d : Bool} :
    xor (xor a b) d = c ↔ d = xor b (xor c a) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_four_eq_false {a b c d : Bool} (h : xor d c = xor a b) :
    xor (xor a c) (xor b d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem factor_at_one {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {a : Bool}
    (h : gGt.one = gGt.mul (ext.incl a) gGt.one) : a = false := by
  rw [gGt.mul_one] at h
  exact incl_injective ext (h.symm.trans ext.incl_false.symm)

private theorem section_obstruction {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {I : Type} {cov : CechCover I}
    (c : Cech1Cocycle gG cov) :
    ∃ w : I → I → I → Bool,
      IsW2Obstruction gG gGt ext c w ∧ IsZ2Cocycle cov w ∧
        (Nonempty (FlagDoubleCoverLift gG gGt ext c) ↔ IsZ2Coboundary cov w) := by
  classical
  let s (i j : I) := ext.sec (c.g i j)
  have hsdiag (i : I) : s i i = gGt.one := by
    change ext.sec (c.g i i) = gGt.one
    rw [c.diag, ext.sec_one]
  have hfactor (i j k : I) (hov : cov.ov3 i j k) :
      ∃ u : Bool, gGt.mul (s i j) (s j k) = gGt.mul (ext.incl u) (s i k) := by
    apply fiber_factor ext
    dsimp only [s]
    rw [ext.proj_mul, ext.proj_sec, ext.proj_sec, ext.proj_sec, c.cocycle i j k hov]
  let w (i j k : I) := if hov : cov.ov3 i j k then Classical.choose (hfactor i j k hov) else false
  have hw (i j k : I) (hov : cov.ov3 i j k) :
      gGt.mul (s i j) (s j k) = gGt.mul (ext.incl (w i j k)) (s i k) := by
    simpa only [w, dif_pos hov] using Classical.choose_spec (hfactor i j k hov)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j k hov
    change ext.incl (w i j k) = gGt.mul (gGt.mul (s i j) (s j k)) (gGt.inv (s i k))
    rw [hw i j k hov, gGt.mul_assoc, gGt.mul_inv, gGt.mul_one]
  · intro i j k l hjkl hikl hijl hijk
    have h :
        gGt.mul (ext.incl (xor (w i j k) (w i k l))) (s i l) =
          gGt.mul (ext.incl (xor (w j k l) (w i j l))) (s i l) := by
      calc
        _ = gGt.mul (gGt.mul (s i j) (s j k)) (s k l) := by
          rw [hw i j k hijk, gGt.mul_assoc, hw i k l hikl, ← gGt.mul_assoc, ext.incl_mul]
        _ = gGt.mul (s i j) (gGt.mul (s j k) (s k l)) := gGt.mul_assoc _ _ _
        _ = _ := by
          rw [hw j k l hjkl, ← gGt.mul_assoc, ← ext.incl_central (w j k l) (s i j),
            gGt.mul_assoc, hw i j l hijl, ← gGt.mul_assoc, ext.incl_mul]
    exact xor_four_eq_false (factor_unique ext h)
  · constructor
    · rintro ⟨L⟩
      have h (i j : I) : ∃ a : Bool, L.gtilde i j = gGt.mul (ext.incl a) (s i j) :=
        fiber_factor ext ((L.proj_eq i j).trans (ext.proj_sec (c.g i j)).symm)
      let b (i j : I) := Classical.choose (h i j)
      have hb (i j : I) : L.gtilde i j = gGt.mul (ext.incl (b i j)) (s i j) :=
        Classical.choose_spec (h i j)
      refine ⟨b, ?_, ?_⟩
      · intro i
        apply factor_at_one ext
        simpa only [L.diag, hsdiag] using hb i i
      · intro i j k hov
        exact xor_eq_coboundary.mp
          ((twist_cocycle ext (hw i j k hov) (hb i j) (hb j k) (hb i k)).mp
            (L.cocycle i j k hov))
    · rintro ⟨b, hbdiag, hb⟩
      let t (i j : I) := gGt.mul (ext.incl (b i j)) (s i j)
      refine ⟨{ gtilde := t, proj_eq := ?_, diag := ?_, cocycle := ?_ }⟩
      · intro i j
        dsimp only [t, s]
        rw [ext.proj_mul, ext.proj_incl, gG.one_mul, ext.proj_sec]
      · intro i
        dsimp only [t]
        rw [hbdiag i, ext.incl_false, gGt.one_mul, hsdiag]
      · intro i j k hov
        exact (twist_cocycle ext (a := b i j) (b := b j k) (c := b i k)
          (hw i j k hov) rfl rfl rfl).mpr (xor_eq_coboundary.mpr (hb i j k hov))

private def spin_of_lift {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    {ext : CentralZ2Ext G Gt gG gGt} {I : Type} {cov : CechCover I}
    {c : Cech1Cocycle gG cov} (L : FlagDoubleCoverLift gG gGt ext c) :
    PrincipalSpinBundle gG gGt ext c where
  trans := L.gtilde
  proj_trans := L.proj_eq
  diag := L.diag
  cocycle := L.cocycle
  right_action_equivariant i j x h := (gGt.mul_assoc (L.gtilde i j) x h).symm

private theorem lift_difference {G Gt : Type} {gG : Grp G} {gGt : Grp Gt}
    (ext : CentralZ2Ext G Gt gG gGt) {I : Type} {cov : CechCover I}
    {c : Cech1Cocycle gG cov} (L1 L2 : FlagDoubleCoverLift gG gGt ext c) :
    ∃ z : Cech1Cocycle z2Grp cov,
      (∀ i j : I, L2.gtilde i j = gGt.mul (ext.incl (z.g i j)) (L1.gtilde i j)) ∧
      (LiftEquivalent gG gGt ext L1 L2 ↔
        ∃ f : I → Bool, ∀ i j : I, z.g i j = xor (f i) (f j)) := by
  have h (i j : I) : ∃ a : Bool, L2.gtilde i j = gGt.mul (ext.incl a) (L1.gtilde i j) :=
    fiber_factor ext ((L2.proj_eq i j).trans (L1.proj_eq i j).symm)
  let b (i j : I) := Classical.choose (h i j)
  have hb (i j : I) : L2.gtilde i j = gGt.mul (ext.incl (b i j)) (L1.gtilde i j) :=
    Classical.choose_spec (h i j)
  let z : Cech1Cocycle z2Grp cov := {
    g := b
    diag := by
      intro i
      apply factor_at_one ext
      simpa only [L1.diag, L2.diag] using hb i i
    cocycle := by
      intro i j k hov
      have hbase : gGt.mul (L1.gtilde i j) (L1.gtilde j k) =
          gGt.mul (ext.incl false) (L1.gtilde i k) := by
        rw [ext.incl_false, gGt.one_mul, L1.cocycle i j k hov]
      have hxor := (twist_cocycle ext hbase (hb i j) (hb j k) (hb i k)).mp (L2.cocycle i j k hov)
      simpa only [z2Grp, Bool.xor_false] using hxor
  }
  refine ⟨z, hb, ?_⟩
  change LiftEquivalent gG gGt ext L1 L2 ↔ ∃ f : I → Bool, ∀ i j : I, b i j = xor (f i) (f j)
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i j => factor_unique ext ((hb i j).symm.trans (hf i j))⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun i j => by
      rw [← hf i j]
      exact hb i j⟩

theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G Gt gG gGt ext I cov c
    exact section_obstruction ext c
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO
    dsimp only
    refine ⟨fun i j => setup.gs_on_SO (cSO.g i j), ?_, fun L => ⟨spin_of_lift L⟩,
      lift_difference setup.extSO⟩
    intro S
    refine ⟨{
      gtilde := fun i j => setup.inclSpin (S.trans i j)
      proj_eq := ?_
      diag := ?_
      cocycle := ?_
    }⟩
    · intro i j
      change setup.extGL.proj (setup.inclSpin (S.trans i j)) = setup.inclSO (cSO.g i j)
      rw [setup.incl_compat, S.proj_trans]
    · intro i
      rw [S.diag, setup.inclSpin_one]
    · intro i j k hov
      rw [← setup.inclSpin_mul, S.cocycle i j k hov]
  · intro GLP GLPt W gGL gGLt gW extGL rho hrho_one hrho_mul I cov cGL L
    refine ⟨{
      g := fun i j => rho (L.gtilde i j)
      diag := ?_
      cocycle := ?_
    }, fun _ _ => rfl⟩
    · intro i
      rw [L.diag, hrho_one]
    · intro i j k hov
      rw [← hrho_mul, L.cocycle i j k hov]
  · let L : FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessSpinCocycle := {
      gtilde := fun _ _ => z4Grp.one
      proj_eq := fun _ _ => rfl
      diag := fun _ => rfl
      cocycle := fun _ _ _ _ => rfl
    }
    have hnoLift : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) := by
      obtain ⟨w, hw, -, hiff⟩ := section_obstruction z4Ext witnessNonSpinCocycle
      exact fun h => rp2_obstruction_not_coboundary w hw (hiff.mp h)
    refine ⟨⟨L⟩, ⟨spin_of_lift L⟩, rp2_obstruction_not_coboundary, hnoLift, ?_⟩
    rintro ⟨S⟩
    exact hnoLift ⟨{
      gtilde := S.trans
      proj_eq := S.proj_trans
      diag := S.diag
      cocycle := S.cocycle
    }⟩
