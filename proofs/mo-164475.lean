import OMAStatements.S_mo_164475

-- Crux (using the definitions in OMA.S_mo_164475):
-- ∀ (W Ω A : Type) (gW : GrpData W) (gΩ : GrpData Ω)
--   (α : Ω → W → W) (hα : AutAct gW gΩ α)
--   (act : (W × Ω) → A → A) (a0 : A → Prop),
--   let gExt := semidirectGrp gW gΩ α hα
--   GrpAct gExt act →
--   AlcoveParabolic act gW gΩ a0 →
--   ∀ (S : A → Prop) (w0 : W), (∀ x, S x → a0 x) →
--     let wS := translateSet gExt act (w0, gΩ.one) S
--     ∀ ω : Ω, (∃ x : W × Ω, PointFix act wS x ∧ x.2 = ω) ↔
--       PointFix act S (gW.one, ω)

open OMA.S_mo_164475

private theorem grp_mul_left_cancel {G : Type} (gG : GrpData G) (a : G)
    {b c : G} (h : gG.mul a b = gG.mul a c) : b = c := by
  have he := congrArg (gG.mul (gG.inv a)) h
  change gG.mul (gG.inv a) (gG.mul a b) = gG.mul (gG.inv a) (gG.mul a c) at he
  simpa only [← gG.mul_assoc, gG.inv_mul, gG.one_mul] using he

private theorem grp_inv_one {G : Type} (gG : GrpData G) :
    gG.inv gG.one = gG.one := by
  simpa only [gG.mul_one] using gG.inv_mul gG.one

private theorem grp_inv_mul_rev {G : Type} (gG : GrpData G) (a b : G) :
    gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  apply grp_mul_left_cancel gG (gG.mul a b)
  rw [gG.mul_inv, gG.mul_assoc, ← gG.mul_assoc b, gG.mul_inv, gG.one_mul,
    gG.mul_inv]

private theorem hom_one {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω}
    {κ : G → Ω} (hκ : GrpHom gG gΩ κ) : κ gG.one = gΩ.one := by
  apply grp_mul_left_cancel gΩ (κ gG.one)
  rw [← hκ.map_mul, gG.one_mul, gΩ.mul_one]

private theorem hom_ker_coset {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω}
    {κ : G → Ω} (hκ : GrpHom gG gΩ κ) (a b : G) :
    HomKer gΩ κ (gG.mul (gG.inv a) b) ↔ κ a = κ b := by
  have hprod : gΩ.mul (κ a) (κ (gG.mul (gG.inv a) b)) = κ b := by
    rw [← hκ.map_mul, ← gG.mul_assoc, gG.mul_inv, gG.one_mul]
  change κ (gG.mul (gG.inv a) b) = gΩ.one ↔ κ a = κ b
  constructor
  · intro h
    rwa [h, gΩ.mul_one] at hprod
  · intro h
    apply grp_mul_left_cancel gΩ (κ a)
    rw [hprod, gΩ.mul_one, h]

private theorem subgroup_ker {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω}
    {κ : G → Ω} (hκ : GrpHom gG gΩ κ) : Subgrp gG (HomKer gΩ κ) where
  one_mem := hom_one hκ
  mul_mem := by
    intro a b ha hb
    change κ a = gΩ.one at ha
    change κ b = gΩ.one at hb
    change κ (gG.mul a b) = gΩ.one
    rw [hκ.map_mul, ha, hb, gΩ.one_mul]
  inv_mem := by
    intro a ha
    have he := (hom_ker_coset hκ a gG.one).2 (ha.trans (hom_one hκ).symm)
    simpa only [gG.mul_one] using he

private theorem act_inv_left {G A : Type} {gG : GrpData G} {act : G → A → A}
    (ha : GrpAct gG act) (g : G) (x : A) :
    act (gG.inv g) (act g x) = x := by
  rw [← ha.act_mul, gG.inv_mul, ha.act_one]

private theorem subgroup_fix {G B : Type} {gG : GrpData G} {act : G → B → B}
    (ha : GrpAct gG act) (S : B → Prop) : Subgrp gG (PointFix act S) where
  one_mem := fun x _ => ha.act_one x
  mul_mem := by
    intro a b ha' hb x hx
    rw [ha.act_mul, hb x hx, ha' x hx]
  inv_mem := by
    intro a ha' x hx
    calc
      act (gG.inv a) x = act (gG.inv a) (act a x) := congrArg _ (ha' x hx).symm
      _ = x := act_inv_left ha a x

private theorem subgroup_inter {G : Type} {gG : GrpData G} {H K : G → Prop}
    (hH : Subgrp gG H) (hK : Subgrp gG K) : Subgrp gG (fun a => H a ∧ K a) where
  one_mem := ⟨hH.one_mem, hK.one_mem⟩
  mul_mem ha hb := ⟨hH.mul_mem ha.1 hb.1, hK.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨hH.inv_mem ha.1, hK.inv_mem ha.2⟩

private theorem subgroup_coset {G Ω : Type} {gG : GrpData G} {gΩ : GrpData Ω}
    {κ : G → Ω} {H : G → Prop} (hκ : GrpHom gG gΩ κ) (hH : Subgrp gG H)
    {a b : G} (ha : H a) (hb : H b) :
    SameCoset gG (fun g => H g ∧ HomKer gΩ κ g) a b ↔ κ a = κ b := by
  exact ⟨fun h => (hom_ker_coset hκ a b).1 h.2,
    fun h => ⟨hH.mul_mem (hH.inv_mem ha) hb, (hom_ker_coset hκ a b).2 h⟩⟩

private theorem act_inv_right {G A : Type} {gG : GrpData G} {act : G → A → A}
    (ha : GrpAct gG act) (g : G) (x : A) :
    act g (act (gG.inv g) x) = x := by
  rw [← ha.act_mul, gG.mul_inv, ha.act_one]

private theorem fix_translate {G A : Type} {gG : GrpData G} {act : G → A → A}
    (ha : GrpAct gG act) (a g : G) (S : A → Prop) :
    PointFix act (translateSet gG act a S) g ↔
      PointFix act S (gG.mul (gG.inv a) (gG.mul g a)) := by
  constructor
  · intro hg x hx
    have hmem : translateSet gG act a S (act a x) := by
      change S (act (gG.inv a) (act a x))
      rwa [act_inv_left ha]
    rw [ha.act_mul, ha.act_mul, hg _ hmem, act_inv_left ha]
  · intro hg y hy
    change S (act (gG.inv a) y) at hy
    have he := congrArg (act a) (hg (act (gG.inv a) y) hy)
    change act a (act (gG.mul (gG.inv a) (gG.mul g a)) (act (gG.inv a) y)) =
      act a (act (gG.inv a) y) at he
    simpa only [ha.act_mul, act_inv_left ha, act_inv_right ha] using he

private theorem fix_parts {W Ω A : Type} {gW : GrpData W} {gΩ : GrpData Ω}
    {α : Ω → W → W} {hα : AutAct gW gΩ α} {act : (W × Ω) → A → A}
    {a0 S : A → Prop} (ha : GrpAct (semidirectGrp gW gΩ α hα) act)
    (hp : AlcoveParabolic act gW gΩ a0) (hS : ∀ x, S x → a0 x)
    (w : W) (ω : Ω) :
    PointFix act S (w, ω) ↔
      PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
  have hprod : (semidirectGrp gW gΩ α hα).mul (w, gΩ.one) (gW.one, ω) =
      (w, ω) := by
    change (gW.mul w (α gΩ.one gW.one), gΩ.mul gΩ.one ω) = (w, ω)
    rw [hα.act_one, gW.mul_one, gΩ.one_mul]
  have hfactor (x : A) : act (w, ω) x =
      act (w, gΩ.one) (act (gW.one, ω) x) := by
    rw [← ha.act_mul, hprod]
  constructor
  · intro h
    let T : A → Prop := fun y => ∃ x, S x ∧ act (gW.one, ω) x = y
    have hT : ∀ y, T y → a0 y := by
      rintro y ⟨x, hx, rfl⟩
      exact hp.1 ω x (hS x hx)
    have hwT : ∀ y, T y → a0 (act (w, gΩ.one) y) := by
      rintro y ⟨x, hx, rfl⟩
      rw [← hfactor, h x hx]
      exact hS x hx
    have hω : PointFix act S (gW.one, ω) := by
      intro x hx
      calc
        act (gW.one, ω) x = act (w, gΩ.one) (act (gW.one, ω) x) :=
          (hp.2 w T hT hwT _ ⟨x, hx, rfl⟩).symm
        _ = x := (hfactor x).symm.trans (h x hx)
    refine ⟨?_, hω⟩
    intro x hx
    calc
      act (w, gΩ.one) x = act (w, gΩ.one) (act (gW.one, ω) x) :=
        congrArg (act (w, gΩ.one)) (hω x hx).symm
      _ = x := (hfactor x).symm.trans (h x hx)
  · rintro ⟨hw, hω⟩ x hx
    rw [hfactor, hω x hx, hw x hx]

private theorem cyc_shift_precomp (n : Nat) (hn : 0 < n)
    (k : Fin n) (t : Fin n → Int) (i : Fin n) :
    cycShift n hn k t i = t (cycVertAct n hn ((cycGrp n hn).inv k) i) := by
  apply congrArg t
  apply Fin.ext
  change (i.val + (n - k.val % n)) % n = (i.val + (n - k.val % n) % n) % n
  rw [Nat.add_mod_mod]

private theorem cyc_vert_action (n : Nat) (hn : 0 < n) :
    GrpAct (cycGrp n hn) (cycVertAct n hn) where
  act_one i := by
    apply Fin.ext
    change (i.val + 0) % n = i.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  act_mul a b i := by
    apply Fin.ext
    change (i.val + (a.val + b.val) % n) % n = ((i.val + b.val) % n + a.val) % n
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc i.val b.val a.val,
      Nat.add_comm b.val a.val]

private theorem cyc_spike (n : Nat) (hn : 0 < n) {a b : Int} (hab : a ≠ b) (k : Fin n)
    (h : cycShift n hn k (fun i => if i.val = 0 then a else b) =
      (fun i => if i.val = 0 then a else b)) : k = ⟨0, hn⟩ := by
  let i0 : Fin n := ⟨0, hn⟩
  have hzero : cycVertAct n hn k i0 = k := by
    apply Fin.ext
    change (0 + k.val) % n = k.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
  have he := congrFun h (cycVertAct n hn k i0)
  rw [cyc_shift_precomp, act_inv_left (cyc_vert_action n hn), hzero] at he
  change a = (if k.val = 0 then a else b) at he
  apply Fin.ext
  change k.val = 0
  by_cases hk : k.val = 0
  · exact hk
  · exact False.elim (hab (by simpa only [if_neg hk] using he))

theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Ω B gG gΩ κ act G' N S hκ ha hG' hsurj kerG' GS GS0
    have hker := subgroup_ker hκ
    have hfix := subgroup_fix ha S
    have hcosG' (a b) (ha : G' a) (hb : G' b) :
        SameCoset gG kerG' a b ↔ κ a = κ b := subgroup_coset hκ hG' ha hb
    have hcosGS (a b) (ha : GS a) (hb : GS b) :
        SameCoset gG GS0 a b ↔ κ a = κ b := subgroup_coset hκ hfix ha hb
    refine ⟨subgroup_inter hG' hker, hfix, subgroup_inter hfix hker, hcosG', hcosGS,
      ?_, ?_, ?_⟩
    · intro g _
      obtain ⟨g', hg', he⟩ := hsurj (κ g)
      exact ⟨g', hg', he, fun h' hh' he' => (hcosG' g' h' hg' hh').2 (he.trans he'.symm)⟩
    · intro a b a' b' ha hb ha' hb' hea heb
      rw [hcosGS a b ha hb, hcosG' a' b' ha' hb', hκ.map_mul, hκ.map_mul, hea, heb]
      exact ⟨Iff.rfl, rfl⟩
    · intro hN ω
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨n, p, hn, hnf, hp, rfl⟩ := hN g hg
        have hpk : κ p = gΩ.one := hp.2
        exact ⟨n, hn, hnf, by rw [hκ.map_mul, hpk, gΩ.mul_one]⟩
      · rintro ⟨n, _, hn, he⟩
        exact ⟨n, hn, he⟩
  · intro W Ω A gW gΩ α hα act a0 gExt ha hp
    have hproj : GrpHom gExt gΩ (Prod.snd : W × Ω → Ω) := ⟨fun _ _ => rfl⟩
    constructor
    · intro S hS
      have hparts := fix_parts ha hp hS
      refine ⟨hparts, ?_, ?_⟩
      · intro x y hx hy
        exact subgroup_coset hproj (subgroup_fix ha S) hx hy
      · intro ω
        constructor
        · rintro ⟨⟨w, ω'⟩, hx, rfl⟩
          exact ((hparts w ω').1 hx).2
        · intro hω
          exact ⟨(gW.one, ω), (hparts gW.one ω).2 ⟨fun x _ => ha.act_one x, hω⟩, rfl⟩
    · intro S w0 hS wS ω
      let a : W × Ω := (w0, gΩ.one)
      have hforward (x : W × Ω) : (gExt.mul (gExt.inv a) (gExt.mul x a)).2 = x.2 := by
        change gΩ.mul (gΩ.inv gΩ.one) (gΩ.mul x.2 gΩ.one) = x.2
        rw [grp_inv_one, gΩ.one_mul, gΩ.mul_one]
      have hbackward (x : W × Ω) : (gExt.mul a (gExt.mul x (gExt.inv a))).2 = x.2 := by
        change gΩ.mul gΩ.one (gΩ.mul x.2 (gΩ.inv gΩ.one)) = x.2
        rw [grp_inv_one, gΩ.one_mul, gΩ.mul_one]
      constructor
      · rintro ⟨⟨w, ω'⟩, hx, rfl⟩
        have hfix := (fix_translate ha a (w, ω') S).1 hx
        have hzproj := hforward (w, ω')
        generalize gExt.mul (gExt.inv a) (gExt.mul (w, ω') a) = z at hfix hzproj
        have hpure := ((fix_parts ha hp hS z.1 z.2).1 hfix).2
        simpa only [hzproj] using hpure
      · intro h
        let x : W × Ω := (gW.one, ω)
        refine ⟨gExt.mul a (gExt.mul x (gExt.inv a)), ?_, hbackward x⟩
        apply (fix_translate ha a _ S).2
        rwa [gExt.mul_assoc a (gExt.mul x (gExt.inv a)) a, gExt.mul_assoc x,
          gExt.inv_mul, gExt.mul_one, ← gExt.mul_assoc, gExt.inv_mul, gExt.one_mul]
  · intro n hn
    have hv := cyc_vert_action n hn
    refine ⟨?_, hv, ?_, fun _ => rfl, cyc_spike n hn (by decide), ?_⟩
    · constructor
      · intro t
        funext i
        simp only [cyc_shift_precomp, grp_inv_one, hv.act_one]
      · intro a b t
        funext i
        simp only [cyc_shift_precomp, grp_inv_mul_rev, hv.act_mul]
    · intro t k ht i
      have he := congrFun ht (cycVertAct n hn k i)
      rw [cyc_shift_precomp, act_inv_left hv] at he
      change 0 < t i ↔ 0 < t (cycVertAct n hn k i)
      rw [he]
    · intro _ tInt
      have hpos (i : Fin n) : 0 < tInt i := by
        change 0 < (if i.val = 0 then (2 : Int) else 1)
        split <;> omega
      exact ⟨fun k i => ⟨fun _ => hpos (cycVertAct n hn k i), fun _ => hpos i⟩,
        cyc_spike n hn (by decide)⟩
  · have hidentity (t : Int) : PointFix pgl2Act (pgl2Singleton t) (0, true) := by
      intro x _
      simp [pgl2Act]
    have hreflect (t : Int) : PointFix pgl2Act (pgl2Singleton t) (t, false) := by
      intro x hx
      change x = t at hx
      simp [pgl2Act, hx]
      omega
    refine ⟨?_, ?_, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, by decide, ?_⟩
    · constructor
      rintro ⟨a, sa⟩ ⟨b, sb⟩
      cases sa <;> by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
        simp [pgl2WeylGrp, boolGrp, pgl2Kappa, ha, hb] <;> omega
    · constructor
      · intro t
        simp [pgl2WeylGrp, pgl2Act]
      · rintro ⟨a, sa⟩ ⟨b, sb⟩ t
        cases sa <;> cases sb <;> simp [pgl2WeylGrp, pgl2Act] <;> omega
    · rintro ⟨a, s⟩ hw
      have hx := hw 0 rfl
      have ha : a = 0 := by
        cases s <;> simp [pgl2Act] at hx <;> omega
      simp [pgl2Kappa, ha]
    · intro b
      cases b
      · exact ⟨(0, true), hidentity 1, by decide⟩
      · exact ⟨(1, false), hreflect 1, by decide⟩
    · intro b
      cases b
      · exact ⟨(0, true), hidentity 3, by decide⟩
      · exact ⟨(3, false), hreflect 3, by decide⟩
    · rintro ⟨a, s⟩ hw
      have h0 := hw 0 (Or.inl rfl)
      have h2 := hw 2 (Or.inr (Or.inl rfl))
      cases s
      · simp [pgl2Act] at h0 h2
        omega
      · have ha : a = 0 := by
          simp [pgl2Act] at h0
          omega
        subst a
        rfl
    · intro t
      change (t = 0 ∨ t = 2 ∨ t = 4) ↔ (4 - t = 0 ∨ 4 - t = 2 ∨ 4 - t = 4)
      omega
    · intro h
      have he := h 0 (Or.inl rfl)
      exact (by decide : pgl2Act (2, false) 0 ≠ 0) he
  · simp only [funext_iff, SetStab, barySupport]
    decide
