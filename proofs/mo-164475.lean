import OMAStatements.S_mo_164475

namespace OMA.P_mo_164475

open OMA.S_mo_164475

/-! ### Section 1: Constructive group-theory, subgroup, and coset lemmas -/

private theorem mul_left_cancel {G : Type} (gG : GrpData G) {a b c : G}
    (h : gG.mul a b = gG.mul a c) : b = c := by
  have h1 := congrArg (gG.mul (gG.inv a)) h
  rw [← gG.mul_assoc, ← gG.mul_assoc, gG.inv_mul, gG.one_mul, gG.one_mul] at h1
  exact h1

private theorem hom_one {G H : Type} (gG : GrpData G) (gH : GrpData H)
    (f : G → H) (hf : GrpHom gG gH f) : f gG.one = gH.one := by
  apply mul_left_cancel gH (a := f gG.one)
  rw [← hf.map_mul, gG.one_mul, gH.mul_one]

private theorem hom_inv {G H : Type} (gG : GrpData G) (gH : GrpData H)
    (f : G → H) (hf : GrpHom gG gH f) (a : G) : f (gG.inv a) = gH.inv (f a) := by
  apply mul_left_cancel gH (a := f a)
  rw [← hf.map_mul, gG.mul_inv, gH.mul_inv, hom_one gG gH f hf]

private theorem inv_one {G : Type} (gG : GrpData G) : gG.inv gG.one = gG.one := by
  apply mul_left_cancel gG (a := gG.one)
  rw [gG.mul_inv, gG.one_mul]

private theorem inv_inv {G : Type} (gG : GrpData G) (a : G) : gG.inv (gG.inv a) = a := by
  apply mul_left_cancel gG (a := gG.inv a)
  rw [gG.mul_inv, gG.inv_mul]

private theorem subgrp_inter {G : Type} (gG : GrpData G) {H K : G → Prop}
    (hH : Subgrp gG H) (hK : Subgrp gG K) : Subgrp gG (fun g => H g ∧ K g) where
  one_mem := ⟨hH.one_mem, hK.one_mem⟩
  mul_mem := fun ha hb => ⟨hH.mul_mem ha.1 hb.1, hK.mul_mem ha.2 hb.2⟩
  inv_mem := fun ha => ⟨hH.inv_mem ha.1, hK.inv_mem ha.2⟩

private theorem homKer_subgrp {G Ω : Type} (gG : GrpData G) (gΩ : GrpData Ω)
    (κ : G → Ω) (hκ : GrpHom gG gΩ κ) : Subgrp gG (HomKer gΩ κ) where
  one_mem := hom_one gG gΩ κ hκ
  mul_mem := fun {a b} ha hb => by
    dsimp [HomKer] at ha hb ⊢
    rw [hκ.map_mul, ha, hb, gΩ.one_mul]
  inv_mem := fun {a} ha => by
    dsimp [HomKer] at ha ⊢
    rw [hom_inv gG gΩ κ hκ, ha, inv_one]

private theorem pointFix_subgrp {G B : Type} (gG : GrpData G) (act : G → B → B)
    (hact : GrpAct gG act) (S : B → Prop) : Subgrp gG (PointFix act S) where
  one_mem := fun x _ => hact.act_one x
  mul_mem := fun {a b} ha hb x hx => by
    rw [hact.act_mul, hb x hx, ha x hx]
  inv_mem := fun {a} ha x hx => by
    have h1 := congrArg (act (gG.inv a)) (ha x hx)
    rw [← hact.act_mul, gG.inv_mul, hact.act_one] at h1
    exact h1.symm

private theorem sameCoset_homKer_iff {G Ω : Type} (gG : GrpData G) (gΩ : GrpData Ω)
    (κ : G → Ω) (hκ : GrpHom gG gΩ κ) {H : G → Prop} (hH : Subgrp gG H)
    {a b : G} (ha : H a) (hb : H b) :
    SameCoset gG (fun g => H g ∧ HomKer gΩ κ g) a b ↔ κ a = κ b := by
  constructor
  · intro h
    have hk : κ (gG.mul (gG.inv a) b) = gΩ.one := h.2
    rw [hκ.map_mul, hom_inv gG gΩ κ hκ] at hk
    have h1 := congrArg (gΩ.mul (κ a)) hk
    rw [← gΩ.mul_assoc, gΩ.mul_inv, gΩ.one_mul, gΩ.mul_one] at h1
    exact h1.symm
  · intro heq
    refine ⟨hH.mul_mem (hH.inv_mem ha) hb, ?_⟩
    dsimp [HomKer]
    rw [hκ.map_mul, hom_inv gG gΩ κ hκ, heq, gΩ.inv_mul]

/-! ### Section 2: Part 1 — Tits 3.5 canonical isomorphism and explicit embedding -/

private theorem part1 :
    ∀ (G Ω B : Type) (gG : GrpData G) (gΩ : GrpData Ω) (κ : G → Ω)
      (act : G → B → B) (G' N : G → Prop) (S : B → Prop),
      GrpHom gG gΩ κ →
      GrpAct gG act →
      Subgrp gG G' →
      (∀ ω : Ω, ∃ g' : G, G' g' ∧ κ g' = ω) →
      let kerG' : G → Prop := fun g => G' g ∧ HomKer gΩ κ g
      let GS : G → Prop := PointFix act S
      let GS0 : G → Prop := Parahoric gΩ κ act S
      Subgrp gG kerG' ∧
      Subgrp gG GS ∧
      Subgrp gG GS0 ∧
      (∀ g1 g2, G' g1 → G' g2 → (SameCoset gG kerG' g1 g2 ↔ κ g1 = κ g2)) ∧
      (∀ g1 g2, GS g1 → GS g2 → (SameCoset gG GS0 g1 g2 ↔ κ g1 = κ g2)) ∧
      (∀ g, GS g → ∃ g', G' g' ∧ κ g' = κ g ∧
        ∀ h', G' h' → κ h' = κ g → SameCoset gG kerG' g' h') ∧
      (∀ g1 g2 g1' g2', GS g1 → GS g2 → G' g1' → G' g2' →
        κ g1' = κ g1 → κ g2' = κ g2 →
        (SameCoset gG GS0 g1 g2 ↔ SameCoset gG kerG' g1' g2') ∧
        κ (gG.mul g1' g2') = κ (gG.mul g1 g2)) ∧
      (NSurj gG gΩ κ act N S →
        ∀ ω : Ω, (∃ g, GS g ∧ κ g = ω) ↔ (∃ n, N n ∧ GS n ∧ κ n = ω)) := by
  intro G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj
  have hKer : Subgrp gG (HomKer gΩ κ) := homKer_subgrp gG gΩ κ hκ
  have hGS : Subgrp gG (PointFix act S) := pointFix_subgrp gG act hact S
  have hkerG' : Subgrp gG (fun g => G' g ∧ HomKer gΩ κ g) := subgrp_inter gG hG' hKer
  have hGS0 : Subgrp gG (Parahoric gΩ κ act S) := subgrp_inter gG hGS hKer
  refine ⟨hkerG', hGS, hGS0, ?_, ?_, ?_, ?_, ?_⟩
  · intro g1 g2 hg1 hg2
    exact sameCoset_homKer_iff gG gΩ κ hκ hG' hg1 hg2
  · intro g1 g2 hg1 hg2
    exact sameCoset_homKer_iff gG gΩ κ hκ hGS hg1 hg2
  · intro g _
    rcases hsurj (κ g) with ⟨g', hg', hκg'⟩
    refine ⟨g', hg', hκg', ?_⟩
    intro h' hh' hκh'
    exact (sameCoset_homKer_iff gG gΩ κ hκ hG' hg' hh').mpr (hκg'.trans hκh'.symm)
  · intro g1 g2 g1' g2' hg1 hg2 hg1' hg2' h1 h2
    constructor
    · have hL : SameCoset gG (Parahoric gΩ κ act S) g1 g2 ↔ κ g1 = κ g2 :=
        sameCoset_homKer_iff gG gΩ κ hκ hGS hg1 hg2
      have hR : SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g1' g2' ↔ κ g1' = κ g2' :=
        sameCoset_homKer_iff gG gΩ κ hκ hG' hg1' hg2'
      rw [hL, hR, h1, h2]
    · rw [hκ.map_mul, hκ.map_mul, h1, h2]
  · intro hNS ω
    constructor
    · rintro ⟨g, hgS, hκg⟩
      rcases hNS g hgS with ⟨n, p, hnN, hnS, hp0, hgnp⟩
      refine ⟨n, hnN, hnS, ?_⟩
      have h1 : κ g = κ n := by
        rw [hgnp, hκ.map_mul, hp0.2, gΩ.mul_one]
      exact h1.symm.trans hκg
    · rintro ⟨n, _, hnS, hκn⟩
      exact ⟨n, hnS, hκn⟩

/-! ### Section 3: Part 2 — Extended affine Weyl group `W̃ = W_aff ⋊ Ω_aff` splitting -/

private theorem autAct_one {W Ω : Type} (gW : GrpData W) (gΩ : GrpData Ω)
    (α : Ω → W → W) (hα : AutAct gW gΩ α) (ω : Ω) : α ω gW.one = gW.one := by
  apply mul_left_cancel gW (a := α ω gW.one)
  rw [← hα.map_mul, gW.one_mul, gW.mul_one]

private theorem part2 :
    ∀ (W Ω A : Type) (gW : GrpData W) (gΩ : GrpData Ω)
      (α : Ω → W → W) (hα : AutAct gW gΩ α)
      (act : (W × Ω) → A → A) (a0 : A → Prop),
      let gExt := semidirectGrp gW gΩ α hα
      GrpAct gExt act →
      AlcoveParabolic act gW gΩ a0 →
      (∀ (S : A → Prop), (∀ x, S x → a0 x) →
        (∀ w ω, PointFix act S (w, ω) ↔
          PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω)) ∧
        (∀ x y : W × Ω, PointFix act S x → PointFix act S y →
          (SameCoset gExt (Parahoric gΩ Prod.snd act S) x y ↔ x.2 = y.2)) ∧
        (∀ ω : Ω, (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω))) ∧
      (∀ (S : A → Prop) (w0 : W), (∀ x, S x → a0 x) →
        let wS := translateSet gExt act (w0, gΩ.one) S
        ∀ ω : Ω, (∃ x : W × Ω, PointFix act wS x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω)) := by
  intro W Ω A gW gΩ α hα act a0 gExt hact hAlc
  have hSndHom : GrpHom gExt gΩ Prod.snd := ⟨fun _ _ => rfl⟩
  have hSplitEq : ∀ (w : W) (ω : Ω), gExt.mul (w, gΩ.one) (gW.one, ω) = (w, ω) := by
    intro w ω
    apply Prod.ext
    · dsimp [gExt, semidirectGrp]
      rw [hα.act_one, gW.mul_one]
    · dsimp [gExt, semidirectGrp]
      exact gΩ.one_mul ω
  have hMainAlcove : ∀ (S : A → Prop), (∀ x, S x → a0 x) →
      (∀ w ω, PointFix act S (w, ω) ↔
        PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω)) ∧
      (∀ x y : W × Ω, PointFix act S x → PointFix act S y →
        (SameCoset gExt (Parahoric gΩ Prod.snd act S) x y ↔ x.2 = y.2)) ∧
      (∀ ω : Ω, (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω)) := by
    intro S hSa0
    have hSplit : ∀ w ω, PointFix act S (w, ω) ↔
        PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
      intro w ω
      constructor
      · intro hfix
        have hInvW : gExt.inv (w, gΩ.one) = (gW.inv w, gΩ.one) := by
          apply Prod.ext
          · dsimp [gExt, semidirectGrp]
            rw [inv_one, hα.act_one]
          · dsimp [gExt, semidirectGrp]
            exact inv_one gΩ
        have hWinvIn : ∀ x, S x → a0 (act (gW.inv w, gΩ.one) x) := by
          intro x hx
          have h1 : act (w, gΩ.one) (act (gW.one, ω) x) = x := by
            rw [← hact.act_mul, hSplitEq w ω]
            exact hfix x hx
          have h2 := congrArg (act (gExt.inv (w, gΩ.one))) h1
          rw [← hact.act_mul, gExt.inv_mul, hact.act_one, hInvW] at h2
          rw [← h2]
          exact hAlc.1 ω x (hSa0 x hx)
        have hWinvFix : PointFix act S (gW.inv w, gΩ.one) :=
          hAlc.2 (gW.inv w) S hSa0 hWinvIn
        have hWFix : PointFix act S (w, gΩ.one) := by
          have hSub := pointFix_subgrp gExt act hact S
          have h := hSub.inv_mem hWinvFix
          have hEq : gExt.inv (gW.inv w, gΩ.one) = (w, gΩ.one) := by
            apply Prod.ext
            · dsimp [gExt, semidirectGrp]
              rw [inv_one, hα.act_one, inv_inv]
            · dsimp [gExt, semidirectGrp]
              exact inv_one gΩ
          rw [hEq] at h
          exact h
        have hOmFix : PointFix act S (gW.one, ω) := by
          intro x hx
          have h1 : act (w, gΩ.one) (act (gW.one, ω) x) = x := by
            rw [← hact.act_mul, hSplitEq w ω]
            exact hfix x hx
          have h2 := congrArg (act (gExt.inv (w, gΩ.one))) h1
          rw [← hact.act_mul, gExt.inv_mul, hact.act_one, hInvW] at h2
          exact h2.trans (hWinvFix x hx)
        exact ⟨hWFix, hOmFix⟩
      · rintro ⟨hW, hOm⟩ x hx
        rw [← hSplitEq w ω, hact.act_mul, hOm x hx, hW x hx]
    have hSubS := pointFix_subgrp gExt act hact S
    refine ⟨hSplit, ?_, ?_⟩
    · intro x y hx hy
      exact sameCoset_homKer_iff gExt gΩ Prod.snd hSndHom hSubS hx hy
    · intro ω
      constructor
      · rintro ⟨⟨w, ω'⟩, hfix, rfl⟩
        exact ((hSplit w ω').mp hfix).2
      · intro hOm
        exact ⟨(gW.one, ω), (hSplit gW.one ω).mpr ⟨hSubS.one_mem, hOm⟩, rfl⟩
  refine ⟨hMainAlcove, ?_⟩
  intro S w0 hSa0 wS ω
  have hConj : ∀ x : W × Ω,
      PointFix act wS x ↔
        PointFix act S (gExt.mul (gExt.inv (w0, gΩ.one)) (gExt.mul x (w0, gΩ.one))) := by
    intro x
    constructor
    · intro hx y hy
      have hyw : wS (act (w0, gΩ.one) y) := by
        dsimp [wS, translateSet]
        rw [← hact.act_mul, gExt.inv_mul, hact.act_one]
        exact hy
      have h1 := hx (act (w0, gΩ.one) y) hyw
      rw [hact.act_mul, hact.act_mul, h1, ← hact.act_mul, gExt.inv_mul, hact.act_one]
    · intro hx z hz
      have h1 := hx (act (gExt.inv (w0, gΩ.one)) z) hz
      rw [hact.act_mul, hact.act_mul, ← hact.act_mul (w0, gΩ.one), gExt.mul_inv, hact.act_one] at h1
      have h2 := congrArg (act (w0, gΩ.one)) h1
      rw [← hact.act_mul, gExt.mul_inv, hact.act_one, ← hact.act_mul, gExt.mul_inv, hact.act_one] at h2
      exact h2
  have hSndConj : ∀ x : W × Ω,
      (gExt.mul (gExt.inv (w0, gΩ.one)) (gExt.mul x (w0, gΩ.one))).2 = x.2 := by
    intro x
    dsimp [gExt, semidirectGrp]
    rw [inv_one, gΩ.one_mul, gΩ.mul_one]
  constructor
  · rintro ⟨x, hx, hω⟩
    have hx' := (hConj x).mp hx
    exact ((hMainAlcove S hSa0).2.2 ω).mp ⟨_, hx', (hSndConj x).trans hω⟩
  · intro hOm
    let y : W × Ω := gExt.mul (w0, gΩ.one) (gExt.mul (gW.one, ω) (gExt.inv (w0, gΩ.one)))
    have hyFix : PointFix act wS y := by
      rw [hConj y]
      have hSimp : gExt.mul (gExt.inv (w0, gΩ.one)) (gExt.mul y (w0, gΩ.one)) = (gW.one, ω) := by
        dsimp [y]
        rw [← gExt.mul_assoc, ← gExt.mul_assoc, gExt.inv_mul, gExt.one_mul, gExt.mul_assoc, gExt.inv_mul, gExt.mul_one]
      rw [hSimp]
      exact hOm
    have hySnd : y.2 = ω := by
      dsimp [y, gExt, semidirectGrp]
      rw [inv_one, gΩ.mul_one, gΩ.one_mul]
    exact ⟨y, hyFix, hySnd⟩

/-! ### Section 4: Part 3 — Type `Ã_{n-1}` (`PGL_n(F)`) fundamental alcove realization -/

private theorem mod_add_sub_cancel {n : Nat} (hn : 0 < n) (a b : Nat) (ha : a < n) :
    ((a + b) % n + (n - b % n)) % n = a := by
  rw [Nat.mod_add_mod]
  have hbm : b % n < n := Nat.mod_lt b hn
  have hdiv : n * (b / n) + b % n = b := Nat.div_add_mod b n
  have h1 : a + b + (n - b % n) = a + n * (b / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem mod_sub_sub_eq {n : Nat} (hn : 0 < n) (i a b : Nat) :
    ((i + (n - a % n)) % n + (n - b % n)) % n = (i + (n - (a + b) % n)) % n := by
  rw [Nat.mod_add_mod]
  have ham : a % n < n := Nat.mod_lt a hn
  have hbm : b % n < n := Nat.mod_lt b hn
  have habm : (a + b) % n < n := Nat.mod_lt (a + b) hn
  have hdiv : n * ((a % n + b % n) / n) + (a + b) % n = a % n + b % n := by
    have h := Nat.div_add_mod (a % n + b % n) n
    rw [Nat.mod_add_mod, Nat.add_mod_mod] at h
    exact h
  have hlt : a % n + b % n < n * 2 := by omega
  have hlt2 : (a % n + b % n) / n < 2 := Nat.div_lt_of_lt_mul hlt
  have hq : (a % n + b % n) / n = 0 ∨ (a % n + b % n) / n = 1 := by
    cases h : (a % n + b % n) / n with
    | zero => exact Or.inl rfl
    | succ q' =>
      cases q' with
      | zero => exact Or.inr rfl
      | succ q'' => rw [h] at hlt2; omega
  rcases hq with hq0 | hq1
  · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
    have hsum : i + (n - a % n) + (n - b % n) = (i + (n - (a + b) % n)) + n * 1 := by
      rw [Nat.mul_one]; omega
    rw [hsum, Nat.add_mul_mod_self_left]
  · rw [hq1, Nat.mul_one] at hdiv
    have hsum : i + (n - a % n) + (n - b % n) = i + (n - (a + b) % n) := by omega
    rw [hsum]

private theorem part3 :
    ∀ (n : Nat) (hn : 0 < n),
      GrpAct (cycGrp n hn) (cycShift n hn) ∧
      GrpAct (cycGrp n hn) (cycVertAct n hn) ∧
      (∀ (t : Fin n → Int) (k : Fin n),
        cycShift n hn k t = t → SetStab (cycVertAct n hn) (barySupport t) k) ∧
      (∀ k : Fin n, cycShift n hn k (fun _ => 1) = (fun _ => 1)) ∧
      (∀ k : Fin n,
        cycShift n hn k (fun i => if i.1 = 0 then 1 else 0) = (fun i => if i.1 = 0 then 1 else 0) →
        k = ⟨0, hn⟩) ∧
      (2 ≤ n →
        let tInt : Fin n → Int := fun i => if i.1 = 0 then 2 else 1
        (∀ k : Fin n, SetStab (cycVertAct n hn) (barySupport tInt) k) ∧
        (∀ k : Fin n, cycShift n hn k tInt = tInt → k = ⟨0, hn⟩)) := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro t; funext i; dsimp [cycShift, cycGrp]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · intro a b t; funext i; dsimp [cycShift, cycGrp]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_mod]
      exact (mod_sub_sub_eq hn i.1 a.1 b.1).symm
  · refine ⟨?_, ?_⟩
    · intro i; apply Fin.ext; dsimp [cycVertAct, cycGrp]
      exact Nat.mod_eq_of_lt i.2
    · intro a b i; apply Fin.ext; dsimp [cycVertAct, cycGrp]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm b.1 a.1]
  · intro t k hfix x
    dsimp [barySupport, cycVertAct]
    have hval := congrFun hfix ⟨(x.1 + k.1) % n, Nat.mod_lt _ hn⟩
    dsimp [cycShift] at hval
    have hidx : (⟨((x.1 + k.1) % n + (n - k.1 % n)) % n, Nat.mod_lt _ hn⟩ : Fin n) = x := by
      apply Fin.ext; dsimp
      exact mod_add_sub_cancel hn x.1 k.1 x.2
    rw [hidx] at hval
    rw [hval]
  · intro k; funext i; rfl
  · intro k hfix
    have hval := congrFun hfix k
    dsimp [cycShift] at hval
    have hidx : (k.1 + (n - k.1 % n)) % n = 0 := by
      rw [Nat.mod_eq_of_lt k.2, Nat.add_sub_cancel' (Nat.le_of_lt k.2), Nat.mod_self]
    rw [if_pos hidx] at hval
    apply Fin.ext; dsimp
    if hk : k.1 = 0 then exact hk
    else
      rw [if_neg hk] at hval
      exact False.elim (by omega)
  · intro hn2
    let tInt : Fin n → Int := fun i => if i.1 = 0 then 2 else 1
    constructor
    · intro k x
      dsimp [barySupport, tInt, cycVertAct]
      constructor <;> intro _
      · split <;> omega
      · split <;> omega
    · intro k hfix
      have hval := congrFun hfix k
      dsimp [cycShift, tInt] at hval
      have hidx : (k.1 + (n - k.1 % n)) % n = 0 := by
        rw [Nat.mod_eq_of_lt k.2, Nat.add_sub_cancel' (Nat.le_of_lt k.2), Nat.mod_self]
      rw [if_pos hidx] at hval
      apply Fin.ext; dsimp
      if hk : k.1 = 0 then exact hk
      else
        rw [if_neg hk] at hval
        exact False.elim (by omega)

/-! ### Section 5: Part 4 — Type `Ã_1` (`PGL_2(F)`) full apartment and bounded-subset obstruction -/

private theorem part4 :
    GrpHom pgl2WeylGrp boolGrp pgl2Kappa ∧
    GrpAct pgl2WeylGrp pgl2Act ∧
    (∀ w, PointFix pgl2Act (pgl2Singleton 0) w → pgl2Kappa w = false) ∧
    (∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 1) w ∧ pgl2Kappa w = b) ∧
    (pgl2Act (1, false) 3 ≠ 3 ∧
      ∀ b : Bool, ∃ w, PointFix pgl2Act (pgl2Singleton 3) w ∧ pgl2Kappa w = b) ∧
    (∀ w, PointFix pgl2Act pgl2TwoAlcoves w → w = pgl2WeylGrp.one) ∧
    (SetStab pgl2Act pgl2TwoAlcoves (2, false) ∧
      pgl2Kappa (2, false) = false ∧
      ¬ PointFix pgl2Act pgl2TwoAlcoves (2, false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b => ?_⟩
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    dsimp [pgl2WeylGrp, boolGrp, pgl2Kappa]
    cases a2 <;> dsimp
    · cases ha : decide (a1 % 2 ≠ 0) <;> cases hb : decide (b1 % 2 ≠ 0)
      · have ha0 : a1 % 2 = 0 := by simpa using ha
        have hb0 : b1 % 2 = 0 := by simpa using hb
        have h : (a1 - b1) % 2 = 0 := by omega
        simp [h]
      · have ha0 : a1 % 2 = 0 := by simpa using ha
        have hb1 : b1 % 2 ≠ 0 := of_decide_eq_true hb
        have h : (a1 - b1) % 2 ≠ 0 := by omega
        simp [h]
      · have ha1 : a1 % 2 ≠ 0 := of_decide_eq_true ha
        have hb0 : b1 % 2 = 0 := by simpa using hb
        have h : (a1 - b1) % 2 ≠ 0 := by omega
        simp [h]
      · have ha1 : a1 % 2 ≠ 0 := of_decide_eq_true ha
        have hb1 : b1 % 2 ≠ 0 := of_decide_eq_true hb
        have h : (a1 - b1) % 2 = 0 := by omega
        simp [h]
    · cases ha : decide (a1 % 2 ≠ 0) <;> cases hb : decide (b1 % 2 ≠ 0)
      · have ha0 : a1 % 2 = 0 := by simpa using ha
        have hb0 : b1 % 2 = 0 := by simpa using hb
        have h : (a1 + b1) % 2 = 0 := by omega
        simp [h]
      · have ha0 : a1 % 2 = 0 := by simpa using ha
        have hb1 : b1 % 2 ≠ 0 := of_decide_eq_true hb
        have h : (a1 + b1) % 2 ≠ 0 := by omega
        simp [h]
      · have ha1 : a1 % 2 ≠ 0 := of_decide_eq_true ha
        have hb0 : b1 % 2 = 0 := by simpa using hb
        have h : (a1 + b1) % 2 ≠ 0 := by omega
        simp [h]
      · have ha1 : a1 % 2 ≠ 0 := of_decide_eq_true ha
        have hb1 : b1 % 2 ≠ 0 := of_decide_eq_true hb
        have h : (a1 + b1) % 2 = 0 := by omega
        simp [h]
  · refine ⟨?_, ?_⟩
    · intro t; dsimp [pgl2Act, pgl2WeylGrp]; omega
    · intro a b t
      cases a with | mk a1 a2 =>
      cases b with | mk b1 b2 =>
      cases a2 <;> cases b2 <;> dsimp [pgl2Act, pgl2WeylGrp] <;> omega
  · intro w hfix
    have h0 := hfix 0 rfl
    cases w with | mk m s =>
    cases s <;> dsimp [pgl2Act, pgl2Kappa] at h0 ⊢
    · have hm : m = 0 := by omega
      subst hm; rfl
    · have hm : m = 0 := by omega
      subst hm; rfl
  · intro b
    cases b
    · refine ⟨(0, true), ?_, rfl⟩
      intro t ht; subst ht; rfl
    · refine ⟨(1, false), ?_, rfl⟩
      intro t ht; subst ht; rfl
  · refine ⟨by decide, ?_⟩
    intro b
    cases b
    · refine ⟨(0, true), ?_, rfl⟩
      intro t ht; subst ht; rfl
    · refine ⟨(3, false), ?_, rfl⟩
      intro t ht; subst ht; rfl
  · intro w hfix
    have h0 := hfix 0 (Or.inl rfl)
    have h2 := hfix 2 (Or.inr (Or.inl rfl))
    cases w with | mk m s =>
    cases s <;> dsimp [pgl2Act, pgl2WeylGrp] at h0 h2 ⊢
    · omega
    · have hm : m = 0 := by omega
      subst hm; rfl
  · refine ⟨?_, rfl, ?_⟩
    · intro t
      dsimp [pgl2TwoAlcoves, pgl2Act]
      omega
    · intro hfix
      have h0 := hfix 0 (Or.inl rfl)
      dsimp [pgl2Act] at h0
      omega

/-! ### Section 6: Part 5 — Type `Ã_3` (`PGL_4(F)`) intermediate subgroup witness -/

private theorem part5 :
    let hn4 : 0 < 4 := Nat.zero_lt_succ 3;
    (∀ k : Fin 4, cycShift 4 hn4 k pgl4Vertex = pgl4Vertex ↔ k.1 = 0) ∧
    (∀ k : Fin 4, cycShift 4 hn4 k pgl4EdgeMid = pgl4EdgeMid ↔ (k.1 = 0 ∨ k.1 = 2)) ∧
    (∀ k : Fin 4, SetStab (cycVertAct 4 hn4) (barySupport pgl4EdgeOff) k ↔ (k.1 = 0 ∨ k.1 = 2)) ∧
    (∀ k : Fin 4, cycShift 4 hn4 k pgl4EdgeOff = pgl4EdgeOff ↔ k.1 = 0) ∧
    (∀ k : Fin 4, cycShift 4 hn4 k pgl4Bary = pgl4Bary) := by
  let hn4 : 0 < 4 := Nat.zero_lt_succ 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases k with | mk kv hkv =>
    constructor
    · intro h
      have h0 := congrFun h ⟨kv, hkv⟩
      cases kv with | zero => rfl | succ kv' =>
      cases kv' with | zero => exact False.elim (by simp [cycShift, pgl4Vertex] at h0) | succ kv'' =>
      cases kv'' with | zero => exact False.elim (by simp [cycShift, pgl4Vertex] at h0) | succ kv''' =>
      cases kv''' with | zero => exact False.elim (by simp [cycShift, pgl4Vertex] at h0) | succ _ => omega
    · intro hk
      dsimp at hk; subst hk
      funext i; cases i with | mk iv hiv =>
      cases iv with | zero => simp [cycShift, pgl4Vertex] | succ iv' =>
      cases iv' with | zero => simp [cycShift, pgl4Vertex] | succ iv'' =>
      cases iv'' with | zero => simp [cycShift, pgl4Vertex] | succ iv''' =>
      cases iv''' with | zero => simp [cycShift, pgl4Vertex] | succ _ => omega
  · intro k
    cases k with | mk kv hkv =>
    constructor
    · intro h
      have h0 := congrFun h ⟨0, hn4⟩
      cases kv with | zero => exact Or.inl rfl | succ kv' =>
      cases kv' with | zero => exact False.elim (by simp [cycShift, pgl4EdgeMid] at h0) | succ kv'' =>
      cases kv'' with | zero => exact Or.inr rfl | succ kv''' =>
      cases kv''' with | zero => exact False.elim (by simp [cycShift, pgl4EdgeMid] at h0) | succ _ => omega
    · intro hk
      dsimp at hk
      rcases hk with rfl | rfl <;>
      · funext i; cases i with | mk iv hiv =>
        cases iv with | zero => simp [cycShift, pgl4EdgeMid] | succ iv' =>
        cases iv' with | zero => simp [cycShift, pgl4EdgeMid] | succ iv'' =>
        cases iv'' with | zero => simp [cycShift, pgl4EdgeMid] | succ iv''' =>
        cases iv''' with | zero => simp [cycShift, pgl4EdgeMid] | succ _ => omega
  · intro k
    cases k with | mk kv hkv =>
    constructor
    · intro h
      have h0 := (h ⟨0, hn4⟩).mp (by dsimp [barySupport, pgl4EdgeOff]; omega)
      cases kv with | zero => exact Or.inl rfl | succ kv' =>
      cases kv' with | zero => exact False.elim (by dsimp [barySupport, cycVertAct, pgl4EdgeOff] at h0; omega) | succ kv'' =>
      cases kv'' with | zero => exact Or.inr rfl | succ kv''' =>
      cases kv''' with | zero => exact False.elim (by dsimp [barySupport, cycVertAct, pgl4EdgeOff] at h0; omega) | succ _ => omega
    · intro hk
      dsimp at hk
      rcases hk with rfl | rfl <;>
      · intro i; cases i with | mk iv hiv =>
        cases iv with
        | zero => simp [barySupport, cycVertAct, pgl4EdgeOff]
        | succ iv' =>
          cases iv' with
          | zero => simp [barySupport, cycVertAct, pgl4EdgeOff]; try decide
          | succ iv'' =>
            cases iv'' with
            | zero => simp [barySupport, cycVertAct, pgl4EdgeOff]
            | succ iv''' =>
              cases iv''' with
              | zero => simp [barySupport, cycVertAct, pgl4EdgeOff]; try decide
              | succ _ => omega
  · intro k
    cases k with | mk kv hkv =>
    constructor
    · intro h
      have h0 := congrFun h ⟨0, hn4⟩
      cases kv with | zero => rfl | succ kv' =>
      cases kv' with | zero => exact False.elim (by simp [cycShift, pgl4EdgeOff] at h0) | succ kv'' =>
      cases kv'' with | zero => exact False.elim (by simp [cycShift, pgl4EdgeOff] at h0) | succ kv''' =>
      cases kv''' with | zero => exact False.elim (by simp [cycShift, pgl4EdgeOff] at h0) | succ _ => omega
    · intro hk
      dsimp at hk; subst hk
      funext i; cases i with | mk iv hiv =>
      cases iv with | zero => simp [cycShift, pgl4EdgeOff] | succ iv' =>
      cases iv' with | zero => simp [cycShift, pgl4EdgeOff] | succ iv'' =>
      cases iv'' with | zero => simp [cycShift, pgl4EdgeOff] | succ iv''' =>
      cases iv''' with | zero => simp [cycShift, pgl4EdgeOff] | succ _ => omega
  · intro k; funext i; rfl

end OMA.P_mo_164475

theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  exact ⟨OMA.P_mo_164475.part1, OMA.P_mo_164475.part2, OMA.P_mo_164475.part3,
         OMA.P_mo_164475.part4, OMA.P_mo_164475.part5⟩
