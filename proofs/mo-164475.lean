import OMAStatements.S_mo_164475
import Mathlib

open OMA.S_mo_164475

namespace OMA.P_mo_164475

lemma cancelInv {G : Type} (g : GrpData G) (a b : G) :
    g.mul (g.inv a) b = g.one ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (g.mul a) h
    rwa [← g.mul_assoc, g.mul_inv, g.one_mul, g.mul_one, eq_comm] at e
  · rintro rfl
    exact g.inv_mul a

lemma invProd {G : Type} (g : GrpData G) (a b : G) :
    g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  have h : g.mul (g.mul (g.inv b) (g.inv a)) (g.mul a b) = g.one := by
    rw [g.mul_assoc, ← g.mul_assoc (g.inv a), g.inv_mul, g.one_mul, g.inv_mul]
  have e := congrArg (fun c => g.mul c (g.inv (g.mul a b))) h
  rwa [g.mul_assoc, g.mul_inv, g.mul_one, g.one_mul, eq_comm] at e

lemma mapOne {G H : Type} {g : GrpData G} {h : GrpData H} {f : G → H}
    (hf : GrpHom g h f) : f g.one = h.one := by
  have e := congrArg (h.mul (h.inv (f g.one))) (hf.map_mul g.one g.one)
  rw [g.one_mul, ← h.mul_assoc, h.inv_mul, h.one_mul] at e
  exact e.symm

lemma kerCoset {G H : Type} {g : GrpData G} {h : GrpData H} {f : G → H}
    (hf : GrpHom g h f) (a b : G) :
    SameCoset g (HomKer h f) a b ↔ f a = f b := by
  have e := hf.map_mul a (g.inv a)
  rw [g.mul_inv, mapOne hf] at e
  have ei := congrArg (h.mul (h.inv (f a))) e
  rw [h.mul_one, ← h.mul_assoc, h.inv_mul, h.one_mul] at ei
  change f (g.mul (g.inv a) b) = h.one ↔ _
  rw [hf.map_mul, ← ei, cancelInv]

lemma actCancel {G A : Type} {g : GrpData G} {act : G → A → A}
    (ha : GrpAct g act) (a : G) (x : A) : act (g.inv a) (act a x) = x := by
  rw [← ha.act_mul, g.inv_mul, ha.act_one]

lemma actCancel' {G A : Type} {g : GrpData G} {act : G → A → A}
    (ha : GrpAct g act) (a : G) (x : A) : act a (act (g.inv a) x) = x := by
  rw [← ha.act_mul, g.mul_inv, ha.act_one]

lemma fixGrp {G A : Type} {g : GrpData G} {act : G → A → A}
    (ha : GrpAct g act) (S : A → Prop) : Subgrp g (PointFix act S) := by
  refine ⟨fun x _ => ha.act_one x, ?_, ?_⟩
  · intro a b ha' hb x hx
    rw [ha.act_mul, hb x hx, ha' x hx]
  · intro a h x hx
    conv_lhs => rw [← h x hx]
    exact actCancel ha a x

lemma kerGrp {G H : Type} {g : GrpData G} {h : GrpData H} {f : G → H}
    (hf : GrpHom g h f) : Subgrp g (HomKer h f) := by
  refine ⟨mapOne hf, ?_, ?_⟩
  · intro a b ha hb
    change f a = h.one at ha
    change f b = h.one at hb
    change f (g.mul a b) = h.one
    rw [hf.map_mul, ha, hb, h.one_mul]
  · intro a ha
    change f a = h.one at ha
    have e := hf.map_mul (g.inv a) a
    rwa [g.inv_mul, mapOne hf, ha, h.mul_one, eq_comm] at e

lemma infGrp {G : Type} {g : GrpData G} {P Q : G → Prop}
    (hp : Subgrp g P) (hq : Subgrp g Q) : Subgrp g (fun x => P x ∧ Q x) :=
  ⟨⟨hp.one_mem, hq.one_mem⟩, fun a b => ⟨hp.mul_mem a.1 b.1, hq.mul_mem a.2 b.2⟩,
    fun a => ⟨hp.inv_mem a.1, hq.inv_mem a.2⟩⟩

lemma cosetInf {G H : Type} {g : GrpData G} {h : GrpData H} {f : G → H} {P : G → Prop}
    (hf : GrpHom g h f) (hp : Subgrp g P) {a b : G} (ha : P a) (hb : P b) :
    SameCoset g (fun x => P x ∧ HomKer h f x) a b ↔ f a = f b :=
  (and_iff_right (hp.mul_mem (hp.inv_mem ha) hb)).trans (kerCoset hf a b)

lemma vertAct (n : Nat) (hn : 0 < n) : GrpAct (cycGrp n hn) (cycVertAct n hn) := by
  constructor
  · intro i
    apply Fin.ext
    simp [cycGrp, cycVertAct, Nat.mod_eq_of_lt i.isLt]
  · intro a b i
    apply Fin.ext
    change (i.val + (a.val + b.val) % n) % n = ((i.val + b.val) % n + a.val) % n
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    ac_rfl

lemma shiftVert {n : Nat} {hn : 0 < n} (k : Fin n) (t : Fin n → Int) (i : Fin n) :
    cycShift n hn k t i = t (cycVertAct n hn ((cycGrp n hn).inv k) i) := by
  unfold cycShift cycVertAct
  congr 1
  apply Fin.ext
  exact (Nat.add_mod_mod ..).symm

lemma distinguished {n : Nat} {hn : 0 < n} (k : Fin n) (t : Fin n → Int)
    (ht : ∀ i, t i = t ⟨0, hn⟩ → i = ⟨0, hn⟩) (h : cycShift n hn k t = t) :
    k = ⟨0, hn⟩ := by
  have e := congrFun h (cycVertAct n hn k ⟨0, hn⟩)
  rw [shiftVert, actCancel (vertAct n hn)] at e
  have hk : cycVertAct n hn k ⟨0, hn⟩ = k := by
    apply Fin.ext
    simp [cycVertAct, Nat.mod_eq_of_lt k.isLt]
  exact hk.symm.trans (ht _ e.symm)

end OMA.P_mo_164475

open OMA.P_mo_164475

theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Ω B gG gΩ κ act G' N S hf ha hg hs
    dsimp only
    have hfix := fixGrp ha S
    have hg' := @cosetInf G Ω gG gΩ κ G' hf hg
    have hpar := @cosetInf G Ω gG gΩ κ (PointFix act S) hf hfix
    refine ⟨infGrp hg (kerGrp hf), hfix, infGrp hfix (kerGrp hf),
      fun _ _ => hg', fun _ _ => hpar, ?_, ?_, ?_⟩
    · intro g _
      obtain ⟨a, ha', ea⟩ := hs (κ g)
      exact ⟨a, ha', ea, fun b hb eb => (hg' ha' hb).2 (ea.trans eb.symm)⟩
    · intro a b c d ha' hb hc hd ec ed
      refine ⟨(hpar ha' hb).trans (Iff.trans ?_ (hg' hc hd).symm), ?_⟩
      · rw [ec, ed]
      · rw [hf.map_mul, hf.map_mul, ec, ed]
    · intro h ω
      constructor
      · rintro ⟨g, hg', rfl⟩
        obtain ⟨n, p, hn, hnfix, hp, rfl⟩ := h g hg'
        exact ⟨n, hn, hnfix, by rw [hf.map_mul, show κ p = gΩ.one from hp.2, gΩ.mul_one]⟩
      · rintro ⟨n, _, hn, rfl⟩
        exact ⟨n, hn, rfl⟩
  · intro W Ω A gW gΩ α hα act a0 g ha hp
    have proj : GrpHom g gΩ Prod.snd := ⟨fun _ _ => rfl⟩
    have split (S : A → Prop) (hS : ∀ x, S x → a0 x) (w : W) (ω : Ω) :
        PointFix act S (w, ω) ↔ PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
      have fac : g.mul (w, gΩ.one) (gW.one, ω) = (w, ω) := by
        change (gW.mul w (α gΩ.one gW.one), gΩ.mul gΩ.one ω) = _
        rw [hα.act_one, gW.mul_one, gΩ.one_mul]
      rw [← fac]
      constructor
      · intro h
        have e x (hx : S x) : act (w, gΩ.one) (act (gW.one, ω) x) = x :=
          (ha.act_mul _ _ _).symm.trans (h x hx)
        have hstep := hp.2 w (fun y => ∃ x, S x ∧ act (gW.one, ω) x = y)
          (by rintro _ ⟨x, hx, rfl⟩; exact hp.1 ω x (hS x hx))
          (by rintro _ ⟨x, hx, rfl⟩; rw [e x hx]; exact hS x hx)
        have hω : PointFix act S (gW.one, ω) := fun x hx =>
          (hstep _ ⟨x, hx, rfl⟩).symm.trans (e x hx)
        exact ⟨fun x hx => by simpa only [hω x hx] using e x hx, hω⟩
      · rintro ⟨hw, hω⟩ x hx
        rw [ha.act_mul, hω x hx, hw x hx]
    refine ⟨fun S hS => ⟨split S hS, fun _ _ => cosetInf proj (fixGrp ha S), ?_⟩, ?_⟩
    · intro ω
      constructor
      · rintro ⟨⟨w, o⟩, hw, rfl⟩
        exact ((split S hS w o).1 hw).2
      · exact fun h => ⟨(gW.one, ω), h, rfl⟩
    · intro S w hS wS ω
      let u : W × Ω := (w, gΩ.one)
      have out (x : W × Ω) :
          (g.mul (g.inv u) (g.mul x u)).2 = x.2 := by
        change gΩ.mul (gΩ.inv gΩ.one) (gΩ.mul x.2 gΩ.one) = x.2
        rw [gΩ.mul_one, show gΩ.inv gΩ.one = gΩ.one by simpa only [gΩ.mul_one] using gΩ.inv_mul gΩ.one,
          gΩ.one_mul]
      have back (x : W × Ω) :
          (g.mul u (g.mul x (g.inv u))).2 = x.2 := by
        change gΩ.mul gΩ.one (gΩ.mul x.2 (gΩ.inv gΩ.one)) = x.2
        rw [show gΩ.inv gΩ.one = gΩ.one by simpa only [gΩ.mul_one] using gΩ.inv_mul gΩ.one,
          gΩ.one_mul, gΩ.mul_one]
      constructor
      · rintro ⟨x, hx, ex⟩
        let y := g.mul (g.inv u) (g.mul x u)
        have hy : PointFix act S y := by
          intro z hz
          have hz' : wS (act u z) := by
            change S (act (g.inv u) (act u z))
            rwa [actCancel ha]
          dsimp [y]
          rw [ha.act_mul, ha.act_mul, hx _ hz', actCancel ha]
        have eo : y.2 = ω := (out x).trans ex
        exact eo ▸ ((split S hS y.1 y.2).1 hy).2
      · intro h
        refine ⟨g.mul u (g.mul (gW.one, ω) (g.inv u)), ?_, back _⟩
        intro z hz
        change S (act (g.inv u) z) at hz
        rw [ha.act_mul, ha.act_mul, h _ hz, actCancel' ha]
  · intro n hn
    have hv := vertAct n hn
    refine ⟨⟨?_, ?_⟩, hv, ?_, fun _ => rfl, ?_, ?_⟩
    · intro t
      funext i
      rw [shiftVert, show (cycGrp n hn).inv (cycGrp n hn).one = (cycGrp n hn).one by
        simpa only [(cycGrp n hn).mul_one] using (cycGrp n hn).inv_mul (cycGrp n hn).one, hv.act_one]
    · intro a b t
      funext i
      rw [shiftVert, shiftVert, shiftVert, invProd, hv.act_mul]
    · intro t k h i
      have e := congrFun h (cycVertAct n hn k i)
      rw [shiftVert, actCancel hv] at e
      simp only [barySupport, e]
    · intro k
      apply distinguished
      intro i hi
      apply Fin.ext
      by_contra hz
      simp [hz] at hi
    · intro _
      refine ⟨?_, fun k => distinguished k _ ?_⟩
      · intro k i
        simp only [barySupport]
        split <;> split <;> omega
      · intro i hi
        apply Fin.ext
        by_contra hz
        simp [hz] at hi
  · refine ⟨⟨?_⟩, ⟨by intro t; simp [pgl2Act, pgl2WeylGrp], ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, s⟩ ⟨b, t⟩
      cases s <;> by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
        simp [pgl2WeylGrp, pgl2Kappa, boolGrp, ha, hb] <;> omega
    · rintro ⟨a, s⟩ ⟨b, t⟩ x
      cases s <;> cases t <;> simp [pgl2WeylGrp, pgl2Act] <;> omega
    · rintro ⟨a, s⟩ h
      have e := h 0 rfl
      cases s <;> simp [pgl2Act] at e <;> simp [pgl2Kappa, show a = 0 by omega]
    · intro b
      cases b
      · exact ⟨(0, true), by rintro _ rfl; decide, rfl⟩
      · exact ⟨(1, false), by rintro _ rfl; decide, rfl⟩
    · refine ⟨by decide, ?_⟩
      intro b
      cases b
      · exact ⟨(0, true), by rintro _ rfl; decide, rfl⟩
      · exact ⟨(3, false), by rintro _ rfl; decide, rfl⟩
    · rintro ⟨a, s⟩ h
      have h0 := h 0 (Or.inl rfl)
      have h2 := h 2 (Or.inr (Or.inl rfl))
      cases s <;> simp [pgl2Act] at h0 h2
      · omega
      · simp [pgl2WeylGrp, show a = 0 by omega]
    · refine ⟨?_, rfl, fun h => (by decide : pgl2Act (2, false) 0 ≠ 0) (h 0 (Or.inl rfl))⟩
      intro x
      simp [pgl2Act, pgl2TwoAlcoves]
      omega
  · simp only [funext_iff, SetStab, barySupport]
    decide +kernel
