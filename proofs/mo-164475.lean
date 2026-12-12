import OMAStatements.S_mo_164475
import Mathlib

-- Problem: mo-164475
-- Upstream: https://mathoverflow.net/questions/164475
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_164475
namespace OMA.Aux_mo_164475

variable {G D B : Type} {g : GrpData G} {d : GrpData D}
  {f : G → D} {a : G → B → B} {H : G → Prop}

lemma fixSub (ha : GrpAct g a) (S : B → Prop) : Subgrp g (PointFix a S) where
  one_mem x _ := ha.act_one x
  mul_mem := by
    intro u v hu hv x hx
    rw [ha.act_mul, hv x hx, hu x hx]
  inv_mem := by
    intro u hu x hx
    calc
      _ = a (g.inv u) (a u x) := congrArg _ (hu x hx).symm
      _ = x := by rw [← ha.act_mul, g.inv_mul, ha.act_one]

lemma unitMap (hf : GrpHom g d f) : f g.one = d.one := by
  have h := hf.map_mul g.one g.one
  rw [g.one_mul] at h
  have e := congrArg (d.mul (d.inv (f g.one))) h
  rw [d.inv_mul, ← d.mul_assoc, d.inv_mul, d.one_mul] at e
  exact e.symm

lemma kerSub (hf : GrpHom g d f) (h : Subgrp g H) :
    Subgrp g (fun x => H x ∧ HomKer d f x) := by
  refine ⟨⟨h.one_mem, unitMap hf⟩, ?_, ?_⟩
  · rintro u v ⟨hu, eu⟩ ⟨hv, ev⟩
    refine ⟨h.mul_mem hu hv, ?_⟩
    unfold HomKer at *
    rw [hf.map_mul, eu, d.one_mul, ev]
  · rintro u ⟨hu, eu⟩
    refine ⟨h.inv_mem hu, ?_⟩
    unfold HomKer at *
    have e := hf.map_mul (g.inv u) u
    rw [g.inv_mul, unitMap hf, eu, d.mul_one] at e
    exact e.symm

lemma cos (hf : GrpHom g d f) (h : Subgrp g H) {u v : G} (hu : H u) (hv : H v) :
    SameCoset g (fun x => H x ∧ HomKer d f x) u v ↔ f u = f v := by
  constructor
  · rintro ⟨_, e⟩
    unfold HomKer at e
    have t := hf.map_mul u (g.mul (g.inv u) v)
    rw [← g.mul_assoc, g.mul_inv, g.one_mul, e, d.mul_one] at t
    exact t.symm
  · intro e
    refine ⟨h.mul_mem (h.inv_mem hu) hv, ?_⟩
    unfold HomKer
    rw [hf.map_mul, ← e, ← hf.map_mul, g.inv_mul, unitMap hf]

lemma transport (ha : GrpAct g a) (u v : G) (S : B → Prop) :
    PointFix a (translateSet g a u S) v ↔
      PointFix a S (g.mul (g.inv u) (g.mul v u)) := by
  constructor
  · intro h x hx
    have hs : translateSet g a u S (a u x) := by
      unfold translateSet
      rwa [← ha.act_mul, g.inv_mul, ha.act_one]
    rw [ha.act_mul, ha.act_mul, h _ hs, ← ha.act_mul, g.inv_mul, ha.act_one]
  · intro h x hx
    have e := congrArg (a u) (h _ hx)
    simp only [← ha.act_mul, ← g.mul_assoc, g.mul_inv, g.one_mul,
      ha.act_one] at e
    rw [g.mul_assoc, g.mul_inv, g.mul_one] at e
    exact e

end OMA.Aux_mo_164475
open OMA.Aux_mo_164475

theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G D B g d f a H N S hf ha h sur
    let hs := fixSub ha S
    refine ⟨kerSub hf h, hs, kerSub hf hs, fun _ _ => cos hf h,
      fun _ _ => cos hf hs, ?_, ?_, ?_⟩
    · intro u _
      obtain ⟨v, hv, e⟩ := sur (f u)
      exact ⟨v, hv, e, fun w hw ew => (cos hf h hv hw).2 (e.trans ew.symm)⟩
    · intro u v x y hu hv hx hy ex ey
      exact ⟨(cos hf hs hu hv).trans (by rw [← ex, ← ey]; exact (cos hf h hx hy).symm),
        by rw [hf.map_mul, hf.map_mul, ex, ey]⟩
    · intro ns z
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨n, p, hn, fn', hp, rfl⟩ := ns u hu
        have ep : f p = d.one := hp.2
        exact ⟨n, hn, fn', by rw [hf.map_mul, ep, d.mul_one]⟩
      · rintro ⟨n, _, hn, e⟩
        exact ⟨n, hn, e⟩
  · intro W D A g d α hα a C E ha hc
    have proj : GrpHom E d Prod.snd := ⟨fun _ _ => rfl⟩
    have splitFix (S : A → Prop) (sub : ∀ x, S x → C x) (w : W) (z : D) :
        PointFix a S (w,z) ↔ PointFix a S (w,d.one) ∧ PointFix a S (g.one,z) := by
      have fac (x : A) : a (w,z) x = a (w,d.one) (a (g.one,z) x) := by
        rw [← ha.act_mul]
        simp only [E, semidirectGrp, hα.act_one, g.mul_one, d.one_mul]
      constructor
      · intro h
        have hz : PointFix a S (g.one,z) := by
          intro x hx
          have e := (fac x).symm.trans (h x hx)
          have t := hc.2 w (fun y => y = a (g.one,z) x)
            (by rintro _ rfl; exact hc.1 z x (sub x hx))
            (by rintro _ rfl; rw [e]; exact sub x hx) _ rfl
          exact t.symm.trans e
        refine ⟨?_, hz⟩
        intro x hx
        have e := h x hx
        rwa [fac, hz x hx] at e
      · rintro ⟨hw,hz⟩ x hx
        rw [fac, hz x hx, hw x hx]
    constructor
    · intro S sub
      refine ⟨splitFix S sub, fun _ _ => cos proj (fixSub ha S), ?_⟩
      intro z
      constructor
      · rintro ⟨⟨w,z⟩, h, rfl⟩
        exact ((splitFix S sub w z).1 h).2
      · exact fun h => ⟨_, h, rfl⟩
    · intro S w sub T z
      let u := (w,d.one)
      constructor
      · rintro ⟨v,h,rfl⟩
        have e := (transport ha u v S).1 h
        have b := ((splitFix S sub _ _).1 e).2
        simpa only [E, u, semidirectGrp, d.mul_one, ← d.mul_assoc, d.inv_mul,
          d.one_mul, show d.inv d.one = d.one by
            exact (d.mul_one _).symm.trans (d.inv_mul d.one)] using b
      · intro h
        refine ⟨E.mul u (E.mul (g.one,z) (E.inv u)), (transport ha u _ S).2 ?_, ?_⟩
        · rw [← E.mul_assoc, ← E.mul_assoc, E.inv_mul, E.one_mul,
            E.mul_assoc, E.inv_mul, E.mul_one]
          exact h
        · change d.mul d.one (d.mul z (d.inv d.one)) = z
          rw [d.one_mul, show d.inv d.one = d.one from
            (d.mul_one _).symm.trans (d.inv_mul d.one), d.mul_one]
  · intro n hn
    let g := cycGrp n hn
    have comm (i j : Fin n) : g.mul i j = g.mul j i := by
      apply Fin.ext
      exact congrArg (fun m => m % n) (Nat.add_comm i.val j.val)
    have shift (k : Fin n) (t : Fin n → Int) (i : Fin n) :
        cycShift n hn k t i = t (g.mul i (g.inv k)) := by
      apply congrArg t
      apply Fin.ext
      dsimp [g, cycGrp]
      rw [Nat.add_mod_mod]
    have eq (k : Fin n) (t : Fin n → Int) (h : cycShift n hn k t = t) (i : Fin n) :
        t i = t (g.mul i k) := by
      have e := congrFun h (g.mul i k)
      rwa [shift, g.mul_assoc, g.mul_inv, g.mul_one] at e
    have special (k : Fin n) (t : Fin n → Int) (h : cycShift n hn k t = t) :
        t ⟨0,hn⟩ = t k := by
      have e := eq k t h g.one
      rw [g.one_mul] at e
      exact e
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ => rfl, ?_, ?_⟩
    · intro t
      funext i
      change cycShift n hn g.one t i = _
      rw [shift, ← g.mul_one (g.inv g.one), g.inv_mul, g.mul_one]
    · intro k l t
      funext i
      change cycShift n hn (g.mul k l) t i = _
      rw [shift, shift, shift, g.mul_assoc]
      have e : g.inv (g.mul k l) = g.mul (g.inv k) (g.inv l) := by
        rw [comm (g.inv k)]
        symm
        calc
          _ = g.mul (g.mul (g.inv l) (g.inv k))
                (g.mul (g.mul k l) (g.inv (g.mul k l))) := by rw [g.mul_inv, g.mul_one]
          _ = _ := by
            rw [← g.mul_assoc, ← g.mul_assoc, g.mul_assoc (g.inv l), g.inv_mul,
              g.mul_one, g.inv_mul, g.one_mul]
      rw [e]
    · exact g.mul_one
    · intro k l i
      change g.mul i (g.mul k l) = g.mul (g.mul i l) k
      rw [comm k l, g.mul_assoc]
    · intro t k h i
      exact iff_of_eq (congrArg (fun x : Int => 0 < x) (eq k t h i))
    · intro k h
      have e := special k _ h
      apply Fin.ext
      by_cases hk : k.val = 0
      · exact hk
      · simp [hk] at e
    · intro _ t
      constructor
      · intro k i
        unfold barySupport
        dsimp [t]
        split <;> split <;> omega
      · intro k h
        have e := special k t h
        apply Fin.ext
        by_cases hk : k.val = 0
        · exact hk
        · simp [t, hk] at e
  · refine ⟨⟨?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_, rfl, ?_⟩
    · rintro ⟨m,s⟩ ⟨n,t⟩
      cases s <;> by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;>
        simp [pgl2Kappa, pgl2WeylGrp, boolGrp, hm, hn] <;> omega
    · intro x
      simp [pgl2Act, pgl2WeylGrp]
    · rintro ⟨m,s⟩ ⟨n,t⟩ x
      cases s <;> cases t <;> simp [pgl2Act, pgl2WeylGrp] <;> omega
    · rintro ⟨m,s⟩ h
      have e := h 0 rfl
      cases s <;> simp [pgl2Act, pgl2Kappa] at e ⊢ <;> omega
    · intro b
      cases b
      · exact ⟨(0,true), by rintro x (rfl : x = 1); rfl, rfl⟩
      · exact ⟨(1,false), by rintro x (rfl : x = 1); rfl, rfl⟩
    · intro b
      cases b
      · exact ⟨(0,true), by rintro x (rfl : x = 3); rfl, rfl⟩
      · exact ⟨(3,false), by rintro x (rfl : x = 3); rfl, rfl⟩
    · rintro ⟨m,s⟩ h
      have e := h 0 (Or.inl rfl)
      have f := h 4 (Or.inr (Or.inr rfl))
      cases s <;> simp [pgl2Act, pgl2WeylGrp] at e f ⊢ <;> omega
    · intro x
      simp [pgl2TwoAlcoves, pgl2Act]
      omega
    · intro h
      exact (by decide : pgl2Act (2,false) 0 ≠ 0) (h 0 (Or.inl rfl))
  · simp only [funext_iff, SetStab, barySupport]
    decide
