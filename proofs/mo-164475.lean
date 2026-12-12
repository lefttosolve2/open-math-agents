import OMAStatements.S_mo_164475
import Mathlib

/-!
All parts are elementary. Part 1: group-theoretic bookkeeping (kappa is a homomorphism, so
kappa(1) = 1 and kappa(g^-1) = kappa(g)^-1; pointwise fixers are subgroups). Part 2: write
(w, om) = (w, 1)(1, om); the parabolic property applied to the image of S under (1, om)
shows (1, om) fixes S. Conjugation by (w0, 1) handles translates. Part 3: index arithmetic
modulo n. Parts 4 and 5: explicit computations (omega, decide).
-/

open OMA.S_mo_164475 in
theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  have gInvMulEq : ∀ {G : Type} (g : GrpData G) (x y : G),
      g.mul (g.inv x) y = g.one → x = y := by
    intro G g x y h
    calc x = g.mul x (g.mul (g.inv x) y) := by rw [h, g.mul_one]
      _ = y := by rw [← g.mul_assoc, g.mul_inv, g.one_mul]
  have gLeftInv : ∀ {G : Type} (g : GrpData G) (x y : G), g.mul y x = g.one → y = g.inv x := by
    intro G g x y h
    calc y = g.mul y (g.mul x (g.inv x)) := by rw [g.mul_inv, g.mul_one]
      _ = g.inv x := by rw [← g.mul_assoc, h, g.one_mul]
  have gInvOne : ∀ {G : Type} (g : GrpData G), g.inv g.one = g.one := by
    intro G g
    have h := g.inv_mul g.one
    rw [g.mul_one] at h
    exact h
  have fixInv : ∀ {G B : Type} (g : GrpData G) (act : G → B → B), GrpAct g act →
      ∀ a x, act a x = x → act (g.inv a) x = x := by
    intro G B g act hact a x h
    calc act (g.inv a) x = act (g.inv a) (act a x) := by rw [h]
      _ = x := by rw [← hact.act_mul, g.inv_mul, hact.act_one]
  have fixSub : ∀ {G B : Type} (g : GrpData G) (act : G → B → B) (S : B → Prop),
      GrpAct g act → Subgrp g (PointFix act S) := by
    intro G B g act S hact
    exact ⟨fun x _ => hact.act_one x,
      fun {a b} ha hb x hx => by rw [hact.act_mul, hb x hx, ha x hx],
      fun {a} ha x hx => fixInv g act hact a x (ha x hx)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj
    dsimp only
    have hom1 : κ gG.one = gΩ.one := by
      have h := hκ.map_mul gG.one gG.one
      rw [gG.one_mul] at h
      calc κ gG.one = gΩ.mul (gΩ.mul (gΩ.inv (κ gG.one)) (κ gG.one)) (κ gG.one) := by
            rw [gΩ.inv_mul, gΩ.one_mul]
        _ = gΩ.one := by rw [gΩ.mul_assoc, ← h, gΩ.inv_mul]
    have homInv : ∀ a, κ (gG.inv a) = gΩ.inv (κ a) := fun a =>
      gLeftInv gΩ _ _ (by rw [← hκ.map_mul, gG.inv_mul, hom1])
    have coset : ∀ a b, κ (gG.mul (gG.inv a) b) = gΩ.one ↔ κ a = κ b := by
      intro a b
      rw [hκ.map_mul, homInv]
      constructor
      · exact gInvMulEq gΩ _ _
      · intro h
        rw [h, gΩ.inv_mul]
    have subGS := fixSub gG act S hact
    have subKer : Subgrp gG (fun g => G' g ∧ HomKer gΩ κ g) := by
      refine ⟨⟨hG'.one_mem, hom1⟩, fun {a b} ha hb => ⟨hG'.mul_mem ha.1 hb.1, ?_⟩,
        fun {a} ha => ⟨hG'.inv_mem ha.1, ?_⟩⟩
      · have h1 : κ a = gΩ.one := ha.2
        have h2 : κ b = gΩ.one := hb.2
        show κ (gG.mul a b) = gΩ.one
        rw [hκ.map_mul, h1, h2, gΩ.one_mul]
      · have h1 : κ a = gΩ.one := ha.2
        show κ (gG.inv a) = gΩ.one
        rw [homInv, h1, gInvOne gΩ]
    have subGS0 : Subgrp gG (Parahoric gΩ κ act S) := by
      refine ⟨⟨subGS.one_mem, hom1⟩, fun {a b} ha hb => ⟨subGS.mul_mem ha.1 hb.1, ?_⟩,
        fun {a} ha => ⟨subGS.inv_mem ha.1, ?_⟩⟩
      · have h1 : κ a = gΩ.one := ha.2
        have h2 : κ b = gΩ.one := hb.2
        show κ (gG.mul a b) = gΩ.one
        rw [hκ.map_mul, h1, h2, gΩ.one_mul]
      · have h1 : κ a = gΩ.one := ha.2
        show κ (gG.inv a) = gΩ.one
        rw [homInv, h1, gInvOne gΩ]
    have c4 : ∀ g1 g2, G' g1 → G' g2 →
        (SameCoset gG (fun g => G' g ∧ HomKer gΩ κ g) g1 g2 ↔ κ g1 = κ g2) := by
      intro g1 g2 h1 h2
      constructor
      · intro h
        exact (coset g1 g2).1 h.2
      · intro h
        exact ⟨hG'.mul_mem (hG'.inv_mem h1) h2, (coset g1 g2).2 h⟩
    have c5 : ∀ g1 g2, PointFix act S g1 → PointFix act S g2 →
        (SameCoset gG (Parahoric gΩ κ act S) g1 g2 ↔ κ g1 = κ g2) := by
      intro g1 g2 h1 h2
      constructor
      · intro h
        exact (coset g1 g2).1 h.2
      · intro h
        exact ⟨subGS.mul_mem (subGS.inv_mem h1) h2, (coset g1 g2).2 h⟩
    refine ⟨subKer, subGS, subGS0, c4, c5, ?_, ?_, ?_⟩
    · intro g _
      obtain ⟨g', hg', he⟩ := hsurj (κ g)
      exact ⟨g', hg', he, fun h' hh' he' => (c4 g' h' hg' hh').2 (he.trans he'.symm)⟩
    · intro g1 g2 g1' g2' h1 h2 h1' h2' e1 e2
      refine ⟨(c5 g1 g2 h1 h2).trans (Iff.trans ?_ (c4 g1' g2' h1' h2').symm), ?_⟩
      · rw [e1, e2]
      · rw [hκ.map_mul, hκ.map_mul, e1, e2]
    · intro hN ω
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨n, p, hn, hnS, hp, rfl⟩ := hN g hg
        refine ⟨n, hn, hnS, ?_⟩
        have hp2 : κ p = gΩ.one := hp.2
        rw [hκ.map_mul, hp2, gΩ.mul_one]
      · rintro ⟨n, _, hnS, rfl⟩
        exact ⟨n, hnS, rfl⟩
  · intro W Ω A gW gΩ α hα act a0
    dsimp only
    intro hact hpar
    have hdec : ∀ w ω, (semidirectGrp gW gΩ α hα).mul (w, gΩ.one) (gW.one, ω) = (w, ω) := by
      intro w ω
      apply Prod.ext
      · show gW.mul w (α gΩ.one gW.one) = w
        rw [hα.act_one, gW.mul_one]
      · show gΩ.mul gΩ.one ω = ω
        exact gΩ.one_mul ω
    have hcomp : ∀ w ω x, act (w, gΩ.one) (act (gW.one, ω) x) = act (w, ω) x := by
      intro w ω x
      rw [← hact.act_mul, hdec]
    have hsplit : ∀ S : A → Prop, (∀ x, S x → a0 x) → ∀ w ω,
        (PointFix act S (w, ω) ↔ PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω)) := by
      intro S hS w ω
      constructor
      · intro h
        have hfixω : ∀ x, S x → act (gW.one, ω) x = x := by
          intro x hx
          have := hpar.2 w (fun y => ∃ z, S z ∧ y = act (gW.one, ω) z)
            (by
              rintro y ⟨z, hz, rfl⟩
              exact hpar.1 ω z (hS z hz))
            (by
              rintro y ⟨z, hz, rfl⟩
              rw [hcomp, h z hz]
              exact hS z hz)
            (act (gW.one, ω) x) ⟨x, hx, rfl⟩
          rw [hcomp, h x hx] at this
          exact this.symm
        refine ⟨fun x hx => ?_, hfixω⟩
        have := hcomp w ω x
        rw [hfixω x hx, h x hx] at this
        exact this
      · rintro ⟨h1, h2⟩ x hx
        rw [← hdec w ω, hact.act_mul, h2 x hx, h1 x hx]
    refine ⟨fun S hS => ⟨hsplit S hS, ?_, ?_⟩, ?_⟩
    · intro x y hx hy
      unfold OMA.S_mo_164475.SameCoset OMA.S_mo_164475.Parahoric OMA.S_mo_164475.HomKer
      constructor
      · intro h
        exact gInvMulEq gΩ _ _ h.2
      · intro h
        refine ⟨fun z hz => ?_, ?_⟩
        · rw [hact.act_mul, hy z hz, fixInv _ act hact x z (hx z hz)]
        · show gΩ.mul (gΩ.inv x.2) y.2 = gΩ.one
          rw [h, gΩ.inv_mul]
    · intro ω
      constructor
      · rintro ⟨⟨w, ω'⟩, hx, rfl⟩
        exact ((hsplit S hS w ω').1 hx).2
      · intro h
        exact ⟨(gW.one, ω), h, rfl⟩
    · intro S w0 hS ω
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hy : PointFix act S ((semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).mul
            ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)) x) (w0, gΩ.one)) := by
          intro z hz
          have hz' : translateSet (semidirectGrp gW gΩ α hα) act (w0, gΩ.one) S
              (act (w0, gΩ.one) z) := by
            show S (act ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)) (act (w0, gΩ.one) z))
            rw [← hact.act_mul, (semidirectGrp gW gΩ α hα).inv_mul, hact.act_one]
            exact hz
          rw [hact.act_mul, hact.act_mul, hx _ hz', ← hact.act_mul,
            (semidirectGrp gW gΩ α hα).inv_mul, hact.act_one]
        have h2 := ((hsplit S hS ((semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).mul
            ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)) x) (w0, gΩ.one)).1
          ((semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).mul
            ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)) x) (w0, gΩ.one)).2).1 hy).2
        have e : ((semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).mul
            ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)) x) (w0, gΩ.one)).2 = x.2 := by
          show gΩ.mul (gΩ.mul (gΩ.inv gΩ.one) x.2) gΩ.one = x.2
          rw [gInvOne gΩ, gΩ.one_mul, gΩ.mul_one]
        rw [e] at h2
        exact h2
      · intro h
        refine ⟨(semidirectGrp gW gΩ α hα).mul ((semidirectGrp gW gΩ α hα).mul (w0, gΩ.one)
          (gW.one, ω)) ((semidirectGrp gW gΩ α hα).inv (w0, gΩ.one)), ?_, ?_⟩
        · intro z hz
          rw [hact.act_mul, hact.act_mul, h _ hz, ← hact.act_mul,
            (semidirectGrp gW gΩ α hα).mul_inv, hact.act_one]
        · show gΩ.mul (gΩ.mul gΩ.one ω) (gΩ.inv gΩ.one) = ω
          rw [gInvOne gΩ, gΩ.one_mul, gΩ.mul_one]
  · intro n hn
    have idxMul : ∀ i a b : ℕ, i < n → a < n → b < n →
        (i + (n - (a + b) % n % n)) % n = ((i + (n - a % n)) % n + (n - b % n)) % n := by
      intro i a b hi ha hb
      rw [Nat.mod_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_add_mod]
      by_cases h : a + b < n
      · rw [Nat.mod_eq_of_lt h]
        have e : i + (n - a) + (n - b) = i + (n - (a + b)) + n := by omega
        rw [e, Nat.add_mod_right]
      · have e1 : (a + b) % n = a + b - n := by
          rw [Nat.mod_eq_sub_mod (show a + b ≥ n by omega),
            Nat.mod_eq_of_lt (show a + b - n < n by omega)]
        rw [e1]
        congr 1
        omega
    have hidxK : ∀ k : Fin n, (k.1 + (n - k.1 % n)) % n = 0 := by
      intro k
      rw [Nat.mod_eq_of_lt k.2, Nat.add_sub_of_le k.2.le, Nat.mod_self]
    have actS : GrpAct (cycGrp n hn) (cycShift n hn) := by
      constructor
      · intro t
        funext i
        show t ⟨(i.1 + (n - 0 % n)) % n, Nat.mod_lt _ hn⟩ = t i
        congr 1
        apply Fin.ext
        show (i.1 + (n - 0 % n)) % n = i.1
        rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · intro a b t
        funext i
        show t ⟨(i.1 + (n - ((a.1 + b.1) % n) % n)) % n, Nat.mod_lt _ hn⟩ =
          t ⟨((i.1 + (n - a.1 % n)) % n + (n - b.1 % n)) % n, Nat.mod_lt _ hn⟩
        congr 1
        apply Fin.ext
        exact idxMul i.1 a.1 b.1 i.2 a.2 b.2
    have actV : GrpAct (cycGrp n hn) (cycVertAct n hn) := by
      constructor
      · intro i
        apply Fin.ext
        show (i.1 + 0) % n = i.1
        rw [Nat.add_zero, Nat.mod_eq_of_lt i.2]
      · intro a b i
        apply Fin.ext
        show (i.1 + (a.1 + b.1) % n) % n = ((i.1 + b.1) % n + a.1) % n
        rw [Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1
        omega
    have fixIdx : ∀ (t : Fin n → ℤ) (k : Fin n), cycShift n hn k t = t → ∀ x : Fin n,
        t x = t ⟨(x.1 + k.1) % n, Nat.mod_lt _ hn⟩ := by
      intro t k h x
      have hk := k.2
      have hidx : ((x.1 + k.1) % n + (n - k.1 % n)) % n = x.1 := by
        rw [Nat.mod_eq_of_lt k.2, Nat.mod_add_mod]
        have e : x.1 + k.1 + (n - k.1) = x.1 + n := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      have e1 : t x = cycShift n hn k t ⟨(x.1 + k.1) % n, Nat.mod_lt _ hn⟩ := by
        show t x = t ⟨((x.1 + k.1) % n + (n - k.1 % n)) % n, Nat.mod_lt _ hn⟩
        congr 1
        exact Fin.ext hidx.symm
      rw [e1, h]
    refine ⟨actS, actV, ?_, fun k => rfl, ?_, ?_⟩
    · intro t k h x
      show 0 < t x ↔ 0 < t ⟨(x.1 + k.1) % n, Nat.mod_lt _ hn⟩
      rw [← fixIdx t k h x]
    · intro k h
      apply Fin.ext
      show k.1 = 0
      by_contra hk
      have e := congrFun h k
      change (if (k.1 + (n - k.1 % n)) % n = 0 then (1 : ℤ) else 0) =
        (if k.1 = 0 then 1 else 0) at e
      rw [hidxK k, if_neg hk, if_pos rfl] at e
      omega
    · intro _
      dsimp only
      have pos : ∀ y : Fin n, (0 : ℤ) < (if y.1 = 0 then 2 else 1) := by
        intro y
        split <;> norm_num
      refine ⟨fun k x => ⟨fun _ => pos _, fun _ => pos _⟩, ?_⟩
      intro k h
      apply Fin.ext
      show k.1 = 0
      by_contra hk
      have e := congrFun h k
      change (if (k.1 + (n - k.1 % n)) % n = 0 then (2 : ℤ) else 1) =
        (if k.1 = 0 then 2 else 1) at e
      rw [hidxK k, if_neg hk, if_pos rfl] at e
      omega
  · have kAdd : ∀ x y : ℤ,
        decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0)) := by
      intro x y
      by_cases hq : x % 2 = 0 <;> by_cases hr : y % 2 = 0 <;> simp [hq, hr] <;> omega
    have kSub : ∀ x y : ℤ,
        decide ((x - y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0)) := by
      intro x y
      by_cases hq : x % 2 = 0 <;> by_cases hr : y % 2 = 0 <;> simp [hq, hr] <;> omega
    refine ⟨⟨fun a b => ?_⟩, ?_, ?_, ?_, ⟨by decide, ?_⟩, ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      cases a2
      · exact kSub a1 b1
      · exact kAdd a1 b1
    · constructor
      · intro x
        show x + 2 * 0 = x
        omega
      · intro a b x
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        cases a2 <;> cases b2
        · show x + 2 * (a1 - b1) = 2 * a1 - (2 * b1 - x)
          omega
        · show 2 * (a1 - b1) - x = 2 * a1 - (x + 2 * b1)
          omega
        · show 2 * (a1 + b1) - x = 2 * b1 - x + 2 * a1
          omega
        · show x + 2 * (a1 + b1) = x + 2 * b1 + 2 * a1
          omega
    · intro w h
      obtain ⟨w1, w2⟩ := w
      have e := h 0 rfl
      cases w2
      · change 2 * w1 - 0 = 0 at e
        have hw : w1 = 0 := by omega
        subst hw
        decide
      · change 0 + 2 * w1 = 0 at e
        have hw : w1 = 0 := by omega
        subst hw
        decide
    · intro b
      cases b
      · refine ⟨(0, true), fun x _ => ?_, by decide⟩
        show x + 2 * 0 = x
        omega
      · refine ⟨(1, false), fun x hx => ?_, by decide⟩
        change x = 1 at hx
        show 2 * 1 - x = x
        omega
    · intro b
      cases b
      · refine ⟨(0, true), fun x _ => ?_, by decide⟩
        show x + 2 * 0 = x
        omega
      · refine ⟨(3, false), fun x hx => ?_, by decide⟩
        change x = 3 at hx
        show 2 * 3 - x = x
        omega
    · intro w h
      obtain ⟨w1, w2⟩ := w
      have e0 := h 0 (Or.inl rfl)
      have e2 := h 2 (Or.inr (Or.inl rfl))
      cases w2
      · change 2 * w1 - 0 = 0 at e0
        change 2 * w1 - 2 = 2 at e2
        exfalso
        omega
      · change 0 + 2 * w1 = 0 at e0
        have hw : w1 = 0 := by omega
        subst hw
        rfl
    · refine ⟨fun x => ?_, by decide, fun h => ?_⟩
      · show (x = 0 ∨ x = 2 ∨ x = 4) ↔ (2 * 2 - x = 0 ∨ 2 * 2 - x = 2 ∨ 2 * 2 - x = 4)
        omega
      · have e := h 0 (Or.inl rfl)
        change 2 * 2 - 0 = 0 at e
        omega
  · dsimp only
    unfold OMA.S_mo_164475.SetStab OMA.S_mo_164475.barySupport
    decide +kernel
