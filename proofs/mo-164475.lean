import OMAStatements.S_mo_164475
import Mathlib
/-- Elementary group-action bookkeeping (cancellation in the custom groups, conjugating fixers by translations, AlcoveParabolic splits fixers of the semidirect product); Fin n index arithmetic for the cyclic actions; explicit checks for PGL2/PGL4. -/
theorem OMA.solution : type_of% @OMA.S_mo_164475.main := by
  open OMA.S_mo_164475 in
  -- generic group lemmas
  have inv_one : ∀ {G : Type} (g : GrpData G), g.inv g.one = g.one := by
    intro G g
    calc g.inv g.one = g.mul (g.inv g.one) g.one := (g.mul_one _).symm
      _ = g.one := g.inv_mul _
  have eq_of_inv_mul : ∀ {G : Type} (g : GrpData G) (a b : G), g.mul (g.inv a) b = g.one → a = b := by
    intro G g a b h
    calc a = g.mul a g.one := (g.mul_one a).symm
      _ = g.mul a (g.mul (g.inv a) b) := by rw [h]
      _ = g.mul (g.mul a (g.inv a)) b := (g.mul_assoc _ _ _).symm
      _ = b := by rw [g.mul_inv, g.one_mul]
  have inv_mul_iff : ∀ {G : Type} (g : GrpData G) (a b : G), g.mul (g.inv a) b = g.one ↔ a = b :=
    fun g a b => ⟨eq_of_inv_mul g a b, fun h => h ▸ g.inv_mul a⟩
  have eq_inv_of_mul : ∀ {G : Type} (g : GrpData G) (x y : G), g.mul x y = g.one → x = g.inv y := by
    intro G g x y h
    calc x = g.mul x g.one := (g.mul_one x).symm
      _ = g.mul x (g.mul y (g.inv y)) := by rw [g.mul_inv]
      _ = g.mul (g.mul x y) (g.inv y) := (g.mul_assoc _ _ _).symm
      _ = g.inv y := by rw [h, g.one_mul]
  have hom_one : ∀ {G H : Type} (gG : GrpData G) (gH : GrpData H) (f : G → H), GrpHom gG gH f →
      f gG.one = gH.one := by
    intro G H gG gH f hf
    have h := hf.map_mul gG.one gG.one
    rw [gG.one_mul] at h
    have h2 : gH.mul (gH.inv (f gG.one)) (f gG.one) =
        gH.mul (gH.inv (f gG.one)) (gH.mul (f gG.one) (f gG.one)) := by rw [← h]
    rw [gH.inv_mul, ← gH.mul_assoc, gH.inv_mul, gH.one_mul] at h2
    exact h2.symm
  have hom_inv : ∀ {G H : Type} (gG : GrpData G) (gH : GrpData H) (f : G → H), GrpHom gG gH f →
      ∀ a, f (gG.inv a) = gH.inv (f a) := by
    intro G H gG gH f hf a
    apply eq_inv_of_mul gH
    rw [← hf.map_mul, gG.inv_mul, hom_one gG gH f hf]
  have act_inv : ∀ {G B : Type} (gG : GrpData G) (act : G → B → B), GrpAct gG act →
      ∀ g x, act g x = x → act (gG.inv g) x = x := by
    intro G B gG act ha g x h
    calc act (gG.inv g) x = act (gG.inv g) (act g x) := by rw [h]
      _ = x := by rw [← ha.act_mul, gG.inv_mul, ha.act_one]
  have fix_sub : ∀ {G B : Type} (gG : GrpData G) (act : G → B → B), GrpAct gG act →
      ∀ S : B → Prop, Subgrp gG (PointFix act S) := by
    intro G B gG act ha S
    exact ⟨fun x _ => ha.act_one x,
      fun {a b} h1 h2 x hx => by rw [ha.act_mul, h2 x hx, h1 x hx],
      fun {a} h x hx => act_inv gG act ha a x (h x hx)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G Ω B gG gΩ κ act G' N S hκ hact hG' hsurj
    intro kerG' GS GS0
    have hk1 := hom_one gG gΩ κ hκ
    have hki := hom_inv gG gΩ κ hκ
    have hfix := fix_sub gG act hact S
    have kmul : ∀ a b, κ (gG.mul (gG.inv a) b) = gΩ.one ↔ κ a = κ b := by
      intro a b; rw [hκ.map_mul, hki, inv_mul_iff]
    have hker : Subgrp gG kerG' :=
      ⟨⟨hG'.one_mem, hk1⟩,
        fun {a b} h1 h2 => ⟨hG'.mul_mem h1.1 h2.1, by
          show κ _ = _; rw [hκ.map_mul, h1.2, h2.2, gΩ.one_mul]⟩,
        fun {a} h => ⟨hG'.inv_mem h.1, by show κ _ = _; rw [hki, h.2, inv_one]⟩⟩
    have hGS0 : Subgrp gG GS0 :=
      ⟨⟨hfix.one_mem, hk1⟩,
        fun {a b} h1 h2 => ⟨hfix.mul_mem h1.1 h2.1, by
          show κ _ = _; rw [hκ.map_mul, h1.2, h2.2, gΩ.one_mul]⟩,
        fun {a} h => ⟨hfix.inv_mem h.1, by show κ _ = _; rw [hki, h.2, inv_one]⟩⟩
    have c1 : ∀ g1 g2, G' g1 → G' g2 → (SameCoset gG kerG' g1 g2 ↔ κ g1 = κ g2) := by
      intro g1 g2 h1 h2
      exact ⟨fun h => (kmul g1 g2).1 h.2,
        fun h => ⟨hG'.mul_mem (hG'.inv_mem h1) h2, (kmul g1 g2).2 h⟩⟩
    have c2 : ∀ g1 g2, GS g1 → GS g2 → (SameCoset gG GS0 g1 g2 ↔ κ g1 = κ g2) := by
      intro g1 g2 h1 h2
      exact ⟨fun h => (kmul g1 g2).1 h.2,
        fun h => ⟨hfix.mul_mem (hfix.inv_mem h1) h2, (kmul g1 g2).2 h⟩⟩
    refine ⟨hker, hfix, hGS0, c1, c2, ?_, ?_, ?_⟩
    · intro g _
      obtain ⟨g', hg', hκg'⟩ := hsurj (κ g)
      exact ⟨g', hg', hκg', fun h' hh' hκh' => (c1 g' h' hg' hh').2 (hκg'.trans hκh'.symm)⟩
    · intro g1 g2 g1' g2' h1 h2 h1' h2' e1 e2
      refine ⟨?_, by rw [hκ.map_mul, hκ.map_mul, e1, e2]⟩
      rw [c2 g1 g2 h1 h2, c1 g1' g2' h1' h2', e1, e2]
    · intro hN ω
      constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨n, p, hn, hnS, hp, rfl⟩ := hN g hg
        refine ⟨n, hn, hnS, ?_⟩
        rw [hκ.map_mul, hp.2, gΩ.mul_one]
      · rintro ⟨n, -, hn, rfl⟩
        exact ⟨n, hn, rfl⟩
  · intro W Ω A gW gΩ α hα act a0 gExt hact hpar
    have m2 : ∀ x y : W × Ω, (gExt.mul x y).2 = gΩ.mul x.2 y.2 := fun _ _ => rfl
    have i2 : ∀ x : W × Ω, (gExt.inv x).2 = gΩ.inv x.2 := fun _ => rfl
    have hsplit : ∀ w ω, gExt.mul (w, gΩ.one) (gW.one, ω) = (w, ω) := by
      intro w ω
      show (gW.mul w (α gΩ.one gW.one), gΩ.mul gΩ.one ω) = (w, ω)
      rw [hα.act_one, gW.mul_one, gΩ.one_mul]
    have hfix := fix_sub gExt act hact
    have split : ∀ S : A → Prop, (∀ x, S x → a0 x) → ∀ w ω,
        PointFix act S (w, ω) ↔ PointFix act S (w, gΩ.one) ∧ PointFix act S (gW.one, ω) := by
      intro S hS w ω
      constructor
      · intro h
        have hω : PointFix act S (gW.one, ω) := by
          intro x hx
          have hw := hpar.2 w (fun y => ∃ x, S x ∧ y = act (gW.one, ω) x)
            (by rintro y ⟨x, hx, rfl⟩; exact hpar.1 ω x (hS x hx))
            (by
              rintro y ⟨x, hx, rfl⟩
              rw [← hact.act_mul, hsplit, h x hx]; exact hS x hx)
            (act (gW.one, ω) x) ⟨x, hx, rfl⟩
          rw [← hact.act_mul, hsplit, h x hx] at hw
          exact hw.symm
        refine ⟨fun x hx => ?_, hω⟩
        have := h x hx
        rw [← hsplit, hact.act_mul, hω x hx] at this
        exact this
      · rintro ⟨h1, h2⟩ x hx
        rw [← hsplit, hact.act_mul, h2 x hx, h1 x hx]
    have orbit : ∀ S : A → Prop, (∀ x, S x → a0 x) → ∀ ω : Ω,
        (∃ x : W × Ω, PointFix act S x ∧ x.2 = ω) ↔ PointFix act S (gW.one, ω) := by
      intro S hS ω
      constructor
      · rintro ⟨⟨w, ω'⟩, hx, rfl⟩
        exact ((split S hS w ω').1 hx).2
      · intro h
        exact ⟨(gW.one, ω), h, rfl⟩
    refine ⟨fun S hS => ⟨split S hS, fun x y hx hy => ?_, orbit S hS⟩, ?_⟩
    · constructor
      · intro h
        have := h.2
        simp only [HomKer] at this
        rw [m2, i2, inv_mul_iff] at this
        exact this
      · intro h
        refine ⟨(hfix S).mul_mem ((hfix S).inv_mem hx) hy, ?_⟩
        show (gExt.mul (gExt.inv x) y).2 = gΩ.one
        rw [m2, i2, h, gΩ.inv_mul]
    · intro S w0 hS wS ω
      let g : W × Ω := (w0, gΩ.one)
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine (orbit S hS x.2).1 ⟨gExt.mul (gExt.mul (gExt.inv g) x) g, fun s hs => ?_, ?_⟩
        · have hz : wS (act g s) := by
            show S (act (gExt.inv g) (act g s))
            rw [← hact.act_mul, gExt.inv_mul, hact.act_one]; exact hs
          rw [hact.act_mul, hact.act_mul, hx _ hz, ← hact.act_mul, gExt.inv_mul, hact.act_one]
        · rw [m2, m2, i2]
          show gΩ.mul (gΩ.mul (gΩ.inv gΩ.one) x.2) gΩ.one = x.2
          rw [inv_one, gΩ.one_mul, gΩ.mul_one]
      · intro h
        refine ⟨gExt.mul (gExt.mul g (gW.one, ω)) (gExt.inv g), fun z hz => ?_, ?_⟩
        · have hz' : S (act (gExt.inv g) z) := hz
          rw [hact.act_mul, hact.act_mul, h _ hz', ← hact.act_mul, gExt.mul_inv, hact.act_one]
        · rw [m2, m2, i2]
          show gΩ.mul (gΩ.mul gΩ.one ω) (gΩ.inv gΩ.one) = ω
          rw [inv_one, gΩ.one_mul, gΩ.mul_one]
  · intro n hn
    haveI : NeZero n := ⟨by omega⟩
    have hsh : ∀ k (t : Fin n → Int), cycShift n hn k t = fun i => t (i - k) := by
      intro k t; funext i; simp only [cycShift]; congr 1
      apply Fin.ext
      rw [Fin.val_sub]
      show (i.1 + (n - k.1 % n)) % n = _
      rw [Nat.mod_eq_of_lt k.2, Nat.add_comm]
    have hva : ∀ k i, cycVertAct n hn k i = i + k := fun k i => Fin.ext rfl
    have hmul : ∀ a b, (cycGrp n hn).mul a b = a + b := fun a b => Fin.ext rfl
    have hone : (cycGrp n hn).one = 0 := Fin.ext rfl
    have h0 : ((0 : Fin n) : ℕ) = 0 := Fin.val_zero n
    refine ⟨⟨fun t => ?_, fun a b t => ?_⟩, ⟨fun x => ?_, fun a b x => ?_⟩, fun t k h => ?_,
      fun k => ?_, fun k h => ?_, fun h2 => ?_⟩
    · rw [hone, hsh]; funext i; simp
    · rw [hmul, hsh, hsh, hsh]; funext i; simp [sub_sub]
    · rw [hone, hva, add_zero]
    · rw [hmul, hva, hva, hva]; abel
    · intro x
      rw [hsh] at h
      have := congrFun h (x + k)
      simp only [add_sub_cancel_right] at this
      simp only [barySupport, hva, this]
    · rw [hsh]
    · rw [hsh] at h
      have := congrFun h k
      simp only [sub_self, h0, if_true] at this
      apply Fin.ext
      by_contra hk
      rw [if_neg hk] at this
      exact one_ne_zero this
    · intro tInt
      refine ⟨fun k x => ?_, fun k h => ?_⟩
      · simp only [barySupport, tInt]
        constructor <;> intro _ <;> split_ifs <;> norm_num
      · rw [hsh] at h
        have := congrFun h k
        simp only [tInt, sub_self, h0, if_true] at this
        apply Fin.ext
        by_contra hk
        rw [if_neg hk] at this
        norm_num at this
  · have kap : ∀ x : Int, pgl2Kappa (x, true) = decide (x % 2 ≠ 0) := fun _ => rfl
    refine ⟨⟨fun a b => ?_⟩, ⟨fun t => ?_, fun a b t => ?_⟩, fun w hw => ?_, fun b => ?_,
      ⟨by simp [pgl2Act], fun b => ?_⟩, fun w hw => ?_, ⟨?_, by decide, ?_⟩⟩
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      rcases Int.emod_two_eq_zero_or_one a1 with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b1 with hb | hb <;>
        cases a2 <;> simp [pgl2WeylGrp, boolGrp, pgl2Kappa, Int.add_emod, Int.sub_emod, ha, hb]
    · simp [pgl2WeylGrp, pgl2Act]
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      cases a2 <;> cases b2 <;> simp [pgl2WeylGrp, pgl2Act] <;> ring
    · obtain ⟨w1, w2⟩ := w
      have := hw 0 rfl
      cases w2 <;> simp [pgl2Act] at this <;> simp [pgl2Kappa, this]
    · cases b
      · exact ⟨(0, true), fun x hx => by simp [pgl2Act], rfl⟩
      · exact ⟨(1, false), fun x hx => by subst hx; simp [pgl2Act], by decide⟩
    · cases b
      · exact ⟨(0, true), fun x hx => by simp [pgl2Act], rfl⟩
      · exact ⟨(3, false), fun x hx => by subst hx; simp [pgl2Act], by decide⟩
    · obtain ⟨w1, w2⟩ := w
      have e0 := hw 0 (Or.inl rfl)
      have e2 := hw 2 (Or.inr (Or.inl rfl))
      cases w2 <;> simp [pgl2Act] at e0 e2
      · omega
      · simp [pgl2WeylGrp, e0]
    · intro x
      simp only [pgl2TwoAlcoves, pgl2Act]
      simp
      omega
    · intro h
      have := h 0 (Or.inl rfl)
      simp [pgl2Act] at this
  · dsimp only
    simp only [SetStab, barySupport]
    decide +kernel
