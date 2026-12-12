import OMAStatements.S_mo_155087
import Mathlib

-- Problem: mo-155087
-- Upstream: https://mathoverflow.net/questions/155087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_155087
open OMA.S_mo_155087
variable {p : ℕ} [Fact p.Prime]

def q (p : ℕ) (g : SL2Z) : ℤ := g.c / p

omit [Fact p.Prime] in
lemma qc {g : SL2Z} (h : InGamma0 p g) : g.c = (p : ℤ) * q p g :=
  (Int.mul_ediv_cancel' h).symm

lemma cz {g : SL2Z} (h : InGamma0 p g) : (g.c : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h

lemma ad {g : SL2Z} (h : InGamma0 p g) : (g.a : ZMod p) * g.d = 1 := by
  have e := congrArg (fun z : ℤ => (z : ZMod p)) g.det_eq
  simpa [cz h] using e

omit [Fact p.Prime] in
lemma prod {g h : SL2Z} (u : InGamma0 p g) (v : InGamma0 p h) :
    InGamma0 p (g.mul h) :=
  dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_right v _)

def f (p : ℕ) (g : SL2Z) : ZMod p := -(q p g : ZMod p) * g.d

lemma fm {g h : SL2Z} (u : InGamma0 p g) (v : InGamma0 p h) :
    f p (g.mul h) = (g.d : ZMod p)^2 * f p h + f p g := by
  have e : q p (g.mul h) = q p g * h.a + g.d * q p h := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast NeZero.ne p)
    rw [← qc (prod u v)]
    change g.c * h.a + g.d * h.c = _
    rw [qc u, qc v]
    ring
  unfold f
  rw [e]
  simp only [SL2Z.mul, Int.cast_add, Int.cast_mul, cz u]
  linear_combination -(q p g : ZMod p) * g.d * ad v

lemma coset {g h : SL2Z} (u : InGamma0 p g) (v : InGamma0 p h) :
    InGamma0 (p*p) (g.inv.mul h) ↔ f p g = f p h := by
  change (↑(p*p : ℕ) : ℤ) ∣ -g.c * h.a + g.a * h.c ↔ _
  rw [Nat.cast_mul, qc u, qc v, show -((p : ℤ)*q p g)*h.a + g.a*(p*q p h) =
    p * (-q p g*h.a + g.a*q p h) by ring,
    mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by exact_mod_cast NeZero.ne p),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  unfold f
  constructor
  · intro e
    linear_combination (g.d : ZMod p)*h.d*e + (q p g : ZMod p)*g.d*ad v -
      (q p h : ZMod p)*h.d*ad u
  · intro e
    linear_combination (g.a : ZMod p)*h.a*e + (q p g : ZMod p)*h.a*ad u -
      (q p h : ZMod p)*g.a*ad v

omit [Fact p.Prime] in
lemma rep (x : ZMod p) : InGamma0 p (leftCosetRep p x) := by
  exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _

lemma fr (x : ZMod p) : f p (leftCosetRep p x) = x := by
  unfold f q
  simp only [leftCosetRep]
  rw [show -(p : ℤ) * (x.val : ℤ) = p * -(x.val : ℤ) by ring, Int.mul_ediv_cancel_left _ (show (p : ℤ) ≠ 0 by exact_mod_cast NeZero.ne p)]
  simp

omit [Fact p.Prime] in
lemma extA {g h : AGL1 p} (a : g.scale = h.scale) (b : g.shift = h.shift) : g = h := by
  cases g
  cases h
  simp_all

lemma extAct {g h : AGL1 p} (e : ∀ x, g.act x = h.act x) : g = h := by
  have b : g.shift = h.shift := by simpa [AGL1.act] using e 0
  apply extA _ b
  apply Units.ext
  simpa [AGL1.act, b] using e 1

noncomputable def phi (p : ℕ) [Fact p.Prime] (g : SL2Z) : AGL1 p :=
  open Classical in
  if u : InGamma0 p g then
    ⟨(⟨g.d, g.a, by rw [mul_comm, ad u], ad u⟩ : (ZMod p)ˣ)^2, f p g⟩
  else AGL1.one p

lemma act {g : SL2Z} (u : InGamma0 p g) (x : ZMod p) :
    (phi p g).act x = (g.d : ZMod p)^2*x + f p g := by
  simp [phi, u, AGL1.act]

omit [Fact p.Prime] in
lemma commScale (g h : AGL1 p) : (g.comm h).scale = 1 := by
  simp only [AGL1.comm, AGL1.mul, AGL1.inv]
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, one_mul]

def U (x : ZMod 5) : SL2F5 := ⟨1,x,0,1,by ring⟩
def L (x : ZMod 5) : SL2F5 := ⟨1,0,x,1,by ring⟩
def D : SL2F5 := ⟨2,0,0,3,by decide⟩

lemma extF {g h : SL2F5} (a : g.a = h.a) (b : g.b = h.b)
    (c : g.c = h.c) (d : g.d = h.d) : g = h := by
  cases g
  cases h
  simp_all

lemma perfect (H : SL2F5 → Prop) (comm : ∀ g h, H (SL2F5.comm g h))
    (mul : ∀ g h, H g → H h → H (SL2F5.mul g h)) (g : SL2F5) : H g := by
  have up (x : ZMod 5) : H (U x) := by
    have e : D.comm (U (2*x)) = U x := by
      apply extF <;> revert x <;> decide
    rw [← e]
    apply comm
  have low (x : ZMod 5) : H (L x) := by
    have e : D.comm (L (2*x)) = L x := by
      apply extF <;> revert x <;> decide
    rw [← e]
    apply comm
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz (h : SL2F5) (hc : h.c ≠ 0) : H h := by
    have e : ((U ((h.a-1)/h.c)).mul (L h.c)).mul (U ((h.d-1)/h.c)) = h := by
      apply extF <;> simp [U, L, SL2F5.mul] <;> field_simp <;>
        first | ring1 | linear_combination h.det_eq
    rw [← e]
    exact mul _ _ (mul _ _ (up _) (low _)) (up _)
  by_cases hc : g.c = 0
  · have ha : g.a ≠ 0 := by
      intro h
      exact zero_ne_one (α := ZMod 5) (by simpa [hc, h] using g.det_eq)
    have e : (L (-1)).mul ((L 1).mul g) = g := by
      apply extF <;> simp [L, SL2F5.mul]
    rw [← e]
    exact mul _ _ (low _) (nz _ (by simp [SL2F5.mul, L, hc, ha]))
  exact nz g hc

end OMA.Aux_mo_155087

open OMA.S_mo_155087 OMA.Aux_mo_155087

theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  refine ⟨?_, ?_, ?_, ⟨⟨D, ?_⟩, perfect⟩, ?_⟩
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨rep, fun g u => ⟨f p g, ?_, ?_⟩⟩
    · exact (coset (rep _) u).mpr (fr _)
    · intro x hx
      exact (fr x).symm.trans ((coset (rep x) u).mp hx)
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨phi p, ?_, ?_, ?_, ?_⟩
    · apply extAct
      intro x
      rw [act (show InGamma0 p SL2Z.one from dvd_zero _)]
      simp [SL2Z.one, f, q, AGL1.one, AGL1.act]
    · intro g h u v
      apply extAct
      intro x
      rw [show (AGL1.mul (phi p g) (phi p h)).act x = (phi p g).act ((phi p h).act x) by simp [AGL1.mul, AGL1.act]; ring]
      rw [act (prod u v), act u, act v, fm u v]
      simp only [SL2Z.mul, Int.cast_add, Int.cast_mul, cz u]
      ring
    · intro g u x
      rw [coset (rep _) (prod u (rep x)), fr, act u, fm u (rep x), fr]
    · intro g u
      constructor
      · intro e h v
        rw [coset v (prod u v), fm u v, ← act u, e]
        simp [AGL1.act, AGL1.one]
      · intro e
        apply extAct
        intro x
        have a := (coset (rep x) (prod u (rep x))).mp (e _ (rep x))
        rw [fm u (rep x), fr] at a
        rw [act u, ← a]
        simp [AGL1.one, AGL1.act]
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨commScale, ?_, ?_⟩
    · intro g h i j
      apply extA (commScale _ _)
      generalize ea : g.comm h = a
      generalize eb : i.comm j = b
      have ha := commScale g h
      have hb := commScale i j
      rw [ea] at ha
      rw [eb] at hb
      simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one, ha, hb]
      ring
    · let e : AGL1 p ≃ ZMod p × (ZMod p)ˣ :=
        ⟨fun g => (g.shift,g.scale), fun z => ⟨z.2,z.1⟩, by intro g; rfl, by intro z; rfl⟩
      let k := e.trans (Fintype.equivFinOfCardEq (n := p*(p-1))
        (by rw [Fintype.card_prod, Fintype.card_units, ZMod.card]))
      exact ⟨k, k.bijective⟩
  · intro e
    exact (by decide : D.a ≠ SL2F5.one.a) (congrArg SL2F5.a e)
  · intro p hp
    by_cases h : p ≤ 13
    · interval_cases p <;> revert hp <;> decide
    unfold genusX0Prime
    split_ifs <;> omega
