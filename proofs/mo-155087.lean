import OMAStatements.S_mo_155087
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

open OMA.S_mo_155087

namespace OMA.P_mo_155087

theorem affine_ext {p : ℕ} {g h : AGL1 p}
    (hs : (g.scale : ZMod p) = h.scale) (ht : g.shift = h.shift) : g = h := by
  have hu : g.scale = h.scale := Units.ext hs
  cases g
  cases h
  simp_all

def quotient (p : ℕ) (g : SL2Z) : ℤ := g.c / p

theorem factor {p : ℕ} {g : SL2Z} (h : InGamma0 p g) :
    g.c = (p : ℤ) * quotient p g := by
  simpa [quotient, mul_comm] using (Int.ediv_mul_cancel h).symm

section
variable {p : ℕ} [Fact p.Prime]

theorem prime_ne : (p : ℤ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem det_mod {g : SL2Z} (h : InGamma0 p g) :
    (g.a : ZMod p) * (g.d : ZMod p) = 1 := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd g.c p).2 h
  have hd := congrArg (fun z : ℤ => (z : ZMod p)) g.det_eq
  push_cast at hd
  simpa [hc] using hd

theorem twice_dvd (z : ℤ) :
    ((p * p : ℕ) : ℤ) ∣ (p : ℤ) * z ↔ (z : ZMod p) = 0 := by
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (prime_ne (p := p)),
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem action_test {g : SL2Z} (hg : InGamma0 p g) (x y : ZMod p) :
    InGamma0 (p * p) ((leftCosetRep p y).inv.mul (g.mul (leftCosetRep p x))) ↔
      y = (g.d : ZMod p)^2 * x - (quotient p g : ZMod p) * (g.d : ZMod p) := by
  have hc : ((leftCosetRep p y).inv.mul (g.mul (leftCosetRep p x))).c =
      (p : ℤ) * ((y.val : ℤ) * (g.a - g.b * (p : ℤ) * (x.val : ℤ)) +
        quotient p g - g.d * (x.val : ℤ)) := by
    simp only [leftCosetRep, SL2Z.inv, SL2Z.mul, factor hg]
    ring
  rw [InGamma0, hc, twice_dvd]
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  push_cast
  simp only [ZMod.natCast_self, mul_zero, zero_mul, sub_zero, ZMod.natCast_zmod_val]
  have hd := det_mod hg
  constructor <;> intro h
  · linear_combination (g.d : ZMod p) * h - y * hd
  · linear_combination (g.a : ZMod p) * h +
      ((g.d : ZMod p) * x - (quotient p g : ZMod p)) * hd

theorem rep_mem (x : ZMod p) : InGamma0 p (leftCosetRep p x) :=
  ⟨-(x.val : ℤ), by dsimp [leftCosetRep]; ring⟩

theorem mul_rep_zero (g : SL2Z) : g.mul (leftCosetRep p 0) = g := by
  cases g
  simp [SL2Z.mul, leftCosetRep]

theorem cosets (g : SL2Z) (hg : InGamma0 p g) :
    ∃! x : ZMod p, InGamma0 (p * p) ((leftCosetRep p x).inv.mul g) := by
  rw [← mul_rep_zero (p := p) g]
  simp only [action_test hg]
  exact ⟨_, rfl, fun _ h => h⟩

def phi (p : ℕ) [Fact p.Prime] (g : SL2Z) : AGL1 p where
  scale := if h : (g.d : ZMod p) = 0 then 1 else Units.mk0 ((g.d : ZMod p)^2) (pow_ne_zero _ h)
  shift := -(quotient p g : ZMod p) * (g.d : ZMod p)

theorem scale_phi {g : SL2Z} (hg : InGamma0 p g) :
    ((phi p g).scale : ZMod p) = (g.d : ZMod p)^2 := by
  have hd := det_mod hg
  have hn : (g.d : ZMod p) ≠ 0 := by intro h; simp [h] at hd
  simp [phi, hn]

theorem phi_one : phi p SL2Z.one = AGL1.one p := by
  apply affine_ext <;> simp [phi, SL2Z.one, AGL1.one, quotient]

theorem phi_mul {g h : SL2Z} (hg : InGamma0 p g) (hh : InGamma0 p h) :
    phi p (g.mul h) = (phi p g).mul (phi p h) := by
  have he : (g.mul h).c = (p : ℤ) * (quotient p g * h.a + g.d * quotient p h) := by
    simp only [SL2Z.mul, factor hg, factor hh]
    ring
  have hm : InGamma0 p (g.mul h) := ⟨_, he⟩
  have hq : quotient p (g.mul h) = quotient p g * h.a + g.d * quotient p h := by
    rw [quotient, he, Int.mul_ediv_cancel_left _ prime_ne]
  have hd : ((g.mul h).d : ZMod p) = (g.d : ZMod p) * (h.d : ZMod p) := by
    simp [SL2Z.mul, factor hg, ZMod.natCast_self]
  apply affine_ext
  · change ((phi p (g.mul h)).scale : ZMod p) =
      ((phi p g).scale : ZMod p) * ((phi p h).scale : ZMod p)
    rw [scale_phi hm, scale_phi hg, scale_phi hh, hd]
    ring
  · change -(quotient p (g.mul h) : ZMod p) * ((g.mul h).d : ZMod p) =
      ((phi p g).scale : ZMod p) * (-(quotient p h : ZMod p) * (h.d : ZMod p)) +
        -(quotient p g : ZMod p) * (g.d : ZMod p)
    rw [scale_phi hg, hq, hd]
    push_cast
    linear_combination -(quotient p g : ZMod p) * (g.d : ZMod p) * det_mod hh

theorem act_phi {g : SL2Z} (hg : InGamma0 p g) (x : ZMod p) :
    (phi p g).act x = (g.d : ZMod p)^2 * x - (quotient p g : ZMod p) * (g.d : ZMod p) := by
  change ((phi p g).scale : ZMod p) * x + -(quotient p g : ZMod p) * (g.d : ZMod p) = _
  rw [scale_phi hg]
  ring

theorem phi_kernel {g : SL2Z} (hg : InGamma0 p g) :
    phi p g = AGL1.one p ↔ ∀ h : SL2Z, InGamma0 p h →
      InGamma0 (p * p) (h.inv.mul (g.mul h)) := by
  constructor
  · intro e h hh
    have es := congrArg (fun f : AGL1 p => (f.scale : ZMod p)) e
    have et := congrArg (fun f : AGL1 p => f.shift) e
    change ((phi p g).scale : ZMod p) = 1 at es
    rw [scale_phi hg] at es
    change -(quotient p g : ZMod p) * (g.d : ZMod p) = 0 at et
    have hd := det_mod hg
    have eq : (quotient p g : ZMod p) = 0 := by
      linear_combination -(g.a : ZMod p) * et - (quotient p g : ZMod p) * hd
    have ea : (g.d : ZMod p) = (g.a : ZMod p) := by
      linear_combination (g.a : ZMod p) * es - (g.d : ZMod p) * hd
    have he : (h.inv.mul (g.mul h)).c = (p : ℤ) *
        (-(quotient p h) * (g.a * h.a + g.b * h.c) +
          h.a * (quotient p g * h.a + g.d * quotient p h)) := by
      simp only [SL2Z.mul, SL2Z.inv, factor hg, factor hh]
      ring
    rw [InGamma0, he, twice_dvd]
    push_cast
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd h.c p).2 hh
    simp only [hc, mul_zero, add_zero, eq, zero_mul, ea]
    ring
  · intro h
    have fix (x : ZMod p) : x = (phi p g).act x := by
      rw [act_phi hg]
      exact (action_test hg x x).1 (h _ (rep_mem x))
    have h0 := fix 0
    have h1 := fix 1
    simp only [AGL1.act, mul_zero, zero_add] at h0
    simp only [AGL1.act, mul_one, ← h0, add_zero] at h1
    exact affine_ext h1.symm h0.symm

end

theorem comm_scale {p : ℕ} (g h : AGL1 p) : (g.comm h).scale = 1 := by
  change (g.scale * h.scale) * (g.scale⁻¹ * h.scale⁻¹) = 1
  rw [mul_mul_mul_comm]
  simp

theorem double_comm {p : ℕ} (g h k l : AGL1 p) :
    (g.comm h).comm (k.comm l) = AGL1.one p := by
  have translations (u v : AGL1 p) (hu : u.scale = 1) (hv : v.scale = 1) :
      u.comm v = AGL1.one p := by
    obtain ⟨us, ut⟩ := u
    obtain ⟨vs, vt⟩ := v
    change us = 1 at hu
    change vs = 1 at hv
    subst us
    subst vs
    apply affine_ext
    · rw [comm_scale]
      rfl
    · simp [AGL1.comm, AGL1.mul, AGL1.inv, AGL1.one] <;> ring
  exact translations _ _ (comm_scale g h) (comm_scale k l)

theorem affine_card (p : ℕ) (hp : p.Prime) :
    ∃ e : AGL1 p ≃ Fin (p * (p - 1)), Function.Bijective e := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let e : AGL1 p ≃ ZMod p × (ZMod p)ˣ :=
    ⟨fun g => (g.shift, g.scale), fun g => ⟨g.2, g.1⟩, by intro g; cases g; rfl, by intro g; rfl⟩
  have hc : Fintype.card (ZMod p × (ZMod p)ˣ) = p * (p - 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card_units]
  exact ⟨e.trans (Fintype.equivFinOfCardEq hc), (e.trans (Fintype.equivFinOfCardEq hc)).bijective⟩

def upper (x : ZMod 5) : SL2F5 := ⟨1, x, 0, 1, by ring⟩
def lower (x : ZMod 5) : SL2F5 := ⟨1, 0, x, 1, by ring⟩
def diagonal : SL2F5 := ⟨2, 0, 0, 3, by decide⟩

instance : DecidableEq SL2F5 := fun g h =>
  if e : g.a = h.a ∧ g.b = h.b ∧ g.c = h.c ∧ g.d = h.d then
    isTrue (by cases g; cases h; simp_all)
  else isFalse (fun he => e (he ▸ ⟨rfl, rfl, rfl, rfl⟩))

theorem upper_comm : ∀ x : ZMod 5, diagonal.comm (upper (2 * x)) = upper x := by
  decide +kernel

theorem lower_comm : ∀ x : ZMod 5, diagonal.comm (lower (2 * x)) = lower x := by
  decide +kernel

def shearProduct (a b c d : ZMod 5) : SL2F5 :=
  let r := if c = 0 then 1 else 0
  let s := (c + d * r)⁻¹
  (((upper ((a + b * r - 1) * s)).mul (lower (c + d * r))).mul
    (upper ((d - 1) * s))).mul (lower (-r))

set_option maxHeartbeats 1000000 in
theorem shear_eq : ∀ a b c d : ZMod 5, a * d - b * c = 1 →
    ∀ h : a * d - b * c = 1, shearProduct a b c d = ⟨a, b, c, d, h⟩ := by
  decide +kernel

theorem perfect5 : (∃ g : SL2F5, g ≠ SL2F5.one) ∧
    ∀ H : SL2F5 → Prop, (∀ g h : SL2F5, H (g.comm h)) →
      (∀ g h, H g → H h → H (g.mul h)) → ∀ g, H g := by
  refine ⟨⟨upper 1, by decide⟩, ?_⟩
  intro H hc hm g
  have hu (x : ZMod 5) : H (upper x) := upper_comm x ▸ hc diagonal (upper (2 * x))
  have hl (x : ZMod 5) : H (lower x) := lower_comm x ▸ hc diagonal (lower (2 * x))
  have he : shearProduct g.a g.b g.c g.d = g := by
    obtain ⟨a, b, c, d, hd⟩ := g
    exact shear_eq a b c d hd hd
  rw [← he]
  exact hm _ _ (hm _ _ (hm _ _ (hu _) (hl _)) (hu _)) (hl _)

theorem genus (p : ℕ) (hp : p.Prime) :
    genusX0Prime p = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  by_cases h : p < 25
  · interval_cases p <;> first | exact (by decide) | exact False.elim (by revert hp; decide)
  · unfold genusX0Prime
    split_ifs <;> omega

end OMA.P_mo_155087

open OMA.P_mo_155087

theorem OMA.solution : type_of% @OMA.S_mo_155087.main := by
  refine ⟨?_, ?_, ?_, perfect5, genus⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    exact ⟨rep_mem, cosets⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    exact ⟨phi p, phi_one, fun _ _ => phi_mul, fun _ hg x =>
      (action_test hg x _).2 (act_phi hg x), fun _ => phi_kernel⟩
  · intro p hp
    exact ⟨comm_scale, double_comm, affine_card p hp⟩
