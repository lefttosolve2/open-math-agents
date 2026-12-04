import OMAStatements.S_mo_161031
import Mathlib

namespace OMA.X_mo_161031
open OMA.S_mo_161031


def pw (t : ZMod 5) : ZMod 11 := 3 ^ t.val

theorem pw_add (s t : ZMod 5) : pw (s + t) = pw s * pw t := by
  revert s t; decide

theorem pw_zero : pw 0 = 1 := by decide

structure G where
  u : ZMod 11
  v : ZMod 11
  i : ZMod 5
  j : ZMod 5

theorem G.ext' {a b : G} (h1 : a.u = b.u) (h2 : a.v = b.v) (h3 : a.i = b.i) (h4 : a.j = b.j) :
    a = b := by
  cases a; cases b; simp_all

instance : Mul G := ⟨fun g h => ⟨g.u + pw g.i * h.u, g.v + pw g.j * h.v, g.i + h.i, g.j + h.j⟩⟩
instance : One G := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inv G := ⟨fun g => ⟨-(pw (-g.i) * g.u), -(pw (-g.j) * g.v), -g.i, -g.j⟩⟩

theorem mul_def (g h : G) : g * h = ⟨g.u + pw g.i * h.u, g.v + pw g.j * h.v, g.i + h.i, g.j + h.j⟩ := rfl
theorem one_def : (1 : G) = ⟨0, 0, 0, 0⟩ := rfl
theorem inv_def (g : G) : g⁻¹ = ⟨-(pw (-g.i) * g.u), -(pw (-g.j) * g.v), -g.i, -g.j⟩ := rfl

instance : Group G where
  mul_assoc a b c := by
    simp only [mul_def, pw_add]; apply G.ext' <;> simp <;> ring
  one_mul a := by simp only [mul_def, one_def, pw_zero]; apply G.ext' <;> simp
  mul_one a := by simp only [mul_def, one_def]; apply G.ext' <;> simp
  inv_mul_cancel a := by
    simp only [mul_def, inv_def, one_def]; apply G.ext' <;> simp

def toProd : G ≃ ZMod 11 × ZMod 11 × ZMod 5 × ZMod 5 where
  toFun g := (g.u, g.v, g.i, g.j)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite G := Finite.of_equiv _ toProd.symm

instance : DecidableEq G := fun a b => decidable_of_iff (toProd a = toProd b) toProd.injective.eq_iff

theorem pow_i (g : G) (k : ℕ) : (g ^ k).i = k * g.i ∧ (g ^ k).j = k * g.j := by
  induction k with
  | zero => simp [one_def]
  | succ k ih => rw [pow_succ, mul_def]; simp only [ih.1, ih.2]; push_cast; constructor <;> ring

theorem pow_N (a b : ZMod 11) (k : ℕ) : (⟨a, b, 0, 0⟩ : G) ^ k = ⟨k * a, k * b, 0, 0⟩ := by
  induction k with
  | zero => simp [one_def]
  | succ k ih => rw [pow_succ, ih, mul_def]; simp only [pw_zero]; apply G.ext' <;> simp <;> ring

theorem pow_A (c d : ZMod 5) (k : ℕ) : (⟨0, 0, c, d⟩ : G) ^ k = ⟨0, 0, k * c, k * d⟩ := by
  induction k with
  | zero => simp [one_def]
  | succ k ih => rw [pow_succ, ih, mul_def]; apply G.ext' <;> simp <;> ring

theorem pow55 (g : G) : g ^ 55 = 1 := by
  have h5 := pow_i g 5
  have : g ^ 5 = ⟨(g ^ 5).u, (g ^ 5).v, 0, 0⟩ := by
    apply G.ext' <;> simp [h5.1, h5.2]
    · have : (5 : ZMod 5) = 0 := rfl
      rw [this, zero_mul]
    · have : (5 : ZMod 5) = 0 := rfl
      rw [this, zero_mul]
  rw [show 55 = 5 * 11 by rfl, pow_mul, this, pow_N]
  have : ((11 : ℕ) : ZMod 11) = 0 := rfl
  rw [this, zero_mul, zero_mul]; rfl

theorem inN (g : G) : g ^ 11 = 1 ↔ g.i = 0 ∧ g.j = 0 := by
  constructor
  · intro h
    have := pow_i g 11
    rw [h] at this
    have e : ((11 : ℕ) : ZMod 5) = 1 := rfl
    rw [e, one_mul, one_mul] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · rintro ⟨h1, h2⟩
    have : g = ⟨g.u, g.v, 0, 0⟩ := by apply G.ext' <;> simp [h1, h2]
    rw [this, pow_N]
    have : ((11 : ℕ) : ZMod 11) = 0 := rfl
    rw [this, zero_mul, zero_mul]; rfl



abbrev F := FreeGroup (Fin 2)

def e (k : Fin 2) (w : F) : ℤ := Multiplicative.toAdd (expSum k w)

theorem e_mul (k : Fin 2) (a b : F) : e k (a * b) = e k a + e k b := by
  simp [e, map_mul]

theorem e_inv (k : Fin 2) (a : F) : e k a⁻¹ = - e k a := by
  simp [e, map_inv]

theorem e_of (k j : Fin 2) : e k (FreeGroup.of j) = if j = k then 1 else 0 := by
  simp [e, expSum]

theorem lin {M : Type*} [AddCommGroup M] (f : F →* Multiplicative M) (w : F) :
    Multiplicative.toAdd (f w) = e 0 w • Multiplicative.toAdd (f (FreeGroup.of 0)) +
      e 1 w • Multiplicative.toAdd (f (FreeGroup.of 1)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [e]
  | of x =>
    fin_cases x <;> simp [e_of]
  | inv_of x ih =>
    rw [map_inv, toAdd_inv, ih, e_inv, e_inv, neg_smul, neg_smul]; abel
  | mul x y hx hy =>
    rw [map_mul, toAdd_mul, hx, hy, e_mul, e_mul, add_smul, add_smul]; abel

def piG : G →* Multiplicative (ZMod 5 × ZMod 5) where
  toFun g := Multiplicative.ofAdd (g.i, g.j)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem linG (τ : F →* G) (w : F) :
    (τ w).i = (e 0 w : ZMod 5) * (τ (FreeGroup.of 0)).i + (e 1 w : ZMod 5) * (τ (FreeGroup.of 1)).i ∧
    (τ w).j = (e 0 w : ZMod 5) * (τ (FreeGroup.of 0)).j + (e 1 w : ZMod 5) * (τ (FreeGroup.of 1)).j := by
  have h := lin (piG.comp τ) w
  simp only [MonoidHom.comp_apply, piG, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, zsmul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

def Dv (X Y : G) : ZMod 5 := X.i * Y.j - X.j * Y.i

theorem D_phi (τ : F →* G) (φ : MulAut F) :
    Dv (τ (φ (FreeGroup.of 0))) (τ (φ (FreeGroup.of 1))) =
      (abDet φ : ZMod 5) * Dv (τ (FreeGroup.of 0)) (τ (FreeGroup.of 1)) := by
  obtain ⟨a1, a2⟩ := linG τ (φ (FreeGroup.of 0))
  obtain ⟨b1, b2⟩ := linG τ (φ (FreeGroup.of 1))
  simp only [Dv, abDet]
  rw [a1, a2, b1, b2]
  simp only [e]; push_cast; ring

theorem lin_e (k : Fin 2) (φ : MulAut F) (w : F) :
    e k (φ w) = e 0 w * e k (φ (FreeGroup.of 0)) + e 1 w * e k (φ (FreeGroup.of 1)) := by
  have := lin ((expSum k).comp φ.toMonoidHom) w
  simpa [e, smul_eq_mul] using this

theorem abDet_mul (φ ψ : MulAut F) : abDet (φ * ψ) = abDet φ * abDet ψ := by
  simp only [abDet, MulAut.mul_apply]
  have h00 := lin_e 0 φ (ψ (FreeGroup.of 0))
  have h01 := lin_e 0 φ (ψ (FreeGroup.of 1))
  have h10 := lin_e 1 φ (ψ (FreeGroup.of 0))
  have h11 := lin_e 1 φ (ψ (FreeGroup.of 1))
  simp only [e] at h00 h01 h10 h11
  rw [h00, h01, h10, h11]; ring

theorem abDet_one : abDet (1 : MulAut F) = 1 := by
  simp [abDet, expSum]

theorem abDet_pm (φ : MulAut F) : abDet φ = 1 ∨ abDet φ = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := abDet φ⁻¹)
  rw [← abDet_mul, mul_inv_cancel, abDet_one]



def A0 : G := ⟨0, 0, 1, 0⟩
def B0 : G := ⟨0, 0, 0, 1⟩
def M1 : G := ⟨1, 0, 0, 0⟩
def M2 : G := ⟨0, 1, 0, 0⟩

theorem rel1 : A0 * M1 = M1 ^ 3 * A0 := by decide
theorem rel2 : A0 * M2 = M2 * A0 := by decide
theorem rel3 : B0 * M1 = M1 * B0 := by decide
theorem rel4 : B0 * M2 = M2 ^ 3 * B0 := by decide

theorem L1 : ∀ (t : ZMod 5) (u : ZMod 11), pw t * u = 3 * u → u ≠ 0 → t = 1 := by decide
theorem L2 : ∀ (t : ZMod 5) (u : ZMod 11), pw t * u = u → u ≠ 0 → t = 0 := by decide
theorem L3 : ∀ (t : ZMod 5) (u : ZMod 11), pw t * u = 3 * u → pw t * u = u → u = 0 := by decide

theorem aut_N (α : MulAut G) (g : G) (h1 : g.i = 0) (h2 : g.j = 0) : (α g).i = 0 ∧ (α g).j = 0 := by
  have h : g ^ 11 = 1 := (inN g).2 ⟨h1, h2⟩
  exact (inN _).1 (by rw [← map_pow, h, map_one])

theorem aut_lin (α : MulAut G) (g : G) :
    (α g).i = g.i * (α A0).i + g.j * (α B0).i ∧ (α g).j = g.i * (α A0).j + g.j * (α B0).j := by
  have hg : g = ⟨g.u, g.v, 0, 0⟩ * (A0 ^ g.i.val * B0 ^ g.j.val) := by
    simp only [A0, B0, pow_A, mul_def, pw_zero]
    apply G.ext' <;> simp
  have hn := aut_N α ⟨g.u, g.v, 0, 0⟩ rfl rfl
  have pa := pow_i (α A0) g.i.val
  have pb := pow_i (α B0) g.j.val
  have key : α g = α ⟨g.u, g.v, 0, 0⟩ * ((α A0) ^ g.i.val * (α B0) ^ g.j.val) := by
    conv_lhs => rw [hg]
    rw [map_mul, map_mul, map_pow, map_pow]
  rw [key]
  simp only [mul_def, hn.1, hn.2, pa.1, pa.2, pb.1, pb.2, ZMod.natCast_zmod_val]
  constructor <;> ring

theorem aut_det (α : MulAut G) :
    (α A0).i * (α B0).j - (α A0).j * (α B0).i = 1 ∨
    (α A0).i * (α B0).j - (α A0).j * (α B0).i = -1 := by
  have q1 := aut_N α M1 rfl rfl
  have q2 := aut_N α M2 rfl rfl
  have e1 : α M1 = ⟨(α M1).u, (α M1).v, 0, 0⟩ := by apply G.ext' <;> simp [q1.1, q1.2]
  have e2 : α M2 = ⟨(α M2).u, (α M2).v, 0, 0⟩ := by apply G.ext' <;> simp [q2.1, q2.2]
  have ne1 : ¬ ((α M1).u = 0 ∧ (α M1).v = 0) := by
    rintro ⟨h1, h2⟩
    have : α M1 = α 1 := by rw [e1, h1, h2, map_one]; rfl
    exact absurd (α.injective this) (by decide)
  have ne2 : ¬ ((α M2).u = 0 ∧ (α M2).v = 0) := by
    rintro ⟨h1, h2⟩
    have : α M2 = α 1 := by rw [e2, h1, h2, map_one]; rfl
    exact absurd (α.injective this) (by decide)
  have r1 := congrArg α rel1
  have r2 := congrArg α rel2
  have r3 := congrArg α rel3
  have r4 := congrArg α rel4
  simp only [map_mul, map_pow] at r1 r2 r3 r4
  rw [e1] at r1 r3
  rw [e2] at r2 r4
  rw [pow_N] at r1 r4
  simp only [mul_def, pw_zero, G.mk.injEq] at r1 r2 r3 r4
  obtain ⟨r1u, r1v, -, -⟩ := r1
  obtain ⟨r2u, r2v, -, -⟩ := r2
  obtain ⟨r3u, r3v, -, -⟩ := r3
  obtain ⟨r4u, r4v, -, -⟩ := r4
  push_cast at r1u r1v r4u r4v
  set P := α A0
  set R := α B0
  set u1 := (α M1).u
  set v1 := (α M1).v
  set u2 := (α M2).u
  set v2 := (α M2).v
  have h1u : pw P.i * u1 = 3 * u1 := by linear_combination r1u
  have h1v : pw P.j * v1 = 3 * v1 := by linear_combination r1v
  have h2u : pw P.i * u2 = u2 := by linear_combination r2u
  have h2v : pw P.j * v2 = v2 := by linear_combination r2v
  have h3u : pw R.i * u1 = u1 := by linear_combination r3u
  have h3v : pw R.j * v1 = v1 := by linear_combination r3v
  have h4u : pw R.i * u2 = 3 * u2 := by linear_combination r4u
  have h4v : pw R.j * v2 = 3 * v2 := by linear_combination r4v
  by_cases hu1 : u1 = 0
  · have hv1 : v1 ≠ 0 := fun h => ne1 ⟨hu1, h⟩
    have pj := L1 _ _ h1v hv1
    have rj := L2 _ _ h3v hv1
    have p13 : pw 1 = 3 := rfl
    have h2v' : pw 1 * v2 = v2 := by rw [← pj]; exact h2v
    have hv2 : v2 = 0 := L3 1 v2 (by rw [p13]) h2v'
    have hu2 : u2 ≠ 0 := fun h => ne2 ⟨h, hv2⟩
    have pi := L2 _ _ h2u hu2
    have ri := L1 _ _ h4u hu2
    right; (rw [pi, pj, ri, rj]) <;> decide
  · have pi := L1 _ _ h1u hu1
    have ri := L2 _ _ h3u hu1
    have p13 : pw 1 = 3 := rfl
    have h2u' : pw 1 * u2 = u2 := by rw [← pi]; exact h2u
    have hu2 : u2 = 0 := L3 1 u2 (by rw [p13]) h2u'
    have hv2 : v2 ≠ 0 := fun h => ne2 ⟨hu2, h⟩
    have pj := L2 _ _ h2v hv2
    have rj := L1 _ _ h4v hv2
    left; (rw [pi, pj, ri, rj]) <;> decide

theorem aut_D (α : MulAut G) : ∃ s : ZMod 5, (s = 1 ∨ s = -1) ∧
    ∀ X Y : G, Dv (α X) (α Y) = s * Dv X Y := by
  refine ⟨_, aut_det α, fun X Y => ?_⟩
  obtain ⟨x1, x2⟩ := aut_lin α X
  obtain ⟨y1, y2⟩ := aut_lin α Y
  simp only [Dv]; rw [x1, x2, y1, y2]; ring



def G1 : G := ⟨0, 1, 1, 0⟩
def G2 : G := ⟨1, 0, 0, 1⟩

theorem surj0 : Function.Surjective (FreeGroup.lift ![G1, G2]) := by
  set ρ := FreeGroup.lift ![G1, G2]
  have h1 : G1 ∈ ρ.range := ⟨FreeGroup.of 0, by simp [ρ]⟩
  have h2 : G2 ∈ ρ.range := ⟨FreeGroup.of 1, by simp [ρ]⟩
  have hm2 : M2 ∈ ρ.range := by
    have : M2 = (G1 ^ 5) ^ 9 := by decide
    rw [this]; exact pow_mem (pow_mem h1 _) _
  have hm1 : M1 ∈ ρ.range := by
    have : M1 = (G2 ^ 5) ^ 9 := by decide
    rw [this]; exact pow_mem (pow_mem h2 _) _
  have ha : A0 ∈ ρ.range := by
    have : A0 = M2⁻¹ * G1 := by decide
    rw [this]; exact mul_mem (inv_mem hm2) h1
  have hb : B0 ∈ ρ.range := by
    have : B0 = M1⁻¹ * G2 := by decide
    rw [this]; exact mul_mem (inv_mem hm1) h2
  intro g
  have hg : g = (M1 ^ g.u.val * M2 ^ g.v.val) * (A0 ^ g.i.val * B0 ^ g.j.val) := by
    simp only [M1, M2, A0, B0, pow_N, pow_A, mul_def, pw_zero]
    apply G.ext' <;> simp
  rw [hg]
  exact mul_mem (mul_mem (pow_mem hm1 _) (pow_mem hm2 _)) (mul_mem (pow_mem ha _) (pow_mem hb _))

theorem D_ne (ρ : F →* G) (hρ : Function.Surjective ρ) :
    Dv (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) ≠ 0 := by
  obtain ⟨w1, hw1⟩ := hρ A0
  obtain ⟨w2, hw2⟩ := hρ B0
  obtain ⟨a1, a2⟩ := linG ρ w1
  obtain ⟨b1, b2⟩ := linG ρ w2
  rw [hw1] at a1 a2
  rw [hw2] at b1 b2
  simp only [A0, B0] at a1 a2 b1 b2
  intro h
  simp only [Dv] at h
  have : (1 : ZMod 5) = 0 := by
    linear_combination (((e 0 w2 : ℤ) : ZMod 5) * (ρ (FreeGroup.of 0)).j +
      ((e 1 w2 : ℤ) : ZMod 5) * (ρ (FreeGroup.of 1)).j) * a1 + b2 -
      (((e 0 w2 : ℤ) : ZMod 5) * (ρ (FreeGroup.of 0)).i +
      ((e 1 w2 : ℤ) : ZMod 5) * (ρ (FreeGroup.of 1)).i) * a2 +
      (((e 0 w1 : ℤ) : ZMod 5) * ((e 1 w2 : ℤ) : ZMod 5) -
        ((e 1 w1 : ℤ) : ZMod 5) * ((e 0 w2 : ℤ) : ZMod 5)) * h
  exact absurd this (by decide)

theorem final_arith : ∀ (D s t : ZMod 5), (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → D ≠ 0 →
    2 * D ≠ s * (t * D) := by decide

end OMA.X_mo_161031

open OMA.S_mo_161031 OMA.X_mo_161031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161031.main) := by
  intro hmain
  have hna : ¬ ∀ g h : G, g * h = h * g := fun H => absurd (H A0 M1) (by decide)
  have key := hmain G hna ⟨_, surj0⟩
  have an : AlmostNice G := by
    rcases key with ⟨ρ, hρ, H⟩ | h
    · exact ⟨ρ, hρ, fun σ hσ => by
        obtain ⟨α, φ, -, hw⟩ := H σ hσ
        exact ⟨α, φ, hw⟩⟩
    · exact h
  obtain ⟨ρ, hρ, H⟩ := an
  let θ : F →* F := FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 ^ 2]
  let σ := ρ.comp θ
  have s0 : σ (FreeGroup.of 0) = ρ (FreeGroup.of 0) := by simp [σ, θ]
  have s1 : σ (FreeGroup.of 1) = ρ (FreeGroup.of 1) ^ 2 := by simp [σ, θ]
  have hσ : Function.Surjective σ := by
    intro g
    obtain ⟨w, rfl⟩ := hρ g
    show ρ w ∈ σ.range
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of x =>
      fin_cases x
      · exact ⟨FreeGroup.of 0, s0⟩
      · refine ⟨FreeGroup.of 1 ^ 28, ?_⟩
        simp only [Fin.mk_one]
        rw [map_pow, s1, ← pow_mul]
        rw [show 2 * 28 = 55 + 1 by rfl, pow_succ, pow55, one_mul]
    | inv_of x ih => rw [map_inv]; exact inv_mem ih
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨α, φ, hw⟩ := H σ hσ
  obtain ⟨s, hs, hsD⟩ := aut_D α
  have hD := D_ne ρ hρ
  have e1 : Dv (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) =
      2 * Dv (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
    rw [s0, s1]
    have := pow_i (ρ (FreeGroup.of 1)) 2
    simp only [Dv, this.1, this.2]; push_cast; ring
  have e2 : Dv (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) =
      s * ((abDet φ : ZMod 5) * Dv (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1))) := by
    rw [hw, hw, hsD, D_phi]
  have ht : ((abDet φ : ℤ) : ZMod 5) = 1 ∨ ((abDet φ : ℤ) : ZMod 5) = -1 := by
    rcases abDet_pm φ with h | h <;> rw [h] <;> simp
  exact final_arith _ s _ hs ht hD (e1.symm.trans e2)
