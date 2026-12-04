import OMAStatements.S_mo_161031
import Mathlib

namespace OMA.MO161031

open OMA.S_mo_161031
open scoped commutatorElement

/-- A group of order `5⁴` of maximal class, written in polynomial coordinates. -/
structure G5 : Type where
  t : ZMod 5
  b : ZMod 5
  c : ZMod 5
  d : ZMod 5

namespace G5

theorem ext' {g h : G5} (h1 : g.t = h.t) (h2 : g.b = h.b) (h3 : g.c = h.c) (h4 : g.d = h.d) :
    g = h := by
  cases g; cases h
  simp only [mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

/-- The carry cocycle `((t + u)^5 - t^5 - u^5) / 5`. -/
def cc (t u : ZMod 5) : ZMod 5 := t ^ 4 * u + 2 * t ^ 3 * u ^ 2 + 2 * t ^ 2 * u ^ 3 + t * u ^ 4

def mulG (g h : G5) : G5 :=
  ⟨g.t + h.t, g.b + h.b, g.c + h.t * g.b + h.c,
    g.d + 2 * h.t * g.c + h.t ^ 2 * g.b + h.d + cc g.t h.t⟩

def invG (g : G5) : G5 :=
  ⟨-g.t, -g.b, g.t * g.b - g.c, -g.d - g.t ^ 2 * g.b + 2 * g.t * g.c⟩

def oneG : G5 := ⟨0, 0, 0, 0⟩

theorem mulG_assoc (a b c : G5) : mulG (mulG a b) c = mulG a (mulG b c) := by
  apply ext' <;> simp only [mulG, cc] <;> ring

theorem oneG_mulG (a : G5) : mulG oneG a = a := by
  apply ext' <;> simp only [mulG, oneG, cc] <;> ring

theorem mulG_oneG (a : G5) : mulG a oneG = a := by
  apply ext' <;> simp only [mulG, oneG, cc] <;> ring

theorem invG_mulG (a : G5) : mulG (invG a) a = oneG := by
  apply ext' <;> simp only [mulG, invG, oneG, cc] <;> ring

instance : Group G5 where
  mul := mulG
  one := oneG
  inv := invG
  mul_assoc := mulG_assoc
  one_mul := oneG_mulG
  mul_one := mulG_oneG
  inv_mul_cancel := invG_mulG

theorem mul_def (g h : G5) : g * h = mulG g h := rfl
theorem one_def : (1 : G5) = oneG := rfl
theorem inv_def (g : G5) : g⁻¹ = invG g := rfl
theorem mul_t (g h : G5) : (g * h).t = g.t + h.t := rfl
theorem mul_b (g h : G5) : (g * h).b = g.b + h.b := rfl

instance : Finite G5 :=
  Finite.of_injective (fun g : G5 => (g.t, g.b, g.c, g.d)) (fun g h e => by
    simp only [Prod.mk.injEq] at e
    exact ext' e.1 e.2.1 e.2.2.1 e.2.2.2)

/-- The central subgroup. -/
def zc (x : ZMod 5) : G5 := ⟨0, 0, 0, x⟩

theorem zc_add (x y : ZMod 5) : zc (x + y) = zc x * zc y := by
  apply ext' <;> simp only [mul_def, mulG, zc, cc] <;> ring

theorem zc_pow (x : ZMod 5) (n : ℕ) : zc x ^ n = zc (n * x) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply ext' <;> simp [one_def, oneG, zc]
  | succ k ih =>
    rw [pow_succ, ih, ← zc_add]
    congr 1
    push_cast
    ring

theorem zc_inj {x y : ZMod 5} (h : zc x = zc y) : x = y := congrArg G5.d h

theorem zc_val (x : ZMod 5) : zc x = zc 1 ^ x.val := by
  rw [zc_pow, ZMod.natCast_zmod_val, mul_one]

theorem pow_five (g : G5) : g ^ 5 = zc (-g.t) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hF : ∀ x : ZMod 5, x ^ 5 = x := by decide
  have e : g ^ 5 = g * g * g * g * g := by
    simp only [pow_succ, pow_zero, one_mul]
  rw [e]
  apply ext' <;> simp only [mul_def, mulG, zc, cc]
  · linear_combination g.t * h5
  · linear_combination g.b * h5
  · linear_combination (g.c + 2 * g.t * g.b) * h5
  · linear_combination (g.d + 4 * g.t * g.c + 6 * g.t ^ 2 * g.b + 125 * g.t ^ 5) * h5 - hF g.t

theorem comm3 (h g : G5) :
    ⁅⁅h, g⁆, g⁆ = zc (-2 * (h.t * g.b - h.b * g.t) * g.t) := by
  simp only [commutatorElement_def]
  apply ext' <;> simp only [mul_def, inv_def, mulG, invG, zc, cc] <;> ring

/-- The determinant form on `G / Φ(G) = 𝔽₅²`. -/
def dt (u v : G5) : ZMod 5 := u.t * v.b - u.b * v.t

/-- Every automorphism of `G5` preserves the determinant form. -/
theorem aut_det (α : MulAut G5) (u v : G5) : dt (α u) (α v) = dt u v := by
  have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 : zc 1 = (⟨-1, 0, 0, 0⟩ : G5) ^ 5 := by
    rw [pow_five, neg_neg]
  obtain ⟨lam, hlam⟩ : ∃ lam : ZMod 5, α (zc 1) = zc lam :=
    ⟨-(α ⟨-1, 0, 0, 0⟩).t, by rw [h1, map_pow, pow_five]⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hlam
    have h2 : α (zc 1) = α 1 := by
      rw [hlam, _root_.map_one]
      rfl
    have h3 : (1 : ZMod 5) = 0 := zc_inj (α.injective h2)
    exact one_ne_zero h3
  have hz : ∀ x : ZMod 5, α (zc x) = zc (lam * x) := by
    intro x
    rw [zc_val x, map_pow, hlam, zc_pow, ZMod.natCast_zmod_val, mul_comm]
  have hE1 : ∀ w : G5, (α w).t = lam * w.t := by
    intro w
    have e1 : (α w) ^ 5 = α (w ^ 5) := (map_pow α w 5).symm
    rw [pow_five, pow_five, hz] at e1
    have e2 := zc_inj e1
    linear_combination -e2
  have hE2 : ∀ h g : G5, g.t ≠ 0 → dt (α h) (α g) = dt h g := by
    intro h g hg
    have e2 : ⁅⁅α h, α g⁆, α g⁆ = α ⁅⁅h, g⁆, g⁆ := by
      simp only [map_commutatorElement]
    rw [comm3, comm3, hz] at e2
    have e3 := zc_inj e2
    have key : (dt (α h) (α g) - dt h g) * (-2 * lam * g.t) = 0 := by
      simp only [dt]
      linear_combination e3 + 2 * ((α h).t * (α g).b - (α h).b * (α g).t) * hE1 g
    rcases mul_eq_zero.mp key with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero hm2 hlam0) hg)
  by_cases hv : v.t = 0
  · by_cases hu : u.t = 0
    · simp only [dt, hE1, hu, hv]
      ring
    · have h4 := hE2 v u hu
      simp only [dt] at h4 ⊢
      linear_combination -h4
  · exact hE2 u v hv

def tH : G5 →* Multiplicative (ZMod 5) where
  toFun g := Multiplicative.ofAdd g.t
  map_one' := rfl
  map_mul' _ _ := rfl

def bH : G5 →* Multiplicative (ZMod 5) where
  toFun g := Multiplicative.ofAdd g.b
  map_one' := rfl
  map_mul' _ _ := rfl

end G5

open G5

/-- Any homomorphism from `F_2` to an abelian group is determined by exponent sums. -/
theorem expand {R : Type} [CommRing R] (f : FreeGroup (Fin 2) →* Multiplicative R)
    (w : FreeGroup (Fin 2)) :
    Multiplicative.toAdd (f w) =
      ((Multiplicative.toAdd (expSum 0 w) : ℤ) : R) * Multiplicative.toAdd (f (FreeGroup.of 0)) +
      ((Multiplicative.toAdd (expSum 1 w) : ℤ) : R) * Multiplicative.toAdd (f (FreeGroup.of 1)) := by
  induction w with
  | C1 => simp
  | of x => fin_cases x <;> simp [expSum]
  | inv_of x ih =>
    simp only [_root_.map_inv, toAdd_inv, Int.cast_neg]
    linear_combination -ih
  | mul x y hx hy =>
    simp only [_root_.map_mul, toAdd_mul, Int.cast_add]
    linear_combination hx + hy

/-- The determinant of the exponent-sum matrix of a pair of elements of `F_2`. -/
def mm (u v : FreeGroup (Fin 2)) : ℤ :=
  Multiplicative.toAdd (expSum 0 u) * Multiplicative.toAdd (expSum 1 v) -
    Multiplicative.toAdd (expSum 1 u) * Multiplicative.toAdd (expSum 0 v)

theorem dt_expand (ρ : FreeGroup (Fin 2) →* G5) (u v : FreeGroup (Fin 2)) :
    dt (ρ u) (ρ v) = (mm u v : ZMod 5) * dt (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
  have tu : (ρ u).t = _ := expand (tH.comp ρ) u
  have tv : (ρ v).t = _ := expand (tH.comp ρ) v
  have bu : (ρ u).b = _ := expand (bH.comp ρ) u
  have bv : (ρ v).b = _ := expand (bH.comp ρ) v
  simp only [dt, mm]
  rw [tu, tv, bu, bv]
  have a1 : Multiplicative.toAdd ((tH.comp ρ) (FreeGroup.of 0)) = (ρ (FreeGroup.of 0)).t := rfl
  have a2 : Multiplicative.toAdd ((tH.comp ρ) (FreeGroup.of 1)) = (ρ (FreeGroup.of 1)).t := rfl
  have a3 : Multiplicative.toAdd ((bH.comp ρ) (FreeGroup.of 0)) = (ρ (FreeGroup.of 0)).b := rfl
  have a4 : Multiplicative.toAdd ((bH.comp ρ) (FreeGroup.of 1)) = (ρ (FreeGroup.of 1)).b := rfl
  rw [a1, a2, a3, a4]
  push_cast
  ring

theorem mm_aut (φ : MulAut (FreeGroup (Fin 2))) :
    mm (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) = 1 ∨ mm (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) = -1 := by
  have h00 := expand ((expSum 0).comp φ.toMonoidHom) (φ.symm (FreeGroup.of 0))
  have h10 := expand ((expSum 1).comp φ.toMonoidHom) (φ.symm (FreeGroup.of 0))
  have h01 := expand ((expSum 0).comp φ.toMonoidHom) (φ.symm (FreeGroup.of 1))
  have h11 := expand ((expSum 1).comp φ.toMonoidHom) (φ.symm (FreeGroup.of 1))
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    Int.cast_id] at h00 h10 h01 h11
  have e00 : Multiplicative.toAdd (expSum 0 (FreeGroup.of (0 : Fin 2))) = 1 := by simp [expSum]
  have e10 : Multiplicative.toAdd (expSum 1 (FreeGroup.of (0 : Fin 2))) = 0 := by simp [expSum]
  have e01 : Multiplicative.toAdd (expSum 0 (FreeGroup.of (1 : Fin 2))) = 0 := by simp [expSum]
  have e11 : Multiplicative.toAdd (expSum 1 (FreeGroup.of (1 : Fin 2))) = 1 := by simp [expSum]
  rw [e00] at h00
  rw [e10] at h10
  rw [e01] at h01
  rw [e11] at h11
  have key : mm (φ.symm (FreeGroup.of 0)) (φ.symm (FreeGroup.of 1)) * mm (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) = 1 := by
    simp only [mm]
    linear_combination
      (-(Multiplicative.toAdd (expSum 0 (φ.symm (FreeGroup.of 1))) *
            Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 0))) +
          Multiplicative.toAdd (expSum 1 (φ.symm (FreeGroup.of 1))) *
            Multiplicative.toAdd (expSum 1 (φ (FreeGroup.of 1))))) * h00 - h11 +
        (Multiplicative.toAdd (expSum 0 (φ.symm (FreeGroup.of 1))) *
            Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 0))) +
          Multiplicative.toAdd (expSum 1 (φ.symm (FreeGroup.of 1))) *
            Multiplicative.toAdd (expSum 0 (φ (FreeGroup.of 1)))) * h10
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ key)

def S : G5 := ⟨1, 0, 0, 0⟩
def B : G5 := ⟨0, 1, 0, 0⟩

def gen : FreeGroup (Fin 2) →* G5 := FreeGroup.lift ![S, B]

theorem gen_surj : Function.Surjective gen := by
  let H : Subgroup G5 := gen.range
  have hS : S ∈ H := ⟨FreeGroup.of 0, by simp [gen]⟩
  have hB : B ∈ H := ⟨FreeGroup.of 1, by simp [gen]⟩
  have hz1 : zc 1 ∈ H := by
    have e : zc 1 = (S ^ 5)⁻¹ := by
      rw [pow_five]
      apply ext' <;> decide
    rw [e]
    exact H.inv_mem (H.pow_mem hS 5)
  have hz : ∀ x, zc x ∈ H := by
    intro x
    rw [zc_val x]
    exact H.pow_mem hz1 _
  have hc1 : (⟨0, 0, 1, 0⟩ : G5) ∈ H := by
    have e : (⟨0, 0, 1, 0⟩ : G5) = S⁻¹ * B * S * B⁻¹ * zc (-1) := by
      apply ext' <;> decide
    rw [e]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hS) hB) hS) (H.inv_mem hB))
      (hz _)
  have hcc : ∀ n : ℕ, (⟨0, 0, 1, 0⟩ : G5) ^ n = ⟨0, 0, n, 0⟩ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      apply ext' <;> simp [one_def, oneG]
    | succ k ih =>
      rw [pow_succ, ih]
      apply ext' <;> simp [mul_def, mulG, cc]
  have hbb : ∀ n : ℕ, B ^ n = ⟨0, n, 0, 0⟩ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      apply ext' <;> simp [one_def, oneG]
    | succ k ih =>
      rw [pow_succ, ih]
      apply ext' <;> simp [mul_def, mulG, cc, B]
  have hA : ∀ β γ δ : ZMod 5, (⟨0, β, γ, δ⟩ : G5) ∈ H := by
    intro β γ δ
    have e : (⟨0, β, γ, δ⟩ : G5) = B ^ β.val * (⟨0, 0, 1, 0⟩ : G5) ^ γ.val * zc δ := by
      rw [hbb, hcc]
      apply ext' <;> simp [mul_def, mulG, zc, cc]
    rw [e]
    exact H.mul_mem (H.mul_mem (H.pow_mem hB _) (H.pow_mem hc1 _)) (hz _)
  have hSt : ∀ n : ℕ, (S ^ n).t = n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; simp [one_def, oneG]
    | succ k ih => rw [pow_succ, mul_t, ih]; simp [S]
  intro g
  have hg : S ^ (-g.t).val * g ∈ H := by
    have e : S ^ (-g.t).val * g =
        ⟨0, (S ^ (-g.t).val * g).b, (S ^ (-g.t).val * g).c, (S ^ (-g.t).val * g).d⟩ := by
      apply ext'
      · rw [mul_t, hSt, ZMod.natCast_zmod_val]
        ring
      · rfl
      · rfl
      · rfl
    rw [e]
    exact hA _ _ _
  have hmem : g ∈ H := by
    have e : g = (S ^ (-g.t).val)⁻¹ * (S ^ (-g.t).val * g) := by group
    rw [e]
    exact H.mul_mem (H.inv_mem (H.pow_mem hS _)) hg
  exact hmem

theorem not_almostNice : ¬ AlmostNice G5 := by
  rintro ⟨ρ, hρ, hall⟩
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hx26 : ρ (FreeGroup.of 0) ^ 26 = ρ (FreeGroup.of 0) := by
    have e : ρ (FreeGroup.of 0) ^ 25 = 1 := by
      rw [show 25 = 5 * 5 from rfl, pow_mul, pow_five (ρ (FreeGroup.of 0)), zc_pow]
      apply ext' <;> simp [zc, one_def, oneG, h5]
    rw [pow_succ, e, one_mul]
  let τ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![FreeGroup.of 0 ^ 2, FreeGroup.of 1]
  let τ' : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![FreeGroup.of 0 ^ 13, FreeGroup.of 1]
  let σ : FreeGroup (Fin 2) →* G5 := ρ.comp τ
  have hσ0 : σ (FreeGroup.of 0) = ρ (FreeGroup.of 0) ^ 2 := by simp [σ, τ]
  have hσ1 : σ (FreeGroup.of 1) = ρ (FreeGroup.of 1) := by simp [σ, τ]
  have hcomp : ∀ w, ρ w = σ (τ' w) := by
    have e : ρ = σ.comp τ' := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · have e1 : τ' (FreeGroup.of 0) = FreeGroup.of 0 ^ 13 := by simp [τ']
        change ρ (FreeGroup.of 0) = σ (τ' (FreeGroup.of 0))
        rw [e1, map_pow, hσ0, ← pow_mul, hx26]
      · have e1 : τ' (FreeGroup.of 1) = FreeGroup.of 1 := by simp [τ']
        change ρ (FreeGroup.of 1) = σ (τ' (FreeGroup.of 1))
        rw [e1, hσ1]
    intro w
    rw [e]
    rfl
  have hσs : Function.Surjective σ := by
    intro g
    obtain ⟨w, rfl⟩ := hρ g
    exact ⟨τ' w, (hcomp w).symm⟩
  obtain ⟨α, φ, hαφ⟩ := hall σ hσs
  have d1 : dt (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) = 2 * dt (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
    rw [hσ0, hσ1, pow_two]
    simp only [dt, mul_t, mul_b]
    ring
  have d2 : dt (σ (FreeGroup.of 0)) (σ (FreeGroup.of 1)) =
      (mm (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) : ZMod 5) * dt (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) := by
    rw [hαφ, hαφ, aut_det, dt_expand]
  have d0 : dt (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) = 0 := by
    rcases mm_aut φ with h | h
    · rw [h] at d2
      push_cast at d2
      linear_combination d2 - d1
    · rw [h] at d2
      push_cast at d2
      linear_combination (-2) * (d1 - d2) - dt (ρ (FreeGroup.of 0)) (ρ (FreeGroup.of 1)) * h5
  obtain ⟨w1, hw1⟩ := hρ S
  obtain ⟨w2, hw2⟩ := hρ B
  have h6 := dt_expand ρ w1 w2
  rw [hw1, hw2, d0, mul_zero] at h6
  revert h6
  decide

end OMA.MO161031

open OMA.MO161031 OMA.MO161031.G5 OMA.S_mo_161031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161031.main) := by
  intro h
  have nonab : ¬ ∀ g h : G5, g * h = h * g := by
    intro hc
    have h1 := congrArg G5.c (hc S B)
    revert h1
    decide
  rcases h G5 nonab ⟨gen, gen_surj⟩ with hN | hA
  · obtain ⟨ρ, hρ, hall⟩ := hN
    refine not_almostNice ⟨ρ, hρ, fun σ hσ => ?_⟩
    obtain ⟨α, φ, _, h2⟩ := hall σ hσ
    exact ⟨α, φ, h2⟩
  · exact not_almostNice hA
