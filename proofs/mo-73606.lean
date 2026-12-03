import OMAStatements.S_mo_73606
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open OMA.S_mo_73606
open scoped Pointwise
open QuadraticAlgebra

noncomputable section

namespace OMA.HermitianCounterexample

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev F := ℚ_[5]
private abbrev R := ℤ_[5]
private abbrev E := QuadraticAlgebra F 5 0

@[local simp] private theorem integral_zero {A : Type} [Ring A] [Algebra R A] :
    IsIntegral R (0 : A) := isIntegral_zero

@[local simp] private theorem integral_one {A : Type} [Ring A] [Algebra R A] :
    IsIntegral R (1 : A) := isIntegral_one

/- The ramified quadratic field and its ring of integers. -/

private theorem five_ne_square (x : F) : x ^ 2 ≠ 5 + 0 * x := by
  intro h
  simp only [zero_mul, add_zero] at h
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_pow, show (5 : F).valuation = 1 from Padic.valuation_p] at hv
  omega

local instance quadraticField : Fact (∀ x : F, x ^ 2 ≠ 5 + 0 * x) :=
  ⟨five_ne_square⟩

private abbrev O := integralClosure R E
private abbrev W := E × E

private def π : E := ⟨0, 1⟩
private def τ : E := ⟨0, 1 / 5⟩

private theorem πτ : π * τ = 1 := by
  ext <;> norm_num [π, τ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

@[simp] private theorem star_π : star π = -π := by ext <;> simp [π]
@[simp] private theorem star_τ : star τ = -τ := by ext <;> simp [τ]

private theorem integralF (x : F) : IsIntegral R x ↔ ‖x‖ ≤ 1 := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

private theorem integralF_val (x : F) : IsIntegral R x ↔ 0 ≤ x.valuation :=
  (integralF x).trans (Padic.norm_le_one_iff_val_nonneg x)

private theorem two_norm : ‖(2 : F)‖ = 1 := by
  change ‖((2 : ℕ) : F)‖ = 1
  rw [Padic.norm_natCast_eq_one_iff]
  decide

private theorem integral_two_mul (x : F) : IsIntegral R (2 * x) ↔ IsIntegral R x := by
  simp only [integralF, norm_mul, two_norm, one_mul]

private def σ : E ≃ₐ[F] E where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' a := by ext <;> simp

@[simp] private theorem σ_apply (x : E) : σ x = star x := rfl

private theorem σ_nontrivial : σ ≠ AlgEquiv.refl := by
  intro h
  have hi := congrArg (fun g : E ≃ₐ[F] E => (g π).im) h
  change -(1 : F) = 1 at hi
  norm_num at hi

private theorem integral_scalar (a : F) :
    IsIntegral R (algebraMap F E a) ↔ IsIntegral R a :=
  isIntegral_algebraMap_iff (algebraMap F E).injective

private theorem integral_π : IsIntegral R π := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  have h : π ^ 2 = algebraMap F E (5 : F) := by
    ext <;> norm_num [π, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [h, integral_scalar, integralF]
  exact Padic.norm_p_lt_one.le

private theorem integralE (z : E) : IsIntegral R z ↔ IsIntegral R z.re ∧ IsIntegral R z.im := by
  constructor
  · intro hz
    have hc : IsIntegral R (star z) := by
      change IsIntegral R ((σ.toAlgHom.restrictScalars R) z)
      exact hz.map (σ.toAlgHom.restrictScalars R)
    have ht := hz.add hc
    rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star, integral_scalar,
      QuadraticAlgebra.trace_def] at ht
    have hr : IsIntegral R z.re := (integral_two_mul _).mp (by simpa using ht)
    refine ⟨hr, ?_⟩
    have h := (hz.sub ((integral_scalar _).mpr hr)).pow 2
    have he : (z - algebraMap F E z.re) ^ 2 = algebraMap F E (5 * z.im ^ 2) := by
      ext <;> simp [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_assoc]
    rw [he, integral_scalar, integralF_val] at h
    by_cases hi : z.im = 0
    · simp [hi]
    · rw [Padic.valuation_mul (by norm_num) (pow_ne_zero _ hi), Padic.valuation_pow,
        show (5 : F).valuation = 1 from Padic.valuation_p] at h
      rw [integralF_val]
      omega
  · rintro ⟨hr, hi⟩
    have he : z = algebraMap F E z.re + algebraMap F E z.im * π := by
      ext <;> simp [π, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [he]
    exact ((integral_scalar _).mpr hr).add (((integral_scalar _).mpr hi).mul integral_π)

private theorem τ_mul_re (z : E) : (τ * z).re = z.im := by
  simp [τ, QuadraticAlgebra.re_mul]

private theorem τ_mul_im (z : E) : (τ * z).im = z.re / 5 := by
  simp [τ, QuadraticAlgebra.im_mul, div_eq_mul_inv, mul_comm]

private theorem integral_τ_mul (z : E) :
    IsIntegral R (τ * z) ↔ IsIntegral R z.im ∧ IsIntegral R (z.re / 5) := by
  rw [integralE, τ_mul_re, τ_mul_im]

private theorem not_integral_τ : ¬ IsIntegral R τ := by
  intro h
  have hh := (integralF (1 / (5 : F))).mp ((integralE τ).mp h).2
  rw [norm_div, NormOneClass.norm_one, show ‖(5 : F)‖ = (5 : ℝ)⁻¹ from Padic.norm_p] at hh
  norm_num at hh

/- The hyperbolic plane and the maximal integral lattice generated by
   the first basis vector divided by the uniformizer and the second basis vector. -/

private def qF (w : W) : F :=
  2 * (w.1.re * w.2.re - 5 * w.1.im * w.2.im)

private def q (w : W) : E := algebraMap F E (qF w)

private theorem q_eq (w : W) : q w = w.1 * star w.2 + w.2 * star w.1 := by
  ext <;> simp [q, qF, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private def L : Submodule O W :=
  Submodule.span O ({((1 : E), 0), ((0 : E), 1)} : Set W)

private def M : Submodule O W :=
  Submodule.span O ({(τ, 0), ((0 : E), 1)} : Set W)

private theorem pair_span {s : E} {w : W} :
    w ∈ Submodule.span O ({(s, 0), ((0 : E), 1)} : Set W) ↔
      ∃ a b : O, (a : E) * s = w.1 ∧ (b : E) = w.2 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, h⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (a : E) * s + (b : E) * 0 = w.1 at h₁
    change (a : E) * 0 + (b : E) * 1 = w.2 at h₂
    exact ⟨a, b, by simpa using h₁, by simpa using h₂⟩
  · rintro ⟨a, b, h₁, h₂⟩
    refine ⟨a, b, Prod.ext ?_ ?_⟩
    · change (a : E) * s + (b : E) * 0 = w.1
      simpa using h₁
    · change (a : E) * 0 + (b : E) * 1 = w.2
      simpa using h₂

private theorem mem_L (w : W) :
    w ∈ L ↔ IsIntegral R w.1 ∧ IsIntegral R w.2 := by
  rw [L, pair_span]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    rw [mul_one] at ha
    exact ⟨ha ▸ a.property, hb ▸ b.property⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨w.1, ha⟩, ⟨w.2, hb⟩, mul_one _, rfl⟩

private theorem mem_M (w : W) :
    w ∈ M ↔ IsIntegral R (π * w.1) ∧ IsIntegral R w.2 := by
  rw [M, pair_span]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    have h : π * w.1 = (a : E) := by
      rw [← ha, mul_left_comm, πτ, mul_one]
    exact ⟨h ▸ a.property, hb ▸ b.property⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨π * w.1, ha⟩, ⟨w.2, hb⟩, ?_, rfl⟩
    rw [mul_right_comm, πτ, one_mul]

private theorem L_le_M : L ≤ M := by
  intro w hw
  rcases (mem_L w).mp hw with ⟨hx, hy⟩
  exact (mem_M w).mpr ⟨integral_π.mul hx, hy⟩

private theorem pi_first (z : E) : (π * z).re = 5 * z.im := by
  simp [π, QuadraticAlgebra.re_mul]

private theorem pi_second (z : E) : (π * z).im = z.re := by
  simp [π, QuadraticAlgebra.im_mul]

private theorem q_integral_iff (N : Submodule O W) :
    normIntegral (R := R) (F := F) q N ↔ ∀ w ∈ N, IsIntegral R (qF w) := by
  constructor
  · intro h w hw
    obtain ⟨a, ha⟩ := h w hw
    exact (algebraMap F E).injective ha ▸ a.property
  · intro h w hw
    exact ⟨⟨qF w, h w hw⟩, rfl⟩

private theorem M_integral : normIntegral (R := R) (F := F) q M := by
  rw [q_integral_iff]
  intro w hw
  obtain ⟨hx, hy⟩ := (mem_M w).mp hw
  rw [integralE, pi_first, pi_second] at hx
  rw [integralE] at hy
  apply (integral_two_mul _).mpr
  exact (hx.2.mul hy.1).sub ((hx.1.mul hy.2))

private theorem M_maximal {N : Submodule O W} (hMN : M ≤ N)
    (hN : normIntegral (R := R) (F := F) q N) : N = M := by
  rw [q_integral_iff] at hN
  apply le_antisymm _ hMN
  intro w hw
  have he : ((1 : E), 0) ∈ N := hMN (L_le_M ((mem_L _).mpr ⟨isIntegral_one, isIntegral_zero⟩))
  have hf : ((0 : E), 1) ∈ N := hMN ((mem_M _).mpr (by simp))
  have hπf : ((0 : E), π) ∈ N := hMN ((mem_M _).mpr ⟨by simp, integral_π⟩)
  have hτe : (τ, (0 : E)) ∈ N := hMN ((mem_M _).mpr (by simp [πτ]))
  have test (v : W) (hv : v ∈ N) : IsIntegral R (qF (w + v) - qF w) :=
    (hN _ (N.add_mem hw hv)).sub (hN _ hw)
  obtain ⟨x, y⟩ := w
  have hy1 : qF ((x, y) + (1, 0)) - qF (x, y) = 2 * y.re := by
    simp [qF]
    ring
  have hx1 : qF ((x, y) + (0, 1)) - qF (x, y) = 2 * x.re := by
    simp [qF]
    ring
  have hx2 : qF ((x, y) + (0, π)) - qF (x, y) = 2 * (-(5 * x.im)) := by
    simp [qF, π]
    ring
  have hy2 : qF ((x, y) + (τ, 0)) - qF (x, y) = 2 * (-y.im) := by
    simp [qF, τ]
    ring
  have hr := test _ he
  have hs := test _ hf
  have ht := test _ hπf
  have hu := test _ hτe
  rw [hy1, integral_two_mul] at hr
  rw [hx1, integral_two_mul] at hs
  rw [hx2, integral_two_mul] at ht
  rw [hy2, integral_two_mul] at hu
  rw [mem_M, integralE (π * x), pi_first, pi_second, integralE y]
  exact ⟨⟨by simpa using ht.neg, hs⟩, hr, by simpa using hu.neg⟩

private theorem M_lattice : isLattice M := by
  refine ⟨Submodule.fg_span (Set.toFinite _), ?_⟩
  apply top_unique
  intro w _
  have he : ((1 : E), 0) ∈ Submodule.span E (M : Set W) :=
    Submodule.subset_span (L_le_M ((mem_L _).mpr ⟨isIntegral_one, isIntegral_zero⟩))
  have hf : ((0 : E), 1) ∈ Submodule.span E (M : Set W) :=
    Submodule.subset_span (L_le_M ((mem_L _).mpr ⟨isIntegral_zero, isIntegral_one⟩))
  have hw : w.1 • ((1 : E), (0 : E)) + w.2 • ((0 : E), (1 : E)) = w := by
    ext <;> simp
  rw [← hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ hf)


/- Images of the maximal lattice under the standard lattice stabilizer. -/

private theorem at_least_one_divisible {a b : E}
    (ha : IsIntegral R a) (hb : IsIntegral R b) (hz : q (a, b) = 0) :
    IsIntegral R (τ * a) ∨ IsIntegral R (τ * b) := by
  rw [integral_τ_mul, integral_τ_mul]
  have ha' := (integralE a).mp ha
  have hb' := (integralE b).mp hb
  by_cases h : IsIntegral R (a.re / 5)
  · exact Or.inl ⟨ha'.2, h⟩
  right
  refine ⟨hb'.2, ?_⟩
  have har : a.re ≠ 0 := by
    intro hzero
    simp [hzero] at h
  rw [integralF_val, div_eq_mul_inv, Padic.valuation_mul har (inv_ne_zero (by norm_num)),
    Padic.valuation_inv, show (5 : F).valuation = 1 from Padic.valuation_p] at h
  have hval := (integralF_val _).mp ha'.1
  have hv : a.re.valuation = 0 := by omega
  have hn : ‖a.re‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation har, hv]
    simp
  have hq : qF (a, b) = 0 :=
    (algebraMap F E).injective (by simpa [q] using hz)
  have he : a.re * b.re = 5 * a.im * b.im := by
    simp only [qF] at hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (by norm_num))
  have he' : b.re / 5 = a.re⁻¹ * (a.im * b.im) := by
    field_simp
    linear_combination he
  rw [he']
  exact ((integralF _).mpr (by simp [norm_inv, hn])).mul (ha'.2.mul hb'.2)

private theorem stab_iff
    {V : Type*} [AddCommGroup V] [Module E V]
    {Q : V → E} {S : Set V} {g : V ≃ₗ[E] V} :
    g ∈ latticeStabilizer Q S ↔ (∀ w, Q (g w) = Q w) ∧ g '' S = S := Iff.rfl

private def flip : W ≃ₗ[E] W := LinearEquiv.prodComm E E E

private theorem flip_apply (w : W) : flip w = (w.2, w.1) := rfl

private theorem flip_q (w : W) : q (flip w) = q w := by
  rw [q_eq, q_eq, flip_apply, add_comm]

private theorem flip_mem_L :
    flip ∈ latticeStabilizer q (L : Set W) := by
  refine stab_iff.mpr ⟨flip_q, ?_⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_L _).mpr ((mem_L _).mp hv).symm
  · intro hw
    refine ⟨flip w, (mem_L _).mpr ((mem_L _).mp hw).symm, ?_⟩
    rfl

private theorem image_M_of_divisible (g : W ≃ₗ[E] W)
    (hg : g ∈ latticeStabilizer q (L : Set W))
    (hy : IsIntegral R (τ * (g (1, 0)).2)) :
    g '' (M : Set W) = (M : Set W) := by
  obtain ⟨hq, hL⟩ := stab_iff.mp hg
  let N := M.comap (g.restrictScalars O).toLinearMap
  have hgL : ∀ w ∈ L, g w ∈ L := by
    intro w hw
    change g w ∈ (L : Set W)
    rw [← hL]
    exact ⟨w, hw, rfl⟩
  have hMN : M ≤ N := by
    apply Submodule.span_le.mpr
    intro w hw
    rcases hw with hw | hw
    · have hx := (mem_L _).mp (hgL (1, 0) ((mem_L (1, 0)).mpr (by simp)))
      have he : g (τ, 0) = τ • g (1, 0) := by
        rw [← g.map_smul]
        congr 1
        simp
      have hπ : π * (g (τ, 0)).1 = (g (1, 0)).1 := by
        rw [he]
        change π * (τ * (g (1, 0)).1) = _
        rw [← mul_assoc, πτ, one_mul]
      change w = (τ, 0) at hw
      subst w
      change g (τ, 0) ∈ M
      refine (mem_M _).mpr ⟨?_, ?_⟩
      · exact hπ.symm ▸ hx.1
      · rw [he]
        exact hy
    · change w = (0, 1) at hw
      subst w
      exact L_le_M (hgL _ ((mem_L _).mpr (by simp)))
  have hNI : normIntegral (R := R) (F := F) q N := by
    intro w hw
    obtain ⟨a, ha⟩ := M_integral (g w) hw
    exact ⟨a, ha.trans (hq w)⟩
  have hNM := M_maximal hMN hNI
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact hMN hw
  · intro w hw
    refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
    rw [← hNM]
    change g (g.symm w) ∈ M
    simpa

private theorem image_M_cases
    (g : W ≃ₗ[E] W) (hg : g ∈ latticeStabilizer q (L : Set W)) :
    g '' (M : Set W) = (M : Set W) ∨
      g '' (M : Set W) = flip '' (M : Set W) := by
  obtain ⟨hq, hL⟩ := stab_iff.mp hg
  have he : g (1, 0) ∈ L := by
    change g (1, 0) ∈ (L : Set W)
    rw [← hL]
    exact ⟨_, (mem_L _).mpr (by simp), rfl⟩
  have hz : q ((g (1, 0)).1, (g (1, 0)).2) = 0 := by
    change q (g (1, 0)) = 0
    rw [hq]
    simp [q, qF]
  obtain ⟨ha, hb⟩ := (mem_L _).mp he
  rcases at_least_one_divisible ha hb hz with hx | hy
  · right
    have hm := image_M_of_divisible (flip * g) (mul_mem flip_mem_L hg) hx
    change (flip ∘ g) '' (M : Set W) = (M : Set W) at hm
    have h := congrArg (Set.image flip) hm
    have hflip (w : W) : flip (flip w) = w := rfl
    simpa only [Set.image_image, Function.comp_def, hflip] using h
  · exact Or.inl (image_M_of_divisible g hg hy)

private theorem orbit_upper :
    Cardinal.mk (MulAction.orbit (latticeStabilizer q (L : Set W)) (M : Set W)) ≤ 2 := by
  let K := latticeStabilizer q (L : Set W)
  let a : MulAction.orbit K (M : Set W) := ⟨M, MulAction.mem_orbit_self _⟩
  let b : MulAction.orbit K (M : Set W) :=
    ⟨flip '' (M : Set W), ⟨⟨flip, flip_mem_L⟩, rfl⟩⟩
  let f : Fin 2 → MulAction.orbit K (M : Set W) := ![a, b]
  have hf : Function.Surjective f := by
    rintro ⟨s, g, rfl⟩
    rcases image_M_cases (g : W ≃ₗ[E] W) g.property with h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
  simpa using Cardinal.mk_le_of_surjective hf

/- Three distinct images of the standard lattice under the maximal lattice stabilizer. -/

private def turn : W ≃ₗ[E] W where
  toFun w := (τ * w.2, -π * w.1)
  invFun w := (-τ * w.2, π * w.1)
  left_inv w := by
    have ht := πτ
    rcases w with ⟨x, y⟩
    apply Prod.ext
    · dsimp
      linear_combination (norm := ring) x * ht
    · dsimp
      linear_combination (norm := ring) y * ht
  right_inv w := by
    have ht := πτ
    rcases w with ⟨x, y⟩
    apply Prod.ext
    · dsimp
      linear_combination (norm := ring) x * ht
    · dsimp
      linear_combination (norm := ring) y * ht
  map_add' u v := by
    apply Prod.ext <;> simp [mul_add]
  map_smul' c u := by
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private def shear : W ≃ₗ[E] W where
  toFun w := (w.1 + τ * w.2, w.2)
  invFun w := (w.1 - τ * w.2, w.2)
  left_inv w := by apply Prod.ext <;> simp
  right_inv w := by apply Prod.ext <;> simp
  map_add' u v := by
    apply Prod.ext
    · simp [mul_add, add_assoc, add_left_comm]
    · rfl
  map_smul' c u := by
    apply Prod.ext
    · simp [smul_eq_mul, mul_add, mul_left_comm]
    · rfl

private theorem turn_q (w : W) : q (turn w) = q w := by
  rw [q_eq, q_eq]
  change τ * w.2 * star (-π * w.1) + -π * w.1 * star (τ * w.2) = _
  simp only [star_mul, star_neg, star_π, star_τ, neg_neg]
  linear_combination (norm := ring) (w.1 * star w.2 + w.2 * star w.1) * πτ

private theorem shear_q (w : W) : q (shear w) = q w := by
  rw [q_eq, q_eq]
  change (w.1 + τ * w.2) * star w.2 + w.2 * star (w.1 + τ * w.2) = _
  simp only [star_mul, star_add, star_τ]
  ring

private theorem turn_mem_M : turn ∈ latticeStabilizer q (M : Set W) := by
  refine stab_iff.mpr ⟨turn_q, ?_⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hx, hy⟩ := (mem_M _).mp hv
    apply (mem_M _).mpr
    change IsIntegral R (π * (τ * v.2)) ∧ IsIntegral R (-π * v.1)
    simpa only [← mul_assoc, πτ, one_mul, neg_mul] using And.intro hy hx.neg
  · intro hw
    obtain ⟨hx, hy⟩ := (mem_M _).mp hw
    refine ⟨turn.symm w, (mem_M _).mpr ?_, turn.apply_symm_apply w⟩
    change IsIntegral R (π * (-τ * w.2)) ∧ IsIntegral R (π * w.1)
    simpa only [mul_neg, ← mul_assoc, πτ, one_mul, neg_mul] using And.intro hy.neg hx

private theorem shear_mem_M : shear ∈ latticeStabilizer q (M : Set W) := by
  refine stab_iff.mpr ⟨shear_q, ?_⟩
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hx, hy⟩ := (mem_M _).mp hv
    apply (mem_M _).mpr
    change IsIntegral R (π * (v.1 + τ * v.2)) ∧ IsIntegral R v.2
    simpa only [mul_add, ← mul_assoc, πτ, one_mul] using And.intro (hx.add hy) hy
  · intro hw
    obtain ⟨hx, hy⟩ := (mem_M _).mp hw
    refine ⟨shear.symm w, (mem_M _).mpr ?_, shear.apply_symm_apply w⟩
    change IsIntegral R (π * (w.1 - τ * w.2)) ∧ IsIntegral R w.2
    simpa only [mul_sub, ← mul_assoc, πτ, one_mul] using And.intro (hx.sub hy) hy

private theorem tau_one_mem_shear : (τ, (1 : E)) ∈ shear '' (L : Set W) :=
  ⟨(0, 1), (mem_L _).mpr (by simp), by change (0 + τ * 1, 1) = _; simp⟩

private theorem tau_one_not_mem_L : (τ, (1 : E)) ∉ (L : Set W) :=
  fun h => not_integral_τ ((mem_L _).mp h).1

private theorem tau_one_not_mem_turn : (τ, (1 : E)) ∉ turn '' (L : Set W) := by
  rintro ⟨w, hw, he⟩
  have hy : -π * w.1 = 1 := congrArg Prod.snd he
  have ht : w.1 = -τ := by
    linear_combination (norm := ring) -τ * hy - w.1 * πτ
  exact not_integral_τ (by simpa [ht] using ((mem_L _).mp hw).1.neg)

private theorem tau_zero_mem_turn : (τ, (0 : E)) ∈ turn '' (L : Set W) :=
  ⟨(0, 1), (mem_L _).mpr (by simp), by change (τ * 1, -π * 0) = _; simp⟩

private theorem orbit_lower :
    3 ≤ Cardinal.mk (MulAction.orbit (latticeStabilizer q (M : Set W)) (L : Set W)) := by
  let K := latticeStabilizer q (M : Set W)
  let a : MulAction.orbit K (L : Set W) := ⟨L, MulAction.mem_orbit_self _⟩
  let b : MulAction.orbit K (L : Set W) :=
    ⟨turn '' (L : Set W), ⟨⟨turn, turn_mem_M⟩, rfl⟩⟩
  let c : MulAction.orbit K (L : Set W) :=
    ⟨shear '' (L : Set W), ⟨⟨shear, shear_mem_M⟩, rfl⟩⟩
  have hab : a ≠ b := by
    intro h
    have he : (L : Set W) = turn '' (L : Set W) := congrArg Subtype.val h
    exact not_integral_τ ((mem_L _).mp (he.symm ▸ tau_zero_mem_turn)).1
  have hac : a ≠ c := by
    intro h
    have he : (L : Set W) = shear '' (L : Set W) := congrArg Subtype.val h
    exact tau_one_not_mem_L (he.symm ▸ tau_one_mem_shear)
  have hbc : b ≠ c := by
    intro h
    have he : turn '' (L : Set W) = shear '' (L : Set W) := congrArg Subtype.val h
    exact tau_one_not_mem_turn (he.symm ▸ tau_one_mem_shear)
  let f : Fin 3 → MulAction.orbit K (L : Set W) := ![a, b, c]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact False.elim (hab h) | exact False.elim (hab h.symm) |
      exact False.elim (hac h) | exact False.elim (hac h.symm) |
      exact False.elim (hbc h) | exact False.elim (hbc h.symm)
  simpa using Cardinal.mk_le_of_injective hf

private theorem different_volumes : ¬ sameVolume q (L : Set W) (M : Set W) := by
  intro h
  have h' : (3 : Cardinal) ≤ 2 := orbit_lower.trans (h ▸ orbit_upper)
  norm_num at h'


/- Integral coordinates identifying the hyperbolic plane with the diagonal plane. -/

private theorem sqrt_minus_one : ∃ j : R, j ^ 2 = -1 := by
  let P : Polynomial R := Polynomial.X ^ 2 + 1
  have hP : P.aeval (2 : R) = 5 := by simp [P]; ring
  have hdP : P.derivative.aeval (2 : R) = 4 := by
    simp [P, Polynomial.derivative_pow]
    ring
  have h4 : ‖(4 : R)‖ = 1 := by
    change ‖((4 : ℕ) : R)‖ = 1
    rw [PadicInt.norm_natCast_eq_one_iff]
    decide
  have h5 : ‖(5 : R)‖ = (5 : ℝ)⁻¹ := by
    change ‖(5 : F)‖ = _
    exact Padic.norm_p
  have hH : ‖P.aeval (2 : R)‖ < ‖P.derivative.aeval (2 : R)‖ ^ 2 := by
    rw [hP, hdP, h4, h5]
    norm_num
  obtain ⟨j, hj, _⟩ := hensels_lemma hH
  have hj' : j ^ 2 + 1 = 0 := by simpa [P] using hj
  exact ⟨j, eq_neg_of_add_eq_zero_left hj'⟩

private def j : R := Classical.choose sqrt_minus_one

private def i : E := algebraMap F E (j : F)

private theorem i_sq : i * i = -1 := by
  have hj := Classical.choose_spec sqrt_minus_one
  change j ^ 2 = -1 at hj
  have h := congrArg (algebraMap R E) hj
  simpa [i, pow_two, IsScalarTower.algebraMap_apply R F E] using h

@[simp] private theorem star_i : star i = i := by
  ext <;> simp [i]

private theorem integral_i : IsIntegral R i :=
  (integral_scalar _).mpr (isIntegral_algebraMap (x := j))

private theorem integral_half : IsIntegral R ((2 : E)⁻¹) := by
  rw [← map_ofNat (algebraMap F E) 2, ← map_inv₀, integral_scalar, integralF, norm_inv, two_norm]
  norm_num

private def diagonalCoordinates : W ≃ₗ[E] W where
  toFun w := (w.1 + 2⁻¹ * w.2, i * (w.1 - 2⁻¹ * w.2))
  invFun w := (2⁻¹ * (w.1 - i * w.2), w.1 + i * w.2)
  left_inv w := by
    rcases w with ⟨x, y⟩
    have h := i_sq
    apply Prod.ext
    · dsimp
      linear_combination (norm := ring) -(2 : E)⁻¹ * (x - 2⁻¹ * y) * h
    · dsimp
      linear_combination (norm := ring) (x - 2⁻¹ * y) * h
  right_inv w := by
    rcases w with ⟨x, y⟩
    have h := i_sq
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      linear_combination (norm := ring) -(2 : E)⁻¹ * y * 2 * h
  map_add' u v := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' a u := by apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private def coordinates : W ≃ₗ[E] (Fin 2 → E) :=
  diagonalCoordinates.trans (LinearEquiv.finTwoArrow E E).symm

private theorem coordinates_apply (w : W) :
    (coordinates w 0, coordinates w 1) = diagonalCoordinates w := rfl

private theorem norm_coordinates (w : W) : diagonalNorm σ (coordinates w) = q w := by
  rw [diagonalNorm, Fin.sum_univ_two, σ_apply, σ_apply, q_eq]
  have he := coordinates_apply w
  rw [show coordinates w 0 = w.1 + 2⁻¹ * w.2 from congrArg Prod.fst he,
      show coordinates w 1 = i * (w.1 - 2⁻¹ * w.2) from congrArg Prod.snd he]
  simp only [star_add, star_mul, star_sub, star_inv₀, star_ofNat, star_i]
  linear_combination (norm := ring)
    (w.1 - 2⁻¹ * w.2) * (star w.1 - 2⁻¹ * star w.2) * i_sq

private theorem coordinate_integral (w : W) :
    coordinates w ∈ standardLattice R E 2 ↔ w ∈ L := by
  have he := coordinates_apply w
  constructor
  · intro hw
    have h0 : IsIntegral R (coordinates w 0) := hw 0
    have h1 : IsIntegral R (coordinates w 1) := hw 1
    have h : diagonalCoordinates.symm (coordinates w 0, coordinates w 1) = w := by
      rw [he, LinearEquiv.symm_apply_apply]
    apply (mem_L w).mpr
    rw [← h]
    exact ⟨integral_half.mul (h0.sub (integral_i.mul h1)), h0.add (integral_i.mul h1)⟩
  · intro hw
    obtain ⟨h0, h1⟩ := (mem_L _).mp hw
    intro k
    fin_cases k
    · change IsIntegral R (w.1 + 2⁻¹ * w.2)
      exact h0.add (integral_half.mul h1)
    · change IsIntegral R (i * (w.1 - 2⁻¹ * w.2))
      exact integral_i.mul (h0.sub (integral_half.mul h1))

private theorem image_L : coordinates '' (L : Set W) =
    (standardLattice R E 2 : Set (Fin 2 → E)) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (coordinate_integral _).mpr hw
  · intro hz
    refine ⟨coordinates.symm z, (coordinate_integral _).mp ?_, coordinates.apply_symm_apply z⟩
    rwa [LinearEquiv.apply_symm_apply]

private def M' : Submodule O (Fin 2 → E) :=
  M.map (coordinates.restrictScalars O).toLinearMap

private theorem image_M : coordinates '' (M : Set W) = (M' : Set (Fin 2 → E)) := rfl

private theorem standard_le_M' : standardLattice R E 2 ≤ M' := by
  intro z hz
  change z ∈ (M' : Set (Fin 2 → E))
  rw [← image_M]
  have hL : z ∈ coordinates '' (L : Set W) := image_L.symm ▸ hz
  obtain ⟨w, hw, rfl⟩ := hL
  exact ⟨w, L_le_M hw, rfl⟩

private theorem M'_lattice : isLattice M' := by
  obtain ⟨hfg, hspan⟩ := M_lattice
  refine ⟨hfg.map _, ?_⟩
  rw [← image_M]
  change Submodule.span E (coordinates.toLinearMap '' (M : Set W)) = ⊤
  rw [Submodule.span_image, hspan, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr coordinates.surjective

private theorem M'_integral : normIntegral (R := R) (F := F) (diagonalNorm σ) M' := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hz
  change ∃ a : integralClosure R F, algebraMap F E (a : F) = diagonalNorm σ (coordinates w)
  rw [norm_coordinates]
  exact M_integral w hw

private theorem M'_maximal {N : Submodule O (Fin 2 → E)} (hMN : M' ≤ N)
    (hN : normIntegral (R := R) (F := F) (diagonalNorm σ) N) : N = M' := by
  let P := N.comap (coordinates.restrictScalars O).toLinearMap
  have hMP : M ≤ P := fun w hw => hMN (show coordinates w ∈ M' from ⟨w, hw, rfl⟩)
  have hPI : normIntegral (R := R) (F := F) q P := by
    intro w hw
    rw [← norm_coordinates]
    exact hN _ hw
  have hPM := M_maximal hMP hPI
  refine le_antisymm (fun z hz => ?_) hMN
  have h : coordinates.symm z ∈ P := by
    change coordinates (coordinates.symm z) ∈ N
    simpa
  exact ⟨coordinates.symm z, hPM ▸ h, coordinates.apply_symm_apply z⟩

section Transport

variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] [Module E V] [Module E V']

private def conjugate (e : V ≃ₗ[E] V') (g : V ≃ₗ[E] V) : V' ≃ₗ[E] V' :=
  e.symm.trans (g.trans e)

private theorem conj_image (e : V ≃ₗ[E] V') (g : V ≃ₗ[E] V) (S : Set V) :
    conjugate e g '' (e '' S) = e '' (g '' S) := by
  rw [Set.image_image, Set.image_image]
  congr 1
  funext x
  change e (g (e.symm (e x))) = e (g x)
  rw [e.symm_apply_apply]

private theorem conj_stab (e : V ≃ₗ[E] V') {Q : V → E} {Q' : V' → E}
    (hQ : ∀ w, Q' (e w) = Q w) {S : Set V} {g : V ≃ₗ[E] V}
    (hg : g ∈ latticeStabilizer Q S) :
    conjugate e g ∈ latticeStabilizer Q' (e '' S) := by
  obtain ⟨hiso, hS⟩ := stab_iff.mp hg
  refine stab_iff.mpr ⟨?_, by rw [conj_image, hS]⟩
  intro x
  change Q' (e (g (e.symm x))) = Q' x
  rw [hQ, hiso, ← hQ, e.apply_symm_apply]

private theorem image_symm_image (e : V ≃ₗ[E] V') (S : Set V') :
    e '' (e.symm '' S) = S := by
  rw [Set.image_image]
  have h : (fun x => e (e.symm x)) = id := funext e.apply_symm_apply
  rw [h, Set.image_id]

private def orbit_coordinates (e : V ≃ₗ[E] V') {Q : V → E} {Q' : V' → E}
    (hQ : ∀ w, Q' (e w) = Q w) (S T : Set V) :
    MulAction.orbit (latticeStabilizer Q S) T ≃
      MulAction.orbit (latticeStabilizer Q' (e '' S)) (e '' T) := by
  have maps_orbit (x : MulAction.orbit (latticeStabilizer Q S) T) :
      e '' x.val ∈ MulAction.orbit (latticeStabilizer Q' (e '' S)) (e '' T) := by
    obtain ⟨g, hg⟩ := x.property
    refine ⟨⟨conjugate e g.val, conj_stab e hQ g.property⟩, ?_⟩
    change conjugate e g.val '' (e '' T) = e '' x.val
    rw [conj_image]
    exact congrArg (Set.image e) hg
  refine Equiv.ofBijective (fun x => ⟨e '' x.val, maps_orbit x⟩) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have he := congrArg (Set.image e.symm ∘ Subtype.val) h
    change e.symm '' (e '' x.val) = e.symm '' (e '' y.val) at he
    have hx : e.symm '' (e '' x.val) = x.val := image_symm_image e.symm x.val
    have hy : e.symm '' (e '' y.val) = y.val := image_symm_image e.symm y.val
    exact hx.symm.trans (he.trans hy)
  · intro y
    obtain ⟨g, hg⟩ := y.property
    have hQinv (w : V') : Q (e.symm w) = Q' w := by rw [← hQ, e.apply_symm_apply]
    have hg0 := conj_stab e.symm hQinv g.property
    change conjugate e.symm g.val ∈ latticeStabilizer Q (e.symm '' (e '' S)) at hg0
    have hS : e.symm '' (e '' S) = S := by
      simpa only [LinearEquiv.symm_symm] using image_symm_image e.symm S
    rw [hS] at hg0
    refine ⟨⟨e.symm '' y.val, ⟨⟨conjugate e.symm g.val, hg0⟩, ?_⟩⟩, ?_⟩
    · change conjugate e.symm g.val '' T = _
      have hT : e.symm '' (e '' T) = T := by
        simpa only [LinearEquiv.symm_symm] using image_symm_image e.symm T
      calc
        conjugate e.symm g.val '' T =
            conjugate e.symm g.val '' (e.symm '' (e '' T)) :=
          congrArg (Set.image (conjugate e.symm g.val)) hT.symm
        _ = e.symm '' (g.val '' (e '' T)) := conj_image e.symm g.val (e '' T)
        _ = e.symm '' y.val := congrArg (Set.image e.symm) hg
    · exact Subtype.ext (image_symm_image e y.val)

end Transport

private theorem different_diagonal_volumes :
    ¬ sameVolume (diagonalNorm σ) (standardLattice R E 2 : Set (Fin 2 → E))
      (M' : Set (Fin 2 → E)) := by
  have hL := Cardinal.mk_congr (orbit_coordinates coordinates norm_coordinates
    (L : Set W) (M : Set W))
  have hM := Cardinal.mk_congr (orbit_coordinates coordinates norm_coordinates
    (M : Set W) (L : Set W))
  rw [image_L, image_M] at hL hM
  intro h
  exact different_volumes (hL.trans (h.trans hM.symm))

private theorem different_diagonal_stabilizers :
    latticeStabilizer (diagonalNorm σ) (standardLattice R E 2 : Set (Fin 2 → E)) ≠
      latticeStabilizer (diagonalNorm σ) (M' : Set (Fin 2 → E)) := by
  intro he
  have hf := conj_stab coordinates norm_coordinates flip_mem_L
  rw [image_L, he, ← image_M] at hf
  have h : coordinates '' (flip '' (M : Set W)) = coordinates '' (M : Set W) :=
    (conj_image coordinates flip (M : Set W)).symm.trans (stab_iff.mp hf).2
  have hm : (τ, (0 : E)) ∈ M := (mem_M _).mpr (by simp [πτ])
  have hmem : (coordinates (0, τ)) ∈ coordinates '' (flip '' (M : Set W)) :=
    ⟨(0, τ), ⟨(τ, 0), hm, rfl⟩, rfl⟩
  rw [h] at hmem
  obtain ⟨w, hw, hw'⟩ := hmem
  have hw0 : w = (0, τ) := coordinates.injective hw'
  exact not_integral_τ ((mem_M (0, τ)).mp (hw0 ▸ hw)).2

private theorem quadratic_dimension : Module.finrank F E = 2 := by
  simpa using Module.finrank_eq_card_basis (QuadraticAlgebra.basis (R := F) (a := 5) (b := 0))

private theorem counterexample (h : type_of% @OMA.S_mo_73606.main) : False := by
  have hw := h 5 F E quadratic_dimension σ σ_nontrivial 2 (by decide) M'
    standard_le_M' M'_lattice M'_integral (fun _ hMN _ hN => M'_maximal hMN hN)
  exact different_diagonal_volumes (hw.2 different_diagonal_stabilizers)

end OMA.HermitianCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73606.main) :=
  OMA.HermitianCounterexample.counterexample
