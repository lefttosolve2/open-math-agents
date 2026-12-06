import OMAStatements.S_mo_303066
import Mathlib

/-!
# Disproof for MathOverflow 303066: Branching of antisymmetric square of an irreducible representation

We refute `OMA.S_mo_303066.main` using the Frobenius group `G = C₅ ⋊ C₄` of order 20 and its
index-2 dihedral subgroup `G' = D₅` of order 10:
- `ρ` is the 4-dimensional irreducible complex representation of `G`, which branches on `G'` as
  `ρ1' ⊕ ρ2'` (two 2-dimensional irreps of `G'` with `C₅`-eigenvalues `{ζ, ζ⁴}` and `{ζ², ζ³}`).
- `σ` is the 1-dimensional representation `σ(a, b) = i^b` of `G`, embedded in `[ρ ⊗ ρ]^-` via the
  antisymmetric tensor `(e₀ ⊗ e₂ - e₂ ⊗ e₀) + i (e₁ ⊗ e₃ - e₃ ⊗ e₁)`. Its restriction `σ'` to `G'`
  has trivial `C₅`-action.
- Every `C₅`-eigenvalue of `ρ1' ⊗ ρ2'` lies in `{ζ, ζ², ζ³, ζ⁴}`, so `σ'` cannot embed into
  `ρ1' ⊗ ρ2'`.
-/

namespace OMA.P_mo_303066

open OMA.S_mo_303066
open scoped TensorProduct

/-- Elements of the Frobenius group `C₅ ⋊ C₄` of order 20. -/
private structure G20 : Type where
  a : ZMod 5
  b : ZMod 4
  deriving DecidableEq

private instance : Fintype G20 :=
  Fintype.ofEquiv (ZMod 5 × ZMod 4)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def pow2 (b : ZMod 4) : ℕ := (2 ^ b.val) % 5

private lemma pow2_add : ∀ x y : ZMod 4, (pow2 x * pow2 y) % 5 = pow2 (x + y) := by
  decide

private lemma pow2_zero : (pow2 0 : ZMod 5) = 1 := by decide

private lemma pow2_zmod_add :
    ∀ x y : ZMod 4, (pow2 x : ZMod 5) * (pow2 y : ZMod 5) = pow2 (x + y) := by decide

private lemma pow2_zmod_neg :
    ∀ x : ZMod 4, (pow2 (-x) : ZMod 5) * (pow2 x : ZMod 5) = 1 := by decide

private lemma g10_mul_b :
    ∀ x y : ZMod 4, x.val % 2 = 0 → y.val % 2 = 0 → (x + y).val % 2 = 0 := by decide

private lemma g10_inv_b :
    ∀ x : ZMod 4, x.val % 2 = 0 → (-x).val % 2 = 0 := by decide

private def mulG20 (x y : G20) : G20 := ⟨x.a + (pow2 x.b : ZMod 5) * y.a, x.b + y.b⟩
private def oneG20 : G20 := ⟨0, 0⟩
private def invG20 (x : G20) : G20 := ⟨-((pow2 (-x.b) : ZMod 5) * x.a), -x.b⟩

private lemma mulG20_assoc (x y z : G20) : mulG20 (mulG20 x y) z = mulG20 x (mulG20 y z) := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; rcases z with ⟨za, zb⟩
  simp only [mulG20, G20.mk.injEq]
  refine ⟨?_, add_assoc xb yb zb⟩
  rw [mul_add, ← mul_assoc, pow2_zmod_add, add_assoc]

private lemma one_mulG20 (x : G20) : mulG20 oneG20 x = x := by
  rcases x with ⟨xa, xb⟩
  simp only [mulG20, oneG20, G20.mk.injEq]
  refine ⟨?_, zero_add xb⟩
  rw [pow2_zero, one_mul, zero_add]

private lemma mulG20_one (x : G20) : mulG20 x oneG20 = x := by
  rcases x with ⟨xa, xb⟩
  simp only [mulG20, oneG20, G20.mk.injEq]
  refine ⟨?_, add_zero xb⟩
  rw [mul_zero, add_zero]

private lemma inv_mulG20 (x : G20) : mulG20 (invG20 x) x = oneG20 := by
  rcases x with ⟨xa, xb⟩
  simp only [mulG20, invG20, oneG20, G20.mk.injEq]
  refine ⟨?_, neg_add_cancel xb⟩
  exact neg_add_cancel _

private instance : Group G20 where
  mul := mulG20
  one := oneG20
  inv := invG20
  mul_assoc := mulG20_assoc
  one_mul := one_mulG20
  mul_one := mulG20_one
  inv_mul_cancel := inv_mulG20

private lemma g10_b_cases : ∀ b : ZMod 4, b.val % 2 = 0 → b = 0 ∨ b = 2 := by decide

private def G10 : Subgroup G20 where
  carrier := {x : G20 | x.b.val % 2 = 0}
  mul_mem' hx hy := g10_mul_b _ _ hx hy
  one_mem' := by decide
  inv_mem' hx := g10_inv_b _ hx

private noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma hζ_prim : IsPrimitiveRoot ζ 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

private lemma hζ_pow : ζ ^ 5 = 1 := hζ_prim.pow_eq_one

private lemma hζ_ne0 : ζ ≠ 0 := hζ_prim.ne_zero (by decide)

private lemma hζ_mod (m : ℕ) : ζ ^ m = ζ ^ (m % 5) := by
  conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hζ_pow, one_pow, one_mul]

private lemma hζ_ne_one {k : ℕ} (hk0 : 0 < k) (hk5 : k < 5) : ζ ^ k ≠ 1 :=
  hζ_prim.pow_ne_one_of_pos_of_lt hk0.ne' hk5

private lemma hζ_pow_inj {a b : ℕ} (ha : a < 5) (hb : b < 5) (hab : a ≠ b) : ζ ^ a ≠ ζ ^ b := by
  intro heq
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hmul : ζ ^ (b - a) * ζ ^ a = 1 * ζ ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
    have h1 := mul_right_cancel₀ (pow_ne_zero a hζ_ne0) hmul
    exact hζ_ne_one (by omega) (by omega) h1
  · have hmul : ζ ^ (a - b) * ζ ^ b = 1 * ζ ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq]
    have h1 := mul_right_cancel₀ (pow_ne_zero b hζ_ne0) hmul
    exact hζ_ne_one (by omega) (by omega) h1

private lemma pow2_ne_of_ne : ∀ j₁ j₂ : ZMod 4, j₁ ≠ j₂ → pow2 j₁ ≠ pow2 j₂ := by
  decide

private lemma pow2_ζ_inj {j₁ j₂ : ZMod 4} (h : j₁ ≠ j₂) : ζ ^ pow2 j₁ ≠ ζ ^ pow2 j₂ :=
  hζ_pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (pow2_ne_of_ne j₁ j₂ h)

private lemma hζ_zmod_mul_pow2 (a : ZMod 5) (b j : ZMod 4) :
    ζ ^ (a.val * pow2 (j + b)) = ζ ^ (((pow2 b : ZMod 5) * a).val * pow2 j) := by
  rw [hζ_mod (a.val * pow2 (j + b)), hζ_mod (((pow2 b : ZMod 5) * a).val * pow2 j)]
  congr 1
  have h1 : (a.val * pow2 (j + b)) % 5 = (a.val * ((pow2 b * pow2 j) % 5)) % 5 := by
    rw [pow2_add b j, add_comm b j]
  have h2 : (((pow2 b : ZMod 5) * a).val * pow2 j) % 5 = ((pow2 b * a.val) * pow2 j) % 5 := by
    rw [ZMod.val_mul, ZMod.val_natCast]
    simp [Nat.mul_mod]
  rw [h1, h2]
  simp only [Nat.mul_mod_mod]
  ring_nf

private lemma hζ_pow_mul_zmod (u v : ZMod 5) (k : ℕ) :
    ζ ^ ((u + v).val * k) = ζ ^ (u.val * k) * ζ ^ (v.val * k) := by
  have hl : ((u + v).val * k) % 5 = ((u + v) * (k : ZMod 5)).val := by
    rw [← ZMod.val_natCast (n := 5) ((u + v).val * k), Nat.cast_mul, ZMod.natCast_zmod_val]
  have hr : (u.val * k + v.val * k) % 5 = (u * (k : ZMod 5) + v * (k : ZMod 5)).val := by
    rw [← ZMod.val_natCast (n := 5) (u.val * k + v.val * k), Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hmod : ((u + v).val * k) % 5 = (u.val * k + v.val * k) % 5 := by
    rw [hl, hr, add_mul]
  rw [← pow_add, hζ_mod ((u + v).val * k), hζ_mod (u.val * k + v.val * k), hmod]

private noncomputable def ρLinear (g : G20) : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) where
  toFun v j := ζ ^ (g.a.val * pow2 j) * v (j + g.b)
  map_add' u v := by ext j; simp [mul_add]
  map_smul' c v := by ext j; simp; ring

private lemma twoDim_mul_exp (k₀ k₁ : ℕ) (hsum : k₀ + k₁ = 5) (xa ya : ZMod 5) :
    ((xa + (pow2 2 : ZMod 5) * ya).val * k₀) % 5 = (xa.val * k₀ + ya.val * k₁) % 5 := by
  have hk01 : (k₀ : ZMod 5) + (k₁ : ZMod 5) = 0 := by
    rw [← Nat.cast_add, hsum]
    decide
  have hpow22 : (pow2 2 : ZMod 5) = 4 := by decide
  have hk4 : (k₁ : ZMod 5) = 4 * (k₀ : ZMod 5) := by
    have h4 : (4 : ZMod 5) = -1 := by decide
    rw [h4, neg_one_mul]
    exact eq_neg_of_add_eq_zero_right hk01
  have hl : ((xa + (pow2 2 : ZMod 5) * ya).val * k₀) % 5 =
      ((xa + (pow2 2 : ZMod 5) * ya) * (k₀ : ZMod 5)).val := by
    rw [← ZMod.val_natCast (n := 5) ((xa + (pow2 2 : ZMod 5) * ya).val * k₀), Nat.cast_mul,
      ZMod.natCast_zmod_val]
  have hr : (xa.val * k₀ + ya.val * k₁) % 5 =
      (xa * (k₀ : ZMod 5) + ya * (k₁ : ZMod 5)).val := by
    rw [← ZMod.val_natCast (n := 5) (xa.val * k₀ + ya.val * k₁), Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hl, hr, hpow22, hk4]
  congr 1
  ring

private noncomputable def ρ : Representation ℂ G20 (ZMod 4 → ℂ) where
  toFun := ρLinear
  map_one' := by
    apply LinearMap.ext
    intro v
    ext j
    change ζ ^ ((oneG20.a).val * pow2 j) * v (j + oneG20.b) = v j
    simp [oneG20]
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    ext j
    change ζ ^ ((x.a + (pow2 x.b : ZMod 5) * y.a).val * pow2 j) * v (j + (x.b + y.b)) =
      ζ ^ (x.a.val * pow2 j) * (ζ ^ (y.a.val * pow2 (j + x.b)) * v (j + x.b + y.b))
    rw [hζ_zmod_mul_pow2 y.a x.b j, hζ_pow_mul_zmod, mul_assoc, add_assoc]

private lemma ρ_apply (g : G20) (v : ZMod 4 → ℂ) (j : ZMod 4) :
    ρ g v j = ζ ^ (g.a.val * pow2 j) * v (j + g.b) :=
  rfl

private noncomputable def σLinear (g : G20) : ℂ →ₗ[ℂ] ℂ :=
  (Complex.I ^ g.b.val) • LinearMap.id

private noncomputable def σ : Representation ℂ G20 ℂ where
  toFun := σLinear
  map_one' := by
    apply LinearMap.ext
    intro x
    change Complex.I ^ oneG20.b.val • x = x
    simp [oneG20]
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    have hb : (Complex.I : ℂ) ^ (x.b + y.b).val = Complex.I ^ x.b.val * Complex.I ^ y.b.val := by
      rw [ZMod.val_add]
      have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
        norm_num
      conv_rhs => rw [← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (x.b.val + y.b.val) 4, pow_add, pow_mul, h4, one_pow, one_mul]
    change (Complex.I : ℂ) ^ (x.b + y.b).val * z =
      Complex.I ^ x.b.val * (Complex.I ^ y.b.val * z)
    rw [hb, mul_assoc]

private lemma σ_apply (g : G20) (z : ℂ) :
    σ g z = Complex.I ^ g.b.val * z :=
  rfl

private noncomputable def σ' : Representation ℂ G10 ℂ :=
  σ.comp G10.subtype

private noncomputable def twoDimLinear (k₀ k₁ : ℕ) (g : G10) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v k :=
    let e : ℕ := if k = 0 then k₀ else k₁
    let idx : Fin 2 := if g.1.b = 0 then k else k + 1
    ζ ^ (g.1.a.val * e) * v idx
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp; ring

private lemma twoDimLinear_apply_zero (k₀ k₁ : ℕ) (g : G10) (v : Fin 2 → ℂ) :
    twoDimLinear k₀ k₁ g v 0 =
      ζ ^ (g.1.a.val * k₀) * v (if g.1.b = 0 then 0 else 1) := rfl

private lemma twoDimLinear_apply_one (k₀ k₁ : ℕ) (g : G10) (v : Fin 2 → ℂ) :
    twoDimLinear k₀ k₁ g v 1 =
      ζ ^ (g.1.a.val * k₁) * v (if g.1.b = 0 then 1 else 0) := rfl

private lemma twoDimLinear_mul_apply (k₀ k₁ : ℕ) (x y : G10) (v : Fin 2 → ℂ) (k : Fin 2) :
    (twoDimLinear k₀ k₁ x * twoDimLinear k₀ k₁ y) v k =
      twoDimLinear k₀ k₁ x (twoDimLinear k₀ k₁ y v) k := rfl

private lemma g20_mul_a (x y : G20) :
    (x * y).a = x.a + (pow2 x.b : ZMod 5) * y.a := rfl

private lemma g20_mul_b (x y : G20) :
    (x * y).b = x.b + y.b := rfl

private noncomputable def twoDimRep (k₀ k₁ : ℕ) (hsum : k₀ + k₁ = 5) :
    Representation ℂ G10 (Fin 2 → ℂ) where
  toFun := twoDimLinear k₀ k₁
  map_one' := by
    apply LinearMap.ext
    intro v
    ext k
    fin_cases k
    · change ζ ^ (oneG20.a.val * k₀) * v (if oneG20.b = 0 then 0 else 0 + 1) = v 0
      simp [oneG20]
    · change ζ ^ (oneG20.a.val * k₁) * v (if oneG20.b = 0 then 1 else 1 + 1) = v 1
      simp [oneG20]
  map_mul' x y := by
    apply LinearMap.ext
    intro v
    ext k
    rcases x with ⟨⟨xa, xb⟩, hxb⟩
    rcases y with ⟨⟨ya, yb⟩, hyb⟩
    have h2ne0 : (2 : ZMod 4) ≠ 0 := by decide
    have h02 : (0 : ZMod 4) + 2 = 2 := by decide
    have h20 : (2 : ZMod 4) + 0 = 2 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have hp0 : (pow2 0 : ZMod 5) = 1 := by decide
    have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rw [twoDimLinear_mul_apply]
    rcases g10_b_cases xb hxb with rfl | rfl <;> rcases g10_b_cases yb hyb with rfl | rfl <;>
      rcases hfin2 k with rfl | rfl
    · simp [twoDimLinear_apply_zero, g20_mul_a, g20_mul_b, hp0]
      rw [hζ_pow_mul_zmod, mul_assoc]
    · simp [twoDimLinear_apply_one, g20_mul_a, g20_mul_b, hp0]
      rw [hζ_pow_mul_zmod, mul_assoc]
    · simp [twoDimLinear_apply_zero, g20_mul_a, g20_mul_b, h02, h2ne0, hp0]
      rw [hζ_pow_mul_zmod, mul_assoc]
    · simp [twoDimLinear_apply_one, g20_mul_a, g20_mul_b, h02, h2ne0, hp0]
      rw [hζ_pow_mul_zmod, mul_assoc]
    · simp [twoDimLinear_apply_zero, twoDimLinear_apply_one, g20_mul_a, g20_mul_b,
        h20, h2ne0]
      rw [← mul_assoc, ← pow_add, hζ_mod (xa.val * k₀ + ya.val * k₁),
        hζ_mod ((xa + (pow2 2 : ZMod 5) * ya).val * k₀), twoDim_mul_exp k₀ k₁ hsum xa ya]
    · simp [twoDimLinear_apply_one, twoDimLinear_apply_zero, g20_mul_a, g20_mul_b,
        h20, h2ne0]
      rw [← mul_assoc, ← pow_add, hζ_mod (xa.val * k₁ + ya.val * k₀),
        hζ_mod ((xa + (pow2 2 : ZMod 5) * ya).val * k₁), twoDim_mul_exp k₁ k₀ (by omega) xa ya]
    · simp [twoDimLinear_apply_zero, twoDimLinear_apply_one, g20_mul_a, g20_mul_b,
        h22, h2ne0]
      rw [← mul_assoc, ← pow_add, hζ_mod (xa.val * k₀ + ya.val * k₁),
        hζ_mod ((xa + (pow2 2 : ZMod 5) * ya).val * k₀), twoDim_mul_exp k₀ k₁ hsum xa ya]
    · simp [twoDimLinear_apply_one, twoDimLinear_apply_zero, g20_mul_a, g20_mul_b,
        h22, h2ne0]
      rw [← mul_assoc, ← pow_add, hζ_mod (xa.val * k₁ + ya.val * k₀),
        hζ_mod ((xa + (pow2 2 : ZMod 5) * ya).val * k₁), twoDim_mul_exp k₁ k₀ (by omega) xa ya]

private noncomputable def ρ1' : Representation ℂ G10 (Fin 2 → ℂ) :=
  twoDimRep 1 4 rfl

private noncomputable def ρ2' : Representation ℂ G10 (Fin 2 → ℂ) :=
  twoDimRep 2 3 rfl

private lemma subrep_nontrivial {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {r : Representation ℂ G V} (v₀ : V) (hv₀ : v₀ ≠ 0) : Nontrivial (Subrepresentation r) :=
  ⟨⟨⊥, ⊤, fun h => by
    have : v₀ ∈ (⊥ : Submodule ℂ V) := by
      change v₀ ∈ (⊥ : Subrepresentation r).toSubmodule
      rw [h]; trivial
    rw [Submodule.mem_bot] at this
    exact hv₀ this⟩⟩

private lemma one_dim_irred {G : Type*} [Group G] (r : Representation ℂ G ℂ) :
    Representation.IsIrreducible r := by
  have : Nontrivial (Subrepresentation r) := subrep_nontrivial (1 : ℂ) one_ne_zero
  refine ⟨fun H => ?_⟩
  by_cases hbot : H.toSubmodule = ⊥
  · left; exact Subrepresentation.ext hbot
  · right
    obtain ⟨v, hvH, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    apply Subrepresentation.ext
    change H.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : ℂ) ∈ H.toSubmodule := by
      simpa [hv0] using H.toSubmodule.smul_mem v⁻¹ hvH
    simpa using H.toSubmodule.smul_mem x h1

private lemma twoDimRep_irred (k₀ k₁ : ℕ) (hsum : k₀ + k₁ = 5) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hne : k₀ ≠ k₁) : Representation.IsIrreducible (twoDimRep k₀ k₁ hsum) := by
  have : Nontrivial (Subrepresentation (twoDimRep k₀ k₁ hsum)) :=
    subrep_nontrivial (Pi.single 0 (1 : ℂ)) (by intro h; have := congrFun h 0; simp at this)
  refine ⟨fun H => ?_⟩
  by_cases hbot : H.toSubmodule = ⊥
  · left; exact Subrepresentation.ext hbot
  · right
    obtain ⟨v, hvH, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let a1 : G10 := ⟨⟨1, 0⟩, by change (0 : ZMod 4).val % 2 = 0; decide⟩
    let b2 : G10 := ⟨⟨0, 2⟩, by change (2 : ZMod 4).val % 2 = 0; decide⟩
    have h2ne0 : (2 : ZMod 4) ≠ 0 := by decide
    have hdiff : ζ ^ k₀ ≠ ζ ^ k₁ := hζ_pow_inj (by omega) (by omega) hne
    have h01_mem : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule ∧
        (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule := by
      by_cases hv00 : v 0 = 0
      · have hv10 : v 1 ≠ 0 := fun h1 => hv0 (funext fun i => by fin_cases i <;> assumption)
        have hsingle1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule := by
          have hv1_eq : (v 1)⁻¹ • v = Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [hv00, hv10]
          rw [← hv1_eq]
          exact H.toSubmodule.smul_mem _ hvH
        have hsingle0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule := by
          have hswap : twoDimRep k₀ k₁ hsum b2 (Pi.single 1 1) = Pi.single 0 1 := by
            ext i; fin_cases i <;> simp [twoDimRep, twoDimLinear, b2, h2ne0]
          rw [← hswap]
          exact H.apply_mem_toSubmodule b2 hsingle1
        exact ⟨hsingle0, hsingle1⟩
      · let w : Fin 2 → ℂ := twoDimRep k₀ k₁ hsum a1 v - ζ ^ k₁ • v
        have hwH : w ∈ H.toSubmodule :=
          H.toSubmodule.sub_mem (H.apply_mem_toSubmodule a1 hvH) (H.toSubmodule.smul_mem _ hvH)
        have hv15 : (1 : ZMod 5).val = 1 := by decide
        have hw0 : w 0 = (ζ ^ k₀ - ζ ^ k₁) * v 0 := by
          simp [w, twoDimRep, twoDimLinear, a1, hv15, sub_mul]
        have hw1 : w 1 = 0 := by
          simp [w, twoDimRep, twoDimLinear, a1, hv15]
        have hw0_ne : w 0 ≠ 0 := by
          rw [hw0]
          exact mul_ne_zero (sub_ne_zero.mpr hdiff) hv00
        have hsingle0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule := by
          have hw_eq : (w 0)⁻¹ • w = Pi.single 0 1 := by
            ext i; fin_cases i <;> simp [hw1, hw0_ne]
          rw [← hw_eq]
          exact H.toSubmodule.smul_mem _ hwH
        have hsingle1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ H.toSubmodule := by
          have hswap : twoDimRep k₀ k₁ hsum b2 (Pi.single 0 1) = Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [twoDimRep, twoDimLinear, b2, h2ne0]
          rw [← hswap]
          exact H.apply_mem_toSubmodule b2 hsingle0
        exact ⟨hsingle0, hsingle1⟩
    apply Subrepresentation.ext
    change H.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact H.toSubmodule.add_mem (H.toSubmodule.smul_mem _ h01_mem.1)
      (H.toSubmodule.smul_mem _ h01_mem.2)

private lemma ρ_irred : Representation.IsIrreducible ρ := by
  have : Nontrivial (Subrepresentation ρ) :=
    subrep_nontrivial (Pi.single 0 (1 : ℂ)) (by intro h; have := congrFun h 0; simp at this)
  refine ⟨fun H => ?_⟩
  by_cases hbot : H.toSubmodule = ⊥
  · left; exact Subrepresentation.ext hbot
  · right
    obtain ⟨v, hvH, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex : ∃ j₀ : ZMod 4, v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    let a1 : G20 := ⟨1, 0⟩
    let kill (j₁ : ZMod 4) (u : ZMod 4 → ℂ) : ZMod 4 → ℂ := ρ a1 u - ζ ^ pow2 j₁ • u
    have hkill_mem (j₁ : ZMod 4) (u : ZMod 4 → ℂ) (hu : u ∈ H.toSubmodule) :
        kill j₁ u ∈ H.toSubmodule :=
      H.toSubmodule.sub_mem (H.apply_mem_toSubmodule a1 hu) (H.toSubmodule.smul_mem _ hu)
    have hkill_val (j₁ j : ZMod 4) (u : ZMod 4 → ℂ) :
        kill j₁ u j = (ζ ^ pow2 j - ζ ^ pow2 j₁) * u j := by
      have hv15 : (1 : ZMod 5).val = 1 := by decide
      simp [kill, ρ, ρLinear, a1, hv15, sub_mul]
    let w : ZMod 4 → ℂ := kill (j₀ + 1) (kill (j₀ + 2) (kill (j₀ + 3) v))
    have hwH : w ∈ H.toSubmodule := hkill_mem _ _ (hkill_mem _ _ (hkill_mem _ _ hvH))
    have hw_j₀ : w j₀ ≠ 0 := by
      simp only [w, hkill_val]
      refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ hj₀))
      · exact sub_ne_zero.mpr (pow2_ζ_inj (by intro h; exact absurd (show (1 : ZMod 4) = 0 by linear_combination -h) (by decide)))
      · exact sub_ne_zero.mpr (pow2_ζ_inj (by intro h; exact absurd (show (2 : ZMod 4) = 0 by linear_combination -h) (by decide)))
      · exact sub_ne_zero.mpr (pow2_ζ_inj (by intro h; exact absurd (show (3 : ZMod 4) = 0 by linear_combination -h) (by decide)))
    have zmod4_other : ∀ x y : ZMod 4, y ≠ x → y = x + 1 ∨ y = x + 2 ∨ y = x + 3 := by decide
    have hw_other : ∀ j : ZMod 4, j ≠ j₀ → w j = 0 := by
      intro j hj
      rcases zmod4_other j₀ j hj with rfl | rfl | rfl <;> simp [w, hkill_val]
    have hsingle_j₀ : (Pi.single j₀ (1 : ℂ) : ZMod 4 → ℂ) ∈ H.toSubmodule := by
      have hweq : (w j₀)⁻¹ • w = Pi.single j₀ 1 := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [hw_j₀]
        · simp [hw_other j hj, hj]
      rw [← hweq]
      exact H.toSubmodule.smul_mem _ hwH
    have hsingle_all : ∀ j : ZMod 4, (Pi.single j (1 : ℂ) : ZMod 4 → ℂ) ∈ H.toSubmodule := by
      intro j
      let bshift : G20 := ⟨0, j₀ - j⟩
      have heq : ρ bshift (Pi.single j₀ 1) = Pi.single j 1 := by
        ext k
        rw [ρ_apply]
        have h05 : (0 : ZMod 5).val = 0 := by decide
        simp only [bshift, h05, zero_mul, pow_zero, one_mul]
        by_cases hk : k = j
        · subst hk
          have hkj : k + (j₀ - k) = j₀ := by ring
          rw [hkj, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : k + (j₀ - j) ≠ j₀ := fun h => hk (by linear_combination h)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
      rw [← heq]
      exact H.apply_mem_toSubmodule bshift hsingle_j₀
    apply Subrepresentation.ext
    change H.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : ZMod 4, x j • Pi.single j 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact H.toSubmodule.sum_mem fun j _ => H.toSubmodule.smul_mem _ (hsingle_all j)

private noncomputable def equivσ : Representation.Equiv (σ.comp G10.subtype) σ' where
  toLinearEquiv := LinearEquiv.refl ℂ ℂ
  isIntertwining' _ := rfl

private noncomputable def branchEquiv : (ZMod 4 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) where
  toFun v := (fun k => if k = 0 then v 0 else v 2, fun k => if k = 0 then v 1 else v 3)
  map_add' _ _ := by ext k <;> fin_cases k <;> rfl
  map_smul' _ _ := by ext k <;> fin_cases k <;> rfl
  invFun p j := match j with
    | 0 => p.1 0
    | 1 => p.2 0
    | 2 => p.1 1
    | 3 => p.2 1
  left_inv v := by ext j; fin_cases j <;> rfl
  right_inv p := by ext k <;> fin_cases k <;> rfl

private noncomputable def equivρ :
    Representation.Equiv (ρ.comp G10.subtype) (ρ1'.prod ρ2') where
  toLinearEquiv := branchEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    rcases g with ⟨⟨a, b⟩, hb⟩
    have h2ne0 : (2 : ZMod 4) ≠ 0 := by decide
    have h0add2 : (0 : ZMod 4) + 2 = 2 := by decide
    have h1add2 : (1 : ZMod 4) + 2 = 3 := by decide
    have h2add2 : (2 : ZMod 4) + 2 = 0 := by decide
    have h3add2 : (3 : ZMod 4) + 2 = 1 := by decide
    have hp0 : pow2 0 = 1 := by decide
    have hp1 : pow2 1 = 2 := by decide
    have hp2 : pow2 2 = 4 := by decide
    have hp3 : pow2 3 = 3 := by decide
    rcases g10_b_cases b hb with rfl | rfl <;> apply Prod.ext <;> ext k <;> fin_cases k
    · simp [branchEquiv, ρ, ρLinear, ρ1', twoDimRep, twoDimLinear, hp0]
    · simp [branchEquiv, ρ, ρLinear, ρ1', twoDimRep, twoDimLinear, hp2]
    · simp [branchEquiv, ρ, ρLinear, ρ2', twoDimRep, twoDimLinear, hp1]
    · simp [branchEquiv, ρ, ρLinear, ρ2', twoDimRep, twoDimLinear, hp3]
    · simp [branchEquiv, ρ, ρLinear, ρ1', twoDimRep, twoDimLinear, h2ne0, hp0, h0add2]
    · simp [branchEquiv, ρ, ρLinear, ρ1', twoDimRep, twoDimLinear, h2ne0, hp2, h2add2]
    · simp [branchEquiv, ρ, ρLinear, ρ2', twoDimRep, twoDimLinear, h2ne0, hp1, h1add2]
    · simp [branchEquiv, ρ, ρLinear, ρ2', twoDimRep, twoDimLinear, h2ne0, hp3, h3add2]

private noncomputable def eVec (i : ZMod 4) : ZMod 4 → ℂ := Pi.single i 1

private noncomputable def t₀Vec : (ZMod 4 → ℂ) ⊗[ℂ] (ZMod 4 → ℂ) :=
  (eVec 0 ⊗ₜ eVec 2 - eVec 2 ⊗ₜ eVec 0) + Complex.I • (eVec 1 ⊗ₜ eVec 3 - eVec 3 ⊗ₜ eVec 1)

private lemma ht₀Vec : t₀Vec ∈ (antisymmSubrep ρ).toSubmodule := by
  rw [antisymmSubrep, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  simp only [t₀Vec, map_add, map_sub, map_smul, TensorProduct.comm_tmul]
  module

private noncomputable def embedσMap : ℂ →ₗ[ℂ] (antisymmSubrep ρ).toSubmodule where
  toFun c := c • ⟨t₀Vec, ht₀Vec⟩
  map_add' a b := by apply Subtype.ext; simp [add_smul]
  map_smul' a b := by apply Subtype.ext; simp [smul_smul]

private noncomputable def embedσ : σ.IntertwiningMap (antisymmSubrep ρ).toRepresentation where
  toLinearMap := embedσMap
  isIntertwining' := by
    intro g
    apply LinearMap.ext_ring
    apply Subtype.ext
    have hs : σ g 1 = Complex.I ^ g.b.val := by
      rw [σ_apply, mul_one]
    have h1_rhs : embedσMap 1 = ⟨t₀Vec, ht₀Vec⟩ := Subtype.ext (one_smul ℂ t₀Vec)
    simp only [LinearMap.comp_apply, h1_rhs]
    change (σ g 1) • t₀Vec = ((ρ.tprod ρ) g) t₀Vec
    rw [hs]
    symm
    have hρ_single (a : ZMod 5) (b i : ZMod 4) :
        ρ ⟨a, b⟩ (eVec i) = ζ ^ (a.val * pow2 (i - b)) • eVec (i - b) := by
      ext k
      rw [ρ_apply]
      simp only [eVec, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i - b
      · subst hk
        have heq : (i - b) + b = i := sub_add_cancel i b
        rw [heq, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · have hne : k + b ≠ i := fun h => hk (eq_sub_of_add_eq h)
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk, mul_zero, mul_zero]
    have hact (a : ZMod 5) (b i j : ZMod 4) (hsum : pow2 (i - b) + pow2 (j - b) = 5) :
        (ρ.tprod ρ) ⟨a, b⟩ (eVec i ⊗ₜ eVec j) = eVec (i - b) ⊗ₜ eVec (j - b) := by
      change TensorProduct.map (ρ ⟨a, b⟩) (ρ ⟨a, b⟩) (eVec i ⊗ₜ eVec j) = _
      rw [TensorProduct.map_tmul, hρ_single, hρ_single]
      have h1 : ζ ^ (a.val * pow2 (i - b)) * ζ ^ (a.val * pow2 (j - b)) = 1 := by
        rw [← pow_add, ← mul_add, hsum, mul_comm, pow_mul, hζ_pow, one_pow]
      have hstep : (ζ ^ (a.val * pow2 (i - b)) • eVec (i - b)) ⊗ₜ[ℂ]
            (ζ ^ (a.val * pow2 (j - b)) • eVec (j - b)) =
          (ζ ^ (a.val * pow2 (i - b)) * ζ ^ (a.val * pow2 (j - b))) •
            (eVec (i - b) ⊗ₜ[ℂ] eVec (j - b)) := by
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        module
      rw [hstep, h1, one_smul]
    rcases g with ⟨a, b⟩
    have hb_cases : ∀ b' : ZMod 4, b' = 0 ∨ b' = 1 ∨ b' = 2 ∨ b' = 3 := by decide
    have h04 : (0 : ZMod 4).val = 0 := by decide
    have h14 : (1 : ZMod 4).val = 1 := by decide
    have h24 : (2 : ZMod 4).val = 2 := by decide
    have h34 : (3 : ZMod 4).val = 3 := by decide
    dsimp only [t₀Vec]
    simp only [map_add, map_sub, map_smul]
    rcases hb_cases b with rfl | rfl | rfl | rfl
    · rw [hact a 0 0 2 (by decide), hact a 0 2 0 (by decide),
        hact a 0 1 3 (by decide), hact a 0 3 1 (by decide)]
      simp only [sub_zero, h04, pow_zero, one_smul]
    · rw [hact a 1 0 2 (by decide), hact a 1 2 0 (by decide),
        hact a 1 1 3 (by decide), hact a 1 3 1 (by decide)]
      simp only [show (0 : ZMod 4) - 1 = 3 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
        show (1 : ZMod 4) - 1 = 0 by decide, show (3 : ZMod 4) - 1 = 2 by decide, h14, pow_one]
      rw [smul_add, smul_sub, smul_smul, Complex.I_mul_I]
      module
    · rw [hact a 2 0 2 (by decide), hact a 2 2 0 (by decide),
        hact a 2 1 3 (by decide), hact a 2 3 1 (by decide)]
      simp only [show (0 : ZMod 4) - 2 = 2 by decide, show (2 : ZMod 4) - 2 = 0 by decide,
        show (1 : ZMod 4) - 2 = 3 by decide, show (3 : ZMod 4) - 2 = 1 by decide, h24, Complex.I_sq]
      module
    · rw [hact a 3 0 2 (by decide), hact a 3 2 0 (by decide),
        hact a 3 1 3 (by decide), hact a 3 3 1 (by decide)]
      simp only [show (0 : ZMod 4) - 3 = 1 by decide, show (2 : ZMod 4) - 3 = 3 by decide,
        show (1 : ZMod 4) - 3 = 2 by decide, show (3 : ZMod 4) - 3 = 0 by decide, h34]
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]; ring
      rw [hI3, smul_add, smul_sub, smul_smul]
      have hI4 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [hI4]
      module

private lemma embedσ_inj : Function.Injective embedσ := by
  let coord02 : (ZMod 4 → ℂ) ⊗[ℂ] (ZMod 4 → ℂ) →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v => u 0 * v 2
            map_add' := fun x y => by simp [mul_add]
            map_smul' := fun c x => by simp; ring }
        map_add' := fun u v => by ext x; simp [add_mul]
        map_smul' := fun c u => by ext x; simp; ring }
  have h1_ne : coord02 (embedσ 1).1 = 1 := by
    have he00 : eVec 0 0 = 1 := by simp [eVec]
    have he22 : eVec 2 2 = 1 := by simp [eVec]
    have he20 : eVec 2 0 = 0 := by simp [eVec, show (0 : ZMod 4) ≠ 2 by decide]
    have he10 : eVec 1 0 = 0 := by simp [eVec, show (0 : ZMod 4) ≠ 1 by decide]
    have he30 : eVec 3 0 = 0 := by simp [eVec, show (0 : ZMod 4) ≠ 3 by decide]
    have h1_val : (embedσ 1).1 = t₀Vec := one_smul ℂ t₀Vec
    rw [h1_val]
    simp only [t₀Vec, coord02, map_add, map_sub, map_smul, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [he00, he22, he20, he10, he30]
    ring
  intro x y hxy
  have hx : coord02 (embedσ x).1 = x := by
    have : embedσ x = x • embedσ 1 := by
      simpa using (LinearMap.map_smul embedσ.toLinearMap x (1 : ℂ))
    rw [this]
    change coord02 (x • (embedσ 1).1) = x
    rw [map_smul, h1_ne, smul_eq_mul, mul_one]
  have hy : coord02 (embedσ y).1 = y := by
    have : embedσ y = y • embedσ 1 := by
      simpa using (LinearMap.map_smul embedσ.toLinearMap y (1 : ℂ))
    rw [this]
    change coord02 (y • (embedσ 1).1) = y
    rw [map_smul, h1_ne, smul_eq_mul, mul_one]
  rw [← hx, ← hy, hxy]

private lemma no_embed_σ' :
    ¬ ∃ f : σ'.IntertwiningMap (ρ1'.tprod ρ2'), Function.Injective f := by
  rintro ⟨f, hf⟩
  let Φ : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun v p => u p.1 * v p.2
            map_add' := fun x y => by ext p; simp [mul_add]
            map_smul' := fun c x => by ext p; simp; ring }
        map_add' := fun u v => by ext x p; simp [add_mul]
        map_smul' := fun c u => by ext x p; simp; ring }
  have hΦ_inj : ∀ t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
      t = ∑ p : Fin 2 × Fin 2, Φ t p • (Pi.single p.1 1 ⊗ₜ Pi.single p.2 1) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext j; fin_cases j <;> simp
      have hsum4 (F : Fin 2 × Fin 2 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
          ∑ p : Fin 2 × Fin 2, F p = F (0, 0) + (F (0, 1) + (F (1, 0) + F (1, 1))) := by
        rw [show (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      conv_lhs => rw [hu, hv]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul]
      rw [hsum4]
      simp only [Φ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      module
    | add x y hx hy =>
      rw [map_add]
      conv_lhs => rw [hx, hy]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  let a1 : G10 := ⟨⟨1, 0⟩, by change (0 : ZMod 4).val % 2 = 0; decide⟩
  have ha1_σ' : σ' a1 1 = 1 := by
    have h04 : (0 : ZMod 4).val = 0 := by decide
    change σ a1.1 1 = 1
    rw [σ_apply]
    simp [a1, h04]
  have hfix : (ρ1'.tprod ρ2') a1 (f 1) = f 1 := by
    have := f.isIntertwining' a1
    have h1 := LinearMap.congr_fun this 1
    simp only [LinearMap.comp_apply, ha1_σ'] at h1
    exact h1.symm
  have hΦ_zero : ∀ p : Fin 2 × Fin 2, Φ (f 1) p = 0 := by
    intro p
    have happly : Φ ((ρ1'.tprod ρ2') a1 (f 1)) p = Φ (f 1) p := congrFun (congrArg Φ hfix) p
    let expOf : Fin 2 × Fin 2 → ℕ
      | (0, 0) => 3
      | (0, 1) => 4
      | (1, 0) => 1
      | (1, 1) => 2
    have hscale : ∀ t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
        Φ ((ρ1'.tprod ρ2') a1 t) p = ζ ^ expOf p * Φ t p := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        have hv15 : (1 : ZMod 5).val = 1 := by decide
        have h42 : ζ ^ 4 * ζ ^ 2 = ζ := by
          rw [← pow_add, show (4 : ℕ) + 2 = 6 by rfl, hζ_mod 6, show 6 % 5 = 1 by rfl, pow_one]
        have h43 : ζ ^ 4 * ζ ^ 3 = ζ ^ 2 := by
          rw [← pow_add, show (4 : ℕ) + 3 = 7 by rfl, hζ_mod 7]
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          simp [Φ, Representation.tprod, ρ1', ρ2', twoDimRep, twoDimLinear, a1, expOf, hv15]
        · rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; ring
        · rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]; ring
        · calc (ζ ^ 4 * u 1) * (ζ ^ 2 * v 0)
            _ = (ζ ^ 4 * ζ ^ 2) * (u 1 * v 0) := by ring
            _ = ζ * (u 1 * v 0) := by rw [h42]
        · calc (ζ ^ 4 * u 1) * (ζ ^ 3 * v 1)
            _ = (ζ ^ 4 * ζ ^ 3) * (u 1 * v 1) := by ring
            _ = ζ ^ 2 * (u 1 * v 1) := by rw [h43]
      | add x y hx hy =>
        simp only [map_add, Pi.add_apply, hx, hy, mul_add]
    rw [hscale] at happly
    have hmul : (ζ ^ expOf p - 1) * Φ (f 1) p = 0 := by linear_combination happly
    have hne1 : ζ ^ expOf p - 1 ≠ 0 := by
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> exact sub_ne_zero.mpr (hζ_ne_one (by decide) (by decide))
    exact (mul_eq_zero.mp hmul).resolve_left hne1
  have hf1_zero : f 1 = 0 := by
    rw [hΦ_inj (f 1)]
    simp [hΦ_zero]
  have h10 : (1 : ℂ) = 0 := hf (by rw [hf1_zero, map_zero])
  exact one_ne_zero h10

private lemma disproof_body : ¬ (type_of% @OMA.S_mo_303066.main) := by
  intro hmain
  have hex :=
    hmain G20 G10 ℂ (ZMod 4 → ℂ) ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) σ ρ σ' ρ1' ρ2'
      (one_dim_irred σ) ρ_irred (one_dim_irred σ')
      (twoDimRep_irred 1 4 rfl (by decide) (by decide) (by decide))
      (twoDimRep_irred 2 3 rfl (by decide) (by decide) (by decide))
      ⟨equivσ⟩ ⟨equivρ⟩ ⟨embedσ, embedσ_inj⟩
  exact no_embed_σ' hex

end OMA.P_mo_303066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) :=
  OMA.P_mo_303066.disproof_body
