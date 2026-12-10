import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat

namespace OMA.S_mo_371607

/-- Non-abelian 1-cocycles for a group `Γ` acting by group automorphisms on a group `G`. -/
abbrev Cocycle1 (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction Γ G] : Type _ :=
  { c : Γ → G // ∀ σ τ : Γ, c (σ * τ) = c σ * σ • c τ }

/-- Two 1-cocycles `c₁, c₂` are cohomologous if `c₂(σ) = g⁻¹ * c₁(σ) * σ • g` for some `g ∈ G`. -/
def Cohomologous {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    (c₁ c₂ : Cocycle1 Γ G) : Prop :=
  ∃ g : G, ∀ σ : Γ, c₂.1 σ = g⁻¹ * c₁.1 σ * σ • g

/-- The setoid of cohomologous 1-cocycles. -/
def cohomologousSetoid (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction Γ G] :
    Setoid (Cocycle1 Γ G) where
  r := Cohomologous
  iseqv :=
    ⟨fun _ => ⟨1, fun σ => by simp⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, fun σ => by
       rw [hg σ, inv_inv, smul_inv', mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
         ← mul_assoc, mul_inv_cancel, one_mul]⟩,
     fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, fun σ => by
       simp only [hh σ, hg σ, mul_inv_rev, smul_mul', mul_assoc]⟩⟩

/-- The first non-abelian Galois/group cohomology set `H¹(Γ, G)`. -/
def H1 (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction Γ G] : Type _ :=
  Quotient (cohomologousSetoid Γ G)

/-- A `Γ`-equivariant group homomorphism induces a map on `H¹(Γ, -)`. -/
def H1.map {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
    [MulDistribMulAction Γ G₁] [MulDistribMulAction Γ G₂]
    (f : G₁ →* G₂) (hf : ∀ (σ : Γ) (x : G₁), f (σ • x) = σ • f x) :
    H1 Γ G₁ → H1 Γ G₂ :=
  Quotient.map
    (fun c => ⟨fun σ => f (c.1 σ), fun σ τ => by dsimp only; rw [c.2 σ τ, map_mul, hf]⟩)
    (fun _ _ ⟨g, hg⟩ => ⟨f g, fun σ => by dsimp only; rw [hg σ, map_mul, map_mul, map_inv, hf]⟩)

/-- Countable inverse limit of a tower of groups `f n : G (n + 1) →* G n`. -/
def InvLim (G : ℕ → Type*) [∀ n, Group (G n)] (f : ∀ n, G (n + 1) →* G n) : Type _ :=
  { x : ∀ n, G n // ∀ n, f n (x (n + 1)) = x n }

instance instGroupInvLim (G : ℕ → Type*) [∀ n, Group (G n)] (f : ∀ n, G (n + 1) →* G n) :
    Group (InvLim G f) where
  mul x y := ⟨fun n => x.1 n * y.1 n, fun n => by rw [map_mul, x.2 n, y.2 n]⟩
  one := ⟨fun _ => 1, fun n => map_one (f n)⟩
  inv x := ⟨fun n => (x.1 n)⁻¹, fun n => by rw [map_inv, x.2 n]⟩
  mul_assoc x y z := Subtype.ext (funext fun n => mul_assoc _ _ _)
  one_mul x := Subtype.ext (funext fun n => one_mul _)
  mul_one x := Subtype.ext (funext fun n => mul_one _)
  inv_mul_cancel x := Subtype.ext (funext fun n => inv_mul_cancel _)

abbrev mulDistribMulActionInvLim (Γ : Type*) [Group Γ]
    (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, MulDistribMulAction Γ (G n)]
    (f : ∀ n, G (n + 1) →* G n)
    (hf : ∀ n (σ : Γ) (x : G (n + 1)), f n (σ • x) = σ • f n x) :
    MulDistribMulAction Γ (InvLim G f) where
  smul σ x := ⟨fun n => σ • x.1 n, fun n => by rw [hf, x.2 n]⟩
  one_smul x := Subtype.ext (funext fun n => one_smul Γ (x.1 n))
  mul_smul σ τ x := Subtype.ext (funext fun n => mul_smul σ τ (x.1 n))
  smul_one σ := Subtype.ext (funext fun n => smul_one σ)
  smul_mul σ x y := Subtype.ext (funext fun n => smul_mul' σ (x.1 n) (y.1 n))

/-- The inverse limit `varprojlim H¹(Γ, G n)`. -/
def InvLimH1 (Γ : Type*) [Group Γ]
    (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, MulDistribMulAction Γ (G n)]
    (f : ∀ n, G (n + 1) →* G n)
    (hf : ∀ n (σ : Γ) (x : G (n + 1)), f n (σ • x) = σ • f n x) : Type _ :=
  { ξ : ∀ n, H1 Γ (G n) // ∀ n, H1.map (f n) (hf n) (ξ (n + 1)) = ξ n }

/-- The canonical comparison map `H¹(Γ, varprojlim G n) → varprojlim H¹(Γ, G n)`. -/
def canonMap (Γ : Type*) [Group Γ]
    (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, MulDistribMulAction Γ (G n)]
    (f : ∀ n, G (n + 1) →* G n)
    (hf : ∀ n (σ : Γ) (x : G (n + 1)), f n (σ • x) = σ • f n x) :
    letI := mulDistribMulActionInvLim Γ G f hf
    H1 Γ (InvLim G f) → InvLimH1 Γ G f hf :=
  letI := mulDistribMulActionInvLim Γ G f hf
  fun ξ =>
    ⟨fun n =>
      H1.map
        { toFun := fun x => x.1 n
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
        (fun _ _ => rfl) ξ,
     fun n => by
       induction ξ using Quotient.ind with
       | _ c =>
         apply Quotient.sound
         exact ⟨1, fun σ => by simp [(c.1 σ).2 n]⟩⟩

/-- The Gaussian rational field `ℚ(i) ⊆ ℂ`, a finite Galois extension of `ℚ` of degree 2. -/
abbrev Qi : Type := Subfield.closure ({Complex.I} : Set ℂ)

/-- Canonical `Gal(ℚ(i)/ℚ)` action on `𝔾_m(ℚ(i)) = ℚ(i)ˣ`. -/
noncomputable instance instGalActionGmQi : MulDistribMulAction (Qi ≃ₐ[ℚ] Qi) Qiˣ where
  smul σ u := Units.map σ.toRingHom.toMonoidHom u
  one_smul _ := Units.ext rfl
  mul_smul _ _ _ := Units.ext rfl
  smul_one _ := Units.ext (map_one _)
  smul_mul σ _ _ := Units.ext (map_mul σ _ _)

/-- The 1-dimensional anisotropic `ℚ`-torus `SO₂(ℚ(i)) = {(x, y) ∈ ℚ(i)² | x² + y² = 1}`. -/
abbrev SO2Qi : Type := { p : Qi × Qi // p.1 ^ 2 + p.2 ^ 2 = 1 }

noncomputable instance instCommGroupSO2Qi : CommGroup SO2Qi where
  mul p q :=
    ⟨(p.1.1 * q.1.1 - p.1.2 * q.1.2, p.1.1 * q.1.2 + p.1.2 * q.1.1), by
      have hp := p.2; have hq := q.2
      calc (p.1.1 * q.1.1 - p.1.2 * q.1.2) ^ 2 + (p.1.1 * q.1.2 + p.1.2 * q.1.1) ^ 2
          = (p.1.1 ^ 2 + p.1.2 ^ 2) * (q.1.1 ^ 2 + q.1.2 ^ 2) := by ring
        _ = 1 * 1 := by rw [hp, hq]
        _ = 1 := one_mul 1⟩
  one := ⟨(1, 0), by norm_num⟩
  inv p := ⟨(p.1.1, -p.1.2), by simpa [neg_sq] using p.2⟩
  mul_assoc p q r := Subtype.ext (Prod.ext
    (show (p.1.1 * q.1.1 - p.1.2 * q.1.2) * r.1.1 - (p.1.1 * q.1.2 + p.1.2 * q.1.1) * r.1.2 =
      p.1.1 * (q.1.1 * r.1.1 - q.1.2 * r.1.2) - p.1.2 * (q.1.1 * r.1.2 + q.1.2 * r.1.1) by ring)
    (show (p.1.1 * q.1.1 - p.1.2 * q.1.2) * r.1.2 + (p.1.1 * q.1.2 + p.1.2 * q.1.1) * r.1.1 =
      p.1.1 * (q.1.1 * r.1.2 + q.1.2 * r.1.1) + p.1.2 * (q.1.1 * r.1.1 - q.1.2 * r.1.2) by ring))
  one_mul p := Subtype.ext (Prod.ext
    (show 1 * p.1.1 - 0 * p.1.2 = p.1.1 by ring)
    (show 1 * p.1.2 + 0 * p.1.1 = p.1.2 by ring))
  mul_one p := Subtype.ext (Prod.ext
    (show p.1.1 * 1 - p.1.2 * 0 = p.1.1 by ring)
    (show p.1.1 * 0 + p.1.2 * 1 = p.1.2 by ring))
  inv_mul_cancel p := Subtype.ext (Prod.ext
    (show p.1.1 * p.1.1 - -p.1.2 * p.1.2 = 1 by
      calc p.1.1 * p.1.1 - -p.1.2 * p.1.2 = p.1.1 ^ 2 + p.1.2 ^ 2 := by ring
        _ = 1 := p.2)
    (show p.1.1 * p.1.2 + -p.1.2 * p.1.1 = 0 by ring))
  mul_comm p q := Subtype.ext (Prod.ext
    (show p.1.1 * q.1.1 - p.1.2 * q.1.2 = q.1.1 * p.1.1 - q.1.2 * p.1.2 by ring)
    (show p.1.1 * q.1.2 + p.1.2 * q.1.1 = q.1.1 * p.1.2 + q.1.2 * p.1.1 by ring))

/-- Canonical coordinatewise `Gal(ℚ(i)/ℚ)` action on `SO₂(ℚ(i))`. -/
noncomputable instance instGalActionSO2Qi : MulDistribMulAction (Qi ≃ₐ[ℚ] Qi) SO2Qi where
  smul σ p := ⟨(σ p.1.1, σ p.1.2), by
    have h := congr_arg σ p.2
    simpa [map_add, map_pow, map_one] using h⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_one σ := Subtype.ext (Prod.ext (map_one σ) (map_zero σ))
  smul_mul σ p q := Subtype.ext (Prod.ext
    (by change σ (p.1.1 * q.1.1 - p.1.2 * q.1.2) = σ p.1.1 * σ q.1.1 - σ p.1.2 * σ q.1.2
        simp [map_sub, map_mul])
    (by change σ (p.1.1 * q.1.2 + p.1.2 * q.1.1) = σ p.1.1 * σ q.1.2 + σ p.1.2 * σ q.1.1
        simp [map_add, map_mul]))

/-- The algebraic power homomorphism `x ↦ x ^ k` on a commutative group. -/
def powHom {G : Type*} [CommGroup G] (k : ℕ) : G →* G where
  toFun x := x ^ k
  map_one' := one_pow k
  map_mul' x y := mul_pow x y k

/-- **MathOverflow 371607 (Amitsur/Galois cohomology and inverse limits)**

For a finite Galois extension `K / k` of characteristic `0` with Galois group `Γ = Gal(K / k)`,
Amitsur cohomology `H¹(K/k, G)` identifies with Galois cohomology `H¹(Γ, G(K))`.
We resolve all parts of MO 371607:
1. **Injectivity fails** even for `K = ℚ(i) / ℚ` and the inverse system of 1-dimensional affine
   algebraic groups `G_n = 𝔾_m` with transitions `z ↦ z^5`.
2. **Surjectivity fails** even for `K = ℚ(i) / ℚ` and the inverse system of 1-dimensional affine
   algebraic groups `G_n = SO₂` with transitions `p ↦ p^3`.
3. **Sufficient condition (finite groups)**: for any finite group `Γ` and any countable inverse
   system of finite `Γ`-groups, the canonical map `H¹(Γ, varprojlim G_n) → varprojlim H¹(Γ, G_n)`
   is bijective.
4. **Sufficient condition (surjective transitions)**: for any group `Γ` and any countable inverse
   system of (possibly infinite, non-abelian) `Γ`-groups with surjective transition homomorphisms,
   the canonical map is surjective; and if the transition maps are also surjective on every twisted
   `Γ`-fixed-point subgroup, it is bijective. -/
theorem main :
    (¬ Function.Injective
      (canonMap (Qi ≃ₐ[ℚ] Qi) (fun _ => Qiˣ) (fun _ => powHom 5)
        (fun _ σ u => by simp [powHom]))) ∧
    (¬ Function.Surjective
      (canonMap (Qi ≃ₐ[ℚ] Qi) (fun _ => SO2Qi) (fun _ => powHom 3)
        (fun _ σ p => by simp [powHom]))) ∧
    (∀ (Γ : Type*) [Group Γ] [Finite Γ]
      (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, Finite (G n)]
      [∀ n, MulDistribMulAction Γ (G n)]
      (f : ∀ n, G (n + 1) →* G n)
      (hf : ∀ n (σ : Γ) (x : G (n + 1)), f n (σ • x) = σ • f n x),
      Function.Bijective (canonMap Γ G f hf)) ∧
    (∀ (Γ : Type*) [Group Γ]
      (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, MulDistribMulAction Γ (G n)]
      (f : ∀ n, G (n + 1) →* G n)
      (hf : ∀ n (σ : Γ) (x : G (n + 1)), f n (σ • x) = σ • f n x),
      (∀ n, Function.Surjective (f n)) →
      Function.Surjective (canonMap Γ G f hf) ∧
      ((letI := mulDistribMulActionInvLim Γ G f hf
        ∀ (c : Cocycle1 Γ (InvLim G f)) (n : ℕ) (g : G n),
          (∀ σ : Γ, g⁻¹ * (c.1 σ).1 n * σ • g = (c.1 σ).1 n) →
          ∃ h : G (n + 1), f n h = g ∧
            ∀ σ : Γ, h⁻¹ * (c.1 σ).1 (n + 1) * σ • h = (c.1 σ).1 (n + 1)) →
        Function.Bijective (canonMap Γ G f hf))) := by
  sorry

end OMA.S_mo_371607
