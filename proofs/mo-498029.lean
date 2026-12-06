import OMAStatements.S_mo_498029

/-!
# Counterexample to subquotient closure of Tannakian subcategories

We disprove `OMA.S_mo_498029.main` over `k = ℚ` by taking `T := Action (FGModuleCat.{0} ℚ) Borel`,
where `Borel` is the 2-dimensional Borel subgroup of upper-triangular matrices in `SL₂(ℚ)`
parameterized as `diag(t, t⁻¹) * [[1, u], [0, 1]]`.

Inside `T`, let `P : ObjectProperty T` select those finite-dimensional `ℚ`-representations of
`Borel` that extend to algebraic representations of `sl₂(ℚ)` with integer `H`-weights.
Every `Borel`-equivariant morphism between objects in `P` commutes with `H`, `E`, and `F`,
so `P` is a strictly full subcategory closed under zero, finite products, kernels, cokernels,
tensor unit, tensor products, and left/right duals. However, the standard 2-dimensional
`sl₂`-representation `V₂ = ℚ²` lies in `P`, while its 1-dimensional `Borel`-stable line `ℚ e₁`
is a subobject in `T` that does not lie in `P`.
-/

namespace OMA.P_mo_498029

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OMA.S_mo_498029

noncomputable section

/-- The rational Borel subgroup `B(ℚ) ⊂ SL₂(ℚ)` parameterized by `(t, u) ↦ diag(t, t⁻¹) * [[1, u], [0, 1]]`. -/
structure Borel where
  t : ℚˣ
  u : ℚ
  deriving DecidableEq

theorem Borel.ext {a b : Borel} (ht : a.t = b.t) (hu : a.u = b.u) : a = b := by
  cases a; cases b; cases ht; cases hu; rfl

def Borel.mul (a b : Borel) : Borel :=
  ⟨a.t * b.t, (b.t⁻¹ : ℚ) ^ 2 * a.u + b.u⟩

def Borel.inv (a : Borel) : Borel :=
  ⟨a.t⁻¹, -((a.t : ℚ) ^ 2) * a.u⟩

instance : One Borel := ⟨⟨1, 0⟩⟩
instance : Mul Borel := ⟨Borel.mul⟩
instance : Inv Borel := ⟨Borel.inv⟩

instance : Group Borel where
  mul_assoc a b c := by
    apply Borel.ext
    · exact mul_assoc a.t b.t c.t
    · change (c.t⁻¹ : ℚ) ^ 2 * ((b.t⁻¹ : ℚ) ^ 2 * a.u + b.u) + c.u =
          ((b.t * c.t)⁻¹ : ℚ) ^ 2 * a.u + ((c.t⁻¹ : ℚ) ^ 2 * b.u + c.u)
      have hb : (b.t : ℚ) ≠ 0 := b.t.ne_zero
      have hc : (c.t : ℚ) ≠ 0 := c.t.ne_zero
      simp only [mul_inv]
      field_simp
      ring
  one_mul a := by
    apply Borel.ext
    · exact one_mul a.t
    · change (a.t⁻¹ : ℚ) ^ 2 * 0 + a.u = a.u
      ring
  mul_one a := by
    apply Borel.ext
    · exact mul_one a.t
    · change ((1 : ℚˣ)⁻¹ : ℚ) ^ 2 * a.u + 0 = a.u
      simp
  inv_mul_cancel a := by
    apply Borel.ext
    · exact inv_mul_cancel a.t
    · change (a.t⁻¹ : ℚ) ^ 2 * (-((a.t : ℚ) ^ 2) * a.u) + a.u = 0
      have ha : (a.t : ℚ) ≠ 0 := a.t.ne_zero
      field_simp
      ring

@[simp] theorem Borel.one_t : (1 : Borel).t = 1 := rfl
@[simp] theorem Borel.one_u : (1 : Borel).u = 0 := rfl
@[simp] theorem Borel.mul_t (a b : Borel) : (a * b).t = a.t * b.t := rfl
@[simp] theorem Borel.mul_u (a b : Borel) : (a * b).u = (b.t⁻¹ : ℚ) ^ 2 * a.u + b.u := rfl
@[simp] theorem Borel.inv_t (a : Borel) : (a⁻¹).t = a.t⁻¹ := rfl
@[simp] theorem Borel.inv_u (a : Borel) : (a⁻¹).u = -((a.t : ℚ) ^ 2) * a.u := rfl

def Borel.diag (t : ℚˣ) : Borel := ⟨t, 0⟩
def Borel.unip (u : ℚ) : Borel := ⟨1, u⟩
def twoUnit : ℚˣ := Units.mk0 2 (by norm_num)

theorem Borel.eq_diag_mul_unip (b : Borel) : b = Borel.diag b.t * Borel.unip b.u := by
  apply Borel.ext <;> simp [Borel.diag, Borel.unip]

theorem Borel.diag_mul_diag (t₁ t₂ : ℚˣ) : Borel.diag t₁ * Borel.diag t₂ = Borel.diag (t₁ * t₂) := by
  apply Borel.ext <;> simp [Borel.diag]

theorem Borel.unip_mul_unip (u₁ u₂ : ℚ) : Borel.unip u₁ * Borel.unip u₂ = Borel.unip (u₁ + u₂) := by
  apply Borel.ext <;> simp [Borel.unip]

theorem Borel.diag_inv (t : ℚˣ) : (Borel.diag t)⁻¹ = Borel.diag t⁻¹ := by
  apply Borel.ext <;> simp [Borel.diag]

theorem Borel.unip_inv (u : ℚ) : (Borel.unip u)⁻¹ = Borel.unip (-u) := by
  apply Borel.ext <;> simp [Borel.unip]

/-- Equip `FGModuleCat ℚ` with a `RigidCategory` instance via its symmetry and right-rigidity. -/
local instance instRigidFGModule : RigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Ambient category `T` of finite-dimensional `ℚ`-representations of `Borel`. -/
abbrev T : Type 1 := Action (FGModuleCat.{0} ℚ) Borel

instance instForgetLinear : (Action.forget (FGModuleCat.{0} ℚ) Borel).Linear ℚ where
  map_smul _ _ := rfl

/-- Helper to extract the underlying `ℚ`-linear map of a morphism in `FGModuleCat ℚ`. -/
def fgHom {V W : FGModuleCat.{0} ℚ} (f : V ⟶ W) : V →ₗ[ℚ] W :=
  f.hom.hom

theorem fgHom_eq {V W : FGModuleCat.{0} ℚ} {f g : V ⟶ W} (h : fgHom f = fgHom g) : f = g :=
  FGModuleCat.hom_ext h

@[simp] theorem fgHom_id (V : FGModuleCat.{0} ℚ) : fgHom (𝟙 V) = LinearMap.id := rfl
@[simp] theorem fgHom_comp {U V W : FGModuleCat.{0} ℚ} (f : U ⟶ V) (g : V ⟶ W) :
    fgHom (f ≫ g) = fgHom g ∘ₗ fgHom f := rfl

/-- `T` is a neutral Tannakian category over `ℚ`. -/
theorem T_isNeutralTannakian : IsNeutralTannakian ℚ T := by
  refine ⟨?_, Action.forget (FGModuleCat.{0} ℚ) Borel, inferInstance, ⟨inferInstance⟩,
    inferInstance, instForgetLinear, inferInstance, inferInstance⟩
  constructor
  · intro c₁ c₂ h
    have h1 := congrArg (fun (f : 𝟙_ T ⟶ 𝟙_ T) => fgHom f.hom (1 : ℚ)) h
    change c₁ • (1 : ℚ) = c₂ • (1 : ℚ) at h1
    simpa using h1
  · intro f
    let c : ℚ := fgHom f.hom (1 : ℚ)
    refine ⟨c, ?_⟩
    apply Action.Hom.ext
    apply fgHom_eq
    apply LinearMap.ext
    intro x
    let q : ℚ := x
    change c • q = fgHom f.hom q
    have hq : q = q • (1 : ℚ) := (mul_one q).symm
    conv_rhs => rw [hq, map_smul]
    change c * q = q * c
    ring

/-- View `X.ρ b` as a `ℚ`-linear endomorphism of `X.V`. -/
def op (X : T) (b : Borel) : X.V →ₗ[ℚ] X.V :=
  fgHom (X.ρ b)

@[simp] theorem op_one (X : T) : op X 1 = LinearMap.id := by
  simp only [op, map_one]
  rfl

@[simp] theorem op_mul (X : T) (a b : Borel) : op X (a * b) = op X a ∘ₗ op X b := by
  simp only [op, map_mul]
  rfl

/-- Truncated exponential for nilpotent operators over `ℚ`. -/
def expNilp {V : Type*} [AddCommGroup V] [Module ℚ V] (N : ℕ) (u : ℚ)
    (E : V →ₗ[ℚ] V) : V →ₗ[ℚ] V :=
  ∑ k ∈ Finset.range N, (u ^ k / (Nat.factorial k : ℚ)) • E ^ k

theorem pow_eq_zero_of_le {V : Type*} [AddCommGroup V] [Module ℚ V] {E : V →ₗ[ℚ] V}
    {N k : ℕ} (hN : E ^ N = 0) (hk : N ≤ k) : E ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hN]
  simp

theorem expNilp_congr {V : Type*} [AddCommGroup V] [Module ℚ V] {E : V →ₗ[ℚ] V}
    {N M : ℕ} (hN : E ^ N = 0) (hM : E ^ M = 0) (u : ℚ) :
    expNilp N u E = expNilp M u E := by
  have hle : ∀ {K₁ K₂}, K₁ ≤ K₂ → E ^ K₁ = 0 → expNilp K₁ u E = expNilp K₂ u E := by
    intro K₁ K₂ hK hEK
    unfold expNilp
    refine Finset.sum_subset (Finset.range_mono hK) ?_
    intro k _ hk
    have hle_k : K₁ ≤ k := by simpa [Finset.mem_range] using hk
    rw [pow_eq_zero_of_le hEK hle_k, smul_zero]
  exact (hle (le_max_left N M) hN).trans (hle (le_max_right N M) hM).symm

theorem expNilp_zero {V : Type*} [AddCommGroup V] [Module ℚ V] {N : ℕ} (hN : 0 < N)
    (E : V →ₗ[ℚ] V) : expNilp N 0 E = LinearMap.id := by
  unfold expNilp
  rw [Finset.sum_eq_single 0]
  · simp; rfl
  · intro k _ hk0
    simp [zero_pow hk0]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hN)).elim

theorem expNilp_zero_op {V : Type*} [AddCommGroup V] [Module ℚ V] {N : ℕ} (hN : 0 < N)
    (u : ℚ) : expNilp N u (0 : V →ₗ[ℚ] V) = LinearMap.id := by
  unfold expNilp
  rw [Finset.sum_eq_single 0]
  · simp; rfl
  · intro k _ hk0
    simp [zero_pow hk0]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hN)).elim

theorem expNilp_one_smul {V : Type*} [AddCommGroup V] [Module ℚ V] (N : ℕ) (u : ℚ)
    (E : V →ₗ[ℚ] V) : expNilp N 1 (u • E) = expNilp N u E := by
  unfold expNilp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, smul_pow, smul_smul, one_div, inv_mul_eq_div]

theorem expNilp_add_op {V : Type*} [AddCommGroup V] [Module ℚ V] {A B : V →ₗ[ℚ] V}
    (hAB : Commute A B) {N₁ N₂ : ℕ} (hA : A ^ N₁ = 0) (hB : B ^ N₂ = 0) (u v : ℚ) :
    expNilp (N₁ + N₂) 1 (u • A + v • B) = expNilp N₁ u A ∘ₗ expNilp N₂ v B := by
  have hABuv : Commute (u • A) (v • B) := (hAB.smul_left u).smul_right v
  unfold expNilp
  have hL : ∑ k ∈ Finset.range (N₁ + N₂), ((1 : ℚ) ^ k / (Nat.factorial k : ℚ)) • (u • A + v • B) ^ k =
      ∑ k ∈ Finset.range (N₁ + N₂), ∑ i ∈ Finset.range (k + 1),
        ((u ^ i / (Nat.factorial i : ℚ)) * (v ^ (k - i) / (Nat.factorial (k - i) : ℚ))) •
          ((A ^ i) ∘ₗ (B ^ (k - i))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, hABuv.add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : (Nat.choose k i : ℚ) / (Nat.factorial k : ℚ) =
        1 / ((Nat.factorial i : ℚ) * (Nat.factorial (k - i) : ℚ)) := by
      have hk0 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hi0 : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hki0 : (Nat.factorial (k - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      rw [div_eq_div_iff hk0 (mul_ne_zero hi0 hki0), one_mul]
      rw [← mul_assoc]
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hik)
    have hterm : (u • A) ^ i * (v • B) ^ (k - i) * (Nat.choose k i : V →ₗ[ℚ] V) =
        ((u ^ i * v ^ (k - i)) * (Nat.choose k i : ℚ)) • ((A ^ i) ∘ₗ (B ^ (k - i))) := by
      ext w
      change ((u • A) ^ i) (((v • B) ^ (k - i)) ((Nat.choose k i : ℕ) • w)) = _
      simp only [smul_pow, LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul, LinearMap.comp_apply]
      congr 1
      ring
    rw [hterm, smul_smul]
    congr 1
    calc
      (1 / (Nat.factorial k : ℚ)) * ((u ^ i * v ^ (k - i)) * (Nat.choose k i : ℚ)) =
          (u ^ i * v ^ (k - i)) * ((Nat.choose k i : ℚ) / (Nat.factorial k : ℚ)) := by ring
      _ = (u ^ i * v ^ (k - i)) * (1 / ((Nat.factorial i : ℚ) * (Nat.factorial (k - i) : ℚ))) := by
          rw [hfac]
      _ = (u ^ i / (Nat.factorial i : ℚ)) * (v ^ (k - i) / (Nat.factorial (k - i) : ℚ)) := by
          ring
  rw [hL]
  have hR : (∑ i ∈ Finset.range N₁, (u ^ i / (Nat.factorial i : ℚ)) • A ^ i) ∘ₗ
      (∑ j ∈ Finset.range N₂, (v ^ j / (Nat.factorial j : ℚ)) • B ^ j) =
      ∑ p ∈ Finset.range N₁ ×ˢ Finset.range N₂,
        ((u ^ p.1 / (Nat.factorial p.1 : ℚ)) * (v ^ p.2 / (Nat.factorial p.2 : ℚ))) •
          ((A ^ p.1) ∘ₗ (B ^ p.2)) := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, smul_smul, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_product]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [hR]
  let S₁ := (Finset.range (N₁ + N₂) ×ˢ Finset.range (N₁ + N₂)).filter (fun p => p.2 ≤ p.1)
  let S_good := S₁.filter (fun p => p.2 < N₁ ∧ p.1 - p.2 < N₂)
  have hS₁ : ∑ k ∈ Finset.range (N₁ + N₂), ∑ i ∈ Finset.range (k + 1),
      ((u ^ i / (Nat.factorial i : ℚ)) * (v ^ (k - i) / (Nat.factorial (k - i) : ℚ))) •
        ((A ^ i) ∘ₗ (B ^ (k - i))) =
      ∑ p ∈ S₁,
        ((u ^ p.2 / (Nat.factorial p.2 : ℚ)) * (v ^ (p.1 - p.2) / (Nat.factorial (p.1 - p.2) : ℚ))) •
          ((A ^ p.2) ∘ₗ (B ^ (p.1 - p.2))) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hp.1.1, Nat.lt_succ_of_le hp.2⟩
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hs.1, (Nat.lt_succ_iff.mp hs.2).trans_lt hs.1⟩, Nat.lt_succ_iff.mp hs.2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hS₁]
  have hFilt : ∑ p ∈ S₁,
      ((u ^ p.2 / (Nat.factorial p.2 : ℚ)) * (v ^ (p.1 - p.2) / (Nat.factorial (p.1 - p.2) : ℚ))) •
        ((A ^ p.2) ∘ₗ (B ^ (p.1 - p.2))) =
      ∑ p ∈ S_good,
        ((u ^ p.2 / (Nat.factorial p.2 : ℚ)) * (v ^ (p.1 - p.2) / (Nat.factorial (p.1 - p.2) : ℚ))) •
          ((A ^ p.2) ∘ₗ (B ^ (p.1 - p.2))) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hpG
    simp only [S_good, Finset.mem_filter, not_and, not_lt] at hpG
    have hnot := hpG hp
    by_cases hp2 : p.2 < N₁
    · have hge : N₂ ≤ p.1 - p.2 := hnot hp2
      rw [pow_eq_zero_of_le hB hge, LinearMap.comp_zero, smul_zero]
    · rw [pow_eq_zero_of_le hA (not_lt.mp hp2), LinearMap.zero_comp, smul_zero]
  rw [hFilt]
  refine Finset.sum_nbij' (fun p => (p.2, p.1 - p.2)) (fun q => (q.1 + q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S_good, S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨hp.2.1, hp.2.2⟩
  · intro q hq
    simp only [S_good, S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, hq.1, by omega⟩
  · intro p hp
    simp only [S_good, S₁, Finset.mem_filter] at hp
    ext <;> omega
  · intro q _
    ext <;> omega
  · intro _ _
    rfl

theorem expNilp_add {V : Type*} [AddCommGroup V] [Module ℚ V] {E : V →ₗ[ℚ] V}
    {N : ℕ} (hN : E ^ N = 0) (u v : ℚ) :
    expNilp N (u + v) E = expNilp N u E ∘ₗ expNilp N v E := by
  have hE : (u + v) • E = u • E + v • E := add_smul u v E
  have h2N : E ^ (N + N) = 0 := pow_eq_zero_of_le hN (Nat.le_add_right N N)
  rw [expNilp_congr hN h2N (u + v), ← expNilp_one_smul (N + N) (u + v) E, hE]
  exact expNilp_add_op (Commute.refl E) hN hN u v

theorem expNilp_linear_extract {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {E₁ : V →ₗ[ℚ] V} {E₂ : W →ₗ[ℚ] W}
    {N : ℕ} (hN : 2 ≤ N) (f : V →ₗ[ℚ] W)
    (hf : ∀ u : ℚ, f ∘ₗ expNilp N u E₁ = expNilp N u E₂ ∘ₗ f) :
    f ∘ₗ E₁ = E₂ ∘ₗ f := by
  ext v
  let b := Module.Free.chooseBasis ℚ W
  apply b.repr.injective
  ext i
  let c : ℕ → ℚ := fun k => b.coord i ((1 / (Nat.factorial k : ℚ)) • (f ((E₁ ^ k) v) - (E₂ ^ k) (f v)))
  let poly : Polynomial ℚ := ∑ k ∈ Finset.range N, Polynomial.C (c k) * Polynomial.X ^ k
  have hpoly : ∀ u : ℚ, poly.eval u = 0 := by
    intro u
    have hu := LinearMap.congr_fun (hf u) v
    have hdiff : ∑ k ∈ Finset.range N,
        (u ^ k / (Nat.factorial k : ℚ)) • (f ((E₁ ^ k) v) - (E₂ ^ k) (f v)) = 0 := by
      simp only [expNilp, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul] at hu
      rw [← sub_eq_zero] at hu
      rw [← Finset.sum_sub_distrib] at hu
      convert hu using 2 with k _
      rw [smul_sub]
    have hrepr := congrArg (fun w => b.coord i w) hdiff
    simp only [map_sum, map_smul, map_zero] at hrepr
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, c]
    convert hrepr using 2 with k _
    simp only [map_smul, smul_eq_mul, one_div]
    ring
  have hzero : poly = 0 := Polynomial.funext fun u => by simp [hpoly u]
  have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hzero
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc1
  rw [Finset.sum_eq_single 1] at hc1
  · simp only [c, pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_smul, ↓reduceIte] at hc1
    rw [map_sub, sub_eq_zero] at hc1
    exact hc1
  · intro k _ hk1
    simp [hk1.symm]
  · intro h1
    exact (h1 (Finset.mem_range.mpr hN)).elim

/-- Highest weight vectors of weight `-2` in a finite-dimensional `sl₂`-module vanish. -/
theorem sl2_highest_neg_two_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    {H E F : M →ₗ[ℚ] M}
    (_hHE : H ∘ₗ E - E ∘ₗ H = (2 : ℚ) • E)
    (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : ℚ) • F)
    (hEF : E ∘ₗ F - F ∘ₗ E = H)
    {N : ℕ} (hFN : F ^ N = 0)
    {x : M} (hxE : E x = 0) (hxH : H x = (-2 : ℚ) • x) :
    x = 0 := by
  have hHF_app : ∀ y, H (F y) = F (H y) - (2 : ℚ) • F y := by
    intro y
    have := LinearMap.congr_fun hHF y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    module
  have hEF_app : ∀ y, E (F y) = F (E y) + H y := by
    intro y
    have := LinearMap.congr_fun hEF y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [← this]
    abel
  have hHk : ∀ k : ℕ, H ((F ^ k) x) = (-2 - 2 * (k : ℚ)) • (F ^ k) x := by
    intro k
    induction k with
    | zero => simpa using hxH
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, hHF_app, ih, map_smul, sub_eq_add_neg,
        ← neg_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hEk : ∀ k : ℕ, E ((F ^ (k + 1)) x) = (-((k + 1 : ℚ) * (k + 2 : ℚ))) • (F ^ k) x := by
    intro k
    induction k with
    | zero =>
      simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add]
      rw [hEF_app, hxE, map_zero, zero_add, hxH]
      norm_num
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, hEF_app, ih, map_smul, hHk (k + 1),
        show F ((F ^ k) x) = (F ^ (k + 1)) x from (LinearMap.congr_fun (pow_succ' F k) x).symm,
        ← add_smul]
      congr 1
      push_cast
      ring
  have hdown : ∀ k : ℕ, (F ^ k) x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hFk
      have h0 : E ((F ^ (k + 1)) x) = 0 := by rw [hFk, map_zero]
      rw [hEk k] at h0
      have hcoef : -((k + 1 : ℚ) * (k + 2 : ℚ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
      exact ih ((smul_eq_zero.mp h0).resolve_left hcoef)
  exact hdown N (by rw [hFN, LinearMap.zero_apply])

/-- Integer-weight span property for a linear endomorphism `H`. -/
def HasIntWeights {V : Type*} [AddCommGroup V] [Module ℚ V] (H : V →ₗ[ℚ] V) : Prop :=
  ⨆ n : ℤ, Module.End.eigenspace H (n : ℚ) = ⊤

/-- Explicit polynomial spectral projectors associated with `HasIntWeights H`. -/
theorem exists_proj_of_hasIntWeights {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {H : V →ₗ[ℚ] V} (hH : HasIntWeights H) :
    ∃ (S : Finset ℤ) (P : ℤ → (V →ₗ[ℚ] V)),
      (∀ n, ∃ q : Polynomial ℚ, P n = Polynomial.aeval H q) ∧
      (∑ n ∈ S, P n = LinearMap.id) ∧
      (∀ n, H ∘ₗ P n = (n : ℚ) • P n) ∧
      (∀ n, P n ∘ₗ H = (n : ℚ) • P n) := by
  classical
  let b := Module.finBasis ℚ V
  have hmem : ∀ i : Fin (Module.finrank ℚ V),
      ∃ Si : Finset ℤ, b i ∈ ⨆ n ∈ Si, Module.End.eigenspace H (n : ℚ) := by
    intro i
    have hi : b i ∈ ⨆ n : ℤ, Module.End.eigenspace H (n : ℚ) := by rw [hH]; trivial
    rw [Submodule.mem_iSup_iff_exists_dfinsupp'] at hi
    obtain ⟨f, hf⟩ := hi
    refine ⟨f.support, ?_⟩
    rw [← hf]
    refine Submodule.sum_mem _ fun n hn => ?_
    exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn (f n).2)
  choose Si hSi using hmem
  let S : Finset ℤ := Finset.univ.biUnion Si
  have hS_sub : ∀ i : Fin (Module.finrank ℚ V),
      (⨆ n ∈ Si i, Module.End.eigenspace H (n : ℚ)) ≤
        ⨆ n ∈ S, Module.End.eigenspace H (n : ℚ) := by
    intro i
    refine iSup₂_le fun n hn => ?_
    exact le_iSup_of_le n (le_iSup_of_le (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hn⟩) le_rfl)
  have hS_top : ⨆ n ∈ S, Module.End.eigenspace H (n : ℚ) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro v ⟨i, rfl⟩
    exact hS_sub i (hSi i)
  let q : ℤ → Polynomial ℚ := fun n =>
    if n ∈ S then
      Polynomial.C ((∏ m ∈ S.erase n, ((n : ℚ) - (m : ℚ)))⁻¹) *
        ∏ m ∈ S.erase n, (Polynomial.X - Polynomial.C (m : ℚ))
    else 0
  let P : ℤ → (V →ₗ[ℚ] V) := fun n => Polynomial.aeval H (q n)
  have haeval_prod : ∀ (T : Finset ℤ) (k : ℤ) (v : V),
      v ∈ Module.End.eigenspace H (k : ℚ) →
      Polynomial.aeval H (∏ m ∈ T, (Polynomial.X - Polynomial.C (m : ℚ))) v =
        (∏ m ∈ T, ((k : ℚ) - (m : ℚ))) • v := by
    intro T k v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    induction T using Finset.induction_on with
    | empty => simp
    | @insert m T hm ih =>
      rw [Finset.prod_insert hm, Finset.prod_insert hm, map_mul, Module.End.mul_apply, ih]
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, map_smul, hv, ← sub_smul, smul_smul]
      congr 1
      ring
  have hP_eig : ∀ (n k : ℤ) (v : V),
      v ∈ Module.End.eigenspace H (k : ℚ) → n ∈ S → k ∈ S →
      P n v = if n = k then v else 0 := by
    intro n k v hv hn hk
    simp only [P, q, if_pos hn, map_mul, Module.End.mul_apply, haeval_prod (S.erase n) k v hv,
      Polynomial.aeval_C, Module.algebraMap_end_apply, smul_smul]
    by_cases hnk : n = k
    · subst hnk
      rw [if_pos rfl]
      have hne : ∏ m ∈ S.erase n, ((n : ℚ) - (m : ℚ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro m hm
        exact sub_ne_zero.mpr (Int.cast_injective.ne (Finset.ne_of_mem_erase hm).symm)
      rw [inv_mul_cancel₀ hne, one_smul]
    · rw [if_neg hnk]
      have hk_mem : k ∈ S.erase n := Finset.mem_erase.mpr ⟨Ne.symm hnk, hk⟩
      have hprod0 : ∏ m ∈ S.erase n, ((k : ℚ) - (m : ℚ)) = 0 :=
        Finset.prod_eq_zero hk_mem (sub_self _)
      rw [hprod0, mul_zero, zero_smul]
  have h_eq_on : ∀ {A B : V →ₗ[ℚ] V},
      (∀ k ∈ S, ∀ v ∈ Module.End.eigenspace H (k : ℚ), A v = B v) → A = B := by
    intro A B hAB
    rw [← sub_eq_zero, ← LinearMap.ker_eq_top, eq_top_iff, ← hS_top]
    refine iSup₂_le fun k hk v hv => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hAB k hk v hv, sub_self]
  refine ⟨S, P, fun n => ⟨q n, rfl⟩, ?_, ?_, ?_⟩
  · refine h_eq_on fun k hk v hv => ?_
    simp only [LinearMap.sum_apply, LinearMap.id_apply]
    rw [Finset.sum_congr rfl fun n hn => hP_eig n k v hv hn hk]
    simp [hk]
  · intro n
    by_cases hn : n ∈ S
    · refine h_eq_on fun k hk v hv => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [hP_eig n k v hv hn hk]
      by_cases hnk : n = k
      · subst hnk; rw [if_pos rfl, Module.End.mem_eigenspace_iff.mp hv]
      · simp [hnk]
    · simp only [P, q, if_neg hn, map_zero, LinearMap.comp_zero, smul_zero]
  · intro n
    by_cases hn : n ∈ S
    · refine h_eq_on fun k hk v hv => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [Module.End.mem_eigenspace_iff.mp hv, map_smul, hP_eig n k v hv hn hk]
      by_cases hnk : n = k
      · subst hnk; rw [if_pos rfl]
      · simp [hnk]
    · simp only [P, q, if_neg hn, map_zero, LinearMap.zero_comp, smul_zero]

theorem hasIntWeights_isNilpotent {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {H A : V →ₗ[ℚ] V} (hH : HasIntWeights H) (c : ℤ) (hc : c ≠ 0)
    (hHA : H ∘ₗ A - A ∘ₗ H = (c : ℚ) • A) :
    ∃ N : ℕ, A ^ N = 0 := by
  obtain ⟨S, P, _, hsum, hHP, hPH⟩ := exists_proj_of_hasIntWeights hH
  let K : ℕ := (S.sup fun n => n.natAbs) + 1
  have hmem_S : ∀ n : ℤ, K ≤ n.natAbs → Module.End.eigenspace H (n : ℚ) = ⊥ := by
    intro n hn
    rw [eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have hvsum : v = ∑ m ∈ S, P m v := by
      have := LinearMap.congr_fun hsum v
      simpa using this.symm
    rw [hvsum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := LinearMap.congr_fun (hPH m) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hv, map_smul] at h1
    have hmn : (m : ℚ) ≠ (n : ℚ) := by
      intro heq
      have hm_eq := Int.cast_injective heq
      subst hm_eq
      have hle : m.natAbs ≤ S.sup fun x => x.natAbs := Finset.le_sup hm
      omega
    have hdiff : ((m : ℚ) - (n : ℚ)) • P m v = 0 := by
      rw [sub_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hmn)
  have hshift : ∀ (k : ℕ) (n : ℤ) (v : V),
      v ∈ Module.End.eigenspace H (n : ℚ) →
      (A ^ k) v ∈ Module.End.eigenspace H ((n + k * c : ℤ) : ℚ) := by
    intro k n v hv
    induction k generalizing n v with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mem_eigenspace_iff]
      have hAk : (A ^ k) v ∈ Module.End.eigenspace H ((n + k * c : ℤ) : ℚ) := ih n v hv
      rw [Module.End.mem_eigenspace_iff] at hAk
      have hcom := LinearMap.congr_fun hHA ((A ^ k) v)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hcom
      rw [hAk, map_smul] at hcom
      rw [sub_eq_iff_eq_add.mp hcom, ← add_smul]
      congr 1
      push_cast
      ring
  refine ⟨2 * K + 1, ?_⟩
  ext v
  have hv_sum : v = ∑ n ∈ S, P n v := by
    have := LinearMap.congr_fun hsum v
    simpa using this.symm
  rw [hv_sum, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hPn_eig : P n v ∈ Module.End.eigenspace H (n : ℚ) := by
    rw [Module.End.mem_eigenspace_iff]
    exact LinearMap.congr_fun (hHP n) v
  have hAk_eig := hshift (2 * K + 1) n (P n v) hPn_eig
  have hle_n : n.natAbs ≤ K - 1 := by
    have := Finset.le_sup (f := fun x : ℤ => x.natAbs) hn
    omega
  have hbig : K ≤ (n + (2 * K + 1 : ℕ) * c).natAbs := by
    have hc_abs : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
    have hmul : (2 * K + 1) ≤ ((2 * K + 1 : ℕ) * c).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ hc_abs
    have h1 : ((2 * K + 1 : ℕ) * c).natAbs ≤ (n + (2 * K + 1 : ℕ) * c).natAbs + n.natAbs := by
      have := Int.natAbs_add_le (n + (2 * K + 1 : ℕ) * c) (-n)
      simp only [add_neg_cancel_comm, Int.natAbs_neg] at this
      exact this
    omega
  rw [hmem_S _ hbig] at hAk_eig
  exact hAk_eig

theorem hasIntWeights_sub {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {H : V →ₗ[ℚ] V} (hH : HasIntWeights H) {U : Submodule ℚ V}
    (hU : ∀ u ∈ U, H u ∈ U) : HasIntWeights (H.restrict hU) := by
  obtain ⟨S, P, hPq, hsum, hHP, _⟩ := exists_proj_of_hasIntWeights hH
  rw [HasIntWeights, eq_top_iff]
  rintro ⟨u, hu⟩ _
  have hpoly_mem : ∀ q : Polynomial ℚ, (Polynomial.aeval H q) u ∈ U := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, LinearMap.add_apply]
      exact U.add_mem hp₁ hp₂
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      change ((algebraMap ℚ (V →ₗ[ℚ] V) a) * (H ^ k)) u ∈ U
      rw [Module.End.mul_apply, Module.algebraMap_end_apply]
      refine U.smul_mem a ?_
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hU _ ih
  have hPu : ∀ n, P n u ∈ U := by
    intro n
    obtain ⟨q, hq⟩ := hPq n
    rw [hq]
    exact hpoly_mem q
  have hu_eq : (⟨u, hu⟩ : U) = ∑ n ∈ S, ⟨P n u, hPu n⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    have := LinearMap.congr_fun hsum u
    simpa using this.symm
  rw [hu_eq]
  refine Submodule.sum_mem _ fun n _ => ?_
  refine Submodule.mem_iSup_of_mem n ?_
  rw [Module.End.mem_eigenspace_iff]
  apply Subtype.ext
  exact LinearMap.congr_fun (hHP n) u

theorem hasIntWeights_quot {V : Type*} [AddCommGroup V] [Module ℚ V]
    {H : V →ₗ[ℚ] V} (hH : HasIntWeights H) {U : Submodule ℚ V}
    (hU : U ≤ U.comap H) : HasIntWeights (U.mapQ U H hU) := by
  rw [HasIntWeights, eq_top_iff]
  intro q _
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
  have hv : v ∈ ⨆ n : ℤ, Module.End.eigenspace H (n : ℚ) := by rw [hH]; trivial
  have hmap : (⨆ n : ℤ, Module.End.eigenspace H (n : ℚ)).map U.mkQ ≤
      ⨆ n : ℤ, Module.End.eigenspace (U.mapQ U H hU) (n : ℚ) := by
    rw [Submodule.map_iSup]
    refine iSup_le fun n => ?_
    rintro x ⟨y, hy, rfl⟩
    refine Submodule.mem_iSup_of_mem n ?_
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
    rw [Module.End.mem_eigenspace_iff]
    change (U.mapQ U H hU) (Submodule.Quotient.mk y) = (n : ℚ) • Submodule.Quotient.mk y
    rw [Submodule.mapQ_apply, hy]
    rfl
  exact hmap ⟨v, hv, rfl⟩

theorem hasIntWeights_prod {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {H₁ : V →ₗ[ℚ] V} {H₂ : W →ₗ[ℚ] W}
    (hH₁ : HasIntWeights H₁) (hH₂ : HasIntWeights H₂) :
    HasIntWeights (LinearMap.prodMap H₁ H₂) := by
  rw [HasIntWeights, eq_top_iff]
  rintro ⟨v, w⟩ _
  have hv : v ∈ ⨆ n : ℤ, Module.End.eigenspace H₁ (n : ℚ) := by rw [hH₁]; trivial
  have hw : w ∈ ⨆ n : ℤ, Module.End.eigenspace H₂ (n : ℚ) := by rw [hH₂]; trivial
  have hv' : (v, (0 : W)) ∈ ⨆ n : ℤ, Module.End.eigenspace (LinearMap.prodMap H₁ H₂) (n : ℚ) := by
    have : (⨆ n : ℤ, Module.End.eigenspace H₁ (n : ℚ)).map (LinearMap.inl ℚ V W) ≤
        ⨆ n : ℤ, Module.End.eigenspace (LinearMap.prodMap H₁ H₂) (n : ℚ) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun n => ?_
      rintro x ⟨y, hy, rfl⟩
      refine Submodule.mem_iSup_of_mem n ?_
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
      rw [Module.End.mem_eigenspace_iff]
      ext <;> simp [hy]
    exact this ⟨v, hv, rfl⟩
  have hw' : ((0 : V), w) ∈ ⨆ n : ℤ, Module.End.eigenspace (LinearMap.prodMap H₁ H₂) (n : ℚ) := by
    have : (⨆ n : ℤ, Module.End.eigenspace H₂ (n : ℚ)).map (LinearMap.inr ℚ V W) ≤
        ⨆ n : ℤ, Module.End.eigenspace (LinearMap.prodMap H₁ H₂) (n : ℚ) := by
      rw [Submodule.map_iSup]
      refine iSup_le fun n => ?_
      rintro x ⟨y, hy, rfl⟩
      refine Submodule.mem_iSup_of_mem n ?_
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
      rw [Module.End.mem_eigenspace_iff]
      ext <;> simp [hy]
    exact this ⟨w, hw, rfl⟩
  simpa using Submodule.add_mem _ hv' hw'

theorem hasIntWeights_tensor {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {H₁ : V →ₗ[ℚ] V} {H₂ : W →ₗ[ℚ] W}
    (hH₁ : HasIntWeights H₁) (hH₂ : HasIntWeights H₂) :
    HasIntWeights (H₁.rTensor W + H₂.lTensor V) := by
  rw [HasIntWeights, eq_top_iff]
  have hall : ∀ z : TensorProduct ℚ V W,
      z ∈ ⨆ k : ℤ, Module.End.eigenspace (H₁.rTensor W + H₂.lTensor V) (k : ℚ) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul v w =>
      have hv : v ∈ ⨆ m : ℤ, Module.End.eigenspace H₁ (m : ℚ) := by rw [hH₁]; trivial
      have hw : w ∈ ⨆ n : ℤ, Module.End.eigenspace H₂ (n : ℚ) := by rw [hH₂]; trivial
      let U : Submodule ℚ (TensorProduct ℚ V W) :=
        ⨆ k : ℤ, Module.End.eigenspace (H₁.rTensor W + H₂.lTensor V) (k : ℚ)
      have h_step₁ : ∀ m : ℤ, ∀ x ∈ Module.End.eigenspace H₁ (m : ℚ), x ⊗ₜ[ℚ] w ∈ U := by
        intro m x hx
        have hsub : (⨆ n : ℤ, Module.End.eigenspace H₂ (n : ℚ)).map (TensorProduct.mk ℚ V W x) ≤ U := by
          rw [Submodule.map_iSup]
          refine iSup_le fun n => ?_
          rintro z ⟨y, hy, rfl⟩
          refine Submodule.mem_iSup_of_mem (m + n) ?_
          rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy
          rw [Module.End.mem_eigenspace_iff] at hx
          rw [Module.End.mem_eigenspace_iff]
          simp only [TensorProduct.mk_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul, hx, hy, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
            ← add_smul, Int.cast_add]
        exact hsub ⟨w, hw, rfl⟩
      have h_step₂ : (⨆ m : ℤ, Module.End.eigenspace H₁ (m : ℚ)) ≤
          U.comap ((TensorProduct.mk ℚ V W).flip w) := by
        refine iSup_le fun m x hx => ?_
        exact h_step₁ m x hx
      exact h_step₂ hv
  exact fun z _ => hall z

theorem hasIntWeights_dual {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {H : V →ₗ[ℚ] V} (hH : HasIntWeights H) : HasIntWeights (-H.dualMap) := by
  obtain ⟨S, P, _, hsum, _, hPH⟩ := exists_proj_of_hasIntWeights hH
  rw [HasIntWeights, eq_top_iff]
  intro φ _
  have hφ : φ = ∑ n ∈ S, φ ∘ₗ P n := by
    ext v
    have hv := LinearMap.congr_fun hsum v
    simp only [LinearMap.sum_apply, LinearMap.id_apply] at hv
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum, hv]
  rw [hφ]
  refine Submodule.sum_mem _ fun n _ => ?_
  refine Submodule.mem_iSup_of_mem (-n) ?_
  rw [Module.End.mem_eigenspace_iff]
  ext v
  simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, smul_eq_mul, Int.cast_neg]
  have h1 := LinearMap.congr_fun (hPH n) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
  rw [h1, map_smul, smul_eq_mul]
  ring

/-- `sl₂(ℚ)` algebraic representation structure on `X : T`. -/
structure IsSL2 (X : T) (H E F : X.V →ₗ[ℚ] X.V) : Prop where
  hHE : H ∘ₗ E - E ∘ₗ H = (2 : ℚ) • E
  hHF : H ∘ₗ F - F ∘ₗ H = (-2 : ℚ) • F
  hEF : E ∘ₗ F - F ∘ₗ E = H
  hH : HasIntWeights H
  hexp : ∃ N : ℕ, E ^ N = 0 ∧ ∀ u : ℚ, op X (Borel.unip u) = expNilp N u E
  hdiag : ∀ (t : ℚˣ) (n : ℤ) (v : X.V),
    v ∈ Module.End.eigenspace H (n : ℚ) → op X (Borel.diag t) v = (t : ℚ) ^ n • v

/-- The full subcategory `P` of `sl₂(ℚ)`-extendable representations inside `T`. -/
def P : ObjectProperty T :=
  fun X => ∃ H E F, IsSL2 X H E F

theorem op_diag_comm_H {X : T} {H E F : X.V →ₗ[ℚ] X.V} (hX : IsSL2 X H E F)
    (t : ℚˣ) : op X (Borel.diag t) ∘ₗ H = H ∘ₗ op X (Borel.diag t) := by
  obtain ⟨S, Pproj, _, hsum, hHP, _⟩ := exists_proj_of_hasIntWeights hX.hH
  ext v
  have hv : v = ∑ n ∈ S, Pproj n v := by
    have := LinearMap.congr_fun hsum v
    simpa using this.symm
  rw [hv]
  simp only [LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmem : Pproj n v ∈ Module.End.eigenspace H (n : ℚ) := by
    rw [Module.End.mem_eigenspace_iff]
    exact LinearMap.congr_fun (hHP n) v
  rw [hX.hdiag t n _ hmem, map_smul, Module.End.mem_eigenspace_iff.mp hmem,
    map_smul, hX.hdiag t n _ hmem, smul_comm]

theorem comm_pow {V : Type*} [AddCommGroup V] [Module ℚ V] {A B : V →ₗ[ℚ] V}
    (hAB : A ∘ₗ B = B ∘ₗ A) (k : ℕ) : (A ^ k) ∘ₗ B = B ∘ₗ (A ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      (A ^ (k + 1)) ∘ₗ B = (A ^ k * A) ∘ₗ B := by rw [pow_succ]
      _ = (A ^ k) ∘ₗ (A ∘ₗ B) := by rfl
      _ = (A ^ k) ∘ₗ (B ∘ₗ A) := by rw [hAB]
      _ = ((A ^ k) ∘ₗ B) ∘ₗ A := by rfl
      _ = (B ∘ₗ (A ^ k)) ∘ₗ A := by rw [ih]
      _ = B ∘ₗ (A ^ (k + 1)) := by rw [pow_succ]; rfl

theorem aeval_comm_of_comm {V : Type*} [AddCommGroup V] [Module ℚ V] {A B : V →ₗ[ℚ] V}
    (hAB : A ∘ₗ B = B ∘ₗ A) (q : Polynomial ℚ) :
    Polynomial.aeval A q ∘ₗ B = B ∘ₗ Polynomial.aeval A q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hp₁, hp₂]
  | monomial k a =>
    ext x
    rw [Polynomial.aeval_monomial]
    change ((algebraMap ℚ (V →ₗ[ℚ] V) a) * (A ^ k)) (B x) =
      B (((algebraMap ℚ (V →ₗ[ℚ] V) a) * (A ^ k)) x)
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
    congr 1
    exact LinearMap.congr_fun (comm_pow hAB k) x

/-- Every `Borel`-equivariant morphism between objects in `P` commutes with `H`, `E`, `F`. -/
theorem P_comm_HEF {X Y : T} {H₁ E₁ F₁ : X.V →ₗ[ℚ] X.V} {H₂ E₂ F₂ : Y.V →ₗ[ℚ] Y.V}
    (hX : IsSL2 X H₁ E₁ F₁) (hY : IsSL2 Y H₂ E₂ F₂) (f : X ⟶ Y) :
    fgHom f.hom ∘ₗ H₁ = H₂ ∘ₗ fgHom f.hom ∧
    fgHom f.hom ∘ₗ E₁ = E₂ ∘ₗ fgHom f.hom ∧
    fgHom f.hom ∘ₗ F₁ = F₂ ∘ₗ fgHom f.hom := by
  let fl := fgHom f.hom
  have hf_comm : ∀ b : Borel, fl ∘ₗ op X b = op Y b ∘ₗ fl := by
    intro b
    exact congrArg fgHom (f.comm b)
  have hfH : fl ∘ₗ H₁ = H₂ ∘ₗ fl := by
    obtain ⟨S₁, P₁, _, hsum₁, hH₁P, _⟩ := exists_proj_of_hasIntWeights hX.hH
    obtain ⟨S₂, P₂, hPq₂, hsum₂, hH₂P, _⟩ := exists_proj_of_hasIntWeights hY.hH
    ext v
    have hv : v = ∑ n ∈ S₁, P₁ n v := by
      have := LinearMap.congr_fun hsum₁ v
      simpa using this.symm
    simp only [LinearMap.comp_apply]
    rw [hv]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : P₁ n v ∈ Module.End.eigenspace H₁ (n : ℚ) := by
      rw [Module.End.mem_eigenspace_iff]
      exact LinearMap.congr_fun (hH₁P n) v
    have h2 : op Y (Borel.diag twoUnit) (fl (P₁ n v)) = (2 : ℚ) ^ n • fl (P₁ n v) := by
      have hc := LinearMap.congr_fun (hf_comm (Borel.diag twoUnit)) (P₁ n v)
      simp only [LinearMap.comp_apply] at hc
      have h2diag := hX.hdiag twoUnit n _ hn
      change op X (Borel.diag twoUnit) (P₁ n v) = (2 : ℚ) ^ n • P₁ n v at h2diag
      rw [← hc, h2diag, map_smul]
    have hfl_sum : fl (P₁ n v) = ∑ m ∈ S₂, P₂ m (fl (P₁ n v)) := by
      have := LinearMap.congr_fun hsum₂ (fl (P₁ n v))
      simpa using this.symm
    have hkill : ∀ m ∈ S₂, m ≠ n → P₂ m (fl (P₁ n v)) = 0 := by
      intro m _ hmn
      have hm : P₂ m (fl (P₁ n v)) ∈ Module.End.eigenspace H₂ (m : ℚ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact LinearMap.congr_fun (hH₂P m) (fl (P₁ n v))
      obtain ⟨q, hq⟩ := hPq₂ m
      have hcommP := aeval_comm_of_comm (op_diag_comm_H hY twoUnit).symm q
      rw [← hq] at hcommP
      have hlhs : op Y (Borel.diag twoUnit) (P₂ m (fl (P₁ n v))) = (2 : ℚ) ^ m • P₂ m (fl (P₁ n v)) :=
        hY.hdiag twoUnit m _ hm
      have hrhs : op Y (Borel.diag twoUnit) (P₂ m (fl (P₁ n v))) = (2 : ℚ) ^ n • P₂ m (fl (P₁ n v)) := by
        have hc := LinearMap.congr_fun hcommP (fl (P₁ n v))
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, h2, map_smul]
      have hdiff : ((2 : ℚ) ^ m - (2 : ℚ) ^ n) • P₂ m (fl (P₁ n v)) = 0 := by
        rw [sub_smul, ← hlhs, hrhs, sub_self]
      have h2ne : (2 : ℚ) ^ m ≠ (2 : ℚ) ^ n := by
        intro heq
        apply hmn
        have hpos : ∀ a b : ℤ, a < b → (2 : ℚ) ^ a < (2 : ℚ) ^ b := fun a b hab =>
          zpow_lt_zpow_right₀ (by norm_num) hab
        rcases lt_trichotomy m n with hlt | he | hgt
        · exact ((hpos m n hlt).ne heq).elim
        · exact he
        · exact ((hpos n m hgt).ne heq.symm).elim
      exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h2ne)
    have hfl_eig : fl (P₁ n v) ∈ Module.End.eigenspace H₂ (n : ℚ) := by
      rw [hfl_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      by_cases hmn : m = n
      · subst hmn
        rw [Module.End.mem_eigenspace_iff]
        exact LinearMap.congr_fun (hH₂P m) (fl (P₁ m v))
      · rw [hkill m hm hmn]
        exact Submodule.zero_mem _
    rw [Module.End.mem_eigenspace_iff.mp hn, map_smul, Module.End.mem_eigenspace_iff.mp hfl_eig]
  have hfE : fl ∘ₗ E₁ = E₂ ∘ₗ fl := by
    obtain ⟨N₁, hN₁, hu₁⟩ := hX.hexp
    obtain ⟨N₂, hN₂, hu₂⟩ := hY.hexp
    let N := max (max N₁ N₂) 2
    have hE₁N : E₁ ^ N = 0 := pow_eq_zero_of_le hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hE₂N : E₂ ^ N = 0 := pow_eq_zero_of_le hN₂ (le_trans (le_max_right _ _) (le_max_left _ _))
    refine expNilp_linear_extract (N := N) (le_max_right (max N₁ N₂) 2) fl fun u => ?_
    rw [← expNilp_congr hN₁ hE₁N u, ← expNilp_congr hN₂ hE₂N u, ← hu₁ u, ← hu₂ u]
    exact hf_comm (Borel.unip u)
  have hfF : fl ∘ₗ F₁ = F₂ ∘ₗ fl := by
    -- Direct adjoint operators on `X.V →ₗ[ℚ] Y.V`
    let adH' : (X.V →ₗ[ℚ] Y.V) →ₗ[ℚ] (X.V →ₗ[ℚ] Y.V) :=
      { toFun := fun g => H₂ ∘ₗ g - g ∘ₗ H₁
        map_add' := fun g₁ g₂ => by simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
        map_smul' := fun c g => by
          apply LinearMap.ext; intro x
          simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
            RingHom.id_apply]
          module }
    let adE' : (X.V →ₗ[ℚ] Y.V) →ₗ[ℚ] (X.V →ₗ[ℚ] Y.V) :=
      { toFun := fun g => E₂ ∘ₗ g - g ∘ₗ E₁
        map_add' := fun g₁ g₂ => by simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
        map_smul' := fun c g => by
          apply LinearMap.ext; intro x
          simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
            RingHom.id_apply]
          module }
    let adF' : (X.V →ₗ[ℚ] Y.V) →ₗ[ℚ] (X.V →ₗ[ℚ] Y.V) :=
      { toFun := fun g => F₂ ∘ₗ g - g ∘ₗ F₁
        map_add' := fun g₁ g₂ => by simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
        map_smul' := fun c g => by
          apply LinearMap.ext; intro x
          simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
            RingHom.id_apply]
          module }
    have hadHE : adH' ∘ₗ adE' - adE' ∘ₗ adH' = (2 : ℚ) • adE' := by
      ext g x
      have h1 := LinearMap.congr_fun hX.hHE x
      have h2' := LinearMap.congr_fun hY.hHE (g x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2'
      have hH₁E₁ := eq_add_of_sub_eq h1
      have hH₂E₂ := eq_add_of_sub_eq h2'
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, adH', adE', map_sub]
      rw [hH₁E₁, hH₂E₂]
      simp only [map_add, map_smul]
      module
    have hadHF : adH' ∘ₗ adF' - adF' ∘ₗ adH' = (-2 : ℚ) • adF' := by
      ext g x
      have h1 := LinearMap.congr_fun hX.hHF x
      have h2' := LinearMap.congr_fun hY.hHF (g x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2'
      have hH₁F₁ := eq_add_of_sub_eq h1
      have hH₂F₂ := eq_add_of_sub_eq h2'
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, adH', adF', map_sub]
      rw [hH₁F₁, hH₂F₂]
      simp only [map_add, map_smul]
      module
    have hadEF : adE' ∘ₗ adF' - adF' ∘ₗ adE' = adH' := by
      ext g x
      have h1 := LinearMap.congr_fun hX.hEF x
      have h2' := LinearMap.congr_fun hY.hEF (g x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1 h2'
      have hE₁F₁ := eq_add_of_sub_eq h1
      have hE₂F₂ := eq_add_of_sub_eq h2'
      simp only [LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, adH', adE', adF', map_sub]
      rw [hE₁F₁, hE₂F₂]
      simp only [map_add]
      module
    obtain ⟨M₁, hFM₁⟩ := hasIntWeights_isNilpotent hX.hH (-2) (by decide) hX.hHF
    obtain ⟨M₂, hFM₂⟩ := hasIntWeights_isNilpotent hY.hH (-2) (by decide) hY.hHF
    let Lf : (X.V →ₗ[ℚ] Y.V) →ₗ[ℚ] (X.V →ₗ[ℚ] Y.V) :=
      { toFun := fun g => F₂ ∘ₗ g
        map_add' := fun g₁ g₂ => LinearMap.comp_add _ _ _
        map_smul' := fun c g => LinearMap.comp_smul _ _ _ }
    let Rf : (X.V →ₗ[ℚ] Y.V) →ₗ[ℚ] (X.V →ₗ[ℚ] Y.V) :=
      { toFun := fun g => -(g ∘ₗ F₁)
        map_add' := fun g₁ g₂ => by rw [LinearMap.add_comp, neg_add]
        map_smul' := fun c g => by rw [LinearMap.smul_comp, smul_neg, RingHom.id_apply] }
    have hLR : Commute Lf Rf := by
      ext g x
      change F₂ (-(g (F₁ x))) = -(F₂ (g (F₁ x)))
      rw [map_neg]
    have hLf_pow : ∀ (k : ℕ) (g : X.V →ₗ[ℚ] Y.V), (Lf ^ k) g = (F₂ ^ k) ∘ₗ g := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        ext x
        change F₂ ((F₂ ^ k) (g x)) = ((F₂ ^ (k + 1)) ∘ₗ g) x
        rw [pow_succ']
        rfl
    have hRf_pow : ∀ (k : ℕ) (g : X.V →ₗ[ℚ] Y.V), (Rf ^ k) g = (-1 : ℚ) ^ k • (g ∘ₗ (F₁ ^ k)) := by
      intro k g
      induction k with
      | zero =>
        ext x
        simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        ext x
        change -((-1 : ℚ) ^ k • g ((F₁ ^ k) (F₁ x))) = (-1 : ℚ) ^ (k + 1) • g ((F₁ ^ (k + 1)) x)
        rw [pow_succ, pow_succ]
        simp only [Module.End.mul_apply]
        rw [mul_comm ((-1 : ℚ) ^ k) (-1), ← smul_smul, neg_one_smul]
    have hLf0 : Lf ^ M₂ = 0 := by
      ext g x
      rw [hLf_pow, hFM₂, LinearMap.zero_comp]
      rfl
    have hRf0 : Rf ^ M₁ = 0 := by
      ext g x
      rw [hRf_pow, hFM₁, LinearMap.comp_zero, smul_zero]
      rfl
    have hadF_eq : adF' = Lf + Rf := by
      ext g x
      simp [adF', Lf, Rf, sub_eq_add_neg]
    have hadF_nil : adF' ^ (M₂ + M₁) = 0 := by
      rw [hadF_eq, hLR.add_pow]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : M₂ ≤ i
      · rw [pow_eq_zero_of_le hLf0 hi, zero_mul, zero_mul]
      · have hj : M₁ ≤ (M₂ + M₁) - i := by omega
        rw [pow_eq_zero_of_le hRf0 hj, mul_zero, zero_mul]
    let δ : X.V →ₗ[ℚ] Y.V := adF' fl
    have hδE : adE' δ = 0 := by
      have := LinearMap.congr_fun hadEF fl
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
      have hHfl : adH' fl = 0 := by simp [adH', hfH]
      have hEfl : adE' fl = 0 := by simp [adE', hfE]
      rw [hHfl, hEfl, map_zero, sub_zero] at this
      exact this
    have hδH : adH' δ = (-2 : ℚ) • δ := by
      have := LinearMap.congr_fun hadHF fl
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
      have hHfl : adH' fl = 0 := by simp [adH', hfH]
      rw [hHfl, map_zero, sub_zero] at this
      exact this
    have hδ0 : δ = 0 := sl2_highest_neg_two_eq_zero hadHE hadHF hadEF hadF_nil hδE hδH
    have hδ_eq : F₂ ∘ₗ fl - fl ∘ₗ F₁ = 0 := hδ0
    exact (sub_eq_zero.mp hδ_eq).symm
  exact ⟨hfH, hfE, hfF⟩

/-- `P` is closed under isomorphisms. -/
instance P_isClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    obtain ⟨H, E, F, hsl⟩ := hX
    let φ : X.V ≃ₗ[ℚ] Y.V :=
      FGModuleCat.isoToLinearEquiv ((Action.forget (FGModuleCat.{0} ℚ) Borel).mapIso e)
    have hφ_op : ∀ b : Borel, op Y b = φ.conj (op X b) := by
      intro b
      have hc := congrArg fgHom (e.hom.comm b)
      ext y
      have h1 := LinearMap.congr_fun hc (φ.symm y)
      simp only [fgHom_comp, LinearMap.comp_apply] at h1
      have hφ_hom : ∀ x, fgHom e.hom.hom x = φ x := fun _ => rfl
      simp_rw [hφ_hom] at h1
      rw [φ.apply_symm_apply] at h1
      change fgHom (Y.ρ b) y = φ (fgHom (X.ρ b) (φ.symm y))
      exact h1.symm
    have hconj_pow : ∀ k : ℕ, (φ.conj E) ^ k = φ.conj (E ^ k) := by
      intro k
      induction k with
      | zero =>
        ext y
        simp [LinearEquiv.conj_apply]
      | succ k ih =>
        rw [pow_succ', ih]
        change φ.conj E ∘ₗ φ.conj (E ^ k) = φ.conj (E ^ (k + 1))
        rw [← LinearEquiv.conj_comp, pow_succ']
        rfl
    refine ⟨φ.conj H, φ.conj E, φ.conj F, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, ← map_sub φ.conj, hsl.hHE,
        map_smul φ.conj]
    · rw [← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, ← map_sub φ.conj, hsl.hHF,
        map_smul φ.conj]
    · rw [← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, ← map_sub φ.conj, hsl.hEF]
    · rw [HasIntWeights, eq_top_iff]
      intro y _
      have hx : φ.symm y ∈ ⨆ n : ℤ, Module.End.eigenspace H (n : ℚ) := by
        rw [hsl.hH]; trivial
      have hmap : (⨆ n : ℤ, Module.End.eigenspace H (n : ℚ)).map φ.toLinearMap ≤
          ⨆ n : ℤ, Module.End.eigenspace (φ.conj H) (n : ℚ) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun n => ?_
        rintro z ⟨x, hx', rfl⟩
        refine Submodule.mem_iSup_of_mem n ?_
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx'
        rw [Module.End.mem_eigenspace_iff]
        simp [LinearEquiv.conj_apply, hx']
      simpa using hmap ⟨φ.symm y, hx, φ.apply_symm_apply y⟩
    · obtain ⟨N, hEN, hu⟩ := hsl.hexp
      refine ⟨N, ?_, ?_⟩
      · rw [hconj_pow, hEN, map_zero]
      · intro u
        rw [hφ_op (Borel.unip u), hu u]
        unfold expNilp
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul φ.conj, hconj_pow]
    · intro t n v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hsym : φ.symm v ∈ Module.End.eigenspace H (n : ℚ) := by
        rw [Module.End.mem_eigenspace_iff]
        apply φ.injective
        change φ (H (φ.symm v)) = φ ((n : ℚ) • φ.symm v)
        rw [map_smul, φ.apply_symm_apply]
        exact hv
      rw [hφ_op (Borel.diag t), LinearEquiv.conj_apply]
      dsimp
      rw [hsl.hdiag t n _ hsym, map_smul, φ.apply_symm_apply]

/-- `P` contains a zero object. -/
instance P_containsZero : P.ContainsZero where
  exists_zero := by
    let Z : T := Action.mk (FGModuleCat.of ℚ PUnit) 1
    refine ⟨Z, ?_, 0, 0, 0, ?_⟩
    · rw [IsZero.iff_id_eq_zero]
      apply Action.Hom.ext
      apply fgHom_eq
      ext ⟨⟩
    · refine ⟨by simp, by simp, by simp, ?_, ⟨1, by simp, fun u => ?_⟩, fun t n v _ => ?_⟩
      · rw [HasIntWeights, eq_top_iff]
        intro v _
        have hv0 : v = 0 := Subsingleton.elim v 0
        rw [hv0]
        exact Submodule.zero_mem _
      · apply LinearMap.ext
        intro v
        exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _

/-- Binary product object in `T`. -/
def prodObj (X Y : T) : T :=
  Action.mk (FGModuleCat.of ℚ (X.V × Y.V))
    { toFun := fun b => FGModuleCat.ofHom (LinearMap.prodMap (op X b) (op Y b))
      map_one' := by
        apply fgHom_eq
        apply LinearMap.ext
        rintro ⟨x, y⟩
        change (op X 1 x, op Y 1 y) = (x, y)
        simp only [op_one, LinearMap.id_apply]
      map_mul' := fun a b => by
        apply fgHom_eq
        apply LinearMap.ext
        rintro ⟨x, y⟩
        change (op X (a * b) x, op Y (a * b) y) = (op X a (op X b x), op Y a (op Y b y))
        simp only [op_mul, LinearMap.comp_apply] }

/-- Binary product fan for `prodObj X Y`. -/
def prodFan (X Y : T) : BinaryFan X Y :=
  BinaryFan.mk
    (⟨FGModuleCat.ofHom (LinearMap.fst ℚ X.V Y.V), fun b => by
      apply fgHom_eq; apply LinearMap.ext; rintro ⟨x, y⟩; rfl⟩ : prodObj X Y ⟶ X)
    (⟨FGModuleCat.ofHom (LinearMap.snd ℚ X.V Y.V), fun b => by
      apply fgHom_eq; apply LinearMap.ext; rintro ⟨x, y⟩; rfl⟩ : prodObj X Y ⟶ Y)

/-- `prodObj X Y` is a categorical binary product of `X` and `Y`. -/
def prodFanIsLimit (X Y : T) : IsLimit (prodFan X Y) :=
  BinaryFan.IsLimit.mk _
    (fun {W} f g =>
      ⟨FGModuleCat.ofHom (LinearMap.prod (fgHom f.hom) (fgHom g.hom)), fun b => by
        apply fgHom_eq
        apply LinearMap.ext
        intro w
        apply Prod.ext
        · exact LinearMap.congr_fun (congrArg fgHom (f.comm b)) w
        · exact LinearMap.congr_fun (congrArg fgHom (g.comm b)) w⟩)
    (fun _ _ => by apply Action.Hom.ext; apply fgHom_eq; apply LinearMap.ext; intro w; rfl)
    (fun _ _ => by apply Action.Hom.ext; apply fgHom_eq; apply LinearMap.ext; intro w; rfl)
    (fun {W} _ _ m hm₁ hm₂ => by
      apply Action.Hom.ext
      apply fgHom_eq
      apply LinearMap.ext
      intro w
      apply Prod.ext
      · exact congrArg (fun h => fgHom h.hom w) hm₁
      · exact congrArg (fun h => fgHom h.hom w) hm₂)

/-- `P` is closed under binary products. -/
instance P_isClosedUnderBinaryProducts : P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro Z ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    have hX : P X := p.prop_diag_obj ⟨WalkingPair.left⟩
    have hY : P Y := p.prop_diag_obj ⟨WalkingPair.right⟩
    have hiso : prodObj X Y ≅ Z := by
      let coneProd : Cone p.diag :=
        (Cone.postcompose (Discrete.natIso fun j => by
          rcases j with ⟨_ | _⟩ <;> exact Iso.refl _).inv).obj (prodFan X Y)
      have hlim : IsLimit coneProd :=
        (IsLimit.postcomposeInvEquiv _ _).2 (prodFanIsLimit X Y)
      exact IsLimit.conePointUniqueUpToIso hlim p.isLimit
    refine P.prop_of_iso hiso ?_
    obtain ⟨H₁, E₁, F₁, h₁⟩ := hX
    obtain ⟨H₂, E₂, F₂, h₂⟩ := hY
    let Hprod : (prodObj X Y).V →ₗ[ℚ] (prodObj X Y).V := LinearMap.prodMap H₁ H₂
    let Eprod : (prodObj X Y).V →ₗ[ℚ] (prodObj X Y).V := LinearMap.prodMap E₁ E₂
    let Fprod : (prodObj X Y).V →ₗ[ℚ] (prodObj X Y).V := LinearMap.prodMap F₁ F₂
    refine ⟨Hprod, Eprod, Fprod, ?_⟩
    refine ⟨?_, ?_, ?_, hasIntWeights_prod h₁.hH h₂.hH, ?_, ?_⟩
    · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
      · exact LinearMap.congr_fun h₁.hHE x
      · exact LinearMap.congr_fun h₂.hHE y
    · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
      · exact LinearMap.congr_fun h₁.hHF x
      · exact LinearMap.congr_fun h₂.hHF y
    · apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
      · exact LinearMap.congr_fun h₁.hEF x
      · exact LinearMap.congr_fun h₂.hEF y
    · obtain ⟨N₁, hN₁, hu₁⟩ := h₁.hexp
      obtain ⟨N₂, hN₂, hu₂⟩ := h₂.hexp
      let N := max N₁ N₂
      have hE₁N : E₁ ^ N = 0 := pow_eq_zero_of_le hN₁ (le_max_left _ _)
      have hE₂N : E₂ ^ N = 0 := pow_eq_zero_of_le hN₂ (le_max_right _ _)
      have hpow : ∀ (k : ℕ) (p : (prodObj X Y).V), (Eprod ^ k) p = ((E₁ ^ k) p.1, (E₂ ^ k) p.2) := by
        intro k
        induction k with
        | zero => intro p; rfl
        | succ k ih =>
          intro p
          rw [pow_succ', Module.End.mul_apply]
          change Eprod ((Eprod ^ k) p) = _
          rw [ih p]
          change (E₁ ((E₁ ^ k) p.1), E₂ ((E₂ ^ k) p.2)) = ((E₁ ^ (k + 1)) p.1, (E₂ ^ (k + 1)) p.2)
          rw [pow_succ', pow_succ']
          rfl
      refine ⟨N, ?_, fun u => ?_⟩
      · apply LinearMap.ext; intro p
        change (Eprod ^ N) p = (0, 0)
        rw [hpow, hE₁N, hE₂N]
        rfl
      · apply LinearMap.ext; intro p
        change (op X (Borel.unip u) p.1, op Y (Borel.unip u) p.2) = (expNilp N u Eprod) p
        rw [hu₁ u, hu₂ u, expNilp_congr hN₁ hE₁N u, expNilp_congr hN₂ hE₂N u]
        unfold expNilp
        rw [LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        let p' : Prod ↑X.V ↑Y.V := p
        let fstP : (prodObj X Y).V → ↑X.V := fun q => (q : Prod ↑X.V ↑Y.V).1
        let sndP : (prodObj X Y).V → ↑Y.V := fun q => (q : Prod ↑X.V ↑Y.V).2
        apply Prod.ext
        · change ∑ i ∈ Finset.range N, ((u ^ i / (Nat.factorial i : ℚ)) • (E₁ ^ i)) p'.1 =
              fstP (∑ i ∈ Finset.range N, ((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p)
          have hsum_fst : ∀ (s : Finset ℕ) (f : ℕ → (prodObj X Y).V),
              fstP (∑ i ∈ s, f i) = ∑ i ∈ s, fstP (f i) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change fstP (f a) + fstP (∑ i ∈ t, f i) = _
              rw [ih]
          rw [hsum_fst]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hstep : (((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p : Prod ↑X.V ↑Y.V) =
              ((u ^ i / (Nat.factorial i : ℚ)) • (E₁ ^ i) p'.1,
               (u ^ i / (Nat.factorial i : ℚ)) • (E₂ ^ i) p'.2) := by
            rw [LinearMap.smul_apply, hpow i p]
            rfl
          rw [show fstP (((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p) =
              ((u ^ i / (Nat.factorial i : ℚ)) • (E₁ ^ i) p'.1) from by
            simpa [LinearMap.smul_apply] using congrArg Prod.fst hstep]
          rfl
        · change ∑ i ∈ Finset.range N, ((u ^ i / (Nat.factorial i : ℚ)) • (E₂ ^ i)) p'.2 =
              sndP (∑ i ∈ Finset.range N, ((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p)
          have hsum_snd : ∀ (s : Finset ℕ) (f : ℕ → (prodObj X Y).V),
              sndP (∑ i ∈ s, f i) = ∑ i ∈ s, sndP (f i) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change sndP (f a) + sndP (∑ i ∈ t, f i) = _
              rw [ih]
          rw [hsum_snd]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hstep : (((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p : Prod ↑X.V ↑Y.V) =
              ((u ^ i / (Nat.factorial i : ℚ)) • (E₁ ^ i) p'.1,
               (u ^ i / (Nat.factorial i : ℚ)) • (E₂ ^ i) p'.2) := by
            rw [LinearMap.smul_apply, hpow i p]
            rfl
          rw [show sndP (((u ^ i / (Nat.factorial i : ℚ)) • (Eprod ^ i)) p) =
              ((u ^ i / (Nat.factorial i : ℚ)) • (E₂ ^ i) p'.2) from by
            simpa [LinearMap.smul_apply] using congrArg Prod.snd hstep]
          rfl
    · intro t n ⟨x, y⟩ hv
      have hv' : Hprod (x, y) = (n : ℚ) • (x, y) := Module.End.mem_eigenspace_iff.mp hv
      have hx : x ∈ Module.End.eigenspace H₁ (n : ℚ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact congrArg Prod.fst hv'
      have hy : y ∈ Module.End.eigenspace H₂ (n : ℚ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact congrArg Prod.snd hv'
      change (op X (Borel.diag t) x, op Y (Borel.diag t) y) = (t : ℚ) ^ n • (x, y)
      rw [h₁.hdiag t n x hx, h₂.hdiag t n y hy]
      rfl

/-- `P` is closed under finite products. -/
instance P_isClosedUnderFiniteProducts : P.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

theorem P_kernel_of_isLimit {X₁ X₂ : T} (f : X₁ ⟶ X₂) (k : KernelFork f)
    (hk : IsLimit k) (hX₁ : P X₁) (hX₂ : P X₂) : P k.pt := by
    obtain ⟨H₁, E₁, F₁, h₁⟩ := hX₁
    obtain ⟨H₂, E₂, F₂, h₂⟩ := hX₂
    obtain ⟨hfH, hfE, hfF⟩ := P_comm_HEF h₁ h₂ f
    let fl := fgHom f.hom
    let U : Submodule ℚ X₁.V := LinearMap.ker fl
    have hU_H : ∀ u ∈ U, H₁ u ∈ U := by
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      have this := LinearMap.congr_fun hfH u
      simp only [LinearMap.comp_apply] at this
      change fl (H₁ u) = H₂ (fl u) at this
      rw [this, hu, map_zero]
    have hU_E : ∀ u ∈ U, E₁ u ∈ U := by
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      have this := LinearMap.congr_fun hfE u
      simp only [LinearMap.comp_apply] at this
      change fl (E₁ u) = E₂ (fl u) at this
      rw [this, hu, map_zero]
    have hU_F : ∀ u ∈ U, F₁ u ∈ U := by
      intro u hu
      rw [LinearMap.mem_ker] at hu ⊢
      have this := LinearMap.congr_fun hfF u
      simp only [LinearMap.comp_apply] at this
      change fl (F₁ u) = F₂ (fl u) at this
      rw [this, hu, map_zero]
    have hU_op : ∀ (b : Borel) (u : X₁.V), u ∈ U → op X₁ b u ∈ U := by
      intro b u hu
      rw [LinearMap.mem_ker] at hu ⊢
      have hc := congrArg fgHom (f.comm b)
      have := LinearMap.congr_fun hc u
      simp only [fgHom_comp, LinearMap.comp_apply] at this
      change fl (op X₁ b u) = op X₂ b (fl u) at this
      rw [this, hu, map_zero]
    let kerObj : T := Action.mk (FGModuleCat.of ℚ U)
      { toFun := fun b => FGModuleCat.ofHom ((op X₁ b).restrict (hU_op b))
        map_one' := by
          apply fgHom_eq
          apply LinearMap.ext; rintro ⟨u, hu⟩
          apply Subtype.ext
          change op X₁ 1 u = u
          rw [op_one, LinearMap.id_apply]
        map_mul' := fun a b => by
          apply fgHom_eq
          apply LinearMap.ext; rintro ⟨u, hu⟩
          apply Subtype.ext
          change op X₁ (a * b) u = op X₁ a (op X₁ b u)
          rw [op_mul, LinearMap.comp_apply] }
    let ι : kerObj ⟶ X₁ :=
      ⟨FGModuleCat.ofHom U.subtype, fun b => by apply fgHom_eq; ext ⟨u, hu⟩; rfl⟩
    have hw : ι ≫ f = 0 := by
      apply Action.Hom.ext
      apply fgHom_eq
      ext ⟨u, hu⟩
      exact hu
    let forkK : KernelFork f := KernelFork.ofι ι hw
    have hlim : IsLimit forkK :=
      KernelFork.IsLimit.ofι _ _
        (fun {W} g hg =>
          ⟨FGModuleCat.ofHom (LinearMap.codRestrict U (fgHom g.hom) fun w => by
            rw [LinearMap.mem_ker]
            exact congrArg (fun h => fgHom h.hom w) hg), fun b => by
            apply fgHom_eq
            ext w
            exact congrArg (fun h => fgHom h w) (g.comm b)⟩)
        (fun _ _ => by apply Action.Hom.ext; apply fgHom_eq; ext w; rfl)
        (fun {W} g _ m hm => by
          apply Action.Hom.ext
          apply fgHom_eq
          ext w
          exact congrArg (fun h => fgHom h.hom w) hm)
    have hiso : kerObj ≅ k.pt := IsLimit.conePointUniqueUpToIso hlim hk
    refine P.prop_of_iso hiso ?_
    refine ⟨H₁.restrict hU_H, E₁.restrict hU_E, F₁.restrict hU_F, ?_⟩
    refine ⟨?_, ?_, ?_, hasIntWeights_sub h₁.hH hU_H, ?_, ?_⟩
    · apply LinearMap.ext; rintro ⟨u, hu⟩; apply Subtype.ext; exact LinearMap.congr_fun h₁.hHE u
    · apply LinearMap.ext; rintro ⟨u, hu⟩; apply Subtype.ext; exact LinearMap.congr_fun h₁.hHF u
    · apply LinearMap.ext; rintro ⟨u, hu⟩; apply Subtype.ext; exact LinearMap.congr_fun h₁.hEF u
    · obtain ⟨N, hEN, hu⟩ := h₁.hexp
      have hpow : ∀ (k : ℕ) (u : X₁.V) (hu : u ∈ U),
          (((E₁.restrict hU_E) ^ k) ⟨u, hu⟩ : X₁.V) = (E₁ ^ k) u := by
        intro k
        induction k with
        | zero => intro u hu; rfl
        | succ k ih =>
          intro u hu
          rw [pow_succ', Module.End.mul_apply]
          change E₁ (((E₁.restrict hU_E) ^ k) ⟨u, hu⟩ : X₁.V) = (E₁ ^ (k + 1)) u
          rw [ih u hu, pow_succ']
          rfl
      refine ⟨N, ?_, fun w => ?_⟩
      · apply LinearMap.ext; rintro ⟨v, hv⟩
        apply Subtype.ext
        rw [hpow, hEN]
        rfl
      · apply LinearMap.ext; rintro ⟨v, hv⟩
        apply Subtype.ext
        change op X₁ (Borel.unip w) v = ((expNilp N w (E₁.restrict hU_E)) ⟨v, hv⟩ : X₁.V)
        rw [hu w]
        unfold expNilp
        rw [LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hpow k v hv]
    · intro t n ⟨v, hv⟩ hmem
      rw [Module.End.mem_eigenspace_iff] at hmem
      have hv_eig : v ∈ Module.End.eigenspace H₁ (n : ℚ) := by
        rw [Module.End.mem_eigenspace_iff]
        exact congrArg Subtype.val hmem
      apply Subtype.ext
      exact h₁.hdiag t n v hv_eig

/-- `P` is closed under kernels. -/
instance P_isClosedUnderKernels : P.IsClosedUnderKernels where
  kernels_le := by
    rintro K ⟨f, k, hk, h₁, h₂⟩
    exact P_kernel_of_isLimit f k hk h₁ h₂

theorem aeval_mapQ_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    (U : Submodule ℚ V) (H : V →ₗ[ℚ] V) (hU : U ≤ U.comap H)
    (q : Polynomial ℚ) (y : V) :
    (Polynomial.aeval (U.mapQ U H hU) q) (U.mkQ y) = U.mkQ ((Polynomial.aeval H q) y) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    change ((algebraMap ℚ ((V ⧸ U) →ₗ[ℚ] (V ⧸ U)) a) * (U.mapQ U H hU ^ k)) (U.mkQ y) =
      U.mkQ (((algebraMap ℚ (V →ₗ[ℚ] V) a) * (H ^ k)) y)
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
      rfl

theorem P_cokernel_of_isColimit {X₁ X₂ : T} (f : X₁ ⟶ X₂) (k : CokernelCofork f)
    (hk : IsColimit k) (hX₁ : P X₁) (hX₂ : P X₂) : P k.pt := by
    obtain ⟨H₁, E₁, F₁, h₁⟩ := hX₁
    obtain ⟨H₂, E₂, F₂, h₂⟩ := hX₂
    obtain ⟨hfH, hfE, hfF⟩ := P_comm_HEF h₁ h₂ f
    let fl := fgHom f.hom
    let U : Submodule ℚ X₂.V := LinearMap.range fl
    have hU_H : U ≤ U.comap H₂ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨H₁ x, LinearMap.congr_fun hfH x⟩
    have hU_E : U ≤ U.comap E₂ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨E₁ x, LinearMap.congr_fun hfE x⟩
    have hU_F : U ≤ U.comap F₂ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨F₁ x, LinearMap.congr_fun hfF x⟩
    have hU_op : ∀ b : Borel, U ≤ U.comap (op X₂ b) := by
      intro b
      rintro _ ⟨x, rfl⟩
      have hc := LinearMap.congr_fun (congrArg fgHom (f.comm b)) x
      exact ⟨op X₁ b x, hc⟩
    let cokerObj : T := Action.mk (FGModuleCat.of ℚ (X₂.V ⧸ U))
      { toFun := fun b => FGModuleCat.ofHom (U.mapQ U (op X₂ b) (hU_op b))
        map_one' := by
          apply fgHom_eq
          apply U.quot_hom_ext
          intro x
          change U.mkQ (op X₂ 1 x) = U.mkQ x
          rw [op_one, LinearMap.id_apply]
        map_mul' := fun a b => by
          apply fgHom_eq
          apply U.quot_hom_ext
          intro x
          change U.mkQ (op X₂ (a * b) x) = U.mkQ (op X₂ a (op X₂ b x))
          rw [op_mul, LinearMap.comp_apply] }
    let π : X₂ ⟶ cokerObj :=
      ⟨FGModuleCat.ofHom U.mkQ, fun b => by
        apply fgHom_eq
        ext x
        rfl⟩
    have hw : f ≫ π = 0 := by
      apply Action.Hom.ext
      apply fgHom_eq
      ext x
      change U.mkQ (fl x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    let coforkK : CokernelCofork f := CokernelCofork.ofπ π hw
    have hcolim : IsColimit coforkK :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg =>
          ⟨FGModuleCat.ofHom (U.liftQ (fgHom g.hom) (by
            rintro _ ⟨x, rfl⟩
            exact congrArg (fun h => fgHom h.hom x) hg)), fun b => by
            apply fgHom_eq
            apply U.quot_hom_ext
            intro x
            exact LinearMap.congr_fun (congrArg fgHom (g.comm b)) x⟩)
        (fun _ _ => by
          apply Action.Hom.ext
          apply fgHom_eq
          ext x
          rfl)
        (fun {W} g _ m hm => by
          apply Action.Hom.ext
          apply fgHom_eq
          apply U.quot_hom_ext
          intro x
          exact congrArg (fun h => fgHom h.hom x) hm)
    have hiso : cokerObj ≅ k.pt := IsColimit.coconePointUniqueUpToIso hcolim hk
    refine P.prop_of_iso hiso ?_
    refine ⟨U.mapQ U H₂ hU_H, U.mapQ U E₂ hU_E, U.mapQ U F₂ hU_F, ?_⟩
    refine ⟨?_, ?_, ?_, hasIntWeights_quot h₂.hH hU_H, ?_, ?_⟩
    · apply U.quot_hom_ext
      intro x
      have h1 := LinearMap.congr_fun h₂.hHE x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
      change U.mkQ (H₂ (E₂ x) - E₂ (H₂ x)) = (2 : ℚ) • U.mkQ (E₂ x)
      rw [h1, map_smul]
    · apply U.quot_hom_ext
      intro x
      have h1 := LinearMap.congr_fun h₂.hHF x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
      change U.mkQ (H₂ (F₂ x) - F₂ (H₂ x)) = (-2 : ℚ) • U.mkQ (F₂ x)
      rw [h1, map_smul]
    · apply U.quot_hom_ext
      intro x
      have h1 := LinearMap.congr_fun h₂.hEF x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1
      change U.mkQ (E₂ (F₂ x) - F₂ (E₂ x)) = U.mkQ (H₂ x)
      rw [h1]
    · obtain ⟨N, hEN, hu⟩ := h₂.hexp
      have hpow : ∀ (k : ℕ) (x : X₂.V), ((U.mapQ U E₂ hU_E) ^ k) (U.mkQ x) = U.mkQ ((E₂ ^ k) x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [pow_succ', Module.End.mul_apply]
          change (U.mapQ U E₂ hU_E) (((U.mapQ U E₂ hU_E) ^ k) (U.mkQ x)) = U.mkQ ((E₂ ^ (k + 1)) x)
          rw [ih x, pow_succ', Module.End.mul_apply]
          rfl
      refine ⟨N, ?_, fun u => ?_⟩
      · apply U.quot_hom_ext
        intro x
        change (U.mapQ U E₂ hU_E ^ N) (U.mkQ x) = 0
        rw [hpow, hEN, LinearMap.zero_apply, map_zero]
      · apply U.quot_hom_ext
        intro x
        change U.mkQ (op X₂ (Borel.unip u) x) = (expNilp N u (U.mapQ U E₂ hU_E)) (U.mkQ x)
        rw [hu u]
        unfold expNilp
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hpow]
    · intro t n q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
      rw [Module.End.mem_eigenspace_iff] at hq
      obtain ⟨S, Pproj, hPq, hsum, hHP, _⟩ := exists_proj_of_hasIntWeights h₂.hH
      have hx : x = ∑ m ∈ S, Pproj m x := by
        simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsum x).symm
      have hq_eq : U.mkQ (op X₂ (Borel.diag t) x) = (t : ℚ) ^ n • U.mkQ x := by
        have h_eig_q : ∀ m ∈ S, m ≠ n → U.mkQ (Pproj m x) = 0 := by
          intro m _ hmn
          have hm1 : (U.mapQ U H₂ hU_H) (U.mkQ (Pproj m x)) = (m : ℚ) • U.mkQ (Pproj m x) := by
            have h1 := LinearMap.congr_fun (hHP m) x
            simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
            change U.mkQ (H₂ (Pproj m x)) = (m : ℚ) • U.mkQ (Pproj m x)
            rw [h1, map_smul]
          have hm2 : (U.mapQ U H₂ hU_H) (U.mkQ (Pproj m x)) = (n : ℚ) • U.mkQ (Pproj m x) := by
            obtain ⟨qpoly, hqpoly⟩ := hPq m
            have hcomm_q : (U.mapQ U H₂ hU_H) ∘ₗ Polynomial.aeval (U.mapQ U H₂ hU_H) qpoly =
                Polynomial.aeval (U.mapQ U H₂ hU_H) qpoly ∘ₗ U.mapQ U H₂ hU_H :=
              (aeval_comm_of_comm (rfl : U.mapQ U H₂ hU_H ∘ₗ U.mapQ U H₂ hU_H =
                U.mapQ U H₂ hU_H ∘ₗ U.mapQ U H₂ hU_H) qpoly).symm
            have h1 := LinearMap.congr_fun hcomm_q (U.mkQ x)
            simp only [LinearMap.comp_apply, aeval_mapQ_apply, ← hqpoly] at h1
            have hq' : (U.mapQ U H₂ hU_H) (U.mkQ x) = (n : ℚ) • U.mkQ x := hq
            rw [h1, hq', map_smul, aeval_mapQ_apply, ← hqpoly]
          have hdiff : ((m : ℚ) - (n : ℚ)) • U.mkQ (Pproj m x) = 0 := by
            rw [sub_smul, ← hm1, hm2, sub_self]
          exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hmn))
        conv_lhs => rw [hx, map_sum, map_sum]
        conv_rhs => rw [hx, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hPm : Pproj m x ∈ Module.End.eigenspace H₂ (m : ℚ) := by
          rw [Module.End.mem_eigenspace_iff]
          exact LinearMap.congr_fun (hHP m) x
        rw [h₂.hdiag t m _ hPm, map_smul]
        by_cases hmn : m = n
        · subst hmn; rfl
        · have hz := h_eig_q m hm hmn
          rw [hz, smul_zero, smul_zero]
      exact hq_eq

/-- `P` is closed under cokernels. -/
instance P_isClosedUnderCokernels : P.IsClosedUnderCokernels where
  cokernels_le := by
    rintro K ⟨f, k, hk, h₁, h₂⟩
    exact P_cokernel_of_isColimit f k hk h₁ h₂

/-- `P` is monoidal (contains the unit and is closed under tensor products). -/
instance P_isMonoidal : P.IsMonoidal where
  prop_unit := by
    refine ⟨0, 0, 0, ?_⟩
    refine ⟨by simp, by simp, by simp, ?_, ⟨1, by simp, fun u => ?_⟩, fun t n v hv => ?_⟩
    · rw [HasIntWeights, eq_top_iff]
      intro v _
      refine Submodule.mem_iSup_of_mem 0 ?_
      rw [Module.End.mem_eigenspace_iff]
      simp
    · rw [expNilp_zero_op (by decide) u]
      rfl
    · rw [Module.End.mem_eigenspace_iff] at hv
      change (v : ℚ) = (t : ℚ) ^ n • (v : ℚ)
      by_cases hn : n = 0
      · subst hn; simp
      · have hv0 : (v : ℚ) = 0 := by
          have : (0 : ℚ) = (n : ℚ) • (v : ℚ) := hv
          exact (smul_eq_zero.mp this.symm).resolve_left (Int.cast_ne_zero.mpr hn)
        rw [hv0, smul_zero]
  prop_tensor {X Y} hX hY := by
    obtain ⟨H₁, E₁, F₁, h₁⟩ := hX
    obtain ⟨H₂, E₂, F₂, h₂⟩ := hY
    let Ht : TensorProduct ℚ X.V Y.V →ₗ[ℚ] TensorProduct ℚ X.V Y.V :=
      H₁.rTensor Y.V + H₂.lTensor X.V
    let Et : TensorProduct ℚ X.V Y.V →ₗ[ℚ] TensorProduct ℚ X.V Y.V :=
      E₁.rTensor Y.V + E₂.lTensor X.V
    let Ft : TensorProduct ℚ X.V Y.V →ₗ[ℚ] TensorProduct ℚ X.V Y.V :=
      F₁.rTensor Y.V + F₂.lTensor X.V
    have hcomm_rl : ∀ (A : X.V →ₗ[ℚ] X.V) (B : Y.V →ₗ[ℚ] Y.V),
        A.rTensor Y.V ∘ₗ B.lTensor X.V = B.lTensor X.V ∘ₗ A.rTensor Y.V := by
      intro A B
      apply TensorProduct.ext'
      intro x y
      rfl
    have hbracket : ∀ (A₁ B₁ C₁ : X.V →ₗ[ℚ] X.V) (A₂ B₂ C₂ : Y.V →ₗ[ℚ] Y.V) (c : ℚ),
        A₁ ∘ₗ B₁ - B₁ ∘ₗ A₁ = c • C₁ →
        A₂ ∘ₗ B₂ - B₂ ∘ₗ A₂ = c • C₂ →
        (A₁.rTensor Y.V + A₂.lTensor X.V) ∘ₗ (B₁.rTensor Y.V + B₂.lTensor X.V) -
          (B₁.rTensor Y.V + B₂.lTensor X.V) ∘ₗ (A₁.rTensor Y.V + A₂.lTensor X.V) =
          c • (C₁.rTensor Y.V + C₂.lTensor X.V) := by
      intro A₁ B₁ C₁ A₂ B₂ C₂ c h1 h2
      apply TensorProduct.ext'
      intro x y
      have h1x := LinearMap.congr_fun h1 x
      have h2y := LinearMap.congr_fun h2 y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1x h2y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.smul_apply, map_add]
      have hrhs : (c • C₁ x) ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] (c • C₂ y) =
          c • (C₁ x ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] C₂ y) := by
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add]
      rw [← hrhs, ← h1x, ← h2y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    refine ⟨Ht, Et, Ft, ?_⟩
    refine ⟨hbracket _ _ _ _ _ _ 2 h₁.hHE h₂.hHE, hbracket _ _ _ _ _ _ (-2) h₁.hHF h₂.hHF,
      by simpa only [one_smul] using hbracket _ _ _ _ _ _ 1 (by simpa using h₁.hEF) (by simpa using h₂.hEF),
      hasIntWeights_tensor h₁.hH h₂.hH, ?_, ?_⟩
    · obtain ⟨N₁, hN₁, hu₁⟩ := h₁.hexp
      obtain ⟨N₂, hN₂, hu₂⟩ := h₂.hexp
      have hEr_pow : ∀ k : ℕ, (E₁.rTensor Y.V) ^ k = (E₁ ^ k).rTensor Y.V := by
        intro k
        induction k with
        | zero => ext x y; rfl
        | succ k ih =>
          rw [pow_succ', ih]
          apply TensorProduct.ext'
          intro x y
          simp [pow_succ']
      have hEl_pow : ∀ k : ℕ, (E₂.lTensor X.V) ^ k = (E₂ ^ k).lTensor X.V := by
        intro k
        induction k with
        | zero => ext x y; rfl
        | succ k ih =>
          rw [pow_succ', ih]
          apply TensorProduct.ext'
          intro x y
          simp [pow_succ']
      have hErN : (E₁.rTensor Y.V) ^ N₁ = 0 := by
        rw [hEr_pow, hN₁]
        apply TensorProduct.ext'
        intro x y
        simp
      have hElN : (E₂.lTensor X.V) ^ N₂ = 0 := by
        rw [hEl_pow, hN₂]
        apply TensorProduct.ext'
        intro x y
        simp
      have hEt_pow : Et ^ (N₁ + N₂) = 0 := by
        have hcr := hcomm_rl E₁ E₂
        change Commute (E₁.rTensor Y.V) (E₂.lTensor X.V) at hcr
        change (E₁.rTensor Y.V + E₂.lTensor X.V) ^ (N₁ + N₂) = 0
        rw [hcr.add_pow]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : N₁ ≤ i
        · rw [pow_eq_zero_of_le hErN hi, zero_mul, zero_mul]
        · have hj : N₂ ≤ (N₁ + N₂) - i := by omega
          rw [pow_eq_zero_of_le hElN hj, mul_zero, zero_mul]
      refine ⟨N₁ + N₂, hEt_pow, fun u => ?_⟩
      change TensorProduct.map (op X (Borel.unip u)) (op Y (Borel.unip u)) = expNilp (N₁ + N₂) u Et
      rw [← expNilp_one_smul (N₁ + N₂) u Et]
      have hsmul : u • Et = u • (E₁.rTensor Y.V) + u • (E₂.lTensor X.V) := smul_add _ _ _
      rw [hsmul, expNilp_add_op (hcomm_rl E₁ E₂) hErN hElN u u]
      rw [hu₁ u, hu₂ u]
      apply TensorProduct.ext'
      intro x y
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, expNilp, LinearMap.sum_apply,
        LinearMap.smul_apply]
      have hsum_l : ∑ k ∈ Finset.range N₂, (u ^ k / (Nat.factorial k : ℚ)) •
            (E₂.lTensor X.V ^ k) (x ⊗ₜ[ℚ] y) =
          x ⊗ₜ[ℚ] ∑ k ∈ Finset.range N₂, (u ^ k / (Nat.factorial k : ℚ)) • (E₂ ^ k) y := by
        simp only [hEl_pow, LinearMap.lTensor_tmul]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.tmul_smul]
      have hsum_r : ∀ w : Y.V,
          ∑ k ∈ Finset.range N₁, (u ^ k / (Nat.factorial k : ℚ)) •
            (E₁.rTensor Y.V ^ k) (x ⊗ₜ[ℚ] w) =
          (∑ k ∈ Finset.range N₁, (u ^ k / (Nat.factorial k : ℚ)) • (E₁ ^ k) x) ⊗ₜ[ℚ] w := by
        intro w
        simp only [hEr_pow, LinearMap.rTensor_tmul]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
      rw [hsum_l, hsum_r]
    · intro t n z hz
      obtain ⟨S₁, P₁, _, hsum₁, hH₁P, _⟩ := exists_proj_of_hasIntWeights h₁.hH
      obtain ⟨S₂, P₂, _, hsum₂, hH₂P, _⟩ := exists_proj_of_hasIntWeights h₂.hH
      obtain ⟨St, Pt, hPqt, hsumt, hHtP, _⟩ := exists_proj_of_hasIntWeights (hasIntWeights_tensor h₁.hH h₂.hH)
      have hz_decomp : z = ∑ p ∈ S₁ ×ˢ S₂, TensorProduct.map (P₁ p.1) (P₂ p.2) z := by
        have hid : (∑ p ∈ S₁ ×ˢ S₂, TensorProduct.map (P₁ p.1) (P₂ p.2)) = LinearMap.id := by
          apply TensorProduct.ext'
          intro x y
          simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          rw [Finset.sum_product]
          have hx : x = ∑ m ∈ S₁, P₁ m x := by
            simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsum₁ x).symm
          have hy : y = ∑ n ∈ S₂, P₂ n y := by
            simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsum₂ y).symm
          conv_rhs => rw [hx, hy]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [TensorProduct.tmul_sum]
        simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hid z).symm
      have hp_eig : ∀ p ∈ S₁ ×ˢ S₂,
          TensorProduct.map (P₁ p.1) (P₂ p.2) z ∈ Module.End.eigenspace Ht ((p.1 + p.2 : ℤ) : ℚ) := by
        intro p _
        rw [Module.End.mem_eigenspace_iff]
        have hcomp : Ht ∘ₗ TensorProduct.map (P₁ p.1) (P₂ p.2) =
            ((p.1 + p.2 : ℤ) : ℚ) • TensorProduct.map (P₁ p.1) (P₂ p.2) := by
          apply TensorProduct.ext'
          intro x y
          simp only [Ht, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.add_apply,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.smul_apply]
          have h1x := LinearMap.congr_fun (hH₁P p.1) x
          have h2y := LinearMap.congr_fun (hH₂P p.2) y
          simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1x h2y
          rw [h1x, h2y]
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul, ← add_smul, Int.cast_add]
        exact LinearMap.congr_fun hcomp z
      have hp_op : ∀ p ∈ S₁ ×ˢ S₂,
          op (X ⊗ Y) (Borel.diag t) (TensorProduct.map (P₁ p.1) (P₂ p.2) z) =
            (t : ℚ) ^ (p.1 + p.2) • TensorProduct.map (P₁ p.1) (P₂ p.2) z := by
        intro p _
        have hcomp : TensorProduct.map (op X (Borel.diag t)) (op Y (Borel.diag t)) ∘ₗ
            TensorProduct.map (P₁ p.1) (P₂ p.2) =
            (t : ℚ) ^ (p.1 + p.2) • TensorProduct.map (P₁ p.1) (P₂ p.2) := by
          apply TensorProduct.ext'
          intro x y
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.smul_apply]
          have h1 : P₁ p.1 x ∈ Module.End.eigenspace H₁ (p.1 : ℚ) := by
            rw [Module.End.mem_eigenspace_iff]; exact LinearMap.congr_fun (hH₁P p.1) x
          have h2 : P₂ p.2 y ∈ Module.End.eigenspace H₂ (p.2 : ℚ) := by
            rw [Module.End.mem_eigenspace_iff]; exact LinearMap.congr_fun (hH₂P p.2) y
          rw [h₁.hdiag t p.1 _ h1, h₂.hdiag t p.2 _ h2]
          simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
            add_comm p.2 p.1, ← zpow_add₀ t.ne_zero]
        exact LinearMap.congr_fun hcomp z
      have hdiag_comm_Ht : op (X ⊗ Y) (Borel.diag t) ∘ₗ Ht = Ht ∘ₗ op (X ⊗ Y) (Borel.diag t) := by
        apply TensorProduct.ext'
        intro x y
        change (TensorProduct.map (op X (Borel.diag t)) (op Y (Borel.diag t))) (Ht (x ⊗ₜ y)) =
          Ht ((TensorProduct.map (op X (Borel.diag t)) (op Y (Borel.diag t))) (x ⊗ₜ y))
        have hc1 := LinearMap.congr_fun (op_diag_comm_H h₁ t) x
        have hc2 := LinearMap.congr_fun (op_diag_comm_H h₂ t) y
        simp only [Ht, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          map_add, TensorProduct.map_tmul]
        simp only [LinearMap.comp_apply] at hc1 hc2
        rw [hc1, hc2]
      have hzsum : z = ∑ k ∈ St, Pt k z := by
        simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsumt z).symm
      have hkill : ∀ k ∈ St, k ≠ n → Pt k z = 0 := by
        intro k _ hkn
        rw [Module.End.mem_eigenspace_iff] at hz
        have hk2 : Ht (Pt k z) = (k : ℚ) • Pt k z := LinearMap.congr_fun (hHtP k) z
        obtain ⟨qk, hqk⟩ := hPqt k
        have hcomm := LinearMap.congr_fun (aeval_comm_of_comm (rfl : Ht ∘ₗ Ht = Ht ∘ₗ Ht) qk) z
        rw [← hqk] at hcomm
        simp only [LinearMap.comp_apply] at hcomm
        have hk3 : Ht (Pt k z) = (n : ℚ) • Pt k z := by rw [← hcomm, hz, map_smul]
        have hdiff : ((k : ℚ) - (n : ℚ)) • Pt k z = 0 := by
          rw [sub_smul, ← hk2, hk3, sub_self]
        exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hkn))
      by_cases hnSt : n ∈ St
      · have hPt_z : Pt n z = z := by
          calc
            Pt n z = ∑ k ∈ St, Pt k z := (Finset.sum_eq_single_of_mem n hnSt (fun k hk hkn => hkill k hk hkn)).symm
            _ = z := hzsum.symm
        obtain ⟨qn, hqn⟩ := hPqt n
        have hPt_op : op (X ⊗ Y) (Borel.diag t) (Pt n z) = Pt n (op (X ⊗ Y) (Borel.diag t) z) := by
          have h := LinearMap.congr_fun (aeval_comm_of_comm hdiag_comm_Ht.symm qn) z
          rw [← hqn] at h
          exact h.symm
        have hPt_kill_p : ∀ p ∈ S₁ ×ˢ S₂, p.1 + p.2 ≠ n →
            Pt n (TensorProduct.map (P₁ p.1) (P₂ p.2) z) = 0 := by
          intro p hp hne
          set w := TensorProduct.map (P₁ p.1) (P₂ p.2) z
          have hwe := Module.End.mem_eigenspace_iff.mp (hp_eig p hp)
          have hk2 : Ht (Pt n w) = (n : ℚ) • Pt n w := LinearMap.congr_fun (hHtP n) w
          have hcomm := LinearMap.congr_fun (aeval_comm_of_comm (rfl : Ht ∘ₗ Ht = Ht ∘ₗ Ht) qn) w
          rw [← hqn] at hcomm
          simp only [LinearMap.comp_apply] at hcomm
          have hk3 : Ht (Pt n w) = ((p.1 + p.2 : ℤ) : ℚ) • Pt n w := by rw [← hcomm, hwe, map_smul]
          have hdiff : ((n : ℚ) - ((p.1 + p.2 : ℤ) : ℚ)) • Pt n w = 0 := by
            rw [sub_smul, ← hk2, hk3, sub_self]
          exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hne.symm))
        calc
          op (X ⊗ Y) (Borel.diag t) z
              = op (X ⊗ Y) (Borel.diag t) (Pt n z) := by rw [hPt_z]
          _ = Pt n (op (X ⊗ Y) (Borel.diag t) z) := hPt_op
          _ = Pt n (op (X ⊗ Y) (Borel.diag t)
                (∑ p ∈ S₁ ×ˢ S₂, TensorProduct.map (P₁ p.1) (P₂ p.2) z)) := by
              conv_lhs => rw [hz_decomp]
          _ = ∑ p ∈ S₁ ×ˢ S₂, (t : ℚ) ^ (p.1 + p.2) • Pt n (TensorProduct.map (P₁ p.1) (P₂ p.2) z) := by
              simp only [map_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [hp_op p hp, map_smul]
          _ = ∑ p ∈ S₁ ×ˢ S₂, (t : ℚ) ^ n • Pt n (TensorProduct.map (P₁ p.1) (P₂ p.2) z) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              by_cases hpn : p.1 + p.2 = n
              · rw [hpn]
              · rw [hPt_kill_p p hp hpn, smul_zero, smul_zero]
          _ = (t : ℚ) ^ n • Pt n (∑ p ∈ S₁ ×ˢ S₂, TensorProduct.map (P₁ p.1) (P₂ p.2) z) := by
              rw [← Finset.smul_sum, ← map_sum]
          _ = (t : ℚ) ^ n • z := by rw [← hz_decomp, hPt_z]
      · have hz0 : z = 0 := by
          rw [hzsum]
          refine Finset.sum_eq_zero fun k hk => hkill k hk (fun h => hnSt (h ▸ hk))
        rw [hz0, map_zero, smul_zero]

/-- Adjoint mate formulas on `FGModuleCat ℚ`. -/
theorem fgHom_rightAdjointMate {V : FGModuleCat.{0} ℚ} (g : V ⟶ V) :
    fgHom (gᘁ) = (fgHom g).dualMap := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
  let ψ : Module.Dual ℚ V := φ
  let φ' : FGModuleCat.FGModuleCatDual ℚ V := φ
  let toDual : (Vᘁ).carrier → Module.Dual ℚ V := by
    intro x
    exact (x : (FGModuleCat.FGModuleCatDual ℚ V).carrier)
  let fromDual : Module.Dual ℚ V → (Vᘁ).carrier := by
    intro x
    exact (x : (FGModuleCat.FGModuleCatDual ℚ V).carrier)
  let b := Module.Basis.ofVectorSpace ℚ V
  let oneK : (𝟙_ (FGModuleCat.{0} ℚ) : Type) := (1 : ℚ)
  have h_rTensor : ∀ {A B C : FGModuleCat.{0} ℚ} (f : A ⟶ B) (a : A) (c : C),
      fgHom (f ▷ C) (a ⊗ₜ[ℚ] c) = fgHom f a ⊗ₜ[ℚ] c := fun _ _ _ => rfl
  have h_lTensor : ∀ {A B C : FGModuleCat.{0} ℚ} (c : C) (f : A ⟶ B) (a : A),
      fgHom (C ◁ f) (c ⊗ₜ[ℚ] a) = c ⊗ₜ[ℚ] fgHom f a := fun _ _ _ => rfl
  have h_assoc_inv : ∀ {A B C : FGModuleCat.{0} ℚ} (a : A) (b' : B) (c : C),
      fgHom ((α_ A B C).inv) (a ⊗ₜ[ℚ] (b' ⊗ₜ[ℚ] c)) = (a ⊗ₜ[ℚ] b') ⊗ₜ[ℚ] c := fun _ _ _ => rfl
  have h_eval_φ : ∀ x : V, fgHom (ε_ V (Vᘁ)) (φ ⊗ₜ[ℚ] x) = ψ x := by
    intro x
    rw [show ε_ V (Vᘁ) = FGModuleCat.FGModuleCatEvaluation ℚ V from rfl]
    exact FGModuleCat.FGModuleCatEvaluation_apply ℚ V φ' x
  have h_comp6 : fgHom (gᘁ) φ =
      fgHom ((λ_ (Vᘁ)).hom) (fgHom (ε_ V (Vᘁ) ▷ (Vᘁ)) (fgHom ((α_ (Vᘁ) V (Vᘁ)).inv)
        (fgHom ((Vᘁ) ◁ (g ▷ (Vᘁ))) (fgHom ((Vᘁ) ◁ η_ V (Vᘁ)) (fgHom ((ρ_ (Vᘁ)).inv) φ))))) := by
    rw [rightAdjointMate]
    simp only [fgHom_comp, LinearMap.comp_apply]
  have h1 : fgHom (gᘁ) φ = ∑ i : Module.Basis.ofVectorSpaceIndex ℚ V,
      (ψ (fgHom g (b i))) • fromDual (b.coord i) := by
    rw [h_comp6]
    let c (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ↑(V ⊗ Vᘁ) :=
      b i ⊗ₜ[ℚ] fromDual (b.coord i)
    let d (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ↑(Vᘁ ⊗ (V ⊗ Vᘁ)) :=
      φ ⊗ₜ[ℚ] c i
    let e (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ↑(Vᘁ ⊗ (V ⊗ Vᘁ)) :=
      φ ⊗ₜ[ℚ] (fgHom g (b i) ⊗ₜ[ℚ] fromDual (b.coord i) : ↑(V ⊗ Vᘁ))
    let f (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ↑((Vᘁ ⊗ V) ⊗ Vᘁ) :=
      (φ ⊗ₜ[ℚ] fgHom g (b i) : ↑((Vᘁ) ⊗ V)) ⊗ₜ[ℚ] fromDual (b.coord i)
    let k (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ↑(𝟙_ (FGModuleCat.{0} ℚ) ⊗ Vᘁ) :=
      (ψ (fgHom g (b i)) : (𝟙_ (FGModuleCat.{0} ℚ)).carrier) ⊗ₜ[ℚ] fromDual (b.coord i)
    have s1 : fgHom ((ρ_ (Vᘁ)).inv) φ = φ ⊗ₜ[ℚ] oneK := TensorProduct.rid_symm_apply φ
    have hη1 : fgHom (η_ V (Vᘁ)) oneK = ∑ i, c i :=
      FGModuleCat.FGModuleCatCoevaluation_apply_one ℚ V
    have s2 : fgHom ((Vᘁ) ◁ η_ V (Vᘁ)) (φ ⊗ₜ[ℚ] oneK) = ∑ i, d i := by
      rw [h_lTensor, hη1, TensorProduct.tmul_sum]
    have s3 : ∀ i, fgHom ((Vᘁ) ◁ (g ▷ (Vᘁ))) (d i) = e i := by
      intro i
      change fgHom ((Vᘁ) ◁ (g ▷ (Vᘁ))) (φ ⊗ₜ[ℚ] c i) = _
      rw [h_lTensor]
      refine congrArg (fun (y : ↑(V ⊗ Vᘁ)) => (φ ⊗ₜ[ℚ] y : ↑(Vᘁ ⊗ (V ⊗ Vᘁ)))) ?_
      change fgHom (g ▷ (Vᘁ)) (b i ⊗ₜ[ℚ] fromDual (b.coord i)) = _
      exact h_rTensor g (b i) (fromDual (b.coord i))
    have s4 : ∀ i, fgHom ((α_ (Vᘁ) V (Vᘁ)).inv) (e i) = f i := fun i =>
      h_assoc_inv φ (fgHom g (b i)) (fromDual (b.coord i))
    have s5 : ∀ i, fgHom (ε_ V (Vᘁ) ▷ (Vᘁ)) (f i) = k i := by
      intro i
      change fgHom (ε_ V (Vᘁ) ▷ (Vᘁ))
        ((φ ⊗ₜ[ℚ] fgHom g (b i) : ↑((Vᘁ) ⊗ V)) ⊗ₜ[ℚ] fromDual (b.coord i)) = _
      rw [h_rTensor, h_eval_φ (fgHom g (b i))]
    have s6 : ∀ i, fgHom ((λ_ (Vᘁ)).hom) (k i) =
        ψ (fgHom g (b i)) • fromDual (b.coord i) := fun i =>
      TensorProduct.lid_tmul (fromDual (b.coord i)) (ψ (fgHom g (b i)))
    rw [s1, s2]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s3 i, s4 i, s5 i, s6 i]
  have hsum_eval : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex ℚ V))
      (f : Module.Basis.ofVectorSpaceIndex ℚ V → (Vᘁ).carrier) (w : V),
      toDual (∑ i ∈ s, f i) w = ∑ i ∈ s, toDual (f i) w := by
    intro s f w
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change toDual (f a) w + toDual (∑ i ∈ t, f i) w = _
      rw [ih]
  have h1' : toDual (fgHom (gᘁ) φ) v =
      toDual (∑ i : Module.Basis.ofVectorSpaceIndex ℚ V,
        (ψ (fgHom g (b i))) • fromDual (b.coord i)) v :=
    congrArg (fun f => toDual f v) h1
  change toDual (fgHom (gᘁ) φ) v = ((fgHom g).dualMap ψ) v
  rw [h1', hsum_eval]
  simp only [LinearMap.dualMap_apply]
  have hv : v = ∑ i, b.coord i v • b i := (b.sum_repr v).symm
  conv_rhs => rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ψ (fgHom g (b i)) * b.coord i v = ψ (fgHom g (b.coord i v • b i))
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

theorem fgHom_leftAdjointMate {V : FGModuleCat.{0} ℚ} (g : V ⟶ V) :
    fgHom (ᘁg) = (fgHom g).dualMap := by
  have heq : (ᘁg) = (gᘁ) := by
    let gL : Vᘁ ⟶ Vᘁ := ᘁg
    have h_eval_swap : ε_ (ᘁV) V = (β_ V (Vᘁ)).hom ≫ ε_ V (Vᘁ) := rfl
    have hL := leftAdjointMate_comp_evaluation g
    rw [h_eval_swap] at hL
    have hL' : (V ◁ gL ≫ (β_ V (Vᘁ)).hom) ≫ ε_ V (Vᘁ) =
        (g ▷ (Vᘁ) ≫ (β_ V (Vᘁ)).hom) ≫ ε_ V (Vᘁ) := by
      rw [Category.assoc, Category.assoc]
      exact hL
    rw [BraidedCategory.braiding_naturality_right,
        BraidedCategory.braiding_naturality_left,
        Category.assoc, Category.assoc] at hL'
    have hL'' : gL ▷ V ≫ ε_ V (Vᘁ) = (Vᘁ) ◁ g ≫ ε_ V (Vᘁ) :=
      (cancel_epi (β_ V (Vᘁ)).hom).mp hL'
    apply_fun tensorRightHomEquiv _ V (Vᘁ) _ at hL''
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
        tensorRightHomEquiv_whiskerLeft_comp_evaluation] at hL''
    exact (cancel_mono (λ_ (Vᘁ)).inv).mp hL''
  rw [heq]
  exact fgHom_rightAdjointMate g

/-- Canonical dual representation on `FGModuleCatDual ℚ X.V`. -/
def dualLin {X : T} (A : X.V →ₗ[ℚ] X.V) :
    (FGModuleCat.FGModuleCatDual ℚ X.V : Type) →ₗ[ℚ]
      (FGModuleCat.FGModuleCatDual ℚ X.V : Type) :=
  { toFun := fun φ => A.dualMap (φ : Module.Dual ℚ X.V)
    map_add' := fun φ₁ φ₂ => map_add A.dualMap (φ₁ : Module.Dual ℚ X.V) (φ₂ : Module.Dual ℚ X.V)
    map_smul' := fun c φ => map_smul A.dualMap c (φ : Module.Dual ℚ X.V) }

def dualAction {X : T} : T :=
  Action.mk (FGModuleCat.FGModuleCatDual ℚ X.V)
    { toFun := fun b =>
        ({ hom := ModuleCat.ofHom (dualLin (op X b⁻¹)) } :
          FGModuleCat.FGModuleCatDual ℚ X.V ⟶ FGModuleCat.FGModuleCatDual ℚ X.V)
      map_one' := by
        apply fgHom_eq
        apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
        let ψ : Module.Dual ℚ X.V := φ
        change ψ (op X (1 : Borel)⁻¹ v) = ψ v
        simp
      map_mul' := fun a b => by
        apply fgHom_eq
        apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
        let ψ : Module.Dual ℚ X.V := φ
        change ψ (op X (a * b)⁻¹ v) = ψ (op X b⁻¹ (op X a⁻¹ v))
        rw [mul_inv_rev, op_mul, LinearMap.comp_apply] }

theorem P_dual_canonical {X : T} (hX : P X) : P (dualAction (X := X)) := by
  obtain ⟨H, E, F, h⟩ := hX
  let H' : (dualAction (X := X)).V →ₗ[ℚ] (dualAction (X := X)).V := -dualLin H
  let E' : (dualAction (X := X)).V →ₗ[ℚ] (dualAction (X := X)).V := -dualLin E
  let F' : (dualAction (X := X)).V →ₗ[ℚ] (dualAction (X := X)).V := -dualLin F
  let toDual : (dualAction (X := X)).V → Module.Dual ℚ X.V := fun x => x
  have hsum_eval : ∀ (T' : Finset ℤ) (g : ℤ → (dualAction (X := X)).V) (v : X.V),
      toDual (∑ n ∈ T', g n) v = ∑ n ∈ T', toDual (g n) v := by
    intro T' g v
    induction T' using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change toDual (g a) v + toDual (∑ x ∈ s, g x) v = _
      rw [ih]
  refine ⟨H', E', F', ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    let ψ : Module.Dual ℚ X.V := φ
    have h1 := LinearMap.congr_fun h.hHE v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
    have hlhs : toDual ((H' ∘ₗ E' - E' ∘ₗ H') φ) v = ψ (E (H v) - H (E v)) := by
      change -(-(ψ (E (H v)))) - -(-(ψ (H (E v)))) = ψ (E (H v) - H (E v))
      rw [map_sub]; ring
    have hrhs : toDual (((2 : ℚ) • E') φ) v = ψ (-((2 : ℚ) • E v)) := by
      change (2 : ℚ) * (-(ψ (E v))) = ψ (-((2 : ℚ) • E v))
      rw [map_neg, map_smul, smul_eq_mul]; ring
    change toDual ((H' ∘ₗ E' - E' ∘ₗ H') φ) v = toDual (((2 : ℚ) • E') φ) v
    rw [hlhs, hrhs, ← h1, neg_sub]
  · apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    let ψ : Module.Dual ℚ X.V := φ
    have h1 := LinearMap.congr_fun h.hHF v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
    have hlhs : toDual ((H' ∘ₗ F' - F' ∘ₗ H') φ) v = ψ (F (H v) - H (F v)) := by
      change -(-(ψ (F (H v)))) - -(-(ψ (H (F v)))) = ψ (F (H v) - H (F v))
      rw [map_sub]; ring
    have hrhs : toDual (((-2 : ℚ) • F') φ) v = ψ (-((-2 : ℚ) • F v)) := by
      change (-2 : ℚ) * (-(ψ (F v))) = ψ (-((-2 : ℚ) • F v))
      rw [map_neg, map_smul, smul_eq_mul]; ring
    change toDual ((H' ∘ₗ F' - F' ∘ₗ H') φ) v = toDual (((-2 : ℚ) • F') φ) v
    rw [hlhs, hrhs, ← h1, neg_sub]
  · apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
    let ψ : Module.Dual ℚ X.V := φ
    have h1 := LinearMap.congr_fun h.hEF v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1
    have hlhs : toDual ((E' ∘ₗ F' - F' ∘ₗ E') φ) v = ψ (F (E v) - E (F v)) := by
      change -(-(ψ (F (E v)))) - -(-(ψ (E (F v)))) = ψ (F (E v) - E (F v))
      rw [map_sub]; ring
    have hrhs : toDual (H' φ) v = ψ (-H v) := by
      change -(ψ (H v)) = ψ (-H v)
      rw [map_neg]
    change toDual ((E' ∘ₗ F' - F' ∘ₗ E') φ) v = toDual (H' φ) v
    rw [hlhs, hrhs, ← h1, neg_sub]
  · rw [HasIntWeights, eq_top_iff]
    intro φ _
    obtain ⟨S, Pproj, _, hsum, _, hPH⟩ := exists_proj_of_hasIntWeights h.hH
    have hφ : φ = ∑ n ∈ S, dualLin (Pproj n) φ := by
      apply LinearMap.ext; intro v
      let ψ : Module.Dual ℚ X.V := φ
      have hv : v = ∑ n ∈ S, Pproj n v := by
        simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsum v).symm
      change ψ v = toDual (∑ n ∈ S, dualLin (Pproj n) φ) v
      rw [hsum_eval S (fun n => dualLin (Pproj n) φ) v]
      have hterm : ∀ n, toDual (dualLin (Pproj n) φ) v = ψ (Pproj n v) := fun _ => rfl
      simp_rw [hterm]
      rw [← map_sum, ← hv]
    rw [hφ]
    refine Submodule.sum_mem _ fun n _ => ?_
    refine Submodule.mem_iSup_of_mem (-n) (Module.End.mem_eigenspace_iff.mpr ?_)
    apply LinearMap.ext; intro v
    let ψ : Module.Dual ℚ X.V := φ
    change -(ψ (Pproj n (H v))) = ((-n : ℤ) : ℚ) * (ψ (Pproj n v))
    have h1 := LinearMap.congr_fun (hPH n) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
    rw [h1, map_smul, smul_eq_mul]
    push_cast
    ring
  · obtain ⟨N, hEN, hu⟩ := h.hexp
    have hpow : ∀ (k : ℕ) (φ : (dualAction (X := X)).V) (v : X.V),
        toDual ((E' ^ k) φ) v = (-1 : ℚ) ^ k * toDual φ ((E ^ k) v) := by
      intro k
      induction k with
      | zero =>
        intro φ v
        let ψ : Module.Dual ℚ X.V := φ
        change ψ v = 1 * ψ v
        ring
      | succ k ih =>
        intro φ v
        rw [pow_succ', Module.End.mul_apply]
        change -(toDual ((E' ^ k) φ) (E v)) = _
        rw [ih φ (E v), pow_succ (-1 : ℚ) k, pow_succ E k, Module.End.mul_apply]
        ring
    refine ⟨N, ?_, fun u => ?_⟩
    · apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      change toDual ((E' ^ N) φ) v = 0
      rw [hpow, hEN, LinearMap.zero_apply, map_zero, mul_zero]
    · apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      let ψ : Module.Dual ℚ X.V := φ
      change ψ (op X (Borel.unip u)⁻¹ v) = toDual (expNilp N u E' φ) v
      rw [Borel.unip_inv, hu (-u)]
      unfold expNilp
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
      have hsum_eval_nat : ∀ (T' : Finset ℕ) (g : ℕ → (dualAction (X := X)).V) (w : X.V),
          toDual (∑ n ∈ T', g n) w = ∑ n ∈ T', toDual (g n) w := by
        intro T' g w
        induction T' using Finset.induction_on with
        | empty => rfl
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change toDual (g a) w + toDual (∑ n ∈ t, g n) w = _
          rw [ih]
      rw [hsum_eval_nat]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (-u) ^ k / (Nat.factorial k : ℚ) * ψ ((E ^ k) v) =
        (u ^ k / (Nat.factorial k : ℚ)) * toDual ((E' ^ k) φ) v
      rw [hpow, neg_pow u k]
      ring
  · intro t n φ hφ
    have hφ' := Module.End.mem_eigenspace_iff.mp hφ
    obtain ⟨S, Pproj, _, hsum, hHP, _⟩ := exists_proj_of_hasIntWeights h.hH
    apply LinearMap.ext; intro v
    let ψ : Module.Dual ℚ X.V := φ
    change ψ ((op X (Borel.diag t)⁻¹) v) = (t : ℚ) ^ n * ψ v
    rw [Borel.diag_inv]
    have hv : v = ∑ m ∈ S, Pproj m v := by
      simpa only [LinearMap.sum_apply, LinearMap.id_apply] using (LinearMap.congr_fun hsum v).symm
    conv_lhs => rw [hv, map_sum, map_sum]
    conv_rhs => rw [hv, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm_eig : Pproj m v ∈ Module.End.eigenspace H (m : ℚ) := by
      rw [Module.End.mem_eigenspace_iff]
      exact LinearMap.congr_fun (hHP m) v
    rw [h.hdiag t⁻¹ m _ hm_eig, map_smul, smul_eq_mul]
    by_cases hmn : m = -n
    · subst hmn
      simp only [Units.val_inv_eq_inv_val, zpow_neg, inv_zpow, inv_inv]
    · have h1 : ψ (H (Pproj m v)) = (m : ℚ) * ψ (Pproj m v) := by
        rw [Module.End.mem_eigenspace_iff.mp hm_eig, map_smul, smul_eq_mul]
      have h2 : ψ (H (Pproj m v)) = (-n : ℚ) * ψ (Pproj m v) := by
        have hp := LinearMap.congr_fun hφ' (Pproj m v)
        change -(ψ (H (Pproj m v))) = ((n : ℤ) : ℚ) * ψ (Pproj m v) at hp
        linarith
      have hdiff : ((m : ℚ) + (n : ℚ)) * ψ (Pproj m v) = 0 := by linarith
      have hne : (m : ℚ) + (n : ℚ) ≠ 0 := by
        intro hz
        apply hmn
        have : (m : ℚ) = ((-n : ℤ) : ℚ) := by push_cast; linarith
        exact Int.cast_injective this
      have h0 : ψ (Pproj m v) = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
      rw [h0, mul_zero, mul_zero]

/-- `P` is closed under right duals. -/
theorem P_rightDual (X : T) (hX : P X) : P (Xᘁ) := by
  have hiso : dualAction (X := X) ≅ Xᘁ :=
    Action.mkIso (Iso.refl _) fun b => by
      apply fgHom_eq
      have h1 := congrArg fgHom (Action.rightDual_ρ X b)
      have h2 := fgHom_rightAdjointMate (X.ρ b⁻¹ : X.V ⟶ X.V)
      have h12 : fgHom (Xᘁ.ρ b) = (op X b⁻¹).dualMap := by
        apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
        have h1' := LinearMap.congr_fun (LinearMap.congr_fun h1 φ) v
        have h2' := LinearMap.congr_fun (LinearMap.congr_fun h2 φ) v
        exact h1'.trans h2'
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      let toDual : (dualAction (X := X)).V → Module.Dual ℚ X.V := fun x => x
      have h3 := LinearMap.congr_fun (LinearMap.congr_fun h12 φ) v
      change (op X b⁻¹).dualMap (toDual φ) v = toDual (fgHom (Xᘁ.ρ b) φ) v
      exact h3.symm
  exact P.prop_of_iso hiso (P_dual_canonical hX)

/-- `P` is closed under left duals. -/
theorem P_leftDual (X : T) (hX : P X) : P (ᘁX) := by
  have hiso : dualAction (X := X) ≅ ᘁX :=
    Action.mkIso (Iso.refl _) fun b => by
      apply fgHom_eq
      have h1 := congrArg fgHom (Action.leftDual_ρ X b)
      have h2 := fgHom_leftAdjointMate (X.ρ b⁻¹ : X.V ⟶ X.V)
      have h12 : fgHom ((ᘁX).ρ b) = (op X b⁻¹).dualMap := by
        apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
        have h1' := LinearMap.congr_fun (LinearMap.congr_fun h1 φ) v
        have h2' := LinearMap.congr_fun (LinearMap.congr_fun h2 φ) v
        exact h1'.trans h2'
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      let toDual : (dualAction (X := X)).V → Module.Dual ℚ X.V := fun x => x
      have h3 := LinearMap.congr_fun (LinearMap.congr_fun h12 φ) v
      change (op X b⁻¹).dualMap (toDual φ) v = toDual (fgHom ((ᘁX).ρ b) φ) v
      exact h3.symm
  exact P.prop_of_iso hiso (P_dual_canonical hX)

/-- `P` satisfies all axioms of a Tannakian subcategory of `T`. -/
theorem P_isTannakianSubcategory : IsTannakianSubcategory T P :=
  ⟨P_isClosedUnderIsomorphisms, P_containsZero, P_isClosedUnderFiniteProducts,
   P_isClosedUnderKernels, P_isClosedUnderCokernels, P_isMonoidal, P_rightDual, P_leftDual⟩

/-- Standard 2-dimensional representation `V₂ = ℚ²` of `Borel` and `sl₂(ℚ)`. -/
def V2_op (b : Borel) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![((b.t : ℚ) * v 0 + ((b.t : ℚ) * b.u) * v 1), (b.t⁻¹ : ℚ) * v 1]
  map_add' v w := by apply funext; intro i; fin_cases i <;> simp <;> ring
  map_smul' c v := by apply funext; intro i; fin_cases i <;> simp <;> ring

def V2 : T :=
  Action.mk (FGModuleCat.of ℚ (Fin 2 → ℚ))
    { toFun := fun b => FGModuleCat.ofHom (V2_op b)
      map_one' := by
        apply fgHom_eq
        apply LinearMap.ext; intro v
        apply funext; intro i
        change V2_op 1 v i = v i
        fin_cases i <;> simp [V2_op]
      map_mul' := fun a b => by
        apply fgHom_eq
        apply LinearMap.ext; intro v
        apply funext
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · change V2_op (a * b) v 0 = V2_op a (V2_op b v) 0
          simp only [V2_op, LinearMap.coe_mk, AddHom.coe_mk, Borel.mul_t, Borel.mul_u,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hb : (b.t : ℚ) ≠ 0 := b.t.ne_zero
          simp only [Units.val_mul]
          field_simp
          ring
        · change V2_op (a * b) v 1 = V2_op a (V2_op b v) 1
          simp only [V2_op, LinearMap.coe_mk, AddHom.coe_mk, Borel.mul_t,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_inv, Units.val_mul]
          ring }

theorem V2_in_P : P V2 := by
  let H0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 0, -v 1]
      map_add' := fun v w => by
        apply funext; intro i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c v => by apply funext; intro i; fin_cases i <;> simp }
  let E0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun v w => by apply funext; intro i; fin_cases i <;> simp
      map_smul' := fun c v => by apply funext; intro i; fin_cases i <;> simp }
  let F0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v => ![0, v 0]
      map_add' := fun v w => by apply funext; intro i; fin_cases i <;> simp
      map_smul' := fun c v => by apply funext; intro i; fin_cases i <;> simp }
  let H : V2.V →ₗ[ℚ] V2.V := fgHom (FGModuleCat.ofHom H0)
  let E : V2.V →ₗ[ℚ] V2.V := fgHom (FGModuleCat.ofHom E0)
  let F : V2.V →ₗ[ℚ] V2.V := fgHom (FGModuleCat.ofHom F0)
  refine ⟨H, E, F, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨2, ?_, fun u => ?_⟩, fun t n v hv => ?_⟩
  · apply LinearMap.ext; intro v; apply funext; intro i
    change H0 (E0 v) i - E0 (H0 v) i = 2 * E0 v i
    fin_cases i
    · simp [H0, E0]; ring
    · simp [H0, E0]
  · apply LinearMap.ext; intro v; apply funext; intro i
    change H0 (F0 v) i - F0 (H0 v) i = (-2) * F0 v i
    fin_cases i
    · simp [H0, F0]
    · simp [H0, F0]; ring
  · apply LinearMap.ext; intro v; apply funext; intro i
    change E0 (F0 v) i - F0 (E0 v) i = H0 v i
    fin_cases i <;> simp [E0, F0, H0]
  · rw [HasIntWeights, eq_top_iff]
    intro v _
    let v0 : Fin 2 → ℚ := v
    let e1 : V2.V := (![v0 0, 0] : Fin 2 → ℚ)
    let e2 : V2.V := (![0, v0 1] : Fin 2 → ℚ)
    have h1 : e1 ∈ Module.End.eigenspace H ((1 : ℤ) : ℚ) := by
      refine Module.End.mem_eigenspace_iff.mpr ?_
      apply funext; intro i
      change H0 e1 i = (1 : ℚ) * e1 i
      fin_cases i <;> simp [H0, e1]
    have h2 : e2 ∈ Module.End.eigenspace H ((-1 : ℤ) : ℚ) := by
      refine Module.End.mem_eigenspace_iff.mpr ?_
      apply funext; intro i
      change H0 e2 i = (-1 : ℚ) * e2 i
      fin_cases i <;> simp [H0, e2]
    have hv_eq : v = e1 + e2 := by
      apply funext; intro i
      change v0 i = e1 i + e2 i
      fin_cases i <;> simp [e1, e2, v0]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 1 h1) (Submodule.mem_iSup_of_mem (-1) h2)
  · apply LinearMap.ext; intro v; apply funext; intro i
    change E0 (E0 v) i = 0
    fin_cases i <;> simp [E0]
  · have hexp2 : expNilp 2 u E0 = 1 + u • E0 := by
      unfold expNilp
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    apply LinearMap.ext; intro v; apply funext; intro i
    let v0 : Fin 2 → ℚ := v
    change V2_op (Borel.unip u) v0 i = (expNilp 2 u E0 v0) i
    rw [hexp2, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    fin_cases i <;> simp [V2_op, Borel.unip, E0]
  · have hv' := Module.End.mem_eigenspace_iff.mp hv
    let v0 : Fin 2 → ℚ := v
    have hv0 : v0 0 = (n : ℚ) * v0 0 := by
      have h_0 := congrArg (fun (f : V2.V) => (f : Fin 2 → ℚ) 0) hv'
      change v0 0 = (n : ℚ) * v0 0 at h_0
      exact h_0
    have hv1 : -v0 1 = (n : ℚ) * v0 1 := by
      have h_1 := congrArg (fun (f : V2.V) => (f : Fin 2 → ℚ) 1) hv'
      change -v0 1 = (n : ℚ) * v0 1 at h_1
      exact h_1
    apply funext; intro i
    change V2_op (Borel.diag t) v0 i = (t : ℚ) ^ n * v0 i
    fin_cases i
    · change (t : ℚ) * v0 0 + ((t : ℚ) * 0) * v0 1 = (t : ℚ) ^ n * v0 0
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have hv00 : v0 0 = 0 := by
          have hmul : (1 - (n : ℚ)) * v0 0 = 0 := by linarith
          have hne : (1 : ℚ) - (n : ℚ) ≠ 0 := by
            intro hz
            apply hn1
            exact Int.cast_injective (show (n : ℚ) = ((1 : ℤ) : ℚ) by push_cast; linarith)
          exact (mul_eq_zero.mp hmul).resolve_left hne
        rw [hv00]; ring
    · change (t⁻¹ : ℚ) * v0 1 = (t : ℚ) ^ n * v0 1
      by_cases hn1 : n = -1
      · subst hn1; simp
      · have hv10 : v0 1 = 0 := by
          have hmul : (1 + (n : ℚ)) * v0 1 = 0 := by linarith
          have hne : (1 : ℚ) + (n : ℚ) ≠ 0 := by
            intro hz
            apply hn1
            exact Int.cast_injective (show (n : ℚ) = ((-1 : ℤ) : ℚ) by push_cast; linarith)
          exact (mul_eq_zero.mp hmul).resolve_left hne
        rw [hv10]; ring

/-- The 1-dimensional `Borel`-invariant line `L₁ = ℚ e₁ ⊂ V₂`. -/
def L1 : T :=
  Action.mk (FGModuleCat.of ℚ ℚ)
    { toFun := fun b => FGModuleCat.ofHom ((b.t : ℚ) • LinearMap.id)
      map_one' := by
        apply fgHom_eq; apply LinearMap.ext; intro x
        change (1 : ℚ) * (x : ℚ) = (x : ℚ)
        simp
      map_mul' := fun a b => by
        apply fgHom_eq
        apply LinearMap.ext; intro x
        change ((a.t * b.t : ℚˣ) : ℚ) * (x : ℚ) = (a.t : ℚ) * ((b.t : ℚ) * (x : ℚ))
        simp only [Units.val_mul]
        ring }

/-- Inclusion `L₁ ↪ V₂` sending `c ↦ ![c, 0]`. -/
def i_L1_V2 : L1 ⟶ V2 :=
  ⟨FGModuleCat.ofHom
    { toFun := fun c => ![c, 0]
      map_add' := fun c₁ c₂ => by apply funext; intro i; fin_cases i <;> simp
      map_smul' := fun r c => by apply funext; intro i; fin_cases i <;> simp },
   fun b => by
    apply fgHom_eq
    apply LinearMap.ext; intro c
    apply funext; intro i
    fin_cases i
    · let c0 : ℚ := c
      change (b.t : ℚ) * c0 = V2_op b ![c0, 0] 0
      simp [V2_op]
    · let c0 : ℚ := c
      change (0 : ℚ) = V2_op b ![c0, 0] 1
      simp [V2_op]⟩

theorem i_L1_V2_mono : Mono i_L1_V2 where
  right_cancellation {W} g₁ g₂ h := by
    apply Action.Hom.ext
    apply fgHom_eq
    apply LinearMap.ext; intro w
    have hw := congrArg (fun (f : W ⟶ V2) => fgHom f.hom w 0) h
    change fgHom g₁.hom w = fgHom g₂.hom w
    exact hw

theorem L1_not_in_P : ¬ P L1 := by
  rintro ⟨H, E, F, hL⟩
  obtain ⟨N, hEN, hu⟩ := hL.hexp
  let M := max N 2
  have hEM : E ^ M = 0 := pow_eq_zero_of_le hEN (le_max_left _ _)
  have hE0 : E = 0 := by
    have hcomp := expNilp_linear_extract (N := M) (le_max_right N 2) (LinearMap.id : L1.V →ₗ[ℚ] L1.V) fun u => by
      have hop : op L1 (Borel.unip u) = LinearMap.id := by
        apply LinearMap.ext; intro x
        let x0 : ℚ := x
        change ((Borel.unip u).t : ℚ) * x0 = x0
        simp [Borel.unip]
      conv_lhs => rw [← expNilp_congr hEN hEM u, ← hu u, hop]
      conv_rhs => rw [expNilp_zero_op (by omega : 0 < M) u]
    simpa using hcomp
  have hH0 : H = 0 := by
    have := hL.hEF
    rw [hE0, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero] at this
    exact this.symm
  let oneL : L1.V := (1 : ℚ)
  have h1eig : oneL ∈ Module.End.eigenspace H ((0 : ℤ) : ℚ) := by
    refine Module.End.mem_eigenspace_iff.mpr ?_
    rw [hH0]
    simp
  have h2 := hL.hdiag twoUnit 0 oneL h1eig
  have hlhs : op L1 (Borel.diag twoUnit) oneL = (2 : ℚ) := by
    change (twoUnit : ℚ) * (1 : ℚ) = 2
    norm_num [twoUnit]
  have hrhs : (twoUnit : ℚ) ^ (0 : ℤ) • oneL = (1 : ℚ) := by
    change (1 : ℚ) * (1 : ℚ) = 1
    norm_num
  have heq : (2 : ℚ) = 1 := hlhs.symm.trans (h2.trans hrhs)
  norm_num at heq

theorem disproof_impl : ¬ (type_of% @OMA.S_mo_498029.main) := by
  intro hall
  have h := hall ℚ T T_isNeutralTannakian P P_isTannakianSubcategory
  have hL1 : P L1 := h i_L1_V2 (𝟙 L1) i_L1_V2_mono inferInstance V2_in_P
  exact L1_not_in_P hL1

end

end OMA.P_mo_498029

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498029.main) :=
  OMA.P_mo_498029.disproof_impl
