import OMAReductions.R_Green55_green_55_R1
import Mathlib

-- Reduction Green55.green_55.R1.H2.R1 of Ben Green's Open Problem 55 (Step H2)
-- Credit: @Oceanswave

/-!
# Four-Stage Spectral & Scalarization Reduction of `Green55.green_55.R1.H2`

Reduces `OMA.R_Green55_green_55_R1.H2` (the countable-threshold diagonal box-norm⁴ inverse core
on `𝔽_p^n × 𝔽_p^n`) into the four structural stages of the proof:

1. `H1`: **Diagonal Bundle Coordinates & Nondegeneracy** — builds a bounded-rank unitary cocycle
   `σ`, covariant section `u`, dual coordinates `l` correlating with `f`, step approximants
   `(l', S)`, and the fourth-power nondegeneracy inequality for covariant sections.
2. `H2`: **Equivariant Hermitian Separation & Step Approximation** — constructs an equivariant
   Hermitian matrix field `A` whose eigenvalue gaps are separated outside a small bad set,
   together with an `L²`-close Hermitian step approximant `A'`.
3. `H3`: **Eigenbasis Scalarization** — uses the separated equivariant field `A` to factor the
   bundle trivialization `Φ` as `Q * diag(φ) * W` on a large shift-invariant set `E`, yielding
   step-approximable scalar coefficients and shift derivatives for every eigenmode.
4. `H4`: **Scalar Approximation by Structured Test Functions** — approximates each robustly
   nondegenerate scalar eigenmode in `L²` by a bounded-cost linear combination of bilinear-phase
   test functions `a(x) b(y) d(x - y) e_p(xᵀ M y)`.
-/

namespace OMA.R_Green55_green_55_R1_H2_R1

open scoped BigOperators Classical Matrix ComplexOrder
open Complex

/-- Stage 1: Diagonal bundle coordinates, step approximants, and fourth-power nondegeneracy. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (ζ : ℝ), 0 < ζ → ζ ≤ 1 / 2 →
  ∃ L : ℕ, 2 ≤ L ∧ ∀ (n : ℕ) (f : 𝔽 p n × 𝔽 p n → ℂ), (∀ z, ‖f z‖ ≤ 1) →
  (1 / (p ^ n : ℝ)) * ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ δ →
  let F := 𝔽 p n; let P := F × F; let r := max 2 ⌈8 / δ⌉₊
  let V := Fin r → ℂ; let Mr := Matrix (Fin r) (Fin r) ℂ; let U := Matrix.unitaryGroup (Fin r) ℂ
  let T (h : F) (z : P) := (z.1 + h, z.2 + h)
  let vs (v : V) := ∑ i, ‖v i‖ ^ 2; let ms (A : Mr) := ∑ i, ∑ j, ‖A i j‖ ^ 2
  let av (g : P → ℝ) := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, g z
  let St (K : ℕ) {α : Type} (g : P → α) := ∃ (a b : F → Fin K) (v : Fin K → Fin K → α), ∀ z, g z = v (a z.1) (b z.2)
  ∃ (lam : ℝ) (act : F → ℕ) (u l l' : P → V) (σ S : F → P → Mr),
  δ / 8 ≤ lam ∧ lam ≤ δ / 4 ∧ (∀ z, vs (u z) ≤ 1) ∧ (∀ z, vs (l z) ≤ lam⁻¹ ^ 2) ∧
  3 * δ / 4 ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * (l z ⬝ᵥ u z)).re ∧
  (∀ h z, σ h z ∈ U) ∧ (∀ h z, u (T h z) = (σ h z).mulVec (u z)) ∧
  (∀ h k z, σ (h + k) z = σ h (T k z) * σ k z) ∧ (∀ z, σ 0 z = 1) ∧
  (∀ z i, act (z.1 - z.2) ≤ i.1 → l z i = 0) ∧
  (∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) → σ h z i j = if i = j then 1 else 0) ∧
  (∀ z, vs (l' z) ≤ lam⁻¹ ^ 2) ∧ St L l' ∧ av (fun z => vs (l z - l' z)) ≤ ζ ^ 2 ∧
  (∀ h z, S h z ∈ U) ∧ (∀ h, St L (S h)) ∧
  (p ^ n : ℝ)⁻¹ * ∑ h, av (fun z => ms (σ h z - S h z)) ≤ ζ ^ 2 ∧
  (∀ W : P → V, (∀ z, vs (W z) ≤ 1) → (∀ z i, act (z.1 - z.2) ≤ i.1 → W z i = 0) →
    (∀ h z, W (T h z) = (σ h z).mulVec (W z)) →
    (lam ^ 3 * av (fun z => vs (W z))) ^ 4 ≤ (1 / (p ^ n : ℝ)) * ∑ h,
      Green55.boxNorm4 (multiplicativeDerivative (h, h) (fun z => (lam : ℂ) * (l z ⬝ᵥ W z))))

/-- Stage 2: Equivariant Hermitian field with separated eigenvalues and step approximation. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (η : ℝ), 0 < η → η < 1 →
  ∃ (ζs γ : ℝ), 0 < ζs ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ (L : ℕ), 2 ≤ L → ∀ (a₀ : ℝ), 0 < a₀ → a₀ ≤ 1 →
  ∃ LA : ℕ, 2 ≤ LA ∧ ∀ (n : ℕ) (ζ : ℝ), 0 < ζ → ζ ≤ ζs → 16 * ζ ≤ a₀ →
  let F := 𝔽 p n; let P := F × F; let V := Fin r → ℂ
  let Mr := Matrix (Fin r) (Fin r) ℂ; let U := Matrix.unitaryGroup (Fin r) ℂ
  let T (h : F) (z : P) := (z.1 + h, z.2 + h)
  let vs (v : V) := ∑ i, ‖v i‖ ^ 2; let ms (A : Mr) := ∑ i, ∑ j, ‖A i j‖ ^ 2
  let av (g : P → ℝ) := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, g z
  let St (K : ℕ) {α : Type} (g : P → α) := ∃ (a b : F → Fin K) (v : Fin K → Fin K → α), ∀ z, g z = v (a z.1) (b z.2)
  ∀ (lam : ℝ) (act : F → ℕ) (l l' : P → V) (σ S : F → P → Mr),
  δ / 8 ≤ lam → lam ≤ δ / 4 → (∀ z, vs (l z) ≤ lam⁻¹ ^ 2) → (∀ z i, act (z.1 - z.2) ≤ i.1 → l z i = 0) →
  (∀ h z, σ h z ∈ U) → (∀ h k z, σ (h + k) z = σ h (T k z) * σ k z) →
  (∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) → σ h z i j = if i = j then 1 else 0) →
  (∀ z, vs (l' z) ≤ lam⁻¹ ^ 2) → St L l' → av (fun z => vs (l z - l' z)) ≤ ζ ^ 2 →
  (∀ h z, S h z ∈ U) → (∀ h, St L (S h)) →
  (p ^ n : ℝ)⁻¹ * ∑ h, av (fun z => ms (σ h z - S h z)) ≤ ζ ^ 2 →
  (∀ W : P → V, (∀ z, vs (W z) ≤ 1) → (∀ z i, act (z.1 - z.2) ≤ i.1 → W z i = 0) →
    (∀ h z, W (T h z) = (σ h z).mulVec (W z)) →
    (lam ^ 3 * av (fun z => vs (W z))) ^ 4 ≤ (1 / (p ^ n : ℝ)) * ∑ h,
      Green55.boxNorm4 (multiplicativeDerivative (h, h) (fun z => (lam : ℂ) * (l z ⬝ᵥ W z)))) →
  ∃ (A A' : P → Mr) (hA : ∀ z, (A z).IsHermitian),
  (∀ z, ms (A z) ≤ 1) ∧ (∀ h z, A (T h z) = σ h z * A z * (σ h z)ᴴ) ∧
  av (fun z => if ∃ i j, i ≠ j ∧ |(hA z).eigenvalues i - (hA z).eigenvalues j| ≤ γ then 1 else 0) < η ∧
  (∀ z, (A' z).IsHermitian) ∧ (∀ z, ms (A' z) ≤ 1) ∧ St LA A' ∧ av (fun z => ms (A z - A' z)) ≤ a₀ ^ 2

/-- Stage 3: Eigenbasis scalarization of the bundle trivialization on a shift-invariant good set. -/
def H3 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (e : ℝ), 0 < e → e ≤ 1 / 2 →
  ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (η : ℝ), 0 < η → η < 1 →
  ∀ (L LA : ℕ), 2 ≤ L → 2 ≤ LA → ∀ (ζ : ℝ), 0 ≤ ζ → ζ ≤ e / 100 → 16 * ζ ≤ a₀ →
  let F := 𝔽 p n; let P := F × F; let V := Fin r → ℂ
  let Mr := Matrix (Fin r) (Fin r) ℂ; let U := Matrix.unitaryGroup (Fin r) ℂ
  let T (h : F) (z : P) := (z.1 + h, z.2 + h)
  let vs (v : V) := ∑ i, ‖v i‖ ^ 2; let ms (A : Mr) := ∑ i, ∑ j, ‖A i j‖ ^ 2
  let av (g : P → ℝ) := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, g z
  let St (K : ℕ) {α : Type} (g : P → α) := ∃ (a b : F → Fin K) (v : Fin K → Fin K → α), ∀ z, g z = v (a z.1) (b z.2)
  ∀ (σ S : F → P → Mr) (R R' : P → V) (A A' : P → Mr) (hA : ∀ z, (A z).IsHermitian),
  (∀ h z, σ h z ∈ U) → (∀ h k z, σ (h + k) z = σ h (T k z) * σ k z) → (∀ z, σ 0 z = 1) →
  (∀ z, vs (R z) ≤ 1) → (∀ z, vs (R' z) ≤ 1) → St L R' → av (fun z => vs (R z - R' z)) ≤ ζ ^ 2 →
  (∀ h z, S h z ∈ U) → (∀ h, St L (S h)) → (p ^ n : ℝ)⁻¹ * ∑ h, av (fun z => ms (σ h z - S h z)) ≤ ζ ^ 2 →
  (∀ z, ms (A z) ≤ 1) → (∀ h z, A (T h z) = σ h z * A z * (σ h z)ᴴ) →
  av (fun z => if ∃ i j, i ≠ j ∧ |(hA z).eigenvalues i - (hA z).eigenvalues j| ≤ γ then 1 else 0) < η →
  (∀ z, (A' z).IsHermitian) → (∀ z, ms (A' z) ≤ 1) → St LA A' → av (fun z => ms (A z - A' z)) ≤ a₀ ^ 2 →
  ∃ (E : P → Prop) (Q : P → Mr) (φ : Fin r → P → ℂ) (W : F → Mr),
  (∀ h z, E (T h z) ↔ E z) ∧ av (fun z => if ¬E z then 1 else 0) < η ∧
  (∀ z, Q z ∈ U) ∧ (∀ j z, ‖φ j z‖ = 1) ∧ (∀ d, W d ∈ U) ∧
  (∀ z, E z → σ z.2 (z.1 - z.2, 0) = Q z * Matrix.diagonal (fun j => φ j z) * W (z.1 - z.2)) ∧
  (∀ j : Fin r,
    (∃ c' : P → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧ St (L * LA) c' ∧
      av (fun z => ‖(if E z then R z ⬝ᵥ (fun k => Q z k j) else 0) - c' z‖ ^ 2) ≤ e ^ 2) ∧
    (∃ ρ' : F → P → ℂ, (∀ h z, ‖ρ' h z‖ ≤ 1) ∧ (∀ h, St (L * LA * LA) (ρ' h)) ∧
      (p ^ n : ℝ)⁻¹ * ∑ h, av (fun z => ‖φ j z * star (φ j (T h z)) - ρ' h z‖ ^ 2) ≤ e ^ 2))

/-- Stage 4: Scalar `L²` approximation by bounded-cost sums of bilinear-phase test functions. -/
def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (s : ℝ), 0 < s → s < 1 → ∀ (α₀ : ℝ), 0 < α₀ → α₀ ≤ 1 →
  ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ s / 4 ∧ ∀ (K : ℕ), 2 ≤ K →
  ∃ J : ℝ, 0 < J ∧ ∀ (n : ℕ),
  let F := 𝔽 p n; let P := F × F; let av (g : P → ℝ) := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, g z
  let T (h : F) (z : P) := (z.1 + h, z.2 + h)
  let St (g : P → ℂ) := ∃ (a b : F → Fin K) (v : Fin K → Fin K → ℂ), ∀ z, g z = v (a z.1) (b z.2)
  ∀ (φ c : P → ℂ) (ω : F → ℝ) (m : F → ℂ),
  (∀ z, ‖φ z‖ = 1) → (∀ d, 0 ≤ ω d ∧ ω d ≤ 1) → (∀ z, ‖c z‖ ≤ ω (z.1 - z.2)) → (∀ d, ‖m d‖ ≤ 1) →
  (∀ E : Set F, s ^ 2 / 4 ≤ (p ^ n : ℝ)⁻¹ * ∑ d, (ω d * ‖if d ∈ E then m d else 0‖) ^ 2 →
    α₀ ≤ (1 / (p ^ n : ℝ)) * ∑ h, Green55.boxNorm4
      (multiplicativeDerivative (h, h) (fun z => c z * (if z.1 - z.2 ∈ E then m (z.1 - z.2) else 0) * φ z))) →
  (∃ c' : P → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧ St c' ∧ av (fun z => ‖c z - c' z‖ ^ 2) ≤ e ^ 2) →
  (∃ g : F → P → ℂ, (∀ h z, ‖g h z‖ ≤ 1) ∧ (∀ h, St (g h)) ∧
    (p ^ n : ℝ)⁻¹ * ∑ h, av (fun z => ‖φ z * star (φ (T h z)) - g h z‖ ^ 2) ≤ e ^ 2) →
  ∃ (q : ℕ) (coeff : Fin q → ℂ) (a b d : Fin q → F → ℂ) (M : Fin q → Fin n → Fin n → ZMod p),
  (∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1) ∧ ∑ i, ‖coeff i‖ ≤ J ∧
  av (fun z => ‖c z * m (z.1 - z.2) * φ z - ∑ i, coeff i * (a i z.1 * b i z.2 * d i (z.1 - z.2) *
    ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2) ≤ s ^ 2

section Helpers

private lemma card_F {p n : ℕ} [Fact p.Prime] :
    (Fintype.card (𝔽 p n) : ℝ) = (p ^ n : ℝ) := by
  simp [𝔽, ZMod.card]

private lemma card_F_prod {p n : ℕ} [Fact p.Prime] :
    (Fintype.card (𝔽 p n × 𝔽 p n) : ℝ) = (p ^ n : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_F, sq]

private lemma card_F_pos {p n : ℕ} [Fact p.Prime] :
    (0 : ℝ) < (p ^ n : ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  positivity

private lemma avg_diag_only {p n : ℕ} [Fact p.Prime] (g : 𝔽 p n → ℝ) :
    ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z : 𝔽 p n × 𝔽 p n, g (z.1 - z.2) =
      (p ^ n : ℝ)⁻¹ * ∑ d : 𝔽 p n, g d := by
  let e : 𝔽 p n × 𝔽 p n ≃ 𝔽 p n × 𝔽 p n :=
    { toFun := fun q => (q.1 + q.2, q.2)
      invFun := fun z => (z.1 - z.2, z.2)
      left_inv := fun q => by ext <;> simp
      right_inv := fun z => by ext <;> simp }
  have hsum : ∑ z : 𝔽 p n × 𝔽 p n, g (z.1 - z.2) = ∑ q : 𝔽 p n × 𝔽 p n, g q.1 := by
    rw [← Equiv.sum_comp e (fun z : 𝔽 p n × 𝔽 p n => g (z.1 - z.2))]
    refine Finset.sum_congr rfl fun q _ => by simp [e]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_F]
  rw [← Finset.mul_sum]
  have hpos : (0 : ℝ) < (p ^ n : ℝ) := card_F_pos
  field_simp [hpos.ne']

private lemma step_mono {F : Type} {α : Type} {K₁ K₂ : ℕ} (hK1 : 0 < K₁) (hK : K₁ ≤ K₂) {g : F × F → α}
    (hg : ∃ (a b : F → Fin K₁) (v : Fin K₁ → Fin K₁ → α), ∀ z, g z = v (a z.1) (b z.2)) :
    ∃ (a b : F → Fin K₂) (v : Fin K₂ → Fin K₂ → α), ∀ z, g z = v (a z.1) (b z.2) := by
  rcases hg with ⟨a, b, v, hv⟩
  let zero1 : Fin K₁ := ⟨0, hK1⟩
  refine ⟨fun x => Fin.castLE hK (a x), fun y => Fin.castLE hK (b y),
    fun i j => v (if hi : i.1 < K₁ then ⟨i.1, hi⟩ else zero1)
                 (if hj : j.1 < K₁ then ⟨j.1, hj⟩ else zero1), ?_⟩
  intro z
  rw [hv z]
  simp [(a z.1).isLt, (b z.2).isLt]

private lemma vecSq_eq_dot {r : ℕ} (v : Fin r → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖v i‖ ^ 2 = (starRingEnd ℂ (v i) * v i).re
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma vecSq_unitary_mulVec {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ) :
    ∑ i, ‖(U.mulVec v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [vecSq_eq_dot, vecSq_eq_dot]
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdot : star (U.mulVec v) ⬝ᵥ (U.mulVec v) = star v ⬝ᵥ v := by
    calc star (U.mulVec v) ⬝ᵥ (U.mulVec v)
        = (star v ᵥ* Uᴴ) ⬝ᵥ (U.mulVec v) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Uᴴ.mulVec (U.mulVec v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ ((Uᴴ * U).mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hU1, Matrix.one_mulVec]
  rw [hdot]

private lemma vecSq_unitary_col {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (j : Fin r) :
    ∑ k, ‖U k j‖ ^ 2 = 1 := by
  rw [vecSq_eq_dot]
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h := congr_fun (congr_fun hU1 j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  change (∑ k : Fin r, star (U k j) * U k j).re = 1
  rw [h, Complex.one_re]

private lemma norm_dotProduct_le_sqrt {r : ℕ} (u v : Fin r → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have h1 : ‖u ⬝ᵥ v‖ ≤ ∑ i : Fin r, ‖u i‖ * ‖v i‖ := by
    unfold dotProduct
    exact (norm_sum_le _ _).trans (by simp_rw [norm_mul]; exact le_rfl)
  have h2 : ∑ i : Fin r, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun i => ‖u i‖) (fun i => ‖v i‖)
    have hnn1 : 0 ≤ ∑ i : Fin r, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin r, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

private lemma l1_le_sqrt_l2 {p n : ℕ} [Fact p.Prime] (g : 𝔽 p n × 𝔽 p n → ℂ) :
    ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g z‖ ≤
      Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g z‖ ^ 2) := by
  have hN : (0 : ℝ) < (p ^ n : ℝ) ^ 2 := sq_pos_of_pos card_F_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (𝔽 p n × 𝔽 p n)))
    (f := fun z => ‖g z‖)
  rw [Finset.card_univ, card_F_prod] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, sq ((p ^ n : ℝ) ^ 2)]
  have hmul : (((p ^ n : ℝ) ^ 2) * ((p ^ n : ℝ) ^ 2))⁻¹ * (∑ z, ‖g z‖) ^ 2 ≤
      (((p ^ n : ℝ) ^ 2) * ((p ^ n : ℝ) ^ 2))⁻¹ * (((p ^ n : ℝ) ^ 2) * ∑ z, ‖g z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsimp : (((p ^ n : ℝ) ^ 2) * ((p ^ n : ℝ) ^ 2))⁻¹ *
      (((p ^ n : ℝ) ^ 2) * ∑ z, ‖g z‖ ^ 2) =
      ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g z‖ ^ 2 := by
    field_simp [hN.ne']
  exact hmul.trans_eq hsimp

private lemma l2_add_le {p n : ℕ} [Fact p.Prime] (g₁ g₂ : 𝔽 p n × 𝔽 p n → ℂ) :
    Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z + g₂ z‖ ^ 2) ≤
      Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z‖ ^ 2) +
      Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₂ z‖ ^ 2) := by
  have hN : (0 : ℝ) < (p ^ n : ℝ) ^ 2 := sq_pos_of_pos card_F_pos
  set A := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z‖ ^ 2
  set B := ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₂ z‖ ^ 2
  have hA : 0 ≤ A := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have htri : ∑ z, ‖g₁ z + g₂ z‖ ^ 2 ≤
      (∑ z, ‖g₁ z‖ ^ 2) + 2 * (∑ z, ‖g₁ z‖ * ‖g₂ z‖) + ∑ z, ‖g₂ z‖ ^ 2 := by
    calc ∑ z, ‖g₁ z + g₂ z‖ ^ 2
        ≤ ∑ z, (‖g₁ z‖ + ‖g₂ z‖) ^ 2 :=
          Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (∑ z, ‖g₁ z‖ ^ 2) + 2 * (∑ z, ‖g₁ z‖ * ‖g₂ z‖) + ∑ z, ‖g₂ z‖ ^ 2 := by
          simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hcs : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z‖ * ‖g₂ z‖ ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (𝔽 p n × 𝔽 p n))
      (fun z => ‖g₁ z‖) (fun z => ‖g₂ z‖)
    have h1 : (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z‖ * ‖g₂ z‖) ^ 2 =
        (((p ^ n : ℝ) ^ 2)⁻¹) ^ 2 * (∑ z, ‖g₁ z‖ * ‖g₂ z‖) ^ 2 := by ring
    rw [h1]
    have h2 : A * B = (((p ^ n : ℝ) ^ 2)⁻¹) ^ 2 * ((∑ z, ‖g₁ z‖ ^ 2) * ∑ z, ‖g₂ z‖ ^ 2) := by
      dsimp only [A, B]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hN.le)
  have hexp : ((p ^ n : ℝ) ^ 2)⁻¹ *
      ((∑ z, ‖g₁ z‖ ^ 2) + 2 * (∑ z, ‖g₁ z‖ * ‖g₂ z‖) + ∑ z, ‖g₂ z‖ ^ 2) =
      A + 2 * (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖g₁ z‖ * ‖g₂ z‖) + B := by
    dsimp only [A, B]; ring
  linarith

private lemma test_approx_sum {p n k : ℕ} [Fact p.Prime]
    {Gfn : Fin k → 𝔽 p n × 𝔽 p n → ℂ} {s J : ℝ} (hs : 0 ≤ s) (_hJ : 0 ≤ J)
    (h : ∀ j : Fin k,
      ∃ (q : ℕ) (coeff : Fin q → ℂ) (a b d : Fin q → 𝔽 p n → ℂ) (M : Fin q → Fin n → Fin n → ZMod p),
        (∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1) ∧ ∑ i, ‖coeff i‖ ≤ J ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Gfn j z - ∑ i, coeff i * (a i z.1 * b i z.2 * d i (z.1 - z.2) *
          ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2 ≤ s ^ 2) :
    ∃ (q : ℕ) (coeff : Fin q → ℂ) (a b d : Fin q → 𝔽 p n → ℂ) (M : Fin q → Fin n → Fin n → ZMod p),
      (∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1) ∧ ∑ i, ‖coeff i‖ ≤ (k : ℝ) * J ∧
      Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(∑ j : Fin k, Gfn j z) -
        ∑ i, coeff i * (a i z.1 * b i z.2 * d i (z.1 - z.2) *
          ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2) ≤ (k : ℝ) * s := by
  induction k with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨q₀, c₀, a₀, b₀, d₀, M₀, hbd₀, hcost₀, herr₀⟩ := h 0
    obtain ⟨q₁, c₁, a₁, b₁, d₁, M₁, hbd₁, hcost₁, herr₁⟩ :=
      ih (Gfn := fun j => Gfn j.succ) (fun j => h j.succ)
    let e : Fin q₀ ⊕ Fin q₁ ≃ Fin (q₀ + q₁) := finSumFinEquiv
    refine ⟨q₀ + q₁,
      fun i => Sum.elim c₀ c₁ (e.symm i),
      fun i => Sum.elim a₀ a₁ (e.symm i),
      fun i => Sum.elim b₀ b₁ (e.symm i),
      fun i => Sum.elim d₀ d₁ (e.symm i),
      fun i => Sum.elim M₀ M₁ (e.symm i), ?_, ?_, ?_⟩
    · intro i x
      dsimp only
      cases h' : e.symm i with
      | inl j => exact hbd₀ j x
      | inr j => exact hbd₁ j x
    · have hsum : ∑ i : Fin (q₀ + q₁), ‖Sum.elim c₀ c₁ (e.symm i)‖ =
          (∑ i : Fin q₀, ‖c₀ i‖) + ∑ i : Fin q₁, ‖c₁ i‖ := by
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp
      rw [hsum, Nat.cast_succ]; linarith
    · have hsplit : ∀ z : 𝔽 p n × 𝔽 p n,
          (∑ j : Fin (m + 1), Gfn j z) -
            ∑ i : Fin (q₀ + q₁), Sum.elim c₀ c₁ (e.symm i) *
              (Sum.elim a₀ a₁ (e.symm i) z.1 * Sum.elim b₀ b₁ (e.symm i) z.2 *
                Sum.elim d₀ d₁ (e.symm i) (z.1 - z.2) *
                ZMod.stdAddChar (∑ u, ∑ v, z.1 u * Sum.elim M₀ M₁ (e.symm i) u v * z.2 v)) =
          (Gfn 0 z - ∑ i : Fin q₀, c₀ i * (a₀ i z.1 * b₀ i z.2 * d₀ i (z.1 - z.2) *
            ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M₀ i u v * z.2 v))) +
          ((∑ j : Fin m, Gfn j.succ z) -
            ∑ i : Fin q₁, c₁ i * (a₁ i z.1 * b₁ i z.2 * d₁ i (z.1 - z.2) *
              ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M₁ i u v * z.2 v))) := fun z => by
        rw [Fin.sum_univ_succ, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        ring
      simp_rw [hsplit]
      have h0_sqrt : Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z,
          ‖Gfn 0 z - ∑ i : Fin q₀, c₀ i * (a₀ i z.1 * b₀ i z.2 * d₀ i (z.1 - z.2) *
            ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M₀ i u v * z.2 v))‖ ^ 2) ≤ s := by
        exact (Real.sqrt_le_sqrt herr₀).trans (by rw [Real.sqrt_sq hs])
      have htri := l2_add_le
        (fun z => Gfn 0 z - ∑ i : Fin q₀, c₀ i * (a₀ i z.1 * b₀ i z.2 * d₀ i (z.1 - z.2) *
          ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M₀ i u v * z.2 v)))
        (fun z => (∑ j : Fin m, Gfn j.succ z) -
          ∑ i : Fin q₁, c₁ i * (a₁ i z.1 * b₁ i z.2 * d₁ i (z.1 - z.2) *
            ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M₁ i u v * z.2 v)))
      rw [Nat.cast_succ]
      linarith

private lemma sigma_comm_proj {F : Type} [AddCommGroup F] {r : ℕ}
    {act : F → ℕ} {σ : F → F × F → Matrix (Fin r) (Fin r) ℂ}
    (hσ_act : ∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) →
      σ h z i j = if i = j then 1 else 0)
    (h : F) (z : F × F) :
    let P := Matrix.diagonal (fun k : Fin r => if k.1 < act (z.1 - z.2) then (1 : ℂ) else 0)
    σ h z * P = P * σ h z := by
  intro P; ext i j
  simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.1 < act (z.1 - z.2) <;> by_cases hj : j.1 < act (z.1 - z.2)
  · simp [hi, hj]
  · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
    have h0 := hσ_act h z i j (Or.inr (not_lt.mp hj))
    rw [if_neg hij] at h0; simp [hi, hj, h0]
  · have hij : i ≠ j := fun h' => hi (h' ▸ hj)
    have h0 := hσ_act h z i j (Or.inl (not_lt.mp hi))
    rw [if_neg hij] at h0; simp [hi, hj, h0]
  · simp [hi, hj]

private lemma eigen_col_cov_and_actNorm {F : Type} [AddCommGroup F] {r : ℕ}
    {act : F → ℕ} {σ : F → F × F → Matrix (Fin r) (Fin r) ℂ}
    (hσ_u : ∀ h z, σ h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_coc : ∀ h k z, σ (h + k) z = σ h (z.1 + k, z.2 + k) * σ k z)
    (hσ_act : ∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) →
      σ h z i j = if i = j then 1 else 0)
    {E : F × F → Prop} (hE_inv : ∀ h z, E (z.1 + h, z.2 + h) ↔ E z)
    {Q : F × F → Matrix (Fin r) (Fin r) ℂ}
    {φ : Fin r → F × F → ℂ} (hφ_norm : ∀ j z, ‖φ j z‖ = 1)
    {W : F → Matrix (Fin r) (Fin r) ℂ} (hW_u : ∀ d, W d ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hΦ_fac : ∀ z, E z →
      σ z.2 (z.1 - z.2, 0) = Q z * Matrix.diagonal (fun j => φ j z) * W (z.1 - z.2)) :
    (∀ (j : Fin r) (h : F) (z : F × F), E z →
      φ j (z.1 + h, z.2 + h) • (fun k => Q (z.1 + h, z.2 + h) k j) =
        (σ h z).mulVec (φ j z • (fun k => Q z k j))) ∧
    (∀ (j : Fin r) (z : F × F), E z →
      ∑ k : Fin r, ‖(if k.1 < act (z.1 - z.2) then Q z k j else 0)‖ ^ 2 =
        ∑ k : Fin r, ‖(if k.1 < act (z.1 - z.2) then Q (z.1 - z.2, 0) k j else 0)‖ ^ 2) := by
  have hΦ_cov : ∀ (h : F) (z : F × F),
      σ (z.2 + h) ((z.1 + h) - (z.2 + h), 0) = σ h z * σ z.2 (z.1 - z.2, 0) := by
    intro h z
    have h1 : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
    have h2 : ((z.1 - z.2) + z.2, (0 : F) + z.2) = z := by ext <;> simp
    rw [h1, add_comm z.2 h, hσ_coc h z.2 (z.1 - z.2, 0), h2]
  have hcol_cov : ∀ (j : Fin r) (h : F) (z : F × F), E z →
      φ j (z.1 + h, z.2 + h) • (fun k => Q (z.1 + h, z.2 + h) k j) =
        (σ h z).mulVec (φ j z • (fun k => Q z k j)) := by
    intro j h z hEz
    have hEz' : E (z.1 + h, z.2 + h) := (hE_inv h z).mpr hEz
    have h1 := hΦ_cov h z
    have hsub : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
    rw [hΦ_fac (z.1 + h, z.2 + h) hEz', hΦ_fac z hEz, hsub] at h1
    have hW1 : W (z.1 - z.2) * (W (z.1 - z.2))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (hW_u (z.1 - z.2))
    have hmat : Q (z.1 + h, z.2 + h) * Matrix.diagonal (fun k => φ k (z.1 + h, z.2 + h)) =
        σ h z * (Q z * Matrix.diagonal (fun k => φ k z)) := by
      have hmul := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M * (W (z.1 - z.2))ᴴ) h1
      simp only [Matrix.mul_assoc, hW1, Matrix.mul_one] at hmul
      simpa only [Matrix.mul_assoc] using hmul
    have hvec := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M.mulVec (Pi.single j 1)) hmat
    have hdiag_vec : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (d : Fin r → ℂ),
        (M * Matrix.diagonal d).mulVec (Pi.single j 1) = d j • (fun k => M k j) := fun M d => by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdiag_vec, ← Matrix.mulVec_mulVec, hdiag_vec] at hvec
    exact hvec
  refine ⟨hcol_cov, ?_⟩
  intro j z hEz
  let d := z.1 - z.2
  let P : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal (fun k : Fin r => if k.1 < act d then (1 : ℂ) else 0)
  have hT : (d + z.2, (0 : F) + z.2) = z := by ext <;> simp [d]
  have hEd0 : E (d, 0) := (hE_inv z.2 (d, 0)).mp (by rwa [hT])
  have hcov := hcol_cov j z.2 (d, 0) hEd0
  rw [hT] at hcov
  have hcomm := sigma_comm_proj hσ_act z.2 (d, 0)
  simp only [sub_zero] at hcomm
  have hproj : P.mulVec (φ j z • (fun k => Q z k j)) =
      (σ z.2 (d, 0)).mulVec (P.mulVec (φ j (d, 0) • (fun k => Q (d, 0) k j))) := by
    rw [hcov, Matrix.mulVec_mulVec, ← hcomm, Matrix.mulVec_mulVec]
  have hsq_smul : ∀ (a : ℂ) (v : Fin r → ℂ), ‖a‖ = 1 →
      ∑ k : Fin r, ‖(a • v) k‖ ^ 2 = ∑ k : Fin r, ‖v k‖ ^ 2 := fun a v ha => by
    refine Finset.sum_congr rfl fun k _ => by simp [ha]
  have hP_eval : ∀ (v : Fin r → ℂ),
      ∑ k : Fin r, ‖(P.mulVec v) k‖ ^ 2 = ∑ k : Fin r, ‖if k.1 < act d then v k else 0‖ ^ 2 := fun v => by
    refine Finset.sum_congr rfl fun k _ => by
      simp only [P, Matrix.mulVec_diagonal]
      split_ifs <;> simp
  calc ∑ k : Fin r, ‖(if k.1 < act d then Q z k j else 0)‖ ^ 2
      = ∑ k : Fin r, ‖(P.mulVec (fun k => Q z k j)) k‖ ^ 2 := (hP_eval _).symm
    _ = ∑ k : Fin r, ‖(P.mulVec (φ j z • (fun k => Q z k j))) k‖ ^ 2 := by
        rw [Matrix.mulVec_smul, hsq_smul _ _ (hφ_norm j z)]
    _ = ∑ k : Fin r, ‖((σ z.2 (d, 0)).mulVec (P.mulVec (φ j (d, 0) • (fun k => Q (d, 0) k j)))) k‖ ^ 2 := by
        rw [hproj]
    _ = ∑ k : Fin r, ‖(P.mulVec (φ j (d, 0) • (fun k => Q (d, 0) k j))) k‖ ^ 2 :=
        vecSq_unitary_mulVec (hσ_u z.2 (d, 0)) _
    _ = ∑ k : Fin r, ‖(P.mulVec (fun k => Q (d, 0) k j)) k‖ ^ 2 := by
        rw [Matrix.mulVec_smul, hsq_smul _ _ (hφ_norm j (d, 0))]
    _ = ∑ k : Fin r, ‖(if k.1 < act d then Q (d, 0) k j else 0)‖ ^ 2 := hP_eval _

private lemma recover_test_corr {p n r : ℕ} [Fact p.Prime]
    {f : 𝔽 p n × 𝔽 p n → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ lam_lo s η J : ℝ} (hδ : 0 < δ) (hlam_lo : 0 < lam_lo) (hJ : 0 < J)
    (hr_pos : (0 : ℝ) < (r : ℝ)) (hs_def : s = lam_lo * δ / (100 * (r : ℝ)))
    (hη_le_rs : η ≤ (r : ℝ) * s)
    {lam : ℝ} (hlam_ge : lam_lo ≤ lam)
    {Ru : 𝔽 p n × 𝔽 p n → ℂ} (hRu_bd : ∀ z, ‖Ru z‖ ≤ 1)
    (hcorr_R : lam * (3 * δ / 4) ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * Ru z).re)
    {E : 𝔽 p n × 𝔽 p n → Prop}
    (hE_mass : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, (if ¬E z then (1 : ℝ) else 0) < η)
    {q : ℕ} {coeff : Fin q → ℂ} {a b d : Fin q → 𝔽 p n → ℂ} {M : Fin q → Fin n → Fin n → ZMod p}
    (hbd : ∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1)
    (hcost : ∑ i, ‖coeff i‖ ≤ (r : ℝ) * J)
    (hl2 : Real.sqrt (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(if E z then Ru z else 0) -
      ∑ i, coeff i * (a i z.1 * b i z.2 * d i (z.1 - z.2) *
        ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2) ≤ (r : ℝ) * s) :
    ∃ (a' b' g' : 𝔽 p n → ℂ) (M' : Fin n → Fin n → ZMod p),
      (∀ x, ‖a' x‖ ≤ 1) ∧ (∀ x, ‖b' x‖ ≤ 1) ∧ (∀ x, ‖g' x‖ ≤ 1) ∧
      ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
        f (x, y) * star (a' x * b' y * g' (x - y) *
          ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M' i j * y j))‖ ≥
        lam_lo * δ / (2 * (r : ℝ) * J) := by
  have hN : (0 : ℝ) < (p ^ n : ℝ) ^ 2 := sq_pos_of_pos card_F_pos
  let c : ℝ := lam_lo * δ / (2 * (r : ℝ) * J)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let test : Fin q → 𝔽 p n × 𝔽 p n → ℂ := fun i z =>
    a i z.1 * b i z.2 * d i (z.1 - z.2) *
      ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v)
  let S : 𝔽 p n × 𝔽 p n → ℂ := fun z => ∑ i : Fin q, coeff i * test i z
  have hl1_err : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - S z‖ < lam * δ / 4 := by
    have htri : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - S z‖ ≤
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - (if E z then Ru z else 0)‖ +
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(if E z then Ru z else 0) - S z‖ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (inv_nonneg.mpr hN.le)
      have hsp : Ru z - S z = (Ru z - if E z then Ru z else 0) + ((if E z then Ru z else 0) - S z) := by ring
      rw [hsp]; exact norm_add_le _ _
    have hpart1 : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - (if E z then Ru z else 0)‖ < η := by
      calc ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - (if E z then Ru z else 0)‖
          ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, (if ¬E z then (1 : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (inv_nonneg.mpr hN.le)
            by_cases hEz : E z
            · simp [hEz]
            · rw [if_neg hEz, if_pos hEz, sub_zero]; exact hRu_bd z
        _ < η := hE_mass
    have hpart2 : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(if E z then Ru z else 0) - S z‖ ≤ (r : ℝ) * s :=
      (l1_le_sqrt_l2 (fun z => (if E z then Ru z else 0) - S z)).trans hl2
    have h2rs : 2 * ((r : ℝ) * s) = lam_lo * δ / 50 := by
      rw [hs_def]; field_simp [hr_pos.ne']; ring
    have hlam_d : lam_lo * δ ≤ lam * δ := mul_le_mul_of_nonneg_right hlam_ge hδ.le
    have hpos_ld : 0 < lam_lo * δ := mul_pos hlam_lo hδ
    linarith
  have hcorr_diff : |((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * Ru z).re -
      ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * S z).re| ≤
      ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖Ru z - S z‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN), ← Complex.sub_re, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN.le)
    calc |(∑ z, (star (f z) * Ru z - star (f z) * S z)).re|
        ≤ ‖∑ z, (star (f z) * Ru z - star (f z) * S z)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ z, ‖star (f z) * Ru z - star (f z) * S z‖ := norm_sum_le _ _
      _ ≤ ∑ z, ‖Ru z - S z‖ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← mul_sub, norm_mul, norm_star]
          exact mul_le_of_le_one_left (norm_nonneg _) (hf z)
  have hcorr_S : lam_lo * δ / 2 ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * S z‖ := by
    have hre : lam_lo * δ / 2 ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * S z).re := by
      have h1 := (abs_le.mp hcorr_diff).2
      have h2 : lam_lo * δ / 2 ≤ lam * δ / 2 := by nlinarith
      linarith
    exact hre.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr hN.le))
  have hsum_bd : ((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * S z‖ ≤
      ∑ i : Fin q, ‖coeff i‖ * (((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖) := by
    have hexp : ∑ z, star (f z) * S z = ∑ i : Fin q, coeff i * ∑ z, star (f z) * test i z := by
      dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring
    rw [hexp]
    calc ((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin q, coeff i * ∑ z, star (f z) * test i z‖
        ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ i : Fin q, ‖coeff i * ∑ z, star (f z) * test i z‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
      _ = ∑ i : Fin q, ‖coeff i‖ * (((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [norm_mul]; ring
  have hex_i : ∃ i : Fin q, c ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin q, ‖coeff i‖ * (((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖) <
        lam_lo * δ / 2 := by
      by_cases hzero : ∀ i : Fin q, coeff i = 0
      · have h0 : ∑ i : Fin q, ‖coeff i‖ * (((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hzero i]
        rw [h0]; positivity
      · push Not at hzero
        obtain ⟨i₀, hi₀⟩ := hzero
        have hstrict : ∑ i : Fin q, ‖coeff i‖ * (((p ^ n : ℝ) ^ 2)⁻¹ * ‖∑ z, star (f z) * test i z‖) <
            ∑ i : Fin q, ‖coeff i‖ * c :=
          Finset.sum_lt_sum
            (fun i _ => mul_le_mul_of_nonneg_left (hall i).le (norm_nonneg _))
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hall i₀) (norm_pos_iff.mpr hi₀)⟩
        rw [← Finset.sum_mul] at hstrict
        have hrc : (r : ℝ) * J * c = lam_lo * δ / 2 := by
          dsimp only [c]; field_simp [hr_pos.ne', hJ.ne']
        have hle : (∑ i : Fin q, ‖coeff i‖) * c ≤ lam_lo * δ / 2 := by
          rw [← hrc]; exact mul_le_mul_of_nonneg_right hcost hc_pos.le
        linarith
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  refine ⟨a i₀, b i₀, d i₀, M i₀, fun x => (hbd i₀ x).1, fun x => (hbd i₀ x).2.1,
    fun x => (hbd i₀ x).2.2, ?_⟩
  have hnorm_conj : ‖∑ z : 𝔽 p n × 𝔽 p n, f z * star (test i₀ z)‖ =
      ‖∑ z : 𝔽 p n × 𝔽 p n, star (f z) * test i₀ z‖ := by
    rw [← norm_star, star_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp [star_mul']
  have hpow : (p ^ (2 * n) : ℝ) = (p ^ n : ℝ) ^ 2 := by
    rw [two_mul, pow_add, sq]
  have hprod : ∑ x : 𝔽 p n, ∑ y : 𝔽 p n, f (x, y) * star (a i₀ x * b i₀ y * d i₀ (x - y) *
      ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i₀ i j * y j)) =
      ∑ z : 𝔽 p n × 𝔽 p n, f z * star (test i₀ z) :=
    (Fintype.sum_prod_type (fun z : 𝔽 p n × 𝔽 p n => f z * star (test i₀ z))).symm
  rw [ge_iff_le, hprod, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hpow, one_div, hnorm_conj]
  exact hi₀

private lemma green55_step {p n r L LA Kstar : ℕ} [Fact p.Prime]
    (hL0 : 0 < L) (hLA0 : 0 < LA) (hK1 : L * LA ≤ Kstar) (hK2 : L * LA * LA ≤ Kstar)
    {δ lam_lo s η e ζ J : ℝ}
    (hδ : 0 < δ) (hlam_lo : 0 < lam_lo) (_hlam_lo_def : lam_lo = δ / 8)
    (hs : 0 < s) (hs_def : s = lam_lo * δ / (100 * (r : ℝ)))
    (hη_le_rs : η ≤ (r : ℝ) * s) (hJ : 0 < J) (hr_pos : (0 : ℝ) < (r : ℝ))
    {f : 𝔽 p n × 𝔽 p n → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} {act : 𝔽 p n → ℕ} {u l l' : 𝔽 p n × 𝔽 p n → Fin r → ℂ}
    {σ : 𝔽 p n → 𝔽 p n × 𝔽 p n → Matrix (Fin r) (Fin r) ℂ}
    (hlam_ge : lam_lo ≤ lam) (hlam_hi : lam ≤ 1)
    (hu_bd : ∀ z, ∑ i, ‖u z i‖ ^ 2 ≤ 1)
    (hl_bd : ∀ z, ∑ i, ‖l z i‖ ^ 2 ≤ lam⁻¹ ^ 2)
    (hcorr : 3 * δ / 4 ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * (l z ⬝ᵥ u z)).re)
    (hσ_u : ∀ h z, σ h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hu_cov : ∀ h z, u (z.1 + h, z.2 + h) = (σ h z).mulVec (u z))
    (hσ_coc : ∀ h k z, σ (h + k) z = σ h (z.1 + k, z.2 + k) * σ k z)
    (hl_act : ∀ z i, act (z.1 - z.2) ≤ i.1 → l z i = 0)
    (hσ_act : ∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) →
      σ h z i j = if i = j then 1 else 0)
    (hl'_bd : ∀ z, ∑ i, ‖l' z i‖ ^ 2 ≤ lam⁻¹ ^ 2)
    (hl'_st : ∃ (a b : 𝔽 p n → Fin L) (v : Fin L → Fin L → Fin r → ℂ), ∀ z, l' z = v (a z.1) (b z.2))
    (hl'_err : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖(l z - l' z) i‖ ^ 2 ≤ ζ ^ 2)
    (hnondeg : ∀ W : 𝔽 p n × 𝔽 p n → Fin r → ℂ, (∀ z, ∑ i, ‖W z i‖ ^ 2 ≤ 1) →
      (∀ z i, act (z.1 - z.2) ≤ i.1 → W z i = 0) →
      (∀ h z, W (z.1 + h, z.2 + h) = (σ h z).mulVec (W z)) →
      (lam ^ 3 * (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖W z i‖ ^ 2)) ^ 4 ≤
        (1 / (p ^ n : ℝ)) * ∑ h,
          Green55.boxNorm4 (multiplicativeDerivative (h, h) (fun z => (lam : ℂ) * (l z ⬝ᵥ W z))))
    (h3_use : ∀ (R R' : 𝔽 p n × 𝔽 p n → Fin r → ℂ),
      (∀ z, ∑ i, ‖R z i‖ ^ 2 ≤ 1) → (∀ z, ∑ i, ‖R' z i‖ ^ 2 ≤ 1) →
      (∃ (a b : 𝔽 p n → Fin L) (v : Fin L → Fin L → Fin r → ℂ), ∀ z, R' z = v (a z.1) (b z.2)) →
      ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖(R z - R' z) i‖ ^ 2 ≤ ζ ^ 2 →
      ∃ (E : 𝔽 p n × 𝔽 p n → Prop) (Q : 𝔽 p n × 𝔽 p n → Matrix (Fin r) (Fin r) ℂ)
        (φ : Fin r → 𝔽 p n × 𝔽 p n → ℂ) (W : 𝔽 p n → Matrix (Fin r) (Fin r) ℂ),
        (∀ h z, E (z.1 + h, z.2 + h) ↔ E z) ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, (if ¬E z then (1 : ℝ) else 0) < η ∧
        (∀ z, Q z ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧ (∀ j z, ‖φ j z‖ = 1) ∧
        (∀ d, W d ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
        (∀ z, E z → σ z.2 (z.1 - z.2, 0) = Q z * Matrix.diagonal (fun j => φ j z) * W (z.1 - z.2)) ∧
        (∀ j : Fin r,
          (∃ c' : 𝔽 p n × 𝔽 p n → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧
            (∃ (a b : 𝔽 p n → Fin (L * LA)) (v : Fin (L * LA) → Fin (L * LA) → ℂ),
              ∀ z, c' z = v (a z.1) (b z.2)) ∧
            ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(if E z then R z ⬝ᵥ (fun k => Q z k j) else 0) - c' z‖ ^ 2 ≤ e ^ 2) ∧
          (∃ ρ' : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ, (∀ h z, ‖ρ' h z‖ ≤ 1) ∧
            (∀ h, ∃ (a b : 𝔽 p n → Fin (L * LA * LA)) (v : Fin (L * LA * LA) → Fin (L * LA * LA) → ℂ),
              ∀ z, ρ' h z = v (a z.1) (b z.2)) ∧
            (p ^ n : ℝ)⁻¹ * ∑ h, ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z,
              ‖φ j z * star (φ j (z.1 + h, z.2 + h)) - ρ' h z‖ ^ 2 ≤ e ^ 2)))
    (h4_use : ∀ (φ c : 𝔽 p n × 𝔽 p n → ℂ) (ω : 𝔽 p n → ℝ) (m : 𝔽 p n → ℂ),
      (∀ z, ‖φ z‖ = 1) → (∀ d, 0 ≤ ω d ∧ ω d ≤ 1) → (∀ z, ‖c z‖ ≤ ω (z.1 - z.2)) → (∀ d, ‖m d‖ ≤ 1) →
      (∀ E : Set (𝔽 p n), s ^ 2 / 4 ≤ (p ^ n : ℝ)⁻¹ * ∑ d, (ω d * ‖if d ∈ E then m d else 0‖) ^ 2 →
        (lam_lo ^ 3 * s ^ 2 / 4) ^ 4 ≤ (1 / (p ^ n : ℝ)) * ∑ h, Green55.boxNorm4
          (multiplicativeDerivative (h, h) (fun z => c z * (if z.1 - z.2 ∈ E then m (z.1 - z.2) else 0) * φ z))) →
      (∃ c' : 𝔽 p n × 𝔽 p n → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧
        (∃ (a b : 𝔽 p n → Fin Kstar) (v : Fin Kstar → Fin Kstar → ℂ), ∀ z, c' z = v (a z.1) (b z.2)) ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖c z - c' z‖ ^ 2 ≤ e ^ 2) →
      (∃ g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ, (∀ h z, ‖g h z‖ ≤ 1) ∧
        (∀ h, ∃ (a b : 𝔽 p n → Fin Kstar) (v : Fin Kstar → Fin Kstar → ℂ), ∀ z, g h z = v (a z.1) (b z.2)) ∧
        (p ^ n : ℝ)⁻¹ * ∑ h, ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z,
          ‖φ z * star (φ (z.1 + h, z.2 + h)) - g h z‖ ^ 2 ≤ e ^ 2) →
      ∃ (q : ℕ) (coeff : Fin q → ℂ) (a b d : Fin q → 𝔽 p n → ℂ) (M : Fin q → Fin n → Fin n → ZMod p),
        (∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1) ∧ ∑ i, ‖coeff i‖ ≤ J ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖c z * m (z.1 - z.2) * φ z - ∑ i, coeff i *
          (a i z.1 * b i z.2 * d i (z.1 - z.2) *
            ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2 ≤ s ^ 2) :
    ∃ (a' b' g' : 𝔽 p n → ℂ) (M' : Fin n → Fin n → ZMod p),
      (∀ x, ‖a' x‖ ≤ 1) ∧ (∀ x, ‖b' x‖ ≤ 1) ∧ (∀ x, ‖g' x‖ ≤ 1) ∧
      ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
        f (x, y) * star (a' x * b' y * g' (x - y) *
          ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M' i j * y j))‖ ≥
        lam_lo * δ / (2 * (r : ℝ) * J) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_lo hlam_ge
  let R : 𝔽 p n × 𝔽 p n → Fin r → ℂ := fun z => Complex.ofReal lam • l z
  let R' : 𝔽 p n × 𝔽 p n → Fin r → ℂ := fun z => Complex.ofReal lam • l' z
  have hR_bd : ∀ z, ∑ i, ‖R z i‖ ^ 2 ≤ 1 := fun z => by
    have hpull : ∑ i, ‖R z i‖ ^ 2 = lam ^ 2 * ∑ i, ‖l z i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [R]; rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le, mul_pow]
    rw [hpull]
    calc lam ^ 2 * ∑ i, ‖l z i‖ ^ 2 ≤ lam ^ 2 * lam⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (hl_bd z) (sq_nonneg _)
      _ = 1 := by field_simp [hlam_pos.ne']
  have hR'_bd : ∀ z, ∑ i, ‖R' z i‖ ^ 2 ≤ 1 := fun z => by
    have hpull : ∑ i, ‖R' z i‖ ^ 2 = lam ^ 2 * ∑ i, ‖l' z i‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [R']; rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le, mul_pow]
    rw [hpull]
    calc lam ^ 2 * ∑ i, ‖l' z i‖ ^ 2 ≤ lam ^ 2 * lam⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (hl'_bd z) (sq_nonneg _)
      _ = 1 := by field_simp [hlam_pos.ne']
  have hR'_st : ∃ (a b : 𝔽 p n → Fin L) (v : Fin L → Fin L → Fin r → ℂ), ∀ z, R' z = v (a z.1) (b z.2) := by
    rcases hl'_st with ⟨a, b, v, hv⟩
    exact ⟨a, b, fun i j => Complex.ofReal lam • v i j, fun z => by dsimp only [R']; rw [hv z]⟩
  have hR'_err : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖(R z - R' z) i‖ ^ 2 ≤ ζ ^ 2 := by
    have hle : ∑ z, ∑ i, ‖(R z - R' z) i‖ ^ 2 ≤ ∑ z, ∑ i, ‖(l z - l' z) i‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ => ?_
      have hsub : (R z - R' z) i = Complex.ofReal lam * (l z - l' z) i := by
        dsimp only [R, R']; simp [mul_sub]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hl'_err
  obtain ⟨E, Q, φ, W, hE_inv, hE_mass, hQ_u, hφ_norm, hW_u, hΦ_fac, hscal⟩ :=
    h3_use R R' hR_bd hR'_bd hR'_st hR'_err
  obtain ⟨hcol_cov, hact_norm⟩ :=
    eigen_col_cov_and_actNorm hσ_u hσ_coc hσ_act hE_inv hφ_norm hW_u hΦ_fac
  let c_fn : Fin r → 𝔽 p n × 𝔽 p n → ℂ := fun j z => if E z then R z ⬝ᵥ (fun k => Q z k j) else 0
  let m_fn : Fin r → 𝔽 p n → ℂ := fun j d => (W d).mulVec (u (d, 0)) j
  let ω_fn : Fin r → 𝔽 p n → ℝ := fun j d =>
    if E (d, 0) then Real.sqrt (∑ k : Fin r, ‖if k.1 < act d then Q (d, 0) k j else 0‖ ^ 2) else 0
  have hω_le1 : ∀ j d, 0 ≤ ω_fn j d ∧ ω_fn j d ≤ 1 := fun j d => by
    dsimp only [ω_fn]; split_ifs
    · refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
      calc ∑ k : Fin r, ‖if k.1 < act d then Q (d, 0) k j else 0‖ ^ 2
          ≤ ∑ k : Fin r, ‖Q (d, 0) k j‖ ^ 2 := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
        _ = 1 := vecSq_unitary_col (hQ_u (d, 0)) j
    · exact ⟨le_rfl, zero_le_one⟩
  have hm_le1 : ∀ j d, ‖m_fn j d‖ ≤ 1 := fun j d => by
    dsimp only [m_fn]
    have h1 : ‖(W d).mulVec (u (d, 0)) j‖ ^ 2 ≤ ∑ i, ‖(W d).mulVec (u (d, 0)) i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖(W d).mulVec (u (d, 0)) i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ i, ‖(W d).mulVec (u (d, 0)) i‖ ^ 2 ≤ 1 := by
      rw [vecSq_unitary_mulVec (hW_u d)]; exact hu_bd (d, 0)
    have hsq : ‖(W d).mulVec (u (d, 0)) j‖ ^ 2 ≤ 1 := h1.trans h2
    nlinarith [norm_nonneg ((W d).mulVec (u (d, 0)) j)]
  have happrox_each : ∀ j : Fin r,
      ∃ (q : ℕ) (coeff : Fin q → ℂ) (a b d : Fin q → 𝔽 p n → ℂ) (M : Fin q → Fin n → Fin n → ZMod p),
        (∀ i x, ‖a i x‖ ≤ 1 ∧ ‖b i x‖ ≤ 1 ∧ ‖d i x‖ ≤ 1) ∧ ∑ i, ‖coeff i‖ ≤ J ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖c_fn j z * m_fn j (z.1 - z.2) * φ j z -
          ∑ i, coeff i * (a i z.1 * b i z.2 * d i (z.1 - z.2) *
            ZMod.stdAddChar (∑ u, ∑ v, z.1 u * M i u v * z.2 v))‖ ^ 2 ≤ s ^ 2 := by
    intro j
    obtain ⟨⟨c', hc'_bd, hc'_st, hc'_err⟩, ⟨ρ', hρ'_bd, hρ'_st, hρ'_err⟩⟩ := hscal j
    refine h4_use (φ j) (c_fn j) (ω_fn j) (m_fn j) (hφ_norm j) (hω_le1 j) ?_ (hm_le1 j) ?_
      ⟨c', hc'_bd, step_mono (Nat.mul_pos hL0 hLA0) hK1 hc'_st, hc'_err⟩
      ⟨ρ', hρ'_bd, fun h => step_mono (Nat.mul_pos (Nat.mul_pos hL0 hLA0) hLA0) hK2 (hρ'_st h), hρ'_err⟩
    · intro z; dsimp only [c_fn]; split_ifs with hEz
      · have hT : ((z.1 - z.2) + z.2, (0 : 𝔽 p n) + z.2) = z := by ext <;> simp
        have hEd0 : E (z.1 - z.2, 0) := (hE_inv z.2 (z.1 - z.2, 0)).mp (by rwa [hT])
        have hdot_eq : R z ⬝ᵥ (fun k => Q z k j) =
            R z ⬝ᵥ (fun k => if k.1 < act (z.1 - z.2) then Q z k j else 0) := by
          unfold dotProduct; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          split_ifs with hk'
          · rfl
          · have hR0 : R z k = 0 := by dsimp only [R]; simp [hl_act z k (not_lt.mp hk')]
            rw [hR0, zero_mul, zero_mul]
        dsimp only [ω_fn]; rw [if_pos hEd0, hdot_eq, ← hact_norm j z hEz]
        exact (norm_dotProduct_le_sqrt _ _).trans
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hR_bd z)))
      · rw [norm_zero]; exact (hω_le1 j (z.1 - z.2)).1
    · intro S_diag hmass
      let m' : 𝔽 p n → ℂ := fun d => if d ∈ S_diag then m_fn j d else 0
      let Pmat : 𝔽 p n → Matrix (Fin r) (Fin r) ℂ := fun d =>
        Matrix.diagonal (fun k : Fin r => if k.1 < act d then (1 : ℂ) else 0)
      let Fsec : 𝔽 p n × 𝔽 p n → Fin r → ℂ := fun z =>
        if E z then (m' (z.1 - z.2) * φ j z) • (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j) else 0
      have hF_bd : ∀ z, ∑ k, ‖Fsec z k‖ ^ 2 ≤ 1 := fun z => by
        dsimp only [Fsec]; split_ifs with hEz
        · have hm'_le : ‖m' (z.1 - z.2)‖ ≤ 1 := by
            dsimp only [m']; split_ifs; exact hm_le1 j _; simp
          have hpull : ∑ k, ‖((m' (z.1 - z.2) * φ j z) •
              (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j)) k‖ ^ 2 =
              ‖m' (z.1 - z.2)‖ ^ 2 * ∑ k, ‖if k.1 < act (z.1 - z.2) then Q z k j else 0‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, Pmat, Matrix.mulVec_diagonal,
              norm_mul, hφ_norm j z, mul_one, mul_pow]
            split_ifs <;> simp
          rw [hpull]
          have hq : ∑ k, ‖if k.1 < act (z.1 - z.2) then Q z k j else 0‖ ^ 2 ≤ 1 := by
            calc ∑ k, ‖if k.1 < act (z.1 - z.2) then Q z k j else 0‖ ^ 2
                ≤ ∑ k, ‖Q z k j‖ ^ 2 := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
              _ = 1 := vecSq_unitary_col (hQ_u z) j
          have hm2 : ‖m' (z.1 - z.2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (m' (z.1 - z.2))]
          have hnn : 0 ≤ ∑ k, ‖if k.1 < act (z.1 - z.2) then Q z k j else 0‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        · simp
      have hF_act : ∀ z k, act (z.1 - z.2) ≤ k.1 → Fsec z k = 0 := fun z k hk => by
        dsimp only [Fsec]; split_ifs with hEz
        · simp [Pmat, Matrix.mulVec_diagonal, not_lt.mpr hk]
        · rfl
      have hF_cov : ∀ h z, Fsec (z.1 + h, z.2 + h) = (σ h z).mulVec (Fsec z) := fun h z => by
        dsimp only [Fsec]
        by_cases hEz : E z
        · have hEz' : E (z.1 + h, z.2 + h) := (hE_inv h z).mpr hEz
          have hsub : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
          rw [if_pos hEz', if_pos hEz, hsub]
          have hcov := hcol_cov j h z hEz
          have hcomm := sigma_comm_proj hσ_act h z
          calc (m' (z.1 - z.2) * φ j (z.1 + h, z.2 + h)) •
                  (Pmat (z.1 - z.2)).mulVec (fun k => Q (z.1 + h, z.2 + h) k j)
              = m' (z.1 - z.2) • (Pmat (z.1 - z.2)).mulVec
                  (φ j (z.1 + h, z.2 + h) • (fun k => Q (z.1 + h, z.2 + h) k j)) := by
                rw [Matrix.mulVec_smul, smul_smul]
            _ = m' (z.1 - z.2) • (Pmat (z.1 - z.2)).mulVec
                  ((σ h z).mulVec (φ j z • (fun k => Q z k j))) := by rw [hcov]
            _ = (σ h z).mulVec ((m' (z.1 - z.2) * φ j z) •
                  (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j)) := by
                rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec,
                    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
        · have hEz' : ¬E (z.1 + h, z.2 + h) := fun h' => hEz ((hE_inv h z).mp h')
          rw [if_neg hEz', if_neg hEz, Matrix.mulVec_zero]
      have hF_eval : (fun z => (lam : ℂ) * (l z ⬝ᵥ Fsec z)) =
          (fun z => c_fn j z * m' (z.1 - z.2) * φ j z) := by
        ext z; dsimp only [Fsec, c_fn]; by_cases hEz : E z
        · rw [if_pos hEz, if_pos hEz]
          have hdot1 : (lam : ℂ) * (l z ⬝ᵥ (m' (z.1 - z.2) * φ j z) •
              (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j)) =
              (R z ⬝ᵥ (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j)) *
                (m' (z.1 - z.2) * φ j z) := by
            dsimp only [R]; rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
          have hdot2 : R z ⬝ᵥ (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j) =
              R z ⬝ᵥ (fun k => Q z k j) := by
            unfold dotProduct; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pmat, Matrix.mulVec_diagonal]; split_ifs with hk'
            · rw [one_mul]
            · have hR0 : R z k = 0 := by dsimp only [R]; simp [hl_act z k (not_lt.mp hk')]
              rw [hR0, zero_mul, zero_mul]
          rw [hdot1, hdot2]; ring
        · rw [if_neg hEz, if_neg hEz, dotProduct_zero, mul_zero, zero_mul, zero_mul]
      have hF_sq : ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ k, ‖Fsec z k‖ ^ 2 =
          (p ^ n : ℝ)⁻¹ * ∑ d, (ω_fn j d * ‖m' d‖) ^ 2 := by
        rw [← avg_diag_only (fun d => (ω_fn j d * ‖m' d‖) ^ 2)]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [Fsec]
        have hT : ((z.1 - z.2) + z.2, (0 : 𝔽 p n) + z.2) = z := by ext <;> simp
        by_cases hEz : E z
        · have hEd0 : E (z.1 - z.2, 0) := (hE_inv z.2 (z.1 - z.2, 0)).mp (by rwa [hT])
          have hpull : ∑ k, ‖((m' (z.1 - z.2) * φ j z) •
              (Pmat (z.1 - z.2)).mulVec (fun k => Q z k j)) k‖ ^ 2 =
              ‖m' (z.1 - z.2)‖ ^ 2 * ∑ k, ‖if k.1 < act (z.1 - z.2) then Q z k j else 0‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, Pmat, Matrix.mulVec_diagonal,
              norm_mul, hφ_norm j z, mul_one, mul_pow]
            split_ifs <;> simp
          rw [if_pos hEz, hpull, hact_norm j z hEz]
          dsimp only [ω_fn]; rw [if_pos hEd0, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
        · have hEd0 : ¬E (z.1 - z.2, 0) := fun h => hEz (hT ▸ (hE_inv z.2 (z.1 - z.2, 0)).mpr h)
          rw [if_neg hEz]; dsimp only [ω_fn]; rw [if_neg hEd0]; simp
      have hnd := hnondeg Fsec hF_bd hF_act hF_cov
      rw [hF_eval, hF_sq] at hnd
      have hbase_le : lam_lo ^ 3 * s ^ 2 / 4 ≤ lam ^ 3 * ((p ^ n : ℝ)⁻¹ * ∑ d, (ω_fn j d * ‖m' d‖) ^ 2) := by
        have hlam3 : lam_lo ^ 3 ≤ lam ^ 3 := pow_le_pow_left₀ hlam_lo.le hlam_ge 3
        calc lam_lo ^ 3 * s ^ 2 / 4 = lam_lo ^ 3 * (s ^ 2 / 4) := by ring
          _ ≤ lam ^ 3 * ((p ^ n : ℝ)⁻¹ * ∑ d, (ω_fn j d * ‖m' d‖) ^ 2) :=
              mul_le_mul hlam3 hmass (div_nonneg (sq_nonneg s) (by norm_num))
                (pow_nonneg hlam_pos.le 3)
      have hbase_nn : 0 ≤ lam_lo ^ 3 * s ^ 2 / 4 :=
        div_nonneg (mul_nonneg (pow_nonneg hlam_lo.le 3) (sq_nonneg s)) (by norm_num)
      exact (pow_le_pow_left₀ hbase_nn hbase_le 4).trans hnd
  obtain ⟨q, coeff, a, b, d, M, hbd, hcost, hl2⟩ := test_approx_sum hs.le hJ.le happrox_each
  have hsum_eq : ∀ z, (∑ j : Fin r, c_fn j z * m_fn j (z.1 - z.2) * φ j z) =
      if E z then R z ⬝ᵥ u z else 0 := fun z => by
    by_cases hEz : E z
    · rw [if_pos hEz]
      have hu_Phi : u z = (σ z.2 (z.1 - z.2, 0)).mulVec (u (z.1 - z.2, 0)) := by
        have hT : ((z.1 - z.2) + z.2, (0 : 𝔽 p n) + z.2) = z := by ext <;> simp
        conv_lhs => rw [← hT]
        exact hu_cov z.2 (z.1 - z.2, 0)
      have hu_exp : u z = ∑ j : Fin r, (m_fn j (z.1 - z.2) * φ j z) • (fun k => Q z k j) := by
        rw [hu_Phi, hΦ_fac z hEz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, m_fn]
        change ∑ j : Fin r, Q z k j *
            ((Matrix.diagonal fun j => φ j z).mulVec ((W (z.1 - z.2)).mulVec (u (z.1 - z.2, 0)))) j = _
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_diagonal]; ring
      rw [hu_exp, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c_fn]; rw [if_pos hEz, dotProduct_smul, smul_eq_mul]; ring
    · rw [if_neg hEz]
      exact Finset.sum_eq_zero fun j _ => by dsimp only [c_fn]; rw [if_neg hEz, zero_mul, zero_mul]
  simp_rw [hsum_eq] at hl2
  have hRu_bd : ∀ z, ‖R z ⬝ᵥ u z‖ ≤ 1 := fun z =>
    (norm_dotProduct_le_sqrt _ _).trans (by
      calc Real.sqrt (∑ i, ‖R z i‖ ^ 2) * Real.sqrt (∑ i, ‖u z i‖ ^ 2)
          ≤ 1 * 1 := mul_le_mul (Real.sqrt_le_one.mpr (hR_bd z))
            (Real.sqrt_le_one.mpr (hu_bd z)) (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hcorr_R : lam * (3 * δ / 4) ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * (R z ⬝ᵥ u z)).re := by
    have hpull : (∑ z, star (f z) * (R z ⬝ᵥ u z)).re =
        lam * (∑ z, star (f z) * (l z ⬝ᵥ u z)).re := by
      have hc : ∑ z, star (f z) * (R z ⬝ᵥ u z) =
          Complex.ofReal lam * ∑ z, star (f z) * (l z ⬝ᵥ u z) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [R]; rw [smul_dotProduct, smul_eq_mul]; ring
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hpull]
    have hmul := mul_le_mul_of_nonneg_left hcorr hlam_pos.le
    linarith
  exact recover_test_corr hf hδ hlam_lo hJ hr_pos hs_def hη_le_rs hlam_ge hRu_bd hcorr_R hE_mass
    hbd hcost hl2

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green55_green_55_R1.H2 := by
  intro h1 h2 h3 h4 p _hp_prime hp_odd k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 1 / (k : ℝ)
  have hδ : 0 < δ := div_pos one_pos hk_pos
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hk_pos]; exact_mod_cast hk
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = max 2 ⌈8 / δ⌉₊ := ⟨_, rfl⟩
  have hr2 : 2 ≤ r := hr_eq ▸ le_max_left 2 _
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let lam_lo : ℝ := δ / 8
  have hlam_lo : 0 < lam_lo := by dsimp only [lam_lo]; linarith
  let s : ℝ := lam_lo * δ / (100 * (r : ℝ))
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs1 : s < 1 := by
    dsimp only [s]; rw [div_lt_one (by positivity)]
    have h1' : lam_lo * δ ≤ 1 := by dsimp only [lam_lo]; nlinarith
    have h2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  let η : ℝ := s ^ 2
  have hη : 0 < η := sq_pos_of_pos hs
  have hη1 : η < 1 := by dsimp only [η]; nlinarith
  have hη_le_rs : η ≤ (r : ℝ) * s := by
    dsimp only [η]; have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  let α₀ : ℝ := (lam_lo ^ 3 * s ^ 2 / 4) ^ 4
  have hα₀ : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₀1 : α₀ ≤ 1 := by
    dsimp only [α₀]
    have hlam1 : lam_lo ≤ 1 / 8 := by dsimp only [lam_lo]; linarith
    have hl3 : lam_lo ^ 3 ≤ 1 := pow_le_one₀ hlam_lo.le (by linarith)
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1.le
    exact pow_le_one₀ (by positivity) (by nlinarith)
  obtain ⟨ζs, γ, hζs, hγ, hγ1, h2_step⟩ := h2 p r hr2 δ hδ hδ1 η hη hη1
  obtain ⟨e, he, he1, _he_s4, h4_cost⟩ := h4 p hp_odd s hs hs1 α₀ hα₀ hα₀1
  obtain ⟨a₀, ha₀, ha₀1, h3_body⟩ := h3 r hr2 γ hγ hγ1 e he he1
  let ζ : ℝ := min (1 / 2) (min ζs (min (e / 100) (a₀ / 16)))
  have hζ : 0 < ζ := lt_min (by norm_num) (lt_min hζs (lt_min (by linarith) (by linarith)))
  have hζ1 : ζ ≤ 1 / 2 := min_le_left _ _
  have hζ_le_sep : ζ ≤ ζs := (min_le_right _ _).trans (min_le_left _ _)
  have hζ_le_e : ζ ≤ e / 100 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h16ζ : 16 * ζ ≤ a₀ := by
    have h : ζ ≤ a₀ / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨L, hL, h1_body⟩ := h1 p δ hδ hδ1 ζ hζ hζ1
  obtain ⟨LA, hLA, h2_body⟩ := h2_step L hL a₀ ha₀ ha₀1
  let Kstar : ℕ := max 2 (L * LA * LA)
  have hKstar : 2 ≤ Kstar := le_max_left 2 _
  have hK1 : L * LA ≤ Kstar := (Nat.le_mul_of_pos_right _ (by omega)).trans (le_max_right 2 _)
  have hK2 : L * LA * LA ≤ Kstar := le_max_right 2 _
  obtain ⟨J, hJ, h4_body⟩ := h4_cost Kstar hKstar
  refine ⟨lam_lo * δ / (2 * (r : ℝ) * J), by positivity, ?_⟩
  intro n _hn f hf h_bound
  have h1_raw := h1_body n f hf h_bound
  have h1_cast :
      ∃ (lam : ℝ) (act : 𝔽 p n → ℕ) (u l l' : 𝔽 p n × 𝔽 p n → Fin r → ℂ)
        (σ S : 𝔽 p n → 𝔽 p n × 𝔽 p n → Matrix (Fin r) (Fin r) ℂ),
        δ / 8 ≤ lam ∧ lam ≤ δ / 4 ∧
        (∀ z, ∑ i, ‖u z i‖ ^ 2 ≤ 1) ∧ (∀ z, ∑ i, ‖l z i‖ ^ 2 ≤ lam⁻¹ ^ 2) ∧
        3 * δ / 4 ≤ ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z, star (f z) * (l z ⬝ᵥ u z)).re ∧
        (∀ h z, σ h z ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
        (∀ h z, u (z.1 + h, z.2 + h) = (σ h z).mulVec (u z)) ∧
        (∀ h k z, σ (h + k) z = σ h (z.1 + k, z.2 + k) * σ k z) ∧ (∀ z, σ 0 z = 1) ∧
        (∀ z i, act (z.1 - z.2) ≤ i.1 → l z i = 0) ∧
        (∀ h z i j, (act (z.1 - z.2) ≤ i.1 ∨ act (z.1 - z.2) ≤ j.1) →
          σ h z i j = if i = j then 1 else 0) ∧
        (∀ z, ∑ i, ‖l' z i‖ ^ 2 ≤ lam⁻¹ ^ 2) ∧
        (∃ (a b : 𝔽 p n → Fin L) (v : Fin L → Fin L → Fin r → ℂ), ∀ z, l' z = v (a z.1) (b z.2)) ∧
        ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖(l z - l' z) i‖ ^ 2 ≤ ζ ^ 2 ∧
        (∀ h z, S h z ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
        (∀ h, ∃ (a b : 𝔽 p n → Fin L) (v : Fin L → Fin L → Matrix (Fin r) (Fin r) ℂ),
          ∀ z, S h z = v (a z.1) (b z.2)) ∧
        (p ^ n : ℝ)⁻¹ * ∑ h, ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ∑ j, ‖(σ h z - S h z) i j‖ ^ 2 ≤ ζ ^ 2 ∧
        (∀ W : 𝔽 p n × 𝔽 p n → Fin r → ℂ, (∀ z, ∑ i, ‖W z i‖ ^ 2 ≤ 1) →
          (∀ z i, act (z.1 - z.2) ≤ i.1 → W z i = 0) →
          (∀ h z, W (z.1 + h, z.2 + h) = (σ h z).mulVec (W z)) →
          (lam ^ 3 * (((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ∑ i, ‖W z i‖ ^ 2)) ^ 4 ≤
            (1 / (p ^ n : ℝ)) * ∑ h,
              Green55.boxNorm4 (multiplicativeDerivative (h, h) (fun z => (lam : ℂ) * (l z ⬝ᵥ W z)))) := by
    exact hr_eq ▸ h1_raw
  obtain ⟨lam, act, u, l, l', σ, S, hlam_lo', hlam_hi', hu_bd, hl_bd, hcorr,
    hσ_u, hu_cov, hσ_coc, hσ_zero, hl_act, hσ_act, hl'_bd, hl'_st, hl'_err,
    hS_u, hS_st, hS_err, hnondeg⟩ := h1_cast
  obtain ⟨A, A', hA, hA_bd, hA_cov, hA_gap, hA'_h, hA'_bd, hA'_st, hA'_err⟩ :=
    h2_body n ζ hζ hζ_le_sep h16ζ lam act l l' σ S hlam_lo' hlam_hi' hl_bd hl_act
      hσ_u hσ_coc hσ_act hl'_bd hl'_st hl'_err hS_u hS_st hS_err hnondeg
  exact green55_step (by omega) (by omega) hK1 hK2 hδ hlam_lo rfl hs rfl hη_le_rs hJ hr_pos hf
    hlam_lo' (by linarith) hu_bd hl_bd hcorr hσ_u hu_cov hσ_coc hl_act hσ_act
    hl'_bd hl'_st hl'_err hnondeg
    (fun R R' hR hR' hR'st hR'err =>
      h3_body p n η hη hη1 L LA hL hLA ζ hζ.le hζ_le_e h16ζ
        σ S R R' A A' hA hσ_u hσ_coc hσ_zero hR hR' hR'st hR'err hS_u hS_st hS_err
        hA_bd hA_cov hA_gap hA'_h hA'_bd hA'_st hA'_err)
    (h4_body n)

end OMA.R_Green55_green_55_R1_H2_R1
