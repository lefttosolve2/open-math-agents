import Mathlib

/-!
# When does a representation admit a spin structure?

Source: https://mathoverflow.net/questions/52643
Credit: @pankajarm

What is stated:
We refute the possibility of an elementwise or multiset-of-power-characters criterion
for Problem 2 (in the spirit of the asker's power-series criterion for Problem 1).
Specifically, there exist two finite groups `G₁` and `G₂`, a bijection `e : G₁ ≃ G₂`,
and two 3-dimensional special orthogonal representations
`ρ₁ : G₁ →* SO(3)` and `ρ₂ : G₂ →* SO(3)` such that for every `g : G₁` and every `k : ℕ`,
`tr(ρ₁ (g ^ k)) = tr(ρ₂ ((e g) ^ k))`, yet `ρ₁` admits a lift to `Spin(3)` while `ρ₂`
does not. Consequently, no criterion depending only on the elementwise sequences
`k ↦ χ_V(g ^ k)` (nor even on their multiset over the group) can determine whether an
`SO(n)`-representation lifts to `Spin(n)`.

Reading choices:
- `Spin(3)` is represented concretely as the group `Spin3` of unit Hamilton quaternions
  `{ q : Quaternion ℝ // Quaternion.normSq q = 1 }`, with its standard double covering
  `spin3Cover : Spin3 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ` induced by conjugation
  `v ↦ q * v * star q` on the pure imaginary quaternions `ℝ³`.
- The character `χ_V(g)` of `ρ : G →* SO(3)` is the matrix trace `Matrix.trace (ρ g).1`.
- An answer in a similar spirit to Problem 1 (where `ρ(G) ⊆ SO(n)` is tested elementwise
  via a function of `χ_V(g), ..., χ_V(g^n)`) is refuted at `n = 3` by exhibiting two
  representations with identical power-character profiles across a bijection `G₁ ≃ G₂`
  whose spin-lifting behaviors disagree.

Asks left out:
- Problem 1 (finding a simpler character criterion for `ρ_V(G) ⊆ SO(n)`, where the asker
  already gives a complete power-series answer) is not stated separately.
- Group-dependent cohomological criteria for fixed `G` (computing `w₂(ρ_V) ∈ H²(G, ℤ/2ℤ)`
  using the group structure of `G` in addition to `χ_V`) are left out.

How the source settles it:
Disproved using the quaternion group `G₁ = Q₈ = QuaternionGroup 2` and the dihedral group
`G₂ = D₈ = DihedralGroup 4`, which share the same character table. Letting both act on
`ℝ³` via their quotient `C₂ × C₂` as diagonal `180°` rotations `diag(1,-1,-1)`,
`diag(-1,1,-1)`, `diag(-1,-1,1)`, the natural bijection `Q₈ ≃ D₈` preserves `ρ(g ^ k)`
(and hence `tr(ρ(g ^ k))`) for all `g` and `k`. For `Q₈`, the inclusion `Q₈ ↪ Spin3`
via `{±1, ±i, ±j, ±k}` lifts `ρ₁`; for `D₈`, the reflection `sr 0` satisfies `(sr 0)² = 1`
while every preimage of `diag(-1,1,-1)` in `Spin3` is `±j`, which squares to `-1 ≠ 1`.
-/

namespace OMA.S_mo_52643

/-- The spin group `Spin(3)`, realized as the group of unit Hamilton quaternions. -/
def Spin3 : Type :=
  { q : Quaternion ℝ // Quaternion.normSq q = 1 }

noncomputable instance : Group Spin3 where
  mul q₁ q₂ := ⟨q₁.1 * q₂.1, by rw [map_mul, q₁.2, q₂.2, mul_one]⟩
  one := ⟨1, map_one _⟩
  inv q := ⟨star q.1, by rw [Quaternion.normSq_star, q.2]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (by
    change star a.1 * a.1 = 1
    rw [Quaternion.star_mul_self, a.2, Quaternion.coe_one])

/-- The 3×3 rotation matrix of conjugation `v ↦ q * v * star q` on `Im(ℍ) ≅ ℝ³`. -/
noncomputable def spin3Matrix (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2
    | 0, 1 => 2 * (q.imI * q.imJ - q.re * q.imK)
    | 0, 2 => 2 * (q.imI * q.imK + q.re * q.imJ)
    | 1, 0 => 2 * (q.imI * q.imJ + q.re * q.imK)
    | 1, 1 => q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2
    | 1, 2 => 2 * (q.imJ * q.imK - q.re * q.imI)
    | 2, 0 => 2 * (q.imI * q.imK - q.re * q.imJ)
    | 2, 1 => 2 * (q.imJ * q.imK + q.re * q.imI)
    | 2, 2 => q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2

/-- The standard double covering homomorphism `Spin(3) → SO(3)`. -/
noncomputable def spin3Cover : Spin3 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun q :=
    ⟨spin3Matrix q.1, by
      have hq : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
        have h := q.2
        rw [Quaternion.normSq_def'] at h
        exact h
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, spin3Matrix]
        · calc _ = (q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2) ^ 2 := by ring
            _ = 1 := by rw [hq]; norm_num
        · ring
        · ring
        · ring
        · calc _ = (q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2) ^ 2 := by ring
            _ = 1 := by rw [hq]; norm_num
        · ring
        · ring
        · ring
        · calc _ = (q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2) ^ 2 := by ring
            _ = 1 := by rw [hq]; norm_num
      · simp only [Matrix.det_fin_three, spin3Matrix, Matrix.of_apply]
        calc _ = (q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hq]; norm_num⟩
  map_one' := by
    apply Subtype.ext
    change spin3Matrix (⟨1, 0, 0, 0⟩ : Quaternion ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin3Matrix]
  map_mul' q₁ q₂ := by
    apply Subtype.ext
    change spin3Matrix (q₁.1 * q₂.1) = spin3Matrix q₁.1 * spin3Matrix q₂.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, spin3Matrix] <;>
      ring

theorem main :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Fintype G₁) (_ : Fintype G₂)
      (e : G₁ ≃ G₂)
      (ρ₁ : G₁ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (ρ₂ : G₂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      (∀ (g : G₁) (k : ℕ),
        Matrix.trace (ρ₁ (g ^ k) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.trace (ρ₂ ((e g) ^ k) : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∃ φ₁ : G₁ →* Spin3, spin3Cover.comp φ₁ = ρ₁) ∧
      ¬ (∃ φ₂ : G₂ →* Spin3, spin3Cover.comp φ₂ = ρ₂) := by
  sorry

end OMA.S_mo_52643
