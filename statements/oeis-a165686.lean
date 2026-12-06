import Mathlib

/-!
# A165686: Dimension of the space of Siegel cusp forms of genus 2 and weight 2k which are not Saito-Kurokawa lifts of forms of genus 1.

Source: https://oeis.org/A165686
Credit: @krokantegraafnageltosti

A165686 (offset 1): a(k) is the dimension of the space of Siegel cusp forms of genus 2 and weight
`2k` for the full modular group `Γ₂ = Sp₄(ℤ)` which are not Saito–Kurokawa lifts of forms of genus 1.
Data 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 8, 8, 11, 12, ...

Conjecture (Colin Barker, Mar 30 2013), as recorded in the entry:
  G.f.: -x^10*(x^7+x^6-x^2-x-1) / ((1-x^2)*(1-x^3)*(1-x^5)*(1-x^6)).

Formalization.
* Siegel upper half space `ℍ₂`, the group `Sp₄(ℤ)` (by its blocks `A, B, C, D` with
  `γᵀ J γ = J`), the action `γ Z = (A Z + B)(C Z + D)⁻¹` and the factor `det (C Z + D)` are as in
  `statements/mo-196390.lean`. Holomorphy on `ℍ₂` is holomorphy in the three coordinates
  `(τ, z, τ')` of `Z = [[τ, z], [z, τ']]`.
* `cuspForms w` is the space `S_w(Γ₂)` of Siegel cusp forms of weight `w`: functions `F` that vanish
  off `ℍ₂` (so that the space is not enlarged by arbitrary values outside the domain), are
  holomorphic on `ℍ₂`, satisfy `F (γ Z) = det (C Z + D) ^ w * F Z` for all `γ ∈ Sp₄(ℤ)`, and have a
  Fourier expansion `F Z = ∑ A(T) exp (2 π i tr (T Z))` on `ℍ₂` supported on positive definite
  half-integral `T = [[n, r/2], [r/2, m]]` (`n > 0`, `4 n m - r² > 0`). For holomorphic forms of
  genus 2 the expansion over `T ≥ 0` exists (Koecher principle), and "cusp form" means exactly
  that only `T > 0` occur.
* The Saito–Kurokawa lifts in weight `w` (for `w` even, which is always the case for `w = 2k`) are
  the forms of the Maass Spezialschar: Eichler–Zagier, *The Theory of Jacobi Forms* (the reference
  given in the entry), §6, Theorem 6.2 and the discussion following it: the image of the
  Maass lift `J^cusp_{w,1} ≅ S_{2w-2}(SL₂(ℤ)) → S_w(Γ₂)` consists exactly of the cusp forms whose
  Fourier coefficients satisfy the Maass relations
      A(n, r, m) = ∑_{d ∣ gcd(n, r, m)} d^(w-1) A(n m / d², r / d, 1).
  This characterization is used as the definition of `skLifts w`.
* "The space of cusp forms which are not Saito–Kurokawa lifts" is read as the complement of the
  lifts in `S_w(Γ₂)` (its Petersson orthogonal complement, equivalently the quotient
  `S_w(Γ₂) / SK_w`); its dimension is `finrank` of the quotient. This is the reading of the entry's
  formula `a(k) = A165684(k) - A008615(2k-5)` (k > 1), i.e. dim S_{2k}(Γ₂) - dim S_{4k-2}(SL₂(ℤ)).
* The conjecture is stated as an identity of formal power series over `ℚ`, `∑_{k ≥ 1} a(k) x^k`
  (offset 1; the `x^0` coefficient is set to 0), with the denominator multiplied out.

Status note: the conjectured g.f. agrees with all 68 terms of the b-file. It is expected to
follow from Igusa's structure theorem for genus 2 Siegel modular forms together with the
injectivity of the Saito–Kurokawa (Maass) lift; that derivation is not recorded in the entry.
-/

namespace OMA.S_oeis_a165686

open Complex Matrix

/-- The Siegel upper half space of genus 2: complex symmetric `2 × 2` matrices `Z = X + i Y`
whose imaginary part `Y` is positive definite (Sylvester's criterion for `2 × 2`). -/
def SiegelH2 : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {Z | Z 0 1 = Z 1 0 ∧ 0 < (Z 0 0).im ∧ 0 < (Z 0 0).im * (Z 1 1).im - (Z 0 1).im ^ 2}

/-- The symmetric matrix `[[τ, z], [z, τ']]` with independent complex coordinates `(τ, z, τ')`. -/
def symm (x : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x.1, x.2.1; x.2.1, x.2.2]

/-- The standard symplectic form `J = (0 1; -1 0)` on `ℤ⁴ = ℤ² ⊕ ℤ²`. -/
def Jmat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := fromBlocks 0 1 (-1) 0

/-- An element `γ = (A B; C D)` of `Sp₄(ℤ)`, given by its `2 × 2` blocks, with `γᵀ J γ = J`. -/
structure Sp4Z where
  A : Matrix (Fin 2) (Fin 2) ℤ
  B : Matrix (Fin 2) (Fin 2) ℤ
  C : Matrix (Fin 2) (Fin 2) ℤ
  D : Matrix (Fin 2) (Fin 2) ℤ
  sympl : (fromBlocks A B C D)ᵀ * Jmat * fromBlocks A B C D = Jmat

/-- The action `γ · Z = (A Z + B) (C Z + D)⁻¹` of `Sp₄(ℤ)` on the Siegel upper half space. -/
noncomputable def act (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (γ.A.map (Int.cast : ℤ → ℂ) * Z + γ.B.map (Int.cast : ℤ → ℂ)) *
    (γ.C.map (Int.cast : ℤ → ℂ) * Z + γ.D.map (Int.cast : ℤ → ℂ))⁻¹

/-- The automorphy factor `det (C Z + D)`. -/
noncomputable def jfac (γ : Sp4Z) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (γ.C.map (Int.cast : ℤ → ℂ) * Z + γ.D.map (Int.cast : ℤ → ℂ)).det

/-- The half-integral matrix `T = [[n, r/2], [r/2, m]]` attached to `(n, r, m) ∈ ℤ³`. -/
noncomputable def halfIntMat (t : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t.1 : ℂ), (t.2.1 : ℂ) / 2; (t.2.1 : ℂ) / 2, (t.2.2 : ℂ)]

/-- `T = [[n, r/2], [r/2, m]]` is positive definite: `n > 0` and `4 n m - r² > 0`. -/
def PosDefT (t : ℤ × ℤ × ℤ) : Prop := 0 < t.1 ∧ 0 < 4 * t.1 * t.2.2 - t.2.1 ^ 2

/-- The Fourier term `exp (2 π i tr (T Z))`. -/
noncomputable def fourierTerm (t : ℤ × ℤ × ℤ) (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  cexp (2 * Real.pi * I * (halfIntMat t * Z).trace)

/-- `c` is a family of Fourier coefficients of `F` supported on positive definite `T`:
`F Z = ∑_{T > 0} c(T) exp (2 π i tr (T Z))` on `ℍ₂`. -/
def IsCuspExpansion (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (c : ℤ × ℤ × ℤ → ℂ) : Prop :=
  (∀ t, ¬ PosDefT t → c t = 0) ∧
    ∀ Z ∈ SiegelH2, HasSum (fun t : ℤ × ℤ × ℤ => c t * fourierTerm t Z) (F Z)

/-- The Maass relations of weight `w`:
`c(n, r, m) = ∑_{d ∣ gcd(n, r, m)} d^(w-1) c(n m / d², r / d, 1)` for all positive definite `T`. -/
def MaassRelations (w : ℕ) (c : ℤ × ℤ × ℤ → ℂ) : Prop :=
  ∀ t : ℤ × ℤ × ℤ, PosDefT t →
    c t = ∑ d ∈ (Int.gcd t.1 (Int.gcd t.2.1 t.2.2)).divisors,
      ((d : ℂ) ^ (w - 1)) * c (t.1 * t.2.2 / (d : ℤ) ^ 2, t.2.1 / (d : ℤ), 1)

/-- The space `S_w(Γ₂)` of Siegel cusp forms of genus 2 and weight `w` for `Sp₄(ℤ)`. -/
def cuspForms (w : ℕ) : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ → ℂ) where
  carrier := {F | (∀ Z ∉ SiegelH2, F Z = 0) ∧
    DifferentiableOn ℂ (fun x => F (symm x)) {x | symm x ∈ SiegelH2} ∧
    (∀ γ : Sp4Z, ∀ Z ∈ SiegelH2, F (act γ Z) = jfac γ Z ^ w * F Z) ∧
    ∃ c, IsCuspExpansion F c}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, differentiableOn_const 0, fun _ _ _ => by simp, 0, ?_, ?_⟩
    · intro _ _; rfl
    · intro Z _; simpa using (hasSum_zero : HasSum (fun _ : ℤ × ℤ × ℤ => (0 : ℂ)) 0)
  add_mem' := by
    rintro F G ⟨hF0, hFd, hFm, c, hc0, hcs⟩ ⟨hG0, hGd, hGm, e, he0, hes⟩
    refine ⟨fun Z hZ => by simp [hF0 Z hZ, hG0 Z hZ], hFd.add hGd,
      fun γ Z hZ => by simp [hFm γ Z hZ, hGm γ Z hZ, mul_add], c + e, ?_, ?_⟩
    · intro t ht; simp [hc0 t ht, he0 t ht]
    · intro Z hZ; simpa [add_mul] using (hcs Z hZ).add (hes Z hZ)
  smul_mem' := by
    rintro s F ⟨hF0, hFd, hFm, c, hc0, hcs⟩
    refine ⟨fun Z hZ => by simp [hF0 Z hZ], hFd.const_smul s,
      fun γ Z hZ => by simp [hFm γ Z hZ]; ring, s • c, ?_, ?_⟩
    · intro t ht; simp [hc0 t ht]
    · intro Z hZ; simpa [mul_assoc] using (hcs Z hZ).mul_left s

/-- The Saito–Kurokawa lifts in weight `w`: the cusp forms (Maass Spezialschar) having a Fourier
expansion supported on `T > 0` whose coefficients satisfy the Maass relations. -/
def skLifts (w : ℕ) : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ → ℂ) where
  carrier := {F | F ∈ cuspForms w ∧ ∃ c, IsCuspExpansion F c ∧ MaassRelations w c}
  zero_mem' := by
    refine ⟨(cuspForms w).zero_mem, 0, ⟨fun _ _ => rfl, fun Z _ => ?_⟩, fun t _ => by simp⟩
    simpa using (hasSum_zero : HasSum (fun _ : ℤ × ℤ × ℤ => (0 : ℂ)) 0)
  add_mem' := by
    rintro F G ⟨hF, c, ⟨hc0, hcs⟩, hcM⟩ ⟨hG, e, ⟨he0, hes⟩, heM⟩
    refine ⟨(cuspForms w).add_mem hF hG, c + e, ⟨fun t ht => by simp [hc0 t ht, he0 t ht],
      fun Z hZ => by simpa [add_mul] using (hcs Z hZ).add (hes Z hZ)⟩, fun t ht => ?_⟩
    simp only [Pi.add_apply, hcM t ht, heM t ht, ← Finset.sum_add_distrib, mul_add]
  smul_mem' := by
    rintro s F ⟨hF, c, ⟨hc0, hcs⟩, hcM⟩
    refine ⟨(cuspForms w).smul_mem s hF, s • c, ⟨fun t ht => by simp [hc0 t ht],
      fun Z hZ => by simpa [mul_assoc] using (hcs Z hZ).mul_left s⟩, fun t ht => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hcM t ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring

/-- a(k): the dimension of the space of genus 2 Siegel cusp forms of weight `2k` modulo the
Saito–Kurokawa lifts, `dim S_{2k}(Γ₂) / SK_{2k}`. -/
noncomputable def a (k : ℕ) : ℕ :=
  Module.finrank ℂ (cuspForms (2 * k) ⧸ (skLifts (2 * k)).comap (cuspForms (2 * k)).subtype)

open PowerSeries in
/-- Barker's conjectured generating function, with the denominator multiplied out:
`(∑_{k ≥ 1} a(k) x^k) (1-x^2)(1-x^3)(1-x^5)(1-x^6) = -x^10 (x^7+x^6-x^2-x-1)`. -/
theorem main :
    PowerSeries.mk (fun k => if k = 0 then (0 : ℚ) else (a k : ℚ)) *
        ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 5) * (1 - X ^ 6)) =
      -X ^ 10 * (X ^ 7 + X ^ 6 - X ^ 2 - X - 1) := by
  sorry

end OMA.S_oeis_a165686
