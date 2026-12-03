import Mathlib

/-!
# Homotopy groups of an orbifold

Source: https://mathoverflow.net/questions/222571
Credit: @pankajarm

What is stated:
We formalize the topological quotient space `H3 / PSL(2, ℤ)`, where `H3` is the upper half-space
model `{(z, t) ∈ ℂ × ℝ : t > 0}` of 3-dimensional hyperbolic space with the standard Poincare
extension action of `PSL(2, ℂ)` restricted to `PSL(2, ℤ)`. We prove that this quotient space is
contractible (equivalently, homotopy equivalent to the closed 3-ball `D^3`) and that all of its
homotopy groups `π_n(H3 / PSL(2, ℤ), x)` are trivial for every `n : ℕ` and every basepoint `x`.

Reading choices:
- Three-dimensional hyperbolic space is modeled as the upper half-space `H3 = { p : ℂ × ℝ // 0 < p.2 }`
  with the subspace topology.
- `PSL(2, ℂ)` and `PSL(2, ℤ)` are defined as the quotients of `SL(2, ℂ)` and `SL(2, ℤ)` by their
  centers `{±I}`.
- The action of `SL(2, ℂ)` on `H3` is the standard Poincare extension of Mobius transformations,
  which descends to `PSL(2, ℂ)` and restricts along `PSL(2, ℤ) → PSL(2, ℂ)` to `PSL(2, ℤ)`.
- The quotient space `H3 / PSL(2, ℤ)` is `MulAction.orbitRel.Quotient PSL2Z H3` with the quotient
  topology, and its `n`-th homotopy group at `x` is Mathlib's `HomotopyGroup.Pi n H3Quotient x`.

Asks left out:
- The answer also remarks on the orbifold homotopy groups (as distinct from the homotopy groups of
  the underlying quotient topological space asked in the question); only the topological quotient
  space homotopy groups are stated here.

How it is settled:
Proved directly. The map `(z, t) ↦ ((z.re, √(z.im^2 + t^2)), z.im / t)` is an `SL(2, ℤ)`-equivariant
homeomorphism `H3 ≃ₜ ℍ × ℝ` (with trivial action on `ℝ`), inducing a homeomorphism
`H3 / PSL(2, ℤ) ≃ₜ (ℍ / SL(2, ℤ)) × ℝ`. Using the closed modular fundamental domain `𝒟`, proper
discontinuity of the `SL(2, ℤ)`-action on `ℍ`, and an explicit contraction of `𝒟` onto `I`
compatible with the boundary identifications, we show `ℍ / SL(2, ℤ)` is contractible. Hence
`H3 / PSL(2, ℤ)` is contractible, and every homotopy group of a contractible space is trivial.
-/

namespace OMA.S_mo_222571

open Matrix

/-- The upper half-space model `{(z, t) ∈ ℂ × ℝ : t > 0}` of 3-dimensional hyperbolic space. -/
abbrev H3 : Type := { p : ℂ × ℝ // 0 < p.2 }

/-- The projective special linear group `PSL(2, ℂ) = SL(2, ℂ) / Z(SL(2, ℂ))`. -/
abbrev PSL2C : Type :=
  SpecialLinearGroup (Fin 2) ℂ ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)

/-- The modular group `PSL(2, ℤ) = SL(2, ℤ) / Z(SL(2, ℤ))`. -/
abbrev PSL2Z : Type :=
  SpecialLinearGroup (Fin 2) ℤ ⧸ Subgroup.center (SpecialLinearGroup (Fin 2) ℤ)

/-- The standard Poincare extension of a matrix `g ∈ SL(2, ℂ)` acting on `H3`. -/
noncomputable def sl2CAct (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3) : H3 :=
  let a : ℂ := g.1 0 0
  let b : ℂ := g.1 0 1
  let c : ℂ := g.1 1 0
  let d : ℂ := g.1 1 1
  let z : ℂ := p.1.1
  let t : ℝ := p.1.2
  let denom : ℝ := Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2
  ⟨(((a * z + b) * starRingEnd ℂ (c * z + d) + a * starRingEnd ℂ c * (t ^ 2 : ℝ)) / (denom : ℂ),
    t / denom), by
    have hdenom : 0 < denom := by
      change 0 < Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2
      by_cases hc : c = 0
      · have hdet : a * d - b * c = 1 := by
          have := g.2
          rw [Matrix.det_fin_two] at this
          exact this
        have hd : d ≠ 0 := by
          intro hd0
          rw [hc, hd0] at hdet
          norm_num at hdet
        have hpos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
        have h2 : 0 ≤ Complex.normSq c * t ^ 2 :=
          mul_nonneg (Complex.normSq_nonneg c) (sq_nonneg t)
        simpa [hc] using add_pos_of_pos_of_nonneg hpos h2
      · have h1 : 0 ≤ Complex.normSq (c * z + d) := Complex.normSq_nonneg _
        have h2 : 0 < Complex.normSq c * t ^ 2 :=
          mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos p.2)
        linarith
    exact div_pos p.2 hdenom⟩

/-- Construct a real quaternion `u + v * j` from two complex numbers `u, v`. -/
def mkQuat (u v : ℂ) : Quaternion ℝ :=
  ⟨u.re, u.im, v.re, v.im⟩

/-- The `SL(2, ℂ)` action on `H3` by Poincare extension. -/
noncomputable instance instMulActionSL2CH3 : MulAction (SpecialLinearGroup (Fin 2) ℂ) H3 where
  smul := sl2CAct
  one_smul p := by
    apply Subtype.ext
    apply Prod.ext
    · change (((1 : SpecialLinearGroup (Fin 2) ℂ).1 0 0 * p.1.1 +
          (1 : SpecialLinearGroup (Fin 2) ℂ).1 0 1) *
          starRingEnd ℂ ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
            (1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
          (1 : SpecialLinearGroup (Fin 2) ℂ).1 0 0 *
            starRingEnd ℂ ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * (p.1.2 ^ 2 : ℝ)) /
          ((Complex.normSq ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
            (1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
            Complex.normSq ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * p.1.2 ^ 2 : ℝ) : ℂ) = p.1.1
      simp
    · change p.1.2 / (Complex.normSq ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
          (1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
          Complex.normSq ((1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * p.1.2 ^ 2) = p.1.2
      simp
  mul_smul g₁ g₂ p := by
    have hmk_inj : ∀ u₁ v₁ u₂ v₂ : ℂ, mkQuat u₁ v₁ = mkQuat u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
      intro u₁ v₁ u₂ v₂ h
      refine ⟨Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h),
              Complex.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)⟩
    have hmk_add : ∀ u₁ v₁ u₂ v₂ : ℂ,
        mkQuat u₁ v₁ + mkQuat u₂ v₂ = mkQuat (u₁ + u₂) (v₁ + v₂) := by
      intro u₁ v₁ u₂ v₂
      ext
      · rw [Quaternion.re_add]; rfl
      · rw [Quaternion.imI_add]; rfl
      · rw [Quaternion.imJ_add]; rfl
      · rw [Quaternion.imK_add]; rfl
    have hmk_mul : ∀ u₁ v₁ u₂ v₂ : ℂ,
        mkQuat u₁ v₁ * mkQuat u₂ v₂ =
          mkQuat (u₁ * u₂ - v₁ * starRingEnd ℂ v₂) (u₁ * v₂ + v₁ * starRingEnd ℂ u₂) := by
      intro u₁ v₁ u₂ v₂
      ext
      · rw [Quaternion.re_mul]; simp [mkQuat]; ring
      · rw [Quaternion.imI_mul]; simp [mkQuat]; ring
      · rw [Quaternion.imJ_mul]; simp [mkQuat]; ring
      · rw [Quaternion.imK_mul]; simp [mkQuat]; ring
    have h_act : ∀ (g : SpecialLinearGroup (Fin 2) ℂ) (q : H3),
        mkQuat (g.1 1 0) 0 * mkQuat q.1.1 (q.1.2 : ℂ) + mkQuat (g.1 1 1) 0 ≠ 0 ∧
        mkQuat (sl2CAct g q).1.1 ((sl2CAct g q).1.2 : ℂ) =
          (mkQuat (g.1 0 0) 0 * mkQuat q.1.1 (q.1.2 : ℂ) + mkQuat (g.1 0 1) 0) *
            (mkQuat (g.1 1 0) 0 * mkQuat q.1.1 (q.1.2 : ℂ) + mkQuat (g.1 1 1) 0)⁻¹ := by
      intro g q
      set a := g.1 0 0
      set b := g.1 0 1
      set c := g.1 1 0
      set d := g.1 1 1
      set z := q.1.1
      set t := q.1.2
      set denom : ℝ := Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2
      have hdet : a * d - b * c = 1 := by
        have := g.2
        rw [Matrix.det_fin_two] at this
        exact this
      have hdenom_pos : 0 < denom := by
        change 0 < Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2
        by_cases hc : c = 0
        · have hd : d ≠ 0 := by
            intro hd0
            rw [hc, hd0] at hdet
            norm_num at hdet
          have hpos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
          have h2 : 0 ≤ Complex.normSq c * t ^ 2 :=
            mul_nonneg (Complex.normSq_nonneg c) (sq_nonneg t)
          simpa [hc] using add_pos_of_pos_of_nonneg hpos h2
        · have h1 : 0 ≤ Complex.normSq (c * z + d) := Complex.normSq_nonneg _
          have h2 : 0 < Complex.normSq c * t ^ 2 :=
            mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos q.2)
          linarith
      have hD_eq : mkQuat c 0 * mkQuat z (t : ℂ) + mkQuat d 0 = mkQuat (c * z + d) (c * (t : ℂ)) := by
        rw [hmk_mul, hmk_add]; simp
      have hN_eq : mkQuat a 0 * mkQuat z (t : ℂ) + mkQuat b 0 = mkQuat (a * z + b) (a * (t : ℂ)) := by
        rw [hmk_mul, hmk_add]; simp
      have hD_ne : mkQuat (c * z + d) (c * (t : ℂ)) ≠ 0 := by
        intro h0
        have hpair := hmk_inj (c * z + d) (c * (t : ℂ)) 0 0 h0
        have hc0 : c = 0 := by
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.2.ne'
          exact (mul_eq_zero.mp hpair.2).resolve_right ht0
        have hd0 : d = 0 := by simpa [hc0] using hpair.1
        have h0' : denom = 0 := by simp [denom, hc0, hd0]
        linarith
      rw [hD_eq, hN_eq]
      refine ⟨hD_ne, ?_⟩
      apply (eq_mul_inv_iff_mul_eq₀ hD_ne).mpr
      rw [hmk_mul]
      have hdenom_c : (denom : ℂ) =
          (c * z + d) * starRingEnd ℂ (c * z + d) + c * starRingEnd ℂ c * (t : ℂ) ^ 2 := by
        simp only [denom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.mul_conj]
      have hdenom_c_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
      congr 1
      · change (((a * z + b) * starRingEnd ℂ (c * z + d) + a * starRingEnd ℂ c * (t ^ 2 : ℝ)) /
            (denom : ℂ)) * (c * z + d) -
            ((t / denom : ℝ) : ℂ) * starRingEnd ℂ (c * (t : ℂ)) = a * z + b
        push_cast
        rw [map_mul, Complex.conj_ofReal]
        field_simp [hdenom_c_ne]
        rw [hdenom_c]
        simp only [map_add, map_mul]
        linear_combination (t : ℂ) ^ 2 * starRingEnd ℂ c * hdet
      · change (((a * z + b) * starRingEnd ℂ (c * z + d) + a * starRingEnd ℂ c * (t ^ 2 : ℝ)) /
            (denom : ℂ)) * (c * (t : ℂ)) +
            ((t / denom : ℝ) : ℂ) * starRingEnd ℂ (c * z + d) = a * (t : ℂ)
        push_cast
        field_simp [hdenom_c_ne]
        rw [hdenom_c]
        simp only [map_add, map_mul]
        linear_combination -(t : ℂ) * (starRingEnd ℂ c * starRingEnd ℂ z + starRingEnd ℂ d) * hdet
    have hq_eq : mkQuat (sl2CAct (g₁ * g₂) p).1.1 ((sl2CAct (g₁ * g₂) p).1.2 : ℂ) =
        mkQuat (sl2CAct g₁ (sl2CAct g₂ p)).1.1 ((sl2CAct g₁ (sl2CAct g₂ p)).1.2 : ℂ) := by
      obtain ⟨hD2, hq2⟩ := h_act g₂ p
      obtain ⟨hD1, hq1⟩ := h_act g₁ (sl2CAct g₂ p)
      obtain ⟨hD12, hq12⟩ := h_act (g₁ * g₂) p
      rw [hq12, hq1, hq2]
      set q := mkQuat p.1.1 (p.1.2 : ℂ)
      set a₁ := mkQuat (g₁.1 0 0) 0
      set b₁ := mkQuat (g₁.1 0 1) 0
      set c₁ := mkQuat (g₁.1 1 0) 0
      set d₁ := mkQuat (g₁.1 1 1) 0
      set a₂ := mkQuat (g₂.1 0 0) 0
      set b₂ := mkQuat (g₂.1 0 1) 0
      set c₂ := mkQuat (g₂.1 1 0) 0
      set d₂ := mkQuat (g₂.1 1 1) 0
      set D₂ := c₂ * q + d₂
      have hc_mul : ∀ u v : ℂ, mkQuat (u * v) 0 = mkQuat u 0 * mkQuat v 0 := by
        intro u v; rw [hmk_mul]; simp
      have hc_add : ∀ u v : ℂ, mkQuat (u + v) 0 = mkQuat u 0 + mkQuat v 0 := by
        intro u v; rw [hmk_add]; simp
      have hnum : a₁ * ((a₂ * q + b₂) * D₂⁻¹) + b₁ =
          ((a₁ * a₂ + b₁ * c₂) * q + (a₁ * b₂ + b₁ * d₂)) * D₂⁻¹ := by
        have h1 : b₁ = b₁ * D₂ * D₂⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hD2, mul_one]
        conv_lhs => rw [h1]
        rw [← mul_assoc, ← add_mul]
        congr 1
        simp only [D₂]
        noncomm_ring
      have hden : c₁ * ((a₂ * q + b₂) * D₂⁻¹) + d₁ =
          ((c₁ * a₂ + d₁ * c₂) * q + (c₁ * b₂ + d₁ * d₂)) * D₂⁻¹ := by
        have h1 : d₁ = d₁ * D₂ * D₂⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hD2, mul_one]
        conv_lhs => rw [h1]
        rw [← mul_assoc, ← add_mul]
        congr 1
        simp only [D₂]
        noncomm_ring
      have h12_00 : mkQuat ((g₁ * g₂).1 0 0) 0 = a₁ * a₂ + b₁ * c₂ := by
        have hcoe : (g₁ * g₂).1 0 0 = g₁.1 0 0 * g₂.1 0 0 + g₁.1 0 1 * g₂.1 1 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcoe, hc_add, hc_mul, hc_mul]
      have h12_01 : mkQuat ((g₁ * g₂).1 0 1) 0 = a₁ * b₂ + b₁ * d₂ := by
        have hcoe : (g₁ * g₂).1 0 1 = g₁.1 0 0 * g₂.1 0 1 + g₁.1 0 1 * g₂.1 1 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcoe, hc_add, hc_mul, hc_mul]
      have h12_10 : mkQuat ((g₁ * g₂).1 1 0) 0 = c₁ * a₂ + d₁ * c₂ := by
        have hcoe : (g₁ * g₂).1 1 0 = g₁.1 1 0 * g₂.1 0 0 + g₁.1 1 1 * g₂.1 1 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcoe, hc_add, hc_mul, hc_mul]
      have h12_11 : mkQuat ((g₁ * g₂).1 1 1) 0 = c₁ * b₂ + d₁ * d₂ := by
        have hcoe : (g₁ * g₂).1 1 1 = g₁.1 1 0 * g₂.1 0 1 + g₁.1 1 1 * g₂.1 1 1 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [hcoe, hc_add, hc_mul, hc_mul]
      rw [hnum, hden, h12_00, h12_01, h12_10, h12_11]
      rw [_root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc D₂⁻¹, inv_mul_cancel₀ hD2, one_mul]
    obtain ⟨hz, ht⟩ := hmk_inj _ _ _ _ hq_eq
    apply Subtype.ext
    exact Prod.ext hz (Complex.ofReal_injective ht)

/-- The descended action of `PSL(2, ℂ)` on `H3`. -/
noncomputable instance instMulActionPSL2CH3 : MulAction PSL2C H3 where
  smul := Quotient.lift (fun g p => g • p) (by
    intro g₁ g₂ h
    funext p
    have hmem : g₁⁻¹ * g₂ ∈ Subgroup.center (SpecialLinearGroup (Fin 2) ℂ) := by
      simpa [QuotientGroup.leftRel_apply] using h
    set k := g₁⁻¹ * g₂
    have hk_eq : k = 1 ∨ k = -1 := by
      let u₁ : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp⟩
      let u₂ : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; 1, 1], by simp⟩
      have hu₁ : (k : Matrix (Fin 2) (Fin 2) ℂ) * u₁ = u₁ * k := by
        have := congrArg (fun m : SpecialLinearGroup (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ))
          (hmem.comm u₁).eq
        simpa [SpecialLinearGroup.coe_mul] using this
      have hu₂ : (k : Matrix (Fin 2) (Fin 2) ℂ) * u₂ = u₂ * k := by
        have := congrArg (fun m : SpecialLinearGroup (Fin 2) ℂ => (m : Matrix (Fin 2) (Fin 2) ℂ))
          (hmem.comm u₂).eq
        simpa [SpecialLinearGroup.coe_mul] using this
      have h10 : k.1 1 0 = 0 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) hu₁
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_two] at this
        exact this
      have h00 : k.1 0 0 = k.1 1 1 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) hu₁
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have h01 : k.1 0 1 = 0 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) hu₂
        simp [u₂, Matrix.mul_apply, Fin.sum_univ_two] at this
        exact this
      have hdet : k.1 0 0 * k.1 0 0 = 1 := by
        have := k.2
        rw [Matrix.det_fin_two, h10, h01, ← h00] at this
        simpa using this
      have hsq : k.1 0 0 = 1 ∨ k.1 0 0 = -1 := by
        have : (k.1 0 0 - 1) * (k.1 0 0 + 1) = 0 := by linear_combination hdet
        rcases mul_eq_zero.mp this with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      rcases hsq with h1 | h2
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, ← h00, h01, h10]
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h2, ← h00, h01, h10]
    have hg₂ : g₂ = g₁ * k := by simp [k]
    rw [hg₂, mul_smul]
    rcases hk_eq with hk1 | hk1
    · rw [hk1, one_smul]
    · rw [hk1]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · change p.1.1 = (((-1 : SpecialLinearGroup (Fin 2) ℂ).1 0 0 * p.1.1 +
            (-1 : SpecialLinearGroup (Fin 2) ℂ).1 0 1) *
            starRingEnd ℂ ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
              (-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
            (-1 : SpecialLinearGroup (Fin 2) ℂ).1 0 0 *
              starRingEnd ℂ ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * (p.1.2 ^ 2 : ℝ)) /
            ((Complex.normSq ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
              (-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
              Complex.normSq ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * p.1.2 ^ 2 : ℝ) : ℂ)
        simp
      · change p.1.2 = p.1.2 / (Complex.normSq ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0 * p.1.1 +
            (-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 1) +
            Complex.normSq ((-1 : SpecialLinearGroup (Fin 2) ℂ).1 1 0) * p.1.2 ^ 2)
        simp)
  one_smul p := one_smul (SpecialLinearGroup (Fin 2) ℂ) p
  mul_smul := Quotient.ind₂ (fun g₁ g₂ p => mul_smul g₁ g₂ p)

/-- The canonical group homomorphism `PSL(2, ℤ) →* PSL(2, ℂ)`. -/
def psl2ZToPSL2C : PSL2Z →* PSL2C :=
  QuotientGroup.map (Subgroup.center (SpecialLinearGroup (Fin 2) ℤ))
    (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))
    (SpecialLinearGroup.map (Int.castRingHom ℂ)) (by
      intro k hk
      let u₁ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp⟩
      let u₂ : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp⟩
      have hu₁ : (k : Matrix (Fin 2) (Fin 2) ℤ) * u₁ = u₁ * k := by
        have := congrArg (fun m : SpecialLinearGroup (Fin 2) ℤ => (m : Matrix (Fin 2) (Fin 2) ℤ))
          (hk.comm u₁).eq
        simpa [SpecialLinearGroup.coe_mul] using this
      have hu₂ : (k : Matrix (Fin 2) (Fin 2) ℤ) * u₂ = u₂ * k := by
        have := congrArg (fun m : SpecialLinearGroup (Fin 2) ℤ => (m : Matrix (Fin 2) (Fin 2) ℤ))
          (hk.comm u₂).eq
        simpa [SpecialLinearGroup.coe_mul] using this
      have h10 : k.1 1 0 = 0 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 0) hu₁
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_two] at this
        omega
      have h00 : k.1 0 0 = k.1 1 1 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 1) hu₁
        simp [u₁, Matrix.mul_apply, Fin.sum_univ_two] at this
        omega
      have h01 : k.1 0 1 = 0 := by
        have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 0) hu₂
        simp [u₂, Matrix.mul_apply, Fin.sum_univ_two] at this
        omega
      have hdet : k.1 0 0 * k.1 0 0 = 1 := by
        have := k.2
        rw [Matrix.det_fin_two, h10, h01, ← h00] at this
        simpa using this
      have hsq : k.1 0 0 = 1 ∨ k.1 0 0 = -1 := by
        have : (k.1 0 0 - 1) * (k.1 0 0 + 1) = 0 := by linear_combination hdet
        rcases mul_eq_zero.mp this with h1 | h2
        · left; omega
        · right; omega
      have hk_eq : k = 1 ∨ k = -1 := by
        rcases hsq with h1 | h2
        · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, ← h00, h01, h10]
        · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h2, ← h00, h01, h10]
      rcases hk_eq with rfl | rfl
      · simp
      · have hneg : SpecialLinearGroup.map (Int.castRingHom ℂ)
            (-1 : SpecialLinearGroup (Fin 2) ℤ) = -1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [Subgroup.mem_comap, hneg, Subgroup.mem_center_iff]
        intro g
        simp)

/-- The action of `PSL(2, ℤ)` on `H3` obtained by restricting the `PSL(2, ℂ)` action. -/
noncomputable instance instMulActionPSL2ZH3 : MulAction PSL2Z H3 :=
  MulAction.compHom H3 psl2ZToPSL2C

/-- The topological quotient space `H3 / PSL(2, ℤ)`. -/
abbrev H3Quotient : Type := MulAction.orbitRel.Quotient PSL2Z H3

theorem main :
    ContractibleSpace H3Quotient ∧
    ∀ (n : ℕ) (x : H3Quotient), Subsingleton (HomotopyGroup.Pi n H3Quotient x) := by
  sorry

end OMA.S_mo_222571
