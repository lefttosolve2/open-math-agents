import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2
-- Credit: @meat-daemon-404

/-!
# Quadratic height-ball counting from Mordell-Weil, rank upper bound, and quadratic height coercivity

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2` (existence of a scale `B > 0` where
fewer than `B^(r+1)` rational points have naive logarithmic x-height at most `C * B^2`) to three
canonical hypotheses:

1. `H1` (Mordell-Weil finite generation): `E(ℚ)` is finitely generated as a `ℤ`-module.
2. `H2` (Higher-rank BSD upper bound): `Module.finrank ℤ E.Point ≤ r`.
3. `H3` (Quadratic coercivity of naive x-height on free subgroups, a consequence of positive
   definiteness of the Neron-Tate canonical height): for any `ℤ`-linearly independent family
   `v : Fin d → E.Point`, there exist `α > 0` and `β ≥ 0` such that
   `α * (n i)^2 - β ≤ Height.logHeight ((∑ j, n j • v j) + t).xRep` for all `n : Fin d → ℤ`,
   all torsion points `t`, and all `i : Fin d`.

In `main` we decompose `E(ℚ) ≃ₗ[ℤ] (Fin d → ℤ) × T` with `T` finite and `d = finrank ℤ E(ℚ) ≤ r`,
bound every free coordinate `|n i| ≤ K * B` via `H3`, count lattice points in `[-K*B, K*B]^d × T`,
and choose `B = (2 * K + 1)^d * |T| + 1` so that `S.card < B^(r+1)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

/-- Mordell-Weil finite generation of `E(ℚ)` for curves with analytic rank `r ≥ 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    Module.Finite ℤ E.Point

/-- Higher-rank BSD upper bound: algebraic rank is at most analytic order `r ≥ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    Module.finrank ℤ E.Point ≤ r

/-- Quadratic coercivity of the naive logarithmic x-height on free subgroups modulo torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℕ) (v : Fin d → E.Point),
    LinearIndependent ℤ v →
    ∃ (α β : ℝ), 0 < α ∧ 0 ≤ β ∧
      ∀ (n : Fin d → ℤ) (t : E.Point),
        (∃ m : ℤ, m ≠ 0 ∧ m • t = 0) →
        ∀ i : Fin d, α * (n i : ℝ) ^ 2 - β ≤
          Height.logHeight ((∑ j : Fin d, n j • v j) + t).xRep

lemma finite_int_quot_span {p : ℤ} (hp : p ≠ 0) :
    Finite (ℤ ⧸ (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ)) := by
  let φ : ℤ →+ ZMod p.natAbs := (Int.castRingHom (ZMod p.natAbs)).toAddMonoidHom
  have hne : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp⟩
  have hker : φ.ker = (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, φ,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  have hinj : Function.Injective (QuotientAddGroup.lift _ φ (fun x hx => by
      have : x ∈ φ.ker := hker.symm ▸ hx
      exact this)) := by
    intro a b hab
    refine QuotientAddGroup.induction_on a (fun x => QuotientAddGroup.induction_on b (fun y => ?_)) hab
    intro hxy
    simp only [QuotientAddGroup.lift_mk] at hxy
    rw [QuotientAddGroup.eq]
    have hmem : -x + y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_add, map_neg, hxy, neg_add_cancel]
    exact hker ▸ hmem
  exact Finite.of_injective _ hinj

lemma abs_le_of_sq_le_sq {n : ℤ} {M : ℕ} (h : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2) :
    -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) := by
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h1 : -(M : ℝ) ≤ (n : ℝ) := by nlinarith
  have h2 : (n : ℝ) ≤ (M : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H2 := by
  classical
  intro hmw hub hcoerc E _ L r hL hr hord C hC
  have : Module.Finite ℤ E.Point := hmw E L r hL hr hord
  have hrank : Module.finrank ℤ E.Point ≤ r := hub E L r hL hr hord
  obtain ⟨d, ι, hι, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := E.Point)
  let T := DirectSum ι (fun i => ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ)) :=
      fun i => finite_int_quot_span (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
      (DFinsupp.equivFunOnFintype).symm
  let : Fintype T := Fintype.ofFinite T
  let eqv' : E.Point ≃ₗ[ℤ] (Fin d → ℤ) × T :=
    eqv.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).prodCongr (LinearEquiv.refl ℤ T))
  let v : Fin d → E.Point := fun j => eqv'.symm (Pi.single j (1 : ℤ), 0)
  have hv_lin : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : (eqv' (∑ j : Fin d, g j • v j)).1 i = 0 := by
      rw [hg, map_zero, Prod.fst_zero, Pi.zero_apply]
    have h2 : (eqv' (∑ j : Fin d, g j • v j)).1 i = g i := by
      simp only [map_sum, map_zsmul, v, eqv'.apply_symm_apply, Prod.fst_sum, Prod.smul_fst,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact h2.symm.trans h1
  have hfinrank : d ≤ Module.finrank ℤ E.Point := by
    simpa [Fintype.card_fin] using hv_lin.fintype_card_le_finrank
  have hdr : d ≤ r := le_trans hfinrank hrank
  obtain ⟨α, β, hα, hβ, hbound⟩ := hcoerc E d v hv_lin
  let K : ℕ := Nat.ceil (Real.sqrt ((C + β) / α)) + 1
  have hK_sq : (C + β) / α ≤ (K : ℝ) ^ 2 := by
    have hnn : 0 ≤ (C + β) / α := div_nonneg (by linarith) (le_of_lt hα)
    have hle : Real.sqrt ((C + β) / α) ≤ (K : ℝ) := by
      have h1 : Real.sqrt ((C + β) / α) ≤ (Nat.ceil (Real.sqrt ((C + β) / α)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.sqrt ((C + β) / α)) : ℝ) ≤ (K : ℝ) := by
        simp only [K, Nat.cast_add, Nat.cast_one]
        linarith
      exact le_trans h1 h2
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((C + β) / α)]) hle
    rwa [Real.sq_sqrt hnn] at hsq
  let B : ℕ := (2 * K + 1) ^ d * Fintype.card T + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  refine ⟨B, hB_pos, fun S hS => ?_⟩
  let box : Finset ℤ := Finset.Icc (-(K * B : ℤ)) (K * B : ℤ)
  let target : Finset ((Fin d → ℤ) × T) :=
    (Fintype.piFinset (fun _ : Fin d => box)) ×ˢ (Finset.univ : Finset T)
  have hmaps : ∀ P ∈ S, eqv' P ∈ target := by
    intro P hP
    rw [Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, Finset.mem_univ _⟩
    let n : Fin d → ℤ := (eqv' P).1
    let t : E.Point := eqv'.symm (0, (eqv' P).2)
    have hP_eq : P = (∑ j : Fin d, n j • v j) + t := by
      apply eqv'.injective
      apply Prod.ext
      · simp only [map_add, map_sum, map_zsmul, v, t, eqv'.apply_symm_apply, Prod.fst_add,
          Prod.fst_sum, Prod.smul_fst, add_zero]
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, n]
      · simp only [map_add, map_sum, map_zsmul, v, t, eqv'.apply_symm_apply, Prod.snd_add,
          Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
    have ht_tors : ∃ m : ℤ, m ≠ 0 ∧ m • t = 0 := by
      have hord : 0 < addOrderOf (eqv' P).2 := (isOfFinAddOrder_of_finite (eqv' P).2).addOrderOf_pos
      refine ⟨(addOrderOf (eqv' P).2 : ℤ), Int.natCast_ne_zero.mpr hord.ne', ?_⟩
      apply eqv'.injective
      rw [map_zsmul, map_zero]
      apply Prod.ext
      · simp [t]
      · change (addOrderOf (eqv' P).2 : ℤ) • (eqv' t).2 = 0
        simp only [t, eqv'.apply_symm_apply]
        rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
    have hlow := hbound n t ht_tors i
    rw [← hP_eq] at hlow
    have hhigh := hS P hP
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hBsq : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have hα_mul : α * (n i : ℝ) ^ 2 ≤ (C + β) * (B : ℝ) ^ 2 := by nlinarith
    have hnsq : (n i : ℝ) ^ 2 ≤ ((K * B : ℕ) : ℝ) ^ 2 := by
      have hdiv : (n i : ℝ) ^ 2 ≤ ((C + β) / α) * (B : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα]
        linarith
      have hmul : ((C + β) / α) * (B : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _)
      have heq : ((K * B : ℕ) : ℝ) ^ 2 = (K : ℝ) ^ 2 * (B : ℝ) ^ 2 := by
        push_cast
        ring
      linarith
    have habs := abs_le_of_sq_le_sq hnsq
    rw [Finset.mem_Icc]
    simpa [Nat.cast_mul] using habs
  have hcard_le : S.card ≤ target.card :=
    Finset.card_le_card_of_injOn (fun P => eqv' P) (fun P hP => hmaps P hP)
      (fun P _ Q _ h => eqv'.injective h)
  have hbox_card : box.card = 2 * K * B + 1 := by
    simp only [box, Int.card_Icc]
    have hKB : (0 : ℤ) ≤ (K : ℤ) * (B : ℤ) := by positivity
    have h2 : (K : ℤ) * (B : ℤ) + 1 - -((K : ℤ) * (B : ℤ)) = ((2 * K * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2, Int.toNat_natCast]
  have hbox_le : box.card ≤ (2 * K + 1) * B := by
    rw [hbox_card]
    have : 1 ≤ B := hB_pos
    nlinarith
  have htarget_card : target.card ≤ (2 * K + 1) ^ d * Fintype.card T * B ^ d := by
    rw [Finset.card_product, Fintype.card_piFinset_const, Finset.card_univ]
    have hpow : box.card ^ d ≤ ((2 * K + 1) * B) ^ d := Nat.pow_le_pow_left hbox_le d
    rw [mul_pow] at hpow
    calc box.card ^ d * Fintype.card T
        ≤ (2 * K + 1) ^ d * B ^ d * Fintype.card T := Nat.mul_le_mul_right _ hpow
      _ = (2 * K + 1) ^ d * Fintype.card T * B ^ d := by ring
  have hBpow : B ^ d ≤ B ^ r := Nat.pow_le_pow_right hB_pos hdr
  have hfinal : target.card ≤ (B - 1) * B ^ r := by
    have hcoeff : (2 * K + 1) ^ d * Fintype.card T = B - 1 := by omega
    calc target.card
        ≤ (2 * K + 1) ^ d * Fintype.card T * B ^ d := htarget_card
      _ = (B - 1) * B ^ d := by rw [hcoeff]
      _ ≤ (B - 1) * B ^ r := Nat.mul_le_mul_left _ hBpow
  have hlt : (B - 1) * B ^ r < B ^ (r + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hB_pos)
  exact lt_of_le_of_lt (le_trans hcard_le hfinal) hlt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1
