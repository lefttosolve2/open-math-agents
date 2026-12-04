import OMAStatements.S_mo_336319
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-336319`: Commutator space of regular nilpotent `(e, e)` in `sl₂(ℂ) × sl₂(ℂ)`

We prove both parts for `L = sl₂(ℂ)` and `e = E₁₂`:

1. Direct `2 × 2` matrix computation with `trace x = 0` shows that `⁅e, x⁆ = 0` iff `x = a • e`,
   so the centralizer of `(e, e)` in `L × L` is exactly `{(a • e, b • e) | a, b ∈ ℂ}`.
2. Let `h = diag(1, -1) ∈ sl₂(ℂ)` satisfy `⁅h, e⁆ = 2 • e`. For any faithful representation
   `ρ : L × L →ₗ⁅ℂ⁆ End_ℂ(V)`, the derivation `D T = ρ(h, h) * T - T * ρ(h, h)` satisfies
   `D(ρ(e, 0)) = 2 • ρ(e, 0)` and `D(ρ(e, e)^k) = (2k) • ρ(e, e)^k` for all `k : ℕ`. If
   `ρ(e, 0) = p(ρ(e, e))`, applying `∏_{k ∈ range (deg p + 2) \ {1}} (D - 2k • id)` annihilates
   all `k ≠ 1` terms while scaling `ρ(e, 0) - c₁ • ρ(e, e)` by a nonzero constant, forcing
   `ρ(e, 0) = ρ(c₁ • e, c₁ • e)`, which contradicts injectivity of `ρ` since `e ≠ 0`.
-/

namespace OMA.S_mo_336319.ProofAux

open OMA.S_mo_336319

private noncomputable def hEl : L :=
  ⟨!![(1 : ℂ), 0; 0, -1], by
    show Matrix.trace !![(1 : ℂ), 0; 0, -1] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private lemma e_val_00 : e.1 0 0 = 0 := by
  rw [e, LieAlgebra.SpecialLinear.val_single]
  simp

private lemma e_val_01 : e.1 0 1 = 1 := by
  rw [e, LieAlgebra.SpecialLinear.val_single]
  simp

private lemma e_val_10 : e.1 1 0 = 0 := by
  rw [e, LieAlgebra.SpecialLinear.val_single]
  simp

private lemma e_val_11 : e.1 1 1 = 0 := by
  rw [e, LieAlgebra.SpecialLinear.val_single]
  simp

private lemma e_ne_zero : e ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : L => x.1 0 1) h0
  simp [e_val_01] at h1

private lemma lie_hEl_e : ⁅hEl, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  ext i j
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  (fin_cases i <;> fin_cases j <;>
    simp [hEl, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Matrix.smul_apply, SetLike.val_smul, smul_eq_mul,
      Fin.sum_univ_two, e_val_00, e_val_01, e_val_10, e_val_11])
  norm_num

private lemma centralizer_e (x : L) : ⁅e, x⁆ = 0 ↔ ∃ a : ℂ, x = a • e := by
  constructor
  · intro hcomm
    have htr : x.1 0 0 + x.1 1 1 = 0 := by
      have ht : Matrix.trace x.1 = 0 := x.2
      simpa [Matrix.trace, Fin.sum_univ_two] using ht
    have h00 : (e.1 * x.1 - x.1 * e.1) 0 0 = 0 := congrArg (fun z : L => z.1 0 0) hcomm
    have h01 : (e.1 * x.1 - x.1 * e.1) 0 1 = 0 := congrArg (fun z : L => z.1 0 1) hcomm
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      e_val_00, e_val_01, e_val_10, e_val_11, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, sub_zero] at h00 h01
    have hx00 : x.1 0 0 = 0 := by
      have hsum : (2 : ℂ) * x.1 0 0 = 0 := by linear_combination htr - h01
      exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
    have hx11 : x.1 1 1 = 0 := by linear_combination htr - hx00
    refine ⟨x.1 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, SetLike.val_smul,
        e_val_00, e_val_01, e_val_10, e_val_11, hx00, hx11, h00]
  · rintro ⟨a, rfl⟩
    rw [lie_smul, lie_self, smul_zero]

private lemma aeval_end_eigen {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D : Module.End ℂ E) (q : Polynomial ℂ) (c : ℂ) (v : E) (hv : D v = c • v) :
    Polynomial.aeval D q v = q.eval c • v := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ih₁, ih₂]
  | monomial n a =>
      have hpow : ∀ k : ℕ, (D ^ k) v = c ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, ← pow_succ]
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Module.End.mul_apply, Module.algebraMap_end_apply, hpow, smul_smul]

private lemma deriv_pow_eigen {E : Type*} [Ring E] [Algebra ℂ E]
    (H A : E) (hHA : H * A - A * H = (2 : ℂ) • A) :
    ∀ k : ℕ, H * A ^ k - A ^ k * H = (2 * (k : ℂ)) • A ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := deriv_pow_eigen H A hHA k
      calc
        H * A ^ (k + 1) - A ^ (k + 1) * H
            = (H * A ^ k - A ^ k * H) * A + A ^ k * (H * A - A * H) := by
              rw [pow_succ]
              noncomm_ring
        _ = ((2 * (k : ℂ)) • A ^ k) * A + A ^ k * ((2 : ℂ) • A) := by
              rw [ih, hHA]
        _ = (2 * (k : ℂ)) • (A ^ k * A) + (2 : ℂ) • (A ^ k * A) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        _ = (2 * ((k + 1 : ℕ) : ℂ)) • A ^ (k + 1) := by
              rw [← add_smul, ← pow_succ, Nat.cast_add, Nat.cast_one]
              congr 1
              ring

lemma main_proof :
    (∀ y : L × L, ⁅((e, e) : L × L), y⁆ = 0 ↔ ∃ a b : ℂ, y = (a • e, b • e)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule (L × L) V]
      [LieModule ℂ (L × L) V],
      Function.Injective (LieModule.toEnd ℂ (L × L) V) →
      LieModule.toEnd ℂ (L × L) V (e, 0) ∉
        Algebra.adjoin ℂ {LieModule.toEnd ℂ (L × L) V (e, e)}) := by
  constructor
  · rintro ⟨y₁, y₂⟩
    constructor
    · intro h
      have h1 : ⁅e, y₁⁆ = 0 := congrArg Prod.fst h
      have h2 : ⁅e, y₂⁆ = 0 := congrArg Prod.snd h
      obtain ⟨a, rfl⟩ := (centralizer_e y₁).mp h1
      obtain ⟨b, rfl⟩ := (centralizer_e y₂).mp h2
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, h⟩
      have h1 : y₁ = a • e := congrArg Prod.fst h
      have h2 : y₂ = b • e := congrArg Prod.snd h
      rw [h1, h2]
      exact Prod.ext ((centralizer_e (a • e)).mpr ⟨a, rfl⟩) ((centralizer_e (b • e)).mpr ⟨b, rfl⟩)
  · intro V _ _ _ _ hinj hmem
    let ρ := LieModule.toEnd ℂ (L × L) V
    let H : Module.End ℂ V := ρ (hEl, hEl)
    let A : Module.End ℂ V := ρ (e, e)
    let B : Module.End ℂ V := ρ (e, 0)
    change B ∈ Algebra.adjoin ℂ {A} at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hmem
    obtain ⟨p, hp⟩ := hmem
    let D : Module.End ℂ (Module.End ℂ V) :=
      { toFun := fun T => H * T - T * H
        map_add' := fun T₁ T₂ => by simp only [mul_add, add_mul]; abel
        map_smul' := fun c T => by
          simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    have hHB : D B = (2 : ℂ) • B := by
      change H * B - B * H = (2 : ℂ) • B
      have hmap : ρ ⁅((hEl, hEl) : L × L), (e, 0)⁆ = H * B - B * H := by
        ext v
        simp only [ρ, H, B, LieModule.toEnd_apply_apply, LinearMap.sub_apply, Module.End.mul_apply]
        exact lie_lie ((hEl, hEl) : L × L) ((e, 0) : L × L) v
      rw [← hmap]
      have hlie : ⁅((hEl, hEl) : L × L), (e, 0)⁆ = (2 : ℂ) • ((e, 0) : L × L) := by
        apply Prod.ext
        · exact lie_hEl_e
        · change ⁅hEl, (0 : L)⁆ = (2 : ℂ) • (0 : L)
          simp
      rw [hlie, map_smul]
    have hHA : D A = (2 : ℂ) • A := by
      change H * A - A * H = (2 : ℂ) • A
      have hmap : ρ ⁅((hEl, hEl) : L × L), (e, e)⁆ = H * A - A * H := by
        ext v
        simp only [ρ, H, A, LieModule.toEnd_apply_apply, LinearMap.sub_apply, Module.End.mul_apply]
        exact lie_lie ((hEl, hEl) : L × L) ((e, e) : L × L) v
      rw [← hmap]
      have hlie : ⁅((hEl, hEl) : L × L), (e, e)⁆ = (2 : ℂ) • ((e, e) : L × L) :=
        Prod.ext lie_hEl_e lie_hEl_e
      rw [hlie, map_smul]
    let s : Finset ℕ := (Finset.range (p.natDegree + 2)).erase 1
    let q : Polynomial ℂ := ∏ k ∈ s, (Polynomial.X - Polynomial.C (2 * (k : ℂ)))
    have hB_sum : B = ∑ k ∈ Finset.range (p.natDegree + 2), p.coeff k • A ^ k := by
      rw [← hp]
      exact Polynomial.aeval_eq_sum_range' (by omega) A
    have h1mem : (1 : ℕ) ∈ Finset.range (p.natDegree + 2) := Finset.mem_range.mpr (by omega)
    have hdiff : B - p.coeff 1 • A = ∑ k ∈ s, p.coeff k • A ^ k := by
      have hsplit := Finset.add_sum_erase (Finset.range (p.natDegree + 2))
        (fun k => p.coeff k • A ^ k) h1mem
      rw [pow_one] at hsplit
      rw [hB_sum, ← hsplit]
      exact add_sub_cancel_left _ _
    have hD_diff : D (B - p.coeff 1 • A) = (2 : ℂ) • (B - p.coeff 1 • A) := by
      rw [map_sub, map_smul, hHB, hHA, smul_sub, smul_comm]
    have hlhs : Polynomial.aeval D q (B - p.coeff 1 • A) =
        q.eval (2 : ℂ) • (B - p.coeff 1 • A) :=
      aeval_end_eigen D q 2 (B - p.coeff 1 • A) hD_diff
    have hrhs : Polynomial.aeval D q (B - p.coeff 1 • A) = 0 := by
      rw [hdiff, map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [map_smul, aeval_end_eigen D q (2 * (k : ℂ)) (A ^ k) (deriv_pow_eigen H A hHA k)]
      have hq0 : q.eval (2 * (k : ℂ)) = 0 := by
        dsimp only [q]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hk ?_
        simp
      rw [hq0, zero_smul, smul_zero]
    have hq_ne : q.eval (2 : ℂ) ≠ 0 := by
      dsimp only [q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      intro h0
      have h2k : (2 : ℂ) * (k : ℂ) = (2 : ℂ) * 1 := by linear_combination -h0
      have hk1' : (k : ℂ) = (1 : ℂ) := mul_left_cancel₀ two_ne_zero h2k
      rw [← Nat.cast_one] at hk1'
      exact hk1 (Nat.cast_injective hk1')
    have hzero : B - p.coeff 1 • A = 0 := by
      have heq : q.eval (2 : ℂ) • (B - p.coeff 1 • A) = 0 := hlhs.symm.trans hrhs
      have hinv := congrArg ((q.eval (2 : ℂ))⁻¹ • ·) heq
      simpa [smul_smul, inv_mul_cancel₀ hq_ne] using hinv
    have hBA : ρ (e, 0) = ρ (p.coeff 1 • (e, e)) := by
      rw [map_smul]
      exact sub_eq_zero.mp hzero
    have hpair := hinj hBA
    have he1 : e = p.coeff 1 • e := congrArg Prod.fst hpair
    have he2 : (0 : L) = p.coeff 1 • e := congrArg Prod.snd hpair
    exact e_ne_zero (he1.trans he2.symm)

end OMA.S_mo_336319.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_336319.main :=
  OMA.S_mo_336319.ProofAux.main_proof
