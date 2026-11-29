import OMAStatements.S_mo_354861
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Inseparable field extensions of degree p and linear independence

Proof of `mo-354861`: for a prime `p`, fields `F ⊆ K` of characteristic `p`,
an element `a ∈ F` that is not a `p`-th power in `F`, and `x ∈ K` with `x^p = a`,
the elements `1, (x - 1)^(p - 1), ..., (x^(p - 1) - 1)^(p - 1)` are `F`-linearly
independent.

## Proof outline
1. Since `a` is not a `p`-th power in `F` of characteristic `p`, `a` is transcendental
   over `ZMod p` (otherwise `ZMod p[a]` would be a finite integral domain of
   characteristic `p`, where Frobenius is surjective).
2. The polynomial `X^p - a` is irreducible over `F`, so `1, x, ..., x^(p - 1)` are
   `F`-linearly independent.
3. In characteristic `p`, `(t - 1)^(p - 1) = ∑_{j < p} t^j`. Expressing
   `(x^i - 1)^(p - 1)` in the basis `1, x, ..., x^(p - 1)` yields a `p × p` matrix
   `M(a)` obtained by evaluating a polynomial matrix `M(X) ∈ M_p((ZMod p)[X])` at `a`.
4. At `X = 0`, the only permutation contributing a nonzero term to `det M(0)` is the
   identity, so `det M(0) = 1 ≠ 0`. Hence `det M(X) ≠ 0`, so `det M(a) ≠ 0` by (1),
   giving the desired linear independence.
-/

namespace OMA.Mo354861

open Polynomial Matrix

private lemma aeval_ne_zero_of_not_pow {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] {a : F} (ha : ∀ b : F, b ^ p ≠ a) {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    Polynomial.aeval a P ≠ 0 := by
  let : Algebra (ZMod p) F := ZMod.algebra F p
  intro hzero
  have hint : IsIntegral (ZMod p) a :=
    isAlgebraic_iff_isIntegral.mp ⟨P, hP, hzero⟩
  let S : Subalgebra (ZMod p) F := Algebra.adjoin (ZMod p) {a}
  have : Module.Finite (ZMod p) S := Algebra.finite_adjoin_simple_of_isIntegral hint
  have : Finite S := Module.finite_of_finite (ZMod p)
  have hinj : Function.Injective (fun y : S => y ^ p) := by
    intro y₁ y₂ h
    apply Subtype.ext
    have hsub : ((y₁ : F) - (y₂ : F)) ^ p = 0 := by
      rw [sub_pow_char]
      have hval : (y₁ : F) ^ p = (y₂ : F) ^ p := congrArg Subtype.val h
      exact sub_eq_zero.mpr hval
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hsurj : Function.Surjective (fun y : S => y ^ p) := Finite.surjective_of_injective hinj
  obtain ⟨b, hb⟩ := hsurj ⟨a, Algebra.subset_adjoin rfl⟩
  exact ha b (congrArg Subtype.val hb)

private lemma coeff_sub_C_pow_pred {K : Type*} [Field K] (x : K) :
    ∀ n : ℕ, 1 ≤ n → ((X - C x) ^ n).coeff (n - 1) = -(n : K) * x := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [show k + 1 + 1 - 1 = k + 1 from rfl, pow_succ, coeff_mul_X_sub_C]
      have hlead : ((X - C x) ^ (k + 1)).coeff (k + 1) = 1 := by
        have hmonic : ((X - C x) ^ (k + 1)).Monic := (monic_X_sub_C x).pow (k + 1)
        have hdeg : ((X - C x) ^ (k + 1)).natDegree = k + 1 := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        simpa [hdeg] using hmonic.coeff_natDegree
      have ih' : ((X - C x) ^ (k + 1)).coeff k = -((k + 1 : ℕ) : K) * x := by
        simpa using ih hk
      rw [hlead, ih']
      push_cast
      ring

private lemma irreducible_X_pow_sub_C {p : ℕ} [hp : Fact p.Prime] {F K : Type*} [Field F] [Field K]
    [CharP F p] [Algebra F K] {a : F} {x : K}
    (ha : ∀ b : F, b ^ p ≠ a) (hx : x ^ p = algebraMap F K a) :
    Irreducible (X ^ p - C a : Polynomial F) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  set f : Polynomial F := X ^ p - C a
  have hf_monic : f.Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hf_deg : f.natDegree = p := natDegree_X_pow_sub_C
  have hf_map : f.map (algebraMap F K) = (X - C x) ^ p := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hx, sub_pow_char, C_pow]
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    exact hp.out.ne_zero (hf_deg.symm.trans hdeg0)
  · intro g h hgh
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hg_nu, hh_nu⟩
    have hf_ne : f ≠ 0 := hf_monic.ne_zero
    have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf_ne)
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have h0' : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      exact hg_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg_ne, h0']; rfl))
    have hh_pos : 0 < h.natDegree := by
      by_contra h0
      have h0' : h.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      exact hh_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh_ne, h0']; rfl))
    have hsum : g.natDegree + h.natDegree = p := by
      rw [← natDegree_mul hg_ne hh_ne, ← hgh, hf_deg]
    let g₁ : Polynomial F := C g.leadingCoeff⁻¹ * g
    have hg₁_monic : g₁.Monic := monic_mul_leadingCoeff_inv hg_ne |> fun hm => by
      simpa [g₁, mul_comm] using hm
    have hg₁_deg : g₁.natDegree = g.natDegree := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg_ne))]
    have hg₁_dvd : g₁ ∣ f := by
      refine ⟨C g.leadingCoeff * h, ?_⟩
      rw [hgh]
      calc g * h = (C g.leadingCoeff⁻¹ * C g.leadingCoeff) * g * h := by
            rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg_ne), C_1, one_mul]
        _ = g₁ * (C g.leadingCoeff * h) := by
            simp only [g₁]; ring
    have hg₁_map_dvd : g₁.map (algebraMap F K) ∣ (X - C x) ^ p := by
      rw [← hf_map]
      exact Polynomial.map_dvd (algebraMap F K) hg₁_dvd
    have hprime : Prime (X - C x : Polynomial K) := (irreducible_X_sub_C x).prime
    obtain ⟨d, -, hassoc⟩ := (dvd_prime_pow hprime p).mp hg₁_map_dvd
    have hg₁_map_monic : (g₁.map (algebraMap F K)).Monic := hg₁_monic.map (algebraMap F K)
    have hd_monic : ((X - C x : Polynomial K) ^ d).Monic := (monic_X_sub_C x).pow d
    have hg₁_eq : g₁.map (algebraMap F K) = (X - C x) ^ d :=
      eq_of_monic_of_associated hg₁_map_monic hd_monic hassoc
    have hd_eq : d = g.natDegree := by
      have h1 : (g₁.map (algebraMap F K)).natDegree = g.natDegree := by
        rw [hg₁_monic.natDegree_map, hg₁_deg]
      have h2 : ((X - C x : Polynomial K) ^ d).natDegree = d := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [← h2, ← hg₁_eq, h1]
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < p := by omega
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff (d - 1)) hg₁_eq
    rw [coeff_map, coeff_sub_C_pow_pred x d hd_pos] at hcoeff
    have hd_ne : (d : F) ≠ 0 := by
      intro hd0
      have hdvd_p : p ∣ d := (CharP.cast_eq_zero_iff F p d).mp hd0
      exact absurd (Nat.le_of_dvd (by omega) hdvd_p) (by omega)
    let b : F := (-(d : F))⁻¹ * g₁.coeff (d - 1)
    have hbx : algebraMap F K b = x := by
      simp only [b, map_mul, map_inv₀, map_neg, map_natCast, hcoeff]
      have hdK : (d : K) ≠ 0 := by
        have := (algebraMap F K).injective.ne hd_ne
        simpa using this
      field_simp [hdK]
    have hba : b ^ p = a := by
      apply (algebraMap F K).injective
      rw [map_pow, hbx, hx]
    exact ha b hba

private lemma linearIndependent_pow_fin {p : ℕ} [hp : Fact p.Prime] {F K : Type*} [Field F] [Field K]
    [CharP F p] [Algebra F K] {a : F} {x : K}
    (ha : ∀ b : F, b ^ p ≠ a) (hx : x ^ p = algebraMap F K a) :
    LinearIndependent F (fun i : Fin p => x ^ i.val) := by
  have hirr : Irreducible (X ^ p - C a : Polynomial F) := irreducible_X_pow_sub_C ha hx
  have hf_monic : (X ^ p - C a : Polynomial F).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hf_eval : aeval x (X ^ p - C a : Polynomial F) = 0 := by
    simp [hx]
  have hmin : minpoly F x = X ^ p - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hf_eval hf_monic).symm
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Polynomial F := ∑ i : Fin p, C (c i) * X ^ i.val
  have hP_eval : aeval x P = 0 := by
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    simpa [Algebra.smul_def] using hc
  have hP_zero : P = 0 := by
    by_contra hP
    have hdvd : X ^ p - C a ∣ P := by
      rw [← hmin]
      exact minpoly.dvd F x hP_eval
    have hle : p ≤ P.natDegree := by
      have := natDegree_le_of_dvd hdvd hP
      rwa [natDegree_X_pow_sub_C] at this
    have hcoeff : P.coeff P.natDegree = 0 := by
      generalize hd : P.natDegree = d
      have hle' : p ≤ d := hd ▸ hle
      simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : d ≠ i.val := by omega
      simp [hne]
    exact leadingCoeff_ne_zero.mpr hP hcoeff
  intro i
  have hci := congrArg (fun q : Polynomial F => q.coeff i.val) hP_zero
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hci
  rw [Finset.sum_eq_single i] at hci
  · simpa using hci
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sub_one_pow_pred {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (t : K) : (t - 1) ^ (p - 1) = ∑ j : Fin p, t ^ j.val := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hpoly : ((X - 1 : Polynomial (ZMod p)) ^ (p - 1)) =
      ∑ j ∈ Finset.range p, (X : Polynomial (ZMod p)) ^ j := by
    have hmul : (X - 1 : Polynomial (ZMod p)) * (X - 1) ^ (p - 1) =
        (X - 1) * ∑ j ∈ Finset.range p, X ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, sub_pow_char, one_pow,
        mul_comm (X - 1), geom_sum_mul]
    have hne : (X - 1 : Polynomial (ZMod p)) ≠ 0 := X_sub_C_ne_zero 1
    exact mul_left_cancel₀ hne hmul
  have heval := congrArg (Polynomial.aeval t) hpoly
  simp only [map_pow, map_sub, aeval_X, map_one, map_sum] at heval
  rw [heval, Fin.sum_univ_eq_sum_range (fun j => t ^ j) p]

private def qIdx {p : ℕ} (i r : Fin p) : ℕ :=
  (i.val * ((i.val : ZMod p)⁻¹ * (r.val : ZMod p)).val) / p

private noncomputable def matPoly (p : ℕ) : Matrix (Fin p) (Fin p) (Polynomial (ZMod p)) :=
  Matrix.of fun i r =>
    if i.val = 0 then (if r.val = 0 then 1 else 0) else X ^ qIdx i r

private lemma matPoly_det_eval_zero {p : ℕ} [hp : Fact p.Prime] :
    Polynomial.eval 0 (matPoly p).det = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hmap : Polynomial.eval 0 (matPoly p).det =
      ((matPoly p).map (Polynomial.evalRingHom 0)).det := by
    simpa [Polynomial.coe_evalRingHom] using
      RingHom.map_det (Polynomial.evalRingHom (0 : ZMod p)) (matPoly p)
  rw [hmap, ← Matrix.det_transpose, Matrix.det_apply]
  have hdiag : ∀ i : Fin p,
      ((matPoly p).map (Polynomial.evalRingHom 0)) i i = 1 := by
    intro i
    simp only [Matrix.map_apply, matPoly, Matrix.of_apply, Polynomial.coe_evalRingHom]
    split_ifs with hi
    · simp
    · have hi_ne : (i.val : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ i.val := (ZMod.natCast_eq_zero_iff i.val p).mp h0
        exact hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
      have hq0 : qIdx i i = 0 := by
        unfold qIdx
        rw [inv_mul_cancel₀ hi_ne, ZMod.val_one, mul_one]
        exact Nat.div_eq_of_lt i.isLt
      simp [hq0]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
  · simp only [Matrix.transpose_apply, Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
      hdiag, Finset.prod_const_one]
  · intro σ _ hσ
    by_contra hterm
    have hprod_ne : ∀ i : Fin p,
        ((matPoly p).map (Polynomial.evalRingHom 0)) i (σ i) ≠ 0 := by
      intro i hi0
      apply hterm
      have hprod0 : ∏ j : Fin p, (((matPoly p).map (Polynomial.evalRingHom 0))ᵀ) (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi0
      rw [hprod0, smul_zero]
    have hσ0 : σ ⟨0, hp.out.pos⟩ = ⟨0, hp.out.pos⟩ := by
      have h0 := hprod_ne ⟨0, hp.out.pos⟩
      simp only [Matrix.map_apply, matPoly, Matrix.of_apply, Polynomial.coe_evalRingHom,
        ↓reduceIte] at h0
      split_ifs at h0 with hval
      · exact Fin.ext hval
      · exact absurd Polynomial.eval_zero h0
    have hle : ∀ i : Fin p, i.val ≤ (σ i).val := by
      intro i
      by_cases hi : i.val = 0
      · omega
      · have hσi_ne : (σ i).val ≠ 0 := by
          intro h0
          have hσi_eq : σ i = ⟨0, hp.out.pos⟩ := Fin.ext h0
          have : i = ⟨0, hp.out.pos⟩ := σ.injective (hσi_eq.trans hσ0.symm)
          exact hi (congrArg Fin.val this)
        have hnz := hprod_ne i
        simp only [Matrix.map_apply, matPoly, Matrix.of_apply, Polynomial.coe_evalRingHom,
          hi, ↓reduceIte, eval_pow, eval_X] at hnz
        have hq0 : qIdx i (σ i) = 0 := by
          by_contra hq
          exact hnz (zero_pow hq)
        set k : ℕ := ((i.val : ZMod p)⁻¹ * ((σ i).val : ZMod p)).val
        have hik_lt : i.val * k < p := by
          by_contra hge
          push Not at hge
          have hpos : 0 < (i.val * k) / p := Nat.div_pos hge hp.out.pos
          exact absurd hq0 (Nat.ne_of_gt hpos)
        have hi_ne : (i.val : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ i.val := (ZMod.natCast_eq_zero_iff i.val p).mp h0
          exact hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
        have hmod : ((i.val * k : ℕ) : ZMod p) = ((σ i).val : ZMod p) := by
          push_cast
          simp only [k, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hi_ne]
        have heq : i.val * k = (σ i).val := by
          have h1 : (i.val * k) % p = (σ i).val % p :=
            (ZMod.natCast_eq_natCast_iff' (i.val * k) (σ i).val p).mp hmod
          rwa [Nat.mod_eq_of_lt hik_lt, Nat.mod_eq_of_lt (σ i).isLt] at h1
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', mul_zero] at heq
          exact hσi_ne heq.symm
        calc i.val = i.val * 1 := (mul_one _).symm
          _ ≤ i.val * k := Nat.mul_le_mul_left i.val hk_pos
          _ = (σ i).val := heq
    have hsum_eq : ∑ i : Fin p, (σ i).val = ∑ i : Fin p, i.val :=
      Equiv.sum_comp σ (fun i : Fin p => i.val)
    have hall_eq : ∀ i : Fin p, i.val = (σ i).val := fun i =>
      (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum_eq.symm i (Finset.mem_univ i)
    exact hσ (Equiv.ext fun i => Fin.ext (hall_eq i).symm)
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma vec_eq_sum_matPoly {p : ℕ} [hp : Fact p.Prime] {F K : Type*} [Field F] [Field K]
    [CharP F p] [Algebra F K] {a : F} {x : K}
    (hx : x ^ p = algebraMap F K a) (i : Fin p) :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    (if i.val = 0 then (1 : K) else (x ^ i.val - 1) ^ (p - 1)) =
      ∑ r : Fin p, (Polynomial.aeval a (matPoly p i r)) • x ^ r.val := by
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, matPoly, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, hp.out.pos⟩ : Fin p)]
    · simp
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [hr0]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  · simp only [hi, ↓reduceIte, matPoly, Matrix.of_apply, map_pow, aeval_X]
    rw [sub_one_pow_pred (x ^ i.val)]
    have hi_ne : (i.val : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ i.val := (ZMod.natCast_eq_zero_iff i.val p).mp h0
      exact hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    let e : Fin p ≃ Fin p :=
      { toFun := fun r => ⟨((i.val : ZMod p)⁻¹ * (r.val : ZMod p)).val, ZMod.val_lt _⟩
        invFun := fun j => ⟨((i.val : ZMod p) * (j.val : ZMod p)).val, ZMod.val_lt _⟩
        left_inv := fun r => by
          apply Fin.ext
          simp only [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hi_ne]
          exact ZMod.val_natCast_of_lt r.isLt
        right_inv := fun j => by
          apply Fin.ext
          simp only [ZMod.natCast_zmod_val, inv_mul_cancel_left₀ hi_ne]
          exact ZMod.val_natCast_of_lt j.isLt }
    rw [← Equiv.sum_comp e (fun j : Fin p => (x ^ i.val) ^ j.val)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pow_mul]
    have hmod : (i.val * (e r).val) % p = r.val := by
      have hz : ((i.val * (e r).val : ℕ) : ZMod p) = (r.val : ZMod p) := by
        push_cast
        simp only [e, Equiv.coe_fn_mk, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hi_ne]
      have h1 : (i.val * (e r).val) % p = r.val % p :=
        (ZMod.natCast_eq_natCast_iff' (i.val * (e r).val) r.val p).mp hz
      rwa [Nat.mod_eq_of_lt r.isLt] at h1
    have hdiv : i.val * (e r).val = p * qIdx i r + r.val := by
      rw [← hmod]
      exact (Nat.div_add_mod (i.val * (e r).val) p).symm
    rw [hdiv, pow_add, pow_mul, hx, Algebra.smul_def, map_pow]

end OMA.Mo354861

theorem OMA.solution : type_of% @OMA.S_mo_354861.main := by
  open Matrix in
  intro p hp F K _ _ _ _ a x ha hx
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hdet_ne_poly : (OMA.Mo354861.matPoly p).det ≠ 0 := by
    intro h0
    have := OMA.Mo354861.matPoly_det_eval_zero (p := p)
    rw [h0, Polynomial.eval_zero] at this
    exact zero_ne_one this
  have hdet_ne : Polynomial.aeval a (OMA.Mo354861.matPoly p).det ≠ 0 :=
    OMA.Mo354861.aeval_ne_zero_of_not_pow ha hdet_ne_poly
  let M : Matrix (Fin p) (Fin p) F :=
    (OMA.Mo354861.matPoly p).map (Polynomial.aeval a : Polynomial (ZMod p) →ₐ[ZMod p] F).toRingHom
  have hM_det : M.det ≠ 0 := by
    have hmap : M.det = Polynomial.aeval a (OMA.Mo354861.matPoly p).det := by
      simpa [M] using
        (RingHom.map_det (Polynomial.aeval a : Polynomial (ZMod p) →ₐ[ZMod p] F).toRingHom
          (OMA.Mo354861.matPoly p)).symm
    rw [hmap]
    exact hdet_ne
  have hw : LinearIndependent F (fun r : Fin p => x ^ r.val) :=
    OMA.Mo354861.linearIndependent_pow_fin ha hx
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ r : Fin p, (∑ i : Fin p, c i * M i r) • x ^ r.val = 0 := by
    have hrew : ∑ i : Fin p, c i • (if i.val = 0 then (1 : K) else (x ^ i.val - 1) ^ (p - 1)) =
        ∑ i : Fin p, ∑ r : Fin p, (c i * M i r) • x ^ r.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OMA.Mo354861.vec_eq_sum_matPoly hx i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [M, smul_smul]
    rw [hrew, Finset.sum_comm] at hc
    simpa [Finset.sum_smul] using hc
  have hmul : Mᵀ.mulVec c = 0 := by
    ext r
    have hr := (Fintype.linearIndependent_iff.mp hw) (fun r => ∑ i : Fin p, c i * M i r) hc' r
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
  have hdet_T : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hM_det
  have hzero : c = 0 := by
    calc c = (1 : Matrix (Fin p) (Fin p) F).mulVec c := (Matrix.one_mulVec c).symm
      _ = (Mᵀ⁻¹ * Mᵀ).mulVec c := by rw [Matrix.nonsing_inv_mul Mᵀ hdet_T]
      _ = Mᵀ⁻¹.mulVec (Mᵀ.mulVec c) := (Matrix.mulVec_mulVec c Mᵀ⁻¹ Mᵀ).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro i
  exact congrFun hzero i
