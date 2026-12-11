import OMAStatements.S_mo_323003
import Mathlib

open Polynomial

/-! ### Complete constructive disproof of MO 323003 -/

namespace Mo323003Proof

open OMA.S_mo_323003

/-! #### Section 1: Nonzero MvPolynomial over ℂ has a nonvanishing point -/

private lemma exists_eval_ne_zero : ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ),
    P ≠ 0 → ∃ p : Fin n → ℂ, MvPolynomial.eval p P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h
    apply hP
    rw [MvPolynomial.eq_C_of_isEmpty P] at h ⊢
    rw [MvPolynomial.eval_C] at h
    rw [h, map_zero]
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q ≠ 0 := by
      intro h
      exact hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [Q] using h))
    have hLC : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨x, hx⟩ := exists_eval_ne_zero Q.leadingCoeff hLC
    let q : Polynomial ℂ := Q.map (MvPolynomial.eval x)
    have hq : q ≠ 0 := by
      intro h
      have hc := congrArg (fun r : Polynomial ℂ => r.coeff Q.natDegree) h
      simp [q, Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
      exact hx hc
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqc : q.eval c ≠ 0 := by
      intro h0
      exact hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))
    refine ⟨Fin.cons c x, ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c x) P = q.eval c := by
      simpa [Q, q] using (MvPolynomial.eval_eq_eval_mv_eval' x c P)
    rw [hev]
    exact hqc

/-! #### Section 2: Non-flatness criterion over R = ℂ[s, t] -/

private abbrev R2 := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev sR : R2 := MvPolynomial.X 0
private noncomputable abbrev tR : R2 := MvPolynomial.X 1

private noncomputable def embedS : Polynomial ℂ →ₐ[ℂ] R2 := Polynomial.aeval sR
private noncomputable def embedT : Polynomial ℂ →ₐ[ℂ] R2 := Polynomial.aeval tR

private noncomputable def toPolyPoly : R2 →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def fromPolyPolyRing : Polynomial (Polynomial ℂ) →+* R2 :=
  Polynomial.eval₂RingHom embedS.toRingHom tR

private lemma toPolyPoly_embedS (f : Polynomial ℂ) :
    toPolyPoly (embedS f) = Polynomial.C f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [embedS, toPolyPoly, sR]

private lemma toPolyPoly_embedT (g : Polynomial ℂ) :
    toPolyPoly (embedT g) = g.map (Polynomial.C : ℂ →+* Polynomial ℂ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [embedT, toPolyPoly, tR]

private lemma toPolyPoly_bijective : Function.Bijective toPolyPoly := by
  have hL : ∀ r : R2, fromPolyPolyRing (toPolyPoly r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a =>
      have h1 : toPolyPoly (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
        simp [toPolyPoly]
      rw [h1, fromPolyPolyRing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      simp [embedS]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i
      · change p * fromPolyPolyRing (toPolyPoly (MvPolynomial.X 0)) = p * MvPolynomial.X 0
        have h0 : toPolyPoly (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
          simp [toPolyPoly]
        rw [h0, fromPolyPolyRing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        simp [embedS, sR]
      · change p * fromPolyPolyRing (toPolyPoly (MvPolynomial.X 1)) = p * MvPolynomial.X 1
        have h1 : toPolyPoly (MvPolynomial.X 1) = Polynomial.X := by
          simp [toPolyPoly]
        rw [h1, fromPolyPolyRing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hR : ∀ P : Polynomial (Polynomial ℂ), toPolyPoly (fromPolyPolyRing P) = P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [fromPolyPolyRing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      change toPolyPoly (embedS a * tR ^ n) = Polynomial.monomial n a
      rw [map_mul, map_pow, toPolyPoly_embedS]
      have ht : toPolyPoly tR = Polynomial.X := by simp [toPolyPoly, tR]
      rw [ht, Polynomial.C_mul_X_pow_eq_monomial]
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

private lemma dvd_of_mul_eq_mul_s_t {f g : Polynomial ℂ} (hg : g ≠ 0)
    {r u : R2} (h : embedS f * r = embedT g * u) : embedS f ∣ u := by
  have hP : Polynomial.C f * toPolyPoly r =
      g.map (Polynomial.C : ℂ →+* Polynomial ℂ) * toPolyPoly u := by
    have := congrArg toPolyPoly h
    simpa [map_mul, toPolyPoly_embedS, toPolyPoly_embedT] using this
  let k := g.natTrailingDegree
  have hgk : g.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hg
  have hdvd : ∀ j : ℕ, f ∣ (toPolyPoly u).coeff j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hc := congrArg (fun A : Polynomial (Polynomial ℂ) => A.coeff (k + j)) hP
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (g.map (Polynomial.C : ℂ →+* Polynomial ℂ)).coeff a *
              (toPolyPoly u).coeff b) (k + j)] at hc
      have hmem : k ∈ Finset.range (k + j + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem] at hc
      have hkj : k + j - k = j := Nat.add_sub_cancel_left k j
      rw [hkj] at hc
      have hsum_dvd : f ∣ ∑ a ∈ (Finset.range (k + j + 1)).erase k,
          (g.map (Polynomial.C : ℂ →+* Polynomial ℂ)).coeff a *
            (toPolyPoly u).coeff (k + j - a) := by
        apply Finset.dvd_sum
        intro a ha
        have hne : a ≠ k := (Finset.mem_erase.mp ha).1
        by_cases hlt : a < k
        · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt,
              map_zero, zero_mul]
          exact dvd_zero f
        · have hgt : k < a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have ha_lt : a < k + j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
          have hbj : k + j - a < j := by omega
          exact dvd_mul_of_dvd_right (ih (k + j - a) hbj) _
      have hterm_dvd : f ∣ (g.map (Polynomial.C : ℂ →+* Polynomial ℂ)).coeff k *
          (toPolyPoly u).coeff j := by
        have h1 : f ∣ f * (toPolyPoly r).coeff (k + j) := dvd_mul_right f _
        rw [hc] at h1
        exact (dvd_add_left hsum_dvd).mp h1
      rw [Polynomial.coeff_map] at hterm_dvd
      obtain ⟨w, hw⟩ := hterm_dvd
      refine ⟨Polynomial.C (g.coeff k)⁻¹ * w, ?_⟩
      have := congrArg (fun p => Polynomial.C (g.coeff k)⁻¹ * p) hw
      have h1 : (toPolyPoly u).coeff j = Polynomial.C (g.coeff k)⁻¹ * f * w := by
        simpa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hgk] using this
      rw [h1]; ring
  let q : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ (toPolyPoly u).support, Polynomial.monomial j (Classical.choose (hdvd j))
  have hq : Polynomial.C f * q = toPolyPoly u := by
    ext j
    rw [Polynomial.coeff_C_mul]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ∈ (toPolyPoly u).support
    · rw [Finset.sum_eq_single j]
      · simp [(Classical.choose_spec (hdvd j)).symm]
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd hj h
    · rw [Polynomial.notMem_support_iff.mp hj]
      rw [Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hbj : b ≠ j := fun h => hj (h ▸ hb)
        simp [hbj]
  obtain ⟨v, hv⟩ := toPolyPoly_bijective.2 q
  refine ⟨v, toPolyPoly_bijective.1 ?_⟩
  rw [map_mul, toPolyPoly_embedS, hv, hq]

private lemma not_flat_of_coprime_annihilator {A : Type*} [CommRing A] [Algebra R2 A]
    (hTF : ∀ (r : R2) (a : A), r ≠ 0 → r • a = 0 → a = 0)
    (B : Subalgebra R2 A) (a : A) (ha : a ∉ B)
    {f g : Polynomial ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfa : embedS f • a ∈ B) (hga : embedT g • a ∈ B) :
    ¬ Module.Flat R2 B := by
  intro hFlat
  let fR : R2 := embedS f
  let gR : R2 := embedT g
  have hfR : fR ≠ 0 := by
    intro h0
    have := congrArg toPolyPoly h0
    rw [toPolyPoly_embedS, map_zero, Polynomial.C_eq_zero] at this
    exact hf this
  let φ : R2 →ₗ[R2] R2 × R2 :=
    { toFun := fun h => (gR * h, fR * h)
      map_add' := fun x y => by ext <;> simp [mul_add]
      map_smul' := fun c x => by ext <;> simp [smul_eq_mul, mul_left_comm] }
  let ψ : R2 × R2 →ₗ[R2] R2 :=
    { toFun := fun p => fR * p.1 - gR * p.2
      map_add' := fun x y => by simp [mul_add]; ring
      map_smul' := fun c x => by simp [smul_eq_mul]; ring }
  have hExact : Function.Exact φ ψ := by
    intro ⟨r, u⟩
    constructor
    · intro h0
      have hmul : fR * r = gR * u := sub_eq_zero.mp h0
      obtain ⟨h, hh⟩ := dvd_of_mul_eq_mul_s_t hg hmul
      refine ⟨h, ?_⟩
      apply Prod.ext
      · change gR * h = r
        apply mul_left_cancel₀ hfR
        calc fR * (gR * h) = gR * (fR * h) := by ring
          _ = gR * u := by rw [← hh]
          _ = fR * r := hmul.symm
      · exact hh.symm
    · rintro ⟨h, hh⟩
      rw [← hh]
      change fR * (gR * h) - gR * (fR * h) = 0
      ring
  have hExactB := Module.Flat.lTensor_exact B hExact
  let b1 : B := ⟨gR • a, hga⟩
  let b2 : B := ⟨fR • a, hfa⟩
  let z : TensorProduct R2 B (R2 × R2) :=
    b1 ⊗ₜ[R2] (1, 0) + b2 ⊗ₜ[R2] (0, 1)
  have hz0 : LinearMap.lTensor B ψ z = 0 := by
    simp only [z, map_add, LinearMap.lTensor_tmul, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      mul_one, mul_zero, sub_zero, zero_sub]
    have h1 : b1 ⊗ₜ[R2] fR = (fR • b1) ⊗ₜ[R2] (1 : R2) := by
      have := TensorProduct.smul_tmul (R := R2) fR b1 (1 : R2)
      simpa [smul_eq_mul] using this.symm
    have h2 : b2 ⊗ₜ[R2] (-gR) = ((-gR) • b2) ⊗ₜ[R2] (1 : R2) := by
      have := TensorProduct.smul_tmul (R := R2) (-gR) b2 (1 : R2)
      simpa [smul_eq_mul] using this.symm
    rw [h1, h2, ← TensorProduct.add_tmul]
    have hsum : fR • b1 + (-gR) • b2 = 0 := by
      apply Subtype.ext
      change fR • (gR • a) + (-gR) • (fR • a) = 0
      rw [smul_smul, smul_smul, neg_mul, mul_comm fR gR, neg_smul, add_neg_cancel]
    rw [hsum, TensorProduct.zero_tmul]
  obtain ⟨w, hw⟩ := (hExactB z).mp hz0
  let proj2 : TensorProduct R2 B (R2 × R2) →ₗ[R2] B :=
    (TensorProduct.rid R2 B).toLinearMap.comp (LinearMap.lTensor B (LinearMap.snd R2 R2 R2))
  have hproj_z : proj2 z = b2 := by simp [proj2, z]
  have hproj_phi : ∀ u : TensorProduct R2 B R2,
      proj2 (LinearMap.lTensor B φ u) = fR • (TensorProduct.rid R2 B u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul b r =>
      simp only [proj2, LinearMap.comp_apply, LinearMap.lTensor_tmul, φ, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
      rw [mul_comm, mul_smul]
      exact smul_comm r fR b
    | add x y hx hy => simp [map_add, smul_add, hx, hy]
  have hEq : fR • (TensorProduct.rid R2 B w) = b2 := by
    rw [← hproj_phi w, hw, hproj_z]
  have hEqA : fR • ((TensorProduct.rid R2 B w : B) : A) = fR • a :=
    congrArg Subtype.val hEq
  have hdiff : fR • (a - ((TensorProduct.rid R2 B w : B) : A)) = 0 := by
    rw [smul_sub, hEqA, sub_self]
  have ha_eq : a = ((TensorProduct.rid R2 B w : B) : A) :=
    sub_eq_zero.mp (hTF fR _ hfR hdiff)
  exact ha (ha_eq ▸ (TensorProduct.rid R2 B w).2)

/-! #### Section 3: First-order jet ring Jet5 -/

private structure Jet5 where
  c : ℂ
  v : Fin 5 → ℂ

private lemma Jet5.ext {a b : Jet5} (hc : a.c = b.c) (hv : a.v = b.v) : a = b := by
  cases a; cases b; simp_all

namespace Jet5

private instance : Zero Jet5 := ⟨⟨0, 0⟩⟩
private instance : One Jet5 := ⟨⟨1, 0⟩⟩
private instance : Add Jet5 := ⟨fun a b => ⟨a.c + b.c, a.v + b.v⟩⟩
private instance : Neg Jet5 := ⟨fun a => ⟨-a.c, -a.v⟩⟩
private instance : Mul Jet5 := ⟨fun a b => ⟨a.c * b.c, a.c • b.v + b.c • a.v⟩⟩

@[simp] private lemma zero_c : (0 : Jet5).c = 0 := rfl
@[simp] private lemma zero_v : (0 : Jet5).v = 0 := rfl
@[simp] private lemma one_c : (1 : Jet5).c = 1 := rfl
@[simp] private lemma one_v : (1 : Jet5).v = 0 := rfl
@[simp] private lemma add_c (a b : Jet5) : (a + b).c = a.c + b.c := rfl
@[simp] private lemma add_v (a b : Jet5) : (a + b).v = a.v + b.v := rfl
@[simp] private lemma neg_c (a : Jet5) : (-a).c = -a.c := rfl
@[simp] private lemma neg_v (a : Jet5) : (-a).v = -a.v := rfl
@[simp] private lemma mul_c (a b : Jet5) : (a * b).c = a.c * b.c := rfl
@[simp] private lemma mul_v (a b : Jet5) : (a * b).v = a.c • b.v + b.c • a.v := rfl

private instance : CommRing Jet5 where
  add_assoc a b c := Jet5.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Jet5.ext (zero_add _) (zero_add _)
  add_zero a := Jet5.ext (add_zero _) (add_zero _)
  add_comm a b := Jet5.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Jet5.ext (neg_add_cancel _) (neg_add_cancel _)
  mul_assoc a b c := by
    apply Jet5.ext (mul_assoc _ _ _)
    ext i; simp [mul_v, mul_c]; ring
  one_mul a := by apply Jet5.ext (one_mul _); ext i; simp [mul_v]
  mul_one a := by apply Jet5.ext (mul_one _); ext i; simp [mul_v]
  left_distrib a b c := by
    apply Jet5.ext (left_distrib _ _ _)
    ext i; simp [mul_v, add_v, add_c]; ring
  right_distrib a b c := by
    apply Jet5.ext (right_distrib _ _ _)
    ext i; simp [mul_v, add_v, add_c]; ring
  zero_mul a := by apply Jet5.ext (zero_mul _); ext i; simp [mul_v]
  mul_zero a := by apply Jet5.ext (mul_zero _); ext i; simp [mul_v]
  mul_comm a b := by
    apply Jet5.ext (mul_comm _ _)
    ext i; simp [mul_v]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] private lemma sub_c (a b : Jet5) : (a - b).c = a.c - b.c := by
  rw [sub_eq_add_neg, add_c, neg_c, sub_eq_add_neg]

@[simp] private lemma sub_v (a b : Jet5) : (a - b).v = a.v - b.v := by
  rw [sub_eq_add_neg, add_v, neg_v, sub_eq_add_neg]

private def kerSubring (a b c d : ℂ) : Subring Jet5 where
  carrier := {z : Jet5 | z.v 4 - (a * z.v 0 + b * z.v 1 + c * z.v 2 + d * z.v 3) = 0}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination x.c * hy + y.c * hx
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, add_v, Pi.add_apply] at hx hy ⊢
    linear_combination hx + hy
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, neg_v, Pi.neg_apply] at hx ⊢
    linear_combination -hx

end Jet5

/-! #### Section 4: Explicit rank-5 free K[x]-algebra QuadAlg K s t -/

private structure QuadAlg (K : Type*) [CommRing K] (s t : K) where
  val : Fin 5 → Polynomial K

private lemma QuadAlg.ext {K : Type*} [CommRing K] {s t : K} {a b : QuadAlg K s t}
    (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a; cases b; congr; exact funext h

namespace QuadAlg

variable {K : Type*} [CommRing K] {s t : K}

private noncomputable instance : Zero (QuadAlg K s t) := ⟨⟨0⟩⟩
private noncomputable instance : One (QuadAlg K s t) := ⟨⟨fun i => if i = 0 then 1 else 0⟩⟩
private noncomputable instance : Add (QuadAlg K s t) := ⟨fun a b => ⟨fun i => a.val i + b.val i⟩⟩
private noncomputable instance : Neg (QuadAlg K s t) := ⟨fun a => ⟨fun i => -a.val i⟩⟩

private noncomputable def mulDef (a b : QuadAlg K s t) : QuadAlg K s t :=
  let a0 := a.val 0; let a1 := a.val 1; let a2 := a.val 2; let a3 := a.val 3; let a4 := a.val 4
  let b0 := b.val 0; let b1 := b.val 1; let b2 := b.val 2; let b3 := b.val 3; let b4 := b.val 4
  let sP := Polynomial.C s
  let tP := Polynomial.C t
  let xP := (Polynomial.X : Polynomial K)
  ⟨![ a0 * b0 - tP * xP * (a1 * b1) + xP ^ 2 * (a1 * b4 + a4 * b1 + a2 * b3 + a3 * b2),
      a0 * b1 + a1 * b0 + sP * (a1 * b1) + xP * (a2 * b4 + a4 * b2 + a3 * b3),
      a0 * b2 + a2 * b0 + xP * (a1 * b1 + a3 * b4 + a4 * b3) + sP * (a1 * b2 + a2 * b1) +
        tP * (a2 * b2),
      a0 * b3 + a3 * b0 + xP * (a1 * b2 + a2 * b1 + a4 * b4) +
        sP * (a1 * b3 + a3 * b1 + a2 * b2) + tP * (a2 * b3 + a3 * b2),
      a0 * b4 + a4 * b0 + xP * (a1 * b3 + a3 * b1 + a2 * b2) +
        sP * (a1 * b4 + a4 * b1 + a2 * b3 + a3 * b2) + tP * (a2 * b4 + a4 * b2 + a3 * b3) ]⟩

private noncomputable instance : Mul (QuadAlg K s t) := ⟨mulDef⟩

@[simp] private lemma zero_val (i : Fin 5) : (0 : QuadAlg K s t).val i = 0 := rfl
@[simp] private lemma one_val (i : Fin 5) :
    (1 : QuadAlg K s t).val i = if i = 0 then 1 else 0 := rfl
@[simp] private lemma add_val (a b : QuadAlg K s t) (i : Fin 5) :
    (a + b).val i = a.val i + b.val i := rfl
@[simp] private lemma neg_val (a : QuadAlg K s t) (i : Fin 5) :
    (-a).val i = -a.val i := rfl
private lemma mul_val (a b : QuadAlg K s t) (i : Fin 5) :
    (a * b).val i = (mulDef a b).val i := rfl

private noncomputable instance : CommRing (QuadAlg K s t) where
  add_assoc a b c := QuadAlg.ext fun i => add_assoc _ _ _
  zero_add a := QuadAlg.ext fun i => zero_add _
  add_zero a := QuadAlg.ext fun i => add_zero _
  add_comm a b := QuadAlg.ext fun i => add_comm _ _
  neg_add_cancel a := QuadAlg.ext fun i => neg_add_cancel _
  mul_assoc a b c := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef] <;> ring
  one_mul a := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef]
  mul_one a := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef]
  left_distrib a b c := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef] <;> ring
  right_distrib a b c := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef] <;> ring
  zero_mul a := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef]
  mul_zero a := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef]
  mul_comm a b := by
    apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] private lemma sub_val (a b : QuadAlg K s t) (i : Fin 5) :
    (a - b).val i = a.val i - b.val i := by
  rw [sub_eq_add_neg, add_val, neg_val, sub_eq_add_neg]

private noncomputable def ofPoly : Polynomial K →+* QuadAlg K s t where
  toFun p := ⟨fun i => if i = 0 then p else 0⟩
  map_one' := rfl
  map_mul' p q := by apply QuadAlg.ext; intro i; fin_cases i <;> simp [mul_val, mulDef]
  map_zero' := by apply QuadAlg.ext; intro i; simp
  map_add' p q := by apply QuadAlg.ext; intro i; fin_cases i <;> simp

private noncomputable instance instAlgPoly : Algebra (Polynomial K) (QuadAlg K s t) :=
  ofPoly.toAlgebra

private noncomputable instance instAlgK : Algebra K (QuadAlg K s t) :=
  (ofPoly.comp Polynomial.C).toAlgebra

@[simp] private lemma algebraMap_poly_val (p : Polynomial K) (i : Fin 5) :
    (algebraMap (Polynomial K) (QuadAlg K s t) p).val i = if i = 0 then p else 0 := rfl

@[simp] private lemma algebraMap_K_val (c : K) (i : Fin 5) :
    (algebraMap K (QuadAlg K s t) c).val i = if i = 0 then Polynomial.C c else 0 := rfl

private lemma smul_poly_val (p : Polynomial K) (a : QuadAlg K s t) (i : Fin 5) :
    (p • a).val i = p * a.val i := by
  rw [Algebra.smul_def, mul_val]
  fin_cases i <;> simp [mulDef]

private lemma smul_K_val (c : K) (a : QuadAlg K s t) (i : Fin 5) :
    (c • a).val i = Polynomial.C c * a.val i := by
  rw [Algebra.smul_def, mul_val]
  fin_cases i <;> simp [mulDef]

private noncomputable def linearEquivPoly :
    QuadAlg K s t ≃ₗ[Polynomial K] (Fin 5 → Polynomial K) where
  toFun := QuadAlg.val
  invFun := QuadAlg.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' p a := funext fun i => smul_poly_val p a i

private noncomputable def linearEquivK : QuadAlg K s t ≃ₗ[K] (Fin 5 → Polynomial K) where
  toFun := QuadAlg.val
  invFun := QuadAlg.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c a := funext fun i => by
    simpa [Polynomial.smul_eq_C_mul] using smul_K_val c a i

private lemma finite_poly : Module.Finite (Polynomial K) (QuadAlg K s t) :=
  Module.Finite.equiv (linearEquivPoly (K := K) (s := s) (t := t)).symm

private lemma isIntegral_poly : Algebra.IsIntegral (Polynomial K) (QuadAlg K s t) :=
  have := finite_poly (K := K) (s := s) (t := t)
  Algebra.IsIntegral.of_finite (Polynomial K) (QuadAlg K s t)

private lemma algebraMap_poly_injective :
    Function.Injective (algebraMap (Polynomial K) (QuadAlg K s t)) := by
  intro p q h
  have := congrArg (fun a : QuadAlg K s t => a.val 0) h
  simpa using this

private lemma torsionFree_of_isDomain [IsDomain K] (r : K) (a : QuadAlg K s t)
    (hr : r ≠ 0) (h : r • a = 0) : a = 0 := by
  apply QuadAlg.ext; intro i
  have hi := congrArg (fun x : QuadAlg K s t => x.val i) h
  rw [smul_K_val, zero_val] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Polynomial.C_ne_zero.mpr hr)

private noncomputable def gx : QuadAlg K s t := ⟨![Polynomial.X, 0, 0, 0, 0]⟩
private noncomputable def gy : QuadAlg K s t := ⟨![0, 1, 0, 0, 0]⟩
private noncomputable def gz : QuadAlg K s t := ⟨![0, 0, 1, 0, 0]⟩
private noncomputable def gw : QuadAlg K s t := ⟨![0, 0, 0, 1, 0]⟩
private noncomputable def gv : QuadAlg K s t := ⟨![0, 0, 0, 0, 1]⟩

private noncomputable def quadGens (K : Type*) [CommRing K] (s t : K) :
    Set (MvPolynomial (Fin 5) K) :=
  let X0 : MvPolynomial (Fin 5) K := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 5) K := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 5) K := MvPolynomial.X 2
  let X3 : MvPolynomial (Fin 5) K := MvPolynomial.X 3
  let X4 : MvPolynomial (Fin 5) K := MvPolynomial.X 4
  let Cs : MvPolynomial (Fin 5) K := MvPolynomial.C s
  let Ct : MvPolynomial (Fin 5) K := MvPolynomial.C t
  { X1 ^ 2 - (X0 * X2 + Cs * X1 - Ct * X0),
    X1 * X2 - (X0 * X3 + Cs * X2),
    X1 * X3 - (X0 * X4 + Cs * X3),
    X1 * X4 - (X0 ^ 2 + Cs * X4),
    X2 ^ 2 - (X0 * X4 + Cs * X3 + Ct * X2),
    X2 * X3 - (X0 ^ 2 + Cs * X4 + Ct * X3),
    X2 * X4 - (X0 * X1 + Ct * X4),
    X3 ^ 2 - (X0 * X1 + Ct * X4),
    X3 * X4 - X0 * X2,
    X4 ^ 2 - X0 * X3 }

private noncomputable def quadIdeal (K : Type*) [CommRing K] (s t : K) :
    Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span (quadGens K s t)

private noncomputable def evalToQuad (K : Type*) [CommRing K] (s t : K) :
    MvPolynomial (Fin 5) K →ₐ[K] QuadAlg K s t :=
  MvPolynomial.aeval ![gx, gy, gz, gw, gv]

private lemma quadIdeal_le_ker (K : Type*) [CommRing K] (s t : K) :
    quadIdeal K s t ≤ RingHom.ker (evalToQuad K s t).toRingHom := by
  rw [quadIdeal, Ideal.span_le]
  intro f hf
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (apply QuadAlg.ext; intro i; fin_cases i <;>
      (simp [evalToQuad, gx, gy, gz, gw, gv, sq, mul_val, mulDef]; try ring))

private noncomputable def quotToQuad (K : Type*) [CommRing K] (s t : K) :
    (MvPolynomial (Fin 5) K ⧸ quadIdeal K s t) →ₐ[K] QuadAlg K s t :=
  Ideal.Quotient.liftₐ (quadIdeal K s t) (evalToQuad K s t)
    (fun _ ha => quadIdeal_le_ker K s t ha)

private noncomputable def embX (K : Type*) [CommRing K] (s t : K) :
    Polynomial K →ₐ[K] (MvPolynomial (Fin 5) K ⧸ quadIdeal K s t) :=
  Polynomial.aeval (Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 0))

private noncomputable def toQuot (K : Type*) [CommRing K] (s t : K) (a : QuadAlg K s t) :
    MvPolynomial (Fin 5) K ⧸ quadIdeal K s t :=
  embX K s t (a.val 0) +
    embX K s t (a.val 1) * Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 1) +
    embX K s t (a.val 2) * Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 2) +
    embX K s t (a.val 3) * Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 3) +
    embX K s t (a.val 4) * Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 4)

private lemma mkQ_gen_zero (K : Type*) [CommRing K] (s t : K) {g : MvPolynomial (Fin 5) K}
    (hg : g ∈ quadGens K s t) : Ideal.Quotient.mk (quadIdeal K s t) g = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg)

private lemma toQuot_mul_X (K : Type*) [CommRing K] (s t : K) (i : Fin 5) (a : QuadAlg K s t) :
    toQuot K s t a * Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X i) ∈
      Set.range (toQuot K s t) := by
  let mkQ := Ideal.Quotient.mk (quadIdeal K s t)
  let e := embX K s t
  have hX0 : mkQ (MvPolynomial.X 0) = e Polynomial.X := by simp [e, embX, mkQ]
  have hCs : mkQ (MvPolynomial.C s) = e (Polynomial.C s) := by simp [e, embX, mkQ]; rfl
  have hCt : mkQ (MvPolynomial.C t) = e (Polynomial.C t) := by simp [e, embX, mkQ]; rfl
  have rel1 : mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 1) =
      e Polynomial.X * mkQ (MvPolynomial.X 2) + e (Polynomial.C s) * mkQ (MvPolynomial.X 1) -
        e (Polynomial.C t) * e Polynomial.X := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 1 ^ 2 -
      (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C s * MvPolynomial.X 1 -
        MvPolynomial.C t * MvPolynomial.X 0)) (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 1) = _ at h
    rw [h, hX0, hCs, hCt]
  have rel2 : mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 2) =
      e Polynomial.X * mkQ (MvPolynomial.X 3) + e (Polynomial.C s) * mkQ (MvPolynomial.X 2) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 1 * MvPolynomial.X 2 -
      (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.C s * MvPolynomial.X 2))
      (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 2) = _ at h
    rw [h, hX0, hCs]
  have rel3 : mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 3) =
      e Polynomial.X * mkQ (MvPolynomial.X 4) + e (Polynomial.C s) * mkQ (MvPolynomial.X 3) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 1 * MvPolynomial.X 3 -
      (MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.C s * MvPolynomial.X 3))
      (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 3) = _ at h
    rw [h, hX0, hCs]
  have rel4 : mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 4) =
      e Polynomial.X ^ 2 + e (Polynomial.C s) * mkQ (MvPolynomial.X 4) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 1 * MvPolynomial.X 4 -
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.C s * MvPolynomial.X 4)) (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 4) = _ at h
    rw [h, hX0, hCs, sq]
  have rel5 : mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 2) =
      e Polynomial.X * mkQ (MvPolynomial.X 4) + e (Polynomial.C s) * mkQ (MvPolynomial.X 3) +
        e (Polynomial.C t) * mkQ (MvPolynomial.X 2) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 2 ^ 2 -
      (MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.C s * MvPolynomial.X 3 +
        MvPolynomial.C t * MvPolynomial.X 2)) (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 2) = _ at h
    rw [h, hX0, hCs, hCt]
  have rel6 : mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 3) =
      e Polynomial.X ^ 2 + e (Polynomial.C s) * mkQ (MvPolynomial.X 4) +
        e (Polynomial.C t) * mkQ (MvPolynomial.X 3) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 2 * MvPolynomial.X 3 -
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.C s * MvPolynomial.X 4 +
        MvPolynomial.C t * MvPolynomial.X 3)) (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 3) = _ at h
    rw [h, hX0, hCs, hCt, sq]
  have rel7 : mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 4) =
      e Polynomial.X * mkQ (MvPolynomial.X 1) + e (Polynomial.C t) * mkQ (MvPolynomial.X 4) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 2 * MvPolynomial.X 4 -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 4))
      (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 4) = _ at h
    rw [h, hX0, hCt]
  have rel8 : mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 3) =
      e Polynomial.X * mkQ (MvPolynomial.X 1) + e (Polynomial.C t) * mkQ (MvPolynomial.X 4) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 3 ^ 2 -
      (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 4))
      (by simp [quadGens])
    simp only [map_sub, map_add, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 3) = _ at h
    rw [h, hX0, hCt]
  have rel9 : mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 4) =
      e Polynomial.X * mkQ (MvPolynomial.X 2) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 3 * MvPolynomial.X 4 -
      MvPolynomial.X 0 * MvPolynomial.X 2) (by simp [quadGens])
    simp only [map_sub, map_mul, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 4) = _ at h
    rw [h, hX0]
  have rel10 : mkQ (MvPolynomial.X 4) * mkQ (MvPolynomial.X 4) =
      e Polynomial.X * mkQ (MvPolynomial.X 3) := by
    have h := mkQ_gen_zero K s t (g := MvPolynomial.X 4 ^ 2 -
      MvPolynomial.X 0 * MvPolynomial.X 3) (by simp [quadGens])
    simp only [map_sub, map_mul, sq, sub_eq_zero] at h
    change mkQ (MvPolynomial.X 4) * mkQ (MvPolynomial.X 4) = _ at h
    rw [h, hX0]
  fin_cases i
  · refine ⟨(Polynomial.X : Polynomial K) • a, ?_⟩
    change toQuot K s t ((Polynomial.X : Polynomial K) • a) =
      toQuot K s t a * mkQ (MvPolynomial.X 0)
    simp only [toQuot, smul_poly_val, map_mul]
    change e Polynomial.X * e (a.val 0) +
        e Polynomial.X * e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e Polynomial.X * e (a.val 2) * mkQ (MvPolynomial.X 2) +
        e Polynomial.X * e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e Polynomial.X * e (a.val 4) * mkQ (MvPolynomial.X 4) =
      (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 0)
    rw [hX0]; ring
  · refine ⟨a * gy, ?_⟩
    change toQuot K s t (a * gy) = toQuot K s t a * mkQ (MvPolynomial.X 1)
    simp only [toQuot, mul_val, mulDef, gy, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add,
      map_zero, map_add, map_sub, map_mul, map_pow]
    have hRHS : (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 1) =
        e (a.val 0) * mkQ (MvPolynomial.X 1) +
        e (a.val 1) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 1)) +
        e (a.val 2) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 2)) +
        e (a.val 3) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 3)) +
        e (a.val 4) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 4)) := by ring
    change _ = (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 1)
    rw [hRHS, rel1, rel2, rel3, rel4]; dsimp only [e, mkQ]; ring
  · refine ⟨a * gz, ?_⟩
    change toQuot K s t (a * gz) = toQuot K s t a * mkQ (MvPolynomial.X 2)
    simp only [toQuot, mul_val, mulDef, gz, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add,
      map_zero, map_add, map_sub, map_mul, map_pow]
    have hRHS : (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 2) =
        e (a.val 0) * mkQ (MvPolynomial.X 2) +
        e (a.val 1) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 2)) +
        e (a.val 2) * (mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 2)) +
        e (a.val 3) * (mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 3)) +
        e (a.val 4) * (mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 4)) := by ring
    change _ = (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 2)
    rw [hRHS, rel2, rel5, rel6, rel7]; dsimp only [e, mkQ]; ring
  · refine ⟨a * gw, ?_⟩
    change toQuot K s t (a * gw) = toQuot K s t a * mkQ (MvPolynomial.X 3)
    simp only [toQuot, mul_val, mulDef, gw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add,
      map_zero, map_add, map_sub, map_mul, map_pow]
    have hRHS : (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 3) =
        e (a.val 0) * mkQ (MvPolynomial.X 3) +
        e (a.val 1) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 3)) +
        e (a.val 2) * (mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 3)) +
        e (a.val 3) * (mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 3)) +
        e (a.val 4) * (mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 4)) := by ring
    change _ = (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 3)
    rw [hRHS, rel3, rel6, rel8, rel9]; dsimp only [e, mkQ]; ring
  · refine ⟨a * gv, ?_⟩
    change toQuot K s t (a * gv) = toQuot K s t a * mkQ (MvPolynomial.X 4)
    simp only [toQuot, mul_val, mulDef, gv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add,
      map_zero, map_add, map_sub, map_mul, map_pow]
    have hRHS : (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 4) =
        e (a.val 0) * mkQ (MvPolynomial.X 4) +
        e (a.val 1) * (mkQ (MvPolynomial.X 1) * mkQ (MvPolynomial.X 4)) +
        e (a.val 2) * (mkQ (MvPolynomial.X 2) * mkQ (MvPolynomial.X 4)) +
        e (a.val 3) * (mkQ (MvPolynomial.X 3) * mkQ (MvPolynomial.X 4)) +
        e (a.val 4) * (mkQ (MvPolynomial.X 4) * mkQ (MvPolynomial.X 4)) := by ring
    change _ = (e (a.val 0) + e (a.val 1) * mkQ (MvPolynomial.X 1) +
        e (a.val 2) * mkQ (MvPolynomial.X 2) + e (a.val 3) * mkQ (MvPolynomial.X 3) +
        e (a.val 4) * mkQ (MvPolynomial.X 4)) * mkQ (MvPolynomial.X 4)
    rw [hRHS, rel4, rel7, rel9, rel10]; dsimp only [e, mkQ]; ring

private lemma quotToQuad_toQuot (K : Type*) [CommRing K] (s t : K) (a : QuadAlg K s t) :
    quotToQuad K s t (toQuot K s t a) = a := by
  let mkQ := Ideal.Quotient.mk (quadIdeal K s t)
  have hEmbX : ∀ p : Polynomial K,
      quotToQuad K s t (embX K s t p) = algebraMap (Polynomial K) (QuadAlg K s t) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add x y hx hy => simp [map_add, hx, hy]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, embX, Polynomial.aeval_C, Polynomial.aeval_X]
      have hC : quotToQuad K s t (algebraMap K _ c) =
          algebraMap (Polynomial K) (QuadAlg K s t) (Polynomial.C c) := by
        rw [AlgHom.commutes]; rfl
      have hX : quotToQuad K s t (mkQ (MvPolynomial.X 0)) =
          algebraMap (Polynomial K) (QuadAlg K s t) Polynomial.X := by
        have hlift : quotToQuad K s t (mkQ (MvPolynomial.X 0)) = gx := by
          change evalToQuad K s t (MvPolynomial.X 0) = gx; simp [evalToQuad]
        rw [hlift]; apply QuadAlg.ext; intro i; fin_cases i <;> simp [gx]
      rw [hC, hX]
  have hq1 : quotToQuad K s t (Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 1)) = gy := by
    change evalToQuad K s t (MvPolynomial.X 1) = gy; simp [evalToQuad]
  have hq2 : quotToQuad K s t (Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 2)) = gz := by
    change evalToQuad K s t (MvPolynomial.X 2) = gz; simp [evalToQuad]
  have hq3 : quotToQuad K s t (Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 3)) = gw := by
    change evalToQuad K s t (MvPolynomial.X 3) = gw; simp [evalToQuad]
  have hq4 : quotToQuad K s t (Ideal.Quotient.mk (quadIdeal K s t) (MvPolynomial.X 4)) = gv := by
    change evalToQuad K s t (MvPolynomial.X 4) = gv; simp [evalToQuad]
  simp only [toQuot, map_add, map_mul, hEmbX, hq1, hq2, hq3, hq4]
  apply QuadAlg.ext; intro i
  fin_cases i <;> simp [gy, gz, gw, gv, mul_val, mulDef]

private lemma quotToQuad_bijective (K : Type*) [CommRing K] (s t : K) :
    Function.Bijective (quotToQuad K s t) := by
  have hRange_add : ∀ a b : QuadAlg K s t,
      toQuot K s t (a + b) = toQuot K s t a + toQuot K s t b := by
    intro a b; simp only [toQuot, add_val, map_add]; ring
  have hSurj_toQuot : Function.Surjective (toQuot K s t) := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨⟨![Polynomial.C c, 0, 0, 0, 0]⟩, ?_⟩
      simp [toQuot, embX]; rfl
    | add p1 p2 h1 h2 =>
      obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2
      refine ⟨a1 + a2, ?_⟩; rw [hRange_add, ha1, ha2, map_add]
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp; rw [map_mul, ← ha]; exact toQuot_mul_X K s t i a
  have hLeft : ∀ q, toQuot K s t (quotToQuad K s t q) = q := by
    intro q; obtain ⟨a, rfl⟩ := hSurj_toQuot q; rw [quotToQuad_toQuot]
  exact ⟨Function.LeftInverse.injective hLeft,
    Function.RightInverse.surjective (quotToQuad_toQuot K s t)⟩

private noncomputable def quadEquiv (K : Type*) [CommRing K] (s t : K) :
    (MvPolynomial (Fin 5) K ⧸ quadIdeal K s t) ≃ₐ[K] QuadAlg K s t :=
  AlgEquiv.ofBijective (quotToQuad K s t) (quotToQuad_bijective K s t)

private lemma toQuot_quadEquiv (K : Type*) [CommRing K] (s t : K)
    (q : MvPolynomial (Fin 5) K ⧸ quadIdeal K s t) :
    toQuot K s t (quadEquiv K s t q) = q :=
  (quadEquiv K s t).injective (quotToQuad_toQuot K s t _)

end QuadAlg

/-! #### Section 5: Verification of IsFlatAffineCurveFamily and PointDisjointFromFibers -/

private noncomputable def I0 : Ideal (MvPolynomial (Fin 5) R2) :=
  QuadAlg.quadIdeal R2 sR tR

private lemma fiberIdeal_I0 (s : Fin 2 → ℂ) :
    fiberIdeal 2 5 I0 s = QuadAlg.quadIdeal ℂ (s 0) (s 1) := by
  rw [fiberIdeal, I0, QuadAlg.quadIdeal, QuadAlg.quadIdeal, Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, QuadAlg.quadGens, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sR, tR, map_sub, map_add, map_mul, map_pow]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, by simp [sR, tR]⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by simp [sR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp [sR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [sR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [sR, tR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by simp [sR, tR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by simp [tR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
        by simp [tR]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
        by simp⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))),
        by simp⟩

private lemma ringKrullDim_eq_one_of_integral_poly {S : Type*} [CommRing S]
    [Algebra (Polynomial ℂ) S] [Algebra.IsIntegral (Polynomial ℂ) S]
    (hInj : Function.Injective (algebraMap (Polynomial ℂ) S)) :
    ringKrullDim S = 1 := by
  have hDimPoly : ringKrullDim (Polynomial ℂ) = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial ℂ) (Polynomial.not_isField ℂ)
  apply le_antisymm
  · rw [← hDimPoly, ringKrullDim, ringKrullDim]
    apply Order.krullDim_le_of_strictMono
      (f := fun p : PrimeSpectrum S => PrimeSpectrum.comap (algebraMap (Polynomial ℂ) S) p)
    intro p q hpq
    change Ideal.comap (algebraMap (Polynomial ℂ) S) p.asIdeal <
      Ideal.comap (algebraMap (Polynomial ℂ) S) q.asIdeal
    have hne : p.asIdeal ≠ q.asIdeal := fun h => ne_of_lt hpq (PrimeSpectrum.ext h)
    have hle : p.asIdeal ≤ q.asIdeal := le_of_lt hpq
    obtain ⟨x, hxq, hxp⟩ : ∃ x ∈ q.asIdeal, x ∉ p.asIdeal := by
      by_contra hall; push Not at hall; exact hne (le_antisymm hle hall)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxq, hxp⟩
      (Algebra.IsIntegral.isIntegral x)
  · have hBotPrime : (⊥ : Ideal (Polynomial ℂ)).IsPrime := Ideal.isPrime_bot
    have hXPrime : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X)
    have hcomap_bot : Ideal.comap (algebraMap (Polynomial ℂ) S) (⊥ : Ideal S) ≤ ⊥ := by
      intro p hp; simp only [Ideal.mem_comap, Ideal.mem_bot] at hp ⊢
      exact hInj (by simpa using hp)
    obtain ⟨Q0, _, hQ0Prime, hQ0Comap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal (Polynomial ℂ)) (⊥ : Ideal S)
        hcomap_bot
    have hle_X : Ideal.comap (algebraMap (Polynomial ℂ) S) Q0 ≤
        Ideal.span {(Polynomial.X : Polynomial ℂ)} := by rw [hQ0Comap]; exact bot_le
    obtain ⟨Q1, hQ01, hQ1Prime, hQ1Comap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral
        (Ideal.span {(Polynomial.X : Polynomial ℂ)}) Q0 hle_X
    have hQ01_strict : (⟨Q0, hQ0Prime⟩ : PrimeSpectrum S) < ⟨Q1, hQ1Prime⟩ := by
      apply lt_of_le_of_ne hQ01
      intro heq
      have hsame : (⊥ : Ideal (Polynomial ℂ)) = Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
        rw [← hQ0Comap, ← hQ1Comap]
        exact congrArg (Ideal.comap (algebraMap (Polynomial ℂ) S)) heq
      have hXmem : (Polynomial.X : Polynomial ℂ) ∈ (⊥ : Ideal (Polynomial ℂ)) := by
        rw [hsame]; exact Ideal.subset_span rfl
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hXmem)
    rw [ringKrullDim]
    have h1 : (1 : WithBot ℕ∞) = ((1 : ℕ) : WithBot ℕ∞) := rfl
    rw [h1]
    refine Order.le_krullDim_iff.mpr ⟨⟨1, ![⟨Q0, hQ0Prime⟩, ⟨Q1, hQ1Prime⟩], ?_⟩, rfl⟩
    intro i; fin_cases i; exact hQ01_strict

private noncomputable abbrev Kx := RatFunc ℂ
private noncomputable def xK : Kx := algebraMap (Polynomial ℂ) Kx Polynomial.X

private lemma xK_ne_zero : xK ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial ℂ) Kx (by simpa [xK] using h))

private noncomputable def polyPU (s t : ℂ) : Polynomial Kx :=
  Polynomial.X ^ 5 + Polynomial.C (algebraMap ℂ Kx s) * Polynomial.X ^ 4 +
    Polynomial.C (algebraMap ℂ Kx t * xK) * Polynomial.X ^ 3 - Polynomial.C (xK ^ 5)

private lemma polyPU_natDegree (s t : ℂ) : (polyPU s t).natDegree = 5 := by
  unfold polyPU; compute_degree!

private lemma polyPU_separable (s t : ℂ) : (polyPU s t).Separable := by
  rw [Polynomial.Separable]
  let sK : Kx := algebraMap ℂ Kx s
  let tK : Kx := algebraMap ℂ Kx t
  let DU : Polynomial Kx :=
    Polynomial.C (5 : Kx) * Polynomial.X ^ 2 + Polynomial.C (4 * sK) * Polynomial.X +
      Polynomial.C (3 * tK * xK)
  have hderiv : Polynomial.derivative (polyPU s t) = Polynomial.X ^ 2 * DU := by
    unfold polyPU
    simp only [DU, sK, tK, map_sub, map_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow]
    push_cast
    have h3 : (Polynomial.C (3 : Kx) : Polynomial Kx) = 3 := map_ofNat Polynomial.C 3
    have h4 : (Polynomial.C (4 : Kx) : Polynomial Kx) = 4 := map_ofNat Polynomial.C 4
    have h5 : (Polynomial.C (5 : Kx) : Polynomial Kx) = 5 := map_ofNat Polynomial.C 5
    simp only [map_mul, h3, h4, h5]
    ring
  rw [hderiv]
  apply IsCoprime.mul_right
  · apply IsCoprime.pow_right
    have hx5 : xK ^ 5 ≠ 0 := pow_ne_zero 5 xK_ne_zero
    refine ⟨-Polynomial.C (xK ^ 5)⁻¹,
      Polynomial.C (xK ^ 5)⁻¹ * (Polynomial.X ^ 4 + Polynomial.C sK * Polynomial.X ^ 3 +
        Polynomial.C (tK * xK) * Polynomial.X ^ 2), ?_⟩
    unfold polyPU
    have hmul : Polynomial.C (xK ^ 5)⁻¹ * Polynomial.C (xK ^ 5) = (1 : Polynomial Kx) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hx5, map_one]
    calc -Polynomial.C (xK ^ 5)⁻¹ *
          (Polynomial.X ^ 5 + Polynomial.C sK * Polynomial.X ^ 4 +
            Polynomial.C (tK * xK) * Polynomial.X ^ 3 - Polynomial.C (xK ^ 5)) +
        Polynomial.C (xK ^ 5)⁻¹ *
          (Polynomial.X ^ 4 + Polynomial.C sK * Polynomial.X ^ 3 +
            Polynomial.C (tK * xK) * Polynomial.X ^ 2) * Polynomial.X
        = Polynomial.C (xK ^ 5)⁻¹ * Polynomial.C (xK ^ 5) := by ring
      _ = 1 := hmul
  · let r1p : Polynomial ℂ :=
      -Polynomial.C (150 * t ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (280 * s ^ 2 * t) * Polynomial.X - Polynomial.C (64 * s ^ 4)
    let r0p : Polynomial ℂ :=
      -Polynomial.C (625 : ℂ) * Polynomial.X ^ 5 +
        Polynomial.C (165 * s * t ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (48 * s ^ 3 * t) * Polynomial.X
    let resp : Polynomial ℂ :=
      Polynomial.C (5 : ℂ) * r0p ^ 2 - Polynomial.C (4 * s) * r1p * r0p +
        Polynomial.C (3 * t) * Polynomial.X * r1p ^ 2
    have hres_coeff : resp.coeff 10 = (1953125 : ℂ) := by
      have hr1_le : r1p.natDegree ≤ 2 := by dsimp only [r1p]; compute_degree!
      have hr0_le : r0p.natDegree ≤ 5 := by dsimp only [r0p]; compute_degree!
      have hr0_5 : r0p.coeff 5 = -625 := by
        dsimp only [r0p]
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
        norm_num
      have hterm2_deg : (Polynomial.C (4 * s) * r1p * r0p).natDegree < 10 := by
        have h1 : (Polynomial.C (4 * s) * r1p).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) hr1_le
        have h2 := le_trans Polynomial.natDegree_mul_le (add_le_add h1 hr0_le)
        omega
      have hterm3_deg : (Polynomial.C (3 * t) * Polynomial.X * r1p ^ 2).natDegree < 10 := by
        have h1 : (Polynomial.C (3 * t) * Polynomial.X).natDegree ≤ 1 := by compute_degree!
        have h2 : (r1p ^ 2).natDegree ≤ 4 := by
          have := Polynomial.natDegree_pow_le (p := r1p) (n := 2); omega
        have h3 := le_trans Polynomial.natDegree_mul_le (add_le_add h1 h2)
        omega
      have hc2 : (Polynomial.C (4 * s) * r1p * r0p).coeff 10 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hterm2_deg
      have hc3 : (Polynomial.C (3 * t) * Polynomial.X * r1p ^ 2).coeff 10 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hterm3_deg
      have hr0sq : (r0p ^ 2).coeff 10 = (-625 : ℂ) * (-625 : ℂ) := by
        rw [sq, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => r0p.coeff a * r0p.coeff b) 10]
        rw [Finset.sum_eq_single 5]
        · simp [hr0_5]
        · intro b hb hb5
          have hb_lt : b < 11 := Finset.mem_range.mp hb
          by_cases hgt : 5 < b
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr0_le hgt), zero_mul]
          · have hlt : 5 < 10 - b := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr0_le hlt), mul_zero]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      dsimp only [resp]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hr0sq, hc2, hc3]
      norm_num
    have hresp_ne : resp ≠ 0 := by
      intro h
      have := congrArg (fun p : Polynomial ℂ => p.coeff 10) h
      rw [hres_coeff, Polynomial.coeff_zero] at this
      norm_num at this
    let resK : Kx := algebraMap (Polynomial ℂ) Kx resp
    have hresK_ne : resK ≠ 0 := by
      intro h
      exact hresp_ne (IsFractionRing.injective (Polynomial ℂ) Kx (by simpa [resK] using h))
    let r1K : Kx := algebraMap (Polynomial ℂ) Kx r1p
    let r0K : Kx := algebraMap (Polynomial ℂ) Kx r0p
    have hr1K : r1K = -(150 * tK ^ 2) * xK ^ 2 + (280 * sK ^ 2 * tK) * xK - 64 * sK ^ 4 := by
      simp only [r1K, r1p, xK, sK, tK, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rfl
    have hr0K : r0K = -625 * xK ^ 5 + (165 * sK * tK ^ 2) * xK ^ 2 - (48 * sK ^ 3 * tK) * xK := by
      simp only [r0K, r0p, xK, sK, tK, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rfl
    have hresK_eq : resK = 5 * r0K ^ 2 - (4 * sK) * r1K * r0K + (3 * tK) * xK * r1K ^ 2 := by
      simp only [resK, resp, r0K, r1K, xK, sK, tK, map_sub, map_add, map_mul, map_pow, map_ofNat]
      rfl
    let Q1U : Polynomial Kx :=
      Polynomial.C (125 : Kx) * Polynomial.X ^ 3 + Polynomial.C (25 * sK) * Polynomial.X ^ 2 +
        Polynomial.C (50 * tK * xK - 20 * sK ^ 2) * Polynomial.X +
        Polynomial.C (16 * sK ^ 3 - 55 * sK * tK * xK)
    let LU : Polynomial Kx :=
      Polynomial.C (5 * r1K) * Polynomial.X + Polynomial.C (-5 * r0K + 4 * sK * r1K)
    let AU : Polynomial Kx := Polynomial.C (-625 : Kx) * LU
    let BU : Polynomial Kx := Polynomial.C (r1K ^ 2) + LU * Q1U
    have hbez : AU * polyPU s t + BU * DU = Polynomial.C resK := by
      have hR1 : Polynomial.C (625 : Kx) * polyPU s t - Q1U * DU =
          Polynomial.C r1K * Polynomial.X + Polynomial.C r0K := by
        unfold polyPU; dsimp only [Q1U, DU]
        rw [hr1K, hr0K]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      have hR2 : Polynomial.C (r1K ^ 2) * DU -
          LU * (Polynomial.C r1K * Polynomial.X + Polynomial.C r0K) = Polynomial.C resK := by
        dsimp only [DU, LU]; rw [hresK_eq]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      dsimp only [AU, BU]
      calc Polynomial.C (-625 : Kx) * LU * polyPU s t + (Polynomial.C (r1K ^ 2) + LU * Q1U) * DU
          = Polynomial.C (r1K ^ 2) * DU - LU * (Polynomial.C (625 : Kx) * polyPU s t - Q1U * DU) :=
              by simp only [map_neg]; ring
        _ = Polynomial.C (r1K ^ 2) * DU -
              LU * (Polynomial.C r1K * Polynomial.X + Polynomial.C r0K) := by rw [hR1]
        _ = Polynomial.C resK := hR2
    refine ⟨Polynomial.C resK⁻¹ * AU, Polynomial.C resK⁻¹ * BU, ?_⟩
    calc Polynomial.C resK⁻¹ * AU * polyPU s t + Polynomial.C resK⁻¹ * BU * DU
        = Polynomial.C resK⁻¹ * (AU * polyPU s t + BU * DU) := by ring
      _ = Polynomial.C resK⁻¹ * Polynomial.C resK := by rw [hbez]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hresK_ne, map_one]

private lemma isReduced_quot_polyPU (s t : ℂ) :
    IsReduced (Polynomial Kx ⧸ Ideal.span {polyPU s t}) := by
  rw [← Ideal.isRadical_iff_quotient_reduced]
  have hrad : IsRadical (polyPU s t) := (polyPU_separable s t).squarefree.isRadical
  intro q ⟨n, hn⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  exact hrad n q hn

private lemma isReduced_quadIdeal (s t : ℂ) :
    IsReduced (MvPolynomial (Fin 5) ℂ ⧸ QuadAlg.quadIdeal ℂ s t) := by
  let Qring := Polynomial Kx ⧸ Ideal.span {polyPU s t}
  let mkP : Polynomial Kx →+* Qring := Ideal.Quotient.mk (Ideal.span {polyPU s t})
  let sK : Kx := algebraMap ℂ Kx s
  let tK : Kx := algebraMap ℂ Kx t
  let U : Polynomial Kx := Polynomial.X
  let qBase : Polynomial Kx := U ^ 2 + Polynomial.C sK * U + Polynomial.C tK * Polynomial.C xK
  let im0 : Polynomial Kx := Polynomial.C xK
  let im1 : Polynomial Kx := U + Polynomial.C sK
  let im2 : Polynomial Kx := Polynomial.C xK⁻¹ * qBase
  let im3 : Polynomial Kx := Polynomial.C xK⁻¹ ^ 2 * (U * qBase)
  let im4 : Polynomial Kx := Polynomial.C xK⁻¹ ^ 3 * (U ^ 2 * qBase)
  let phiRaw : MvPolynomial (Fin 5) ℂ →+* Qring :=
    MvPolynomial.eval₂Hom (mkP.comp (Polynomial.C.comp (algebraMap ℂ Kx)))
      ![mkP im0, mkP im1, mkP im2, mkP im3, mkP im4]
  have hmod : ∀ p : Polynomial Kx, polyPU s t ∣ p → mkP p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hp)
  have hxinv : Polynomial.C xK * Polynomial.C xK⁻¹ = (1 : Polynomial Kx) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ xK_ne_zero, map_one]
  have hx3 : Polynomial.C xK ^ 3 * Polynomial.C xK⁻¹ ^ 3 = (1 : Polynomial Kx) := by
    rw [← mul_pow, hxinv, one_pow]
  have hx4 : Polynomial.C xK ^ 4 * Polynomial.C xK⁻¹ ^ 4 = (1 : Polynomial Kx) := by
    rw [← mul_pow, hxinv, one_pow]
  have hx5 : Polynomial.C xK ^ 5 * Polynomial.C xK⁻¹ ^ 5 = (1 : Polynomial Kx) := by
    rw [← mul_pow, hxinv, one_pow]
  have hPU : polyPU s t = U ^ 3 * qBase - Polynomial.C xK ^ 5 := by
    unfold polyPU; dsimp only [qBase, U, sK, tK]; rw [map_mul, map_pow]; ring
  have hker : QuadAlg.quadIdeal ℂ s t ≤ RingHom.ker phiRaw := by
    rw [QuadAlg.quadIdeal, Ideal.span_le]
    intro f hf
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [phiRaw, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub, ← map_sub]
      apply hmod; refine ⟨0, ?_⟩
      dsimp only [im0, im1, im2, qBase, sK, tK]
      rw [mul_zero]; linear_combination -qBase * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply hmod; refine ⟨0, ?_⟩
      dsimp only [im0, im1, im2, im3, qBase, sK, tK]
      rw [mul_zero]; linear_combination -(U * qBase * Polynomial.C xK⁻¹) * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply hmod; refine ⟨0, ?_⟩
      dsimp only [im0, im1, im3, im4, qBase, sK, tK]
      rw [mul_zero]; linear_combination -(U ^ 2 * qBase * Polynomial.C xK⁻¹ ^ 2) * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply hmod; refine ⟨Polynomial.C xK⁻¹ ^ 3, ?_⟩
      rw [hPU]; dsimp only [im0, im1, im4, qBase, U, sK, tK]
      linear_combination Polynomial.C xK ^ 2 * hx3
    · simp only [phiRaw, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_sub]
      apply hmod; refine ⟨0, ?_⟩
      dsimp only [im0, im2, im3, im4, qBase, U, sK, tK]
      rw [mul_zero]
      linear_combination -(U ^ 2 * qBase * Polynomial.C xK⁻¹ ^ 2) * hxinv +
        (Polynomial.C tK * qBase * Polynomial.C xK⁻¹) * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_sub]
      apply hmod; refine ⟨Polynomial.C xK⁻¹ ^ 3, ?_⟩
      rw [hPU]; dsimp only [im0, im2, im3, im4, qBase, U, sK, tK]
      linear_combination Polynomial.C xK ^ 2 * hx3 +
        (Polynomial.C tK * U * qBase * Polynomial.C xK⁻¹ ^ 2) * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply hmod; refine ⟨im1 * Polynomial.C xK⁻¹ ^ 4, ?_⟩
      rw [hPU]; dsimp only [im0, im1, im2, im4, qBase, U, sK, tK]
      linear_combination (U + Polynomial.C sK) * Polynomial.C xK * hx4 +
        (Polynomial.C tK * U ^ 2 * qBase * Polynomial.C xK⁻¹ ^ 3) * hxinv
    · simp only [phiRaw, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_sub]
      apply hmod; refine ⟨im1 * Polynomial.C xK⁻¹ ^ 4, ?_⟩
      rw [hPU]; dsimp only [im0, im1, im3, im4, qBase, U, sK, tK]
      linear_combination (U + Polynomial.C sK) * Polynomial.C xK * hx4 +
        (Polynomial.C tK * U ^ 2 * qBase * Polynomial.C xK⁻¹ ^ 3) * hxinv
    · simp only [phiRaw, map_sub, map_mul, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val]
      rw [← map_mul, ← map_mul, ← map_sub]
      apply hmod; refine ⟨qBase * Polynomial.C xK⁻¹ ^ 5, ?_⟩
      rw [hPU]; dsimp only [im0, im2, im3, im4, qBase, U, sK, tK]
      linear_combination qBase * hx5 - qBase * hxinv
    · simp only [phiRaw, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val]
      rw [← map_pow, ← map_mul, ← map_sub]
      apply hmod; refine ⟨U * qBase * Polynomial.C xK⁻¹ ^ 6, ?_⟩
      rw [hPU]; dsimp only [im0, im3, im4, qBase, U, sK, tK]
      linear_combination U * qBase * Polynomial.C xK⁻¹ * hx5 -
        U * qBase * Polynomial.C xK⁻¹ * hxinv
  let phi : (MvPolynomial (Fin 5) ℂ ⧸ QuadAlg.quadIdeal ℂ s t) →+* Qring :=
    Ideal.Quotient.lift (QuadAlg.quadIdeal ℂ s t) phiRaw (fun _ ha => hker ha)
  have hphi_embX : ∀ p : Polynomial ℂ,
      phi (QuadAlg.embX ℂ s t p) = mkP (Polynomial.C (algebraMap (Polynomial ℂ) Kx p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, QuadAlg.embX, Polynomial.aeval_C, Polynomial.aeval_X]
      have hC : phi (algebraMap ℂ _ c) = mkP (Polynomial.C (algebraMap ℂ Kx c)) := by
        change phiRaw (MvPolynomial.C c) = _; simp [phiRaw]
      have hX : phi (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = mkP (Polynomial.C xK) := by
        change phiRaw (MvPolynomial.X 0) = _; simp [phiRaw, im0]
      rw [hC, hX]; rfl
  have hphi_inj : Function.Injective phi := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    let a : QuadAlg ℂ s t := QuadAlg.quadEquiv ℂ s t q
    have hqa : q = QuadAlg.toQuot ℂ s t a := (QuadAlg.toQuot_quadEquiv ℂ s t q).symm
    let Qpoly : Polynomial Kx :=
      Polynomial.C (algebraMap (Polynomial ℂ) Kx (a.val 0)) +
        Polynomial.C (algebraMap (Polynomial ℂ) Kx (a.val 1)) * im1 +
        Polynomial.C (algebraMap (Polynomial ℂ) Kx (a.val 2)) * im2 +
        Polynomial.C (algebraMap (Polynomial ℂ) Kx (a.val 3)) * im3 +
        Polynomial.C (algebraMap (Polynomial ℂ) Kx (a.val 4)) * im4
    have hphi_q : phi q = mkP Qpoly := by
      rw [hqa]
      simp only [QuadAlg.toQuot, map_add, map_mul, hphi_embX]
      have h1 : phi (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = mkP im1 := by
        change phiRaw (MvPolynomial.X 1) = _; simp [phiRaw]
      have h2 : phi (Ideal.Quotient.mk _ (MvPolynomial.X 2)) = mkP im2 := by
        change phiRaw (MvPolynomial.X 2) = _; simp [phiRaw]
      have h3 : phi (Ideal.Quotient.mk _ (MvPolynomial.X 3)) = mkP im3 := by
        change phiRaw (MvPolynomial.X 3) = _; simp [phiRaw]
      have h4 : phi (Ideal.Quotient.mk _ (MvPolynomial.X 4)) = mkP im4 := by
        change phiRaw (MvPolynomial.X 4) = _; simp [phiRaw]
      rw [h1, h2, h3, h4]
      simp only [Qpoly, map_add, map_mul]
    rw [hphi_q] at hq
    have hdvd : polyPU s t ∣ Qpoly :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    have hQdeg : Qpoly.natDegree ≤ 4 := by
      dsimp only [Qpoly, im1, im2, im3, im4, qBase, U]; compute_degree!
    have hQzero : Qpoly = 0 := by
      rcases hdvd with ⟨r, hr⟩
      by_cases hr0 : r = 0
      · rw [hr, hr0, mul_zero]
      · have hPU0 : polyPU s t ≠ 0 := by
          intro h0; have := polyPU_natDegree s t; rw [h0, Polynomial.natDegree_zero] at this
          omega
        have hdeg := Polynomial.natDegree_mul hPU0 hr0
        rw [← hr, polyPU_natDegree] at hdeg
        omega
    have hInjK : Function.Injective (algebraMap (Polynomial ℂ) Kx) :=
      IsFractionRing.injective (Polynomial ℂ) Kx
    have hxinv_ne : xK⁻¹ ≠ 0 := inv_ne_zero xK_ne_zero
    let aK : Fin 5 → Kx := fun i => algebraMap (Polynomial ℂ) Kx (a.val i)
    have hQexp : Qpoly =
        Polynomial.C (aK 0 + aK 1 * sK + aK 2 * xK⁻¹ * (tK * xK)) +
        Polynomial.C (aK 1 + aK 2 * xK⁻¹ * sK + aK 3 * xK⁻¹ ^ 2 * (tK * xK)) * Polynomial.X +
        Polynomial.C (aK 2 * xK⁻¹ + aK 3 * xK⁻¹ ^ 2 * sK + aK 4 * xK⁻¹ ^ 3 * (tK * xK)) *
          Polynomial.X ^ 2 +
        Polynomial.C (aK 3 * xK⁻¹ ^ 2 + aK 4 * xK⁻¹ ^ 3 * sK) * Polynomial.X ^ 3 +
        Polynomial.C (aK 4 * xK⁻¹ ^ 3) * Polynomial.X ^ 4 := by
      dsimp only [Qpoly, im1, im2, im3, im4, qBase, U, aK]
      simp only [map_add, map_mul, map_pow]
      ring
    have hQcoeff : ∀ k : ℕ, (Qpoly).coeff k = 0 := fun k => by rw [hQzero, Polynomial.coeff_zero]
    have ha4K : aK 4 = 0 := by
      have hc := hQcoeff 4
      rw [hQexp] at hc
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.resolve_right xK_ne_zero
    have ha3K : aK 3 = 0 := by
      have hc := hQcoeff 3
      rw [hQexp, ha4K] at hc
      simp only [zero_mul, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.resolve_right xK_ne_zero
    have ha2K : aK 2 = 0 := by
      have hc := hQcoeff 2
      rw [hQexp, ha4K, ha3K] at hc
      simp only [zero_mul, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc.resolve_right xK_ne_zero
    have ha1K : aK 1 = 0 := by
      have hc := hQcoeff 1
      rw [hQexp, ha4K, ha3K, ha2K] at hc
      simp only [zero_mul, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc
    have ha0K : aK 0 = 0 := by
      have hc := hQcoeff 0
      rw [hQexp, ha4K, ha3K, ha2K, ha1K] at hc
      simp only [zero_mul, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
      norm_num at hc
      exact hc
    have ha_zero : a = 0 := by
      apply QuadAlg.ext; intro i
      rw [QuadAlg.zero_val]
      apply hInjK; rw [map_zero]
      fin_cases i
      · exact ha0K
      · exact ha1K
      · exact ha2K
      · exact ha3K
      · exact ha4K
    exact (QuadAlg.quadEquiv ℂ s t).injective (by change a = _; rw [ha_zero, map_zero])
  have hRedQ : IsReduced Qring := isReduced_quot_polyPU s t
  refine ⟨fun x hx => ?_⟩
  rcases hx with ⟨n, hn⟩
  have hfn : phi x ^ n = 0 := by rw [← map_pow, hn, map_zero]
  have hfx : phi x = 0 := hRedQ.eq_zero (phi x) ⟨n, hfn⟩
  exact hphi_inj (by rw [hfx, map_zero])

private lemma isFlatAffineCurveFamily_I0 : IsFlatAffineCurveFamily 2 5 I0 := by
  constructor
  · have hFree : Module.Free R2 (MvPolynomial (Fin 5) R2 ⧸ I0) :=
      Module.Free.of_equiv
        (((QuadAlg.quadEquiv R2 sR tR).toLinearEquiv.trans QuadAlg.linearEquivK).symm)
    exact Module.Flat.of_free
  · intro s
    rw [fiberIdeal_I0 s]
    constructor
    · rw [ringKrullDim_eq_of_ringEquiv (QuadAlg.quadEquiv ℂ (s 0) (s 1)).toRingEquiv]
      have := QuadAlg.isIntegral_poly (K := ℂ) (s := s 0) (t := s 1)
      exact ringKrullDim_eq_one_of_integral_poly QuadAlg.algebraMap_poly_injective
    · exact isReduced_quadIdeal (s 0) (s 1)

private lemma pointDisjoint_I0 {p : Fin 5 → ℂ} (h : p 4 ^ 2 - p 0 * p 3 ≠ 0) :
    PointDisjointFromFibers 2 5 I0 p := by
  intro s
  rw [fiberIdeal_I0 s]
  refine ⟨MvPolynomial.X 4 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 3,
    Ideal.subset_span (by simp [QuadAlg.quadGens]), ?_⟩
  simpa using h

/-! #### Section 6: Matrix utilities + Disproof of LinearProjPreservesFlatness -/

private lemma adjugate_last_eq {K : Type*} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : ∀ (i j : Fin (n + 1)), j ≠ Fin.last n → A i j = B i j)
    (i : Fin (n + 1)) :
    A.adjugate (Fin.last n) i = B.adjugate (Fin.last n) i := by
  have hT : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K,
      M.adjugate (Fin.last n) i =
        ((Matrix.transpose M).updateRow (Fin.last n) (Pi.single i 1)).det := by
    intro M
    have h1 := congrFun (congrFun (Matrix.adjugate_transpose M) i) (Fin.last n)
    simp only [Matrix.transpose_apply] at h1
    rw [h1, Matrix.adjugate_apply]
  rw [hT A, hT B]
  congr 1
  ext r c
  simp only [Matrix.updateRow_apply, Matrix.transpose_apply]
  by_cases hr : r = Fin.last n
  · simp [hr]
  · simp [hr, h c r hr]

private lemma det_block42 {R : Type*} [CommRing R] (U : Matrix (Fin 6) (Fin 6) R)
    (h0 : ∀ i : Fin 6, 0 < i → U i 0 = 0)
    (h1 : ∀ i : Fin 6, 1 < i → U i 1 = 0)
    (h2 : ∀ i : Fin 6, 2 < i → U i 2 = 0)
    (h3 : ∀ i : Fin 6, 3 < i → U i 3 = 0) :
    U.det = U 0 0 * U 1 1 * U 2 2 * U 3 3 * (U 4 4 * U 5 5 - U 4 5 * U 5 4) := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin 6)]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin 5)]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply]
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin 4)]
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply]
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin 3)]
        · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply,
            Matrix.det_fin_two, Fin.succAbove_zero]
          change U 0 0 * (U 1 1 * (U 2 2 * (U 3 3 * (U 4 4 * U 5 5 - U 4 5 * U 5 4)))) = _
          ring
        · intro b _ hb
          have : U b.succ.succ.succ 3 = 0 := h3 _ (by fin_cases b <;> simp_all)
          simp [Matrix.submatrix_apply, Fin.succAbove_zero, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have : U b.succ.succ 2 = 0 := h2 _ (by fin_cases b <;> simp_all)
        simp [Matrix.submatrix_apply, Fin.succAbove_zero, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      have : U b.succ 1 = 0 := h1 _ (by fin_cases b <;> simp_all)
      simp [Matrix.submatrix_apply, Fin.succAbove_zero, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : U b 0 = 0 := h0 _ (Fin.pos_of_ne_zero hb)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_lowerTri6 {R : Type*} [CommRing R] (L : Matrix (Fin 6) (Fin 6) R)
    (hL : ∀ i j : Fin 6, i < j → L i j = 0) :
    L.det = L 0 0 * L 1 1 * L 2 2 * L 3 3 * L 4 4 * L 5 5 := by
  rw [← Matrix.det_transpose]
  have hU := det_block42 L.transpose
    (fun i hi => hL 0 i hi)
    (fun i hi => hL 1 i hi)
    (fun i hi => hL 2 i hi)
    (fun i hi => hL 3 i hi)
  have h45 : L.transpose 5 4 = 0 := hL 4 5 (by decide)
  rw [hU, h45]
  simp only [Matrix.transpose_apply, mul_zero, sub_zero]
  ring

private lemma det_upperTri6 {R : Type*} [CommRing R] (U : Matrix (Fin 6) (Fin 6) R)
    (hU : ∀ i j : Fin 6, j < i → U i j = 0) :
    U.det = U 0 0 * U 1 1 * U 2 2 * U 3 3 * U 4 4 * U 5 5 := by
  have h := det_block42 U
    (fun i hi => hU i 0 hi)
    (fun i hi => hU i 1 hi)
    (fun i hi => hU i 2 hi)
    (fun i hi => hU i 3 hi)
  have h54 : U 5 4 = 0 := hU 5 4 (by decide)
  rw [h, h54]
  simp only [mul_zero, sub_zero]
  ring

private lemma coeff_one_mul_poly (p q : Polynomial R2) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => p.coeff a * q.coeff b) 1]
  simp [Finset.sum_range_succ]

private lemma coeff_one_X_pow_two_mul (p : Polynomial R2) :
    (Polynomial.X ^ 2 * p).coeff 1 = 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  simp

private lemma coeff_zero_X_pow_two_mul (p : Polynomial R2) :
    (Polynomial.X ^ 2 * p).coeff 0 = 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  simp

private lemma vec5_0 {α : Type*} (x0 x1 x2 x3 x4 : α) :
    (![x0, x1, x2, x3, x4] : Fin 5 → α) 0 = x0 := rfl

private lemma vec5_1 {α : Type*} (x0 x1 x2 x3 x4 : α) :
    (![x0, x1, x2, x3, x4] : Fin 5 → α) 1 = x1 := rfl

private lemma vec5_2 {α : Type*} (x0 x1 x2 x3 x4 : α) :
    (![x0, x1, x2, x3, x4] : Fin 5 → α) 2 = x2 := rfl

private lemma vec5_3 {α : Type*} (x0 x1 x2 x3 x4 : α) :
    (![x0, x1, x2, x3, x4] : Fin 5 → α) 3 = x3 := rfl

private lemma vec5_4 {α : Type*} (x0 x1 x2 x3 x4 : α) :
    (![x0, x1, x2, x3, x4] : Fin 5 → α) 4 = x4 := rfl

private lemma vec6_0 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 0 = x0 := rfl

private lemma vec6_1 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 1 = x1 := rfl

private lemma vec6_2 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 2 = x2 := rfl

private lemma vec6_3 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 3 = x3 := rfl

private lemma vec6_4 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 4 = x4 := rfl

private lemma vec6_5 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    (![x0, x1, x2, x3, x4, x5] : Fin 6 → α) 5 = x5 := rfl

private lemma vec7_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 0 = x0 := rfl

private lemma vec7_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 1 = x1 := rfl

private lemma vec7_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 2 = x2 := rfl

private lemma vec7_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 3 = x3 := rfl

private lemma vec7_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 4 = x4 := rfl

private lemma vec7_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 5 = x5 := rfl

private lemma vec7_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) :
    (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → α) 6 = x6 := rfl

private lemma qa_rels :
    (QuadAlg.gy : QuadAlg R2 sR tR) * QuadAlg.gw - QuadAlg.gx * QuadAlg.gv -
      algebraMap R2 (QuadAlg R2 sR tR) sR * QuadAlg.gw = 0 ∧
    (QuadAlg.gy : QuadAlg R2 sR tR) * QuadAlg.gv - QuadAlg.gx * QuadAlg.gx -
      algebraMap R2 (QuadAlg R2 sR tR) sR * QuadAlg.gv = 0 ∧
    (QuadAlg.gz : QuadAlg R2 sR tR) * QuadAlg.gz - QuadAlg.gx * QuadAlg.gv -
      algebraMap R2 (QuadAlg R2 sR tR) sR * QuadAlg.gw -
      algebraMap R2 (QuadAlg R2 sR tR) tR * QuadAlg.gz = 0 ∧
    (QuadAlg.gz : QuadAlg R2 sR tR) * QuadAlg.gw - QuadAlg.gx * QuadAlg.gx -
      algebraMap R2 (QuadAlg R2 sR tR) sR * QuadAlg.gv -
      algebraMap R2 (QuadAlg R2 sR tR) tR * QuadAlg.gw = 0 ∧
    (QuadAlg.gz : QuadAlg R2 sR tR) * QuadAlg.gv - QuadAlg.gx * QuadAlg.gy -
      algebraMap R2 (QuadAlg R2 sR tR) tR * QuadAlg.gv = 0 ∧
    (QuadAlg.gw : QuadAlg R2 sR tR) * QuadAlg.gw - QuadAlg.gx * QuadAlg.gy -
      algebraMap R2 (QuadAlg R2 sR tR) tR * QuadAlg.gv = 0 ∧
    (QuadAlg.gw : QuadAlg R2 sR tR) * QuadAlg.gv - QuadAlg.gx * QuadAlg.gz = 0 ∧
    (QuadAlg.gv : QuadAlg R2 sR tR) * QuadAlg.gv - QuadAlg.gx * QuadAlg.gw = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply QuadAlg.ext; intro i; fin_cases i <;>
      (simp [QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw, QuadAlg.gv,
        QuadAlg.mul_val, QuadAlg.mulDef]; try ring))

private lemma mulDef_val_2 (a b : QuadAlg R2 sR tR) :
    (a * b).val 2 = a.val 0 * b.val 2 + a.val 2 * b.val 0 +
      Polynomial.X * (a.val 1 * b.val 1 + a.val 3 * b.val 4 + a.val 4 * b.val 3) +
      Polynomial.C sR * (a.val 1 * b.val 2 + a.val 2 * b.val 1) +
      Polynomial.C tR * (a.val 2 * b.val 2) := rfl

private lemma mulDef_val_3 (a b : QuadAlg R2 sR tR) :
    (a * b).val 3 = a.val 0 * b.val 3 + a.val 3 * b.val 0 +
      Polynomial.X * (a.val 1 * b.val 2 + a.val 2 * b.val 1 + a.val 4 * b.val 4) +
      Polynomial.C sR * (a.val 1 * b.val 3 + a.val 3 * b.val 1 + a.val 2 * b.val 2) +
      Polynomial.C tR * (a.val 2 * b.val 3 + a.val 3 * b.val 2) := rfl

private lemma mulDef_val_4 (a b : QuadAlg R2 sR tR) :
    (a * b).val 4 = a.val 0 * b.val 4 + a.val 4 * b.val 0 +
      Polynomial.X * (a.val 1 * b.val 3 + a.val 3 * b.val 1 + a.val 2 * b.val 2) +
      Polynomial.C sR * (a.val 1 * b.val 4 + a.val 4 * b.val 1 +
        a.val 2 * b.val 3 + a.val 3 * b.val 2) +
      Polynomial.C tR * (a.val 2 * b.val 4 + a.val 4 * b.val 2 + a.val 3 * b.val 3) := rfl

/-- First-order jet map `QuadAlg R2 sR tR →+* Jet5` evaluating `s = t = 0` and taking degree ≤ 1. -/
private noncomputable def toJet : QuadAlg R2 sR tR →+* Jet5 where
  toFun a :=
    let e0 : R2 →+* ℂ := MvPolynomial.eval 0
    ⟨e0 ((a.val 0).coeff 0),
      ![e0 ((a.val 0).coeff 1), e0 ((a.val 1).coeff 0), e0 ((a.val 2).coeff 0),
        e0 ((a.val 3).coeff 0), e0 ((a.val 4).coeff 0)]⟩
  map_one' := by
    apply Jet5.ext (by simp)
    ext i; fin_cases i <;> simp [Polynomial.coeff_one]
  map_zero' := by
    apply Jet5.ext (by simp)
    ext i; fin_cases i <;> simp
  map_add' a b := by
    apply Jet5.ext (by simp)
    ext i; fin_cases i <;> simp
  map_mul' a b := by
    have hs0 : MvPolynomial.eval (0 : Fin 2 → ℂ) sR = 0 := by simp [sR]
    have ht0 : MvPolynomial.eval (0 : Fin 2 → ℂ) tR = 0 := by simp [tR]
    have hX20 : (Polynomial.X ^ 2 : Polynomial R2).coeff 0 = 0 := by simp
    have hX21 : (Polynomial.X ^ 2 : Polynomial R2).coeff 1 = 0 := by simp
    apply Jet5.ext
    · simp only [Jet5.mul_c, QuadAlg.mul_val, QuadAlg.mulDef, Matrix.cons_val_zero,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, hX20,
        map_mul, zero_mul, mul_zero, sub_zero, add_zero]
    · ext i
      match i with
      | 0 =>
        simp only [Fin.isValue, Jet5.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, QuadAlg.mul_val, QuadAlg.mulDef,
          Polynomial.coeff_add, Polynomial.coeff_sub, coeff_one_mul_poly,
          Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_mul, hX20, hX21,
          map_add, map_sub, map_mul, map_zero, ht0, zero_mul, mul_zero, sub_zero, add_zero]
        ring
      | 1 =>
        simp only [Fin.isValue, Jet5.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val, QuadAlg.mul_val, QuadAlg.mulDef,
          Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, map_add, map_mul, hs0, zero_mul, add_zero]
        ring
      | 2 =>
        simp only [Jet5.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec5_2, mulDef_val_2,
          Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, map_add, map_mul, hs0, ht0, zero_mul, add_zero]
        ring
      | 3 =>
        simp only [Jet5.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec5_3, mulDef_val_3,
          Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, map_add, map_mul, hs0, ht0, zero_mul, add_zero]
        ring
      | 4 =>
        simp only [Jet5.mul_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec5_4, mulDef_val_4,
          Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, map_add, map_mul, hs0, ht0, zero_mul, add_zero]
        ring

private def linRow6 {K : Type*} [CommRing K] (p : Fin 5 → K) (k : Fin 7) : Fin 5 → K :=
  let u0 := -p 0; let u1 := -p 1; let u2 := -p 2; let u3 := -p 3; let u4 := p 4
  match k with
  | 0 => ![u4 ^ 2, 0, 0, u0 ^ 2, 2 * u0 * u4]
  | 1 => ![u0 * u4, u4 ^ 2, 0, u0 * u1, u1 * u4]
  | 2 => ![0, u0 * u4, u4 ^ 2, u0 * u2, u2 * u4]
  | 3 => ![0, 0, u0 * u4, u4 ^ 2 + u0 * u3, u3 * u4]
  | 4 => ![u3 * u4, 0, u1 * u4, u1 * u3, u4 ^ 2]
  | 5 => ![0, 2 * u2 * u4, 0, u2 ^ 2, u4 ^ 2]
  | 6 => ![0, u4 ^ 2, 2 * u3 * u4, u3 ^ 2, 0]

private def linSV {K : Type*} [CommRing K] (p : Fin 5 → K) (k : Fin 7) : K :=
  let u0 := -p 0; let u3 := -p 3; let u4 := p 4
  match k with
  | 0 => 0 | 1 => u0 * u4 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => -u3 * u4 | 6 => 0

private def linTV {K : Type*} [CommRing K] (p : Fin 5 → K) (k : Fin 7) : K :=
  let u0 := -p 0; let u2 := -p 2; let u4 := p 4
  match k with
  | 0 => 0 | 1 => 0 | 2 => u0 * u4 | 3 => 0 | 4 => 0 | 5 => u2 * u4 | 6 => u4 ^ 2

private def buildMat6 {K : Type*} [CommRing K] (rows : Fin 6 → Fin 5 → K) (col5 : Fin 6 → K) :
    Matrix (Fin 6) (Fin 6) K :=
  fun i j => if h : j.val < 5 then rows i ⟨j.val, h⟩ else col5 i

private def idxLin1 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]
private def idxLin2 : Fin 6 → Fin 7 := ![0, 2, 3, 4, 5, 6]

private def M1_sv {K : Type*} [CommRing K] (p : Fin 5 → K) : Matrix (Fin 6) (Fin 6) K :=
  buildMat6 (fun i => linRow6 p (idxLin1 i)) (fun i => linSV p (idxLin1 i))
private def M1_tv {K : Type*} [CommRing K] (p : Fin 5 → K) : Matrix (Fin 6) (Fin 6) K :=
  buildMat6 (fun i => linRow6 p (idxLin1 i)) (fun i => linTV p (idxLin1 i))
private def M2_sv {K : Type*} [CommRing K] (p : Fin 5 → K) : Matrix (Fin 6) (Fin 6) K :=
  buildMat6 (fun i => linRow6 p (idxLin2 i)) (fun i => linSV p (idxLin2 i))
private def M2_tv {K : Type*} [CommRing K] (p : Fin 5 → K) : Matrix (Fin 6) (Fin 6) K :=
  buildMat6 (fun i => linRow6 p (idxLin2 i)) (fun i => linTV p (idxLin2 i))

private def deltaLin {K : Type*} [CommRing K] (p : Fin 5 → K) : K :=
  (M1_sv p).det * (M2_tv p).det - (M1_tv p).det * (M2_sv p).det

private lemma map_deltaLin {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p : Fin 5 → K) :
    φ (deltaLin p) = deltaLin (φ ∘ p) := by
  have hm : ∀ (r : Fin 6 → Fin 5 → K) (c : Fin 6 → K),
      φ (buildMat6 r c).det = (buildMat6 (fun i j => φ (r i j)) (fun i => φ (c i))).det := by
    intro r c
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, buildMat6]
    split_ifs <;> rfl
  have hr : ∀ k j, φ (linRow6 p k j) = linRow6 (φ ∘ p) k j := by
    intro k j; fin_cases k <;> fin_cases j <;>
      simp [linRow6, map_add, map_mul, map_neg, map_pow, map_ofNat]
  have hs : ∀ k, φ (linSV p k) = linSV (φ ∘ p) k := by
    intro k; fin_cases k <;> simp [linSV, map_mul, map_neg]
  have ht : ∀ k, φ (linTV p k) = linTV (φ ∘ p) k := by
    intro k; fin_cases k <;> simp [linTV, map_mul, map_neg, map_pow]
  simp only [deltaLin, map_sub, map_mul, M1_sv, M1_tv, M2_sv, M2_tv, hm, hr, hs, ht]

private lemma deltaLin_witness_int : deltaLin (![0, 0, 0, -1, 1] : Fin 5 → ℤ) = 1 := by
  let p0 : Fin 5 → ℤ := ![0, 0, 0, -1, 1]
  have h1s : (M1_sv p0).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (5 : Fin 6)
    intro i; fin_cases i <;> decide
  have h1t : (M1_tv p0).det = 1 := by
    let L : Matrix (Fin 6) (Fin 6) ℤ :=
      ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
         ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![-1, -1, -2, -1, 1, 1] ]
    let U : Matrix (Fin 6) (Fin 6) ℤ :=
      ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
         ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1] ]
    have hLU : L * M1_tv p0 = U := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> decide
    have hLd : L.det = 1 := by
      rw [det_lowerTri6 L (by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | decide)]
      decide
    have hUd : U.det = 1 := by
      rw [det_upperTri6 U (by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | decide)]
      decide
    have h := congrArg Matrix.det hLU
    rw [Matrix.det_mul, hLd, one_mul, hUd] at h; exact h
  have h2s : (M2_sv p0).det = -1 := by
    let perm : Equiv.Perm (Fin 6) :=
      { toFun := ![0, 5, 1, 2, 3, 4]
        invFun := ![0, 2, 3, 4, 5, 1]
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hsign : Equiv.Perm.sign perm = 1 := by decide
    let L : Matrix (Fin 6) (Fin 6) ℤ :=
      ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
         ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, -1, 1] ]
    let U : Matrix (Fin 6) (Fin 6) ℤ :=
      ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 2, 1, 0, 0], ![0, 0, 1, 0, 0, 0],
         ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1] ]
    have hLU : L * (M2_sv p0).submatrix perm id = U := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> decide
    have hLd : L.det = 1 := by
      rw [det_lowerTri6 L (by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | decide)]
      decide
    have hUd : U.det = -1 := by
      rw [det_upperTri6 U (by
        intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | decide)]
      decide
    have h := congrArg Matrix.det hLU
    rw [Matrix.det_mul, hLd, one_mul, Matrix.det_permute, hsign, Units.val_one,
      Int.cast_one, one_mul, hUd] at h
    exact h
  have h2t : (M2_tv p0).det = 0 := by
    let M' := (M2_tv p0).updateRow 0 (M2_tv p0 0 + (-1 : ℤ) • M2_tv p0 3)
    have hd1 : M'.det = (M2_tv p0).det :=
      Matrix.det_updateRow_add_smul_self (M2_tv p0) (by decide : (0 : Fin 6) ≠ 3) (-1)
    let M'' := M'.updateRow 0 (M' 0 + (1 : ℤ) • M' 4)
    have hd2 : M''.det = M'.det :=
      Matrix.det_updateRow_add_smul_self M' (by decide : (0 : Fin 6) ≠ 4) 1
    rw [← hd1, ← hd2]
    apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 6)
    intro j; fin_cases j <;> decide
  rw [deltaLin, h1s, h1t, h2s, h2t]; norm_num

private lemma deltaLin_witness : deltaLin (![0, 0, 0, -1, 1] : Fin 5 → ℂ) = 1 := by
  have h := congrArg (Int.castRingHom ℂ) deltaLin_witness_int
  rw [map_deltaLin, map_one] at h
  have hcomp : (Int.castRingHom ℂ ∘ (![0, 0, 0, -1, 1] : Fin 5 → ℤ)) =
      (![0, 0, 0, -1, 1] : Fin 5 → ℂ) := by
    ext i; fin_cases i <;> simp
  rwa [hcomp] at h

private noncomputable def linGen (p : Fin 5 → ℂ) (i : Fin 4) : QuadAlg R2 sR tR :=
  (![QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw] i) +
    (MvPolynomial.C (-(p i.castSucc / p 4)) : R2) • (QuadAlg.gv : QuadAlg R2 sR tR)

private noncomputable def linQVec (p : Fin 5 → ℂ) : Fin 7 → QuadAlg R2 sR tR :=
  let u4s : R2 := MvPolynomial.C (p 4 ^ 2)
  let Xg := linGen p 0; let Yg := linGen p 1; let Zg := linGen p 2; let Wg := linGen p 3
  ![ u4s • (Xg * Xg), u4s • (Xg * Yg), u4s • (Xg * Zg), u4s • (Xg * Wg),
     u4s • (Yg * Wg - sR • Wg), u4s • (Zg * Zg - sR • Wg - tR • Zg), u4s • (Wg * Wg) ]

private noncomputable def linDeg2 : Fin 5 → QuadAlg R2 sR tR :=
  ![ QuadAlg.gx * QuadAlg.gx, QuadAlg.gx * QuadAlg.gy, QuadAlg.gx * QuadAlg.gz,
     QuadAlg.gx * QuadAlg.gw, QuadAlg.gx * QuadAlg.gv ]

private lemma lin_qVec_decomp_03 (p : Fin 5 → ℂ) (hp4 : p 4 ≠ 0) :
    let gvA : QuadAlg R2 sR tR := QuadAlg.gv
    (linQVec p 0 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 0 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 0) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 0) : R2) • (tR • gvA)) ∧
    (linQVec p 1 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 1 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 1) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 1) : R2) • (tR • gvA)) ∧
    (linQVec p 2 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 2 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 2) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 2) : R2) • (tR • gvA)) ∧
    (linQVec p 3 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 3 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 3) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 3) : R2) • (tR • gvA)) := by
  dsimp only
  obtain ⟨_, h_yv, _, _, h_zv, _, h_wv, h_vv⟩ := qa_rels
  let gvA : QuadAlg R2 sR tR := QuadAlg.gv
  let cA (z : ℂ) : QuadAlg R2 sR tR := algebraMap R2 (QuadAlg R2 sR tR) (MvPolynomial.C z)
  have hmul_p4 : ∀ z : ℂ, cA (p 4) * cA (-(z / p 4)) = -cA z := fun z => by
    dsimp only [cA]
    rw [← map_mul, ← map_mul, show p 4 * -(z / p 4) = -z by field_simp [hp4], map_neg, map_neg]
  have hx : cA (p 4) * linGen p 0 = cA (p 4) * QuadAlg.gx - cA (p 0) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc, Matrix.cons_val_zero]
    change cA (p 4) * QuadAlg.gx + cA (p 4) * cA (-(p 0 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  have hy : cA (p 4) * linGen p 1 = cA (p 4) * QuadAlg.gy - cA (p 1) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc, Matrix.cons_val_one,
      Matrix.cons_val]
    change cA (p 4) * QuadAlg.gy + cA (p 4) * cA (-(p 1 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  have hz : cA (p 4) * linGen p 2 = cA (p 4) * QuadAlg.gz - cA (p 2) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc]
    change cA (p 4) * QuadAlg.gz + cA (p 4) * cA (-(p 2 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  have hw : cA (p 4) * linGen p 3 = cA (p 4) * QuadAlg.gw - cA (p 3) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc]
    change cA (p 4) * QuadAlg.gw + cA (p 4) * cA (-(p 3 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  dsimp only [cA, gvA] at hx hy hz hw
  let Xg := linGen p 0; let Yg := linGen p 1; let Zg := linGen p 2; let Wg := linGen p 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [linQVec, linDeg2, linRow6, linSV, linTV, Fin.sum_univ_five,
      vec7_0, vec7_1, vec7_2, vec7_3, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
      Algebra.smul_def, map_add, map_mul, map_neg, map_pow, map_zero, map_ofNat]
  · rw [show cA (p 4) ^ 2 * (Xg * Xg) = (cA (p 4) * Xg) * (cA (p 4) * Xg) by ring]
    dsimp only [cA, Xg]; rw [hx]; linear_combination cA (p 0) ^ 2 * h_vv
  · rw [show cA (p 4) ^ 2 * (Xg * Yg) = (cA (p 4) * Xg) * (cA (p 4) * Yg) by ring]
    dsimp only [cA, Xg, Yg]; rw [hx, hy]
    linear_combination (-cA (p 0) * cA (p 4)) * h_yv + (cA (p 0) * cA (p 1)) * h_vv
  · rw [show cA (p 4) ^ 2 * (Xg * Zg) = (cA (p 4) * Xg) * (cA (p 4) * Zg) by ring]
    dsimp only [cA, Xg, Zg]; rw [hx, hz]
    linear_combination (-cA (p 0) * cA (p 4)) * h_zv + (cA (p 0) * cA (p 2)) * h_vv
  · rw [show cA (p 4) ^ 2 * (Xg * Wg) = (cA (p 4) * Xg) * (cA (p 4) * Wg) by ring]
    dsimp only [cA, Xg, Wg]; rw [hx, hw]
    linear_combination (-cA (p 0) * cA (p 4)) * h_wv + (cA (p 0) * cA (p 3)) * h_vv

private lemma lin_qVec_decomp_46 (p : Fin 5 → ℂ) (hp4 : p 4 ≠ 0) :
    let gvA : QuadAlg R2 sR tR := QuadAlg.gv
    (linQVec p 4 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 4 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 4) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 4) : R2) • (tR • gvA)) ∧
    (linQVec p 5 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 5 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 5) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 5) : R2) • (tR • gvA)) ∧
    (linQVec p 6 = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p 6 j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p 6) : R2) • (sR • gvA) +
      (MvPolynomial.C (linTV p 6) : R2) • (tR • gvA)) := by
  dsimp only
  obtain ⟨h_yw, h_yv, h_zz, _, h_zv, h_ww, h_wv, h_vv⟩ := qa_rels
  let gvA : QuadAlg R2 sR tR := QuadAlg.gv
  let cA (z : ℂ) : QuadAlg R2 sR tR := algebraMap R2 (QuadAlg R2 sR tR) (MvPolynomial.C z)
  have hmul_p4 : ∀ z : ℂ, cA (p 4) * cA (-(z / p 4)) = -cA z := fun z => by
    dsimp only [cA]
    rw [← map_mul, ← map_mul, show p 4 * -(z / p 4) = -z by field_simp [hp4], map_neg, map_neg]
  have hy : cA (p 4) * linGen p 1 = cA (p 4) * QuadAlg.gy - cA (p 1) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc, Matrix.cons_val_one,
      Matrix.cons_val]
    change cA (p 4) * QuadAlg.gy + cA (p 4) * cA (-(p 1 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  have hz : cA (p 4) * linGen p 2 = cA (p 4) * QuadAlg.gz - cA (p 2) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc]
    change cA (p 4) * QuadAlg.gz + cA (p 4) * cA (-(p 2 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  have hw : cA (p 4) * linGen p 3 = cA (p 4) * QuadAlg.gw - cA (p 3) * gvA := by
    simp only [linGen, gvA, Algebra.smul_def, mul_add, ← mul_assoc]
    change cA (p 4) * QuadAlg.gw + cA (p 4) * cA (-(p 3 / p 4)) * QuadAlg.gv = _
    rw [hmul_p4]; ring
  dsimp only [cA, gvA] at hy hz hw
  let Yg := linGen p 1; let Zg := linGen p 2; let Wg := linGen p 3
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [linQVec, linDeg2, linRow6, linSV, linTV, Fin.sum_univ_five,
      vec7_4, vec7_5, vec7_6, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
      Algebra.smul_def, map_mul, map_neg, map_pow, map_zero, map_ofNat]
  · rw [show cA (p 4) ^ 2 * (Yg * Wg - algebraMap R2 (QuadAlg R2 sR tR) sR * Wg) =
        (cA (p 4) * Yg) * (cA (p 4) * Wg) -
          algebraMap R2 (QuadAlg R2 sR tR) sR * cA (p 4) * (cA (p 4) * Wg) by ring]
    dsimp only [cA, Yg, Wg]; rw [hy, hw]
    linear_combination cA (p 4) ^ 2 * h_yw + (-cA (p 3) * cA (p 4)) * h_yv +
      (-cA (p 1) * cA (p 4)) * h_wv + (cA (p 1) * cA (p 3)) * h_vv
  · rw [show cA (p 4) ^ 2 * (Zg * Zg - algebraMap R2 (QuadAlg R2 sR tR) sR * Wg -
          algebraMap R2 (QuadAlg R2 sR tR) tR * Zg) =
        (cA (p 4) * Zg) * (cA (p 4) * Zg) -
          algebraMap R2 (QuadAlg R2 sR tR) sR * cA (p 4) * (cA (p 4) * Wg) -
          algebraMap R2 (QuadAlg R2 sR tR) tR * cA (p 4) * (cA (p 4) * Zg) by ring]
    dsimp only [cA, Zg, Wg]; rw [hz, hw]
    linear_combination cA (p 4) ^ 2 * h_zz + (-2 * cA (p 2) * cA (p 4)) * h_zv +
      cA (p 2) ^ 2 * h_vv
  · rw [show cA (p 4) ^ 2 * (Wg * Wg) = (cA (p 4) * Wg) * (cA (p 4) * Wg) by ring]
    dsimp only [cA, Wg]; rw [hw]
    linear_combination cA (p 4) ^ 2 * h_ww + (-2 * cA (p 3) * cA (p 4)) * h_wv +
      cA (p 3) ^ 2 * h_vv

private lemma lin_qVec_decomp (p : Fin 5 → ℂ) (hp4 : p 4 ≠ 0) (k : Fin 7) :
    linQVec p k = (∑ j : Fin 5, (MvPolynomial.C (linRow6 p k j) : R2) • linDeg2 j) +
      (MvPolynomial.C (linSV p k) : R2) • (sR • (QuadAlg.gv : QuadAlg R2 sR tR)) +
      (MvPolynomial.C (linTV p k) : R2) • (tR • (QuadAlg.gv : QuadAlg R2 sR tR)) := by
  have h03 := lin_qVec_decomp_03 p hp4
  have h46 := lin_qVec_decomp_46 p hp4
  match k with
  | 0 => exact h03.1
  | 1 => exact h03.2.1
  | 2 => exact h03.2.2.1
  | 3 => exact h03.2.2.2
  | 4 => exact h46.1
  | 5 => exact h46.2.1
  | 6 => exact h46.2.2

private lemma not_linearProjPreservesFlatness : ¬ LinearProjPreservesFlatness := by
  intro hLin
  obtain ⟨P, hPne, hP⟩ := hLin 2 4 (by norm_num) I0 isFlatAffineCurveFamily_I0
  let Hlin : MvPolynomial (Fin 5) ℂ :=
    deltaLin (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ) * MvPolynomial.X 4 *
      (MvPolynomial.X 4 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 3)
  have hHlin_ne : Hlin ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![0, 0, 0, -1, 1] : Fin 5 → ℂ)) h0
    simp only [Hlin, map_mul, map_sub, map_pow, map_zero, map_deltaLin,
      MvPolynomial.eval_X] at hev
    have hcomp : (MvPolynomial.eval (![0, 0, 0, -1, 1] : Fin 5 → ℂ) ∘
        (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)) = ![0, 0, 0, -1, 1] := by
      ext i; simp
    rw [hcomp, deltaLin_witness] at hev
    simp at hev
  obtain ⟨p, hp⟩ := exists_eval_ne_zero (P * Hlin) (mul_ne_zero hPne hHlin_ne)
  rw [map_mul] at hp
  have hpP : MvPolynomial.eval p P ≠ 0 := left_ne_zero_of_mul hp
  have hpH : MvPolynomial.eval p Hlin ≠ 0 := right_ne_zero_of_mul hp
  simp only [Hlin, map_mul, map_sub, map_pow, map_deltaLin, MvPolynomial.eval_X] at hpH
  have hcomp_p : (MvPolynomial.eval p ∘ (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)) = p := by
    ext i; simp
  rw [hcomp_p] at hpH
  have hdel : deltaLin p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hpH)
  have hp4 : p 4 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hpH)
  have hdisj_val : p 4 ^ 2 - p 0 * p 3 ≠ 0 := right_ne_zero_of_mul hpH
  have hFlatOrig : Module.Flat R2 (linearProjImageRing 2 4 I0 p) :=
    hP p hpP hp4 (pointDisjoint_I0 hdisj_val)
  -- Transfer linearProjImageRing along quadEquiv to B : Subalgebra R2 (QuadAlg R2 sR tR)
  let eqA := QuadAlg.quadEquiv R2 sR tR
  let B : Subalgebra R2 (QuadAlg R2 sR tR) :=
    ((eqA.toAlgHom).comp (linearProjHom 2 4 I0 p)).range
  have hFlatB : Module.Flat R2 B := by
    let eB : linearProjImageRing 2 4 I0 p ≃ₗ[R2] B :=
      { toFun := fun x => ⟨eqA x.1, by
          rcases x.2 with ⟨y, hy⟩
          exact ⟨y, congrArg eqA hy⟩⟩
        invFun := fun z => ⟨eqA.symm z.1, by
          rcases z.2 with ⟨y, hy⟩
          exact ⟨y, eqA.injective (by
            rw [eqA.apply_symm_apply]
            exact hy)⟩⟩
        left_inv := fun x => Subtype.ext (eqA.symm_apply_apply x.1)
        right_inv := fun z => Subtype.ext (eqA.apply_symm_apply z.1)
        map_add' := fun x y => Subtype.ext (map_add eqA x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul eqA r x.1) }
    exact Module.Flat.of_linearEquiv eB.symm
  -- Generators of B in QuadAlg R2 sR tR
  let a := -(p 0 / p 4); let b := -(p 1 / p 4); let c := -(p 2 / p 4); let d := -(p 3 / p 4)
  let Xg := linGen p 0; let Yg := linGen p 1; let Zg := linGen p 2; let Wg := linGen p 3
  have hgen : ∀ i : Fin 4,
      (eqA.toAlgHom.comp (linearProjHom 2 4 I0 p)) (MvPolynomial.X i) = linGen p i := by
    intro i
    change eqA (linearProjHom 2 4 I0 p (MvPolynomial.X i)) = linGen p i
    simp only [linearProjHom, MvPolynomial.aeval_X]
    change QuadAlg.evalToQuad R2 sR tR _ = _
    match i with
    | 0 => simp [QuadAlg.evalToQuad, linGen, Algebra.smul_def, Fin.last]; try ring
    | 1 => simp [QuadAlg.evalToQuad, linGen, Algebra.smul_def, Fin.last]; try ring
    | 2 => simp [QuadAlg.evalToQuad, linGen, Algebra.smul_def, Fin.last]; try ring
    | 3 => simp [QuadAlg.evalToQuad, linGen, Algebra.smul_def, Fin.last]; try ring
  have hXmem : Xg ∈ B := ⟨MvPolynomial.X 0, by simpa using hgen 0⟩
  have hYmem : Yg ∈ B := ⟨MvPolynomial.X 1, by simpa using hgen 1⟩
  have hZmem : Zg ∈ B := ⟨MvPolynomial.X 2, by simpa using hgen 2⟩
  have hWmem : Wg ∈ B := ⟨MvPolynomial.X 3, by simpa using hgen 3⟩
  -- Non-membership: gv ∉ B via toJet and Jet5.kerSubring a b c d
  have hgv_notMem : (QuadAlg.gv : QuadAlg R2 sR tR) ∉ B := by
    intro hmem
    rcases hmem with ⟨q, hq⟩
    have hker : ∀ r : MvPolynomial (Fin 4) R2,
        toJet ((eqA.toAlgHom.comp (linearProjHom 2 4 I0 p)) r) ∈ Jet5.kerSubring a b c d := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C coeffR =>
        have hc : (eqA.toAlgHom.comp (linearProjHom 2 4 I0 p)) (MvPolynomial.C coeffR) =
            algebraMap R2 (QuadAlg R2 sR tR) coeffR := AlgHom.commutes _ coeffR
        rw [hc]
        change (toJet (algebraMap R2 _ coeffR)).v 4 - _ = 0
        simp [toJet]
      | add r1 r2 h1 h2 => rw [map_add, map_add]; exact (Jet5.kerSubring a b c d).add_mem h1 h2
      | mul_X r1 i h1 =>
        rw [map_mul, map_mul, hgen i]
        apply (Jet5.kerSubring a b c d).mul_mem h1
        match i with
        | 0 =>
          change (toJet _).v 4 - _ = 0
          simp [linGen, toJet, QuadAlg.gx, QuadAlg.gv, QuadAlg.smul_K_val, a]
        | 1 =>
          change (toJet _).v 4 - _ = 0
          simp [linGen, toJet, QuadAlg.gy, QuadAlg.gv, QuadAlg.smul_K_val, b]
        | 2 =>
          change (toJet _).v 4 - _ = 0
          simp [linGen, toJet, QuadAlg.gz, QuadAlg.gv, QuadAlg.smul_K_val, c]
        | 3 =>
          change (toJet _).v 4 - _ = 0
          simp [linGen, toJet, QuadAlg.gw, QuadAlg.gv, QuadAlg.smul_K_val, d]
    have hgv_ker := hker q
    rw [show (eqA.toAlgHom.comp (linearProjHom 2 4 I0 p)) q = QuadAlg.gv from hq] at hgv_ker
    change (toJet QuadAlg.gv).v 4 - _ = 0 at hgv_ker
    simp [toJet, QuadAlg.gv] at hgv_ker
  -- Show sR • gv ∈ B and tR • gv ∈ B via Cramer's rule on M1 and M2!
  let cR : ℂ → R2 := MvPolynomial.C
  let qVec := linQVec p
  let deg2 := linDeg2
  have hqMem : ∀ k : Fin 7, qVec k ∈ B := by
    intro k
    fin_cases k
    · exact B.smul_mem (B.mul_mem hXmem hXmem) _
    · exact B.smul_mem (B.mul_mem hXmem hYmem) _
    · exact B.smul_mem (B.mul_mem hXmem hZmem) _
    · exact B.smul_mem (B.mul_mem hXmem hWmem) _
    · exact B.smul_mem (B.sub_mem (B.mul_mem hYmem hWmem) (B.smul_mem hWmem sR)) _
    · exact B.smul_mem (B.sub_mem (B.sub_mem (B.mul_mem hZmem hZmem) (B.smul_mem hWmem sR))
        (B.smul_mem hZmem tR)) _
    · exact B.smul_mem (B.mul_mem hWmem hWmem) _
  have hqDecomp : ∀ k : Fin 7,
      qVec k = (∑ j : Fin 5, cR (linRow6 p k j) • deg2 j) +
        cR (linSV p k) • (sR • QuadAlg.gv) +
        cR (linTV p k) • (tR • QuadAlg.gv) :=
    lin_qVec_decomp p hp4
  have hCramer : ∀ (idx : Fin 6 → Fin 7),
      let Msv := buildMat6 (fun i => linRow6 p (idx i)) (fun i => linSV p (idx i))
      let Mtv := buildMat6 (fun i => linRow6 p (idx i)) (fun i => linTV p (idx i))
      (cR Msv.det * sR + cR Mtv.det * tR) •
        (QuadAlg.gv : QuadAlg R2 sR tR) ∈ B := by
    intro idx Msv Mtv
    let w : Fin 6 → ℂ := fun i => Msv.adjugate (Fin.last 5) i
    have hsum_mem : ∑ i : Fin 6, cR (w i) • qVec (idx i) ∈ B :=
      B.sum_mem fun i _ => B.smul_mem (hqMem (idx i)) _
    have hsum_eq : ∑ i : Fin 6, cR (w i) • qVec (idx i) =
        (cR Msv.det * sR + cR Mtv.det * tR) •
          (QuadAlg.gv : QuadAlg R2 sR tR) := by
      simp_rw [hqDecomp, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hdeg0 : ∑ j : Fin 5, ∑ i : Fin 6,
          cR (w i) • (cR (linRow6 p (idx i) j) • deg2 j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        have hcol : ∑ i : Fin 6, w i * linRow6 p (idx i) j = 0 := by
          have h := congrFun (congrFun (Matrix.adjugate_mul Msv) (Fin.last 5)) j.castSucc
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
          have hne : Fin.last 5 ≠ j.castSucc := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          simp only [hne, ↓reduceIte, mul_zero] at h
          convert h using 2 with i
          simp [w, Msv, buildMat6, j.isLt]
        simp_rw [smul_smul, cR, ← MvPolynomial.C_mul, ← Finset.sum_smul, ← map_sum, hcol,
          map_zero, zero_smul]
      have hsv : ∑ i : Fin 6, cR (w i) •
          (cR (linSV p (idx i)) • (sR • (QuadAlg.gv : QuadAlg R2 sR tR))) =
          (cR Msv.det * sR) • QuadAlg.gv := by
        have hcol : ∑ i : Fin 6, w i * linSV p (idx i) = Msv.det := by
          have h := congrFun (congrFun (Matrix.adjugate_mul Msv) (Fin.last 5)) (Fin.last 5)
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one] at h
          convert h using 2 with i
          simp [w, Msv, buildMat6]
        simp_rw [smul_smul, ← mul_assoc, cR, ← MvPolynomial.C_mul, ← Finset.sum_smul,
          ← Finset.sum_mul, ← map_sum, hcol]
      have htv : ∑ i : Fin 6, cR (w i) •
          (cR (linTV p (idx i)) • (tR • (QuadAlg.gv : QuadAlg R2 sR tR))) =
          (cR Mtv.det * tR) • QuadAlg.gv := by
        have hw_eq : ∀ i : Fin 6, w i = Mtv.adjugate (Fin.last 5) i := fun i =>
          adjugate_last_eq Msv Mtv (fun r c hc => by
            have hlt : c.val < 5 := by
              have := c.isLt
              by_contra hge
              exact hc (Fin.ext (by simp; omega))
            simp [Msv, Mtv, buildMat6, hlt]) i
        have hcol : ∑ i : Fin 6, w i * linTV p (idx i) = Mtv.det := by
          have h := congrFun (congrFun (Matrix.adjugate_mul Mtv) (Fin.last 5)) (Fin.last 5)
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one] at h
          convert h using 2 with i
          simp [hw_eq i, Mtv, buildMat6]
        simp_rw [smul_smul, ← mul_assoc, cR, ← MvPolynomial.C_mul, ← Finset.sum_smul,
          ← Finset.sum_mul, ← map_sum, hcol]
      rw [hdeg0, zero_add, hsv, htv, ← add_smul]
    rwa [← hsum_eq]
  have hL1 := hCramer idxLin1
  have hL2 := hCramer idxLin2
  let P1 := (M1_sv p).det; let Q1 := (M1_tv p).det
  let P2 := (M2_sv p).det; let Q2 := (M2_tv p).det
  have hsv_mem : embedS Polynomial.X • (QuadAlg.gv : QuadAlg R2 sR tR) ∈ B := by
    have hcomb := B.smul_mem (B.sub_mem (B.smul_mem hL1 (cR Q2))
      (B.smul_mem hL2 (cR Q1))) (cR (deltaLin p)⁻¹)
    have heq : cR (deltaLin p)⁻¹ •
        (cR Q2 • ((cR P1 * sR + cR Q1 * tR) • (QuadAlg.gv : QuadAlg R2 sR tR)) -
          cR Q1 • ((cR P2 * sR + cR Q2 * tR) • (QuadAlg.gv : QuadAlg R2 sR tR))) =
        embedS Polynomial.X • (QuadAlg.gv : QuadAlg R2 sR tR) := by
      simp only [smul_smul, ← sub_smul, embedS, Polynomial.aeval_X]
      congr 1
      have hdel_eq : cR (deltaLin p)⁻¹ * (cR Q2 * cR P1 - cR Q1 * cR P2) = 1 := by
        simp only [cR]
        rw [← map_mul, ← map_mul, ← map_sub, ← map_mul,
          show Q2 * P1 - Q1 * P2 = deltaLin p by dsimp [P1, Q1, P2, Q2, deltaLin]; ring,
          inv_mul_cancel₀ hdel, map_one]
      linear_combination sR * hdel_eq
    rwa [← heq]
  have htv_mem : embedT Polynomial.X • (QuadAlg.gv : QuadAlg R2 sR tR) ∈ B := by
    have hcomb := B.smul_mem (B.sub_mem (B.smul_mem hL2 (cR P1))
      (B.smul_mem hL1 (cR P2))) (cR (deltaLin p)⁻¹)
    have heq : cR (deltaLin p)⁻¹ •
        (cR P1 • ((cR P2 * sR + cR Q2 * tR) • (QuadAlg.gv : QuadAlg R2 sR tR)) -
          cR P2 • ((cR P1 * sR + cR Q1 * tR) • (QuadAlg.gv : QuadAlg R2 sR tR))) =
        embedT Polynomial.X • (QuadAlg.gv : QuadAlg R2 sR tR) := by
      simp only [smul_smul, ← sub_smul, embedT, Polynomial.aeval_X]
      congr 1
      have hdel_eq : cR (deltaLin p)⁻¹ * (cR P1 * cR Q2 - cR P2 * cR Q1) = 1 := by
        simp only [cR]
        rw [← map_mul, ← map_mul, ← map_sub, ← map_mul,
          show P1 * Q2 - P2 * Q1 = deltaLin p by dsimp [P1, Q1, P2, Q2, deltaLin]; ring,
          inv_mul_cancel₀ hdel, map_one]
      linear_combination tR * hdel_eq
    rwa [← heq]
  exact not_flat_of_coprime_annihilator QuadAlg.torsionFree_of_isDomain B QuadAlg.gv hgv_notMem
    Polynomial.X_ne_zero Polynomial.X_ne_zero hsv_mem htv_mem hFlatB

/-! #### Section 7: Disproof of CentralProjPreservesFlatness -/

private noncomputable def centRow {K : Type*} [CommRing K] (p : Fin 5 → K) (k : Fin 7) :
    Fin 6 → MvPolynomial (Fin 2) K :=
  let c (v : K) : MvPolynomial (Fin 2) K := MvPolynomial.C v
  let s : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let t : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let p0 := p 0; let p1 := p 1; let p2 := p 2; let p3 := p 3; let p4 := p 4
  let mkR (c0 cx cy cz cw cv : MvPolynomial (Fin 2) K) : Fin 6 → MvPolynomial (Fin 2) K :=
    ![c0 + c p4 * cv, cx, cy, cz, cw, cv]
  match k with
  | 0 => mkR (c (p1 * p3 - p0 * p4)) (c p4) (c (-p3)) 0 (c (-p1) + s) (c p0)
  | 1 => mkR (c (p1 * p4 - p0 ^ 2)) (c (2 * p0)) (c (-p4)) 0 0 (c (-p1) + s)
  | 2 => mkR (c (p2 * p3 - p0 ^ 2)) (c (2 * p0)) 0 (c (-p3)) (c (-p2) + t) s
  | 3 => mkR (c (p2 * p4 - p0 * p1)) (c p1) (c p0) (c (-p4)) 0 (c (-p2) + t)
  | 4 => mkR (c (p3 ^ 2 - p0 * p1)) (c p1) (c p0) 0 (c (-2 * p3)) t
  | 5 => mkR (c (p3 * p4 - p0 * p2)) (c p2) 0 (c p0) (c (-p4)) (c (-p3))
  | 6 => mkR (c (p4 ^ 2 - p0 * p3)) (c p3) 0 0 (c p0) (c (-2 * p4))

private def idxCent1 : Fin 6 → Fin 7 := ![0, 1, 3, 4, 5, 6]
private def idxCent2 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 5, 6]

private noncomputable def N1 {K : Type*} [CommRing K] (p : Fin 5 → K) :
    Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 2) K) :=
  fun i => centRow p (idxCent1 i)

private noncomputable def N2 {K : Type*} [CommRing K] (p : Fin 5 → K) :
    Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 2) K) :=
  fun i => centRow p (idxCent2 i)

private noncomputable def mon2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private noncomputable def polyInS {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (b : ℕ) :
    Polynomial K :=
  Polynomial.C (MvPolynomial.coeff (mon2 0 b) f) +
    Polynomial.C (MvPolynomial.coeff (mon2 1 b) f) * Polynomial.X +
    Polynomial.C (MvPolynomial.coeff (mon2 2 b) f) * Polynomial.X ^ 2

private noncomputable def polyInT {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a : ℕ) :
    Polynomial K :=
  Polynomial.C (MvPolynomial.coeff (mon2 a 0) f) +
    Polynomial.C (MvPolynomial.coeff (mon2 a 1) f) * Polynomial.X +
    Polynomial.C (MvPolynomial.coeff (mon2 a 2) f) * Polynomial.X ^ 2

private noncomputable def centR1 {K : Type*} [CommRing K] (p : Fin 5 → K) : Polynomial K :=
  let f1 := (N1 p).det; let f2 := (N2 p).det
  let a1 := polyInS f1 0; let b1 := polyInS f1 1
  let a2 := polyInS f2 0; let b2 := polyInS f2 1; let c2 := polyInS f2 2
  b1 ^ 2 * a2 - b1 * a1 * b2 + a1 ^ 2 * c2

private noncomputable def centR2 {K : Type*} [CommRing K] (p : Fin 5 → K) : Polynomial K :=
  let f1 := (N1 p).det; let f2 := (N2 p).det
  let al1 := polyInT f1 0; let be1 := polyInT f1 1; let ga1 := polyInT f1 2
  let al2 := polyInT f2 0; let be2 := polyInT f2 1; let ga2 := polyInT f2 2
  let M0 := al1 * ga2 - al2 * ga1
  let M1 := be1 * ga2 - be2 * ga1
  let M2 := al1 * be2 - al2 * be1
  M0 ^ 2 - M1 * M2

private lemma map_centRow {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (p : Fin 5 → K) (k : Fin 7) (j : Fin 6) :
    MvPolynomial.map φ (centRow p k j) = centRow (φ ∘ p) k j := by
  fin_cases k <;> fin_cases j <;>
    simp [centRow, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]

private lemma map_N1_det {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p : Fin 5 → K) :
    MvPolynomial.map φ (N1 p).det = (N1 (φ ∘ p)).det := by
  rw [RingHom.map_det]; congr 1
  refine Matrix.ext fun i j => map_centRow φ p (idxCent1 i) j

private lemma map_N2_det {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p : Fin 5 → K) :
    MvPolynomial.map φ (N2 p).det = (N2 (φ ∘ p)).det := by
  rw [RingHom.map_det]; congr 1
  refine Matrix.ext fun i j => map_centRow φ p (idxCent2 i) j

private lemma map_centR1 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p : Fin 5 → K) :
    (centR1 p).map φ = centR1 (φ ∘ p) := by
  have hS : ∀ f b, (polyInS f b).map φ = polyInS (MvPolynomial.map φ f) b := by
    intro f b; simp [polyInS, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, MvPolynomial.coeff_map]
  simp only [centR1, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, hS, map_N1_det, map_N2_det]

private lemma map_centR2 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (p : Fin 5 → K) :
    (centR2 p).map φ = centR2 (φ ∘ p) := by
  have hT : ∀ f a, (polyInT f a).map φ = polyInT (MvPolynomial.map φ f) a := by
    intro f a; simp [polyInT, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, MvPolynomial.coeff_map]
  simp only [centR2, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, hT, map_N1_det, map_N2_det]

private def perm503421 : Equiv.Perm (Fin 6) where
  toFun := ![5, 0, 3, 4, 2, 1]
  invFun := ![1, 5, 4, 2, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma sign_perm503421 : Equiv.Perm.sign perm503421 = 1 := by decide

private lemma cent_witness_f1 :
    (N1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).det = -2 * sR - 2 * tR - sR ^ 2 - sR * tR := by
  let M1_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![-1, 0, 0, 0, 1, -2], ![0, 1, 0, 0, s, 1], ![t, 0, 1, 0, 0, t],
       ![-1, 1, 0, 1, -1, 0], ![t, 0, 1, -1, 0, -1 + t], ![-1 + s, 2, -1, 0, 0, s] ]
  let L_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![t, 0, 1, 0, 0, 0],
       ![-1, -1, 0, 1, 0, 0], ![-1, -1, -1, 1, 1, 0], ![-1 + t + s, -2, 1, 0, 0, 1] ]
  let U_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![-1, 0, 0, 0, 1, -2], ![0, 1, 0, 0, s, 1], ![0, 0, 1, 0, t, -t],
       ![0, 0, 0, 1, -2 - s, 1], ![0, 0, 0, 0, -2 - s, 0],
       ![0, 0, 0, 0, -1 + t - s, -t - s] ]
  have hM1c : (N1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).submatrix perm503421 id = M1_f sR tR := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp [N1, idxCent1, centRow, perm503421, M1_f, sR, tR, map_ofNat]; try ring)
  have hLMU : ∀ s t : R2, L_f s t * M1_f s t = U_f s t := by
    intro s t
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;>
      (dsimp [L_f, M1_f, U_f]; simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]; ring)
  have hLdet : (L_f sR tR).det = 1 := by
    rw [det_lowerTri6 (L_f sR tR) (by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl)]
    change (1 : R2) * 1 * 1 * 1 * 1 * 1 = 1; ring
  have hUdet : (U_f sR tR).det = -2 * sR - 2 * tR - sR ^ 2 - sR * tR := by
    rw [det_block42 (U_f sR tR)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)]
    dsimp [U_f]; simp only [vec6_2, vec6_3, vec6_4, vec6_5]; ring
  have hmul := hLMU sR tR
  rw [← hM1c] at hmul
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_permute, sign_perm503421,
      Units.val_one, Int.cast_one, one_mul] at hdet
  exact hdet.trans hUdet

private lemma cent_witness_f2 :
    (N2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).det = sR - 2 * tR + sR ^ 2 - sR * tR + tR ^ 2 := by
  let M2_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![-1, 0, 0, 0, 1, -2], ![0, 1, 0, 0, s, 1], ![t, 0, 1, -1, 0, -1 + t],
       ![-1, 1, 0, 1, -1, 0], ![-1 + s, 2, 0, 0, -1 + t, s], ![-1 + s, 2, -1, 0, 0, s] ]
  let L_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![t, 0, 1, 0, 0, 0],
       ![-1, -1, 0, 1, 0, 0], ![-1 + s, -2, 0, 0, 1, 0], ![-2 + t + s, -3, 1, 1, 0, 1] ]
  let U_f : R2 → R2 → Matrix (Fin 6) (Fin 6) R2 := fun s t =>
    ![ ![-1, 0, 0, 0, 1, -2], ![0, 1, 0, 0, s, 1], ![0, 0, 1, -1, t, -1 - t],
       ![0, 0, 0, 1, -2 - s, 1], ![0, 0, 0, 0, -2 + t - s, -s],
       ![0, 0, 0, 0, -3 + t - 2 * s, -t - s] ]
  have hM2c : (N2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).submatrix perm503421 id = M2_f sR tR := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp [N2, idxCent2, centRow, perm503421, M2_f, sR, tR, map_ofNat]; try ring)
  have hLMU : ∀ s t : R2, L_f s t * M2_f s t = U_f s t := by
    intro s t
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;>
      (dsimp [L_f, M2_f, U_f]; simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]; ring)
  have hLdet : (L_f sR tR).det = 1 := by
    rw [det_lowerTri6 (L_f sR tR) (by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl)]
    change (1 : R2) * 1 * 1 * 1 * 1 * 1 = 1; ring
  have hUdet : (U_f sR tR).det = sR - 2 * tR + sR ^ 2 - sR * tR + tR ^ 2 := by
    rw [det_block42 (U_f sR tR)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)
      (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | rfl)]
    dsimp [U_f]; simp only [vec6_2, vec6_3, vec6_4, vec6_5]; ring
  have hmul := hLMU sR tR
  rw [← hM2c] at hmul
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_permute, sign_perm503421,
      Units.val_one, Int.cast_one, one_mul] at hdet
  exact hdet.trans hUdet

private lemma coeff_mon2_sR_tR (a b c d : ℕ) :
    MvPolynomial.coeff (mon2 a b) (sR ^ c * tR ^ d) = if a = c ∧ b = d then (1 : ℂ) else 0 := by
  have hpow : sR ^ c * tR ^ d = MvPolynomial.monomial (mon2 c d) (1 : ℂ) := by
    simp only [sR, tR, mon2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  rw [hpow, MvPolynomial.coeff_monomial]
  have hiff : mon2 c d = mon2 a b ↔ a = c ∧ b = d := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [mon2] at h0 h1; exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp [hiff]

private lemma cent_witness_R1_R2 :
    (centR1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).coeff 1 = 12 ∧
    (centR2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).coeff 1 = -6 := by
  have hf1 := cent_witness_f1
  have hf2 := cent_witness_f2
  have hc1 : ∀ a b : ℕ, MvPolynomial.coeff (mon2 a b) (N1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).det =
      (if a = 1 ∧ b = 0 then -2 else 0) + (if a = 0 ∧ b = 1 then -2 else 0) +
      (if a = 2 ∧ b = 0 then -1 else 0) + (if a = 1 ∧ b = 1 then -1 else 0) := by
    intro a b; rw [hf1]
    have hrew : -2 * sR - 2 * tR - sR ^ 2 - sR * tR =
        MvPolynomial.C (-2) * (sR ^ 1 * tR ^ 0) + MvPolynomial.C (-2) * (sR ^ 0 * tR ^ 1) +
        MvPolynomial.C (-1) * (sR ^ 2 * tR ^ 0) + MvPolynomial.C (-1) * (sR ^ 1 * tR ^ 1) := by
      simp [map_neg, map_ofNat]; ring
    rw [hrew]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_mon2_sR_tR]
    split_ifs <;> norm_num
  have hc2 : ∀ a b : ℕ, MvPolynomial.coeff (mon2 a b) (N2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).det =
      (if a = 1 ∧ b = 0 then 1 else 0) + (if a = 0 ∧ b = 1 then -2 else 0) +
      (if a = 2 ∧ b = 0 then 1 else 0) + (if a = 1 ∧ b = 1 then -1 else 0) +
      (if a = 0 ∧ b = 2 then 1 else 0) := by
    intro a b; rw [hf2]
    have hrew : sR - 2 * tR + sR ^ 2 - sR * tR + tR ^ 2 =
        MvPolynomial.C 1 * (sR ^ 1 * tR ^ 0) + MvPolynomial.C (-2) * (sR ^ 0 * tR ^ 1) +
        MvPolynomial.C 1 * (sR ^ 2 * tR ^ 0) + MvPolynomial.C (-1) * (sR ^ 1 * tR ^ 1) +
        MvPolynomial.C 1 * (sR ^ 0 * tR ^ 2) := by
      simp [map_neg, map_ofNat]; ring
    rw [hrew]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_mon2_sR_tR]
    split_ifs <;> norm_num
  have hR1 : centR1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ) =
      Polynomial.C 12 * Polynomial.X + Polynomial.C 24 * Polynomial.X ^ 2 +
        Polynomial.C 15 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 4 := by
    simp only [centR1, polyInS, hc1, hc2]
    norm_num
    simp only [map_ofNat]
    ring
  have hR2 : centR2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ) =
      Polynomial.C (-6) * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 -
        Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 4 := by
    simp only [centR2, polyInT, hc1, hc2]
    norm_num
    simp only [map_ofNat]
    ring
  constructor
  · rw [hR1]; simp [Polynomial.coeff_X_pow]
  · rw [hR2]; simp [Polynomial.coeff_X_pow]

/-! Degree bounds on `(N1 p).det` and `(N2 p).det` -/

private lemma coeff_prod_zero_of_deg_gt {ι : Type*} (s : Finset ι) (g : ι → R2) (k : Fin 2)
    (d : ι → ℕ) (hg : ∀ i ∈ s, ∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m (g i) ≠ 0 → m k ≤ d i) :
    ∀ m : Fin 2 →₀ ℕ, (∑ i ∈ s, d i) < m k → MvPolynomial.coeff m (∏ i ∈ s, g i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp only [Finset.sum_empty, Finset.prod_empty] at hm ⊢
    have hm0 : m ≠ 0 := by intro h; rw [h] at hm; simp at hm
    rw [MvPolynomial.coeff_one, if_neg hm0.symm]
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]
    rw [Finset.sum_insert ha] at hm
    apply Finset.sum_eq_zero
    intro xy hxy
    have hadd : xy.1 + xy.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    have hk : xy.1 k + xy.2 k = m k := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f k) hadd
      simpa using this
    by_cases h1 : d a < xy.1 k
    · have h0 : MvPolynomial.coeff xy.1 (g a) = 0 := by
        by_contra hne
        have := hg a (Finset.mem_insert_self a s) xy.1 hne
        omega
      rw [h0, zero_mul]
    · have h2 : ∑ i ∈ s, d i < xy.2 k := by omega
      have h0 : MvPolynomial.coeff xy.2 (∏ i ∈ s, g i) = 0 :=
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) xy.2 h2
      rw [h0, mul_zero]

private lemma det_deg_bound (M : Matrix (Fin 6) (Fin 6) R2) (k : Fin 2) (d : Fin 6 → ℕ)
    (hM : ∀ r c : Fin 6, ∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m (M r c) ≠ 0 → m k ≤ d r) :
    ∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m M.det ≠ 0 → m k ≤ ∑ r : Fin 6, d r := by
  intro m hm
  by_contra hgt
  push Not at hgt
  apply hm
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero; intro σ _
  rw [MvPolynomial.coeff_smul]
  have hsum : ∑ c : Fin 6, d (σ c) = ∑ r : Fin 6, d r := Equiv.sum_comp σ d
  rw [coeff_prod_zero_of_deg_gt Finset.univ (fun c => M (σ c) c) k (fun c => d (σ c))
    (fun c _ => hM (σ c) c) m (hsum.symm ▸ hgt), smul_zero]

private def HasDegBound (f : R2) (k : Fin 2) (d : ℕ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m f ≠ 0 → m k ≤ d

private lemma hdb_zero (k : Fin 2) (d : ℕ) : HasDegBound 0 k d := by
  intro m hm; simp at hm

private lemma hdb_C (c : ℂ) (k : Fin 2) (d : ℕ) : HasDegBound (MvPolynomial.C c) k d := by
  intro m hm
  rw [MvPolynomial.coeff_C] at hm
  by_cases h0 : 0 = m
  · rw [← h0]; simp
  · simp [h0] at hm

private lemma hdb_X_same (k : Fin 2) : HasDegBound (MvPolynomial.X k) k 1 := by
  intro m hm
  rw [MvPolynomial.coeff_X] at hm
  by_cases h0 : Finsupp.single k 1 = m
  · rw [← h0]; simp
  · simp [h0] at hm

private lemma hdb_X_ne {j k : Fin 2} (hjk : j ≠ k) (d : ℕ) :
    HasDegBound (MvPolynomial.X j) k d := by
  intro m hm
  rw [MvPolynomial.coeff_X] at hm
  by_cases h0 : Finsupp.single j 1 = m
  · rw [← h0]; simp [hjk.symm]
  · simp [h0] at hm

private lemma hdb_add {f g : R2} {k : Fin 2} {d : ℕ}
    (hf : HasDegBound f k d) (hg : HasDegBound g k d) : HasDegBound (f + g) k d := by
  intro m hm
  rw [MvPolynomial.coeff_add] at hm
  by_cases h1 : MvPolynomial.coeff m f = 0
  · rw [h1, zero_add] at hm; exact hg m hm
  · exact hf m h1

private lemma hdb_neg {f : R2} {k : Fin 2} {d : ℕ} (hf : HasDegBound f k d) :
    HasDegBound (-f) k d := by
  intro m hm
  rw [MvPolynomial.coeff_neg] at hm
  exact hf m (neg_ne_zero.mp hm)

private lemma hdb_C_mul (c : ℂ) {f : R2} {k : Fin 2} {d : ℕ} (hf : HasDegBound f k d) :
    HasDegBound (MvPolynomial.C c * f) k d := by
  intro m hm
  rw [MvPolynomial.coeff_C_mul] at hm
  exact hf m (right_ne_zero_of_mul hm)

private lemma hdb_mono {f : R2} {k : Fin 2} {d1 d2 : ℕ} (h : d1 ≤ d2) (hf : HasDegBound f k d1) :
    HasDegBound f k d2 :=
  fun m hm => le_trans (hf m hm) h

private lemma expand_R2_deg (f : R2) (ds dt : ℕ) (hds : ds ≤ 2) (hdt : dt ≤ 2)
    (hb : ∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m f ≠ 0 → m 0 ≤ ds ∧ m 1 ≤ dt) :
    (dt = 1 → f = embedS (polyInS f 0) + embedS (polyInS f 1) * tR) ∧
    (dt = 2 → f = embedS (polyInS f 0) + embedS (polyInS f 1) * tR +
        embedS (polyInS f 2) * tR ^ 2) ∧
    (ds = 2 → f = embedT (polyInT f 0) + embedT (polyInT f 1) * sR +
        embedT (polyInT f 2) * sR ^ 2) := by
  have hm_eq : ∀ m : Fin 2 →₀ ℕ, m = mon2 (m 0) (m 1) := by
    intro m; ext i; fin_cases i <;> simp [mon2]
  have hterm : ∀ (m : Fin 2 →₀ ℕ) (a b : ℕ), MvPolynomial.coeff (mon2 (m 0) (m 1)) f = 0 →
      MvPolynomial.coeff (mon2 a b) f * (if m 0 = a ∧ m 1 = b then (1 : ℂ) else 0) = 0 := by
    intro m a b h0
    split_ifs with h
    · rw [← h.1, ← h.2, h0, zero_mul]
    · rw [mul_zero]
  have hS : ∀ b : ℕ, embedS (polyInS f b) * tR ^ b =
      MvPolynomial.C (MvPolynomial.coeff (mon2 0 b) f) * (sR ^ 0 * tR ^ b) +
      MvPolynomial.C (MvPolynomial.coeff (mon2 1 b) f) * (sR ^ 1 * tR ^ b) +
      MvPolynomial.C (MvPolynomial.coeff (mon2 2 b) f) * (sR ^ 2 * tR ^ b) := by
    intro b
    simp only [polyInS, embedS, map_add, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    ring
  have hT : ∀ a : ℕ, embedT (polyInT f a) * sR ^ a =
      MvPolynomial.C (MvPolynomial.coeff (mon2 a 0) f) * (sR ^ a * tR ^ 0) +
      MvPolynomial.C (MvPolynomial.coeff (mon2 a 1) f) * (sR ^ a * tR ^ 1) +
      MvPolynomial.C (MvPolynomial.coeff (mon2 a 2) f) * (sR ^ a * tR ^ 2) := by
    intro a
    simp only [polyInT, embedT, map_add, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    ring
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · ext m
    rw [show embedS (polyInS f 0) + embedS (polyInS f 1) * tR =
        embedS (polyInS f 0) * tR ^ 0 + embedS (polyInS f 1) * tR ^ 1 by ring,
      hS 0, hS 1, hm_eq m]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_mon2_sR_tR]
    by_cases hc : MvPolynomial.coeff (mon2 (m 0) (m 1)) f = 0
    · rw [hc]; simp only [hterm m _ _ hc, add_zero]
    · obtain ⟨ha, hbb⟩ := hb (mon2 (m 0) (m 1)) hc
      simp only [mon2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at ha hbb
      have ha2 : m 0 ≤ 2 := le_trans ha hds
      have hb1 : m 1 ≤ 1 := by omega
      interval_cases (m 0) <;> interval_cases (m 1) <;> simp
  · ext m
    rw [show embedS (polyInS f 0) + embedS (polyInS f 1) * tR + embedS (polyInS f 2) * tR ^ 2 =
        embedS (polyInS f 0) * tR ^ 0 + embedS (polyInS f 1) * tR ^ 1 +
          embedS (polyInS f 2) * tR ^ 2 by ring,
      hS 0, hS 1, hS 2, hm_eq m]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_mon2_sR_tR]
    by_cases hc : MvPolynomial.coeff (mon2 (m 0) (m 1)) f = 0
    · rw [hc]; simp only [hterm m _ _ hc, add_zero]
    · obtain ⟨ha, hbb⟩ := hb (mon2 (m 0) (m 1)) hc
      simp only [mon2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at ha hbb
      have ha2 : m 0 ≤ 2 := le_trans ha hds
      have hb2 : m 1 ≤ 2 := by omega
      interval_cases (m 0) <;> interval_cases (m 1) <;> simp
  · ext m
    rw [show embedT (polyInT f 0) + embedT (polyInT f 1) * sR + embedT (polyInT f 2) * sR ^ 2 =
        embedT (polyInT f 0) * sR ^ 0 + embedT (polyInT f 1) * sR ^ 1 +
          embedT (polyInT f 2) * sR ^ 2 by ring,
      hT 0, hT 1, hT 2, hm_eq m]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_mon2_sR_tR]
    by_cases hc : MvPolynomial.coeff (mon2 (m 0) (m 1)) f = 0
    · rw [hc]; simp only [hterm m _ _ hc, add_zero]
    · obtain ⟨ha, hbb⟩ := hb (mon2 (m 0) (m 1)) hc
      simp only [mon2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at ha hbb
      have ha2 : m 0 ≤ 2 := by omega
      have hb2 : m 1 ≤ 2 := le_trans hbb hdt
      interval_cases (m 0) <;> interval_cases (m 1) <;> simp

private lemma centRow_hdb_s (p : Fin 5 → ℂ) (k : Fin 7) (j : Fin 6) :
    HasDegBound (centRow p k j) 0 ((![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ℕ) k) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases k <;> fin_cases j <;> dsimp [centRow] <;>
    repeat (first
      | apply hdb_add | apply hdb_C_mul | apply hdb_C | apply hdb_zero
      | exact hdb_X_same 0 | exact hdb_X_ne h10 _)

private lemma centRow_hdb_t (p : Fin 5 → ℂ) (k : Fin 7) (j : Fin 6) :
    HasDegBound (centRow p k j) 1 ((![0, 0, 1, 1, 1, 0, 0] : Fin 7 → ℕ) k) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases k <;> fin_cases j <;> dsimp [centRow] <;>
    repeat (first
      | apply hdb_add | apply hdb_C_mul | apply hdb_C | apply hdb_zero
      | exact hdb_X_same 1 | exact hdb_X_ne h01 _)

private lemma deg_bounds_N1_N2 (p : Fin 5 → ℂ) :
    (∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m (N1 p).det ≠ 0 → m 0 ≤ 2 ∧ m 1 ≤ 1) ∧
    (∀ m : Fin 2 →₀ ℕ, MvPolynomial.coeff m (N2 p).det ≠ 0 → m 0 ≤ 2 ∧ m 1 ≤ 2) := by
  have h1s : ∀ m, MvPolynomial.coeff m (N1 p).det ≠ 0 → m 0 ≤ 2 := by
    have := det_deg_bound (N1 p) 0 ![1, 1, 0, 0, 0, 0] (fun r c => by
      fin_cases r <;> exact centRow_hdb_s p _ c)
    simpa [Fin.sum_univ_six] using this
  have h1t : ∀ m, MvPolynomial.coeff m (N1 p).det ≠ 0 → m 1 ≤ 1 := by
    let N1' := (N1 p).updateRow 2 (N1 p 2 + (-1 : R2) • N1 p 3)
    have hdet : N1'.det = (N1 p).det :=
      Matrix.det_updateRow_add_smul_self (N1 p) (by decide : (2 : Fin 6) ≠ 3) (-1)
    rw [← hdet]
    have hrow2 : ∀ c : Fin 6, HasDegBound (N1' 2 c) 1 0 := by
      intro c
      match c with
      | 0 =>
        have h0 : N1' 2 0 = MvPolynomial.C (-(p 3 ^ 2)) := by
          simp [N1', N1, idxCent1, centRow, map_neg, map_sub, map_mul, map_pow]; ring
        rw [h0]; exact hdb_C _ 1 0
      | 1 =>
        have h1 : N1' 2 1 = 0 := by simp [N1', N1, idxCent1, centRow]
        rw [h1]; exact hdb_zero 1 0
      | 2 =>
        have h2 : N1' 2 2 = 0 := by simp [N1', N1, idxCent1, centRow]
        rw [h2]; exact hdb_zero 1 0
      | 3 =>
        have h3 : N1' 2 3 = MvPolynomial.C (-p 4) := by simp [N1', N1, idxCent1, centRow]
        rw [h3]; exact hdb_C _ 1 0
      | 4 =>
        have h4 : N1' 2 4 = MvPolynomial.C (2 * p 3) := by
          simp [N1', N1, idxCent1, centRow, map_neg, map_mul]
        rw [h4]; exact hdb_C _ 1 0
      | 5 =>
        have h5 : N1' 2 5 = MvPolynomial.C (-p 2) := by
          simp [N1', N1, idxCent1, centRow]
        rw [h5]; exact hdb_C _ 1 0
    have := det_deg_bound N1' 1 ![0, 0, 0, 1, 0, 0] (fun r c => by
      by_cases hr : r = 2
      · subst hr; exact hrow2 c
      · have hne : N1' r c = N1 p r c := by simp [N1', Matrix.updateRow_ne hr]
        rw [hne]
        fin_cases r
        · exact centRow_hdb_t p 0 c
        · exact centRow_hdb_t p 1 c
        · exact absurd rfl hr
        · exact centRow_hdb_t p 4 c
        · exact centRow_hdb_t p 5 c
        · exact centRow_hdb_t p 6 c)
    simpa [Fin.sum_univ_six] using this
  have h2t : ∀ m, MvPolynomial.coeff m (N2 p).det ≠ 0 → m 1 ≤ 2 := by
    have := det_deg_bound (N2 p) 1 ![0, 0, 1, 1, 0, 0] (fun r c => by
      fin_cases r <;> exact centRow_hdb_t p _ c)
    simpa [Fin.sum_univ_six] using this
  have h2s : ∀ m, MvPolynomial.coeff m (N2 p).det ≠ 0 → m 0 ≤ 2 := by
    let N2' := (N2 p).updateRow 1 (N2 p 1 + (-1 : R2) • N2 p 2)
    have hdet : N2'.det = (N2 p).det :=
      Matrix.det_updateRow_add_smul_self (N2 p) (by decide : (1 : Fin 6) ≠ 2) (-1)
    rw [← hdet]
    have hrow1 : ∀ c : Fin 6, HasDegBound (N2' 1 c) 0 0 := by
      intro c
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      match c with
      | 0 =>
        have h0 : N2' 1 0 = MvPolynomial.C (-(p 2 * p 3)) := by
          simp [N2', N2, idxCent2, centRow, map_neg, map_sub, map_mul]; ring
        rw [h0]; exact hdb_C _ 0 0
      | 1 =>
        have h1 : N2' 1 1 = 0 := by simp [N2', N2, idxCent2, centRow]
        rw [h1]; exact hdb_zero 0 0
      | 2 =>
        have h2 : N2' 1 2 = MvPolynomial.C (-p 4) := by simp [N2', N2, idxCent2, centRow]
        rw [h2]; exact hdb_C _ 0 0
      | 3 =>
        have h3 : N2' 1 3 = MvPolynomial.C (p 3) := by
          simp [N2', N2, idxCent2, centRow, map_neg]
        rw [h3]; exact hdb_C _ 0 0
      | 4 =>
        have h4 : N2' 1 4 = MvPolynomial.C (p 2) + -(MvPolynomial.X 1) := by
          simp [N2', N2, idxCent2, centRow, map_neg]; ring
        rw [h4]; exact hdb_add (hdb_C _ 0 0) (hdb_neg (hdb_X_ne h10 0))
      | 5 =>
        have h5 : N2' 1 5 = MvPolynomial.C (-p 1) := by
          simp [N2', N2, idxCent2, centRow]
        rw [h5]; exact hdb_C _ 0 0
    have := det_deg_bound N2' 0 ![1, 0, 1, 0, 0, 0] (fun r c => by
      by_cases hr : r = 1
      · subst hr; exact hrow1 c
      · have hne : N2' r c = N2 p r c := by simp [N2', Matrix.updateRow_ne hr]
        rw [hne]
        fin_cases r
        · exact centRow_hdb_s p 0 c
        · exact absurd rfl hr
        · exact centRow_hdb_s p 2 c
        · exact centRow_hdb_s p 3 c
        · exact centRow_hdb_s p 5 c
        · exact centRow_hdb_s p 6 c)
    simpa [Fin.sum_univ_six] using this
  exact ⟨fun m hm => ⟨h1s m hm, h1t m hm⟩, fun m hm => ⟨h2s m hm, h2t m hm⟩⟩

private lemma loc_torsionFree (p : Fin 5 → ℂ) :
    ∀ (r : R2) (x : Localization.Away (centralProjDenom 2 4 I0 p)),
      r ≠ 0 → r • x = 0 → x = 0 := by
  let d := centralProjDenom 2 4 I0 p
  intro r x hr hrx
  refine Localization.induction_on (p := fun x => r • x = 0 → x = 0) x (fun ⟨num, den⟩ => ?_) hrx
  intro h0
  have hsmul : r • Localization.mk num den = Localization.mk (r • num) den := by
    rw [Algebra.smul_def]
    change Localization.mk (algebraMap R2 (MvPolynomial (Fin 5) R2 ⧸ I0) r) 1 *
        Localization.mk num den = _
    rw [Localization.mk_mul, one_mul, ← Algebra.smul_def]
  rw [hsmul] at h0
  have hzero : (0 : Localization.Away (centralProjDenom 2 4 I0 p)) = Localization.mk 0 1 :=
    (@Localization.mk_zero _ _ (Submonoid.powers (centralProjDenom 2 4 I0 p)) 1).symm
  rw [hzero, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
  rcases h0 with ⟨c, hc⟩
  simp only [mul_zero, Submonoid.coe_one, one_mul] at hc
  have hc' : r • ((c : MvPolynomial (Fin 5) R2 ⧸ I0) * num) = 0 := by
    rw [mul_smul_comm] at hc; exact hc
  have hnum0 : (c : MvPolynomial (Fin 5) R2 ⧸ I0) * num = 0 := by
    let heq := QuadAlg.quadEquiv R2 sR tR
    apply heq.injective
    have hz : heq (0 : MvPolynomial (Fin 5) R2 ⧸ QuadAlg.quadIdeal R2 sR tR) = 0 := map_zero heq
    change heq ((c : MvPolynomial (Fin 5) R2 ⧸ I0) * num) = heq 0
    rw [hz]
    apply QuadAlg.torsionFree_of_isDomain r _ hr
    have hsm : r • heq ((c : MvPolynomial (Fin 5) R2 ⧸ I0) * num) =
        heq (r • ((c : MvPolynomial (Fin 5) R2 ⧸ I0) * num)) := (map_smul heq r _).symm
    rw [hsm, hc']; exact hz
  rw [hzero, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨c, by simp [hnum0]⟩

private lemma central_U_notMem (p : Fin 5 → ℂ) (hp4 : p 4 ≠ 0) :
    (Localization.mk 1 ⟨centralProjDenom 2 4 I0 p, Submonoid.mem_powers _⟩ :
        Localization.Away (centralProjDenom 2 4 I0 p)) ∉
      centralProjImageRing 2 4 I0 p := by
  let d : MvPolynomial (Fin 5) R2 ⧸ I0 := centralProjDenom 2 4 I0 p
  let U : Localization (Submonoid.powers d) := Localization.mk 1 ⟨d, Submonoid.mem_powers d⟩
  let toJetQuot : (MvPolynomial (Fin 5) R2 ⧸ I0) →+* Jet5 :=
    toJet.comp (QuadAlg.quadEquiv R2 sR tR).toRingHom
  have hd_jet : toJetQuot d = ⟨-p 4, ![0, 0, 0, 0, 1]⟩ := by
    have hd_quad : QuadAlg.quadEquiv R2 sR tR d =
        QuadAlg.gv - algebraMap R2 (QuadAlg R2 sR tR) (MvPolynomial.C (p 4)) := by
      change QuadAlg.evalToQuad R2 sR tR _ = _
      simp [QuadAlg.evalToQuad, Fin.last]
    change toJet (QuadAlg.quadEquiv R2 sR tR d) = _
    rw [hd_quad, map_sub]
    apply Jet5.ext
    · simp [toJet, QuadAlg.gv]
    · ext i; fin_cases i <;> simp [toJet, QuadAlg.gv]
  have hd_unit : IsUnit (toJetQuot d) := by
    refine ⟨⟨toJetQuot d, ⟨-(p 4)⁻¹, ![0, 0, 0, 0, -(p 4)⁻¹ ^ 2]⟩, ?_, ?_⟩, rfl⟩
    · rw [hd_jet]; apply Jet5.ext (by simp [mul_inv_cancel₀ hp4])
      ext i; fin_cases i <;> (simp [Jet5.mul_v]; try (field_simp [hp4]; ring))
    · rw [hd_jet]; apply Jet5.ext (by simp [inv_mul_cancel₀ hp4])
      ext i; fin_cases i <;> (simp [Jet5.mul_v]; try (field_simp [hp4]; ring))
  let toJetLoc : Localization (Submonoid.powers d) →+* Jet5 := IsLocalization.Away.lift d hd_unit
  have hlift : ∀ x : MvPolynomial (Fin 5) R2 ⧸ I0,
      toJetLoc (Localization.mk x (1 : Submonoid.powers d)) = toJetQuot x := fun x =>
    IsLocalization.Away.lift_eq d hd_unit x
  have hU_jet : toJetLoc U = ⟨-(p 4)⁻¹, ![0, 0, 0, 0, -(p 4)⁻¹ ^ 2]⟩ := by
    have hdU : Localization.mk d (1 : Submonoid.powers d) * U = 1 := by
      change Localization.mk d 1 * Localization.mk 1 ⟨d, Submonoid.mem_powers d⟩ = 1
      rw [Localization.mk_mul, mul_one, one_mul]
      exact Localization.mk_self ⟨d, Submonoid.mem_powers d⟩
    have hmul : toJetQuot d * toJetLoc U = 1 := by
      have := congrArg toJetLoc hdU
      rw [map_mul, map_one, hlift] at this
      exact this
    let invJ : Jet5 := ⟨-(p 4)⁻¹, ![0, 0, 0, 0, -(p 4)⁻¹ ^ 2]⟩
    have hinv_mul : invJ * toJetQuot d = 1 := by
      rw [hd_jet]; apply Jet5.ext (by simp [invJ, inv_mul_cancel₀ hp4])
      ext i; fin_cases i <;> (simp [invJ, Jet5.mul_v]; try (field_simp [hp4]; ring))
    calc toJetLoc U = 1 * toJetLoc U := (one_mul _).symm
      _ = (invJ * toJetQuot d) * toJetLoc U := by rw [hinv_mul]
      _ = invJ * (toJetQuot d * toJetLoc U) := mul_assoc _ _ _
      _ = invJ := by rw [hmul, mul_one]
  let a := -(p 0 / p 4); let b := -(p 1 / p 4); let c := -(p 2 / p 4); let e := -(p 3 / p 4)
  intro hmem
  rcases hmem with ⟨q, hq⟩
  have hker : ∀ r : MvPolynomial (Fin 4) R2,
      toJetLoc (centralProjHom 2 4 I0 p r) ∈ Jet5.kerSubring a b c e := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C coeffR =>
      have hc : centralProjHom 2 4 I0 p (MvPolynomial.C coeffR) =
          Localization.mk (algebraMap R2 (MvPolynomial (Fin 5) R2 ⧸ I0) coeffR)
            (1 : Submonoid.powers d) := by
        change centralProjHom 2 4 I0 p (algebraMap R2 _ coeffR) = _
        rw [AlgHom.commutes]; rfl
      rw [hc, hlift]
      have hqC : QuadAlg.quadEquiv R2 sR tR
            (algebraMap R2 (MvPolynomial (Fin 5) R2 ⧸ I0) coeffR) =
          algebraMap R2 (QuadAlg R2 sR tR) coeffR := AlgEquiv.commutes _ coeffR
      have htj : toJetQuot (algebraMap R2 (MvPolynomial (Fin 5) R2 ⧸ I0) coeffR) =
          toJet (algebraMap R2 (QuadAlg R2 sR tR) coeffR) := by
        change toJet (QuadAlg.quadEquiv R2 sR tR _) = _
        rw [hqC]
      rw [htj]
      change (toJet (algebraMap R2 (QuadAlg R2 sR tR) coeffR)).v 4 - _ = 0
      simp [toJet]
    | add r1 r2 h1 h2 => rw [map_add, map_add]; exact (Jet5.kerSubring a b c e).add_mem h1 h2
    | mul_X r1 i h1 =>
      rw [map_mul, map_mul]
      apply (Jet5.kerSubring a b c e).mul_mem h1
      have hXi : centralProjHom 2 4 I0 p (MvPolynomial.X i) =
          Localization.mk (Ideal.Quotient.mk I0 (MvPolynomial.X i.castSucc -
            MvPolynomial.C (MvPolynomial.C (p i.castSucc)))) (1 : Submonoid.powers d) * U := by
        simp only [centralProjHom, MvPolynomial.aeval_X, U]
        rw [Localization.mk_mul, mul_one, one_mul]
      rw [hXi, map_mul, hlift, hU_jet]
      have hnum : ∀ j : Fin 4,
          toJetQuot (Ideal.Quotient.mk I0
            (MvPolynomial.X j.castSucc - MvPolynomial.C (MvPolynomial.C (p j.castSucc)))) =
          ⟨-p j.castSucc, Pi.single j.castSucc 1⟩ := by
        intro j
        have hqj : QuadAlg.quadEquiv R2 sR tR (Ideal.Quotient.mk I0
            (MvPolynomial.X j.castSucc - MvPolynomial.C (MvPolynomial.C (p j.castSucc)))) =
            (![QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw] j) -
              algebraMap R2 (QuadAlg R2 sR tR) (MvPolynomial.C (p j.castSucc)) := by
          change QuadAlg.evalToQuad R2 sR tR _ = _
          fin_cases j <;> simp [QuadAlg.evalToQuad]
        change toJet (QuadAlg.quadEquiv R2 sR tR _) = _
        rw [hqj, map_sub]
        fin_cases j <;> (
          apply Jet5.ext (by simp [toJet, QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw])
          ext k; fin_cases k <;>
            simp [toJet, QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw])
      rw [hnum i]
      change (_ : Jet5).v 4 - _ = 0
      fin_cases i <;>
        (simp [Jet5.mul_v, a, b, c, e]; field_simp [hp4]; ring)
  have hUker := hker q
  rw [show centralProjHom 2 4 I0 p q = U from hq, hU_jet] at hUker
  change -(p 4)⁻¹ ^ 2 - _ = 0 at hUker
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero, sub_zero, neg_eq_zero, pow_eq_zero_iff, Ne.eq_def,
    OfNat.ofNat_ne_zero, not_false_eq_true, inv_eq_zero] at hUker
  exact hp4 hUker

private noncomputable def centDQ (p : Fin 5 → ℂ) (i : Fin 5) : QuadAlg R2 sR tR :=
  (![QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw, QuadAlg.gv] i) -
    (MvPolynomial.C (p i) : R2) • (1 : QuadAlg R2 sR tR)

private noncomputable def centEVec (p : Fin 5 → ℂ) : Fin 7 → QuadAlg R2 sR tR :=
  let dxQ := centDQ p 0; let dyQ := centDQ p 1; let dzQ := centDQ p 2
  let dwQ := centDQ p 3; let dvQ := centDQ p 4
  ![ dyQ * dwQ - dxQ * dvQ,
     dyQ * dvQ - dxQ * dxQ,
     dzQ * dwQ - dxQ * dxQ,
     dzQ * dvQ - dxQ * dyQ,
     dwQ * dwQ - dxQ * dyQ,
     dwQ * dvQ - dxQ * dzQ,
     dvQ * dvQ - dxQ * dwQ ]

private noncomputable def centBVec (p : Fin 5 → ℂ) : Fin 6 → QuadAlg R2 sR tR :=
  ![1, QuadAlg.gx, QuadAlg.gy, QuadAlg.gz, QuadAlg.gw, centDQ p 4]

private lemma central_eVec_decomp (p : Fin 5 → ℂ) (k : Fin 7) :
    centEVec p k = ∑ j : Fin 6, centRow p k j • centBVec p j := by
  obtain ⟨h_yw, h_yv, _, h_zw, h_zv, h_ww, h_wv, h_vv⟩ := qa_rels
  dsimp only [sR, tR] at h_yw h_yv h_zw h_zv h_ww
  have he7 :
      centEVec p 0 = ∑ j : Fin 6, centRow p 0 j • centBVec p j ∧
      centEVec p 1 = ∑ j : Fin 6, centRow p 1 j • centBVec p j ∧
      centEVec p 2 = ∑ j : Fin 6, centRow p 2 j • centBVec p j ∧
      centEVec p 3 = ∑ j : Fin 6, centRow p 3 j • centBVec p j ∧
      centEVec p 4 = ∑ j : Fin 6, centRow p 4 j • centBVec p j ∧
      centEVec p 5 = ∑ j : Fin 6, centRow p 5 j • centBVec p j ∧
      centEVec p 6 = ∑ j : Fin 6, centRow p 6 j • centBVec p j := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [centEVec, centBVec, centRow, centDQ, Fin.sum_univ_six,
        vec7_0, vec7_1, vec7_2, vec7_3, vec7_4, vec7_5, vec7_6,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        vec5_0, vec5_1, vec5_2, vec5_3, vec5_4,
        Algebra.smul_def, map_add, map_sub, map_mul, map_neg, map_pow, map_zero, map_ofNat]
    · linear_combination h_yw
    · linear_combination h_yv
    · linear_combination h_zw
    · linear_combination h_zv
    · linear_combination h_ww
    · linear_combination h_wv
    · linear_combination h_vv
  match k with
  | 0 => exact he7.1
  | 1 => exact he7.2.1
  | 2 => exact he7.2.2.1
  | 3 => exact he7.2.2.2.1
  | 4 => exact he7.2.2.2.2.1
  | 5 => exact he7.2.2.2.2.2.1
  | 6 => exact he7.2.2.2.2.2.2

private lemma not_centralProjPreservesFlatness : ¬ CentralProjPreservesFlatness := by
  intro hCent
  obtain ⟨P, hPne, hP⟩ := hCent 2 4 (by norm_num) I0 isFlatAffineCurveFamily_I0
  let Hcent : MvPolynomial (Fin 5) ℂ :=
    (centR1 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1 *
      (centR2 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1 *
      MvPolynomial.X 4 * (MvPolynomial.X 4 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 3)
  have hHcent_ne : Hcent ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![1, 0, 1, 0, 1] : Fin 5 → ℂ)) h0
    simp only [Hcent, map_mul, map_sub, map_pow, map_zero, MvPolynomial.eval_X] at hev
    have hr1 : MvPolynomial.eval (![1, 0, 1, 0, 1] : Fin 5 → ℂ)
        ((centR1 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1) =
        (centR1 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).coeff 1 := by
      rw [← Polynomial.coeff_map, map_centR1]
      congr 2; ext i; simp
    have hr2 : MvPolynomial.eval (![1, 0, 1, 0, 1] : Fin 5 → ℂ)
        ((centR2 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1) =
        (centR2 (![1, 0, 1, 0, 1] : Fin 5 → ℂ)).coeff 1 := by
      rw [← Polynomial.coeff_map, map_centR2]
      congr 2; ext i; simp
    rw [hr1, hr2, cent_witness_R1_R2.1, cent_witness_R1_R2.2] at hev
    simp at hev
  obtain ⟨p, hp⟩ := exists_eval_ne_zero (P * Hcent) (mul_ne_zero hPne hHcent_ne)
  rw [map_mul] at hp
  have hpP : MvPolynomial.eval p P ≠ 0 := left_ne_zero_of_mul hp
  have hpH : MvPolynomial.eval p Hcent ≠ 0 := right_ne_zero_of_mul hp
  simp only [Hcent, map_mul, map_sub, map_pow, MvPolynomial.eval_X] at hpH
  have hr1p : MvPolynomial.eval p
      ((centR1 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1) =
      (centR1 p).coeff 1 := by
    rw [← Polynomial.coeff_map, map_centR1]; congr 2; ext i; simp
  have hr2p : MvPolynomial.eval p
      ((centR2 (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)).coeff 1) =
      (centR2 p).coeff 1 := by
    rw [← Polynomial.coeff_map, map_centR2]; congr 2; ext i; simp
  rw [hr1p, hr2p] at hpH
  have hR1_ne : centR1 p ≠ 0 := by
    intro h0
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpH))
    rw [h0, Polynomial.coeff_zero] at h1; exact h1 rfl
  have hR2_ne : centR2 p ≠ 0 := by
    intro h0
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpH))
    rw [h0, Polynomial.coeff_zero] at h2; exact h2 rfl
  have hp4 : p 4 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hpH)
  have hdisj_val : p 4 ^ 2 - p 0 * p 3 ≠ 0 := right_ne_zero_of_mul hpH
  have hFlatC : Module.Flat R2 (centralProjImageRing 2 4 I0 p) :=
    hP p hpP hp4 (pointDisjoint_I0 hdisj_val)
  -- Setup objects in Aquot = MvPolynomial (Fin 5) R2 ⧸ I0 and Localization.Away d
  let Aquot := MvPolynomial (Fin 5) R2 ⧸ I0
  let d : Aquot := centralProjDenom 2 4 I0 p
  let Loc := Localization (Submonoid.powers d)
  let B : Subalgebra R2 Loc := centralProjImageRing 2 4 I0 p
  let U : Loc := Localization.mk 1 ⟨d, Submonoid.mem_powers d⟩
  have hTF : ∀ (r : R2) (x : Loc), r ≠ 0 → r • x = 0 → x = 0 := loc_torsionFree p
  have hU_notMem : U ∉ B := central_U_notMem p hp4
  let dvQ := centDQ p 4
  let eVec := centEVec p
  let bVec := centBVec p
  have heDecomp : ∀ k : Fin 7, eVec k = ∑ j : Fin 6, centRow p k j • bVec j :=
    central_eVec_decomp p
  -- Map centDQ p i back to Aquot via (quadEquiv R2 sR tR).symm and show (d_i * d_j) * U^2 ∈ B!
  let eqA := QuadAlg.quadEquiv R2 sR tR
  let mkLoc : QuadAlg R2 sR tR →ₐ[R2] Loc :=
    (IsScalarTower.toAlgHom R2 Aquot Loc).comp eqA.symm.toAlgHom
  have hmk_apply : ∀ a : QuadAlg R2 sR tR,
      mkLoc a = @Localization.mk Aquot _ (Submonoid.powers d) (eqA.symm a) 1 := fun _ => rfl
  have hmk_d : ∀ i : Fin 5, mkLoc (centDQ p i) * U ∈ B := by
    intro i
    have hXeq : (eqA.symm (centDQ p i) : Aquot) =
        Ideal.Quotient.mk I0 (MvPolynomial.X i - MvPolynomial.C (MvPolynomial.C (p i))) := by
      apply eqA.injective
      rw [eqA.apply_symm_apply]
      change _ = QuadAlg.evalToQuad R2 sR tR _
      fin_cases i <;>
        (simp [centDQ, QuadAlg.evalToQuad, Algebra.smul_def])
    have hmul_mk : ∀ x : Aquot,
        @Localization.mk Aquot _ (Submonoid.powers d) x (1 : Submonoid.powers d) * U =
        @Localization.mk Aquot _ (Submonoid.powers d) x ⟨d, Submonoid.mem_powers d⟩ := by
      intro x
      change Localization.mk x 1 * Localization.mk 1 ⟨d, Submonoid.mem_powers d⟩ = _
      rw [Localization.mk_mul, mul_one, one_mul]
    rw [hmk_apply, hXeq, hmul_mk]
    fin_cases i
    · exact ⟨MvPolynomial.X 0, by
        change centralProjHom 2 4 I0 p (MvPolynomial.X 0) = _
        simp only [centralProjHom, MvPolynomial.aeval_X]; rfl⟩
    · exact ⟨MvPolynomial.X 1, by
        change centralProjHom 2 4 I0 p (MvPolynomial.X 1) = _
        simp only [centralProjHom, MvPolynomial.aeval_X]; rfl⟩
    · exact ⟨MvPolynomial.X 2, by
        change centralProjHom 2 4 I0 p (MvPolynomial.X 2) = _
        simp only [centralProjHom, MvPolynomial.aeval_X]; rfl⟩
    · exact ⟨MvPolynomial.X 3, by
        change centralProjHom 2 4 I0 p (MvPolynomial.X 3) = _
        simp only [centralProjHom, MvPolynomial.aeval_X]; rfl⟩
    · change Localization.mk d ⟨d, Submonoid.mem_powers d⟩ ∈ B
      rw [Localization.mk_self ⟨d, Submonoid.mem_powers d⟩]; exact B.one_mem
  have heMem : ∀ k : Fin 7, mkLoc (eVec k) * U ^ 2 ∈ B := by
    intro k
    have hprod : ∀ i j : Fin 5, mkLoc (centDQ p i * centDQ p j) * U ^ 2 ∈ B := by
      intro i j
      let xi := mkLoc (centDQ p i)
      let xj := mkLoc (centDQ p j)
      rw [map_mul, show xi * xj * U ^ 2 = (xi * U) * (xj * U) by ring]
      exact B.mul_mem (hmk_d i) (hmk_d j)
    match k with
    | 0 =>
      change mkLoc (centDQ p 1 * centDQ p 3 - centDQ p 0 * centDQ p 4) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 1 3) (hprod 0 4)
    | 1 =>
      change mkLoc (centDQ p 1 * centDQ p 4 - centDQ p 0 * centDQ p 0) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 1 4) (hprod 0 0)
    | 2 =>
      change mkLoc (centDQ p 2 * centDQ p 3 - centDQ p 0 * centDQ p 0) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 2 3) (hprod 0 0)
    | 3 =>
      change mkLoc (centDQ p 2 * centDQ p 4 - centDQ p 0 * centDQ p 1) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 2 4) (hprod 0 1)
    | 4 =>
      change mkLoc (centDQ p 3 * centDQ p 3 - centDQ p 0 * centDQ p 1) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 3 3) (hprod 0 1)
    | 5 =>
      change mkLoc (centDQ p 3 * centDQ p 4 - centDQ p 0 * centDQ p 2) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 3 4) (hprod 0 2)
    | 6 =>
      change mkLoc (centDQ p 4 * centDQ p 4 - centDQ p 0 * centDQ p 3) * U ^ 2 ∈ B
      rw [map_sub, sub_mul]; exact B.sub_mem (hprod 4 4) (hprod 0 3)
  have hdvU : mkLoc dvQ * U = 1 := by
    have hdv_eq : eqA.symm dvQ = d := by
      apply eqA.injective; rw [eqA.apply_symm_apply]
      change dvQ = QuadAlg.evalToQuad R2 sR tR _
      simp [dvQ, centDQ, QuadAlg.evalToQuad, Fin.last, Algebra.smul_def]
    rw [hmk_apply, hdv_eq]
    change Localization.mk d 1 * Localization.mk 1 ⟨d, Submonoid.mem_powers d⟩ = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self ⟨d, Submonoid.mem_powers d⟩
  have hCramerC : ∀ (idx : Fin 6 → Fin 7),
      let N : Matrix (Fin 6) (Fin 6) R2 := fun i => centRow p (idx i)
      N.det • U ∈ B := by
    intro idx N
    have hsum_A : ∑ i : Fin 6, N.adjugate (Fin.last 5) i • eVec (idx i) = N.det • dvQ := by
      simp_rw [heDecomp, Finset.smul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (Fin.last 5)]
      · have hcol : ∑ i : Fin 6, N.adjugate (Fin.last 5) i * N i (Fin.last 5) = N.det := by
          have h := congrFun (congrFun (Matrix.adjugate_mul N) (Fin.last 5)) (Fin.last 5)
          simpa [Matrix.mul_apply] using h
        simp_rw [smul_smul, ← Finset.sum_smul]
        change (∑ i : Fin 6, N.adjugate (Fin.last 5) i * N i (Fin.last 5)) • dvQ = _
        rw [hcol]
      · intro j _ hj
        have hcol : ∑ i : Fin 6, N.adjugate (Fin.last 5) i * N i j = 0 := by
          have h := congrFun (congrFun (Matrix.adjugate_mul N) (Fin.last 5)) j
          have h5 : (5 : Fin 6) ≠ j := hj.symm
          simpa [Matrix.mul_apply, Matrix.one_apply, h5] using h
        simp_rw [smul_smul, ← Finset.sum_smul]
        change (∑ i : Fin 6, N.adjugate (Fin.last 5) i * N i j) • bVec j = 0
        rw [hcol, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_Loc : ∑ i : Fin 6, N.adjugate (Fin.last 5) i • (mkLoc (eVec (idx i)) * U ^ 2) =
        N.det • U := by
      have h1 := congrArg (fun a => mkLoc a * U ^ 2) hsum_A
      simp only [map_sum, map_smul] at h1
      rw [Finset.sum_mul] at h1
      simp only [smul_mul_assoc] at h1
      rw [h1, show mkLoc dvQ * U ^ 2 = (mkLoc dvQ * U) * U by ring, hdvU, one_mul]
    rw [← hsum_Loc]
    exact B.sum_mem fun i _ => B.smul_mem (heMem (idx i)) _
  have hf1U : (N1 p).det • U ∈ B := hCramerC idxCent1
  have hf2U : (N2 p).det • U ∈ B := hCramerC idxCent2
  -- Eliminate t (giving embedS (centR1 p) • U ∈ B) and s (giving embedT (centR2 p) • U ∈ B)!
  obtain ⟨hb1, hb2⟩ := deg_bounds_N1_N2 p
  have hexp1 := expand_R2_deg (N1 p).det 2 1 (le_refl 2) (by norm_num) hb1
  have hexp2 := expand_R2_deg (N2 p).det 2 2 (le_refl 2) (le_refl 2) hb2
  have hf1_t : (N1 p).det = embedS (polyInS (N1 p).det 0) +
      embedS (polyInS (N1 p).det 1) * tR := hexp1.1 rfl
  have hf2_t : (N2 p).det = embedS (polyInS (N2 p).det 0) +
      embedS (polyInS (N2 p).det 1) * tR + embedS (polyInS (N2 p).det 2) * tR ^ 2 := hexp2.2.1 rfl
  have hf1_s : (N1 p).det = embedT (polyInT (N1 p).det 0) +
      embedT (polyInT (N1 p).det 1) * sR + embedT (polyInT (N1 p).det 2) * sR ^ 2 := hexp1.2.2 rfl
  have hf2_s : (N2 p).det = embedT (polyInT (N2 p).det 0) +
      embedT (polyInT (N2 p).det 1) * sR + embedT (polyInT (N2 p).det 2) * sR ^ 2 := hexp2.2.2 rfl
  have hR1_mem : embedS (centR1 p) • U ∈ B := by
    let a1 := embedS (polyInS (N1 p).det 0)
    let b1 := embedS (polyInS (N1 p).det 1)
    let b2 := embedS (polyInS (N2 p).det 1)
    let c2 := embedS (polyInS (N2 p).det 2)
    have hcomb := B.sub_mem (B.smul_mem hf2U (b1 ^ 2))
      (B.smul_mem hf1U (b1 * b2 + c2 * (b1 * tR - a1)))
    have hid : embedS (centR1 p) =
        b1 ^ 2 * (N2 p).det - (b1 * b2 + c2 * (b1 * tR - a1)) * (N1 p).det := by
      simp only [centR1, map_add, map_sub, map_mul, map_pow]
      conv_rhs => rw [hf1_t, hf2_t]
      dsimp only [a1, b1, b2, c2]; ring
    rw [hid, sub_smul, mul_smul, mul_smul]
    exact hcomb
  have hR2_mem : embedT (centR2 p) • U ∈ B := by
    let al1 := embedT (polyInT (N1 p).det 0)
    let be1 := embedT (polyInT (N1 p).det 1)
    let ga1 := embedT (polyInT (N1 p).det 2)
    let al2 := embedT (polyInT (N2 p).det 0)
    let be2 := embedT (polyInT (N2 p).det 1)
    let ga2 := embedT (polyInT (N2 p).det 2)
    let M0 := al1 * ga2 - al2 * ga1
    let M1 := be1 * ga2 - be2 * ga1
    let uCoeff1 := (M0 - M1 * sR) * ga2 - M1 * be2
    let uCoeff2 := -(M0 - M1 * sR) * ga1 + M1 * be1
    have hcomb := B.add_mem (B.smul_mem hf1U uCoeff1) (B.smul_mem hf2U uCoeff2)
    have hid : embedT (centR2 p) = uCoeff1 * (N1 p).det + uCoeff2 * (N2 p).det := by
      simp only [centR2, map_sub, map_mul, map_pow]
      conv_rhs => rw [hf1_s, hf2_s]
      dsimp only [uCoeff1, uCoeff2, M0, M1, al1, be1, ga1, al2, be2, ga2]
      ring
    rw [hid, add_smul, mul_smul, mul_smul]
    exact hcomb
  exact not_flat_of_coprime_annihilator hTF B U hU_notMem hR1_ne hR2_ne hR1_mem hR2_mem hFlatC

end Mo323003Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323003.main) :=
  not_or.mpr ⟨Mo323003Proof.not_linearProjPreservesFlatness,
    Mo323003Proof.not_centralProjPreservesFlatness⟩
