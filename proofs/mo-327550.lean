import OMAStatements.S_mo_327550
import Mathlib
open CategoryTheory AlgebraicGeometry Polynomial
namespace OMA.X_mo_327550
universe u

theorem key (B : CommRingCat.{u}) [IsDomain B] (hdim : ringKrullDim B = 1) (m : PrimeSpectrum B)
    (hm : IsClosed ({m} : Set (PrimeSpectrum B))) (hbot : ∃ p : PrimeSpectrum B, p ≠ m)
    (H : ∀ t : Finset B, (∀ x ∈ t, x ∈ m.asIdeal) → ∃ p : PrimeSpectrum B, p ≠ m ∧ ∀ x ∈ t, x ∈ p.asIdeal) :
    ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsAffine Y → ringKrullDim Γ(Y, ⊤) = 1 → Mono f →
            ConnectedSpace X → IsAffine X) := by
  intro h
  let U : (Spec B).Opens := ⟨({m} : Set (PrimeSpectrum B))ᶜ, hm.isOpen_compl⟩
  have hY : ringKrullDim Γ(Spec B, ⊤) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso B))]
    exact hdim
  have hirr : IsIrreducible (Set.univ : Set (PrimeSpectrum B)) := IrreducibleSpace.isIrreducible_univ _
  obtain ⟨p, hp⟩ := hbot
  have hUirr : IsIrreducible (({m} : Set (PrimeSpectrum B))ᶜ) :=
    ⟨⟨p, hp⟩, hirr.2.open_subset hm.isOpen_compl (Set.subset_univ _)⟩
  have hconn : ConnectedSpace U.toScheme := by
    have := isConnected_iff_connectedSpace.mp hUirr.isConnected
    exact this
  have hA := h U.ι inferInstance hY inferInstance hconn
  have hc : CompactSpace U.toScheme := inferInstance
  have hc2 : IsCompact (({m} : Set (PrimeSpectrum B))ᶜ) := isCompact_iff_compactSpace.mpr hc
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨hc2, hm.isOpen_compl⟩
  have hz : PrimeSpectrum.zeroLocus (t : Set B) = {m} := compl_injective ht
  have hmz : m ∈ PrimeSpectrum.zeroLocus (t : Set B) := by rw [hz]; rfl
  obtain ⟨q, hq, hqt⟩ := H t (fun x hx => hmz hx)
  have : q ∈ PrimeSpectrum.zeroLocus (t : Set B) := fun x hx => hqt x hx
  rw [hz] at this
  exact hq this

abbrev A := AddMonoidAlgebra ℂ ℚ≥0

noncomputable def psi (M : ℚ≥0) : Multiplicative ℚ≥0 →* ℂ where
  toFun q := Complex.exp (2 * Real.pi * Complex.I * (((M * q.toAdd : ℚ≥0)) : ℂ))
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.exp_add]; congr 1
    simp only [toAdd_mul, mul_add, NNRat.cast_add]

noncomputable def ev (M : ℚ≥0) : A →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (psi M)

lemma psi_zero (q : ℚ≥0) : psi 0 (Multiplicative.ofAdd q) = 1 := by simp [psi]

lemma psi_nat (M : ℚ≥0) (q : ℚ≥0) (n : ℕ) (h : M * q = n) : psi M (Multiplicative.ofAdd q) = 1 := by
  show Complex.exp _ = 1
  rw [toAdd_ofAdd, h, NNRat.cast_natCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = n * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I n

lemma ev_eq (M : ℚ≥0) (f : A) (h : ∀ q ∈ f.coeff.support, ∃ n : ℕ, M * q = n) : ev M f = ev 0 f := by
  simp only [ev, AddMonoidAlgebra.lift_apply]
  apply Finsupp.sum_congr
  intro q hq
  obtain ⟨n, hn⟩ := h q hq
  rw [psi_nat M q n hn, psi_zero]

lemma ev_e (M : ℚ≥0) (hM : M ≠ 0) :
    ev M (AddMonoidAlgebra.single (1 / (2 * M)) 1 - 1) = -2 := by
  rw [map_sub, map_one]
  simp only [ev, AddMonoidAlgebra.lift_single, one_smul]
  show Complex.exp _ - 1 = -2
  rw [toAdd_ofAdd, show M * (1 / (2 * M)) = 1 / 2 by field_simp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1/2 : ℚ≥0)) : ℂ) = Real.pi * Complex.I by
    push_cast; ring]
  rw [Complex.exp_pi_mul_I]; norm_num

lemma ev0_e (M : ℚ≥0) :
    ev 0 (AddMonoidAlgebra.single (1 / (2 * M)) 1 - 1) = 0 := by
  rw [map_sub, map_one]
  simp only [ev, AddMonoidAlgebra.lift_single, one_smul]
  rw [psi_zero]; simp

-- integrality over C[X]
lemma int_single (q : ℚ≥0) :
    @IsIntegral ℂ[X] A _ _ (Polynomial.aeval (AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ℂ) : A)).toRingHom.toAlgebra
      (AddMonoidAlgebra.single q 1) := by
  let _ : Algebra ℂ[X] A := (Polynomial.aeval (AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ℂ) : A)).toRingHom.toAlgebra
  have hd : 0 < q.den := q.den_pos
  refine IsIntegral.of_pow hd ?_
  have : (AddMonoidAlgebra.single q (1:ℂ) : A) ^ q.den = algebraMap ℂ[X] A (X ^ q.num) := by
    rw [AddMonoidAlgebra.single_pow, one_pow]
    show _ = Polynomial.aeval _ _
    rw [map_pow, Polynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
    exact NNRat.mul_den_eq_num q
  rw [this]
  exact isIntegral_algebraMap


lemma dimA : Ring.DimensionLEOne A := by
  let _ : Algebra ℂ[X] A := (Polynomial.aeval (AddMonoidAlgebra.single (1 : ℚ≥0) (1 : ℂ) : A)).toRingHom.toAlgebra
  have : Algebra.IsIntegral ℂ[X] A := by
    refine ⟨fun x => ?_⟩
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact isIntegral_zero
    | add x y hx hy => exact hx.add hy
    | single m r =>
      have : (AddMonoidAlgebra.single m r : A) = algebraMap ℂ[X] A (C r) * AddMonoidAlgebra.single m 1 := by
        show _ = Polynomial.aeval _ (C r) * _
        rw [Polynomial.aeval_C, AddMonoidAlgebra.coe_algebraMap]
        simp [AddMonoidAlgebra.single_mul_single]
      rw [this]
      exact isIntegral_algebraMap.mul (int_single m)
  exact Ring.DimensionLEOne.of_isIntegral ℂ[X] A

lemma e_ne (M : ℚ≥0) (hM : M ≠ 0) : (AddMonoidAlgebra.single (1 / (2 * M)) 1 - 1 : A) ≠ 0 := by
  intro h
  have := ev_e M hM
  rw [h, map_zero] at this
  norm_num at this

lemma krA : ringKrullDim A = 1 := by
  have := dimA
  apply eq_of_le_of_not_lt
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · intro h'
    have h'' : ringKrullDim A ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    have hF : IsField A := Ring.KrullDimLE.isField_of_isDomain
    let _ := hF.toField
    have hne : RingHom.ker (ev 0).toRingHom ≠ ⊤ := by
      intro ht
      have : (1 : A) ∈ RingHom.ker (ev 0).toRingHom := by rw [ht]; trivial
      simp at this
    have hb := (Ideal.eq_bot_or_top (RingHom.ker (ev 0).toRingHom)).resolve_right hne
    have hm : (AddMonoidAlgebra.single (1 / (2 * 1)) 1 - 1 : A) ∈ RingHom.ker (ev 0).toRingHom :=
      ev0_e 1
    rw [hb, Ideal.mem_bot] at hm
    exact e_ne 1 one_ne_zero hm


noncomputable def evB (M : ℚ≥0) : ULift.{u} A →+* ℂ := (ev M).toRingHom.comp ULift.ringEquiv.toRingHom

lemma evB_apply (M : ℚ≥0) (x : ULift.{u} A) : evB M x = ev M x.down := by
  simp only [evB, RingHom.comp_apply]; rfl

lemma den_nat (q : ℚ≥0) (D : ℕ) (hD : q.den ∣ D) : ∃ n : ℕ, (D : ℚ≥0) * q = n := by
  obtain ⟨k, hk⟩ := hD
  refine ⟨k * q.num, ?_⟩
  rw [hk, Nat.cast_mul, Nat.cast_mul, mul_comm (q.den : ℚ≥0), mul_assoc, mul_comm (q.den : ℚ≥0),
    NNRat.mul_den_eq_num]

theorem dis : ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsAffine Y → ringKrullDim Γ(Y, ⊤) = 1 → Mono f →
            ConnectedSpace X → IsAffine X) := by
  have hdom : IsDomain (ULift.{u} A) := MulEquiv.isDomain A (ULift.ringEquiv.toMulEquiv)
  let m : PrimeSpectrum (ULift.{u} A) := ⟨RingHom.ker (evB 0), RingHom.ker_isPrime _⟩
  let p : ℚ≥0 → PrimeSpectrum (ULift.{u} A) := fun M => ⟨RingHom.ker (evB M), RingHom.ker_isPrime _⟩
  have hpm : ∀ M : ℚ≥0, M ≠ 0 → p M ≠ m := by
    intro M hM h
    have h1 : (ULift.up.{u} (AddMonoidAlgebra.single (1 / (2 * M)) 1 - 1 : A)) ∈ m.asIdeal := by
      show evB 0 _ = 0
      rw [evB_apply]; exact ev0_e M
    rw [← h] at h1
    have h2 : evB.{u} M (ULift.up.{u} (AddMonoidAlgebra.single (1 / (2 * M)) 1 - 1 : A)) = 0 := h1
    rw [evB_apply, ev_e M hM] at h2
    norm_num at h2
  refine key (CommRingCat.of (ULift.{u} A)) ?_ m ?_ ⟨p 1, hpm 1 one_ne_zero⟩ ?_
  · show ringKrullDim (ULift.{u} A) = 1
    rw [ringKrullDim_eq_of_ringEquiv ULift.ringEquiv]; exact krA
  · rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    show (RingHom.ker (evB 0)).IsMaximal
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    refine ⟨ULift.up (algebraMap ℂ A c), ?_⟩
    rw [evB_apply]; exact (ev 0).commutes c
  · intro t ht
    let Q : Finset ℚ≥0 := t.biUnion (fun x => (ULift.down x : A).coeff.support)
    let D : ℕ := ∏ q ∈ Q, q.den
    have hD : (D : ℚ≥0) ≠ 0 := by
      have : 0 < D := Finset.prod_pos (fun q _ => q.den_pos)
      exact_mod_cast this.ne'
    refine ⟨p D, hpm D hD, fun x hx => ?_⟩
    show evB D x = 0
    rw [evB_apply, ev_eq]
    · rw [← evB_apply]; exact ht x hx
    · intro q hq
      apply den_nat
      exact Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hq⟩)

end OMA.X_mo_327550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := OMA.X_mo_327550.dis
