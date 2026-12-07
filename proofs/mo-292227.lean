import OMAStatements.S_mo_292227
import Mathlib

/-!
# Counterexample to every z-adically complete étale cover of Spec(A((z))) being of the form Spec(B((z^{1/n})))

We set `A = ℂ[x, x⁻¹]` (`LaurentPolynomial ℂ`) and `R = A((z))[T] / (T^2 - x z)` (with
`(z)`-adically complete `A[[z]]`-model `R₀ = A[[z]][T] / (T^2 - x z)`).
Every finite étale cover `Spec(B((z^{1/n})))` has `n` even if `√(x z)` lies in it, forcing a
square root of `z` in `R`; however `u^2 = z` in `R` reduces to `x c^2 = 1` in `ℂ[x, x⁻¹]`,
which is impossible.
-/

namespace OMA_mo_292227

open OMA.S_mo_292227 HahnSeries Polynomial

abbrev A0 : Type := LaurentPolynomial ℂ

lemma finiteType_A0 : Algebra.FiniteType ℂ A0 := by
  refine ⟨⟨{LaurentPolynomial.T 1, LaurentPolynomial.T (-1)}, ?_⟩⟩
  rw [eq_top_iff]
  have hmem : ∀ p : A0, p ∈ Algebra.adjoin ℂ (↑({LaurentPolynomial.T 1, LaurentPolynomial.T (-1)} : Finset A0) : Set A0) := by
    intro p
    induction p using LaurentPolynomial.induction_on with
    | h_C a => exact Subalgebra.algebraMap_mem _ a
    | h_add hp hq => exact Subalgebra.add_mem _ hp hq
    | h_C_mul_T n a h =>
      have h1 : LaurentPolynomial.C a * LaurentPolynomial.T ((n : ℤ) + 1) =
          (LaurentPolynomial.C a * LaurentPolynomial.T n) * LaurentPolynomial.T 1 := by
        rw [mul_assoc, ← LaurentPolynomial.T_add]
      rw [h1]
      exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (by simp))
    | h_C_mul_T_Z n a h =>
      have h1 : LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ) - 1) =
          (LaurentPolynomial.C a * LaurentPolynomial.T (-n)) * LaurentPolynomial.T (-1) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add, sub_eq_add_neg]
      rw [h1]
      exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (by simp))
  exact fun p _ => hmem p

noncomputable def embedA0 : A0 →+* LaurentSeries ℂ :=
  LaurentPolynomial.eval₂ HahnSeries.C
    (Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero))

lemma embedA0_T1 : embedA0 (LaurentPolynomial.T 1) = HahnSeries.single 1 (1 : ℂ) := by
  simp [embedA0, LaurentPolynomial.eval₂_T]

lemma not_T1_mul_sq_eq_one (c : A0) : (LaurentPolynomial.T 1 : A0) * c ^ 2 ≠ 1 := by
  intro hc
  have h1 := congrArg embedA0 hc
  rw [map_mul, map_pow, map_one, embedA0_T1] at h1
  by_cases hc0 : embedA0 c = 0
  · simp [hc0] at h1
  · have ho := congrArg HahnSeries.order h1
    have hs : (HahnSeries.single 1 (1 : ℂ) : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    have hsq : (embedA0 c : LaurentSeries ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
    have hm : ((HahnSeries.single 1 (1 : ℂ) : LaurentSeries ℂ) * (embedA0 c) ^ 2).order =
        (HahnSeries.single 1 (1 : ℂ) : LaurentSeries ℂ).order + ((embedA0 c) ^ 2).order :=
      HahnSeries.order_mul hs hsq
    rw [hm, HahnSeries.order_pow (embedA0 c) 2, HahnSeries.order_single one_ne_zero,
      HahnSeries.order_one] at ho
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at ho
    omega

noncomputable def x_ps : PowerSeries A0 :=
  PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X

noncomputable def x_ls : LaurentSeries A0 :=
  HahnSeries.single 1 (LaurentPolynomial.T 1)

noncomputable def P₀ : (PowerSeries A0)[X] :=
  Polynomial.X ^ 2 - Polynomial.C x_ps

noncomputable def P : (LaurentSeries A0)[X] :=
  Polynomial.X ^ 2 - Polynomial.C x_ls

lemma P₀_monic : P₀.Monic := by
  unfold P₀
  exact Polynomial.monic_X_pow_sub_C _ (by decide)

lemma P_monic : P.Monic := by
  unfold P
  exact Polynomial.monic_X_pow_sub_C _ (by decide)

abbrev R0 : Type := AdjoinRoot P₀
abbrev R1 : Type := AdjoinRoot P

lemma map_x_ps : algebraMap (PowerSeries A0) (LaurentSeries A0) x_ps = x_ls := by
  simp [x_ps, x_ls, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
    HahnSeries.single_mul_single]

lemma map_P₀ : P₀.map (algebraMap (PowerSeries A0) (LaurentSeries A0)) = P := by
  simp [P₀, P, map_x_ps]

noncomputable def r0ToR1 : R0 →+* R1 :=
  AdjoinRoot.lift ((algebraMap (LaurentSeries A0) R1).comp (algebraMap (PowerSeries A0) (LaurentSeries A0)))
    (AdjoinRoot.root P) (by
    rw [← Polynomial.eval₂_map, map_P₀]
    exact AdjoinRoot.eval₂_root P)

lemma r0ToR1_comp :
    r0ToR1.comp (algebraMap (PowerSeries A0) R0) =
      (algebraMap (LaurentSeries A0) R1).comp (algebraMap (PowerSeries A0) (LaurentSeries A0)) := by
  ext f
  simp [r0ToR1]

lemma powerSeries_isAdicComplete (K : Type*) [CommRing K] :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries K)}) (PowerSeries K) := by
  let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K)}
  have hpow_I : ∀ n : ℕ, (I ^ n • (⊤ : Submodule (PowerSeries K) (PowerSeries K))) =
      Ideal.span {(PowerSeries.X : PowerSeries K) ^ n} := by
    intro n
    simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow]
  have hhaus : IsHausdorff I (PowerSeries K) := by
    refine ⟨fun f hf => ?_⟩
    ext d
    have hmem : f ∈ (I ^ (d + 1) • (⊤ : Submodule (PowerSeries K) (PowerSeries K))) :=
      SModEq.zero.mp (hf (d + 1))
    rw [hpow_I (d + 1), Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
    exact hmem d (Nat.lt_succ_self d)
  have hprec : IsPrecomplete I (PowerSeries K) := by
    refine ⟨fun seq hseq => ?_⟩
    refine ⟨PowerSeries.mk fun d => (seq (d + 1)).coeff d, fun n => ?_⟩
    rw [SModEq.sub_mem, hpow_I n, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro d hd
    have hdn : d + 1 ≤ n := hd
    have hmod : seq (d + 1) - seq n ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ (d + 1)} := by
      rw [← hpow_I (d + 1)]
      exact SModEq.sub_mem.mp (hseq hdn)
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmod
    have hcoeff := hmod d (Nat.lt_succ_self d)
    rw [map_sub, sub_eq_zero] at hcoeff
    rw [map_sub, PowerSeries.coeff_mk, ← hcoeff, sub_self]
  exact { toIsHausdorff := hhaus, toIsPrecomplete := hprec }

noncomputable def pb0 : PowerBasis (PowerSeries A0) R0 := AdjoinRoot.powerBasis' P₀_monic
noncomputable def pb1 : PowerBasis (LaurentSeries A0) R1 := AdjoinRoot.powerBasis' P_monic

lemma R0_isAdicComplete :
    IsAdicComplete (Ideal.span {algebraMap (PowerSeries A0) R0 PowerSeries.X}) R0 := by
  let I : Ideal (PowerSeries A0) := Ideal.span {(PowerSeries.X : PowerSeries A0)}
  let J : Ideal R0 := Ideal.span {algebraMap (PowerSeries A0) R0 PowerSeries.X}
  have hcomp := powerSeries_isAdicComplete A0
  have hpow_I : ∀ n : ℕ, (I ^ n • (⊤ : Submodule (PowerSeries A0) (PowerSeries A0))) =
      Ideal.span {(PowerSeries.X : PowerSeries A0) ^ n} := by
    intro n; simp only [smul_eq_mul, Ideal.mul_top, I, Ideal.span_singleton_pow]
  have hpow_J : ∀ n : ℕ, (J ^ n • (⊤ : Submodule R0 R0)) =
      Ideal.span {(algebraMap (PowerSeries A0) R0 PowerSeries.X) ^ n} := by
    intro n; simp only [smul_eq_mul, Ideal.mul_top, J, Ideal.span_singleton_pow]
  have hmem : ∀ (n : ℕ) (x : R0),
      x ∈ J ^ n • (⊤ : Submodule R0 R0) ↔
        ∀ i : Fin pb0.dim, pb0.basis.coord i x ∈ I ^ n • (⊤ : Submodule (PowerSeries A0) (PowerSeries A0)) := by
    intro n x
    rw [hpow_J n]
    constructor
    · intro hx i
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      rw [← map_pow, ← Algebra.smul_def, map_smul, hpow_I n, Ideal.mem_span_singleton, smul_eq_mul]
      exact ⟨pb0.basis.coord i r, rfl⟩
    · intro hx
      rw [← pb0.basis.sum_repr x]
      refine Ideal.sum_mem _ fun i _ => ?_
      have hi := hx i
      rw [hpow_I n, Ideal.mem_span_singleton] at hi
      rcases hi with ⟨c, hc⟩
      rw [← pb0.basis.coord_apply, hc, mul_smul, Algebra.smul_def, map_pow]
      rw [Ideal.mem_span_singleton]
      exact ⟨c • pb0.basis i, rfl⟩
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun seq hseq => ?_⟩ }
  · have hcoord : ∀ i : Fin pb0.dim, pb0.basis.coord i x = 0 := by
      intro i
      refine hcomp.toIsHausdorff.haus' (pb0.basis.coord i x) fun n => ?_
      exact SModEq.zero.mpr ((hmem n x).mp (SModEq.zero.mp (hx n)) i)
    rw [← pb0.basis.sum_repr x]
    simp only [← pb0.basis.coord_apply, hcoord, zero_smul, Finset.sum_const_zero]
  · have hlim : ∀ i : Fin pb0.dim, ∃ l : PowerSeries A0, ∀ n : ℕ,
        SModEq (I ^ n • (⊤ : Submodule (PowerSeries A0) (PowerSeries A0)))
          (pb0.basis.coord i (seq n)) l := by
      intro i
      refine hcomp.toIsPrecomplete.prec' (fun n => pb0.basis.coord i (seq n)) fun {m n} hmn => ?_
      rw [SModEq.sub_mem, ← map_sub]
      exact (hmem m (seq m - seq n)).mp (SModEq.sub_mem.mp (hseq hmn)) i
    choose lim hlim_spec using hlim
    refine ⟨∑ i : Fin pb0.dim, lim i • pb0.basis i, fun n => ?_⟩
    rw [SModEq.sub_mem]
    refine (hmem n _).mpr fun i => ?_
    rw [map_sub, map_sum]
    have hsum : (∑ j : Fin pb0.dim, pb0.basis.coord i (lim j • pb0.basis j)) = lim i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [map_smul, smul_eq_mul, pb0.basis.coord_apply, pb0.basis.repr_self,
          Finsupp.single_eq_of_ne hj.symm, mul_zero])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      rw [map_smul, smul_eq_mul, pb0.basis.coord_apply, pb0.basis.repr_self,
        Finsupp.single_eq_same, mul_one]
    rw [hsum]
    exact SModEq.sub_mem.mp (hlim_spec i n)

lemma R1_faithfullyFlat : Module.FaithfullyFlat (LaurentSeries A0) R1 := by
  have : Module.Free (LaurentSeries A0) R1 := Module.Free.of_basis pb1.basis
  have : Module.Flat (LaurentSeries A0) R1 := Module.Flat.of_free
  refine ⟨fun {m} hm htop => ?_⟩
  have h1 : (1 : R1) ∈ m • (⊤ : Submodule (LaurentSeries A0) R1) := by rw [htop]; trivial
  have hdim_pos : 0 < pb1.dim := by
    unfold pb1
    rw [AdjoinRoot.powerBasis'_dim]
    unfold P
    rw [Polynomial.natDegree_X_pow_sub_C]
    norm_num
  let i₀ : Fin pb1.dim := ⟨0, hdim_pos⟩
  have hi₀ : pb1.basis i₀ = 1 := by
    rw [PowerBasis.basis_eq_pow]
    simp [i₀]
  have hmem_m : pb1.basis.coord i₀ (1 : R1) ∈ m := by
    refine Submodule.smul_induction_on h1 ?_ ?_
    · intro r hr x _
      rw [map_smul, smul_eq_mul]
      exact m.mul_mem_right _ hr
    · intro x y hx hy
      rw [map_add]
      exact m.add_mem hx hy
  rw [← hi₀, pb1.basis.coord_apply, pb1.basis.repr_self] at hmem_m
  simp only [Finsupp.single_eq_same] at hmem_m
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr hmem_m)

lemma R0_finite : Module.Finite (PowerSeries A0) R0 := pb0.finite

lemma R1_finite : Module.Finite (LaurentSeries A0) R1 := pb1.finite

lemma pb0_dim : pb0.dim = 2 := by
  unfold pb0
  rw [AdjoinRoot.powerBasis'_dim]
  unfold P₀
  rw [Polynomial.natDegree_X_pow_sub_C]

lemma pb1_dim : pb1.dim = 2 := by
  unfold pb1
  rw [AdjoinRoot.powerBasis'_dim]
  unfold P
  rw [Polynomial.natDegree_X_pow_sub_C]

noncomputable def eFin0 : Fin 2 ≃ Fin pb0.dim := finCongr pb0_dim.symm
noncomputable def eFin1 : Fin 2 ≃ Fin pb1.dim := finCongr pb1_dim.symm

lemma pb0_basis_0 : pb0.basis (eFin0 0) = 1 := by
  rw [PowerBasis.basis_eq_pow]
  have h0 : (eFin0 0 : ℕ) = 0 := rfl
  rw [h0, pow_zero]

lemma pb0_basis_1 : pb0.basis (eFin0 1) = AdjoinRoot.root P₀ := by
  rw [PowerBasis.basis_eq_pow]
  have h1 : (eFin0 1 : ℕ) = 1 := rfl
  rw [h1, pow_one]
  rfl

lemma pb1_basis_0 : pb1.basis (eFin1 0) = 1 := by
  rw [PowerBasis.basis_eq_pow]
  have h0 : (eFin1 0 : ℕ) = 0 := rfl
  rw [h0, pow_zero]

lemma pb1_basis_1 : pb1.basis (eFin1 1) = AdjoinRoot.root P := by
  rw [PowerBasis.basis_eq_pow]
  have h1 : (eFin1 1 : ℕ) = 1 := rfl
  rw [h1, pow_one]
  rfl

lemma R0_decomp (x : R0) :
    x = pb0.basis.coord (eFin0 0) x • (1 : R0) +
      pb0.basis.coord (eFin0 1) x • AdjoinRoot.root P₀ := by
  conv_lhs => rw [← pb0.basis.sum_repr x, ← Equiv.sum_comp eFin0]
  rw [Fin.sum_univ_two]
  simp only [pb0.basis.coord_apply, pb0_basis_0, pb0_basis_1]

lemma R1_decomp (y : R1) :
    y = pb1.basis.coord (eFin1 0) y • (1 : R1) +
      pb1.basis.coord (eFin1 1) y • AdjoinRoot.root P := by
  conv_lhs => rw [← pb1.basis.sum_repr y, ← Equiv.sum_comp eFin1]
  rw [Fin.sum_univ_two]
  simp only [pb1.basis.coord_apply, pb1_basis_0, pb1_basis_1]

lemma R1_coord_lin (c d : LaurentSeries A0) :
    pb1.basis.coord (eFin1 0) (c • (1 : R1) + d • AdjoinRoot.root P) = c ∧
      pb1.basis.coord (eFin1 1) (c • (1 : R1) + d • AdjoinRoot.root P) = d := by
  rw [← pb1_basis_0, ← pb1_basis_1]
  have hne : eFin1 0 ≠ eFin1 1 := fun h => by have := eFin1.injective h; omega
  constructor
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      pb1.basis.coord_apply, pb1.basis.repr_self, Finsupp.single_eq_same, mul_one,
      pb1.basis.coord_apply, pb1.basis.repr_self, Finsupp.single_eq_of_ne hne, mul_zero,
      add_zero]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      pb1.basis.coord_apply, pb1.basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero,
      pb1.basis.coord_apply, pb1.basis.repr_self, Finsupp.single_eq_same, mul_one,
      zero_add]

lemma r0ToR1_injective : Function.Injective r0ToR1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxd := R0_decomp x
  have hc : ∀ f : PowerSeries A0,
      r0ToR1 (algebraMap (PowerSeries A0) R0 f) =
        algebraMap (LaurentSeries A0) R1 (algebraMap (PowerSeries A0) (LaurentSeries A0) f) :=
    fun f => RingHom.congr_fun r0ToR1_comp f
  have hroot : r0ToR1 (AdjoinRoot.root P₀) = AdjoinRoot.root P := AdjoinRoot.lift_root _
  have hmap : r0ToR1 x = algebraMap (PowerSeries A0) (LaurentSeries A0) (pb0.basis.coord (eFin0 0) x) • (1 : R1) +
      algebraMap (PowerSeries A0) (LaurentSeries A0) (pb0.basis.coord (eFin0 1) x) • AdjoinRoot.root P := by
    conv_lhs => rw [hxd]
    rw [map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, hc, hc, hroot,
      ← mul_one ((algebraMap (LaurentSeries A0) R1) ((algebraMap (PowerSeries A0) (LaurentSeries A0)) _)),
      ← Algebra.smul_def, ← Algebra.smul_def]
  have h01 := R1_coord_lin
    (algebraMap (PowerSeries A0) (LaurentSeries A0) (pb0.basis.coord (eFin0 0) x))
    (algebraMap (PowerSeries A0) (LaurentSeries A0) (pb0.basis.coord (eFin0 1) x))
  rw [← hmap, hx, (pb1.basis.coord (eFin1 0)).map_zero, (pb1.basis.coord (eFin1 1)).map_zero] at h01
  have hc0 : pb0.basis.coord (eFin0 0) x = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A0)
    rw [map_zero (HahnSeries.ofPowerSeries ℤ A0)]
    exact h01.1.symm
  have hc1 : pb0.basis.coord (eFin0 1) x = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A0)
    rw [map_zero (HahnSeries.ofPowerSeries ℤ A0)]
    exact h01.2.symm
  rw [hxd, hc0, hc1, zero_smul, zero_smul, add_zero]

lemma adjoinRoot_sq_sub_unit_etale (K : Type*) [CommRing K] (a a_inv h2 : K)
    (ha : a * a_inv = 1) (h2_inv : (2 : K) * h2 = 1) :
    Algebra.Etale K (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) := by
  let f : K[X] := Polynomial.X ^ 2 - Polynomial.C a
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  let pb := AdjoinRoot.powerBasis' hf_monic
  let p₁ : K[X] := Polynomial.C (h2 * a_inv) * Polynomial.X
  let p₂ : K[X] := -Polynomial.C a_inv
  have hcond : ∃ p₁ p₂ n, Polynomial.derivative f * p₁ + f * p₂ = (1 : K[X]) ^ n := by
    refine ⟨p₁, p₂, 1, ?_⟩
    have hderiv : Polynomial.derivative f = Polynomial.C (2 : K) * Polynomial.X := by
      dsimp [f]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Nat.cast_ofNat, pow_one, Polynomial.C_ofNat]
    calc Polynomial.derivative f * p₁ + f * p₂
        = (Polynomial.C (2 : K) * Polynomial.X) * (Polynomial.C (h2 * a_inv) * Polynomial.X) +
            (Polynomial.X ^ 2 - Polynomial.C a) * (-Polynomial.C a_inv) := by
          rw [hderiv]
      _ = Polynomial.C ((2 * h2) * a_inv - a_inv) * Polynomial.X ^ 2 + Polynomial.C (a * a_inv) := by
          simp only [Polynomial.C_mul, Polynomial.C_sub]; ring
      _ = 1 ^ 1 := by
          rw [h2_inv, one_mul, sub_self, Polynomial.C_0, zero_mul, zero_add, ha, Polynomial.C_1, pow_one]
  let pair : StandardEtalePair K :=
    { f := f, monic_f := hf_monic, g := 1, cond := hcond }
  have hmap : pair.HasMap (AdjoinRoot.root f) := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root f
    · simp [pair]
  have hbij : Function.Bijective (pair.lift (AdjoinRoot.root f) hmap) := by
    let I : Ideal (K[X][X]) :=
      Ideal.span {Polynomial.C pair.f, Polynomial.X * Polynomial.C pair.g - 1}
    let mk : K[X][X] →+* pair.Ring := Ideal.Quotient.mk I
    have heval_X : Polynomial.eval₂ (algebraMap K pair.Ring) pair.X f = 0 := by
      have hcomp : Polynomial.eval₂ (algebraMap K pair.Ring) pair.X f = mk (Polynomial.C f) := by
        calc Polynomial.eval₂ (algebraMap K pair.Ring) pair.X f
            = Polynomial.eval₂ (mk.comp (Polynomial.C.comp Polynomial.C)) (mk (Polynomial.C Polynomial.X)) f := rfl
          _ = mk (Polynomial.C (Polynomial.eval₂ Polynomial.C Polynomial.X f)) :=
              (Polynomial.hom_eval₂ f Polynomial.C (mk.comp Polynomial.C) Polynomial.X).symm
          _ = mk (Polynomial.C f) := by rw [Polynomial.eval₂_C_X]
      rw [hcomp]
      change Ideal.Quotient.mk I (Polynomial.C f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert _ _)
    let invHom : AdjoinRoot f →ₐ[K] pair.Ring :=
      { toRingHom := AdjoinRoot.lift (algebraMap K pair.Ring) pair.X heval_X
        commutes' := fun r => by simp [AdjoinRoot.lift_of] }
    have hright : Function.RightInverse invHom (pair.lift (AdjoinRoot.root f) hmap) := by
      intro y
      have hAlg : (pair.lift (AdjoinRoot.root f) hmap).comp invHom = AlgHom.id K (AdjoinRoot f) := by
        apply pb.algHom_ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, pb, AdjoinRoot.powerBasis'_gen]
        have h1 : invHom (AdjoinRoot.root f) = pair.X := AdjoinRoot.lift_root heval_X
        rw [h1]
        exact StandardEtalePair.lift_X pair (AdjoinRoot.root f) hmap
      exact AlgHom.congr_fun hAlg y
    have hleft : Function.LeftInverse invHom (pair.lift (AdjoinRoot.root f) hmap) := by
      intro z
      have hsurj : ∃ p : K[X][X], mk p = z := Ideal.Quotient.mk_surjective z
      obtain ⟨p, rfl⟩ := hsurj
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | monomial k c =>
        have hk : mk (Polynomial.monomial k c) = mk (Polynomial.C c) := by
          have hX1 : mk Polynomial.X = 1 := by
            change Ideal.Quotient.mk I (Polynomial.X : K[X][X]) = Ideal.Quotient.mk I 1
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            have hmem : Polynomial.X * Polynomial.C pair.g - 1 ∈ I :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            simpa [pair] using hmem
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX1, one_pow, mul_one]
        rw [hk]
        clear hk
        induction c using Polynomial.induction_on' with
        | add c1 c2 hc1 hc2 =>
          rw [Polynomial.C_add, map_add, map_add, map_add, hc1, hc2]
        | monomial m b =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow]
          have hC : mk (Polynomial.C (Polynomial.C b)) = algebraMap K pair.Ring b := rfl
          have hX : mk (Polynomial.C Polynomial.X) = pair.X := rfl
          rw [map_mul, map_pow, hC, hX]
          simp only [map_mul, map_pow, AlgHom.commutes, StandardEtalePair.lift_X]
          congr 1
          congr 1
          exact AdjoinRoot.lift_root heval_X
    exact ⟨hleft.injective, hright.surjective⟩
  have : Algebra.IsStandardEtale K (AdjoinRoot f) :=
    Algebra.IsStandardEtale.mk ⟨⟨pair, AdjoinRoot.root f, hmap, hbij⟩⟩
  exact inferInstance

lemma R1_etale : Algebra.Etale (LaurentSeries A0) R1 := by
  let x_ls_inv : LaurentSeries A0 := HahnSeries.single (-1) (LaurentPolynomial.T (-1))
  have hx_mul : x_ls * x_ls_inv = 1 := by
    unfold x_ls x_ls_inv
    rw [HahnSeries.single_mul_single, add_neg_cancel, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, HahnSeries.single_zero_one]
  let half : LaurentSeries A0 := HahnSeries.C (LaurentPolynomial.C (2 : ℂ)⁻¹)
  have h2_half : (2 : LaurentSeries A0) * half = 1 := by
    have h2 : (2 : LaurentSeries A0) = HahnSeries.C (LaurentPolynomial.C (2 : ℂ)) := by
      rw [← map_ofNat (HahnSeries.C.comp LaurentPolynomial.C) 2]
      rfl
    rw [h2, ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]
  exact adjoinRoot_sq_sub_unit_etale (LaurentSeries A0) x_ls x_ls_inv half hx_mul h2_half

lemma ofPowerSeries_coeff_neg (K : Type*) [CommRing K] (a : PowerSeries K) {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ K a).coeff i = 0 := by
  unfold HahnSeries.ofPowerSeries
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = i at hn
  omega

lemma clear_denom (b : LaurentSeries A0) :
    ∃ (m : ℕ) (a : PowerSeries A0),
      (HahnSeries.single (1 : ℤ) (1 : A0)) ^ m * b = algebraMap (PowerSeries A0) (LaurentSeries A0) a := by
  by_cases hb : b = 0
  · refine ⟨0, 0, by simp [hb]⟩
  · let m : ℕ := (-b.order).toNat
    have hm : -(m : ℤ) ≤ b.order := by dsimp [m]; omega
    let a : PowerSeries A0 := PowerSeries.mk fun d : ℕ => b.coeff ((d : ℤ) - m)
    refine ⟨m, a, ?_⟩
    refine HahnSeries.ext (funext fun i => ?_)
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_single_mul, one_mul]
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change b.coeff ((n : ℤ) - m) = (HahnSeries.ofPowerSeries ℤ A0 a).coeff (n : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    · have hi' : i < 0 := not_le.mp hi
      change b.coeff (i - m) = (HahnSeries.ofPowerSeries ℤ A0 a).coeff i
      rw [ofPowerSeries_coeff_neg A0 a hi']
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega : i - (m : ℤ) < b.order)

lemma R1_isLocalization :
    let : Algebra R0 R1 := r0ToR1.toAlgebra
    IsLocalization.Away (algebraMap (PowerSeries A0) R0 PowerSeries.X) R1 := by
  let : Algebra R0 R1 := r0ToR1.toAlgebra
  let x₀ : R0 := algebraMap (PowerSeries A0) R0 PowerSeries.X
  let z_ls : LaurentSeries A0 := HahnSeries.single (1 : ℤ) (1 : A0)
  have hx₀ : algebraMap R0 R1 x₀ = algebraMap (LaurentSeries A0) R1 z_ls := by
    change r0ToR1 (algebraMap (PowerSeries A0) R0 PowerSeries.X) = algebraMap (LaurentSeries A0) R1 z_ls
    rw [← RingHom.comp_apply, r0ToR1_comp]
    simp [z_ls, HahnSeries.ofPowerSeries_X]
  refine ⟨{ map_units := ?_, surj := ?_, exists_of_eq := ?_ }⟩
  · rintro ⟨y, k, rfl⟩
    rw [map_pow, hx₀, ← map_pow]
    refine IsUnit.map _ (IsUnit.pow k ?_)
    exact IsUnit.of_mul_eq_one (HahnSeries.single (-1) (1 : A0)) (by
      simp [z_ls, HahnSeries.single_mul_single, HahnSeries.single_zero_one])
  · intro s
    have hsd := R1_decomp s
    obtain ⟨m₁, a₁, h₁⟩ := clear_denom (pb1.basis.coord (eFin1 0) s)
    obtain ⟨m₂, a₂, h₂⟩ := clear_denom (pb1.basis.coord (eFin1 1) s)
    let m : ℕ := m₁ + m₂
    let num : R0 :=
      algebraMap (PowerSeries A0) R0 (PowerSeries.X ^ m₂ * a₁) +
        algebraMap (PowerSeries A0) R0 (PowerSeries.X ^ m₁ * a₂) * AdjoinRoot.root P₀
    let den : Submonoid.powers x₀ := ⟨x₀ ^ m, m, rfl⟩
    refine ⟨⟨num, den⟩, ?_⟩
    have hm1 : z_ls ^ m * pb1.basis.coord (eFin1 0) s =
        algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₂ * a₁) := by
      calc z_ls ^ (m₁ + m₂) * pb1.basis.coord (eFin1 0) s
          = z_ls ^ m₂ * (z_ls ^ m₁ * pb1.basis.coord (eFin1 0) s) := by ring
        _ = z_ls ^ m₂ * algebraMap (PowerSeries A0) (LaurentSeries A0) a₁ := by rw [h₁]
        _ = algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₂ * a₁) := by
            simp [z_ls, map_mul, map_pow, HahnSeries.ofPowerSeries_X]
    have hm2 : z_ls ^ m * pb1.basis.coord (eFin1 1) s =
        algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₁ * a₂) := by
      calc z_ls ^ (m₁ + m₂) * pb1.basis.coord (eFin1 1) s
          = z_ls ^ m₁ * (z_ls ^ m₂ * pb1.basis.coord (eFin1 1) s) := by ring
        _ = z_ls ^ m₁ * algebraMap (PowerSeries A0) (LaurentSeries A0) a₂ := by rw [h₂]
        _ = algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₁ * a₂) := by
            simp [z_ls, map_mul, map_pow, HahnSeries.ofPowerSeries_X]
    have hden : algebraMap R0 R1 (den : R0) = algebraMap (LaurentSeries A0) R1 (z_ls ^ m) := by
      change algebraMap R0 R1 (x₀ ^ m) = _
      rw [map_pow, hx₀, map_pow]
    have hnum : algebraMap R0 R1 num =
        algebraMap (LaurentSeries A0) R1 (algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₂ * a₁)) +
          algebraMap (LaurentSeries A0) R1 (algebraMap (PowerSeries A0) (LaurentSeries A0) (PowerSeries.X ^ m₁ * a₂)) *
            AdjoinRoot.root P := by
      change r0ToR1 num = _
      simp only [num, map_add, map_mul, ← RingHom.comp_apply, r0ToR1_comp]
      simp [r0ToR1, AdjoinRoot.lift_root]
    have hsmul : ∀ (r : LaurentSeries A0) (x : R1), r • x = algebraMap (LaurentSeries A0) R1 r * x :=
      fun r x => Algebra.smul_def r x
    rw [hden, hnum, ← hm1, ← hm2]
    conv_lhs => rw [hsd]; rw [hsmul, hsmul, mul_one]
    simp only [map_mul, add_mul]
    ring
  · intro x y hxy
    exact ⟨1, by simpa using r0ToR1_injective hxy⟩

noncomputable def dblA0 : A0 →+* A0 :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (AddMonoidHom.mulLeft (2 : ℤ))

lemma dblA0_apply_coeff (a : A0) (k : ℤ) :
    (dblA0 a).coeff (2 * k) = a.coeff k := by
  rw [dblA0, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact Finsupp.mapDomain_apply (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0)) a.coeff k

lemma dblA0_injective : Function.Injective dblA0 := by
  intro a b hab
  ext k
  rw [← dblA0_apply_coeff a k, ← dblA0_apply_coeff b k, hab]

lemma dblA0_T1 : dblA0 (LaurentPolynomial.T 1) = LaurentPolynomial.T 2 := by
  rw [dblA0, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

lemma embDomainRingHom_coeff_notMem {R : Type*} [CommRing R] (f : ℤ →+ ℤ)
    (hf_inj : Function.Injective f) (hf_mono : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (x : LaurentSeries R) {m : ℤ} (hm : m ∉ Set.range f) :
    (HahnSeries.embDomainRingHom (R := R) f hf_inj hf_mono x).coeff m = 0 := by
  dsimp only [HahnSeries.embDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact HahnSeries.embDomain_of_notMem_range hm

noncomputable def dblLS : LaurentSeries A0 →+* LaurentSeries A0 :=
  let coeffMap : LaurentSeries A0 →+* LaurentSeries A0 :=
    { toFun := fun x => x.map dblA0
      map_one' := HahnSeries.map_one dblA0.toMonoidWithZeroHom
      map_mul' := fun _ _ => HahnSeries.map_mul dblA0.toNonUnitalRingHom
      map_zero' := HahnSeries.map_zero dblA0.toMonoidWithZeroHom.toZeroHom
      map_add' := fun _ _ => HahnSeries.map_add dblA0.toAddMonoidHom }
  let powSub : LaurentSeries A0 →+* LaurentSeries A0 :=
    HahnSeries.embDomainRingHom (R := A0) (AddMonoidHom.mulLeft (2 : ℤ))
      (mul_right_injective₀ (by norm_num : (2 : ℤ) ≠ 0))
      (fun _ _ => mul_le_mul_iff_right₀ (by norm_num : (0 : ℤ) < 2))
  powSub.comp coeffMap

lemma dblLS_coeff_even (h : LaurentSeries A0) (k : ℤ) :
    (dblLS h).coeff (2 * k) = dblA0 (h.coeff k) := by
  unfold dblLS
  dsimp only [HahnSeries.embDomainRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  erw [HahnSeries.embDomain_coeff]
  rfl

lemma dblLS_coeff_odd (h : LaurentSeries A0) (k : ℤ) :
    (dblLS h).coeff (2 * k + 1) = 0 := by
  unfold dblLS
  dsimp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  apply embDomainRingHom_coeff_notMem
  rintro ⟨j, hj⟩
  change 2 * j = 2 * k + 1 at hj
  omega

lemma dblLS_single (a : ℤ) (r : A0) :
    dblLS (HahnSeries.single a r) = HahnSeries.single (2 * a) (dblA0 r) := by
  refine HahnSeries.ext (funext fun m => ?_)
  rw [HahnSeries.coeff_single]
  by_cases hm : m = 2 * a
  · subst hm
    rw [dblLS_coeff_even, HahnSeries.coeff_single, if_pos rfl, if_pos rfl]
  · rw [if_neg hm]
    by_cases he : ∃ k : ℤ, m = 2 * k
    · rcases he with ⟨k, rfl⟩
      rw [dblLS_coeff_even, HahnSeries.coeff_single, if_neg (fun h => hm (by rw [h])), map_zero]
    · unfold dblLS
      dsimp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      apply embDomainRingHom_coeff_notMem
      rintro ⟨k, hk⟩
      exact he ⟨k, hk.symm⟩

lemma dblLS_injective : Function.Injective dblLS := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  refine HahnSeries.ext (funext fun k => ?_)
  apply dblA0_injective
  have h0 : (dblLS h).coeff (2 * k) = 0 := by rw [hh]; rfl
  rw [dblLS_coeff_even] at h0
  have hzero : (0 : LaurentSeries A0).coeff k = 0 := rfl
  rw [hzero, map_zero, h0]

lemma dblLS_x_ls : dblLS x_ls = x_ls ^ 2 := by
  unfold x_ls
  rw [dblLS_single, dblA0_T1, sq, HahnSeries.single_mul_single, ← LaurentPolynomial.T_add]
  norm_num

noncomputable def embedR1 : R1 →+* LaurentSeries A0 :=
  AdjoinRoot.lift dblLS x_ls (by
    rw [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, dblLS_x_ls, sub_self])

lemma embedR1_injective : Function.Injective embedR1 := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have hrd := R1_decomp r
  let f := pb1.basis.coord (eFin1 0) r
  let g := pb1.basis.coord (eFin1 1) r
  have hsmul : ∀ (c : LaurentSeries A0) (x : R1), c • x = algebraMap (LaurentSeries A0) R1 c * x :=
    fun c x => Algebra.smul_def c x
  have hval : embedR1 r = dblLS f + dblLS g * x_ls := by
    conv_lhs => rw [hrd]; rw [hsmul, hsmul, mul_one]
    simp only [map_add, map_mul]
    have hof : ∀ c : LaurentSeries A0, embedR1 (algebraMap (LaurentSeries A0) R1 c) = dblLS c :=
      fun c => AdjoinRoot.lift_of _
    have hrt : embedR1 (AdjoinRoot.root P) = x_ls := AdjoinRoot.lift_root _
    rw [hof, hof, hrt]
  rw [hval] at hr
  have hf : f = 0 := by
    refine HahnSeries.ext (funext fun k => ?_)
    apply dblA0_injective
    have hcoeff := congrArg (fun x : LaurentSeries A0 => x.coeff (2 * k)) hr
    change (dblLS f).coeff (2 * k) + (dblLS g * x_ls).coeff (2 * k) = 0 at hcoeff
    have hodd : (dblLS g * x_ls).coeff (2 * k) = 0 := by
      rw [mul_comm, x_ls, HahnSeries.coeff_single_mul]
      have h0 : (dblLS g).coeff (2 * k - 1) = 0 := by
        have h2 : 2 * k - 1 = 2 * (k - 1) + 1 := by ring
        rw [h2, dblLS_coeff_odd]
      rw [h0, mul_zero]
    rw [hodd, add_zero, dblLS_coeff_even] at hcoeff
    have hzero : (0 : LaurentSeries A0).coeff k = 0 := rfl
    rw [hzero, map_zero, hcoeff]
  rw [hf, map_zero, zero_add] at hr
  have hg_mul := congrArg (· * HahnSeries.single (-1) (LaurentPolynomial.T (-1))) hr
  have hx_mul : x_ls * HahnSeries.single (-1) (LaurentPolynomial.T (-1)) = 1 := by
    unfold x_ls
    rw [HahnSeries.single_mul_single, add_neg_cancel, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, HahnSeries.single_zero_one]
  rw [mul_assoc, hx_mul, mul_one, zero_mul] at hg_mul
  have hg : g = 0 := dblLS_injective (by rw [map_zero]; exact hg_mul)
  rw [hrd, hsmul, hsmul]
  change algebraMap (LaurentSeries A0) R1 f * 1 + algebraMap (LaurentSeries A0) R1 g * AdjoinRoot.root P = 0
  rw [hf, hg, map_zero, zero_mul, zero_mul, add_zero]

lemma R1_isDomain : IsDomain R1 :=
  Function.Injective.isDomain embedR1 embedR1_injective

end OMA_mo_292227

open OMA_mo_292227 OMA.S_mo_292227 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292227.main) := by
  intro hmain
  let : Algebra R0 R1 := r0ToR1.toAlgebra
  have : IsScalarTower (PowerSeries A0) R0 R1 :=
    IsScalarTower.of_algebraMap_eq fun f => (RingHom.congr_fun r0ToR1_comp f).symm
  have : Algebra.FiniteType ℂ A0 := finiteType_A0
  have : IsDomain R1 := R1_isDomain
  obtain ⟨n, hn, B, instRingB, instAlgB, _, ⟨e⟩⟩ :=
    hmain A0 R0 R1 R0_finite R0_isAdicComplete R1_isLocalization R1_finite R1_faithfullyFlat R1_etale
  let : Algebra (LaurentSeries A0) (LaurentSeries B) := (laurentBaseChange A0 B n hn).toAlgebra
  have : IsDomain (LaurentSeries B) :=
    Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have : IsDomain B :=
    Function.Injective.isDomain (HahnSeries.C (Γ := ℤ) (R := B)) HahnSeries.C_injective
  let h : LaurentSeries B := e (AdjoinRoot.root P)
  have hbase_single : ∀ (a : ℤ) (r : A0),
      laurentBaseChange A0 B n hn (HahnSeries.single a r) =
        HahnSeries.single ((n : ℤ) * a) (algebraMap A0 B r) := by
    intro a r
    refine HahnSeries.ext (funext fun m => ?_)
    rw [HahnSeries.coeff_single]
    by_cases hm : m = (n : ℤ) * a
    · subst hm
      unfold laurentBaseChange
      dsimp only [HahnSeries.embDomainRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      erw [HahnSeries.embDomain_coeff, HahnSeries.map_coeff, HahnSeries.coeff_single]
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hm]
      by_cases he : ∃ k : ℤ, m = (n : ℤ) * k
      · rcases he with ⟨k, rfl⟩
        unfold laurentBaseChange
        dsimp only [HahnSeries.embDomainRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk]
        erw [HahnSeries.embDomain_coeff, HahnSeries.map_coeff, HahnSeries.coeff_single]
        rw [if_neg (fun hk => hm (by rw [hk])), map_zero]
      · unfold laurentBaseChange
        dsimp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        apply embDomainRingHom_coeff_notMem
        rintro ⟨k, hk⟩
        exact he ⟨k, hk.symm⟩
  have hT1_ne : algebraMap A0 B (LaurentPolynomial.T 1) ≠ 0 := by
    intro h0
    have hmul : algebraMap A0 B (LaurentPolynomial.T 1) * algebraMap A0 B (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hh_sq : h ^ 2 = HahnSeries.single (n : ℤ) (algebraMap A0 B (LaurentPolynomial.T 1)) := by
    have hrt : (AdjoinRoot.root P) ^ 2 = algebraMap (LaurentSeries A0) R1 x_ls := by
      have hsub := AdjoinRoot.eval₂_root P
      rw [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hsub
      exact hsub
    calc h ^ 2 = e ((AdjoinRoot.root P) ^ 2) := (map_pow e _ 2).symm
      _ = e (algebraMap (LaurentSeries A0) R1 x_ls) := by rw [hrt]
      _ = algebraMap (LaurentSeries A0) (LaurentSeries B) x_ls := e.commutes x_ls
      _ = HahnSeries.single ((n : ℤ) * 1) (algebraMap A0 B (LaurentPolynomial.T 1)) := hbase_single 1 _
      _ = HahnSeries.single (n : ℤ) (algebraMap A0 B (LaurentPolynomial.T 1)) := by rw [mul_one]
  have hh_sq_ne : h ^ 2 ≠ 0 := by
    rw [hh_sq]
    exact HahnSeries.single_ne_zero hT1_ne
  have hh_ne : h ≠ 0 := fun h0 => hh_sq_ne (by simp [h0])
  have hn_even : (n : ℤ) = 2 * h.order := by
    have ho := congrArg HahnSeries.order hh_sq
    rw [HahnSeries.order_pow, HahnSeries.order_single hT1_ne, nsmul_eq_mul, Nat.cast_ofNat] at ho
    exact ho.symm
  let k₀ : ℤ := h.order
  let z_ls : LaurentSeries A0 := HahnSeries.single 1 (1 : A0)
  let u : R1 := e.symm (HahnSeries.single k₀ (1 : B))
  have hu_sq : u ^ 2 = algebraMap (LaurentSeries A0) R1 z_ls := by
    have hsqB : (HahnSeries.single k₀ (1 : B)) ^ 2 = HahnSeries.single (n : ℤ) (1 : B) := by
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, Nat.cast_ofNat, ← hn_even]
    have hzB : algebraMap (LaurentSeries A0) (LaurentSeries B) z_ls = HahnSeries.single (n : ℤ) (1 : B) := by
      change laurentBaseChange A0 B n hn (HahnSeries.single 1 (1 : A0)) = _
      rw [hbase_single, mul_one, map_one]
    calc u ^ 2 = e.symm ((HahnSeries.single k₀ (1 : B)) ^ 2) := (map_pow e.symm _ 2).symm
      _ = e.symm (algebraMap (LaurentSeries A0) (LaurentSeries B) z_ls) := by rw [hsqB, hzB]
      _ = algebraMap (LaurentSeries A0) R1 z_ls := e.symm.commutes z_ls
  have hud := R1_decomp u
  let f : LaurentSeries A0 := pb1.basis.coord (eFin1 0) u
  let g : LaurentSeries A0 := pb1.basis.coord (eFin1 1) u
  have hsmul : ∀ (c : LaurentSeries A0) (x : R1), c • x = algebraMap (LaurentSeries A0) R1 c * x :=
    fun c x => Algebra.smul_def c x
  have hrt : (AdjoinRoot.root P) ^ 2 = algebraMap (LaurentSeries A0) R1 x_ls := by
    have hsub := AdjoinRoot.eval₂_root P
    rw [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hsub
    exact hsub
  have hu_sq' : u ^ 2 = (f ^ 2 + x_ls * g ^ 2) • (1 : R1) + (2 * f * g) • AdjoinRoot.root P := by
    have h1 : u = algebraMap (LaurentSeries A0) R1 f + algebraMap (LaurentSeries A0) R1 g * AdjoinRoot.root P := by
      conv_lhs => rw [hud]; rw [hsmul, hsmul, mul_one]
    have h2 : (algebraMap (LaurentSeries A0) R1 f + algebraMap (LaurentSeries A0) R1 g * AdjoinRoot.root P) ^ 2 =
        algebraMap (LaurentSeries A0) R1 (f ^ 2 + x_ls * g ^ 2) +
          algebraMap (LaurentSeries A0) R1 (2 * f * g) * AdjoinRoot.root P := by
      calc (algebraMap (LaurentSeries A0) R1 f + algebraMap (LaurentSeries A0) R1 g * AdjoinRoot.root P) ^ 2
          = algebraMap (LaurentSeries A0) R1 f ^ 2 +
              algebraMap (LaurentSeries A0) R1 g ^ 2 * (AdjoinRoot.root P) ^ 2 +
              2 * algebraMap (LaurentSeries A0) R1 f * algebraMap (LaurentSeries A0) R1 g * AdjoinRoot.root P := by
            ring
        _ = algebraMap (LaurentSeries A0) R1 (f ^ 2 + x_ls * g ^ 2) +
              algebraMap (LaurentSeries A0) R1 (2 * f * g) * AdjoinRoot.root P := by
            rw [hrt]
            simp only [map_add, map_mul, map_pow, map_ofNat]
            ring
    rw [h1, h2, hsmul, hsmul, mul_one]
  have hz_lin : algebraMap (LaurentSeries A0) R1 z_ls = z_ls • (1 : R1) + (0 : LaurentSeries A0) • AdjoinRoot.root P := by
    rw [hsmul, hsmul, mul_one, map_zero, zero_mul, add_zero]
  have hlin1 := R1_coord_lin (f ^ 2 + x_ls * g ^ 2) (2 * f * g)
  have hlin2 := R1_coord_lin z_ls 0
  rw [← hu_sq', hu_sq, hz_lin] at hlin1
  have hfg1 : f ^ 2 + x_ls * g ^ 2 = z_ls := hlin1.1.symm.trans hlin2.1
  have hfg2 : (2 : LaurentSeries A0) * f * g = 0 := hlin1.2.symm.trans hlin2.2
  have h2_ne : (2 : LaurentSeries A0) ≠ 0 := by
    intro h20
    have h2_half : (2 : LaurentSeries A0) * HahnSeries.C (LaurentPolynomial.C (2 : ℂ)⁻¹) = 1 := by
      have h2c : (2 : LaurentSeries A0) = HahnSeries.C (LaurentPolynomial.C (2 : ℂ)) := by
        rw [← map_ofNat (HahnSeries.C.comp LaurentPolynomial.C) 2]
        rfl
      rw [h2c, ← map_mul, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one, map_one]
    rw [h20, zero_mul] at h2_half
    exact zero_ne_one h2_half
  have hfg0 : f = 0 ∨ g = 0 := by
    have := mul_eq_zero.mp hfg2
    rcases this with h2f | hg
    · exact Or.inl ((mul_eq_zero.mp h2f).resolve_left h2_ne)
    · exact Or.inr hg
  rcases hfg0 with hf0 | hg0
  · rw [hf0, zero_pow two_ne_zero, zero_add] at hfg1
    have hx_ne : x_ls ≠ 0 := HahnSeries.single_ne_zero (by
      intro hT
      have := congrArg embedA0 hT
      rw [embedA0_T1, map_zero] at this
      exact HahnSeries.single_ne_zero one_ne_zero this)
    have hz_ne : z_ls ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hg_ne : g ≠ 0 := fun hg => hz_ne (by rw [← hfg1, hg, zero_pow two_ne_zero, mul_zero])
    have ho_eq : (x_ls * g ^ 2).order = z_ls.order := congrArg HahnSeries.order hfg1
    have hg2_ne : g ^ 2 ≠ 0 := pow_ne_zero 2 hg_ne
    have hx_ord : x_ls.order = 1 := by
      unfold x_ls
      exact HahnSeries.order_single (by
        intro hT
        have := congrArg embedA0 hT
        rw [embedA0_T1, map_zero] at this
        exact HahnSeries.single_ne_zero one_ne_zero this)
    rw [HahnSeries.order_mul hx_ne hg2_ne, HahnSeries.order_pow, HahnSeries.order_single one_ne_zero,
      hx_ord, nsmul_eq_mul, Nat.cast_ofNat] at ho_eq
    have hg_ord : g.order = 0 := by omega
    have hg_neg : ∀ i < (0 : ℤ), g.coeff i = 0 := fun i hi =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega : i < g.order)
    have hgsq0 : (g ^ 2).coeff 0 = (g.coeff 0) ^ 2 := by
      rw [sq, sq, HahnSeries.coeff_mul]
      by_cases h0 : g.coeff 0 = 0
      · rw [h0, zero_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        by_cases hi : ij.1 = 0
        · rw [hi, h0, zero_mul]
        · have hj : ij.2 = -ij.1 := by omega
          by_cases hlt : ij.1 < 0
          · rw [hg_neg ij.1 hlt, zero_mul]
          · rw [hg_neg ij.2 (by omega), mul_zero]
      · refine Finset.sum_eq_single (0, 0) (fun ij hij hne => ?_) (fun hnot => ?_)
        · rw [Finset.mem_antidiagonal] at hij
          by_cases hlt : ij.1 < 0
          · rw [hg_neg ij.1 hlt, zero_mul]
          · have hlt2 : ij.2 < 0 := by
              have h1 : ij.1 ≠ 0 := fun h1 => hne (Prod.ext h1 (by omega))
              omega
            rw [hg_neg ij.2 hlt2, mul_zero]
        · exfalso
          apply hnot
          rw [Finset.mem_antidiagonal]
          exact ⟨by simpa using h0, by simpa using h0, add_zero 0⟩
    have hc1 := congrArg (fun s : LaurentSeries A0 => s.coeff 1) hfg1
    rw [x_ls, HahnSeries.coeff_single_mul, sub_self, hgsq0] at hc1
    change (LaurentPolynomial.T 1 : A0) * (g.coeff 0) ^ 2 = (z_ls).coeff 1 at hc1
    rw [HahnSeries.coeff_single, if_pos rfl] at hc1
    exact not_T1_mul_sq_eq_one (g.coeff 0) hc1
  · rw [hg0, zero_pow two_ne_zero, mul_zero, add_zero] at hfg1
    have hz_ne : z_ls ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hf_ne : f ≠ 0 := fun hf => hz_ne (by rw [← hfg1, hf, zero_pow two_ne_zero])
    have ho_eq : (f ^ 2).order = z_ls.order := congrArg HahnSeries.order hfg1
    rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul, Nat.cast_ofNat] at ho_eq
    omega
