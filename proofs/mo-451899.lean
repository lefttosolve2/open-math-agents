import OMAStatements.S_mo_451899
import Mathlib

namespace H451899
open OMA.S_mo_451899 PowerSeries

lemma finite_pts (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] : Finite (ClosedPoint A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite (ZMod p) A
  exact (IsArtinianRing.setOfPred_isMaximal_finite A).to_subtype

noncomputable def Lser (N : ℕ → ℚ) : PowerSeries ℚ := mk fun n => if n = 0 then 0 else N n

lemma rec_iff (N : ℕ → ℚ) (Z : PowerSeries ℚ) :
    (∀ n : ℕ, (n + 1 : ℚ) * coeff (n + 1) Z =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) Z) ↔
    X * d⁄dX ℚ Z = Lser N * Z := by
  have key : ∀ n : ℕ, coeff (n + 1) (Lser N * Z) =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) Z := by
    intro n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (Lser N) * coeff j Z), Finset.sum_range_succ']
    simp [Lser]
  constructor
  · intro h
    ext n
    cases n with
    | zero => simp [Lser, coeff_mul]
    | succ n =>
      rw [key, ← h n, coeff_succ_X_mul, coeff_derivative]
      push_cast; ring
  · intro h n
    have := congrArg (coeff (n + 1)) h
    rw [key, coeff_succ_X_mul, coeff_derivative] at this
    rw [← this]; push_cast; ring

lemma rec_unique (N : ℕ → ℚ) (Z W : PowerSeries ℚ)
    (hZ : ∀ n : ℕ, (n + 1 : ℚ) * coeff (n + 1) Z =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) Z)
    (hW : ∀ n : ℕ, (n + 1 : ℚ) * coeff (n + 1) W =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) W)
    (h0 : coeff 0 Z = coeff 0 W) : Z = W := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have e1 := hZ n
      have e2 := hW n
      have hs : ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) Z =
          ∑ j ∈ Finset.range (n + 1), N (j + 1) * coeff (n - j) W := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih (n - j) (by omega)]
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      have := e1.trans (hs.trans e2.symm)
      exact mul_left_cancel₀ hne this

lemma rec_mul (Z W L1 L2 : PowerSeries ℚ) (h1 : X * d⁄dX ℚ Z = L1 * Z)
    (h2 : X * d⁄dX ℚ W = L2 * W) : X * d⁄dX ℚ (Z * W) = (L1 + L2) * (Z * W) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc X * (Z * d⁄dX ℚ W + W * d⁄dX ℚ Z) = Z * (X * d⁄dX ℚ W) + W * (X * d⁄dX ℚ Z) := by ring
    _ = _ := by rw [h1, h2]; ring

lemma geo_one_sub (d : ℕ) (hd : 0 < d) : geometricSeries d * (1 - X ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [geometricSeries, coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · rw [if_neg hn.ne']
    by_cases hle : d ≤ n
    · have hiff : d ∣ n ↔ d ∣ n - d := by
        constructor
        · intro h; exact Nat.dvd_sub h dvd_rfl
        · intro h
          have := Nat.dvd_add h (dvd_refl d)
          rwa [Nat.sub_add_cancel hle] at this
      rw [if_pos hle]
      by_cases h : d ∣ n
      · rw [if_pos h, if_pos (hiff.mp h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; ring
    · rw [if_neg hle, if_neg (Nat.not_dvd_of_pos_of_lt hn (by omega))]; ring

lemma geo_coeff0 (d : ℕ) : coeff 0 (geometricSeries d) = 1 := by
  simp [geometricSeries]

lemma geo_rec (d : ℕ) (hd : 0 < d) :
    X * d⁄dX ℚ (geometricSeries d) =
      Lser (fun n => if d ∣ n then (d : ℚ) else 0) * geometricSeries d := by
  set G := geometricSeries d
  have h1 := geo_one_sub d hd
  have hD := congrArg (d⁄dX ℚ) h1
  rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, derivative_pow, derivative_X,
    smul_eq_mul, smul_eq_mul] at hD
  -- hD : G * (0 - (d * X^(d-1) * 1)) + (1 - X^d) * dG = 0
  have hL : Lser (fun n => if d ∣ n then (d : ℚ) else 0) = (d : PowerSeries ℚ) * X ^ d * G := by
    ext n
    rw [show (d : PowerSeries ℚ) * X ^ d * G = (d : PowerSeries ℚ) * G * X ^ d by ring,
      coeff_mul_X_pow']
    simp only [Lser, coeff_mk]
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ) d, coeff_C_mul]
    simp only [G, geometricSeries, coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; omega
    · rw [if_neg hn.ne']
      by_cases hle : d ≤ n
      · have hiff : d ∣ n ↔ d ∣ n - d := by
          constructor
          · intro h; exact Nat.dvd_sub h dvd_rfl
          · intro h
            have := Nat.dvd_add h (dvd_refl d)
            rwa [Nat.sub_add_cancel hle] at this
        rw [if_pos hle]
        by_cases h : d ∣ n
        · rw [if_pos h, if_pos (hiff.mp h)]; ring
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; ring
      · rw [if_neg hle, if_neg (Nat.not_dvd_of_pos_of_lt hn (by omega))]
  have hXd : X * X ^ (d - 1) = (X : PowerSeries ℚ) ^ d := by
    rw [← pow_succ']; congr 1; omega
  rw [hL]
  have : X * d⁄dX ℚ G = X * d⁄dX ℚ G * (G * (1 - X ^ d)) := by rw [h1, mul_one]
  rw [this]
  linear_combination (X * G) * hD + (G ^ 2 * (d : PowerSeries ℚ)) * hXd


lemma deg_pos (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] (x : ClosedPoint A) : 0 < pointDegree p x := by
  have := x.2
  unfold pointDegree
  exact Module.finrank_pos

lemma prod_rec {ι : Type*} (S : Finset ι) (deg : ι → ℕ) (hdeg : ∀ i, 0 < deg i) :
    X * d⁄dX ℚ (∏ i ∈ S, geometricSeries (deg i)) =
      Lser (fun n => ∑ i ∈ S, if deg i ∣ n then (deg i : ℚ) else 0) *
        ∏ i ∈ S, geometricSeries (deg i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, derivative_one, mul_zero, mul_one, Finset.sum_empty]
    ext n; simp [Lser]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, rec_mul _ _ _ _ (geo_rec (deg a) (hdeg a)) ih]
    congr 1
    ext n
    simp only [Lser, coeff_mk, map_add, Finset.sum_insert ha]
    split_ifs <;> simp

lemma img (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0)
    (ι : GaloisField p n →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (y : AlgebraicClosure (ZMod p)) :
    y ^ (p ^ n) = y ↔ y ∈ ι.range := by
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn]
  constructor
  · intro hy
    have hspl := Polynomial.IsSplittingField.splits (GaloisField p n)
      (Polynomial.X ^ Fintype.card (GaloisField p n) - Polynomial.X : Polynomial (GaloisField p n))
    rw [Algebra.algebraMap_self, Polynomial.map_id] at hspl
    have hne : (Polynomial.X ^ Fintype.card (GaloisField p n) - Polynomial.X : Polynomial (GaloisField p n)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
    obtain ⟨z, hz⟩ := hspl.mem_range_of_isRoot hne
      (i := (ι : GaloisField p n →+* AlgebraicClosure (ZMod p))) (x := y) (by simp [hcard, hy])
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    rw [← map_pow, ← hcard, FiniteField.pow_card]


lemma card_fixed (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    (n : ℕ) (hn : n ≠ 0) :
    Nat.card {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) // ∀ a : A, f a ^ (p ^ n) = f a} =
      Nat.card (A →ₐ[ZMod p] GaloisField p n) := by
  let ι : GaloisField p n →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let e := AlgEquiv.ofInjective ι ι.injective
  symm
  refine Nat.card_congr
    { toFun := fun g => ⟨ι.comp g, fun a => (img p n hn ι _).mpr ⟨g a, by rfl⟩⟩
      invFun := fun f => e.symm.toAlgHom.comp
        (f.1.codRestrict ι.range (fun a => (img p n hn ι _).mp (f.2 a)))
      left_inv := ?_
      right_inv := ?_ }
  · intro g
    ext a
    show e.symm _ = g a
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rfl
  · intro f
    ext a
    show ι (e.symm _) = f.1 a
    have := e.apply_symm_apply ⟨f.1 a, (img p n hn ι _).mp (f.2 a)⟩
    exact congrArg Subtype.val this

lemma card_quot (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] (n : ℕ) (hn : n ≠ 0) (x : ClosedPoint A) :
    Nat.card {f : A →ₐ[ZMod p] GaloisField p n // RingHom.ker f = x.1} =
      if pointDegree p x ∣ n then pointDegree p x else 0 := by
  have := x.2
  letI := Ideal.Quotient.field x.1
  have e : {f : A →ₐ[ZMod p] GaloisField p n // RingHom.ker f = x.1} ≃
      (A ⧸ x.1 →ₐ[ZMod p] GaloisField p n) :=
    { toFun := fun f => Ideal.Quotient.liftₐ x.1 f.1 (fun a ha => by
          rw [← f.2] at ha; exact RingHom.mem_ker.mp ha)
      invFun := fun g => ⟨g.comp (Ideal.Quotient.mkₐ (ZMod p) x.1), by
          ext a
          rw [RingHom.mem_ker]
          show g (Ideal.Quotient.mk x.1 a) = 0 ↔ a ∈ x.1
          rw [map_eq_zero_iff g g.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]⟩
      left_inv := fun f => by ext a; rfl
      right_inv := fun g => by
        apply Ideal.Quotient.algHom_ext
        ext a
        rfl }
  rw [Nat.card_congr e]
  unfold pointDegree
  split_ifs with h
  · apply FiniteField.natCard_algHom_of_finrank_dvd
    rwa [GaloisField.finrank p hn]
  · have : IsEmpty (A ⧸ x.1 →ₐ[ZMod p] GaloisField p n) := by
      rw [← not_nonempty_iff, FiniteField.nonempty_algHom_iff_finrank_dvd, GaloisField.finrank p hn]
      exact h
    exact Nat.card_of_isEmpty

lemma count (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] (n : ℕ) (hn : 0 < n) :
    rationalPointCount p A n =
      ∑ᶠ x : ClosedPoint A, if pointDegree p x ∣ n then pointDegree p x else 0 := by
  have : Finite (ClosedPoint A) := finite_pts p A
  have := Fintype.ofFinite (ClosedPoint A)
  have : IsArtinianRing A := IsArtinianRing.of_finite (ZMod p) A
  unfold rationalPointCount
  rw [card_fixed p A n hn.ne', finsum_eq_sum_of_fintype]
  let φ : (A →ₐ[ZMod p] GaloisField p n) → ClosedPoint A := fun f =>
    ⟨RingHom.ker f, by
      have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
      exact IsArtinianRing.isMaximal_of_isPrime _⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ)]
  have : ∀ x, Finite {f // φ f = x} := fun x => inferInstance
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [← card_quot p A n hn.ne' x]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun f => by simp [φ, Subtype.ext_iff])

lemma zeta_iff (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] (Z : PowerSeries ℚ) :
    IsZetaSeries p A Z ↔ Z = closedPointProduct p A := by
  have : Finite (ClosedPoint A) := finite_pts p A
  have := Fintype.ofFinite (ClosedPoint A)
  set N : ℕ → ℚ := fun n => ∑ x : ClosedPoint A,
    if pointDegree p x ∣ n then (pointDegree p x : ℚ) else 0 with hN
  have hcnt : ∀ j : ℕ, (rationalPointCount p A (j + 1) : ℚ) = N (j + 1) := by
    intro j
    rw [count p A (j + 1) (Nat.succ_pos j), finsum_eq_sum_of_fintype]
    push_cast
    rfl
  have hP : closedPointProduct p A = ∏ x : ClosedPoint A, geometricSeries (pointDegree p x) := by
    unfold closedPointProduct
    rw [finprod_eq_prod_of_fintype]
  have hPrec := prod_rec (Finset.univ : Finset (ClosedPoint A)) (pointDegree p) (deg_pos p)
  rw [← hP] at hPrec
  have hP0 : PowerSeries.coeff 0 (closedPointProduct p A) = 1 := by
    rw [hP, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    apply Finset.prod_eq_one
    intro x _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact geo_coeff0 _
  have hPr := (rec_iff N _).mpr hPrec
  unfold IsZetaSeries
  simp_rw [hcnt]
  constructor
  · rintro ⟨h0, hr⟩
    exact rec_unique N _ _ hr hPr (h0.trans hP0.symm)
  · rintro rfl
    exact ⟨hP0, hPr⟩

lemma rad_eq (A : Type*) [CommRing A] [IsArtinianRing A] (x0 : ClosedPoint A)
    (huniq : ∀ x : ClosedPoint A, x = x0) : (⊥ : Ideal A).radical = x0.1 := by
  apply le_antisymm
  · exact (x0.2.isPrime.radical_le_iff).mpr bot_le
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro J ⟨-, hJ⟩
    have : J.IsMaximal := IsArtinianRing.isMaximal_of_isPrime J
    rw [show x0 = ⟨J, this⟩ from (huniq ⟨J, this⟩).symm]

lemma single_iff (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] :
    closedPointProduct p A = geometricSeries 1 ↔
        Nonempty ((A ⧸ (⊥ : Ideal A).radical) ≃ₐ[ZMod p] ZMod p) := by
  have : Finite (ClosedPoint A) := finite_pts p A
  have := Fintype.ofFinite (ClosedPoint A)
  have : IsArtinianRing A := IsArtinianRing.of_finite (ZMod p) A
  have hP : closedPointProduct p A = ∏ x : ClosedPoint A, geometricSeries (pointDegree p x) := by
    unfold closedPointProduct
    rw [finprod_eq_prod_of_fintype]
  constructor
  · intro h
    have hPrec := prod_rec (Finset.univ : Finset (ClosedPoint A)) (pointDegree p) (deg_pos p)
    rw [← hP, h] at hPrec
    have hG := geo_rec 1 one_pos
    have hne : geometricSeries 1 ≠ 0 := by
      intro h0
      have := geo_coeff0 1
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have hL := mul_right_cancel₀ hne (hPrec.symm.trans hG)
    have hN : ∀ n, 0 < n → (∑ x : ClosedPoint A,
        if pointDegree p x ∣ n then (pointDegree p x : ℚ) else 0) = 1 := by
      intro n hn
      have := congrArg (coeff n) hL
      simp only [Lser, coeff_mk, if_neg hn.ne', one_dvd, if_true, Nat.cast_one] at this
      exact this
    have hdeg : ∀ x : ClosedPoint A, pointDegree p x = 1 := by
      intro x
      have h1 := hN (pointDegree p x) (deg_pos p x)
      have h2 : (if pointDegree p x ∣ pointDegree p x then (pointDegree p x : ℚ) else 0) ≤
          ∑ y : ClosedPoint A, if pointDegree p y ∣ pointDegree p x then (pointDegree p y : ℚ) else 0 :=
        Finset.single_le_sum (f := fun y : ClosedPoint A =>
          if pointDegree p y ∣ pointDegree p x then (pointDegree p y : ℚ) else 0)
          (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x)
      rw [if_pos dvd_rfl, h1] at h2
      have := deg_pos p x
      have h3 : pointDegree p x ≤ 1 := by exact_mod_cast h2
      omega
    have hcard : Fintype.card (ClosedPoint A) = 1 := by
      have := hN 1 one_pos
      simp only [hdeg, dvd_refl, if_true, Nat.cast_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] at this
      exact_mod_cast this
    obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hcard
    have hrad := rad_eq A x0 hx0
    have := x0.2
    letI := Ideal.Quotient.field x0.1
    have hfr : Module.finrank (ZMod p) (A ⧸ x0.1) = 1 := hdeg x0
    have hbt : (⊥ : Subalgebra (ZMod p) (A ⧸ x0.1)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfr
    exact ⟨(Ideal.quotientEquivAlgOfEq (ZMod p) hrad).trans
      ((Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hbt.symm)).trans
        (Algebra.botEquiv (ZMod p) (A ⧸ x0.1)))⟩
  · rintro ⟨e⟩
    have hfield : IsField (A ⧸ (⊥ : Ideal A).radical) :=
      MulEquiv.isField (Field.toIsField (ZMod p)) e.toMulEquiv
    have hmax : (⊥ : Ideal A).radical.IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
    let x0 : ClosedPoint A := ⟨_, hmax⟩
    have huniq : ∀ x : ClosedPoint A, x = x0 := by
      intro x
      apply Subtype.ext
      exact (hmax.eq_of_le x.2.ne_top (x.2.isPrime.radical_le_iff.mpr bot_le)).symm
    have hd : pointDegree p x0 = 1 := by
      unfold pointDegree
      exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
    rw [hP, Finset.prod_eq_single x0 (fun b _ hb => absurd (huniq b) hb) (by simp), hd]

end H451899

open H451899 in
theorem OMA.solution : type_of% @OMA.S_mo_451899.main := by
  refine ⟨fun p _ A _ _ _ => ⟨finite_pts p A, count p A, zeta_iff p A, single_iff p A⟩,
    fun s hs => riemannZeta_eulerProduct_hasProd hs⟩
