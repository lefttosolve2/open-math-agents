import OMAStatements.S_mo_50747
import Mathlib

-- Problem: mo-50747
-- Upstream: https://mathoverflow.net/questions/50747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_50747

open Polynomial OMA.S_mo_50747
open scoped LaurentPolynomial PowerSeries

noncomputable section

variable {R : Type*} [CommRing R]

lemma chart_X (w : Rˣ) (n : ℕ) : chart w n X = C (w : R) * X ^ n :=
  aeval_X _

lemma chart_C (w : Rˣ) (n : ℕ) (r : R) : chart w n (C r) = C r := by
  simp [chart, aeval_C]

lemma chart_comp (w z : Rˣ) (m n : ℕ) :
    (chart w m).comp (chart z n) = chart (z * w ^ n) (m * n) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, chart_X, map_mul, map_pow, chart_C,
    Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow, pow_mul]
  ac_rfl

def laurentUnit (m : ℤ) : R[T;T⁻¹]ˣ :=
  ⟨LaurentPolynomial.T m, LaurentPolynomial.T (-m),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

lemma glues_chart (w : Rˣ) (n : ℕ) : Glues (chart w n) (chart w⁻¹ n) := by
  let v : R[T;T⁻¹]ˣ := Units.map LaurentPolynomial.C.toMonoidHom w * laurentUnit (n : ℤ)
  let g := LaurentPolynomial.eval₂ LaurentPolynomial.C v
  have hC (r : R) : (atInfinity (R := R)) (C r) = LaurentPolynomial.C r := by
    simp [atInfinity]
  have hX : (atInfinity (R := R)) X = LaurentPolynomial.T (-1) := by
    simp [atInfinity]
  have hv : (v : R[T;T⁻¹]) = LaurentPolynomial.C (w : R) * LaurentPolynomial.T (n : ℤ) := rfl
  have hv' : (↑v⁻¹ : R[T;T⁻¹]) =
      LaurentPolynomial.C (↑w⁻¹ : R) * LaurentPolynomial.T (-(n : ℤ)) := by
    change LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.C (↑w⁻¹ : R) = _
    exact mul_comm _ _
  refine ⟨g, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro r
      simp [g, chart_C]
    · simp [g, chart_X, hv]
  · apply Polynomial.ringHom_ext
    · intro r
      change g (atInfinity (C r)) = atInfinity (chart w⁻¹ n (C r))
      rw [chart_C, hC]
      exact LaurentPolynomial.eval₂_C _ _ _
    · change g (atInfinity X) = atInfinity (chart w⁻¹ n X)
      rw [hX, chart_X, map_mul, hC, map_pow, hX]
      change LaurentPolynomial.eval₂ LaurentPolynomial.C v (LaurentPolynomial.T (-(1 : ℤ))) = _
      rw [LaurentPolynomial.eval₂_T, zpow_neg, zpow_one, hv', LaurentPolynomial.T_pow]
      simp

def scale (s : Rˣ) : R[X] ≃ₐ[R] R[X] := AlgEquiv.ofAlgHom
  (chart s 1) (chart s⁻¹ 1)
  (by rw [chart_comp]; simp; exact Polynomial.algHom_ext (by simp [chart_X]))
  (by rw [chart_comp]; simp; exact Polynomial.algHom_ext (by simp [chart_X]))

lemma scale_hom (s : Rˣ) : (scale s).toAlgHom = chart s 1 := rfl

lemma scale_X (s : Rˣ) : scale s X = C (s : R) * X := by
  change chart s 1 X = _
  simp [chart_X]

lemma cover_of_square (w z s : Rˣ) (h : z * s ^ 2 = w) : CoverIso w z := by
  refine ⟨scale s, scale s⁻¹, glues_chart s 1, ?_, ?_⟩
  · rw [scale_hom, chart_comp, one_mul, h]
  · have hi : z⁻¹ * (s⁻¹) ^ 2 = w⁻¹ := by
      simpa only [mul_inv_rev, inv_pow, mul_comm] using congrArg Inv.inv h
    rw [scale_hom, chart_comp, one_mul, hi]

lemma chart_eq_square (e : R[X] ≃ₐ[R] R[X]) (w z : Rˣ)
    (h : e.toAlgHom.comp (chart z 2) = chart w 2) :
    C (z : R) * (e X) ^ 2 = C (w : R) * X ^ 2 := by
  have he := DFunLike.congr_fun h (X : R[X])
  have hz : e (C (z : R)) = C (z : R) := e.commutes (z : R)
  simpa only [AlgHom.comp_apply, chart_X, map_mul, map_pow, AlgEquiv.coe_toAlgHom,
    hz] using he

lemma cover_iff_square [IsDomain R] (w z : Rˣ) :
    CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w := by
  refine ⟨?_, fun ⟨s, hs⟩ => cover_of_square w z s hs⟩
  rintro ⟨e, _, _, h, _⟩
  have he := chart_eq_square e w z h
  have hw : C (w : R) ≠ 0 := C_ne_zero.mpr w.ne_zero
  have hz : C (z : R) ≠ 0 := C_ne_zero.mpr z.ne_zero
  have hy : e X ≠ 0 := by
    intro H
    exact X_ne_zero (e.injective (H.trans e.map_zero.symm))
  have hd := congrArg natDegree he
  rw [natDegree_mul hz (pow_ne_zero _ hy), natDegree_mul hw (pow_ne_zero _ X_ne_zero),
    natDegree_C, natDegree_C, zero_add, zero_add, natDegree_pow, natDegree_pow, natDegree_X] at hd
  have hd' : (e X).natDegree = 1 := by omega
  have hc : (e X).coeff 0 = 0 := by
    have H := congrArg (constantCoeff (R := R)) he
    rw [map_mul, map_pow, map_mul, map_pow] at H
    simp only [constantCoeff_apply, coeff_C_zero, coeff_X_zero, pow_two, mul_zero] at H
    have H' := (mul_eq_zero.mp H).resolve_left z.ne_zero
    exact (mul_eq_zero.mp H').elim id id
  have hy' : e X = C ((e X).coeff 1) * X := by
    ext i
    rcases i with _ | _ | i
    · simp [hc]
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hs : (z : R) * ((e X).coeff 1) ^ 2 = (w : R) := by
    rw [hy', mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at he
    exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) he)
  have hu : IsUnit ((e X).coeff 1) := by
    have H : IsUnit ((z : R) * ((e X).coeff 1) ^ 2) := hs.symm ▸ w.isUnit
    have H' : IsUnit (((e X).coeff 1) ^ 2) := isUnit_of_mul_isUnit_right H
    rw [pow_two] at H'
    exact isUnit_of_mul_isUnit_right H'
  obtain ⟨s, hval⟩ := hu
  exact ⟨s, Units.ext (by simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hval] using hs)⟩

lemma glues_unique_right {f g h : R[X] →ₐ[R] R[X]} (hg : Glues f g) (hh : Glues f h) : g = h := by
  obtain ⟨G, hG, hG'⟩ := hg
  obtain ⟨H, hH, hH'⟩ := hh
  have he : G = H := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : R[X]))
    exact hG.trans hH.symm
  apply DFunLike.ext
  intro p
  have hp := DFunLike.congr_fun (hG'.symm.trans (he ▸ hH')) p
  change atInfinity (g p) = atInfinity (h p) at hp
  exact toLaurent_injective (LaurentPolynomial.invert.injective hp)

lemma deck_scale (s w : Rˣ) (hs : s ^ 2 = 1) : Deck w (scale s) (scale s⁻¹) := by
  refine ⟨glues_chart s 1, ?_, ?_⟩
  · rw [scale_hom, chart_comp, one_mul, hs, mul_one]
  · have hi : s⁻¹ ^ 2 = 1 := by rw [inv_pow, hs, inv_one]
    rw [scale_hom, chart_comp, one_mul, hi, mul_one]

lemma deck_iff_sign [IsDomain R] (w : Rˣ) (e₀ eInf : R[X] ≃ₐ[R] R[X]) :
    Deck w e₀ eInf ↔
      (e₀ X = X ∧ eInf X = X) ∨ (e₀ X = -X ∧ eInf X = -X) := by
  have hp : Deck w (scale 1) (scale (1 : Rˣ)⁻¹) := deck_scale 1 w (one_pow _)
  have hn : Deck w (scale (-1)) (scale (-1 : Rˣ)⁻¹) := deck_scale (-1) w (by simp)
  have hpx : scale (1 : Rˣ) X = X := by simp [scale_X]
  have hnx : scale (-1 : Rˣ) X = -X := by simp [scale_X]
  have hi (e f : R[X] ≃ₐ[R] R[X]) (h : e X = f X) : e = f := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact Polynomial.algHom_ext h
  have hright (s : Rˣ) (hs : s ^ 2 = 1) (he : e₀ X = scale s X)
      (h : Deck w e₀ eInf) : eInf X = scale s⁻¹ X := by
    have hf := (deck_scale s w hs).1
    have h₀ := hi e₀ (scale s) he
    rw [h₀] at h
    exact DFunLike.congr_fun (glues_unique_right h.1 hf) X
  constructor
  · intro h
    have he := chart_eq_square e₀ w w h.2.1
    have hsq : (e₀ X) ^ 2 = X ^ 2 := mul_left_cancel₀ (C_ne_zero.mpr w.ne_zero) he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hP | hN
    · left
      refine ⟨hP, ?_⟩
      simpa only [inv_one, hpx] using hright 1 (one_pow _) (hP.trans hpx.symm) h
    · right
      refine ⟨hN, ?_⟩
      simpa only [inv_neg, inv_one, hnx] using hright (-1) (by simp) (hN.trans hnx.symm) h
  · rintro (⟨h₀, hInf⟩ | ⟨h₀, hInf⟩)
    · rw [hi e₀ _ (h₀.trans hpx.symm), hi eInf _ (hInf.trans hpx.symm)]
      simpa only [inv_one] using hp
    · rw [hi e₀ _ (h₀.trans hnx.symm), hi eInf _ (hInf.trans hnx.symm)]
      simpa only [inv_neg, inv_one] using hn

lemma quadratic_eval {S A : Type*} [CommRing S] [CommRing A] (φ : S →+* A)
    (a b : S) (x : A) (hx : x * x = φ a + φ b * x) :
    ∃ f : QuadraticAlgebra S a b →+* A,
      (∀ p, f (algebraMap S (QuadraticAlgebra S a b) p) = φ p) ∧
      f QuadraticAlgebra.omega = x := by
  let : Algebra S A := φ.toAlgebra
  let f : QuadraticAlgebra S a b →ₐ[S] A := QuadraticAlgebra.lift ⟨x, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact hx⟩
  exact ⟨f.toRingHom, f.commutes, by simp [f]⟩

lemma presents (w : Rˣ) : PresentsChart w := by
  let q : QuadraticChart w := QuadraticAlgebra.omega
  let a := algebraMap R[X] (QuadraticChart w)
  have hcancel : (C (↑w⁻¹ : R) : R[X]) * C (w : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  obtain ⟨f, hf, hfq⟩ : ∃ f : QuadraticChart w →+* R[X],
      (∀ p, f (a p) = chart w 2 p) ∧ f q = X := by
    apply quadratic_eval (chart w 2).toRingHom
    change X * X = chart w 2 (C (↑w⁻¹ : R) * X) + chart w 2 0 * X
    rw [map_zero, zero_mul, add_zero, map_mul, chart_C, chart_X, ← mul_assoc, hcancel, one_mul, pow_two]
  let g : R[X] →+* QuadraticChart w := Polynomial.eval₂RingHom (a.comp C) q
  have hg (r : R) : g (C r) = a (C r) := by simp [g]
  have hgx : g X = q := by simp [g]
  have hq : q ^ 2 = a (C (↑w⁻¹ : R) * X) := by
    simp only [pow_two, q, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero,
      zero_mul, add_zero, a]
  have hga : g.comp (chart w 2).toRingHom = a := by
    apply Polynomial.ringHom_ext
    · intro r
      change g (chart w 2 (C r)) = _
      rw [chart_C, hg]
    · change g (chart w 2 X) = a X
      rw [chart_X, map_mul, map_pow, hg, hgx, hq, ← map_mul, ← mul_assoc]
      have hc : (C (w : R) : R[X]) * C (↑w⁻¹ : R) = 1 := by rw [mul_comm, hcancel]
      rw [hc, one_mul]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      change f (g (C r)) = C r
      rw [hg, hf, chart_C]
    · change f (g X) = X
      rw [hgx, hfq]
  have hgf (z : QuadraticChart w) : g (f z) = z := by
    rcases z with ⟨x, y⟩
    have hp (p : R[X]) : g (f (a p)) = a p := (congrArg g (hf p)).trans (DFunLike.congr_fun hga p)
    have he := QuadraticAlgebra.mk_eq_add_smul_omega (a := C (↑w⁻¹ : R) * X) (b := 0) x y
    change (⟨x, y⟩ : QuadraticChart w) = a x + y • q at he
    rw [he, Algebra.smul_def, map_add, map_mul, map_add, map_mul, hp, hp, hfq, hgx]
  let e := RingEquiv.ofRingHom f g hfg (RingHom.ext hgf)
  exact ⟨e, RingHom.ext hf, hfq⟩

lemma quadratic_basis_zero {S : Type*} [CommRing S] (a b : S) :
    QuadraticAlgebra.basis a b 0 = 1 := by
  apply (QuadraticAlgebra.basis a b).repr.injective
  ext i : 1
  fin_cases i <;> simp [Module.Basis.repr_self, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma quadratic_basis_one {S : Type*} [CommRing S] (a b : S) :
    QuadraticAlgebra.basis a b 1 = QuadraticAlgebra.omega := by
  apply (QuadraticAlgebra.basis a b).repr.injective
  ext i : 1
  fin_cases i <;> simp [Module.Basis.repr_self]

lemma quadratic_trace {S : Type*} [CommRing S] (a b : S) (z : QuadraticAlgebra S a b) :
    Algebra.trace S _ z = QuadraticAlgebra.trace z := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, quadratic_basis_zero,
    quadratic_basis_one, QuadraticAlgebra.trace_def, QuadraticAlgebra.im_mul]
  ring

lemma discr_value (w : Rˣ) : chartDiscriminant w = C ((2 : R) ^ 2 * ↑w⁻¹) * X := by
  rw [chartDiscriminant, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, chartBasis, quadratic_basis_zero,
    quadratic_basis_one, one_mul, mul_one, quadratic_trace, QuadraticAlgebra.trace_one,
    QuadraticAlgebra.trace_omega, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero,
    zero_mul, add_zero, QuadraticAlgebra.trace_algebraMap, sub_zero]
  rw [map_mul, map_pow, map_ofNat]
  ring

lemma discr_span (w : Rˣ) (h : IsUnit (2 : R)) :
    Ideal.span {chartDiscriminant w} = Ideal.span {(X : R[X])} := by
  rw [discr_value]
  exact Ideal.span_singleton_mul_left_unit (((h.pow 2).mul w⁻¹.isUnit).map C) X

lemma prime_chart (w : Rˣ) (p : Ideal R[X]) (hp : p.IsPrime) :
    chart w 2 X ∈ p ↔ X ∈ p := by
  rw [chart_X, pow_two]
  have hu : IsUnit (C (w : R)) := w.isUnit.map C
  constructor
  · intro h
    rcases hp.mem_or_mem h with h | h
    · exact (hp.ne_top (p.eq_top_of_isUnit_mem h hu)).elim
    · exact (hp.mem_or_mem h).elim id id
  · intro h
    exact p.mul_mem_left _ (p.mul_mem_left _ h)

lemma completion_chart {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    (mapRingHom (completionMap k)).comp
        (chart (Units.map (C (R := k)).toMonoidHom v) n).toRingHom =
      (chart (constUnit v) n).toRingHom.comp (mapRingHom (completionMap k)) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [chart_C]
  · have hv : completionMap k (C (v : k)) = PowerSeries.C (v : k) := by
      simp [completionMap, aeval_C]
    simp [chart_X, constUnit, hv]

def rootCoeffs {k : Type*} [Field k] (f : PowerSeries k) (b : k) : ℕ → k
  | 0 => b
  | n + 1 => (PowerSeries.coeff (n + 1) f -
      ∑ i : Fin n, rootCoeffs f b (i.val + 1) * rootCoeffs f b (n - i.val)) / (2 * b)
termination_by n => n
decreasing_by all_goals have := i.isLt; omega

lemma square_root {k : Type*} [Field k] (h₂ : (2 : k) ≠ 0)
    (f : PowerSeries k) (b : kˣ) (hb : (b : k) ^ 2 = PowerSeries.constantCoeff f) :
    ∃ s : (PowerSeries k)ˣ, (s : PowerSeries k) ^ 2 = f := by
  let c := rootCoeffs f (b : k)
  let q := PowerSeries.mk c
  have h₀ : c 0 = (b : k) := rootCoeffs.eq_1 ..
  have hq : q ^ 2 = f := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, q,
        PowerSeries.constantCoeff_mk, h₀, hb]
    | succ n =>
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [q, PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, h₀]
      rw [← Fin.sum_univ_eq_sum_range (fun i => c (i + 1) * c (n - i))]
      have hn : c (n + 1) = (PowerSeries.coeff (n + 1) f -
          ∑ i : Fin n, c (i.val + 1) * c (n - i.val)) / (2 * (b : k)) := rootCoeffs.eq_2 ..
      have H := (eq_div_iff (mul_ne_zero h₂ b.ne_zero)).mp hn
      linear_combination H
  have hu : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [PowerSeries.constantCoeff_mk, h₀]
    exact b.isUnit)
  obtain ⟨s, hs⟩ := hu
  exact ⟨s, hs.symm ▸ hq⟩

lemma const_residue {k : Type*} [Field k] (v : kˣ) :
    Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom (constUnit v) = v := by
  apply Units.ext
  exact PowerSeries.constantCoeff_C (v : k)

lemma descent {k : Type*} [Field k] (h₂ : (2 : k) ≠ 0) (u : (PowerSeries k)ˣ) (v : kˣ) :
    CoverIso u (constUnit v) ↔
      ∃ b : kˣ, v * b ^ 2 = Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u := by
  rw [cover_iff_square]
  let res := Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨res s, ?_⟩
    change v * res s ^ 2 = res u
    have H := congrArg res hs
    rw [map_mul, map_pow, show res (constUnit v) = v from const_residue v] at H
    exact H
  · rintro ⟨b, hb⟩
    let t := (constUnit v)⁻¹ * u
    have ht : res t = b ^ 2 := by
      change res ((constUnit v)⁻¹ * u) = b ^ 2
      rw [map_mul, map_inv, show res (constUnit v) = v from const_residue v,
        ← hb, ← mul_assoc, inv_mul_cancel, one_mul]
    have hb' : (b : k) ^ 2 = PowerSeries.constantCoeff (t : PowerSeries k) :=
      congrArg (fun x : kˣ => (x : k)) ht.symm
    obtain ⟨s, hs⟩ := square_root h₂ (t : PowerSeries k) b hb'
    have hs' : s ^ 2 = t := Units.ext hs
    exact ⟨s, by rw [hs', mul_inv_cancel_left]⟩

end
end OMA.Aux_mo_50747

open OMA.Aux_mo_50747 in
theorem OMA.solution : type_of% @OMA.S_mo_50747.main := by
  intro k _ h₂ u
  refine ⟨fun R _ w => ⟨glues_chart w 2, presents w, prime_chart w, discr_span w⟩,
    completion_chart, fun R _ _ => cover_iff_square, fun R _ _ _ => deck_iff_sign,
    ?_, descent h₂ u, ?_⟩
  · intro R _ _ _ w
    refine ⟨scale (-1), scale (-1 : Rˣ)⁻¹, deck_scale (-1) w (by simp), ?_, ?_⟩
    · simp [scale_X]
    · simp [scale_X]
  · exact (descent h₂ u _).2 ⟨1, by simp⟩
