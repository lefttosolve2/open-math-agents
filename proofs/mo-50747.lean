import OMAStatements.S_mo_50747
import Mathlib

-- Credit: @pankajarm

open Polynomial OMA.S_mo_50747
open scoped LaurentPolynomial PowerSeries

namespace OMA.X172w5c

noncomputable section

variable {R : Type*} [CommRing R]

def lmon (c : Rˣ) (m : ℤ) : Multiplicative ℤ →* R[T;T⁻¹] where
  toFun n := LaurentPolynomial.C ((c ^ (Multiplicative.toAdd n) : Rˣ) : R) *
    LaurentPolynomial.T (m * Multiplicative.toAdd n)
  map_one' := by simp [LaurentPolynomial.T_zero]
  map_mul' := by
    intro x y
    simp only [toAdd_mul, zpow_add, Units.val_mul, map_mul, mul_add, LaurentPolynomial.T_add]
    ring

def lhom (c : Rˣ) (m : ℤ) : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  AddMonoidAlgebra.lift _ _ _ (lmon c m)

lemma lhom_T (c : Rˣ) (m n : ℤ) :
    lhom c m (LaurentPolynomial.T n) = LaurentPolynomial.C ((c ^ n : Rˣ) : R) *
      LaurentPolynomial.T (m * n) := by
  unfold lhom LaurentPolynomial.T
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma lhom_C (c : Rˣ) (m : ℤ) (a : R) :
    lhom c m (LaurentPolynomial.C a) = LaurentPolynomial.C a := by
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]

lemma algC (f : R[X] →ₐ[R] R[X]) (a : R) : f (C a) = C a := by
  simpa using f.commutes a

lemma atInf_X : atInfinity (R := R) X = LaurentPolynomial.T (-1) := by
  simp [atInfinity, Polynomial.toLaurent_X]

lemma atInf_C (a : R) : atInfinity (R := R) (C a) = LaurentPolynomial.C a := by
  simp [atInfinity]

lemma glue_of (c : Rˣ) (f₀ fInf : R[X] →ₐ[R] R[X]) (h0 : f₀ X = C (c : R) * X)
    (hI : fInf X = C ((c⁻¹ : Rˣ) : R) * X) : Glues f₀ fInf := by
  refine ⟨(lhom c 1).toRingHom, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.toLaurent_C, algC]
      rw [lhom_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.toLaurent_X, h0, lhom_T]
      simp
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, atInf_C]
      rw [lhom_C, algC, atInf_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, atInf_X, hI, lhom_T, map_mul, atInf_C]
      simp

def scal (c : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  algEquivOfCompEqX (C (c : R) * X) (C ((c⁻¹ : Rˣ) : R) * X)
    (by simp [← C_mul, ← mul_assoc]) (by simp [← C_mul, ← mul_assoc])

lemma scal_X (c : Rˣ) : scal c X = C (c : R) * X := by
  simp [scal]

lemma chart_X (u : Rˣ) (n : ℕ) : chart u n X = C (u : R) * X ^ n := by
  simp [chart]

lemma comp_chart_of (f : R[X] →ₐ[R] R[X]) (c v w : Rˣ) (hf : f X = C (c : R) * X)
    (h : v * c ^ 2 = w) : f.comp (chart v 2) = chart w 2 := by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, chart_X, chart_X, map_mul, map_pow, hf, algC, ← h]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, C_mul, C_pow]
  ring

lemma sq_form [IsDomain R] (z w : Rˣ) (f : R[X]) (h : C (z : R) * f ^ 2 = C (w : R) * X ^ 2) :
    ∃ a : R, f = C a * X ∧ (z : R) * a ^ 2 = w := by
  have h0 : f.coeff 0 = 0 := by
    have := congrArg (fun p => p.coeff 0) h
    simp only [coeff_C_mul, coeff_C_mul_X_pow] at this
    simp only [sq, Polynomial.mul_coeff_zero] at this
    simpa [z.ne_zero] using this
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.2 h0
  have h2 : C (z : R) * g ^ 2 = C (w : R) := by
    have hX : (X : R[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_right_cancel₀ hX
    rw [← h]; ring
  have hdeg : g.natDegree = 0 := by
    have := congrArg natDegree h2
    rw [natDegree_C_mul (Units.ne_zero z), natDegree_pow, natDegree_C] at this
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at h2 ⊢
  refine ⟨g.coeff 0, by ring, ?_⟩
  rw [← C_pow, ← C_mul] at h2
  exact C_injective h2

lemma algX_eq (e : R[X] ≃ₐ[R] R[X]) (v w : Rˣ) (h : e.toAlgHom.comp (chart v 2) = chart w 2) :
    C (v : R) * (e X) ^ 2 = C (w : R) * X ^ 2 := by
  have := congrArg (fun φ => φ X) h
  simp only [AlgHom.comp_apply, chart_X] at this
  rw [← this, map_mul, map_pow]
  rw [algC]
  rfl

lemma coverIso_iff [IsDomain R] (w z : Rˣ) : CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w := by
  constructor
  · rintro ⟨e₀, -, -, h0, -⟩
    obtain ⟨a, -, ha⟩ := sq_form z w _ (algX_eq e₀ z w h0)
    have hu : IsUnit (a ^ 2) := by
      have : IsUnit ((z : R) * a ^ 2) := by rw [ha]; exact w.isUnit
      exact isUnit_of_mul_isUnit_right this
    have hu' : IsUnit a := (isUnit_pow_iff (by norm_num)).1 hu
    refine ⟨hu'.unit, Units.ext ?_⟩
    simp [ha]
  · rintro ⟨s, hs⟩
    refine ⟨scal s, scal s⁻¹, glue_of s _ _ (scal_X s) (scal_X s⁻¹), ?_, ?_⟩
    · exact comp_chart_of _ s z w (scal_X s) hs
    · exact comp_chart_of _ s⁻¹ z⁻¹ w⁻¹ (scal_X s⁻¹) (by rw [← hs, mul_inv, inv_pow])

lemma deck_iff [IsDomain R] (w : Rˣ) (e₀ eInf : R[X] ≃ₐ[R] R[X]) :
    Deck w e₀ eInf ↔ (e₀ X = X ∧ eInf X = X) ∨ (e₀ X = -X ∧ eInf X = -X) := by
  constructor
  · rintro ⟨⟨g, hg1, hg2⟩, h0, hI⟩
    obtain ⟨a, ha0, ha⟩ := sq_form w w _ (algX_eq e₀ w w h0)
    obtain ⟨b, hb0, hb⟩ := sq_form w⁻¹ w⁻¹ _ (algX_eq eInf w⁻¹ w⁻¹ hI)
    have ha1 : a * a = 1 := by
      apply mul_left_cancel₀ w.ne_zero; linear_combination ha
    have hb1 : b * b = 1 := by
      apply mul_left_cancel₀ (w⁻¹).ne_zero; linear_combination hb
    have e1 := congrArg (fun φ => φ X) hg1
    have e2 := congrArg (fun φ => φ X) hg2
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Polynomial.toLaurent_X] at e1 e2
    rw [atInf_X] at e2
    have e1' : g (LaurentPolynomial.T 1) = LaurentPolynomial.C a * LaurentPolynomial.T 1 := by
      rw [e1]
      change toLaurent (e₀ X) = _
      rw [ha0, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
    have e2' : g (LaurentPolynomial.T (-1)) = LaurentPolynomial.C b * LaurentPolynomial.T (-1) := by
      rw [e2]
      change atInfinity (eInf X) = _
      rw [hb0, map_mul, atInf_C, atInf_X]
    have hprod : LaurentPolynomial.C (a * b) = (1 : R[T;T⁻¹]) := by
      have := congrArg g (show (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : R[T;T⁻¹]) = 1 by
        rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero])
      rw [map_mul, e1', e2', map_one] at this
      rw [← this, map_mul]
      calc LaurentPolynomial.C a * LaurentPolynomial.C b
          = LaurentPolynomial.C a * LaurentPolynomial.C b * LaurentPolynomial.T (1 + -1) := by
            simp [LaurentPolynomial.T_zero]
        _ = _ := by rw [LaurentPolynomial.T_add]; ring
    have hab : a * b = 1 := by
      have := congrArg (fun p => p.coeff 0) (hprod.trans (map_one LaurentPolynomial.C).symm)
      simp only [LaurentPolynomial.C_apply] at this
      simpa using this
    have hba : b = a := by linear_combination (-b) * ha1 + a * hab
    subst hba
    rcases mul_self_eq_one_iff.1 ha1 with h | h
    · left; simp [ha0, hb0, h]
    · right; simp [ha0, hb0, h]
  · rintro (⟨h0, hI⟩ | ⟨h0, hI⟩)
    · exact ⟨glue_of 1 _ _ (by simpa using h0) (by simpa using hI),
        comp_chart_of _ 1 w w (by simpa using h0) (by simp),
        comp_chart_of _ 1 w⁻¹ w⁻¹ (by simpa using hI) (by simp)⟩
    · exact ⟨glue_of (-1) _ _ (by simpa using h0) (by simpa using hI),
        comp_chart_of _ (-1) w w (by simpa using h0) (by simp),
        comp_chart_of _ (-1) w⁻¹ w⁻¹ (by simpa using hI) (by simp)⟩

lemma deck_ex [IsDomain R] (w : Rˣ) :
    ∃ e₀ eInf : R[X] ≃ₐ[R] R[X], Deck w e₀ eInf ∧ e₀ X = -X ∧ eInf X = -X := by
  have h : scal (-1 : Rˣ) X = -X := by simp [scal_X]
  exact ⟨scal (-1), scal (-1), (deck_iff w _ _).2 (Or.inr ⟨h, h⟩), h, h⟩

lemma glue_chart (w : Rˣ) : Glues (chart w 2) (chart w⁻¹ 2) := by
  refine ⟨(lhom w 2).toRingHom, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.toLaurent_C, algC]
      rw [lhom_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, Polynomial.toLaurent_X, chart_X, lhom_T]
      simp [Polynomial.toLaurent_X, ← LaurentPolynomial.T_pow]
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, atInf_C]
      rw [lhom_C, algC, atInf_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, atInf_X, chart_X, lhom_T, map_mul, map_pow, atInf_C]
      rw [LaurentPolynomial.T_pow]
      norm_num

lemma prime_part (w : Rˣ) : ∀ p : Ideal R[X], p.IsPrime → (chart w 2 X ∈ p ↔ X ∈ p) := by
  intro p hp
  rw [chart_X, hp.mul_mem_iff_mem_or_mem, hp.pow_mem_iff_mem 2 (by norm_num)]
  have : C (w : R) ∉ p := fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    (Polynomial.isUnit_C.2 w.isUnit))
  simp [this]

lemma compl_part (k : Type*) [Field k] (v : kˣ) (n : ℕ) :
    (mapRingHom (completionMap k)).comp
        (chart (Units.map (C (R := k)).toMonoidHom v) n).toRingHom =
      (chart (constUnit v) n).toRingHom.comp (mapRingHom (completionMap k)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, algC, coe_mapRingHom, map_C]
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, chart_X, coe_mapRingHom, map_X, Polynomial.map_mul, map_C,
      Polynomial.map_pow]
    simp [constUnit, completionMap]

lemma trace_QA (a b : R) (z : QuadraticAlgebra R a b) :
    Algebra.trace R (QuadraticAlgebra R a b) z = 2 * z.re + b * z.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b), Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
  simp [QuadraticAlgebra.basis]
  ring

lemma discr_part (w : Rˣ) (h2 : IsUnit (2 : R)) :
    Ideal.span {chartDiscriminant w} = Ideal.span {(X : R[X])} := by
  have hd : chartDiscriminant w = C (4 * ((w⁻¹ : Rˣ) : R)) * X := by
    unfold chartDiscriminant chartBasis
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_QA, QuadraticAlgebra.basis]
    try simp only [map_mul, map_ofNat]
    ring
  rw [hd]
  apply Ideal.span_singleton_mul_left_unit
  apply Polynomial.isUnit_C.2
  have : IsUnit (4 : R) := by
    have := h2.mul h2; norm_num at this; exact this
  exact this.mul (w⁻¹).isUnit

def Sc (c : R) : R[X] →ₐ[R] R[X] := aeval (C c * X)

lemma Sc_X (c : R) : Sc c X = C c * X := by simp [Sc]

lemma Sc_Sc (c d : R) (h : c * d = 1) (p : R[X]) : Sc c (Sc d p) = p := by
  have : (Sc c).comp (Sc d) = AlgHom.id R R[X] := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Sc_X, map_mul, Sc_X, algC, AlgHom.id_apply, ← mul_assoc, ← C_mul,
      mul_comm d, h, C_1, one_mul]
  exact congrArg (fun φ => φ p) this

lemma chart_eq (w : Rˣ) (p : R[X]) : chart w 2 p = expand R 2 (Sc (w : R) p) := by
  have : (chart w 2 : R[X] →ₐ[R] R[X]) = (expand R 2).comp (Sc (w : R)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Sc_X, chart_X, map_mul, expand_C, expand_X]
  exact congrArg (fun φ => φ p) this

lemma decomp (f : R[X]) :
    expand R 2 (contract 2 f) + expand R 2 (contract 2 (divX f)) * X = f := by
  ext n
  rcases n with _ | n
  · simp [coeff_expand two_pos, coeff_contract]
  · rw [coeff_add, coeff_mul_X, coeff_expand two_pos, coeff_expand two_pos]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [if_neg (by omega), if_pos (by omega), coeff_contract two_ne_zero, coeff_divX]
      simp only [zero_add]
      congr 1; omega
    · rw [if_pos (by omega), if_neg (by omega), coeff_contract two_ne_zero]
      simp only [add_zero]
      congr 1; omega

lemma proj1 (A B : R[X]) : contract 2 (expand R 2 A + expand R 2 B * X) = A := by
  ext n
  rw [coeff_contract two_ne_zero, coeff_add, coeff_expand_mul two_pos]
  rcases n with _ | n
  · simp
  · rw [show (n + 1) * 2 = (2 * n + 1) + 1 by ring, coeff_mul_X, coeff_expand two_pos,
      if_neg (by omega), add_zero]

lemma proj2 (A B : R[X]) : contract 2 (divX (expand R 2 A + expand R 2 B * X)) = B := by
  ext n
  rw [coeff_contract two_ne_zero, coeff_divX, coeff_add, coeff_mul_X, coeff_expand two_pos,
    if_neg (by omega), zero_add, coeff_expand_mul two_pos]

lemma chart_a (w : Rˣ) : chart w 2 (C ((w⁻¹ : Rˣ) : R) * X) = X ^ 2 := by
  rw [map_mul, algC, chart_X, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]

def Fhom (w : Rˣ) : QuadraticChart w →+* R[X] where
  toFun z := chart w 2 z.re + chart w 2 z.im * X
  map_one' := by
    change chart w 2 (1 : R[X]) + chart w 2 0 * X = 1
    simp
  map_mul' := by
    intro z z'
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, 
      zero_mul, add_zero]
    have h := chart_a w
    rw [map_mul] at h
    rw [h]
    ring
  map_zero' := by
    change chart w 2 (0 : R[X]) + chart w 2 0 * X = 0
    simp
  map_add' := by
    intro z z'
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring

lemma presents (w : Rˣ) : PresentsChart w := by
  have hF : ∀ z, Fhom w z = expand R 2 (Sc (w : R) z.re) + expand R 2 (Sc (w : R) z.im) * X := by
    intro z; show chart w 2 z.re + chart w 2 z.im * X = _; rw [chart_eq, chart_eq]
  have hinj : Function.Injective (Fhom w) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hF] at hz
    have h1 := proj1 (Sc (w : R) z.re) (Sc (w : R) z.im)
    have h2 := proj2 (Sc (w : R) z.re) (Sc (w : R) z.im)
    have hc0 : contract 2 (0 : R[X]) = 0 := by ext n; simp [coeff_contract two_ne_zero]
    rw [hz, hc0] at h1
    rw [hz, divX_zero, hc0] at h2
    have e1 : z.re = 0 := by
      rw [← Sc_Sc ((w⁻¹ : Rˣ) : R) w (by simp) z.re, ← h1, map_zero]
    have e2 : z.im = 0 := by
      rw [← Sc_Sc ((w⁻¹ : Rˣ) : R) w (by simp) z.im, ← h2, map_zero]
    exact QuadraticAlgebra.ext e1 e2
  have hsurj : Function.Surjective (Fhom w) := by
    intro f
    refine ⟨⟨Sc ((w⁻¹ : Rˣ) : R) (contract 2 f), Sc ((w⁻¹ : Rˣ) : R) (contract 2 (divX f))⟩, ?_⟩
    rw [hF]
    simp only
    rw [Sc_Sc _ _ (by simp), Sc_Sc _ _ (by simp)]
    exact decomp f
  refine ⟨RingEquiv.ofBijective (Fhom w) ⟨hinj, hsurj⟩, ?_, ?_⟩
  · apply RingHom.ext
    intro r
    change Fhom w (algebraMap R[X] (QuadraticChart w) r) = chart w 2 r
    rw [QuadraticAlgebra.algebraMap_eq]
    change chart w 2 r + chart w 2 0 * X = chart w 2 r
    simp
  · change chart w 2 0 + chart w 2 1 * X = X
    simp

noncomputable def sqc {k : Type*} [Field k] (c : ℕ → k) (b : k) : ℕ → k
  | 0 => b
  | n + 1 => (c (n + 1) - ∑ i : Fin n, sqc c b (i + 1) * sqc c b (n - i)) / (2 * b)
decreasing_by
  all_goals (have := i.isLt; omega)

lemma sqrt_ps {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (c : PowerSeries k) (b : k) (hb : b ≠ 0)
    (hc : PowerSeries.constantCoeff c = b ^ 2) :
    ∃ s : PowerSeries k, s ^ 2 = c ∧ PowerSeries.constantCoeff s = b := by
  set f := sqc (fun n => PowerSeries.coeff n c) b
  refine ⟨PowerSeries.mk f, ?_, ?_⟩
  · ext n
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk f) * PowerSeries.coeff j (PowerSeries.mk f))]
    simp only [PowerSeries.coeff_mk]
    rcases n with _ | n
    · simp [f, sqc, hc, sq]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hs : f (n + 1) = (PowerSeries.coeff (n + 1) c -
          ∑ i : Fin n, f (i + 1) * f (n - i)) / (2 * b) := by
        simp only [f]; rw [sqc]
      have hsum : ∑ x ∈ Finset.range n, f (x + 1) * f (n + 1 - (x + 1)) =
          ∑ i : Fin n, f (i + 1) * f (n - i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) * f (n - i))]
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega
      have h0 : f 0 = b := by simp only [f]; rw [sqc]
      simp only [Nat.sub_zero, Nat.sub_self, add_zero]
      rw [hsum, h0, hs]
      field_simp
      ring
  · simp [f, sqc]


lemma constUnit_val {k : Type*} [Field k] (v : kˣ) : ((constUnit v : (PowerSeries k)ˣ) : PowerSeries k) = PowerSeries.C (v : k) := rfl

lemma part6 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (u : (PowerSeries k)ˣ) (v : kˣ) :
    CoverIso u (constUnit v) ↔
      ∃ b : kˣ, v * b ^ 2 = Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom u := by
  rw [coverIso_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom s, ?_⟩
    rw [← hs]
    apply Units.ext
    simp [constUnit_val]
  · rintro ⟨b, hb⟩
    have hb' : (v : k) * (b : k) ^ 2 = PowerSeries.constantCoeff (u : PowerSeries k) := by
      have := congrArg Units.val hb
      simpa using this
    obtain ⟨s, hs, hs0⟩ := sqrt_ps h2 (PowerSeries.C ((v⁻¹ : kˣ) : k) * (u : PowerSeries k)) b
      b.ne_zero (by
        rw [map_mul, PowerSeries.constantCoeff_C, ← hb', ← mul_assoc, Units.inv_mul, one_mul])
    have hu : IsUnit s := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hs0]; exact b.isUnit
    refine ⟨hu.unit, Units.ext ?_⟩
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, constUnit_val, hs]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

end

end OMA.X172w5c

theorem OMA.solution : type_of% @OMA.S_mo_50747.main := by
  intro k _ h2 u
  refine ⟨fun R _ w => ⟨OMA.X172w5c.glue_chart w, OMA.X172w5c.presents w,
      OMA.X172w5c.prime_part w, OMA.X172w5c.discr_part w⟩,
    fun v n => OMA.X172w5c.compl_part k v n,
    fun R _ _ w z => OMA.X172w5c.coverIso_iff w z,
    fun R _ _ _ w e₀ eInf => OMA.X172w5c.deck_iff w e₀ eInf,
    fun R _ _ _ w => OMA.X172w5c.deck_ex w,
    fun v => OMA.X172w5c.part6 k h2 u v, ?_⟩
  exact (OMA.X172w5c.part6 k h2 u _).2 ⟨1, by simp⟩
