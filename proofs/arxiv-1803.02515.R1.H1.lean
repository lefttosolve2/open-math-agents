import OMAReductions.R_arxiv_1803_02515_R1

-- Step arxiv-1803.02515.R1.H1: hypothesis H1 of reduction arxiv-1803.02515.R1
-- Credit: @nanami233333
-- H1 := ∀ n : ℕ, countPartitions n sumCond1 = countPartitions n prodCond1
section QOmegaDef

/-- Quadratic cyclotomic field `ℚ(ω)` with `ω^2 + ω + 1 = 0`, represented as `re + im * ω`. -/
private structure QOmega where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QOmega

private lemma ext {x y : QOmega} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private def zero' : QOmega := ⟨0, 0⟩
private def one' : QOmega := ⟨1, 0⟩
private def add' (x y : QOmega) : QOmega := ⟨x.re + y.re, x.im + y.im⟩
private def neg' (x : QOmega) : QOmega := ⟨-x.re, -x.im⟩
private def sub' (x y : QOmega) : QOmega := ⟨x.re - y.re, x.im - y.im⟩
private def mul' (x y : QOmega) : QOmega :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
private def normSq (x : QOmega) : ℚ := x.re * x.re - x.re * x.im + x.im * x.im
private def inv' (x : QOmega) : QOmega :=
  if x = zero' then zero' else
    let d := normSq x
    ⟨(x.re - x.im) / d, -x.im / d⟩

private instance : Zero QOmega := ⟨zero'⟩
private instance : One QOmega := ⟨one'⟩
private instance : Add QOmega := ⟨add'⟩
private instance : Neg QOmega := ⟨neg'⟩
private instance : Sub QOmega := ⟨sub'⟩
private instance : Mul QOmega := ⟨mul'⟩
private instance : Inv QOmega := ⟨inv'⟩

private lemma zero_def : (0 : QOmega) = ⟨0, 0⟩ := rfl
private lemma one_def : (1 : QOmega) = ⟨1, 0⟩ := rfl
private lemma add_def (x y : QOmega) : x + y = ⟨x.re + y.re, x.im + y.im⟩ := rfl
private lemma neg_def (x : QOmega) : -x = ⟨-x.re, -x.im⟩ := rfl
private lemma sub_def (x y : QOmega) : x - y = ⟨x.re - y.re, x.im - y.im⟩ := rfl
private lemma mul_def (x y : QOmega) :
    x * y = ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩ := rfl

private lemma normSq_ne_zero {x : QOmega} (hx : x ≠ 0) : normSq x ≠ 0 := by
  intro hd
  have hsq : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 4 * normSq x := by
    unfold normSq; ring
  rw [hd, mul_zero] at hsq
  have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  have hre : x.re = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  exact hx (by apply ext <;> simp [zero_def, hre, him])

private instance : CommRing QOmega where
  add := (· + ·)
  add_assoc a b c := by apply ext <;> simp [add_def] <;> ring
  zero := 0
  zero_add a := by apply ext <;> simp [add_def, zero_def]
  add_zero a := by apply ext <;> simp [add_def, zero_def]
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply ext <;> simp [sub_def, add_def, neg_def] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext <;> simp [add_def, neg_def, zero_def]
  add_comm a b := by apply ext <;> simp [add_def] <;> ring
  mul := (· * ·)
  left_distrib a b c := by apply ext <;> simp [mul_def, add_def] <;> ring
  right_distrib a b c := by apply ext <;> simp [mul_def, add_def] <;> ring
  zero_mul a := by apply ext <;> simp [mul_def, zero_def]
  mul_zero a := by apply ext <;> simp [mul_def, zero_def]
  mul_assoc a b c := by apply ext <;> simp [mul_def] <;> ring
  one := 1
  one_mul a := by apply ext <;> simp [mul_def, one_def]
  mul_one a := by apply ext <;> simp [mul_def, one_def]
  mul_comm a b := by apply ext <;> simp [mul_def] <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by apply ext <;> simp [zero_def]
  natCast_succ n := by apply ext <;> simp [add_def, one_def]
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply ext
    · change (-((n + 1 : ℕ) : ℚ)) = -(((n + 1 : ℕ) : ℚ)); ring
    · change (0 : ℚ) = -(0 : ℚ); ring

private instance : Field QOmega where
  exists_pair_ne := ⟨0, 1, by
    intro h
    have := congrArg QOmega.re h
    change (0 : ℚ) = 1 at this
    norm_num at this⟩
  mul_inv_cancel a ha := by
    have hd : normSq a ≠ 0 := normSq_ne_zero ha
    change a * inv' a = 1
    have ha' : a ≠ zero' := ha
    simp only [inv', ha', ↓reduceIte]
    have hd' : a.re * a.re - a.re * a.im + a.im * a.im ≠ 0 := hd
    apply ext
    · change a.re * ((a.re - a.im) / (a.re * a.re - a.re * a.im + a.im * a.im)) -
        a.im * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im)) = 1
      calc a.re * ((a.re - a.im) / (a.re * a.re - a.re * a.im + a.im * a.im)) -
            a.im * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im))
          = (a.re * a.re - a.re * a.im + a.im * a.im) /
            (a.re * a.re - a.re * a.im + a.im * a.im) := by ring
        _ = 1 := div_self hd'
    · change a.re * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im)) +
        a.im * ((a.re - a.im) / (a.re * a.re - a.re * a.im + a.im * a.im)) -
        a.im * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im)) = 0
      calc a.re * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im)) +
            a.im * ((a.re - a.im) / (a.re * a.re - a.re * a.im + a.im * a.im)) -
            a.im * (-a.im / (a.re * a.re - a.re * a.im + a.im * a.im))
          = 0 / (a.re * a.re - a.re * a.im + a.im * a.im) := by ring
        _ = 0 := zero_div _
  inv_zero := by
    change inv' 0 = 0
    simp [inv', zero_def, zero']
  nnqsmul := _
  qsmul := _

private instance : TopologicalSpace QOmega := ⊥
private instance : DiscreteTopology QOmega := ⟨rfl⟩
private instance : T2Space QOmega := inferInstance
private instance : IsTopologicalRing QOmega where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

private def omega : QOmega := ⟨0, 1⟩

private lemma omega_sq : omega ^ 2 = -1 - omega := by
  apply ext <;> simp [pow_two, omega, mul_def, sub_def, neg_def, one_def]

private lemma omega_cube : omega ^ 3 = 1 := by
  calc omega ^ 3 = omega ^ 2 * omega := by ring
  _ = (-1 - omega) * omega := by rw [omega_sq]
  _ = -omega - omega ^ 2 := by ring
  _ = 1 := by rw [omega_sq]; ring

private def ofRat : ℚ →+* QOmega where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' a b := by apply ext <;> simp [mul_def]
  map_zero' := rfl
  map_add' a b := by apply ext <;> simp [add_def]

private lemma ofRat_injective : Function.Injective ofRat := by
  intro a b h
  exact congrArg QOmega.re h

end QOmega

end QOmegaDef

section FormalQSeries

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma qOmega_isUnit_of_constantCoeff_ne_zero {f : QOmega⟦X⟧}
    (hf : f.constantCoeff ≠ 0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)

private noncomputable def psInv {R : Type*} [Field R] (f : R⟦X⟧) : R⟦X⟧ :=
  Ring.inverse f

private lemma psInv_mul_cancel {R : Type*} [Field R] {f : R⟦X⟧}
    (hf : f.constantCoeff ≠ 0) : f * psInv f = 1 :=
  Ring.mul_inverse_cancel f (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf))

private lemma mul_psInv_cancel {R : Type*} [Field R] {f : R⟦X⟧}
    (hf : f.constantCoeff ≠ 0) : psInv f * f = 1 :=
  Ring.inverse_mul_cancel f (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf))

private lemma constantCoeff_psInv {R : Type*} [Field R] {f : R⟦X⟧}
    (hf : f.constantCoeff ≠ 0) : (psInv f).constantCoeff = (f.constantCoeff)⁻¹ := by
  have h := congrArg (PowerSeries.constantCoeff (R := R)) (psInv_mul_cancel hf)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private lemma psInv_one {R : Type*} [Field R] : psInv (1 : R⟦X⟧) = 1 := by
  simpa using psInv_mul_cancel (by simp : (1 : R⟦X⟧).constantCoeff ≠ 0)

/-- Finite q-Pochhammer symbol `(a; Q)_n`. -/
private noncomputable def qPoch {R : Type*} [CommRing R] (a Q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - a * Q ^ k)

private lemma qPoch_zero {R : Type*} [CommRing R] (a Q : R) : qPoch a Q 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ {R : Type*} [CommRing R] (a Q : R) (n : ℕ) :
    qPoch a Q (n + 1) = qPoch a Q n * (1 - a * Q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_succ_shift {R : Type*} [CommRing R] (a Q : R) (n : ℕ) :
    qPoch a Q (n + 1) = (1 - a) * qPoch (a * Q) Q n := by
  simp only [qPoch, Finset.prod_range_succ', pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_succ', mul_assoc]

private lemma qPoch_add {R : Type*} [CommRing R] (a Q : R) (m n : ℕ) :
    qPoch a Q (m + n) = qPoch a Q m * qPoch (a * Q ^ m) Q n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 2
    rw [pow_add, mul_assoc]

private lemma constantCoeff_qPoch_ne_zero {R : Type*} [Field R] {a Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (ha : a.constantCoeff ≠ 1) (n : ℕ) :
    (qPoch a Q n).constantCoeff ≠ 0 := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ, map_mul, map_sub, map_one, map_mul, map_pow, hQ]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact mul_ne_zero ih (sub_ne_zero.mpr (Ne.symm ha))
    | succ k =>
      simp [zero_pow (Nat.succ_ne_zero k), ih]

private lemma constantCoeff_qPoch_self_ne_zero {R : Type*} [Field R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (n : ℕ) :
    (qPoch Q Q n).constantCoeff ≠ 0 :=
  constantCoeff_qPoch_ne_zero hQ (by rw [hQ]; exact zero_ne_one) n

/-- Infinite q-Pochhammer symbol `(a; Q)_∞` in `R⟦X⟧`. -/
private noncomputable def qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    (a Q : R⟦X⟧) : R⟦X⟧ :=
  ∏' k : ℕ, (1 - a * Q ^ k)

private lemma one_le_order_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) : (1 : ENat) ≤ Q.order := by
  by_cases h0 : Q = 0
  · simp [h0]
  · rw [Order.one_le_iff_ne_zero]
    intro hz
    have hc := PowerSeries.coeff_order h0
    rw [hz, ENat.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hc
    exact hc hQ

private lemma pow_order_ge {R : Type*} [CommRing R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (k : ℕ) : (k : ENat) ≤ (Q ^ k).order := by
  have hQ1 := one_le_order_of_constantCoeff_eq_zero hQ
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc ((m + 1 : ℕ) : ENat) = (m : ENat) + 1 := by push_cast; rfl
    _ ≤ (Q ^ m).order + Q.order := add_le_add ih hQ1
    _ ≤ (Q ^ m * Q).order := PowerSeries.le_order_mul _ _

private lemma order_le_mul_left {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    b.order ≤ (a * b).order := by
  calc b.order = 0 + b.order := (zero_add _).symm
  _ ≤ a.order + b.order := add_le_add bot_le le_rfl
  _ ≤ (a * b).order := PowerSeries.le_order_mul a b

private lemma order_le_mul_right {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    a.order ≤ (a * b).order := by
  calc a.order = a.order + 0 := (add_zero _).symm
  _ ≤ a.order + b.order := add_le_add le_rfl bot_le
  _ ≤ (a * b).order := PowerSeries.le_order_mul a b

private lemma multipliable_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    Multipliable fun k : ℕ => (1 : R⟦X⟧) - a * Q ^ k := by
  nontriviality R
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro k hk
  rw [order_neg]
  have hlt : (n : ENat) < (k : ENat) := by norm_cast
  exact hlt.trans_le ((pow_order_ge hQ k).trans (order_le_mul_left a (Q ^ k)))

private lemma coeff_eq_coeff_of_order_gt {R : Type*} [CommRing R] {f g : R⟦X⟧} (n : ℕ)
    (h : (n : ENat) < (f - g).order) : f.coeff n = g.coeff n := by
  have hc := PowerSeries.coeff_of_lt_order n h
  rw [map_sub, sub_eq_zero] at hc
  exact hc

private lemma le_order_of_forall_coeff_zero {R : Type*} [CommRing R] {f : R⟦X⟧} {m : ℕ}
    (hf : ∀ d < m, f.coeff d = 0) : (m : ENat) ≤ f.order := by
  by_cases h0 : f = 0
  · simp [h0]
  · by_contra! hlt
    have hlt' : f.order.toNat < m := by
      have : f.order < (m : ENat) := hlt
      rcases ENat.ne_top_iff_exists.mp hlt.ne_top with ⟨k, hk⟩
      rw [← hk] at hlt ⊢
      norm_cast at hlt ⊢
    exact PowerSeries.coeff_order h0 (hf _ hlt')

private lemma prod_one_sub_coeff_eq_of_ge {R : Type*} [CommRing R]
    (f : ℕ → R⟦X⟧) {M d : ℕ} (hd : d < M) (hf : ∀ k ≥ M, (M : ENat) ≤ (f k).order)
    (s : Finset ℕ) (hs : Finset.range M ⊆ s) :
    (∏ k ∈ s, ((1 : R⟦X⟧) - f k)).coeff d = (∏ k ∈ Finset.range M, ((1 : R⟦X⟧) - f k)).coeff d := by
  have hsplit : s = (s \ Finset.range M) ∪ Finset.range M := (Finset.sdiff_union_of_subset hs).symm
  rw [hsplit, Finset.prod_union Finset.sdiff_disjoint, mul_comm]
  refine coeff_eq_coeff_of_order_gt d ?_
  have hdiff : (∏ k ∈ Finset.range M, ((1 : R⟦X⟧) - f k)) * (∏ k ∈ s \ Finset.range M, ((1 : R⟦X⟧) - f k)) -
      ∏ k ∈ Finset.range M, ((1 : R⟦X⟧) - f k) =
      (∏ k ∈ Finset.range M, ((1 : R⟦X⟧) - f k)) *
        ((∏ k ∈ s \ Finset.range M, ((1 : R⟦X⟧) - f k)) - 1) := by ring
  rw [hdiff]
  have htail : (d : ENat) < ((∏ k ∈ s \ Finset.range M, ((1 : R⟦X⟧) - f k)) - 1).order := by
    have ht : ∀ t : Finset ℕ, (∀ k ∈ t, (M : ENat) ≤ (f k).order) →
        (d : ENat) < ((∏ k ∈ t, ((1 : R⟦X⟧) - f k)) - 1).order := by
      intro t htM
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx iht =>
        rw [Finset.prod_insert hx]
        have hmul : (1 - f x) * (∏ k ∈ t, (1 - f k)) - 1 =
            ((∏ k ∈ t, (1 - f k)) - 1) - f x * (∏ k ∈ t, (1 - f k)) := by ring
        rw [hmul, sub_eq_add_neg]
        refine lt_of_lt_of_le (lt_min (iht fun k hk => htM k (Finset.mem_insert_of_mem hk)) ?_)
          (PowerSeries.min_order_le_order_add _ _)
        rw [PowerSeries.order_neg]
        have hdm : (d : ENat) < (M : ENat) := by norm_cast
        exact hdm.trans_le ((htM x (Finset.mem_insert_self x t)).trans (order_le_mul_right _ _))
    exact ht (s \ Finset.range M) fun k hk =>
      hf k (Nat.not_lt.mp (fun hlt => (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hlt)))
  exact htail.trans_le (order_le_mul_left _ _)

private lemma qPochInf_coeff_eq_qPoch_of_le {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) {d n : ℕ} (hd : d ≤ n) :
    (qPochInf a Q).coeff d = (qPoch a Q (n + 1)).coeff d := by
  have hhas := (multipliable_qPochInf a Q hQ).hasProd
  have htend := (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mp hhas d
  have hev : ∀ᶠ s in Filter.atTop,
      (∏ k ∈ s, ((1 : R⟦X⟧) - a * Q ^ k)).coeff d = (qPoch a Q (n + 1)).coeff d := by
    refine Filter.eventually_atTop.mpr ⟨Finset.range (n + 1), fun s hs => ?_⟩
    refine prod_one_sub_coeff_eq_of_ge (fun k => a * Q ^ k) (by omega : d < n + 1) ?_ s hs
    intro k hk
    have hkn : ((n + 1 : ℕ) : ENat) ≤ (k : ENat) := by norm_cast
    exact hkn.trans ((pow_order_ge hQ k).trans (order_le_mul_left _ _))
  exact tendsto_nhds_unique htend
    ((tendsto_const_nhds (x := (qPoch a Q (n + 1)).coeff d)).congr' (hev.mono fun _ h => h.symm))

private lemma qPochInf_coeff_eq_qPoch {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) (n : ℕ) :
    (qPochInf a Q).coeff n = (qPoch a Q (n + 1)).coeff n :=
  qPochInf_coeff_eq_qPoch_of_le a Q hQ le_rfl

private lemma qPochInf_eq_mul_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    qPochInf a Q = (1 - a) * qPochInf (a * Q) Q := by
  refine PowerSeries.ext fun n => ?_
  rw [qPochInf_coeff_eq_qPoch a Q hQ n, qPoch_succ_shift, PowerSeries.coeff_mul]
  have hr : ((1 - a) * qPochInf (a * Q) Q).coeff n =
      ((1 - a) * qPoch (a * Q) Q n).coeff n := by
    refine coeff_eq_coeff_of_order_gt n ?_
    have hdiff : (1 - a) * qPochInf (a * Q) Q - (1 - a) * qPoch (a * Q) Q n =
        (1 - a) * (qPochInf (a * Q) Q - qPoch (a * Q) Q n) := by ring
    rw [hdiff]
    have hord : ((n + 1 : ℕ) : ENat) ≤ (qPochInf (a * Q) Q - qPoch (a * Q) Q n).order := by
      refine le_order_of_forall_coeff_zero fun d hd => ?_
      rw [map_sub, qPochInf_coeff_eq_qPoch_of_le (a * Q) Q hQ (by omega : d ≤ n)]
      have hsub : qPoch (a * Q) Q (n + 1) - qPoch (a * Q) Q n =
          - (qPoch (a * Q) Q n * (a * Q * Q ^ n)) := by rw [qPoch_succ]; ring
      have hterm : (d : ENat) < (qPoch (a * Q) Q (n + 1) - qPoch (a * Q) Q n).order := by
        rw [hsub, PowerSeries.order_neg]
        have hdn : (d : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast
        have hn1 : ((n + 1 : ℕ) : ENat) ≤ (Q ^ (n + 1)).order := pow_order_ge hQ (n + 1)
        have hq : (Q ^ (n + 1)).order ≤ (a * Q * Q ^ n).order := by
          rw [mul_assoc a Q (Q ^ n), ← pow_succ']
          exact order_le_mul_left _ _
        exact hdn.trans_le (hn1.trans (hq.trans (order_le_mul_left _ _)))
      rw [coeff_eq_coeff_of_order_gt d hterm, sub_self]
    have hlt : (n : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast; omega
    exact hlt.trans_le (hord.trans (order_le_mul_left _ _))
  rw [← PowerSeries.coeff_mul, hr]

private lemma qPochInf_eq_qPoch_mul_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) (n : ℕ) :
    qPochInf a Q = qPoch a Q n * qPochInf (a * Q ^ n) Q := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [ih, qPochInf_eq_mul_shift (a * Q ^ n) Q hQ, ← mul_assoc, ← qPoch_succ, pow_succ, mul_assoc]

private lemma constantCoeff_qPochInf {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    (qPochInf a Q).constantCoeff = 1 - a.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, qPochInf_coeff_eq_qPoch a Q hQ 0,
    qPoch_succ, qPoch_zero, one_mul, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff,
    map_sub, map_one]

private lemma constantCoeff_qPochInf_ne_zero {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    {a Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (ha : a.constantCoeff ≠ 1) :
    (qPochInf a Q).constantCoeff ≠ 0 := by
  rw [constantCoeff_qPochInf a Q hQ]
  exact sub_ne_zero.mpr (Ne.symm ha)

private lemma qPochInf_split_even_odd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    qPochInf a Q = qPochInf a (Q ^ 2) * qPochInf (a * Q) (Q ^ 2) := by
  have hQ2 : (Q ^ 2).constantCoeff = 0 := by simp [hQ]
  have hfin : ∀ m : ℕ, qPoch a Q (2 * (m + 1)) = qPoch a (Q ^ 2) (m + 1) * qPoch (a * Q) (Q ^ 2) (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, mul_one, qPoch, Finset.prod_range_succ, Finset.prod_range_zero,
        one_mul, pow_zero, pow_one]
    | succ m ihm =>
      have h1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 := by omega
      rw [h1, qPoch_succ, qPoch_succ, ihm, qPoch_succ a (Q ^ 2) (m + 1),
        qPoch_succ (a * Q) (Q ^ 2) (m + 1)]
      have ha1 : Q ^ (2 * (m + 1)) = (Q ^ 2) ^ (m + 1) := by rw [← pow_mul]
      have ha2 : Q ^ (2 * (m + 1) + 1) = Q * (Q ^ 2) ^ (m + 1) := by rw [pow_succ', ← pow_mul]
      rw [ha1, ha2]
      ring
  refine PowerSeries.ext fun n => ?_
  have hL : (qPochInf a Q).coeff n = (qPoch a Q (2 * (n + 1))).coeff n :=
    qPochInf_coeff_eq_qPoch_of_le a Q hQ (by omega : n ≤ 2 * (n + 1) - 1)
  have hR : (qPochInf a (Q ^ 2) * qPochInf (a * Q) (Q ^ 2)).coeff n =
      (qPoch a (Q ^ 2) (n + 1) * qPoch (a * Q) (Q ^ 2) (n + 1)).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [qPochInf_coeff_eq_qPoch_of_le a (Q ^ 2) hQ2 (by omega : p.1 ≤ n),
        qPochInf_coeff_eq_qPoch_of_le (a * Q) (Q ^ 2) hQ2 (by omega : p.2 ≤ n)]
  rw [hL, hR, hfin n]

private lemma qPochInf_mul_neg {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    qPochInf a Q * qPochInf (-a) Q = qPochInf (a ^ 2) (Q ^ 2) := by
  have hQ2 : (Q ^ 2).constantCoeff = 0 := by simp [hQ]
  refine PowerSeries.ext fun n => ?_
  have hL : (qPochInf a Q * qPochInf (-a) Q).coeff n =
      (qPoch a Q (n + 1) * qPoch (-a) Q (n + 1)).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [qPochInf_coeff_eq_qPoch_of_le a Q hQ (by omega : p.1 ≤ n),
        qPochInf_coeff_eq_qPoch_of_le (-a) Q hQ (by omega : p.2 ≤ n)]
  have hfin : qPoch a Q (n + 1) * qPoch (-a) Q (n + 1) = qPoch (a ^ 2) (Q ^ 2) (n + 1) := by
    unfold qPoch
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_mul]; ring
  rw [hL, hfin, qPochInf_coeff_eq_qPoch (a ^ 2) (Q ^ 2) hQ2 n]

private lemma qPochInf_mul_omega (a Q : QOmega⟦X⟧) (hQ : Q.constantCoeff = 0) :
    qPochInf a Q * qPochInf (C QOmega.omega * a) Q * qPochInf (C (QOmega.omega ^ 2) * a) Q =
      qPochInf (a ^ 3) (Q ^ 3) := by
  have hQ3 : (Q ^ 3).constantCoeff = 0 := by simp [hQ]
  refine PowerSeries.ext fun n => ?_
  have hL : (qPochInf a Q * qPochInf (C QOmega.omega * a) Q * qPochInf (C (QOmega.omega ^ 2) * a) Q).coeff n =
      (qPoch a Q (n + 1) * qPoch (C QOmega.omega * a) Q (n + 1) *
        qPoch (C (QOmega.omega ^ 2) * a) Q (n + 1)).coeff n := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [qPochInf_coeff_eq_qPoch_of_le (C (QOmega.omega ^ 2) * a) Q hQ (by omega : p.2 ≤ n)]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q.1 + q.2 = p.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [qPochInf_coeff_eq_qPoch_of_le a Q hQ (by omega : q.1 ≤ n),
        qPochInf_coeff_eq_qPoch_of_le (C QOmega.omega * a) Q hQ (by omega : q.2 ≤ n)]
  have hfin : qPoch a Q (n + 1) * qPoch (C QOmega.omega * a) Q (n + 1) *
      qPoch (C (QOmega.omega ^ 2) * a) Q (n + 1) = qPoch (a ^ 3) (Q ^ 3) (n + 1) := by
    unfold qPoch
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hw2 : (C (QOmega.omega ^ 2) : QOmega⟦X⟧) = C (-1 - QOmega.omega) := by rw [QOmega.omega_sq]
    have hw : (C QOmega.omega : QOmega⟦X⟧) ^ 2 + C QOmega.omega + 1 = 0 := by
      rw [← map_pow, QOmega.omega_sq, map_sub, map_neg, map_one]; ring
    rw [hw2, map_sub, map_neg, map_one]
    have halg : ∀ u v : QOmega⟦X⟧, u ^ 2 + u + 1 = 0 →
        (1 - v) * (1 - u * v) * (1 - (-1 - u) * v) = 1 - v ^ 3 := by
      intro u v hu
      calc (1 - v) * (1 - u * v) * (1 - (-1 - u) * v)
          = 1 - v ^ 3 - v ^ 2 * (1 - v) * (u ^ 2 + u + 1) := by ring
        _ = 1 - v ^ 3 := by rw [hu, mul_zero, sub_zero]
    convert halg (C QOmega.omega) (a * Q ^ k) hw using 2 <;> ring
  rw [hL, hfin, qPochInf_coeff_eq_qPoch (a ^ 3) (Q ^ 3) hQ3 n]

section QBinom

private lemma qPoch_self_mul_qPoch_shift {R : Type*} [CommRing R] (a Q : R) (n m : ℕ) :
    qPoch a Q (n + m) = qPoch a Q n * qPoch (a * Q ^ n) Q m :=
  qPoch_add a Q n m

/-- q-binomial coefficients defined via the q-Pascal recurrence. -/
private noncomputable def qBinom {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom Q n (k + 1) + Q ^ (n + 1 - (k + 1)) * qBinom Q n k

private lemma qBinom_zero_right {R : Type*} [CommRing R] (Q : R) (n : ℕ) :
    qBinom Q n 0 = 1 := by
  cases n <;> simp [qBinom]

private lemma qBinom_of_lt {R : Type*} [CommRing R] (Q : R) {n k : ℕ} (h : n < k) :
    qBinom Q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
    simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qBinom_self {R : Type*} [CommRing R] (Q : R) (n : ℕ) :
    qBinom Q n n = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    simp only [qBinom, Nat.sub_self, pow_zero, one_mul]
    rw [qBinom_of_lt Q (Nat.lt_succ_self n), zero_add, ih]

private lemma qBinom_mul_qPoch {R : Type*} [CommRing R] (Q : R) (n k : ℕ) (hk : k ≤ n) :
    qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qBinom, qPoch_zero]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qBinom_zero_right, qPoch_zero]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · obtain rfl : k = n := by omega
        simp [qBinom_self, qPoch_zero]
      · have hle : k + 1 ≤ n := by omega
        have hle' : k ≤ n := by omega
        simp only [qBinom, add_mul]
        have h1 : qBinom Q n (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n + 1 - (k + 1)) =
            qPoch Q Q n * (1 - Q ^ (n - k)) := by
          have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          rw [hsub, qPoch_succ Q Q (n - (k + 1)), ← pow_succ']
          have hsub2 : n - (k + 1) + 1 = n - k := by omega
          rw [hsub2, ← mul_assoc, ih (k + 1) hle]
        have h2 : Q ^ (n + 1 - (k + 1)) * qBinom Q n k * qPoch Q Q (k + 1) * qPoch Q Q (n + 1 - (k + 1)) =
            Q ^ (n - k) * qPoch Q Q n * (1 - Q ^ (k + 1)) := by
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub, qPoch_succ Q Q k, ← pow_succ']
          calc Q ^ (n - k) * qBinom Q n k * (qPoch Q Q k * (1 - Q ^ (k + 1))) * qPoch Q Q (n - k)
              = Q ^ (n - k) * (qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k)) * (1 - Q ^ (k + 1)) := by ring
            _ = Q ^ (n - k) * qPoch Q Q n * (1 - Q ^ (k + 1)) := by rw [ih k hle']
        rw [h1, h2, qPoch_succ Q Q n, ← pow_succ']
        have hadd : Q ^ (n - k) * Q ^ (k + 1) = Q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        calc qPoch Q Q n * (1 - Q ^ (n - k)) + Q ^ (n - k) * qPoch Q Q n * (1 - Q ^ (k + 1))
            = qPoch Q Q n * (1 - Q ^ (n - k) + Q ^ (n - k) - Q ^ (n - k) * Q ^ (k + 1)) := by ring
          _ = qPoch Q Q n * (1 - Q ^ (n + 1)) := by rw [hadd]; ring

/-- Finite q-binomial theorem: `(a; Q)_n = ∑ k ∈ range (n + 1), (-1)^k * Q^(k*(k-1)/2) * qBinom Q n k * a^k`. -/
private theorem qPoch_eq_sum_qBinom {R : Type*} [CommRing R] (a Q : R) (n : ℕ) :
    qPoch a Q n = ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * Q ^ (k * (k - 1) / 2) * qBinom Q n k * a ^ k := by
  induction n with
  | zero => simp [qPoch_zero, qBinom]
  | succ n ih =>
    rw [qPoch_succ, ih, mul_sub, mul_one, Finset.sum_mul]
    have hexp1 : ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * Q ^ (k * (k - 1) / 2) * qBinom Q n k * a ^ k =
        ∑ k ∈ Finset.range (n + 2),
          (-1 : R) ^ k * Q ^ (k * (k - 1) / 2) * qBinom Q n k * a ^ k := by
      symm
      rw [Finset.sum_range_succ, qBinom_of_lt Q (Nat.lt_succ_self n)]
      ring
    have hexp2 : ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * Q ^ (k * (k - 1) / 2) * qBinom Q n k * a ^ k * (a * Q ^ n) =
        ∑ k ∈ Finset.range (n + 2), (if k = 0 then 0 else
          (-1 : R) ^ (k - 1) * Q ^ ((k - 1) * (k - 2) / 2) * qBinom Q n (k - 1) * a ^ (k - 1) * (a * Q ^ n)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : k + 1 - 2 = k - 1 := by omega
      rw [h1]
    rw [hexp1, hexp2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero => simp [qBinom_zero_right]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hm_le : m ≤ n := by omega
      have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
        cases m with
        | zero => simp
        | succ r =>
          have hdiv : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
          have hadd : r + 1 + 1 = r + 2 := rfl
          have hsubr : r + 1 - 1 = r := by omega
          rw [hadd, hsubr, hdiv, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      have hsplit : n = m + (n - m) := (Nat.add_sub_cancel' hm_le).symm
      have hqpow : Q ^ ((m + 1) * m / 2) * Q ^ (n - m) = Q ^ (m * (m - 1) / 2) * Q ^ n := by
        rw [htri, pow_add, mul_assoc, ← pow_add, ← hsplit]
      have hnm : n + 1 - (m + 1) = n - m := by omega
      have hsub_m2 : m + 1 - 2 = m - 1 := by omega
      rw [qBinom, hnm, hsub_m2]
      symm
      calc (-1 : R) ^ (m + 1) * Q ^ ((m + 1) * m / 2) * (qBinom Q n (m + 1) + Q ^ (n - m) * qBinom Q n m) * a ^ (m + 1)
          = (-1 : R) ^ (m + 1) * Q ^ ((m + 1) * m / 2) * qBinom Q n (m + 1) * a ^ (m + 1) -
              (-1 : R) ^ m * (Q ^ ((m + 1) * m / 2) * Q ^ (n - m)) * qBinom Q n m * a ^ m * a := by
            rw [pow_succ (-1 : R), pow_succ a]; ring
        _ = (-1 : R) ^ (m + 1) * Q ^ ((m + 1) * m / 2) * qBinom Q n (m + 1) * a ^ (m + 1) -
              (-1 : R) ^ m * (Q ^ (m * (m - 1) / 2) * Q ^ n) * qBinom Q n m * a ^ m * a := by
            rw [hqpow]
        _ = (-1 : R) ^ (m + 1) * Q ^ ((m + 1) * m / 2) * qBinom Q n (m + 1) * a ^ (m + 1) -
              (-1 : R) ^ m * Q ^ (m * (m - 1) / 2) * qBinom Q n m * a ^ m * (a * Q ^ n) := by ring

end QBinom

section EvalOneEngine

private noncomputable def ZVar {R : Type*} [CommRing R] : (R⟦X⟧)⟦X⟧ := PowerSeries.X

private noncomputable def substQ {R : Type*} [CommRing R] (Q : R⟦X⟧) (H : (R⟦X⟧)⟦X⟧) :
    (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n => Q ^ n * H.coeff n

@[simp]
private lemma coeff_substQ {R : Type*} [CommRing R] (Q : R⟦X⟧) (H : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    (substQ Q H).coeff n = Q ^ n * H.coeff n :=
  PowerSeries.coeff_mk _ _

private lemma substQ_add {R : Type*} [CommRing R] (Q : R⟦X⟧) (A B : (R⟦X⟧)⟦X⟧) :
    substQ Q (A + B) = substQ Q A + substQ Q B := by
  ext n; simp [mul_add]

private lemma substQ_sub {R : Type*} [CommRing R] (Q : R⟦X⟧) (A B : (R⟦X⟧)⟦X⟧) :
    substQ Q (A - B) = substQ Q A - substQ Q B := by
  ext n; simp [mul_sub]

private lemma substQ_mul {R : Type*} [CommRing R] (Q : R⟦X⟧) (A B : (R⟦X⟧)⟦X⟧) :
    substQ Q (A * B) = substQ Q A * substQ Q B := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_substQ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [coeff_substQ, coeff_substQ, ← hp', pow_add]
  ring

private lemma substQ_one_left {R : Type*} [CommRing R] (H : (R⟦X⟧)⟦X⟧) :
    substQ (1 : R⟦X⟧) H = H := by
  ext n; simp

private lemma substQ_one {R : Type*} [CommRing R] (Q : R⟦X⟧) :
    substQ Q (1 : (R⟦X⟧)⟦X⟧) = 1 := by
  ext n; cases n <;> simp [PowerSeries.coeff_one]

private lemma substQ_C {R : Type*} [CommRing R] (Q c : R⟦X⟧) :
    substQ Q (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp [PowerSeries.coeff_C]

private lemma coeff_C_mul_ZVar {R : Type*} [CommRing R] (c : R⟦X⟧) (n : ℕ) :
    (PowerSeries.C c * ZVar).coeff n = if n = 1 then c else 0 := by
  simpa [ZVar, pow_one] using PowerSeries.coeff_C_mul_X_pow c 1 n

private lemma substQ_ZVar {R : Type*} [CommRing R] (Q : R⟦X⟧) :
    substQ Q (ZVar (R := R)) = PowerSeries.C Q * ZVar := by
  ext n
  rw [coeff_substQ, coeff_C_mul_ZVar]
  cases n with
  | zero => simp [ZVar]
  | succ n =>
    cases n with
    | zero => simp [ZVar]
    | succ k => simp [ZVar, PowerSeries.coeff_X]

private lemma substQ_substQ {R : Type*} [CommRing R] (Q₁ Q₂ : R⟦X⟧) (H : (R⟦X⟧)⟦X⟧) :
    substQ Q₁ (substQ Q₂ H) = substQ (Q₁ * Q₂) H := by
  ext n
  simp [mul_pow, mul_assoc]

private lemma substQ_pow {R : Type*} [CommRing R] (Q : R⟦X⟧) (H : (R⟦X⟧)⟦X⟧) (k : ℕ) :
    substQ Q (H ^ k) = (substQ Q H) ^ k := by
  induction k with
  | zero => simp [substQ_one]
  | succ k ih => rw [pow_succ, substQ_mul, ih, pow_succ]

private lemma substQ_qPoch_Z {R : Type*} [CommRing R] (a Q : R⟦X⟧) (n : ℕ) :
    substQ Q (qPoch (PowerSeries.C a * ZVar) (PowerSeries.C Q) n) =
      qPoch (PowerSeries.C (a * Q) * ZVar) (PowerSeries.C Q) n := by
  induction n with
  | zero => simp [qPoch_zero, substQ_one]
  | succ n ih =>
    rw [qPoch_succ, substQ_mul, ih, qPoch_succ]
    congr 1
    rw [substQ_sub, substQ_one, substQ_mul, substQ_mul, substQ_C, substQ_ZVar, substQ_pow, substQ_C]
    rw [map_mul]
    ring

private def OrderBound {R : Type*} [CommRing R] (H : (R⟦X⟧)⟦X⟧) : Prop :=
  ∀ r : ℕ, (r : ENat) ≤ (H.coeff r).order

private lemma orderBound_C {R : Type*} [CommRing R] (c : R⟦X⟧) :
    OrderBound (PowerSeries.C c) := by
  intro r
  cases r with
  | zero => simp
  | succ r => simp

private lemma orderBound_one {R : Type*} [CommRing R] :
    OrderBound (1 : (R⟦X⟧)⟦X⟧) := by
  simpa using orderBound_C (1 : R⟦X⟧)

private lemma orderBound_C_mul_ZVar {R : Type*} [CommRing R] {c : R⟦X⟧}
    (hc : c.constantCoeff = 0) :
    OrderBound (PowerSeries.C c * ZVar) := by
  intro r
  rw [coeff_C_mul_ZVar]
  split_ifs with h
  · subst h; exact one_le_order_of_constantCoeff_eq_zero hc
  · simp

private lemma orderBound_add {R : Type*} [CommRing R] {A B : (R⟦X⟧)⟦X⟧}
    (hA : OrderBound A) (hB : OrderBound B) : OrderBound (A + B) := by
  intro r
  rw [map_add]
  exact (le_min (hA r) (hB r)).trans (PowerSeries.min_order_le_order_add _ _)

private lemma orderBound_neg {R : Type*} [CommRing R] {A : (R⟦X⟧)⟦X⟧}
    (hA : OrderBound A) : OrderBound (-A) := by
  intro r
  rw [map_neg, PowerSeries.order_neg]
  exact hA r

private lemma orderBound_sub {R : Type*} [CommRing R] {A B : (R⟦X⟧)⟦X⟧}
    (hA : OrderBound A) (hB : OrderBound B) : OrderBound (A - B) := by
  rw [sub_eq_add_neg]
  exact orderBound_add hA (orderBound_neg hB)

private lemma orderBound_mul {R : Type*} [CommRing R] {A B : (R⟦X⟧)⟦X⟧}
    (hA : OrderBound A) (hB : OrderBound B) : OrderBound (A * B) := by
  intro r
  refine le_order_of_forall_coeff_zero fun d hd => ?_
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => PowerSeries.coeff_of_lt_order d ?_
  have hp' : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hlt : (d : ENat) < (r : ENat) := by norm_cast
  have hr : (r : ENat) = (p.1 : ENat) + (p.2 : ENat) := by rw [← hp']; push_cast; rfl
  exact hlt.trans_le (hr ▸ (add_le_add (hA p.1) (hB p.2)).trans (PowerSeries.le_order_mul _ _))

private lemma orderBound_substQ {R : Type*} [CommRing R] {Q : R⟦X⟧} {A : (R⟦X⟧)⟦X⟧}
    (hA : OrderBound A) : OrderBound (substQ Q A) := by
  intro r
  rw [coeff_substQ]
  exact (le_add_left (hA r)).trans (PowerSeries.le_order_mul _ _)

private lemma orderBound_qPoch_Z {R : Type*} [CommRing R] {a Q : R⟦X⟧}
    (ha : a.constantCoeff = 0) (n : ℕ) :
    OrderBound (qPoch (PowerSeries.C a * ZVar) (PowerSeries.C Q) n) := by
  induction n with
  | zero => simp [qPoch_zero, orderBound_one]
  | succ n ih =>
    rw [qPoch_succ]
    refine orderBound_mul ih (orderBound_sub orderBound_one ?_)
    have hmul : PowerSeries.C a * ZVar * PowerSeries.C Q ^ n = PowerSeries.C (a * Q ^ n) * ZVar := by
      rw [map_mul, map_pow]; ring
    rw [hmul]
    exact orderBound_C_mul_ZVar (by simp [ha])

private noncomputable def evalOne {R : Type*} [CommRing R] [TopologicalSpace R]
    (H : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  ∑' r : ℕ, H.coeff r

private lemma summable_of_orderBound {R : Type*} [CommRing R] [TopologicalSpace R]
    {H : (R⟦X⟧)⟦X⟧} (hH : OrderBound H) : Summable (fun r : ℕ => H.coeff r) := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro r hr
  have hlt : (n : ENat) < (r : ENat) := by norm_cast
  exact hlt.trans_le (hH r)

private lemma evalOne_C {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] (c : R⟦X⟧) :
    evalOne (PowerSeries.C c) = c := by
  unfold evalOne
  rw [tsum_eq_single 0]
  · simp
  · intro r hr; simp [PowerSeries.coeff_C, hr]

private lemma evalOne_one {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    evalOne (1 : (R⟦X⟧)⟦X⟧) = 1 := by
  simpa using evalOne_C (1 : R⟦X⟧)

private lemma evalOne_C_mul_ZVar {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : R⟦X⟧) : evalOne (PowerSeries.C c * ZVar) = c := by
  unfold evalOne
  rw [tsum_eq_single 1]
  · rw [coeff_C_mul_ZVar, if_pos rfl]
  · intro r hr; rw [coeff_C_mul_ZVar, if_neg hr]

private lemma evalOne_add {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {A B : (R⟦X⟧)⟦X⟧} (hA : OrderBound A) (hB : OrderBound B) :
    evalOne (A + B) = evalOne A + evalOne B := by
  unfold evalOne
  simp_rw [map_add]
  exact (summable_of_orderBound hA).tsum_add (summable_of_orderBound hB)

private lemma evalOne_sub {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {A B : (R⟦X⟧)⟦X⟧} (hA : OrderBound A) (hB : OrderBound B) :
    evalOne (A - B) = evalOne A - evalOne B := by
  unfold evalOne
  simp_rw [map_sub]
  exact (summable_of_orderBound hA).tsum_sub (summable_of_orderBound hB)

private lemma evalOne_mul {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {A B : (R⟦X⟧)⟦X⟧} (hA : OrderBound A) (hB : OrderBound B) :
    evalOne (A * B) = evalOne A * evalOne B := by
  unfold evalOne
  have sA := summable_of_orderBound hA
  have sB := summable_of_orderBound hB
  have sAB := summable_of_orderBound (orderBound_mul hA hB)
  have hprod : Summable fun p : ℕ × ℕ => A.coeff p.1 * B.coeff p.2 := by
    rw [WithPiTopology.summable_iff_summable_coeff]
    intro d
    refine summable_of_hasFiniteSupport <| ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).finite_toSet.subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    apply hp
    refine PowerSeries.coeff_of_lt_order _ ?_
    have hlt : (d : ENat) < (p.1 : ENat) + (p.2 : ENat) := by
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h1 | h2
      · norm_cast; omega
      · norm_cast; omega
    exact hlt.trans_le ((add_le_add (hA p.1) (hB p.2)).trans (PowerSeries.le_order_mul _ _))
  rw [sA.tsum_mul_tsum_eq_tsum_sum_antidiagonal sB hprod]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma evalOne_qPoch_Z {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {a Q : R⟦X⟧} (ha : a.constantCoeff = 0) (n : ℕ) :
    evalOne (qPoch (PowerSeries.C a * ZVar) (PowerSeries.C Q) n) = qPoch a Q n := by
  induction n with
  | zero => simp [qPoch_zero, evalOne_one]
  | succ n ih =>
    have hmul : PowerSeries.C a * ZVar * PowerSeries.C Q ^ n = PowerSeries.C (a * Q ^ n) * ZVar := by
      rw [map_mul, map_pow]; ring
    rw [qPoch_succ, hmul, evalOne_mul (orderBound_qPoch_Z ha n)
        (orderBound_sub orderBound_one (orderBound_C_mul_ZVar (by simp [ha]))),
      ih, evalOne_sub orderBound_one (orderBound_C_mul_ZVar (by simp [ha])),
      evalOne_one, evalOne_C_mul_ZVar, qPoch_succ]

/-- Infinite q-binomial theorem in `R⟦X⟧`. -/
private theorem qBinom_inf {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (a t Q : R⟦X⟧) (ht : t.constantCoeff = 0) (hQ : Q.constantCoeff = 0) :
    (qPochInf t Q) * (∑' r : ℕ, qPoch a Q r * psInv (qPoch Q Q r) * t ^ r) = qPochInf (a * t) Q := by
  let f : ℕ → R⟦X⟧ := fun r => qPoch a Q r * psInv (qPoch Q Q r) * t ^ r
  let F : (R⟦X⟧)⟦X⟧ := PowerSeries.mk f
  have hF_ord : OrderBound F := by
    intro r
    rw [PowerSeries.coeff_mk]
    exact (pow_order_ge ht r).trans (order_le_mul_left _ _)
  have hf_rec : ∀ m : ℕ, (1 - Q ^ (m + 1)) * f (m + 1) = t * (1 - a * Q ^ m) * f m := by
    intro m
    dsimp [f]
    have hq_ne : (qPoch Q Q (m + 1)).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ (m + 1)
    have hq_ne' : (qPoch Q Q m).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ m
    have hid : (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1)) = psInv (qPoch Q Q m) := by
      have hmul : qPoch Q Q (m + 1) = qPoch Q Q m * (1 - Q ^ (m + 1)) := by
        rw [qPoch_succ, ← pow_succ']
      calc (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))
          = psInv (qPoch Q Q m) * (qPoch Q Q m * (1 - Q ^ (m + 1))) * psInv (qPoch Q Q (m + 1)) := by
            rw [← mul_assoc (psInv (qPoch Q Q m)), mul_psInv_cancel hq_ne', one_mul]
        _ = psInv (qPoch Q Q m) * (qPoch Q Q (m + 1) * psInv (qPoch Q Q (m + 1))) := by
            rw [← hmul, mul_assoc]
        _ = psInv (qPoch Q Q m) := by rw [psInv_mul_cancel hq_ne, mul_one]
    calc (1 - Q ^ (m + 1)) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * t ^ (m + 1))
        = qPoch a Q (m + 1) * ((1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))) * t ^ (m + 1) := by ring
      _ = qPoch a Q (m + 1) * psInv (qPoch Q Q m) * t ^ (m + 1) := by rw [hid]
      _ = (qPoch a Q m * (1 - a * Q ^ m)) * psInv (qPoch Q Q m) * (t * t ^ m) := by
            rw [qPoch_succ, pow_succ']
      _ = t * (1 - a * Q ^ m) * (qPoch a Q m * psInv (qPoch Q Q m) * t ^ m) := by ring
  have hFeq : (1 - PowerSeries.C t * ZVar) * F = (1 - PowerSeries.C (a * t) * ZVar) * substQ Q F := by
    apply PowerSeries.ext
    intro r
    cases r with
    | zero =>
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, Finset.sum_singleton]
      simp [ZVar, coeff_substQ]
    | succ m =>
      have hl : ((1 - PowerSeries.C t * ZVar) * F).coeff (m + 1) = f (m + 1) - t * f m := by
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
        congr 1
        rw [show PowerSeries.C t * ZVar * F = PowerSeries.X * (PowerSeries.C t * F) by
          simp [ZVar]; ring]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      have hr : ((1 - PowerSeries.C (a * t) * ZVar) * substQ Q F).coeff (m + 1) =
          Q ^ (m + 1) * f (m + 1) - a * t * Q ^ m * f m := by
        rw [sub_mul, one_mul, map_sub, coeff_substQ, PowerSeries.coeff_mk]
        congr 1
        rw [show PowerSeries.C (a * t) * ZVar * substQ Q F =
          PowerSeries.X * (PowerSeries.C (a * t) * substQ Q F) by simp [ZVar]; ring]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_substQ, PowerSeries.coeff_mk]
        ring
      rw [hl, hr]
      have hf := hf_rec m
      calc f (m + 1) - t * f m
          = Q ^ (m + 1) * f (m + 1) + ((1 - Q ^ (m + 1)) * f (m + 1) - t * f m) := by ring
        _ = Q ^ (m + 1) * f (m + 1) + (t * (1 - a * Q ^ m) * f m - t * f m) := by rw [hf]
        _ = Q ^ (m + 1) * f (m + 1) - a * t * Q ^ m * f m := by ring
  have hiter : ∀ N : ℕ,
      qPoch (PowerSeries.C t * ZVar) (PowerSeries.C Q) N * F =
        qPoch (PowerSeries.C (a * t) * ZVar) (PowerSeries.C Q) N * substQ (Q ^ N) F := by
    intro N
    induction N with
    | zero => simp [qPoch_zero, substQ_one_left]
    | succ N ih =>
      have hsub := congrArg (substQ (Q ^ N)) hFeq
      rw [substQ_mul, substQ_mul, substQ_sub, substQ_sub, substQ_one, substQ_mul, substQ_mul,
        substQ_C, substQ_C, substQ_ZVar, substQ_substQ, ← pow_succ] at hsub
      have hr1 : 1 - PowerSeries.C t * (PowerSeries.C (Q ^ N) * ZVar) =
          1 - PowerSeries.C t * ZVar * (PowerSeries.C Q) ^ N := by
        rw [← map_pow]; ring
      have hr2 : 1 - PowerSeries.C (a * t) * (PowerSeries.C (Q ^ N) * ZVar) =
          1 - PowerSeries.C (a * t) * ZVar * (PowerSeries.C Q) ^ N := by
        rw [← map_pow]; ring
      rw [hr1, hr2] at hsub
      calc qPoch (PowerSeries.C t * ZVar) (PowerSeries.C Q) (N + 1) * F
          = (1 - PowerSeries.C t * ZVar * (PowerSeries.C Q) ^ N) *
              (qPoch (PowerSeries.C t * ZVar) (PowerSeries.C Q) N * F) := by
            rw [qPoch_succ]; ring
        _ = (1 - PowerSeries.C t * ZVar * (PowerSeries.C Q) ^ N) *
              (qPoch (PowerSeries.C (a * t) * ZVar) (PowerSeries.C Q) N * substQ (Q ^ N) F) := by
            rw [ih]
        _ = qPoch (PowerSeries.C (a * t) * ZVar) (PowerSeries.C Q) N *
              ((1 - PowerSeries.C t * ZVar * (PowerSeries.C Q) ^ N) * substQ (Q ^ N) F) := by ring
        _ = qPoch (PowerSeries.C (a * t) * ZVar) (PowerSeries.C Q) N *
              ((1 - PowerSeries.C (a * t) * ZVar * (PowerSeries.C Q) ^ N) * substQ (Q ^ (N + 1)) F) := by
            rw [hsub]
        _ = qPoch (PowerSeries.C (a * t) * ZVar) (PowerSeries.C Q) (N + 1) * substQ (Q ^ (N + 1)) F := by
            rw [qPoch_succ]; ring
  refine PowerSeries.ext fun n => ?_
  have hev := congrArg evalOne (hiter (n + 1))
  rw [evalOne_mul (orderBound_qPoch_Z ht (n + 1)) hF_ord,
      evalOne_mul (orderBound_qPoch_Z (by simp [ht]) (n + 1)) (orderBound_substQ hF_ord),
      evalOne_qPoch_Z ht (n + 1), evalOne_qPoch_Z (by simp [ht]) (n + 1)] at hev
  have hsub_tail : ((n + 1 : ℕ) : ENat) ≤ (evalOne (substQ (Q ^ (n + 1)) F) - 1).order := by
    refine le_order_of_forall_coeff_zero fun d hd => ?_
    rw [map_sub]
    unfold evalOne
    have hs : Summable fun r : ℕ => (substQ (Q ^ (n + 1)) F).coeff r :=
      summable_of_orderBound (orderBound_substQ hF_ord)
    rw [hs.map_tsum _ (WithPiTopology.continuous_coeff R d)]
    have hts : (∑' r : ℕ, ((substQ (Q ^ (n + 1)) F).coeff r).coeff d) = (1 : R⟦X⟧).coeff d := by
      rw [tsum_eq_single 0]
      · simp [F, f, qPoch_zero, psInv_one, PowerSeries.coeff_one]
      · intro r hr
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr
        refine PowerSeries.coeff_of_lt_order d ?_
        have h1 : (d : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast
        refine h1.trans_le ?_
        rw [coeff_substQ]
        have hq : ((n + 1 : ℕ) : ENat) ≤ ((Q ^ (n + 1)) ^ (r' + 1)).order := by
          rw [← pow_mul]
          refine (show ((n + 1 : ℕ) : ENat) ≤ (((n + 1) * (r' + 1) : ℕ) : ENat) by
            norm_cast; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r')).trans (pow_order_ge hQ _)
        exact hq.trans (order_le_mul_right _ _)
    rw [hts, sub_self]
  have hrhs_eq : (qPoch (a * t) Q (n + 1) * evalOne (substQ (Q ^ (n + 1)) F)).coeff n =
      (qPoch (a * t) Q (n + 1)).coeff n := by
    refine coeff_eq_coeff_of_order_gt n ?_
    have hd : qPoch (a * t) Q (n + 1) * evalOne (substQ (Q ^ (n + 1)) F) - qPoch (a * t) Q (n + 1) =
        qPoch (a * t) Q (n + 1) * (evalOne (substQ (Q ^ (n + 1)) F) - 1) := by ring
    rw [hd]
    have hlt : (n : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast; omega
    exact hlt.trans_le (hsub_tail.trans (order_le_mul_left _ _))
  have hlhs_eq : (qPochInf t Q * evalOne F).coeff n = (qPoch t Q (n + 1) * evalOne F).coeff n := by
    refine coeff_eq_coeff_of_order_gt n ?_
    have hd : qPochInf t Q * evalOne F - qPoch t Q (n + 1) * evalOne F =
        (qPochInf t Q - qPoch t Q (n + 1)) * evalOne F := by ring
    rw [hd]
    have hord : ((n + 1 : ℕ) : ENat) ≤ (qPochInf t Q - qPoch t Q (n + 1)).order :=
      le_order_of_forall_coeff_zero fun d hd' => by
        rw [map_sub, qPochInf_coeff_eq_qPoch_of_le t Q hQ (by omega : d ≤ n), sub_self]
    have hlt : (n : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast; omega
    exact hlt.trans_le (hord.trans (order_le_mul_right _ _))
  have hL : (evalOne F : R⟦X⟧) = ∑' r : ℕ, f r := by
    unfold evalOne; refine tsum_congr fun r => ?_; simp [F]
  rw [← hL, hlhs_eq]
  have := congrArg (PowerSeries.coeff (R := R) n) hev
  rw [hrhs_eq] at this
  rw [this, qPochInf_coeff_eq_qPoch (a * t) Q hQ n]

/-- Euler's first identity: `∑' r, t^r / (Q; Q)_r = 1 / (t; Q)_∞`. -/
private theorem euler_one {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (t Q : R⟦X⟧) (ht : t.constantCoeff = 0) (hQ : Q.constantCoeff = 0) :
    (∑' r : ℕ, psInv (qPoch Q Q r) * t ^ r) = psInv (qPochInf t Q) := by
  have h := qBinom_inf 0 t Q ht hQ
  have h0 : ∀ r : ℕ, qPoch (0 : R⟦X⟧) Q r = 1 := by
    intro r
    induction r with
    | zero => simp [qPoch_zero]
    | succ r ih => rw [qPoch_succ, ih]; ring
  have hinf0 : qPochInf (0 * t) Q = 1 := by
    simp only [zero_mul, qPochInf, zero_mul, sub_zero, tprod_one]
  simp_rw [h0, one_mul, hinf0] at h
  calc (∑' r : ℕ, psInv (qPoch Q Q r) * t ^ r)
      = (psInv (qPochInf t Q) * qPochInf t Q) * (∑' r : ℕ, psInv (qPoch Q Q r) * t ^ r) := by
        rw [mul_psInv_cancel (constantCoeff_qPochInf_ne_zero hQ (by rw [ht]; exact zero_ne_one)), one_mul]
    _ = psInv (qPochInf t Q) * (qPochInf t Q * ∑' r : ℕ, psInv (qPoch Q Q r) * t ^ r) := by rw [mul_assoc]
    _ = psInv (qPochInf t Q) := by rw [h, mul_one]

/-- Euler's second identity: `∑' r, (-1)^r * Q^(r*(r-1)/2) * u^r / (Q; Q)_r = (u; Q)_∞`. -/
private theorem euler_two {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (u Q : R⟦X⟧) (hu : u.constantCoeff = 0) (hQ : Q.constantCoeff = 0) :
    (∑' r : ℕ, (-1 : R⟦X⟧) ^ r * Q ^ (r * (r - 1) / 2) * psInv (qPoch Q Q r) * u ^ r) = qPochInf u Q := by
  let g : ℕ → R⟦X⟧ := fun r => (-1 : R⟦X⟧) ^ r * Q ^ (r * (r - 1) / 2) * psInv (qPoch Q Q r) * u ^ r
  let G : (R⟦X⟧)⟦X⟧ := PowerSeries.mk g
  have hG_ord : OrderBound G := by
    intro r
    rw [PowerSeries.coeff_mk]
    exact (pow_order_ge hu r).trans (order_le_mul_left _ _)
  have hg_rec : ∀ m : ℕ, (1 - Q ^ (m + 1)) * g (m + 1) = -u * Q ^ m * g m := by
    intro m
    dsimp [g]
    have hq_ne : (qPoch Q Q (m + 1)).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ (m + 1)
    have hq_ne' : (qPoch Q Q m).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ m
    have hid : (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1)) = psInv (qPoch Q Q m) := by
      have hmul : qPoch Q Q (m + 1) = qPoch Q Q m * (1 - Q ^ (m + 1)) := by
        rw [qPoch_succ, ← pow_succ']
      calc (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))
          = psInv (qPoch Q Q m) * (qPoch Q Q m * (1 - Q ^ (m + 1))) * psInv (qPoch Q Q (m + 1)) := by
            rw [← mul_assoc (psInv (qPoch Q Q m)), mul_psInv_cancel hq_ne', one_mul]
        _ = psInv (qPoch Q Q m) * (qPoch Q Q (m + 1) * psInv (qPoch Q Q (m + 1))) := by
            rw [← hmul, mul_assoc]
        _ = psInv (qPoch Q Q m) := by rw [psInv_mul_cancel hq_ne, mul_one]
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        have hdiv : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
        rw [show r + 1 + 1 = r + 2 from rfl, hdiv, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    calc (1 - Q ^ (m + 1)) * ((-1 : R⟦X⟧) ^ (m + 1) * Q ^ ((m + 1) * m / 2) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1))
        = (-1 : R⟦X⟧) ^ (m + 1) * Q ^ ((m + 1) * m / 2) *
            ((1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))) * u ^ (m + 1) := by ring
      _ = (-1 : R⟦X⟧) ^ (m + 1) * Q ^ (m * (m - 1) / 2 + m) * psInv (qPoch Q Q m) * u ^ (m + 1) := by
            rw [hid, htri]
      _ = -u * Q ^ m * ((-1 : R⟦X⟧) ^ m * Q ^ (m * (m - 1) / 2) * psInv (qPoch Q Q m) * u ^ m) := by
            rw [pow_succ (-1 : R⟦X⟧), pow_add Q, pow_succ u]; ring
  have hGeq : G = (1 - PowerSeries.C u * ZVar) * substQ Q G := by
    apply PowerSeries.ext
    intro r
    cases r with
    | zero =>
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [ZVar, coeff_substQ]
    | succ m =>
      have hr : ((1 - PowerSeries.C u * ZVar) * substQ Q G).coeff (m + 1) =
          Q ^ (m + 1) * g (m + 1) - u * Q ^ m * g m := by
        rw [sub_mul, one_mul, map_sub, coeff_substQ, PowerSeries.coeff_mk]
        congr 1
        rw [show PowerSeries.C u * ZVar * substQ Q G =
          PowerSeries.X * (PowerSeries.C u * substQ Q G) by simp [ZVar]; ring]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_substQ, PowerSeries.coeff_mk]
        ring
      rw [PowerSeries.coeff_mk, hr]
      have hg := hg_rec m
      calc g (m + 1)
          = Q ^ (m + 1) * g (m + 1) + (1 - Q ^ (m + 1)) * g (m + 1) := by ring
        _ = Q ^ (m + 1) * g (m + 1) + (-u * Q ^ m * g m) := by rw [hg]
        _ = Q ^ (m + 1) * g (m + 1) - u * Q ^ m * g m := by ring
  have hiter : ∀ N : ℕ, G = qPoch (PowerSeries.C u * ZVar) (PowerSeries.C Q) N * substQ (Q ^ N) G := by
    intro N
    induction N with
    | zero => simp [qPoch_zero, substQ_one_left]
    | succ N ih =>
      have hsub := congrArg (substQ (Q ^ N)) hGeq
      rw [substQ_mul, substQ_sub, substQ_one, substQ_mul, substQ_C, substQ_ZVar, substQ_substQ, ← pow_succ] at hsub
      have hr1 : 1 - PowerSeries.C u * (PowerSeries.C (Q ^ N) * ZVar) =
          1 - PowerSeries.C u * ZVar * (PowerSeries.C Q) ^ N := by
        rw [← map_pow]; ring
      rw [hr1] at hsub
      calc G = qPoch (PowerSeries.C u * ZVar) (PowerSeries.C Q) N * substQ (Q ^ N) G := ih
        _ = qPoch (PowerSeries.C u * ZVar) (PowerSeries.C Q) N *
              ((1 - PowerSeries.C u * ZVar * (PowerSeries.C Q) ^ N) * substQ (Q ^ (N + 1)) G) := by
            rw [← hsub]
        _ = qPoch (PowerSeries.C u * ZVar) (PowerSeries.C Q) (N + 1) * substQ (Q ^ (N + 1)) G := by
            rw [qPoch_succ]; ring
  refine PowerSeries.ext fun n => ?_
  have hev := congrArg evalOne (hiter (n + 1))
  rw [evalOne_mul (orderBound_qPoch_Z hu (n + 1)) (orderBound_substQ hG_ord),
      evalOne_qPoch_Z hu (n + 1)] at hev
  have hsub_tail : ((n + 1 : ℕ) : ENat) ≤ (evalOne (substQ (Q ^ (n + 1)) G) - 1).order := by
    refine le_order_of_forall_coeff_zero fun d hd => ?_
    rw [map_sub]
    unfold evalOne
    have hs : Summable fun r : ℕ => (substQ (Q ^ (n + 1)) G).coeff r :=
      summable_of_orderBound (orderBound_substQ hG_ord)
    rw [hs.map_tsum _ (WithPiTopology.continuous_coeff R d)]
    have hts : (∑' r : ℕ, ((substQ (Q ^ (n + 1)) G).coeff r).coeff d) = (1 : R⟦X⟧).coeff d := by
      rw [tsum_eq_single 0]
      · simp [G, g, qPoch_zero, psInv_one, PowerSeries.coeff_one]
      · intro r hr
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr
        refine PowerSeries.coeff_of_lt_order d ?_
        have h1 : (d : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast
        refine h1.trans_le ?_
        rw [coeff_substQ]
        have hq : ((n + 1 : ℕ) : ENat) ≤ ((Q ^ (n + 1)) ^ (r' + 1)).order := by
          rw [← pow_mul]
          refine (show ((n + 1 : ℕ) : ENat) ≤ (((n + 1) * (r' + 1) : ℕ) : ENat) by
            norm_cast; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r')).trans (pow_order_ge hQ _)
        exact hq.trans (order_le_mul_right _ _)
    rw [hts, sub_self]
  have hrhs_eq : (qPoch u Q (n + 1) * evalOne (substQ (Q ^ (n + 1)) G)).coeff n =
      (qPoch u Q (n + 1)).coeff n := by
    refine coeff_eq_coeff_of_order_gt n ?_
    have hd : qPoch u Q (n + 1) * evalOne (substQ (Q ^ (n + 1)) G) - qPoch u Q (n + 1) =
        qPoch u Q (n + 1) * (evalOne (substQ (Q ^ (n + 1)) G) - 1) := by ring
    rw [hd]
    have hlt : (n : ENat) < ((n + 1 : ℕ) : ENat) := by norm_cast; omega
    exact hlt.trans_le (hsub_tail.trans (order_le_mul_left _ _))
  have := congrArg (PowerSeries.coeff (R := R) n) hev
  rw [hrhs_eq] at this
  have hL : (evalOne G : R⟦X⟧) = ∑' r : ℕ, g r := by
    unfold evalOne; refine tsum_congr fun r => ?_; simp [G]
  rw [← hL, this, qPochInf_coeff_eq_qPoch u Q hQ n]

end EvalOneEngine

section Block1b_JTP_WQA

private lemma one_sub_mul_psInv_qPoch {R : Type*} [Field R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (m : ℕ) :
    (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1)) = psInv (qPoch Q Q m) := by
  have hq_ne : (qPoch Q Q (m + 1)).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ (m + 1)
  have hq_ne' : (qPoch Q Q m).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ m
  have hmul : qPoch Q Q (m + 1) = qPoch Q Q m * (1 - Q ^ (m + 1)) := by
    rw [qPoch_succ, ← pow_succ']
  calc (1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))
      = psInv (qPoch Q Q m) * (qPoch Q Q m * (1 - Q ^ (m + 1))) * psInv (qPoch Q Q (m + 1)) := by
        rw [← mul_assoc (psInv (qPoch Q Q m)), mul_psInv_cancel hq_ne', one_mul]
    _ = psInv (qPoch Q Q m) * (qPoch Q Q (m + 1) * psInv (qPoch Q Q (m + 1))) := by
        rw [← hmul, mul_assoc]
    _ = psInv (qPoch Q Q m) := by rw [psInv_mul_cancel hq_ne, mul_one]

private lemma tsum_coeff_eq_sum_of_order_ge {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hsum : Summable g) (d M : ℕ) (hd : d < M)
    (hg : ∀ s ≥ M, (M : ENat) ≤ (g s).order) :
    (∑' s : ℕ, g s).coeff d = ∑ s ∈ Finset.range M, (g s).coeff d := by
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff R d)]
  refine tsum_eq_sum fun s hs => ?_
  refine PowerSeries.coeff_of_lt_order d ?_
  have hsM : M ≤ s := Nat.not_lt.mp (Finset.mem_range.not.mp hs)
  have hdm : (d : ENat) < (M : ENat) := by norm_cast
  exact hdm.trans_le (hg s hsM)

private lemma coeff_psInv_eq_of_sub_order_gt {R : Type*} [Field R] {A B : R⟦X⟧}
    (hA : A.constantCoeff ≠ 0) (hB : B.constantCoeff ≠ 0) (d : ℕ)
    (h : (d : ENat) < (A - B).order) : (psInv A).coeff d = (psInv B).coeff d := by
  have hdiff : psInv A - psInv B = - (psInv A * (A - B) * psInv B) := by
    calc psInv A - psInv B
        = psInv A * (1 - A * psInv B) := by
          rw [mul_sub, mul_one, ← mul_assoc, mul_psInv_cancel hA, one_mul]
      _ = psInv A * (B * psInv B - A * psInv B) := by rw [psInv_mul_cancel hB]
      _ = - (psInv A * (A - B) * psInv B) := by ring
  refine coeff_eq_coeff_of_order_gt d ?_
  rw [hdiff, PowerSeries.order_neg]
  exact h.trans_le ((order_le_mul_left (psInv A) (A - B)).trans (order_le_mul_right _ _))

private noncomputable def durfeeTerm {R : Type*} [Field R] (Q : R⟦X⟧) (s n : ℕ) : R⟦X⟧ :=
  Q ^ (s * (s + n)) * psInv (qPoch Q Q (s + n)) * psInv (qPoch Q Q s)

private noncomputable def durfeeRem {R : Type*} [Field R] (Q : R⟦X⟧) (s n : ℕ) : R⟦X⟧ :=
  Q ^ ((s + 1) * (s + n + 1)) * psInv (qPoch Q Q (s + n + 1)) * psInv (qPoch Q Q s)

private lemma summable_durfeeTerm {R : Type*} [Field R] [TopologicalSpace R]
    {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (n : ℕ) :
    Summable fun s : ℕ => durfeeTerm Q s n := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
  intro s hs
  have hsm : m < s * (s + n) := by
    have h1 : m < s := by omega
    have h2 : s ≤ s * (s + n) := Nat.le_mul_of_pos_right s (by omega)
    exact lt_of_lt_of_le h1 h2
  have hlt : (m : ENat) < ((s * (s + n) : ℕ) : ENat) := by norm_cast
  exact hlt.trans_le ((pow_order_ge hQ _).trans
    ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))

private noncomputable def durfeeRect {R : Type*} [Field R] [TopologicalSpace R]
    (Q : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  ∑' s : ℕ, durfeeTerm Q s n

private lemma durfee_tel_zero {R : Type*} [Field R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (n : ℕ) :
    durfeeTerm Q 0 n - durfeeTerm Q 0 (n + 1) = - durfeeRem Q 0 n := by
  simp only [durfeeTerm, durfeeRem, zero_mul, pow_zero, one_mul, zero_add, qPoch_zero, psInv_one,
    mul_one]
  rw [← one_sub_mul_psInv_qPoch hQ n]
  ring

private lemma durfee_tel_succ {R : Type*} [Field R] {Q : R⟦X⟧}
    (hQ : Q.constantCoeff = 0) (s n : ℕ) :
    durfeeTerm Q (s + 1) n - durfeeTerm Q (s + 1) (n + 1) =
      durfeeRem Q s n - durfeeRem Q (s + 1) n := by
  unfold durfeeTerm durfeeRem
  have h1 : s + 1 + n = s + n + 1 := by omega
  have h2 : s + 1 + (n + 1) = s + n + 2 := by omega
  have h5 : s + n + 1 + 1 = s + n + 2 := by omega
  have h6 : s + 1 + n + 1 = s + n + 2 := by omega
  have h3 : (s + 1 + 1) * (s + n + 2) = (s + 1) * (s + n + 1) + (s + n + 1) + (s + 2) := by ring
  have h4 : (s + 1) * (s + n + 2) = (s + 1) * (s + n + 1) + (s + 1) := by ring
  have hp1 : psInv (qPoch Q Q (s + n + 1)) = (1 - Q ^ (s + n + 2)) * psInv (qPoch Q Q (s + n + 2)) :=
    (one_sub_mul_psInv_qPoch hQ (s + n + 1)).symm
  have hp2 : psInv (qPoch Q Q s) = (1 - Q ^ (s + 1)) * psInv (qPoch Q Q (s + 1)) :=
    (one_sub_mul_psInv_qPoch hQ s).symm
  rw [h1, h2, h5, hp1, hp2, h3, h4, pow_add, pow_add, pow_add]
  ring

private lemma durfeeRect_succ {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (n : ℕ) :
    durfeeRect Q n = durfeeRect Q (n + 1) := by
  refine PowerSeries.ext fun d => ?_
  have hM : ∀ N s : ℕ, N ≤ s → (N : ENat) ≤ (durfeeTerm Q s n).order := by
    intro N s hs
    have hsm : N ≤ s * (s + n) := by
      cases s with
      | zero => simp at hs; simp [hs]
      | succ s' => exact le_trans hs (Nat.le_mul_of_pos_right _ (by omega))
    exact (show (N : ENat) ≤ ((s * (s + n) : ℕ) : ENat) by norm_cast).trans
      ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
  have hM1 : ∀ N s : ℕ, N ≤ s → (N : ENat) ≤ (durfeeTerm Q s (n + 1)).order := by
    intro N s hs
    have hsm : N ≤ s * (s + (n + 1)) := le_trans hs (Nat.le_mul_of_pos_right s (by omega))
    exact (show (N : ENat) ≤ ((s * (s + (n + 1)) : ℕ) : ENat) by norm_cast).trans
      ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
  unfold durfeeRect
  rw [tsum_coeff_eq_sum_of_order_ge (summable_durfeeTerm hQ n) d (d + 1) (by omega) (hM (d + 1)),
    tsum_coeff_eq_sum_of_order_ge (summable_durfeeTerm hQ (n + 1)) d (d + 1) (by omega) (hM1 (d + 1))]
  have htel : ∀ N : ℕ, ∑ s ∈ Finset.range (N + 1), (durfeeTerm Q s n - durfeeTerm Q s (n + 1)) =
      - durfeeRem Q N n := by
    intro N
    induction N with
    | zero => simpa using durfee_tel_zero hQ n
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, durfee_tel_succ hQ N n]; ring
  rw [← sub_eq_zero, ← map_sum, ← map_sum, ← map_sub, ← Finset.sum_sub_distrib, htel d]
  refine PowerSeries.coeff_of_lt_order d ?_
  rw [PowerSeries.order_neg]
  have hlt : (d : ENat) < (((d + 1) * (d + n + 1) : ℕ) : ENat) := by
    norm_cast; exact Nat.lt_of_lt_of_le (by omega : d < d + 1) (Nat.le_mul_of_pos_right _ (by omega))
  exact hlt.trans_le ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))

private lemma durfeeRect_eq_psInv_qPochInf {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    {Q : R⟦X⟧} (hQ : Q.constantCoeff = 0) (n : ℕ) :
    durfeeRect Q n = psInv (qPochInf Q Q) := by
  have hconst : ∀ m : ℕ, durfeeRect Q m = durfeeRect Q 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← durfeeRect_succ hQ m, ih]
  rw [hconst n]
  refine PowerSeries.ext fun d => ?_
  rw [← hconst (d + 1)]
  have hM : ∀ s ≥ d + 1, (d + 1 : ENat) ≤ (durfeeTerm Q s (d + 1)).order := by
    intro s hs
    have hsm : d + 1 ≤ s * (s + (d + 1)) := le_trans hs (Nat.le_mul_of_pos_right s (by omega))
    exact (show ((d + 1 : ℕ) : ENat) ≤ ((s * (s + (d + 1)) : ℕ) : ENat) by norm_cast).trans
      ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
  unfold durfeeRect
  rw [tsum_coeff_eq_sum_of_order_ge (summable_durfeeTerm hQ (d + 1)) d (d + 1) (by omega) hM]
  have hsum_single : ∑ s ∈ Finset.range (d + 1), (durfeeTerm Q s (d + 1)).coeff d =
      (durfeeTerm Q 0 (d + 1)).coeff d := by
    rw [Finset.sum_eq_single 0]
    · intro s _ hs0
      refine PowerSeries.coeff_of_lt_order d ?_
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hlt : d < s * (s + (d + 1)) := by
        calc d < d + 1 := by omega
          _ ≤ s + (d + 1) := by omega
          _ ≤ s * (s + (d + 1)) := Nat.le_mul_of_pos_left _ hs1
      exact (show (d : ENat) < ((s * (s + (d + 1)) : ℕ) : ENat) by norm_cast).trans_le
        ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
    · simp
  rw [hsum_single]
  simp only [durfeeTerm, zero_mul, pow_zero, one_mul, zero_add, qPoch_zero, psInv_one, mul_one]
  refine coeff_psInv_eq_of_sub_order_gt (constantCoeff_qPoch_self_ne_zero hQ (d + 1))
    (constantCoeff_qPochInf_ne_zero hQ (by rw [hQ]; exact zero_ne_one)) d ?_
  refine lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat)) ?_
  refine le_order_of_forall_coeff_zero fun k hk => ?_
  rw [map_sub, qPochInf_coeff_eq_qPoch_of_le Q Q hQ (by omega : k ≤ d), sub_self]

/-- Jacobi's triple product identity in `R⟦X⟧`. -/
private theorem jacobi_triple_product {R : Type*} [Field R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {z w Q : R⟦X⟧}
    (hz : z.constantCoeff = 0) (hw : w.constantCoeff = 0) (hQ : Q.constantCoeff = 0)
    (hzw : z * w = Q) :
    qPochInf Q Q * qPochInf z Q * qPochInf w Q =
      (∑' n : ℕ, (-1 : R⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * z ^ n) +
      (∑' n : ℕ, (-1 : R⟦X⟧) ^ (n + 1) * Q ^ ((n + 1) * n / 2) * w ^ (n + 1)) := by
  let tz : ℕ → R⟦X⟧ := fun k => (-1 : R⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) * z ^ k
  let tw : ℕ → R⟦X⟧ := fun m => (-1 : R⟦X⟧) ^ m * Q ^ (m * (m - 1) / 2) * psInv (qPoch Q Q m) * w ^ m
  have htz_ord : ∀ k : ℕ, (k : ENat) ≤ (tz k).order := fun k =>
    (pow_order_ge hz k).trans (order_le_mul_left _ _)
  have htw_ord : ∀ m : ℕ, (m : ENat) ≤ (tw m).order := fun m =>
    (pow_order_ge hw m).trans (order_le_mul_left _ _)
  have hsz : Summable tz := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk; exact (by norm_cast : (m : ENat) < (k : ENat)).trans_le (htz_ord k)
  have hsw : Summable tw := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk; exact (by norm_cast : (m : ENat) < (k : ENat)).trans_le (htw_ord k)
  let tpos : ℕ → R⟦X⟧ := fun n => (-1 : R⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * z ^ n
  let tneg : ℕ → R⟦X⟧ := fun n => (-1 : R⟦X⟧) ^ (n + 1) * Q ^ ((n + 1) * n / 2) * w ^ (n + 1)
  have hpos_ord : ∀ n : ℕ, (n : ENat) ≤ (tpos n).order := fun n =>
    (pow_order_ge hz n).trans (order_le_mul_left _ _)
  have hneg_ord : ∀ n : ℕ, (n : ENat) ≤ (tneg n).order := fun n =>
    (show (n : ENat) ≤ ((n + 1 : ℕ) : ENat) by norm_cast; omega).trans
      ((pow_order_ge hw (n + 1)).trans (order_le_mul_left _ _))
  have hspos : Summable tpos := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk; exact (by norm_cast : (m : ENat) < (k : ENat)).trans_le (hpos_ord k)
  have hsneg : Summable tneg := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk; exact (by norm_cast : (m : ENat) < (k : ENat)).trans_le (hneg_ord k)
  have hprod_eq : qPochInf z Q * qPochInf w Q =
      psInv (qPochInf Q Q) * ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n)) := by
    refine PowerSeries.ext fun d => ?_
    have hL : (qPochInf z Q * qPochInf w Q).coeff d =
        ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), (tz k * tw m).coeff d := by
      have htrunc : qPochInf z Q * qPochInf w Q -
          (∑ k ∈ Finset.range (d + 1), tz k) * (∑ m ∈ Finset.range (d + 1), tw m) =
          (qPochInf z Q - ∑ k ∈ Finset.range (d + 1), tz k) * qPochInf w Q +
            (∑ k ∈ Finset.range (d + 1), tz k) * (qPochInf w Q - ∑ m ∈ Finset.range (d + 1), tw m) := by
        ring
      have hcoeff_eq : (qPochInf z Q * qPochInf w Q).coeff d =
          ((∑ k ∈ Finset.range (d + 1), tz k) * (∑ m ∈ Finset.range (d + 1), tw m)).coeff d := by
        refine coeff_eq_coeff_of_order_gt d ?_
        rw [htrunc]
        have h1 : (d : ENat) < (qPochInf z Q - ∑ k ∈ Finset.range (d + 1), tz k).order := by
          refine lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat)) ?_
          refine le_order_of_forall_coeff_zero fun r hr => ?_
          rw [map_sub, ← euler_two z Q hz hQ]
          change (∑' k : ℕ, tz k).coeff r - (∑ k ∈ Finset.range (d + 1), tz k).coeff r = 0
          rw [tsum_coeff_eq_sum_of_order_ge hsz r (d + 1) hr (fun s hs =>
            (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (htz_ord s)),
            ← map_sum, sub_self]
        have h2 : (d : ENat) < (qPochInf w Q - ∑ m ∈ Finset.range (d + 1), tw m).order := by
          refine lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat)) ?_
          refine le_order_of_forall_coeff_zero fun r hr => ?_
          rw [map_sub, ← euler_two w Q hw hQ]
          change (∑' m : ℕ, tw m).coeff r - (∑ m ∈ Finset.range (d + 1), tw m).coeff r = 0
          rw [tsum_coeff_eq_sum_of_order_ge hsw r (d + 1) hr (fun s hs =>
            (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (htw_ord s)),
            ← map_sum, sub_self]
        exact (lt_min (h1.trans_le (order_le_mul_right _ _)) (h2.trans_le (order_le_mul_left _ _))).trans_le
          (PowerSeries.min_order_le_order_add _ _)
      rw [hcoeff_eq, Finset.sum_mul, Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _]
      simp [map_sum]
    have hR : (psInv (qPochInf Q Q) * ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n))).coeff d =
        (∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          (tpos n * durfeeTerm Q m n).coeff d) +
        (∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          (tneg n * durfeeTerm Q k (n + 1)).coeff d) := by
      have hp_trunc : (psInv (qPochInf Q Q) * ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n))).coeff d =
          ((∑ n ∈ Finset.range (d + 1), tpos n * durfeeRect Q n) +
            (∑ n ∈ Finset.range (d + 1), tneg n * durfeeRect Q (n + 1))).coeff d := by
        have hsum_d : ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n)).coeff d =
            ((∑ n ∈ Finset.range (d + 1), tpos n) + (∑ n ∈ Finset.range (d + 1), tneg n)).coeff d := by
          rw [map_add, map_add,
            tsum_coeff_eq_sum_of_order_ge hspos d (d + 1) (by omega)
              (fun s hs => (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (hpos_ord s)),
            tsum_coeff_eq_sum_of_order_ge hsneg d (d + 1) (by omega)
              (fun s hs => (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (hneg_ord s)),
            ← map_sum, ← map_sum]
        have hmul_c : ∀ A B : R⟦X⟧, (∀ r ≤ d, A.coeff r = B.coeff r) →
            (psInv (qPochInf Q Q) * A).coeff d = (psInv (qPochInf Q Q) * B).coeff d := by
          intro A B hAB
          refine coeff_eq_coeff_of_order_gt d ?_
          rw [show psInv (qPochInf Q Q) * A - psInv (qPochInf Q Q) * B =
            psInv (qPochInf Q Q) * (A - B) by ring]
          have hord : ((d + 1 : ℕ) : ENat) ≤ (A - B).order :=
            le_order_of_forall_coeff_zero fun r hr => by rw [map_sub, hAB r (by omega), sub_self]
          exact (lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat)) hord).trans_le
            (order_le_mul_left _ _)
        rw [hmul_c ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n))
            ((∑ n ∈ Finset.range (d + 1), tpos n) + (∑ n ∈ Finset.range (d + 1), tneg n)) ?_]
        · simp_rw [durfeeRect_eq_psInv_qPochInf hQ]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, mul_comm _ (psInv (qPochInf Q Q))]
        · intro r hr
          rw [map_add, map_add,
            tsum_coeff_eq_sum_of_order_ge hspos r (d + 1) (by omega)
              (fun s hs => (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (hpos_ord s)),
            tsum_coeff_eq_sum_of_order_ge hsneg r (d + 1) (by omega)
              (fun s hs => (by norm_cast : ((d + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (hneg_ord s)),
            ← map_sum, ← map_sum]
      rw [hp_trunc, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hd_m : ∀ m ≥ d + 1, ((d + 1 : ℕ) : ENat) ≤ (durfeeTerm Q m n).order := fun m hm =>
          (show ((d + 1 : ℕ) : ENat) ≤ ((m * (m + n) : ℕ) : ENat) by
            norm_cast; exact le_trans hm (Nat.le_mul_of_pos_right _ (by omega))).trans
            ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
        have hsub : tpos n * durfeeRect Q n -
            tpos n * ∑ m ∈ Finset.range (d + 1), durfeeTerm Q m n =
            tpos n * (durfeeRect Q n - ∑ m ∈ Finset.range (d + 1), durfeeTerm Q m n) := by ring
        have heq : (tpos n * durfeeRect Q n).coeff d =
            (tpos n * ∑ m ∈ Finset.range (d + 1), durfeeTerm Q m n).coeff d := by
          refine coeff_eq_coeff_of_order_gt d ?_
          rw [hsub]
          refine (lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat))
            (le_order_of_forall_coeff_zero fun r hr => ?_)).trans_le (order_le_mul_left _ _)
          rw [map_sub]
          unfold durfeeRect
          rw [tsum_coeff_eq_sum_of_order_ge (summable_durfeeTerm hQ n) r (d + 1) hr hd_m,
            ← map_sum, sub_self]
        rw [heq, Finset.mul_sum, map_sum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hd_m : ∀ k ≥ d + 1, ((d + 1 : ℕ) : ENat) ≤ (durfeeTerm Q k (n + 1)).order := fun k hk =>
          (show ((d + 1 : ℕ) : ENat) ≤ ((k * (k + (n + 1)) : ℕ) : ENat) by
            norm_cast; exact le_trans hk (Nat.le_mul_of_pos_right _ (by omega))).trans
            ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
        have hsub : tneg n * durfeeRect Q (n + 1) -
            tneg n * ∑ k ∈ Finset.range (d + 1), durfeeTerm Q k (n + 1) =
            tneg n * (durfeeRect Q (n + 1) - ∑ k ∈ Finset.range (d + 1), durfeeTerm Q k (n + 1)) := by ring
        have heq : (tneg n * durfeeRect Q (n + 1)).coeff d =
            (tneg n * ∑ k ∈ Finset.range (d + 1), durfeeTerm Q k (n + 1)).coeff d := by
          refine coeff_eq_coeff_of_order_gt d ?_
          rw [hsub]
          refine (lt_of_lt_of_le (by norm_cast; omega : (d : ENat) < ((d + 1 : ℕ) : ENat))
            (le_order_of_forall_coeff_zero fun r hr => ?_)).trans_le (order_le_mul_left _ _)
          rw [map_sub]
          unfold durfeeRect
          rw [tsum_coeff_eq_sum_of_order_ge (summable_durfeeTerm hQ (n + 1)) r (d + 1) hr hd_m,
            ← map_sum, sub_self]
        rw [heq, Finset.mul_sum, map_sum]
    have htri_add : ∀ a b : ℕ, (a + b) * (a + b - 1) / 2 + b * (b - 1) / 2 + b =
        a * (a - 1) / 2 + b * (b + a) := by
      intro a b
      have h_even : ∀ x : ℕ, 2 ∣ x * (x - 1) := fun x => Nat.even_mul_pred_self x |>.two_dvd
      have hz : ∀ x : ℕ, 2 * ((x * (x - 1) / 2 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
        intro x
        cases x with
        | zero => simp
        | succ x' =>
          have hn := Nat.mul_div_cancel' (h_even (x' + 1))
          rw [Nat.add_sub_cancel] at hn ⊢
          have hn' : (2 : ℤ) * (((x' + 1) * x' / 2 : ℕ) : ℤ) = ((x' + 1 : ℕ) : ℤ) * (x' : ℤ) := by
            exact_mod_cast hn
          push_cast at hn' ⊢
          linarith
      have h2_eq : (2 : ℤ) * ((((a + b) * (a + b - 1) / 2 + b * (b - 1) / 2 + b : ℕ) : ℤ)) =
          (2 : ℤ) * (((a * (a - 1) / 2 + b * (b + a) : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, mul_add, mul_add, mul_add,
          hz (a + b), hz b, hz a]
        push_cast
        ring
      exact_mod_cast (by linarith : (((a + b) * (a + b - 1) / 2 + b * (b - 1) / 2 + b : ℕ) : ℤ) =
        ((a * (a - 1) / 2 + b * (b + a) : ℕ) : ℤ))
    have hsplit_pos : ∀ k m : ℕ, m ≤ k →
        tz k * tw m = tpos (k - m) * durfeeTerm Q m (k - m) := by
      intro k m hmk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hmk
      dsimp only [tz, tw, tpos, durfeeTerm]
      have hmn : n + m - m = n := by omega
      rw [hmn]
      have hzw_m : z ^ (n + m) * w ^ m = Q ^ m * z ^ n := by
        calc z ^ (n + m) * w ^ m = (z * w) ^ m * z ^ n := by rw [pow_add, mul_pow]; ring
          _ = Q ^ m * z ^ n := by rw [hzw]
      have hexp : (n + m) * (n + m - 1) / 2 + m * (m - 1) / 2 + m =
          n * (n - 1) / 2 + m * (m + n) := htri_add n m
      have hsign : (-1 : R⟦X⟧) ^ (n + m) * (-1 : R⟦X⟧) ^ m = (-1 : R⟦X⟧) ^ n := by
        rw [← pow_add]
        calc (-1 : R⟦X⟧) ^ (n + m + m) = (-1 : R⟦X⟧) ^ (n + 2 * m) := by ring_nf
          _ = (-1 : R⟦X⟧) ^ n * ((-1 : R⟦X⟧) ^ 2) ^ m := by rw [pow_add, pow_mul]
          _ = (-1 : R⟦X⟧) ^ n := by norm_num
      calc (-1 : R⟦X⟧) ^ (n + m) * Q ^ ((n + m) * (n + m - 1) / 2) * psInv (qPoch Q Q (n + m)) * z ^ (n + m) *
            ((-1 : R⟦X⟧) ^ m * Q ^ (m * (m - 1) / 2) * psInv (qPoch Q Q m) * w ^ m)
          = ((-1 : R⟦X⟧) ^ (n + m) * (-1 : R⟦X⟧) ^ m) *
              (Q ^ ((n + m) * (n + m - 1) / 2) * Q ^ (m * (m - 1) / 2)) *
              (z ^ (n + m) * w ^ m) * (psInv (qPoch Q Q (n + m)) * psInv (qPoch Q Q m)) := by ring
        _ = (-1 : R⟦X⟧) ^ n * (Q ^ ((n + m) * (n + m - 1) / 2 + m * (m - 1) / 2 + m)) * z ^ n *
              (psInv (qPoch Q Q (n + m)) * psInv (qPoch Q Q m)) := by
            rw [hsign, hzw_m]
            calc (-1 : R⟦X⟧) ^ n * (Q ^ ((n + m) * (n + m - 1) / 2) * Q ^ (m * (m - 1) / 2)) *
                  (Q ^ m * z ^ n) * (psInv (qPoch Q Q (n + m)) * psInv (qPoch Q Q m))
                = (-1 : R⟦X⟧) ^ n * (Q ^ ((n + m) * (n + m - 1) / 2) * Q ^ (m * (m - 1) / 2) * Q ^ m) *
                    z ^ n * (psInv (qPoch Q Q (n + m)) * psInv (qPoch Q Q m)) := by ring
              _ = _ := by rw [← pow_add, ← pow_add]
        _ = (-1 : R⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * z ^ n *
              (Q ^ (m * (m + n)) * psInv (qPoch Q Q (m + n)) * psInv (qPoch Q Q m)) := by
            rw [hexp, pow_add, show n + m = m + n by omega]; ring
    have hsplit_neg : ∀ k m : ℕ, k < m →
        tz k * tw m = tneg (m - k - 1) * durfeeTerm Q k (m - k) := by
      intro k m hkm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkm)
      have hkn : k + 1 + n = n + 1 + k := by omega
      have hsub1 : k + 1 + n - k - 1 = n := by omega
      have hsub2 : k + 1 + n - k = n + 1 := by omega
      rw [hsub1, hsub2]
      dsimp only [tz, tw, tneg, durfeeTerm]
      have hzw_k : z ^ k * w ^ (k + 1 + n) = Q ^ k * w ^ (n + 1) := by
        calc z ^ k * w ^ (k + 1 + n) = (z * w) ^ k * w ^ (n + 1) := by
              rw [show k + 1 + n = k + (n + 1) by omega, pow_add, mul_pow]; ring
          _ = Q ^ k * w ^ (n + 1) := by rw [hzw]
      have hexp : k * (k - 1) / 2 + (k + 1 + n) * (k + 1 + n - 1) / 2 + k =
          (n + 1) * n / 2 + k * (k + (n + 1)) := by
        have htri := htri_add (n + 1) k
        rw [show n + 1 + k = k + 1 + n by omega, show n + 1 - 1 = n by omega,
          show k + (n + 1) = k + (n + 1) by rfl] at htri
        linarith
      have hsign : (-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ (k + 1 + n) = (-1 : R⟦X⟧) ^ (n + 1) := by
        rw [← pow_add]
        calc (-1 : R⟦X⟧) ^ (k + (k + 1 + n)) = (-1 : R⟦X⟧) ^ (n + 1 + 2 * k) := by ring_nf
          _ = (-1 : R⟦X⟧) ^ (n + 1) * ((-1 : R⟦X⟧) ^ 2) ^ k := by rw [pow_add, pow_mul]
          _ = (-1 : R⟦X⟧) ^ (n + 1) := by norm_num
      calc (-1 : R⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) * z ^ k *
            ((-1 : R⟦X⟧) ^ (k + 1 + n) * Q ^ ((k + 1 + n) * (k + 1 + n - 1) / 2) *
              psInv (qPoch Q Q (k + 1 + n)) * w ^ (k + 1 + n))
          = ((-1 : R⟦X⟧) ^ k * (-1 : R⟦X⟧) ^ (k + 1 + n)) *
              (Q ^ (k * (k - 1) / 2) * Q ^ ((k + 1 + n) * (k + 1 + n - 1) / 2)) *
              (z ^ k * w ^ (k + 1 + n)) * (psInv (qPoch Q Q k) * psInv (qPoch Q Q (k + 1 + n))) := by ring
        _ = (-1 : R⟦X⟧) ^ (n + 1) *
              Q ^ (k * (k - 1) / 2 + (k + 1 + n) * (k + 1 + n - 1) / 2 + k) * w ^ (n + 1) *
              (psInv (qPoch Q Q (k + (n + 1))) * psInv (qPoch Q Q k)) := by
            rw [hsign, hzw_k]
            calc (-1 : R⟦X⟧) ^ (n + 1) * (Q ^ (k * (k - 1) / 2) * Q ^ ((k + 1 + n) * (k + 1 + n - 1) / 2)) *
                  (Q ^ k * w ^ (n + 1)) * (psInv (qPoch Q Q k) * psInv (qPoch Q Q (k + 1 + n)))
                = (-1 : R⟦X⟧) ^ (n + 1) *
                    (Q ^ (k * (k - 1) / 2) * Q ^ ((k + 1 + n) * (k + 1 + n - 1) / 2) * Q ^ k) *
                    w ^ (n + 1) * (psInv (qPoch Q Q (k + (n + 1))) * psInv (qPoch Q Q k)) := by
                  rw [show k + 1 + n = k + (n + 1) by omega]; ring
              _ = _ := by rw [← pow_add, ← pow_add]
        _ = (-1 : R⟦X⟧) ^ (n + 1) * Q ^ ((n + 1) * n / 2) * w ^ (n + 1) *
              (Q ^ (k * (k + (n + 1))) * psInv (qPoch Q Q (k + (n + 1))) * psInv (qPoch Q Q k)) := by
            rw [hexp, pow_add]; ring
    -- Compare finite sums via splitting `range (d + 1) ×ˢ range (d + 1)` cleanly:
    have hsplit_sum :
        ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), (tz k * tw m).coeff d =
        (∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          (tpos n * durfeeTerm Q m n).coeff d) +
        (∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          (tneg n * durfeeTerm Q k (n + 1)).coeff d) := by
      let S := (Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))
      let S1 := S.filter (fun p : ℕ × ℕ => p.1 + p.2 < d + 1)
      let S2 := S.filter (fun p : ℕ × ℕ => p.1 + p.2 < d)
      have hS : ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), (tz k * tw m).coeff d =
          ∑ p ∈ S, (tz p.1 * tw p.2).coeff d :=
        (Finset.sum_product' (Finset.range (d + 1)) (Finset.range (d + 1))
          (fun k m => (tz k * tw m).coeff d)).symm
      have hS1_sub : S1 ⊆ S := Finset.filter_subset _ _
      have hS2_sub : S2 ⊆ S := Finset.filter_subset _ _
      have hS1 : ∑ n ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          (tpos n * durfeeTerm Q m n).coeff d =
          ∑ p ∈ S1, (tpos p.1 * durfeeTerm Q p.2 p.1).coeff d := by
        rw [← Finset.sum_product']
        change ∑ p ∈ S, (tpos p.1 * durfeeTerm Q p.2 p.1).coeff d = _
        symm
        refine Finset.sum_subset hS1_sub fun p hp hp1 => ?_
        have hge : d + 1 ≤ p.1 + p.2 := by
          simp only [Finset.mem_filter, not_and, not_lt, S1] at hp1
          exact hp1 hp
        refine PowerSeries.coeff_of_lt_order d ?_
        have hlt : (d : ENat) < ((p.1 + p.2 : ℕ) : ENat) := by norm_cast
        have hord1 : (p.1 : ENat) ≤ (tpos p.1).order := hpos_ord p.1
        have hord2 : (p.2 : ENat) ≤ (durfeeTerm Q p.2 p.1).order := by
          have hpm : p.2 ≤ p.2 * (p.2 + p.1) := by
            cases p.2 with
            | zero => simp
            | succ r => exact Nat.le_mul_of_pos_right _ (by omega)
          exact (show (p.2 : ENat) ≤ ((p.2 * (p.2 + p.1) : ℕ) : ENat) by norm_cast).trans
            ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
        have hadd : ((p.1 + p.2 : ℕ) : ENat) = (p.1 : ENat) + (p.2 : ENat) := by push_cast; rfl
        exact hlt.trans_le (hadd ▸ (add_le_add hord1 hord2).trans (PowerSeries.le_order_mul _ _))
      have hS2 : ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          (tneg n * durfeeTerm Q k (n + 1)).coeff d =
          ∑ p ∈ S2, (tneg p.1 * durfeeTerm Q p.2 (p.1 + 1)).coeff d := by
        rw [← Finset.sum_product']
        change ∑ p ∈ S, (tneg p.1 * durfeeTerm Q p.2 (p.1 + 1)).coeff d = _
        symm
        refine Finset.sum_subset hS2_sub fun p hp hp2 => ?_
        have hge : d ≤ p.1 + p.2 := by
          simp only [Finset.mem_filter, not_and, not_lt, S2] at hp2
          exact hp2 hp
        refine PowerSeries.coeff_of_lt_order d ?_
        have hlt : (d : ENat) < ((p.1 + 1 + p.2 : ℕ) : ENat) := by norm_cast; omega
        have hord1 : ((p.1 + 1 : ℕ) : ENat) ≤ (tneg p.1).order :=
          (pow_order_ge hw (p.1 + 1)).trans (order_le_mul_left _ _)
        have hord2 : (p.2 : ENat) ≤ (durfeeTerm Q p.2 (p.1 + 1)).order := by
          have hpm : p.2 ≤ p.2 * (p.2 + (p.1 + 1)) := by
            cases p.2 with
            | zero => simp
            | succ r => exact Nat.le_mul_of_pos_right _ (by omega)
          exact (show (p.2 : ENat) ≤ ((p.2 * (p.2 + (p.1 + 1)) : ℕ) : ENat) by norm_cast).trans
            ((pow_order_ge hQ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _)))
        have hadd : ((p.1 + 1 + p.2 : ℕ) : ENat) = ((p.1 + 1 : ℕ) : ENat) + (p.2 : ENat) := by
          push_cast; rfl
        exact hlt.trans_le (hadd ▸ (add_le_add hord1 hord2).trans (PowerSeries.le_order_mul _ _))
      rw [hS, hS1, hS2]
      have hpart := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ => p.2 ≤ p.1)
        (fun p => (tz p.1 * tw p.2).coeff d)
      rw [← hpart]
      congr 1
      · refine Finset.sum_bij' (fun p _ => (p.1 - p.2, p.2)) (fun p _ => (p.1 + p.2, p.2))
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, S1] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, S1] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter] at hp
          (ext <;> dsimp; omega)
        · intro p _
          (ext <;> dsimp; omega)
        · intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hsplit_pos p.1 p.2 hp.2]
      · refine Finset.sum_bij' (fun p _ => (p.2 - p.1 - 1, p.1))
          (fun p _ => (p.2, p.1 + p.2 + 1)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le, S, S2] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le, S, S2] at hp ⊢
          omega
        · intro p hp
          simp only [Finset.mem_filter, not_le] at hp
          (ext <;> dsimp; omega)
        · intro p _
          (ext <;> dsimp; omega)
        · intro p hp
          simp only [Finset.mem_filter, not_le] at hp
          rw [hsplit_neg p.1 p.2 hp.2]
          dsimp
          congr 3
          omega
    rw [hL, hR, hsplit_sum]
  calc qPochInf Q Q * qPochInf z Q * qPochInf w Q
      = qPochInf Q Q * (qPochInf z Q * qPochInf w Q) := by ring
    _ = (qPochInf Q Q * psInv (qPochInf Q Q)) * ((∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n)) := by
        rw [hprod_eq]; ring
    _ = (∑' n : ℕ, tpos n) + (∑' n : ℕ, tneg n) := by
        rw [psInv_mul_cancel (constantCoeff_qPochInf_ne_zero hQ (by rw [hQ]; exact zero_ne_one)),
          one_mul]

private lemma qPochInf_split_3 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a Q : R⟦X⟧) (hQ : Q.constantCoeff = 0) :
    qPochInf a Q = qPochInf a (Q ^ 3) * qPochInf (a * Q) (Q ^ 3) * qPochInf (a * Q ^ 2) (Q ^ 3) := by
  have hQ3 : (Q ^ 3).constantCoeff = 0 := by simp [hQ]
  have hfin : ∀ m : ℕ, qPoch a Q (3 * (m + 1)) =
      qPoch a (Q ^ 3) (m + 1) * qPoch (a * Q) (Q ^ 3) (m + 1) * qPoch (a * Q ^ 2) (Q ^ 3) (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, mul_one, qPoch, Finset.prod_range_succ, Finset.prod_range_zero,
        one_mul, pow_zero, pow_one]
    | succ m ihm =>
      have h1 : 3 * (m + 1 + 1) = 3 * (m + 1) + 1 + 1 + 1 := by omega
      rw [h1, qPoch_succ, qPoch_succ, qPoch_succ, ihm,
        qPoch_succ a (Q ^ 3) (m + 1), qPoch_succ (a * Q) (Q ^ 3) (m + 1),
        qPoch_succ (a * Q ^ 2) (Q ^ 3) (m + 1)]
      have ha1 : Q ^ (3 * (m + 1)) = (Q ^ 3) ^ (m + 1) := by rw [← pow_mul]
      have ha2 : Q ^ (3 * (m + 1) + 1) = Q * (Q ^ 3) ^ (m + 1) := by rw [pow_succ', ← pow_mul]
      have ha3 : Q ^ (3 * (m + 1) + 1 + 1) = Q ^ 2 * (Q ^ 3) ^ (m + 1) := by
        rw [pow_succ', pow_succ', ← pow_mul]; ring
      rw [ha1, ha2, ha3]; ring
  refine PowerSeries.ext fun n => ?_
  have hL : (qPochInf a Q).coeff n = (qPoch a Q (3 * (n + 1))).coeff n :=
    qPochInf_coeff_eq_qPoch_of_le a Q hQ (by omega : n ≤ 3 * (n + 1) - 1)
  have hR : (qPochInf a (Q ^ 3) * qPochInf (a * Q) (Q ^ 3) * qPochInf (a * Q ^ 2) (Q ^ 3)).coeff n =
      (qPoch a (Q ^ 3) (n + 1) * qPoch (a * Q) (Q ^ 3) (n + 1) * qPoch (a * Q ^ 2) (Q ^ 3) (n + 1)).coeff n := by
    simp only [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [qPochInf_coeff_eq_qPoch_of_le (a * Q ^ 2) (Q ^ 3) hQ3 (by omega : p.2 ≤ n)]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q.1 + q.2 = p.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [qPochInf_coeff_eq_qPoch_of_le a (Q ^ 3) hQ3 (by omega : q.1 ≤ n),
      qPochInf_coeff_eq_qPoch_of_le (a * Q) (Q ^ 3) hQ3 (by omega : q.2 ≤ n)]
  rw [hL, hR, hfin n]

private lemma jtp_X_coeff {a b : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hba : b < a)
    (c1 : QOmega) (hc1 : c1 ≠ 0) (d M : ℕ) (hdM : d < M) :
    (qPochInf (X ^ a : QOmega⟦X⟧) (X ^ a) * qPochInf (C c1 * X ^ b) (X ^ a) *
        qPochInf (C c1⁻¹ * X ^ (a - b)) (X ^ a)).coeff d =
      ∑ z ∈ Finset.Icc (-(M : ℤ)) M,
        if (a : ℤ) * z * (z - 1) + 2 * (b : ℤ) * z = 2 * (d : ℤ)
        then (-1 : QOmega) ^ z * c1 ^ z else 0 := by
  have hQ : (X ^ a : QOmega⟦X⟧).constantCoeff = 0 := by simp [ha.ne']
  have hz : (C c1 * X ^ b : QOmega⟦X⟧).constantCoeff = 0 := by simp [hb0.ne']
  have hw : (C c1⁻¹ * X ^ (a - b) : QOmega⟦X⟧).constantCoeff = 0 := by
    simp [show a - b ≠ 0 by omega]
  have hzw : (C c1 * X ^ b : QOmega⟦X⟧) * (C c1⁻¹ * X ^ (a - b)) = X ^ a := by
    calc (C c1 * X ^ b : QOmega⟦X⟧) * (C c1⁻¹ * X ^ (a - b))
        = C (c1 * c1⁻¹) * (X ^ b * X ^ (a - b)) := by rw [map_mul]; ring
      _ = 1 * X ^ (b + (a - b)) := by rw [mul_inv_cancel₀ hc1, map_one, ← pow_add]
      _ = X ^ a := by rw [one_mul, Nat.add_sub_cancel' hba.le]
  rw [jacobi_triple_product hz hw hQ hzw, map_add]
  let tpos : ℕ → QOmega⟦X⟧ := fun n =>
    (-1 : QOmega⟦X⟧) ^ n * ((X : QOmega⟦X⟧) ^ a) ^ (n * (n - 1) / 2) * (C c1 * X ^ b) ^ n
  let tneg : ℕ → QOmega⟦X⟧ := fun n =>
    (-1 : QOmega⟦X⟧) ^ (n + 1) * ((X : QOmega⟦X⟧) ^ a) ^ ((n + 1) * n / 2) * (C c1⁻¹ * X ^ (a - b)) ^ (n + 1)
  have hpos_ord : ∀ n : ℕ, (n : ENat) ≤ (tpos n).order := fun n =>
    (pow_order_ge hz n).trans (order_le_mul_left _ _)
  have hneg_ord : ∀ n : ℕ, ((n + 1 : ℕ) : ENat) ≤ (tneg n).order := fun n =>
    (pow_order_ge hw (n + 1)).trans (order_le_mul_left _ _)
  have hspos : Summable tpos := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk; exact (by norm_cast : (m : ENat) < (k : ENat)).trans_le (hpos_ord k)
  have hsneg : Summable tneg := WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _ <| by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun m => Filter.eventually_atTop.mpr ⟨m + 1, ?_⟩
    intro k hk
    exact (by norm_cast; omega : (m : ENat) < ((k + 1 : ℕ) : ENat)).trans_le (hneg_ord k)
  rw [tsum_coeff_eq_sum_of_order_ge hspos d (M + 1) (by omega)
      (fun s hs => (by norm_cast : ((M + 1 : ℕ) : ENat) ≤ (s : ENat)).trans (hpos_ord s)),
    tsum_coeff_eq_sum_of_order_ge hsneg d M hdM
      (fun s hs => (by norm_cast; omega : (M : ENat) ≤ ((s + 1 : ℕ) : ENat)).trans (hneg_ord s))]
  have hpos_c : ∀ n : ℕ, (tpos n).coeff d =
      if (a : ℤ) * (n : ℤ) * ((n : ℤ) - 1) + 2 * (b : ℤ) * (n : ℤ) = 2 * (d : ℤ)
      then (-1 : QOmega) ^ (n : ℤ) * c1 ^ (n : ℤ) else 0 := by
    intro n
    have ht : tpos n = C ((-1 : QOmega) ^ n * c1 ^ n) * X ^ (a * (n * (n - 1) / 2) + b * n) := by
      dsimp only [tpos]
      have hmo : (-1 : QOmega⟦X⟧) ^ n = C ((-1 : QOmega) ^ n) := by rw [map_pow, map_neg, map_one]
      rw [hmo, mul_pow, ← pow_mul, ← pow_mul, ← map_pow]
      calc (C ((-1 : QOmega) ^ n) * X ^ (a * (n * (n - 1) / 2))) * (C (c1 ^ n) * X ^ (b * n))
          = (C ((-1 : QOmega) ^ n) * C (c1 ^ n)) * (X ^ (a * (n * (n - 1) / 2)) * X ^ (b * n)) := by ring
        _ = C ((-1 : QOmega) ^ n * c1 ^ n) * X ^ (a * (n * (n - 1) / 2) + b * n) := by
          rw [← map_mul, ← pow_add]
    rw [ht, PowerSeries.coeff_C_mul_X_pow]
    have h_even : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have h2 : 2 * (a * (n * (n - 1) / 2) + b * n) = a * (n * (n - 1)) + 2 * b * n := by
      calc 2 * (a * (n * (n - 1) / 2) + b * n) = a * (2 * (n * (n - 1) / 2)) + 2 * b * n := by ring
        _ = a * (n * (n - 1)) + 2 * b * n := by rw [Nat.mul_div_cancel' h_even]
    have hiff : d = a * (n * (n - 1) / 2) + b * n ↔
        (a : ℤ) * (n : ℤ) * ((n : ℤ) - 1) + 2 * (b : ℤ) * (n : ℤ) = 2 * (d : ℤ) := by
      have h2n : d = a * (n * (n - 1) / 2) + b * n ↔
          2 * d = a * (n * (n - 1)) + 2 * b * n := by
        rw [← h2]; omega
      rw [h2n]
      cases n with
      | zero => simp
      | succ r =>
        have hnz : ((2 * d : ℕ) : ℤ) = ((a * ((r + 1) * r) + 2 * b * (r + 1) : ℕ) : ℤ) ↔
            2 * d = a * ((r + 1) * (r + 1 - 1)) + 2 * b * (r + 1) := by
          rw [Nat.add_sub_cancel]; exact Int.natCast_inj
        rw [← hnz]
        push_cast
        have hsub : ((r : ℤ) + 1 - 1) = (r : ℤ) := by ring
        rw [hsub]
        constructor <;> intro h <;> linarith
    simp only [zpow_natCast, hiff]
  have hneg_c : ∀ n : ℕ, (tneg n).coeff d =
      if (a : ℤ) * (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) +
          2 * (b : ℤ) * (-((n + 1 : ℕ) : ℤ)) = 2 * (d : ℤ)
      then (-1 : QOmega) ^ (-((n + 1 : ℕ) : ℤ)) * c1 ^ (-((n + 1 : ℕ) : ℤ)) else 0 := by
    intro n
    have ht : tneg n = C ((-1 : QOmega) ^ (n + 1) * (c1⁻¹) ^ (n + 1)) *
        X ^ (a * ((n + 1) * n / 2) + (a - b) * (n + 1)) := by
      dsimp only [tneg]
      have hmo : (-1 : QOmega⟦X⟧) ^ (n + 1) = C ((-1 : QOmega) ^ (n + 1)) := by rw [map_pow, map_neg, map_one]
      rw [hmo, mul_pow, ← pow_mul, ← pow_mul, ← map_pow]
      calc (C ((-1 : QOmega) ^ (n + 1)) * X ^ (a * ((n + 1) * n / 2))) *
            (C ((c1⁻¹) ^ (n + 1)) * X ^ ((a - b) * (n + 1)))
          = (C ((-1 : QOmega) ^ (n + 1)) * C ((c1⁻¹) ^ (n + 1))) *
              (X ^ (a * ((n + 1) * n / 2)) * X ^ ((a - b) * (n + 1))) := by ring
        _ = C ((-1 : QOmega) ^ (n + 1) * (c1⁻¹) ^ (n + 1)) *
              X ^ (a * ((n + 1) * n / 2) + (a - b) * (n + 1)) := by
          rw [← map_mul, ← pow_add]
    rw [ht, PowerSeries.coeff_C_mul_X_pow]
    have h_even : 2 ∣ (n + 1) * n := by simpa using Nat.even_mul_pred_self (n + 1) |>.two_dvd
    have h2 : 2 * (a * ((n + 1) * n / 2) + (a - b) * (n + 1)) =
        a * ((n + 1) * n) + 2 * (a - b) * (n + 1) := by
      calc 2 * (a * ((n + 1) * n / 2) + (a - b) * (n + 1))
          = a * (2 * ((n + 1) * n / 2)) + 2 * (a - b) * (n + 1) := by ring
        _ = a * ((n + 1) * n) + 2 * (a - b) * (n + 1) := by rw [Nat.mul_div_cancel' h_even]
    have hiff : d = a * ((n + 1) * n / 2) + (a - b) * (n + 1) ↔
        (a : ℤ) * (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) +
          2 * (b : ℤ) * (-((n + 1 : ℕ) : ℤ)) = 2 * (d : ℤ) := by
      have h2n : d = a * ((n + 1) * n / 2) + (a - b) * (n + 1) ↔
          2 * d = a * ((n + 1) * n) + 2 * (a - b) * (n + 1) := by
        rw [← h2]; omega
      rw [h2n]
      have hnz : ((2 * d : ℕ) : ℤ) = ((a * ((n + 1) * n) + 2 * (a - b) * (n + 1) : ℕ) : ℤ) ↔
          2 * d = a * ((n + 1) * n) + 2 * (a - b) * (n + 1) := Int.natCast_inj
      rw [← hnz]
      push_cast [hba.le]
      constructor <;> intro h <;> linarith
    have hzpow1 : (-1 : QOmega) ^ (-((n + 1 : ℕ) : ℤ)) = (-1 : QOmega) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hzpow2 : c1 ^ (-((n + 1 : ℕ) : ℤ)) = (c1⁻¹) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    simp only [hzpow1, hzpow2, hiff]
  simp_rw [hpos_c, hneg_c]
  have hIcc_split : Finset.Icc (-(M : ℤ)) M =
      Finset.Icc (0 : ℤ) M ∪ Finset.Icc (-(M : ℤ)) (-1) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) M) (Finset.Icc (-(M : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hIcc_split, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro n₁ _ n₂ _ h; exact Int.ofNat.inj h
    · intro z hz
      simp only [Finset.mem_Icc] at hz
      refine ⟨z.toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · exact Int.toNat_of_nonneg hz.1
    · intro n _; rfl
  · refine Finset.sum_bij (fun (n : ℕ) _ => -((n + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro n₁ _ n₂ _ h; omega
    · intro z hz
      simp only [Finset.mem_Icc] at hz
      refine ⟨(-z).toNat - 1, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro n _; rfl

private lemma omega_zpow_mod3 (w : ℤ) :
    QOmega.omega ^ w = if w % 3 = 0 then 1 else if w % 3 = 1 then QOmega.omega else QOmega.omega ^ 2 := by
  have hw : w = 3 * (w / 3) + w % 3 := (Int.mul_ediv_add_emod w 3).symm
  have hne : QOmega.omega ≠ 0 := by
    intro h
    have := congrArg QOmega.im h
    change (1 : ℚ) = 0 at this
    norm_num at this
  have h3 : (QOmega.omega ^ (3 * (w / 3) : ℤ)) = 1 := by
    calc QOmega.omega ^ (3 * (w / 3) : ℤ)
        = QOmega.omega ^ ((w / 3) * (3 : ℕ) : ℤ) := by rw [mul_comm]; norm_cast
      _ = (QOmega.omega ^ (w / 3)) ^ (3 : ℕ) := by rw [zpow_mul, zpow_natCast]
      _ = (QOmega.omega ^ 3) ^ (w / 3) := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = 1 := by rw [QOmega.omega_cube, one_zpow]
  conv_lhs => rw [hw, zpow_add₀ hne, h3, one_mul]
  have h0 : 0 ≤ w % 3 := Int.emod_nonneg w (by omega)
  have h3l : w % 3 < 3 := Int.emod_lt_of_pos w (by omega)
  have hcases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hcases with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

private lemma qOmega_factor_mod3 (w : ℤ) :
    (QOmega.omega - QOmega.omega ^ 2) * (QOmega.omega ^ w - (QOmega.omega ^ 2) ^ w) =
      if w % 3 = 2 then 3 else if w % 3 = 1 then -3 else 0 := by
  have hsq : (QOmega.omega ^ 2) ^ w = QOmega.omega ^ (2 * w) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1
  have hqm : (QOmega.omega - QOmega.omega ^ 2) ^ 2 = -3 := by
    calc (QOmega.omega - QOmega.omega ^ 2) ^ 2
        = QOmega.omega ^ 2 - 2 * QOmega.omega ^ 3 + QOmega.omega * QOmega.omega ^ 3 := by ring
      _ = (-1 - QOmega.omega) - 2 * 1 + QOmega.omega * 1 := by rw [QOmega.omega_sq, QOmega.omega_cube]
      _ = -3 := by ring
  have h0 : 0 ≤ w % 3 := Int.emod_nonneg w (by omega)
  have h3 : w % 3 < 3 := Int.emod_lt_of_pos w (by omega)
  have hcases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rw [hsq, omega_zpow_mod3 w, omega_zpow_mod3 (2 * w)]
  rcases hcases with h | h | h
  · have h2 : (2 * w) % 3 = 0 := by omega
    simp [h, h2]
  · have h2 : (2 * w) % 3 = 2 := by omega
    simp only [h, h2, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [← pow_two]; exact hqm
  · have h2 : (2 * w) % 3 = 1 := by omega
    simp only [h, h2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    calc (QOmega.omega - QOmega.omega ^ 2) * (QOmega.omega ^ 2 - QOmega.omega)
        = - ((QOmega.omega - QOmega.omega ^ 2) ^ 2) := by ring
      _ = - (-3) := by rw [hqm]
      _ = 3 := by ring

private lemma pentagonal_X24_coeff (d M : ℕ) (hdM : d < M) :
    (qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24)).coeff d =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        if 36 * m ^ 2 - 12 * m = (d : ℤ) then (-1 : QOmega) ^ m else 0 := by
  have hQ24 : (X ^ 24 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hsplit : qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24) =
      qPochInf (X ^ 72) (X ^ 72) * qPochInf (X ^ 24) (X ^ 72) * qPochInf (X ^ 48) (X ^ 72) := by
    have h1 := qPochInf_split_3 (X ^ 24 : QOmega⟦X⟧) (X ^ 24) hQ24
    have hpow2 : ((X ^ 24 : QOmega⟦X⟧) ^ 3) = X ^ 72 := by ring
    have hpow3 : (X ^ 24 : QOmega⟦X⟧) * X ^ 24 = X ^ 48 := by ring
    have hpow4 : (X ^ 24 : QOmega⟦X⟧) * (X ^ 24) ^ 2 = X ^ 72 := by ring
    rw [hpow2, hpow3, hpow4] at h1
    rw [h1]
    ring
  rw [hsplit]
  have hj := jtp_X_coeff (a := 72) (b := 24) (by omega) (by omega) (by omega)
    (1 : QOmega) one_ne_zero d M hdM
  simp only [inv_one, map_one, one_mul, Nat.cast_ofNat] at hj
  rw [show (72 - 24 : ℕ) = 48 by omega] at hj
  rw [hj]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcond : (72 : ℤ) * m * (m - 1) + 2 * 24 * m = 2 * (d : ℤ) ↔ 36 * m ^ 2 - 12 * m = (d : ℤ) := by
    constructor <;> intro h <;> linarith
  simp only [hcond, one_zpow, mul_one]

/-- Specialization of `jtp_X_coeff` to base `X^4` with `X` and `X^3`. -/
private lemma jtp_X4_coeff (c1 : QOmega) (hc1 : c1 ≠ 0) (r M : ℕ) (hrM : r < M) :
    (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) * qPochInf (C c1 * X) (X ^ 4) *
        qPochInf (C c1⁻¹ * X ^ 3) (X ^ 4)).coeff r =
      ∑ w ∈ Finset.Icc (-(M : ℤ)) M,
        if 2 * w ^ 2 - w = (r : ℤ) then (-1 : QOmega) ^ w * c1 ^ w else 0 := by
  have hsub1 : (C c1 * X : QOmega⟦X⟧) = C c1 * X ^ 1 := by simp
  have hsub2 : (3 : ℕ) = 4 - 1 := rfl
  rw [hsub1, hsub2,
    jtp_X_coeff (a := 4) (b := 1) (by omega) (by omega) (by omega) c1 hc1 r M hrM]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hcond : (4 : ℤ) * w * (w - 1) + 2 * 1 * w = 2 * (r : ℤ) ↔ 2 * w ^ 2 - w = (r : ℤ) := by
    constructor <;> intro h <;> linarith
  simp only [hcond]

private lemma quad_nonneg_6_1 (n : ℤ) : 0 ≤ 6 * n ^ 2 - n := by
  rcases le_or_gt n 0 with h | h <;> nlinarith

private lemma quad_nonneg_12_10 (k : ℤ) : 0 ≤ 12 * k ^ 2 - 10 * k := by
  rcases le_or_gt k 0 with h | h <;> nlinarith

private lemma quad_nonneg_36_12 (m : ℤ) : 0 ≤ 36 * m ^ 2 - 12 * m := by
  rcases le_or_gt m 0 with h | h <;> nlinarith

private lemma quad_nonneg_4_4 (v : ℤ) : 0 ≤ 4 * v ^ 2 - 4 * v := by
  rcases le_or_gt v 0 with h | h <;> nlinarith

private lemma quad_nonneg_2_1 (w : ℤ) : 0 ≤ 2 * w ^ 2 - w := by
  rcases le_or_gt w 0 with h | h <;> nlinarith

private lemma quad_6_1_bound (n : ℤ) (d : ℕ) (h : 6 * n ^ 2 - n ≤ (d : ℤ)) :
    -(d : ℤ) ≤ n ∧ n ≤ d :=
  ⟨by by_contra! hn; nlinarith, by by_contra! hn; nlinarith⟩

private lemma quad_12_10_bound (k : ℤ) (d : ℕ) (h : 12 * k ^ 2 - 10 * k ≤ (d : ℤ)) :
    -(d : ℤ) ≤ k ∧ k ≤ d :=
  ⟨by by_contra! hk; nlinarith, by by_contra! hk; nlinarith⟩

private lemma quad_2_1_bound (w : ℤ) (d : ℕ) (h : 2 * w ^ 2 - w ≤ (d : ℤ) + 1) :
    -(d : ℤ) - 1 ≤ w ∧ w ≤ d + 1 :=
  ⟨by by_contra! hw; nlinarith, by by_contra! hw; nlinarith⟩

private lemma quad_4_4_bound (v : ℤ) (d : ℕ) (h : 4 * v ^ 2 - 4 * v ≤ (d : ℤ) + 1) :
    -(d : ℤ) ≤ v ∧ v ≤ d + 1 :=
  ⟨by by_contra! hv; nlinarith, by by_contra! hv; nlinarith⟩

private lemma quad_36_12_bound (m : ℤ) (d : ℕ) (h : 36 * m ^ 2 - 12 * m ≤ (d : ℤ) + 1) :
    -(d : ℤ) ≤ m ∧ m ≤ d + 1 :=
  ⟨by by_contra! hm; nlinarith, by by_contra! hm; nlinarith⟩

private lemma finset_split_mod3_left (s : Finset (ℤ × ℤ)) :
    s = s.filter (fun r => r.2 % 3 = 0) ∪ s.filter (fun r => r.2 % 3 = 1) ∪
      s.filter (fun r => r.2 % 3 = 2) := by
  refine Finset.ext fun r => ?_
  simp only [Finset.mem_union, Finset.mem_filter]
  have hm : r.2 % 3 = 0 ∨ r.2 % 3 = 1 ∨ r.2 % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [h]

private lemma finset_split_mod3_right (s : Finset (ℤ × ℤ)) :
    s = s.filter (fun r => r.2 % 3 = 0) ∪
      (s.filter (fun r => r.2 % 3 = 1) ∪ s.filter (fun r => r.2 % 3 = 2)) := by
  refine Finset.ext fun r => ?_
  simp only [Finset.mem_union, Finset.mem_filter]
  have hm : r.2 % 3 = 0 ∨ r.2 % 3 = 1 ∨ r.2 % 3 = 2 := by omega
  rcases hm with h | h | h <;> simp [h]

private lemma qOmega_factor_mod3_wqb (w : ℤ) :
    (1 - QOmega.omega ^ 2) * (QOmega.omega ^ w - QOmega.omega * (QOmega.omega ^ 2) ^ w) =
      if w % 3 = 0 then 3 else if w % 3 = 1 then -3 else 0 := by
  have hsq : (QOmega.omega ^ 2) ^ w = QOmega.omega ^ (2 * w) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1
  have hcases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rw [hsq, omega_zpow_mod3 w, omega_zpow_mod3 (2 * w)]
  have hw2 : QOmega.omega ^ 2 = -1 - QOmega.omega := QOmega.omega_sq
  have hw3 : QOmega.omega ^ 3 = 1 := QOmega.omega_cube
  rcases hcases with h | h | h
  · have h2 : (2 * w) % 3 = 0 := by omega
    simp only [h, h2, ↓reduceIte, mul_one]
    calc (1 - QOmega.omega ^ 2) * (1 - QOmega.omega)
        = 1 - QOmega.omega - QOmega.omega ^ 2 + QOmega.omega ^ 3 := by ring
      _ = 1 - QOmega.omega - (-1 - QOmega.omega) + 1 := by rw [hw2, hw3]
      _ = 3 := by ring
  · have h2 : (2 * w) % 3 = 2 := by omega
    simp only [h, h2, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    calc (1 - QOmega.omega ^ 2) * (QOmega.omega - QOmega.omega * QOmega.omega ^ 2)
        = (1 - QOmega.omega ^ 2) * (QOmega.omega - QOmega.omega ^ 3) := by ring
      _ = (1 - (-1 - QOmega.omega)) * (QOmega.omega - 1) := by rw [hw2, hw3]
      _ = 2 * QOmega.omega - 2 + QOmega.omega ^ 2 - QOmega.omega := by ring
      _ = 2 * QOmega.omega - 2 + (-1 - QOmega.omega) - QOmega.omega := by rw [hw2]
      _ = -3 := by ring
  · have h2 : (2 * w) % 3 = 1 := by omega
    simp only [h, h2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    ring

private lemma quad_nonneg_6_5 (n : ℤ) : 0 ≤ 6 * n ^ 2 - 5 * n := by
  rcases le_or_gt n 0 with h | h <;> nlinarith

private lemma quad_nonneg_12_2 (k : ℤ) : 0 ≤ 12 * k ^ 2 - 2 * k := by
  rcases le_or_gt k 0 with h | h <;> nlinarith

private lemma quad_6_5_bound (n : ℤ) (d : ℕ) (h : 6 * n ^ 2 - 5 * n ≤ (d : ℤ)) :
    -(d : ℤ) ≤ n ∧ n ≤ d + 1 :=
  ⟨by by_contra! hn; nlinarith, by by_contra! hn; nlinarith⟩

private lemma quad_12_2_bound (k : ℤ) (d : ℕ) (h : 12 * k ^ 2 - 2 * k ≤ (d : ℤ)) :
    -(d : ℤ) ≤ k ∧ k ≤ d :=
  ⟨by by_contra! hk; nlinarith, by by_contra! hk; nlinarith⟩

private lemma cs_quad_id_wqb (n k : ℤ) :
    (2 * (n - 2 * k) ^ 2 - (n - 2 * k)) + (4 * (n + k) ^ 2 - 4 * (n + k)) =
      (6 * n ^ 2 - 5 * n) + (12 * k ^ 2 - 2 * k) := by ring

private lemma cs_quad_id_wqb_rev (u v : ℤ) (hmod : u % 3 = v % 3) :
    (6 * ((u + 2 * v) / 3) ^ 2 - 5 * ((u + 2 * v) / 3)) +
        (12 * ((v - u) / 3) ^ 2 - 2 * ((v - u) / 3)) =
      (2 * u ^ 2 - u) + (4 * v ^ 2 - 4 * v) := by
  have h1 : u = (u + 2 * v) / 3 - 2 * ((v - u) / 3) := by omega
  have h2 : v = (u + 2 * v) / 3 + (v - u) / 3 := by omega
  have h := cs_quad_id_wqb ((u + 2 * v) / 3) ((v - u) / 3)
  rw [← h1, ← h2] at h
  exact h.symm

private lemma wqb_uv_bij (d M : ℕ) (hM : (M : ℤ) = 4 * ((d : ℤ) + 1)) :
    let box := Finset.Icc (-(M : ℤ)) M
    let uvSet := (box ×ˢ box).filter (fun r : ℤ × ℤ => r.1 % 3 = r.2 % 3)
    (3 : QOmega) * ∑ p ∈ box ×ˢ box,
          (if (6 * p.1 ^ 2 - 5 * p.1) + (12 * p.2 ^ 2 - 2 * p.2) = (d : ℤ)
          then (-1 : QOmega) ^ p.2 else 0) =
      3 * ∑ r ∈ uvSet,
        if (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)
        then (-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2 else 0 := by
  intro box uvSet
  congr 1
  rw [← Finset.sum_filter (p := fun p : ℤ × ℤ =>
        (6 * p.1 ^ 2 - 5 * p.1) + (12 * p.2 ^ 2 - 2 * p.2) = (d : ℤ)),
      ← Finset.sum_filter (p := fun r : ℤ × ℤ =>
        (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ))]
  refine Finset.sum_bij' (fun p _ => (p.1 - 2 * p.2, p.1 + p.2))
    (fun r _ => ((r.1 + 2 * r.2) / 3, (r.2 - r.1) / 3)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hp ⊢
    have hnn1 : (0 : ℤ) ≤ 6 * p.1 ^ 2 - 5 * p.1 := quad_nonneg_6_5 p.1
    have hnn2 : (0 : ℤ) ≤ 12 * p.2 ^ 2 - 2 * p.2 := quad_nonneg_12_2 p.2
    have heq : (6 * p.1 ^ 2 - 5 * p.1) + (12 * p.2 ^ 2 - 2 * p.2) = (d : ℤ) := hp.2
    have hn_bd := quad_6_5_bound p.1 d (by omega)
    have hk_bd := quad_12_2_bound p.2 d (by omega)
    have heq_uv : (2 * (p.1 - 2 * p.2) ^ 2 - (p.1 - 2 * p.2)) +
        (4 * (p.1 + p.2) ^ 2 - 4 * (p.1 + p.2)) = (d : ℤ) := by
      rw [cs_quad_id_wqb p.1 p.2, heq]
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, heq_uv⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hr ⊢
    have hnn1 : (0 : ℤ) ≤ 2 * r.1 ^ 2 - r.1 := quad_nonneg_2_1 r.1
    have hnn2 : (0 : ℤ) ≤ 4 * r.2 ^ 2 - 4 * r.2 := quad_nonneg_4_4 r.2
    have hmod : r.1 % 3 = r.2 % 3 := hr.1.2
    have heq : (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ) := hr.2
    have hu_bd := quad_2_1_bound r.1 d (by omega)
    have hv_bd := quad_4_4_bound r.2 d (by omega)
    have heq_nk : (6 * ((r.1 + 2 * r.2) / 3) ^ 2 - 5 * ((r.1 + 2 * r.2) / 3)) +
        (12 * ((r.2 - r.1) / 3) ^ 2 - 2 * ((r.2 - r.1) / 3)) = (d : ℤ) := by
      rw [cs_quad_id_wqb_rev r.1 r.2 hmod, heq]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, heq_nk⟩
  · intro p _; ext <;> dsimp <;> omega
  · intro r hr
    simp only [Finset.mem_filter, uvSet] at hr
    have hmod : r.1 % 3 = r.2 % 3 := hr.1.2
    ext <;> dsimp <;> omega
  · intro p _
    dsimp
    have hne : (-1 : QOmega) ≠ 0 := by norm_num
    rw [← zpow_add₀ hne]
    calc (-1 : QOmega) ^ p.2 = (-1 : QOmega) ^ p.2 * ((-1 : QOmega) ^ 2) ^ (p.1 - p.2) := by
          norm_num
      _ = (-1 : QOmega) ^ (p.2 + 2 * (p.1 - p.2)) := by
          rw [← zpow_natCast (n := 2), ← zpow_mul, ← zpow_add₀ hne]; norm_cast
      _ = (-1 : QOmega) ^ ((p.1 - 2 * p.2) + (p.1 + p.2)) := by ring_nf

private lemma wqb_v2_zero (d M : ℕ) (hM : (M : ℤ) = 4 * ((d : ℤ) + 1)) :
    let box := Finset.Icc (-(M : ℤ)) M
    let uvSet := (box ×ˢ box).filter (fun r : ℤ × ℤ => r.1 % 3 = r.2 % 3)
    (∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 2),
      if (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)
      then (-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2 else 0) = 0 := by
  intro box uvSet
  rw [← Finset.sum_filter]
  have hneg_sum : ∑ r ∈ (uvSet.filter (fun r => r.2 % 3 = 2)).filter
        (fun r => (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)),
        ((-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2) =
      ∑ r ∈ (uvSet.filter (fun r => r.2 % 3 = 2)).filter
        (fun r => (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)),
        - ((-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2) := by
    refine Finset.sum_bij (fun r _ => (r.1, 1 - r.2)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hr ⊢
      have hnn1 : (0 : ℤ) ≤ 2 * r.1 ^ 2 - r.1 := quad_nonneg_2_1 r.1
      have hnn2 : (0 : ℤ) ≤ 4 * r.2 ^ 2 - 4 * r.2 := quad_nonneg_4_4 r.2
      have heq : (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ) := hr.2
      have hv_bd := quad_4_4_bound r.2 d (by omega)
      have h4 : 4 * (1 - r.2) ^ 2 - 4 * (1 - r.2) = 4 * r.2 ^ 2 - 4 * r.2 := by ring
      have heq' : (2 * r.1 ^ 2 - r.1) + (4 * (1 - r.2) ^ 2 - 4 * (1 - r.2)) = (d : ℤ) := by
        rw [h4]; exact heq
      have hbd1 : -(M : ℤ) ≤ r.1 ∧ r.1 ≤ (M : ℤ) := hr.1.1.1.1
      have hm : r.1 % 3 = r.2 % 3 := hr.1.1.2
      have hm2 : r.2 % 3 = 2 := hr.1.2
      refine ⟨⟨⟨⟨hbd1, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩, heq'⟩
    · intro r₁ _ r₂ _ h; ext <;> simp only [Prod.mk.injEq] at h <;> omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hr
      have hnn1 : (0 : ℤ) ≤ 2 * r.1 ^ 2 - r.1 := quad_nonneg_2_1 r.1
      have hnn2 : (0 : ℤ) ≤ 4 * r.2 ^ 2 - 4 * r.2 := quad_nonneg_4_4 r.2
      have heq : (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ) := hr.2
      have hv_bd := quad_4_4_bound r.2 d (by omega)
      have hbd1 : -(M : ℤ) ≤ r.1 ∧ r.1 ≤ (M : ℤ) := hr.1.1.1.1
      have hm : r.1 % 3 = r.2 % 3 := hr.1.1.2
      have hm2 : r.2 % 3 = 2 := hr.1.2
      refine ⟨(r.1, 1 - r.2), ?_, by ext <;> (dsimp; try omega)⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box]
      have h4 : 4 * (1 - r.2) ^ 2 - 4 * (1 - r.2) = 4 * r.2 ^ 2 - 4 * r.2 := by ring
      have heq' : (2 * r.1 ^ 2 - r.1) + (4 * (1 - r.2) ^ 2 - 4 * (1 - r.2)) = (d : ℤ) := by
        rw [h4]; exact heq
      refine ⟨⟨⟨⟨hbd1, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩, heq'⟩
    · intro r _
      have hne : (-1 : QOmega) ≠ 0 := by norm_num
      have hs : (-1 : QOmega) ^ (1 - r.2) = - ((-1 : QOmega) ^ r.2) := by
        rw [show (1 - r.2 : ℤ) = 1 + (-r.2) by ring, zpow_add₀ hne, zpow_one, zpow_neg,
          ← inv_zpow, (by norm_num : (-1 : QOmega)⁻¹ = -1)]; ring
      dsimp only
      rw [hs]; ring
  rw [Finset.sum_neg_distrib] at hneg_sum
  have h2ne : (2 : QOmega) ≠ 0 := by
    intro h; have := congrArg QOmega.re h; change (2 : ℚ) = 0 at this; norm_num at this
  have h2eq : (∑ r ∈ (uvSet.filter (fun r => r.2 % 3 = 2)).filter
      (fun r => (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)),
      ((-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2)) * 2 = 0 := by
    rw [mul_two]
    calc (∑ r ∈ _, _) + (∑ r ∈ _, _) = (∑ r ∈ _, _) + - (∑ r ∈ _, _) := congrArg (_ + ·) hneg_sum
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2eq).resolve_right h2ne

private lemma wqb_v0_eq (d M : ℕ) (hM : (M : ℤ) = 4 * ((d : ℤ) + 1)) :
    let box := Finset.Icc (-(M : ℤ)) M
    let uvSet := (box ×ˢ box).filter (fun r : ℤ × ℤ => r.1 % 3 = r.2 % 3)
    (3 : QOmega) * ∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 0),
          (if (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)
          then (-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2 else 0) =
      ∑ q ∈ (box ×ˢ box).filter (fun q => q.2 % 3 = 0),
        if (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)
        then (-1 : QOmega) ^ q.1 * (-1 : QOmega) ^ q.2 *
          (if q.2 % 3 = 0 then 3 else if q.2 % 3 = 1 then -3 else 0)
        else 0 := by
  intro box uvSet
  have hsign_3m : ∀ m : ℤ, (-1 : QOmega) ^ (3 * m) = (-1 : QOmega) ^ m := by
    intro m
    have hne : (-1 : QOmega) ≠ 0 := by norm_num
    rw [show (3 : ℤ) * m = m + (2 : ℤ) * m by ring, zpow_add₀ hne, zpow_mul,
      (by norm_num : (-1 : QOmega) ^ (2 : ℤ) = 1), one_zpow, mul_one]
  rw [← Finset.sum_filter (p := fun r : ℤ × ℤ =>
        (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)),
      ← Finset.sum_filter (p := fun q : ℤ × ℤ =>
        (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)),
      Finset.mul_sum]
  refine Finset.sum_bij' (fun r _ => (r.2 / 3, r.1)) (fun q _ => (q.2, 3 * q.1))
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hr ⊢
    have hnn1 : (0 : ℤ) ≤ 2 * r.1 ^ 2 - r.1 := quad_nonneg_2_1 r.1
    have hnn2 : (0 : ℤ) ≤ 4 * r.2 ^ 2 - 4 * r.2 := quad_nonneg_4_4 r.2
    have heq : (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ) := hr.2
    have hu_bd := quad_2_1_bound r.1 d (by omega)
    have hv_bd := quad_4_4_bound r.2 d (by omega)
    have hm : r.1 % 3 = r.2 % 3 := hr.1.1.2
    have hm0 : r.2 % 3 = 0 := hr.1.2
    have hr2 : r.2 = 3 * (r.2 / 3) := by omega
    have h36 : 36 * (r.2 / 3) ^ 2 - 12 * (r.2 / 3) = 4 * r.2 ^ 2 - 4 * r.2 := by
      conv_rhs => rw [hr2]
      ring
    have heq' : (36 * (r.2 / 3) ^ 2 - 12 * (r.2 / 3)) + (2 * r.1 ^ 2 - r.1) = (d : ℤ) := by
      rw [h36, add_comm]; exact heq
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, heq'⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hq ⊢
    have hnn1 : (0 : ℤ) ≤ 36 * q.1 ^ 2 - 12 * q.1 := quad_nonneg_36_12 q.1
    have hnn2 : (0 : ℤ) ≤ 2 * q.2 ^ 2 - q.2 := quad_nonneg_2_1 q.2
    have heq : (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ) := hq.2
    have hm_bd := quad_36_12_bound q.1 d (by omega)
    have hw_bd := quad_2_1_bound q.2 d (by omega)
    have hm0 : q.2 % 3 = 0 := hq.1.2
    have h36 : 4 * (3 * q.1) ^ 2 - 4 * (3 * q.1) = 36 * q.1 ^ 2 - 12 * q.1 := by ring
    have heq' : (2 * q.2 ^ 2 - q.2) + (4 * (3 * q.1) ^ 2 - 4 * (3 * q.1)) = (d : ℤ) := by
      rw [h36, add_comm]; exact heq
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩, heq'⟩
  · intro r hr
    simp only [Finset.mem_filter] at hr
    exact Prod.ext rfl (by dsimp; omega)
  · intro q _
    exact Prod.ext (by dsimp; omega) rfl
  · intro r hr
    simp only [Finset.mem_filter, uvSet] at hr
    dsimp only
    have hmod0 : r.1 % 3 = 0 := by omega
    rw [if_pos hmod0]
    have hr2 : r.2 = 3 * (r.2 / 3) := by omega
    have hs2 : (-1 : QOmega) ^ r.2 = (-1 : QOmega) ^ (r.2 / 3) := by
      conv_lhs => rw [hr2]
      exact hsign_3m _
    rw [hs2]; ring

private lemma wqb_v1_eq (d M : ℕ) (hM : (M : ℤ) = 4 * ((d : ℤ) + 1)) :
    let box := Finset.Icc (-(M : ℤ)) M
    let uvSet := (box ×ˢ box).filter (fun r : ℤ × ℤ => r.1 % 3 = r.2 % 3)
    (3 : QOmega) * ∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 1),
          (if (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)
          then (-1 : QOmega) ^ r.1 * (-1 : QOmega) ^ r.2 else 0) =
      ∑ q ∈ (box ×ˢ box).filter (fun q => q.2 % 3 = 1),
        if (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)
        then (-1 : QOmega) ^ q.1 * (-1 : QOmega) ^ q.2 *
          (if q.2 % 3 = 0 then 3 else if q.2 % 3 = 1 then -3 else 0)
        else 0 := by
  intro box uvSet
  have hsign_3m : ∀ m : ℤ, (-1 : QOmega) ^ (3 * m) = (-1 : QOmega) ^ m := by
    intro m
    have hne : (-1 : QOmega) ≠ 0 := by norm_num
    rw [show (3 : ℤ) * m = m + (2 : ℤ) * m by ring, zpow_add₀ hne, zpow_mul,
      (by norm_num : (-1 : QOmega) ^ (2 : ℤ) = 1), one_zpow, mul_one]
  have hsign_1_sub : ∀ x : ℤ, (-1 : QOmega) ^ (1 - x) = - ((-1 : QOmega) ^ x) := by
    intro x
    have hne : (-1 : QOmega) ≠ 0 := by norm_num
    rw [show (1 - x : ℤ) = 1 + (-x) by ring, zpow_add₀ hne, zpow_one, zpow_neg,
      ← inv_zpow, (by norm_num : (-1 : QOmega)⁻¹ = -1)]; ring
  rw [← Finset.sum_filter (p := fun r : ℤ × ℤ =>
        (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ)),
      ← Finset.sum_filter (p := fun q : ℤ × ℤ =>
        (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)),
      Finset.mul_sum]
  refine Finset.sum_bij' (fun r _ => ((1 - r.2) / 3, r.1)) (fun q _ => (q.2, 1 - 3 * q.1))
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hr ⊢
    have hnn1 : (0 : ℤ) ≤ 2 * r.1 ^ 2 - r.1 := quad_nonneg_2_1 r.1
    have hnn2 : (0 : ℤ) ≤ 4 * r.2 ^ 2 - 4 * r.2 := quad_nonneg_4_4 r.2
    have heq : (2 * r.1 ^ 2 - r.1) + (4 * r.2 ^ 2 - 4 * r.2) = (d : ℤ) := hr.2
    have hu_bd := quad_2_1_bound r.1 d (by omega)
    have hv_bd := quad_4_4_bound r.2 d (by omega)
    have hm : r.1 % 3 = r.2 % 3 := hr.1.1.2
    have hm1 : r.2 % 3 = 1 := hr.1.2
    have hr2 : r.2 = 1 - 3 * ((1 - r.2) / 3) := by omega
    have h36 : 36 * ((1 - r.2) / 3) ^ 2 - 12 * ((1 - r.2) / 3) = 4 * r.2 ^ 2 - 4 * r.2 := by
      conv_rhs => rw [hr2]
      ring
    have heq' : (36 * ((1 - r.2) / 3) ^ 2 - 12 * ((1 - r.2) / 3)) +
        (2 * r.1 ^ 2 - r.1) = (d : ℤ) := by
      rw [h36, add_comm]; exact heq
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, heq'⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, uvSet, box] at hq ⊢
    have hnn1 : (0 : ℤ) ≤ 36 * q.1 ^ 2 - 12 * q.1 := quad_nonneg_36_12 q.1
    have hnn2 : (0 : ℤ) ≤ 2 * q.2 ^ 2 - q.2 := quad_nonneg_2_1 q.2
    have heq : (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ) := hq.2
    have hm_bd := quad_36_12_bound q.1 d (by omega)
    have hw_bd := quad_2_1_bound q.2 d (by omega)
    have hm1 : q.2 % 3 = 1 := hq.1.2
    have h36 : 4 * (1 - 3 * q.1) ^ 2 - 4 * (1 - 3 * q.1) = 36 * q.1 ^ 2 - 12 * q.1 := by ring
    have heq' : (2 * q.2 ^ 2 - q.2) + (4 * (1 - 3 * q.1) ^ 2 - 4 * (1 - 3 * q.1)) = (d : ℤ) := by
      rw [h36, add_comm]; exact heq
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩, heq'⟩
  · intro r hr
    simp only [Finset.mem_filter] at hr
    exact Prod.ext rfl (by dsimp; omega)
  · intro q _
    exact Prod.ext (by dsimp; omega) rfl
  · intro r hr
    simp only [Finset.mem_filter, uvSet] at hr
    dsimp only
    have hmod1 : r.1 % 3 = 1 := by omega
    have hnot0 : r.1 % 3 ≠ 0 := by omega
    rw [if_neg hnot0, if_pos hmod1]
    have hr2 : r.2 = 1 - 3 * ((1 - r.2) / 3) := by omega
    have hs2 : (-1 : QOmega) ^ r.2 = - ((-1 : QOmega) ^ ((1 - r.2) / 3)) := by
      conv_lhs => rw [hr2]
      rw [hsign_1_sub, hsign_3m]
    rw [hs2]; ring

private lemma coeff_mul_box_conv (A B : QOmega⟦X⟧) (r : ℕ) (box : Finset ℤ)
    (pA pB : ℤ → ℤ) (hpA : ∀ x, 0 ≤ pA x) (hpB : ∀ x, 0 ≤ pB x)
    (gA gB : ℤ → QOmega)
    (hA : ∀ k ≤ r, A.coeff k = ∑ x ∈ box, if pA x = (k : ℤ) then gA x else 0)
    (hB : ∀ k ≤ r, B.coeff k = ∑ y ∈ box, if pB y = (k : ℤ) then gB y else 0) :
    (A * B).coeff r =
      ∑ p ∈ box ×ˢ box, if pA p.1 + pB p.2 = (r : ℤ) then gA p.1 * gB p.2 else 0 := by
  rw [PowerSeries.coeff_mul]
  calc ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal r, A.coeff pq.1 * B.coeff pq.2
      = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal r,
          (∑ x ∈ box, if pA x = (pq.1 : ℤ) then gA x else 0) *
            (∑ y ∈ box, if pB y = (pq.2 : ℤ) then gB y else 0) := by
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hpq' : pq.1 + pq.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        rw [hA pq.1 (by omega), hB pq.2 (by omega)]
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal r, ∑ p ∈ box ×ˢ box,
          (if pA p.1 = (pq.1 : ℤ) then gA p.1 else 0) *
            (if pB p.2 = (pq.2 : ℤ) then gB p.2 else 0) := by
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
    _ = ∑ p ∈ box ×ˢ box, ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal r,
          if pA p.1 = (pq.1 : ℤ) ∧ pB p.2 = (pq.2 : ℤ) then gA p.1 * gB p.2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun pq _ => ?_
        by_cases h1 : pA p.1 = (pq.1 : ℤ) <;> by_cases h2 : pB p.2 = (pq.2 : ℤ) <;>
          simp [h1, h2]
    _ = ∑ p ∈ box ×ˢ box, if pA p.1 + pB p.2 = (r : ℤ) then gA p.1 * gB p.2 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hnn1 : 0 ≤ pA p.1 := hpA p.1
        have hnn2 : 0 ≤ pB p.2 := hpB p.2
        split_ifs with heq
        · have ha : (pA p.1).toNat + (pB p.2).toNat = r := by omega
          rw [Finset.sum_eq_single ((pA p.1).toNat, (pB p.2).toNat)]
          · rw [if_pos ⟨by omega, by omega⟩]
          · intro pq _ hne
            rw [if_neg]
            intro ⟨h1, h2⟩
            apply hne; ext <;> dsimp <;> omega
          · intro hmem
            exfalso; exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr ha)
        · refine Finset.sum_eq_zero fun pq hpq => ?_
          have hpq' : pq.1 + pq.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
          rw [if_neg]
          intro ⟨h1, h2⟩
          apply heq; omega

private theorem wqb_aux :
    (3 : QOmega⟦X⟧) *
        (qPochInf (X ^ 12) (X ^ 12) * qPochInf (-X) (X ^ 12) * qPochInf (-X ^ 11) (X ^ 12)) *
        (qPochInf (X ^ 24) (X ^ 24) * qPochInf (X ^ 10) (X ^ 24) * qPochInf (X ^ 14) (X ^ 24)) =
      qPochInf (X ^ 24) (X ^ 24) * C (1 - QOmega.omega ^ 2) * qPochInf (X ^ 4) (X ^ 4) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) := by
  refine PowerSeries.ext fun d => ?_
  let M : ℕ := 4 * (d + 1)
  let box := Finset.Icc (-(M : ℤ)) M
  have hneg1 : (-X : QOmega⟦X⟧) = C (-1 : QOmega) * X ^ 1 := by simp
  have hneg2 : (-X ^ 11 : QOmega⟦X⟧) = C ((-1 : QOmega)⁻¹) * X ^ (12 - 1) := by simp
  have hL_jtp : ∀ r ≤ d, (qPochInf (X ^ 12 : QOmega⟦X⟧) (X ^ 12) * qPochInf (-X) (X ^ 12) *
        qPochInf (-X ^ 11) (X ^ 12)).coeff r =
      ∑ n ∈ box, if 6 * n ^ 2 - 5 * n = (r : ℤ) then 1 else 0 := by
    intro r hr
    rw [hneg1, hneg2, jtp_X_coeff (a := 12) (b := 1) (by omega) (by omega) (by omega)
      (-1 : QOmega) (by norm_num) r M (by omega)]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcond : (12 : ℤ) * n * (n - 1) + 2 * 1 * n = 2 * (r : ℤ) ↔ 6 * n ^ 2 - 5 * n = (r : ℤ) := by
      constructor <;> intro h <;> linarith
    have hs' : (-1 : QOmega) ^ n * (-1 : QOmega) ^ n = 1 := by
      rw [← mul_zpow]; norm_num
    simp only [hcond, hs']
  have hR_jtp24 : ∀ r ≤ d, (qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24) * qPochInf (X ^ 10) (X ^ 24) *
        qPochInf (X ^ 14) (X ^ 24)).coeff r =
      ∑ k ∈ box, if 12 * k ^ 2 - 2 * k = (r : ℤ) then (-1 : QOmega) ^ k else 0 := by
    intro r hr
    have h1 : (X ^ 10 : QOmega⟦X⟧) = C (1 : QOmega) * X ^ 10 := by simp
    have h2 : (X ^ 14 : QOmega⟦X⟧) = C ((1 : QOmega)⁻¹) * X ^ (24 - 10) := by simp
    rw [h1, h2, jtp_X_coeff (a := 24) (b := 10) (by omega) (by omega) (by omega)
      (1 : QOmega) one_ne_zero r M (by omega)]
    simp only [Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcond : (24 : ℤ) * k * (k - 1) + 2 * 10 * k = 2 * (r : ℤ) ↔
        12 * k ^ 2 - 2 * k = (r : ℤ) := by
      constructor <;> intro h <;> linarith
    simp only [hcond, one_zpow, mul_one]
  have hLHS : ((3 : QOmega⟦X⟧) *
      (qPochInf (X ^ 12) (X ^ 12) * qPochInf (-X) (X ^ 12) * qPochInf (-X ^ 11) (X ^ 12)) *
      (qPochInf (X ^ 24) (X ^ 24) * qPochInf (X ^ 10) (X ^ 24) * qPochInf (X ^ 14) (X ^ 24))).coeff d =
      3 * ∑ p ∈ box ×ˢ box,
        if (6 * p.1 ^ 2 - 5 * p.1) + (12 * p.2 ^ 2 - 2 * p.2) = (d : ℤ)
        then (-1 : QOmega) ^ p.2 else 0 := by
    have h3 : ∀ a b : QOmega⟦X⟧, (3 : QOmega⟦X⟧) * a * b = C (3 : QOmega) * (a * b) := fun a b => by
      rw [map_ofNat]; ring
    rw [h3, PowerSeries.coeff_C_mul]
    congr 1
    simpa using coeff_mul_box_conv _ _ d box (fun n => 6 * n ^ 2 - 5 * n) (fun k => 12 * k ^ 2 - 2 * k)
      quad_nonneg_6_5 quad_nonneg_12_2 (fun _ => 1) (fun k => (-1 : QOmega) ^ k) hL_jtp hR_jtp24
  have hw_ne : QOmega.omega ≠ 0 := by
    intro h; have := congrArg QOmega.im h; change (1 : ℚ) = 0 at this; norm_num at this
  have hw2_ne : QOmega.omega ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hwinv1 : (QOmega.omega)⁻¹ = QOmega.omega ^ 2 := by
    rw [inv_eq_of_mul_eq_one_right]
    calc QOmega.omega * QOmega.omega ^ 2 = QOmega.omega ^ 3 := by ring
      _ = 1 := QOmega.omega_cube
  have hwinv2 : (QOmega.omega ^ 2)⁻¹ = QOmega.omega := by
    rw [inv_eq_of_mul_eq_one_right]
    calc QOmega.omega ^ 2 * QOmega.omega = QOmega.omega ^ 3 := by ring
      _ = 1 := QOmega.omega_cube
  have hR_jtp4 : ∀ r ≤ d,
      (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4))).coeff r =
      ∑ w ∈ box,
        if 2 * w ^ 2 - w = (r : ℤ)
        then (-1 : QOmega) ^ w * (QOmega.omega ^ w - QOmega.omega * (QOmega.omega ^ 2) ^ w) else 0 := by
    intro r hr
    have hmul_sub : qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) *
          (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
            C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
              qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) =
        (qPochInf (X ^ 4) (X ^ 4) * qPochInf (C QOmega.omega * X) (X ^ 4) *
            qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)) -
          C QOmega.omega * (qPochInf (X ^ 4) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) := by ring
    rw [hmul_sub, map_sub, PowerSeries.coeff_C_mul]
    have h1 : (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) * qPochInf (C QOmega.omega * X) (X ^ 4) *
          qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)).coeff r =
        ∑ w ∈ box, if 2 * w ^ 2 - w = (r : ℤ)
          then (-1 : QOmega) ^ w * QOmega.omega ^ w else 0 := by
      rw [show C (QOmega.omega ^ 2) * X ^ 3 = (C QOmega.omega⁻¹ * X ^ 3 : QOmega⟦X⟧) by rw [hwinv1]]
      exact jtp_X4_coeff QOmega.omega hw_ne r M (by omega)
    have h2 : (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
          qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)).coeff r =
        ∑ w ∈ box, if 2 * w ^ 2 - w = (r : ℤ)
          then (-1 : QOmega) ^ w * (QOmega.omega ^ 2) ^ w else 0 := by
      rw [show C QOmega.omega * X ^ 3 = (C (QOmega.omega ^ 2)⁻¹ * X ^ 3 : QOmega⟦X⟧) by rw [hwinv2]]
      exact jtp_X4_coeff (QOmega.omega ^ 2) hw2_ne r M (by omega)
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hRHS : (qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24) * C (1 - QOmega.omega ^ 2) *
      (qPochInf (X ^ 4) (X ^ 4) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)))).coeff d =
      ∑ q ∈ box ×ˢ box,
        if (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)
        then (-1 : QOmega) ^ q.1 * (-1 : QOmega) ^ q.2 *
          (if q.2 % 3 = 0 then 3 else if q.2 % 3 = 1 then -3 else 0)
        else 0 := by
    have hassoc : ∀ A B C : QOmega⟦X⟧, A * B * C = B * (A * C) := fun _ _ _ => by ring
    rw [hassoc, PowerSeries.coeff_C_mul]
    rw [coeff_mul_box_conv _ _ d box (fun m => 36 * m ^ 2 - 12 * m) (fun w => 2 * w ^ 2 - w)
      quad_nonneg_36_12 quad_nonneg_2_1 (fun m => (-1 : QOmega) ^ m)
      (fun w => (-1 : QOmega) ^ w * (QOmega.omega ^ w - QOmega.omega * (QOmega.omega ^ 2) ^ w))
      (fun r _ => pentagonal_X24_coeff r M (by omega)) hR_jtp4]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases heq : (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)
    · rw [if_pos heq, if_pos heq]
      calc (1 - QOmega.omega ^ 2) *
            ((-1 : QOmega) ^ q.1 * ((-1 : QOmega) ^ q.2 *
              (QOmega.omega ^ q.2 - QOmega.omega * (QOmega.omega ^ 2) ^ q.2)))
          = (-1 : QOmega) ^ q.1 * (-1 : QOmega) ^ q.2 *
              ((1 - QOmega.omega ^ 2) * (QOmega.omega ^ q.2 - QOmega.omega * (QOmega.omega ^ 2) ^ q.2)) := by ring
        _ = _ := by rw [qOmega_factor_mod3_wqb q.2]
    · rw [if_neg heq, if_neg heq, mul_zero]
  have hassoc0 : ∀ A B C D : QOmega⟦X⟧, A * B * C * D = A * B * (C * D) := fun _ _ _ _ => by ring
  rw [hLHS, hassoc0, hRHS]
  have hM_eq : (M : ℤ) = 4 * ((d : ℤ) + 1) := by omega
  rw [wqb_uv_bij d M hM_eq]
  let uvSet := (box ×ˢ box).filter (fun r : ℤ × ℤ => r.1 % 3 = r.2 % 3)
  change (3 : QOmega) * ∑ r ∈ uvSet, _ = _
  have hsplit_v := finset_split_mod3_left uvSet
  have hd01 : Disjoint (uvSet.filter (fun r => r.2 % 3 = 0))
      (uvSet.filter (fun r => r.2 % 3 = 1)) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hd012 : Disjoint (uvSet.filter (fun r => r.2 % 3 = 0) ∪
      uvSet.filter (fun r => r.2 % 3 = 1)) (uvSet.filter (fun r => r.2 % 3 = 2)) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [hsplit_v, Finset.sum_union hd012, Finset.sum_union hd01]
  have hv2 := wqb_v2_zero d M hM_eq
  have hv0 := wqb_v0_eq d M hM_eq
  have hv1 := wqb_v1_eq d M hM_eq
  dsimp only at hv2 hv0 hv1
  change (∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 2), _) = 0 at hv2
  change (3 : QOmega) * ∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 0), _ =
    ∑ q ∈ (box ×ˢ box).filter (fun q => q.2 % 3 = 0), _ at hv0
  change (3 : QOmega) * ∑ r ∈ uvSet.filter (fun r => r.2 % 3 = 1), _ =
    ∑ q ∈ (box ×ˢ box).filter (fun q => q.2 % 3 = 1), _ at hv1
  rw [hv2, add_zero, mul_add, hv0, hv1]
  have hbox_split := finset_split_mod3_left (box ×ˢ box)
  have hqd01 : Disjoint ((box ×ˢ box).filter (fun q => q.2 % 3 = 0))
      ((box ×ˢ box).filter (fun q => q.2 % 3 = 1)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hqd012 : Disjoint ((box ×ˢ box).filter (fun q => q.2 % 3 = 0) ∪
      (box ×ˢ box).filter (fun q => q.2 % 3 = 1)) ((box ×ˢ box).filter (fun q => q.2 % 3 = 2)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hq2_zero : (∑ q ∈ (box ×ˢ box).filter (fun q => q.2 % 3 = 2),
      if (36 * q.1 ^ 2 - 12 * q.1) + (2 * q.2 ^ 2 - q.2) = (d : ℤ)
      then (-1 : QOmega) ^ q.1 * (-1 : QOmega) ^ q.2 *
        (if q.2 % 3 = 0 then 3 else if q.2 % 3 = 1 then -3 else 0)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    simp only [Finset.mem_filter] at hq
    have hnot0 : q.2 % 3 ≠ 0 := by omega
    have hnot1 : q.2 % 3 ≠ 1 := by omega
    simp [hnot0, hnot1]
  conv_rhs => rw [hbox_split, Finset.sum_union hqd012, hq2_zero, add_zero, Finset.sum_union hqd01]

private theorem wqb :
    (3 : QOmega⟦X⟧) * qPochInf (X ^ 2) (X ^ 12) * qPochInf (X ^ 10) (X ^ 12) =
      C (1 - QOmega.omega ^ 2) * qPochInf X (X ^ 12) * qPochInf (X ^ 4) (X ^ 12) *
        qPochInf (X ^ 8) (X ^ 12) * qPochInf (X ^ 11) (X ^ 12) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) := by
  have hQ4 : (X ^ 4 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hQ12 : (X ^ 12 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hQ24 : (X ^ 24 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hne12 : (qPochInf (X ^ 12 : QOmega⟦X⟧) (X ^ 12)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ12 (by rw [hQ12]; exact zero_ne_one)
  have hne24 : (qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ24 (by rw [hQ24]; exact zero_ne_one)
  have hassocL1 : ∀ inv24 c3 p12 pn1 pn11 p24 p10 p14 : QOmega⟦X⟧,
      inv24 * (c3 * (p12 * pn1 * pn11) * (p24 * p10 * p14)) =
        (inv24 * p24) * (c3 * p12 * (pn1 * pn11) * (p10 * p14)) := fun _ _ _ _ _ _ _ _ => by ring
  have hassocR1 : ∀ inv24 p24 cOm p4 diff : QOmega⟦X⟧,
      inv24 * (p24 * cOm * p4 * diff) = (inv24 * p24) * (cOm * p4 * diff) :=
    fun _ _ _ _ _ => by ring
  have hassocL2a : ∀ p1 p11 c3 p12 pn1 pn11 p10 p14 : QOmega⟦X⟧,
      p1 * p11 * (c3 * p12 * (pn1 * pn11) * (p10 * p14)) =
        c3 * p12 * (p1 * pn1) * (p11 * pn11) * (p10 * p14) := fun _ _ _ _ _ _ _ _ => by ring
  have hassocL2b : ∀ c3 p12 p2_24 p22_24 p10_24 p14_24 : QOmega⟦X⟧,
      c3 * p12 * p2_24 * p22_24 * (p10_24 * p14_24) =
        p12 * (c3 * (p2_24 * p14_24) * (p10_24 * p22_24)) := fun _ _ _ _ _ _ => by ring
  have hassocR2 : ∀ p1 p11 cOm p4_12 p8_12 p12 diff : QOmega⟦X⟧,
      p1 * p11 * (cOm * (p4_12 * p8_12 * p12) * diff) =
        p12 * (cOm * p1 * p4_12 * p8_12 * p11 * diff) := fun _ _ _ _ _ _ _ => by ring
  have haux := congrArg (psInv (qPochInf (X ^ 24 : QOmega⟦X⟧) (X ^ 24)) * ·) wqb_aux
  conv_lhs at haux => rw [hassocL1]
  conv_rhs at haux => rw [hassocR1]
  rw [mul_psInv_cancel hne24, one_mul, one_mul] at haux
  have hmul := congrArg (qPochInf (X : QOmega⟦X⟧) (X ^ 12) * qPochInf (X ^ 11) (X ^ 12) * ·) haux
  have h1_neg : qPochInf (X : QOmega⟦X⟧) (X ^ 12) * qPochInf (-X) (X ^ 12) =
      qPochInf (X ^ 2) (X ^ 24) := by
    rw [qPochInf_mul_neg X (X ^ 12) hQ12]
    have hp : ((X ^ 12 : QOmega⟦X⟧) ^ 2) = X ^ 24 := by ring
    rw [hp]
  have h11_neg : qPochInf (X ^ 11 : QOmega⟦X⟧) (X ^ 12) * qPochInf (-X ^ 11) (X ^ 12) =
      qPochInf (X ^ 22) (X ^ 24) := by
    rw [qPochInf_mul_neg (X ^ 11) (X ^ 12) hQ12]
    have hp1 : ((X ^ 11 : QOmega⟦X⟧) ^ 2) = X ^ 22 := by ring
    have hp2 : ((X ^ 12 : QOmega⟦X⟧) ^ 2) = X ^ 24 := by ring
    rw [hp1, hp2]
  have h2_ev : qPochInf (X ^ 2 : QOmega⟦X⟧) (X ^ 12) =
      qPochInf (X ^ 2) (X ^ 24) * qPochInf (X ^ 14) (X ^ 24) := by
    rw [qPochInf_split_even_odd (X ^ 2) (X ^ 12) hQ12]
    have hp1 : ((X ^ 12 : QOmega⟦X⟧) ^ 2) = X ^ 24 := by ring
    have hp2 : (X ^ 2 : QOmega⟦X⟧) * X ^ 12 = X ^ 14 := by ring
    rw [hp1, hp2]
  have h10_ev : qPochInf (X ^ 10 : QOmega⟦X⟧) (X ^ 12) =
      qPochInf (X ^ 10) (X ^ 24) * qPochInf (X ^ 22) (X ^ 24) := by
    rw [qPochInf_split_even_odd (X ^ 10) (X ^ 12) hQ12]
    have hp1 : ((X ^ 12 : QOmega⟦X⟧) ^ 2) = X ^ 24 := by ring
    have hp2 : (X ^ 10 : QOmega⟦X⟧) * X ^ 12 = X ^ 22 := by ring
    rw [hp1, hp2]
  have h4_3 : qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4) =
      qPochInf (X ^ 4) (X ^ 12) * qPochInf (X ^ 8) (X ^ 12) * qPochInf (X ^ 12) (X ^ 12) := by
    rw [qPochInf_split_3 (X ^ 4) (X ^ 4) hQ4]
    have hp1 : ((X ^ 4 : QOmega⟦X⟧) ^ 3) = X ^ 12 := by ring
    have hp2 : (X ^ 4 : QOmega⟦X⟧) * X ^ 4 = X ^ 8 := by ring
    have hp3 : (X ^ 4 : QOmega⟦X⟧) * (X ^ 4) ^ 2 = X ^ 12 := by ring
    rw [hp1, hp2, hp3]
  rw [hassocL2a, h1_neg, h11_neg, hassocL2b, ← h2_ev, ← h10_ev, h4_3, hassocR2] at hmul
  have hcan := congrArg (psInv (qPochInf (X ^ 12 : QOmega⟦X⟧) (X ^ 12)) * ·) hmul
  simp_rw [← mul_assoc, mul_psInv_cancel hne12, one_mul] at hcan
  exact hcan

end Block1b_JTP_WQA

section Block2_Rosengren

private noncomputable abbrev C₂ (u : QOmega⟦X⟧) : (QOmega⟦X⟧)⟦X⟧ := PowerSeries.C u

private lemma two_mul_tri_div_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have hdvd : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * (k - 1), ?_⟩
      rw [hm]; ring
    · refine ⟨k * m, ?_⟩
      have hk1 : k - 1 = 2 * m := by omega
      rw [hk1]; ring
  exact Nat.mul_div_cancel' hdvd

private lemma tri_succ_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h1 := two_mul_tri_div_two (a + b)
  have h2 := two_mul_tri_div_two a
  have h3 := two_mul_tri_div_two b
  have hprod : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have hsub1 : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
        have hsub2 : a' + 1 - 1 = a' := by omega
        have hsub3 : b' + 1 - 1 = b' := by omega
        rw [hsub1, hsub2, hsub3]
        ring
  omega

private lemma coeff_mul_eq_double_sum {R : Type*} [CommRing R] (A B : R⟦X⟧) (N : ℕ) :
    (A * B).coeff N = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      if a + b = N then A.coeff a * B.coeff b else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  symm
  rw [Finset.sum_eq_single (N - a)]
  · rw [if_pos (by omega)]
  · intro b _ hne
    rw [if_neg]; omega
  · intro hmem
    exfalso; exact hmem (Finset.mem_range.mpr (by omega))

private noncomputable def JOp (Q : QOmega⟦X⟧) (H : (QOmega⟦X⟧)⟦X⟧) : QOmega⟦X⟧ :=
  ∑' N : ℕ, Q ^ (N * (N - 1) / 2) * H.coeff N

private lemma order_ge_JOp_term {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (H : (QOmega⟦X⟧)⟦X⟧) (N : ℕ) :
    ((N - 1 : ℕ) : ENat) ≤ (Q ^ (N * (N - 1) / 2) * H.coeff N).order := by
  have hle : N - 1 ≤ N * (N - 1) / 2 := by
    cases N with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ m =>
        have h1 : m + 1 ≤ (m + 2) * (m + 1) / 2 := by
          have htwo := two_mul_tri_div_two (m + 2)
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub] at htwo
          nlinarith
        simpa using h1
  exact (show ((N - 1 : ℕ) : ENat) ≤ ((N * (N - 1) / 2 : ℕ) : ENat) by exact_mod_cast hle).trans
    ((pow_order_ge hQ _).trans (order_le_mul_right _ _))

private lemma tsum_coeff_eq_sum_of_order_gt {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hsum : Summable g) (d M : ℕ)
    (hg : ∀ s ≥ M, (d : ENat) < (g s).order) :
    (∑' s : ℕ, g s).coeff d = ∑ s ∈ Finset.range M, (g s).coeff d := by
  rw [hsum.map_tsum _ (WithPiTopology.continuous_coeff R d)]
  exact tsum_eq_sum fun s hs =>
    PowerSeries.coeff_of_lt_order d (hg s (Nat.not_lt.mp (Finset.mem_range.not.mp hs)))

private lemma summable_JOp {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0) (H : (QOmega⟦X⟧)⟦X⟧) :
    Summable (fun N : ℕ => Q ^ (N * (N - 1) / 2) * H.coeff N) := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 2, ?_⟩
  intro N hN
  have hlt : (n : ENat) < ((N - 1 : ℕ) : ENat) := by exact_mod_cast (by omega : n < N - 1)
  exact hlt.trans_le (order_ge_JOp_term hQ H N)

private lemma coeff_JOp {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (H : (QOmega⟦X⟧)⟦X⟧) (d : ℕ) :
    (JOp Q H).coeff d =
      ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * H.coeff N).coeff d := by
  unfold JOp
  refine tsum_coeff_eq_sum_of_order_gt (summable_JOp hQ H) d (d + 2) ?_
  intro N hN
  have h1 : (d : ENat) < ((N - 1 : ℕ) : ENat) := by exact_mod_cast (by omega : d < N - 1)
  exact h1.trans_le (order_ge_JOp_term hQ H N)

private lemma JOp_add {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0) (A B : (QOmega⟦X⟧)⟦X⟧) :
    JOp Q (A + B) = JOp Q A + JOp Q B := by
  unfold JOp
  have hfn : (fun N : ℕ => Q ^ (N * (N - 1) / 2) * (A + B).coeff N) =
      fun N => Q ^ (N * (N - 1) / 2) * A.coeff N + Q ^ (N * (N - 1) / 2) * B.coeff N := by
    funext N; simp [mul_add]
  rw [hfn]
  exact (summable_JOp hQ A).tsum_add (summable_JOp hQ B)

private lemma JOp_sub {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0) (A B : (QOmega⟦X⟧)⟦X⟧) :
    JOp Q (A - B) = JOp Q A - JOp Q B := by
  unfold JOp
  have hfn : (fun N : ℕ => Q ^ (N * (N - 1) / 2) * (A - B).coeff N) =
      fun N => Q ^ (N * (N - 1) / 2) * A.coeff N - Q ^ (N * (N - 1) / 2) * B.coeff N := by
    funext N; simp [mul_sub]
  rw [hfn]
  exact (summable_JOp hQ A).tsum_sub (summable_JOp hQ B)

private lemma JOp_C_mul {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (c : QOmega⟦X⟧) (H : (QOmega⟦X⟧)⟦X⟧) :
    JOp Q (C₂ c * H) = c * JOp Q H := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_JOp hQ, PowerSeries.coeff_mul]
  calc ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * (C₂ c * H).coeff N).coeff d
      = ∑ N ∈ Finset.range (d + 2), (c * (Q ^ (N * (N - 1) / 2) * H.coeff N)).coeff d := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [PowerSeries.coeff_C_mul]; ring_nf
    _ = ∑ N ∈ Finset.range (d + 2), ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
          c.coeff pq.1 * (Q ^ (N * (N - 1) / 2) * H.coeff N).coeff pq.2 := by
        refine Finset.sum_congr rfl fun N _ => PowerSeries.coeff_mul _ _ _
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, c.coeff pq.1 *
          ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * H.coeff N).coeff pq.2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ => by rw [Finset.mul_sum]
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, c.coeff pq.1 * (JOp Q H).coeff pq.2 := by
        refine Finset.sum_congr rfl fun pq hpq => ?_
        congr 1
        have hpq' : pq.1 + pq.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        unfold JOp
        symm
        refine tsum_coeff_eq_sum_of_order_gt (summable_JOp hQ H) pq.2 (d + 2) ?_
        intro N hN
        have h1 : (pq.2 : ENat) < ((N - 1 : ℕ) : ENat) := by
          exact_mod_cast (by omega : pq.2 < N - 1)
        exact h1.trans_le (order_ge_JOp_term hQ H N)

private lemma JOp_ZVar_mul {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0) (H : (QOmega⟦X⟧)⟦X⟧) :
    JOp Q (ZVar * H) = JOp Q (substQ Q H) := by
  refine PowerSeries.ext fun d => ?_
  rw [coeff_JOp hQ, coeff_JOp hQ]
  have hz0 : (Q ^ (0 * (0 - 1) / 2) * (ZVar * H).coeff 0).coeff d = 0 := by
    have hcoeff : (ZVar * H).coeff 0 = 0 := by simp [ZVar]
    simp [hcoeff]
  have hsl : ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * (ZVar * H).coeff N).coeff d =
      ∑ N ∈ Finset.range (d + 1), (Q ^ ((N + 1) * N / 2) * H.coeff N).coeff d := by
    rw [Finset.sum_range_succ', hz0, add_zero]
    refine Finset.sum_congr rfl fun N _ => ?_
    change (Q ^ ((N + 1) * (N + 1 - 1) / 2) * (PowerSeries.X * H).coeff (N + 1)).coeff d = _
    rw [PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel]
  have hsr : ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * (substQ Q H).coeff N).coeff d =
      ∑ N ∈ Finset.range (d + 1), (Q ^ ((N + 1) * N / 2) * H.coeff N).coeff d := by
    rw [Finset.sum_range_succ (n := d + 1)]
    have hlast : (Q ^ ((d + 1) * ((d + 1) - 1) / 2) * (substQ Q H).coeff (d + 1)).coeff d = 0 := by
      refine PowerSeries.coeff_of_lt_order d ?_
      have hsub_ge : d + 1 ≤ (d + 1) * ((d + 1) - 1) / 2 + (d + 1) := by omega
      rw [coeff_substQ, ← mul_assoc, ← pow_add]
      have hlt : (d : ENat) < (((d + 1) * ((d + 1) - 1) / 2 + (d + 1) : ℕ) : ENat) := by
        exact_mod_cast (by omega : d < (d + 1) * ((d + 1) - 1) / 2 + (d + 1))
      exact hlt.trans_le ((pow_order_ge hQ _).trans (order_le_mul_right _ _))
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun N _ => ?_
    have htri : (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
      simpa using tri_succ_add N 1
    rw [coeff_substQ, ← mul_assoc, ← pow_add, ← htri]
  rw [hsl, hsr]

private lemma JOp_ZVar_pow_mul {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (n : ℕ) (H : (QOmega⟦X⟧)⟦X⟧) :
    JOp Q (ZVar ^ n * H) = Q ^ (n * (n - 1) / 2) * JOp Q (substQ (Q ^ n) H) := by
  induction n generalizing H with
  | zero => simp [substQ_one_left]
  | succ n ih =>
    have h1 : ZVar ^ (n + 1) * H = ZVar ^ n * (ZVar * H) := by rw [pow_succ]; ring
    rw [h1, ih (ZVar * H)]
    have hsub : substQ (Q ^ n) (ZVar * H) = C₂ (Q ^ n) * (ZVar * substQ (Q ^ n) H) := by
      rw [substQ_mul, substQ_ZVar]; ring
    rw [hsub, JOp_C_mul hQ, JOp_ZVar_mul hQ, substQ_substQ, ← pow_succ']
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      simpa using tri_succ_add n 1
    rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add, ← htri]

private lemma mul_left_cancel_of_coeff_zero_one {P A B : (QOmega⟦X⟧)⟦X⟧}
    (hP0 : P.coeff 0 = 1) (heq : P * A = P * B) : A = B := by
  refine PowerSeries.ext fun N => ?_
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hcoeff := congrArg (PowerSeries.coeff (R := QOmega⟦X⟧) N) heq
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hcoeff
    have hsplit : ∀ F : (QOmega⟦X⟧)⟦X⟧,
        (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal N, P.coeff pq.1 * F.coeff pq.2) =
          F.coeff N + ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal N).erase (0, N),
            P.coeff pq.1 * F.coeff pq.2 := by
      intro F
      have h0N : (0, N) ∈ Finset.HasAntidiagonal.antidiagonal N :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add N)
      rw [← Finset.add_sum_erase _ _ h0N, hP0, one_mul]
    rw [hsplit A, hsplit B] at hcoeff
    have hsum : ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal N).erase (0, N),
          P.coeff pq.1 * A.coeff pq.2 =
        ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal N).erase (0, N),
          P.coeff pq.1 * B.coeff pq.2 := by
      refine Finset.sum_congr rfl fun pq hpq => ?_
      rcases Finset.mem_erase.mp hpq with ⟨hne, hmem⟩
      have hpq' : pq.1 + pq.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      have hlt : pq.2 < N := by
        by_contra hge
        have hp1 : pq.1 = 0 := by omega
        have hp2 : pq.2 = N := by omega
        exact hne (Prod.ext hp1 hp2)
      rw [ih pq.2 hlt]
    rw [hsum] at hcoeff
    exact add_right_cancel hcoeff

private lemma eq_of_qdiff {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (P S H₁ H₂ : (QOmega⟦X⟧)⟦X⟧) (hP0 : P.coeff 0 = 1) (hS0 : S.coeff 0 = 1)
    (hH0 : H₁.coeff 0 = H₂.coeff 0)
    (heq₁ : P * H₁ = S * substQ Q H₁) (heq₂ : P * H₂ = S * substQ Q H₂) :
    H₁ = H₂ := by
  refine PowerSeries.ext fun N => ?_
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => exact hH0
    | succ m =>
      have hc1 := congrArg (PowerSeries.coeff (R := QOmega⟦X⟧) (m + 1)) heq₁
      have hc2 := congrArg (PowerSeries.coeff (R := QOmega⟦X⟧) (m + 1)) heq₂
      have hcoeff_P : ∀ H : (QOmega⟦X⟧)⟦X⟧,
          (P * H).coeff (m + 1) = H.coeff (m + 1) +
            ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
              P.coeff pq.1 * H.coeff pq.2 := by
        intro H
        have h0m : (0, m + 1) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))
        rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ h0m, hP0, one_mul]
      have hcoeff_S : ∀ H : (QOmega⟦X⟧)⟦X⟧,
          (S * substQ Q H).coeff (m + 1) = Q ^ (m + 1) * H.coeff (m + 1) +
            ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
              S.coeff pq.1 * (Q ^ pq.2 * H.coeff pq.2) := by
        intro H
        have h0m : (0, m + 1) ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add (m + 1))
        rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ h0m, hS0, one_mul, coeff_substQ]
        congr 1
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [coeff_substQ]
      have htailP :
          ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
            P.coeff pq.1 * H₁.coeff pq.2 =
          ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
            P.coeff pq.1 * H₂.coeff pq.2 := by
        refine Finset.sum_congr rfl fun pq hpq => ?_
        rcases Finset.mem_erase.mp hpq with ⟨hne, hmem⟩
        have hpq' : pq.1 + pq.2 = m + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        have hlt : pq.2 < m + 1 := by
          by_contra hge
          have hp1 : pq.1 = 0 := by omega
          have hp2 : pq.2 = m + 1 := by omega
          exact hne (Prod.ext hp1 hp2)
        rw [ih pq.2 hlt]
      have htailS :
          ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
            S.coeff pq.1 * (Q ^ pq.2 * H₁.coeff pq.2) =
          ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
            S.coeff pq.1 * (Q ^ pq.2 * H₂.coeff pq.2) := by
        refine Finset.sum_congr rfl fun pq hpq => ?_
        rcases Finset.mem_erase.mp hpq with ⟨hne, hmem⟩
        have hpq' : pq.1 + pq.2 = m + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        have hlt : pq.2 < m + 1 := by
          by_contra hge
          have hp1 : pq.1 = 0 := by omega
          have hp2 : pq.2 = m + 1 := by omega
          exact hne (Prod.ext hp1 hp2)
        rw [ih pq.2 hlt]
      rw [hcoeff_P, hcoeff_S] at hc1 hc2
      have hsub : (1 - Q ^ (m + 1)) * H₁.coeff (m + 1) = (1 - Q ^ (m + 1)) * H₂.coeff (m + 1) := by
        have h1 : H₁.coeff (m + 1) - Q ^ (m + 1) * H₁.coeff (m + 1) =
            H₂.coeff (m + 1) - Q ^ (m + 1) * H₂.coeff (m + 1) := by
          calc H₁.coeff (m + 1) - Q ^ (m + 1) * H₁.coeff (m + 1)
              = (H₁.coeff (m + 1) +
                  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    P.coeff pq.1 * H₁.coeff pq.2) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₁.coeff pq.2 - Q ^ (m + 1) * H₁.coeff (m + 1) := by ring
            _ = (Q ^ (m + 1) * H₁.coeff (m + 1) +
                  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    S.coeff pq.1 * (Q ^ pq.2 * H₁.coeff pq.2)) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₁.coeff pq.2 - Q ^ (m + 1) * H₁.coeff (m + 1) := by
                rw [hc1]
            _ = (∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    S.coeff pq.1 * (Q ^ pq.2 * H₁.coeff pq.2)) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₁.coeff pq.2 := by ring
            _ = (∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    S.coeff pq.1 * (Q ^ pq.2 * H₂.coeff pq.2)) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₂.coeff pq.2 := by rw [htailS, htailP]
            _ = (Q ^ (m + 1) * H₂.coeff (m + 1) +
                  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    S.coeff pq.1 * (Q ^ pq.2 * H₂.coeff pq.2)) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₂.coeff pq.2 - Q ^ (m + 1) * H₂.coeff (m + 1) := by ring
            _ = (H₂.coeff (m + 1) +
                  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                    P.coeff pq.1 * H₂.coeff pq.2) -
                ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (m + 1)).erase (0, m + 1),
                  P.coeff pq.1 * H₂.coeff pq.2 - Q ^ (m + 1) * H₂.coeff (m + 1) := by
                rw [← hc2]
            _ = H₂.coeff (m + 1) - Q ^ (m + 1) * H₂.coeff (m + 1) := by ring
        calc (1 - Q ^ (m + 1)) * H₁.coeff (m + 1)
            = H₁.coeff (m + 1) - Q ^ (m + 1) * H₁.coeff (m + 1) := by ring
          _ = H₂.coeff (m + 1) - Q ^ (m + 1) * H₂.coeff (m + 1) := h1
          _ = (1 - Q ^ (m + 1)) * H₂.coeff (m + 1) := by ring
      have hne : (1 - Q ^ (m + 1)).constantCoeff ≠ 0 := by
        simp [hQ]
      have hmul := congrArg (psInv (1 - Q ^ (m + 1)) * ·) hsub
      simpa [← mul_assoc, mul_psInv_cancel hne] using hmul

private noncomputable def qBinomSeries (a u Q : QOmega⟦X⟧) : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n => qPoch a Q n * psInv (qPoch Q Q n) * u ^ n

private noncomputable def eulerOneSeries (u Q : QOmega⟦X⟧) : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n => psInv (qPoch Q Q n) * u ^ n

@[simp]
private lemma qBinomSeries_coeff_zero (a u Q : QOmega⟦X⟧) :
    (qBinomSeries a u Q).coeff 0 = 1 := by
  simp [qBinomSeries, qPoch_zero, psInv_one]

@[simp]
private lemma eulerOneSeries_coeff_zero (u Q : QOmega⟦X⟧) :
    (eulerOneSeries u Q).coeff 0 = 1 := by
  simp [eulerOneSeries, qPoch_zero, psInv_one]

private lemma qBinomSeries_qdiff {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (a u : QOmega⟦X⟧) :
    (1 - C₂ u * ZVar) * qBinomSeries a u Q =
      (1 - C₂ (a * u) * ZVar) * substQ Q (qBinomSeries a u Q) := by
  refine PowerSeries.ext fun r => ?_
  cases r with
  | zero =>
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Finset.sum_singleton]
    simp [ZVar, coeff_substQ]
  | succ m =>
    have hl : ((1 - C₂ u * ZVar) * qBinomSeries a u Q).coeff (m + 1) =
        (qBinomSeries a u Q).coeff (m + 1) - u * (qBinomSeries a u Q).coeff m := by
      rw [sub_mul, one_mul, map_sub]
      congr 1
      rw [show C₂ u * ZVar * qBinomSeries a u Q =
        PowerSeries.X * (C₂ u * qBinomSeries a u Q) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    have hr : ((1 - C₂ (a * u) * ZVar) * substQ Q (qBinomSeries a u Q)).coeff (m + 1) =
        Q ^ (m + 1) * (qBinomSeries a u Q).coeff (m + 1) -
          a * u * Q ^ m * (qBinomSeries a u Q).coeff m := by
      rw [sub_mul, one_mul, map_sub, coeff_substQ]
      congr 1
      rw [show C₂ (a * u) * ZVar * substQ Q (qBinomSeries a u Q) =
        PowerSeries.X * (C₂ (a * u) * substQ Q (qBinomSeries a u Q)) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_substQ]
      ring
    rw [hl, hr]
    simp only [qBinomSeries, PowerSeries.coeff_mk]
    have hrec : (1 - Q ^ (m + 1)) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) =
        u * (1 - a * Q ^ m) * (qPoch a Q m * psInv (qPoch Q Q m) * u ^ m) := by
      calc (1 - Q ^ (m + 1)) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1))
          = qPoch a Q (m + 1) * ((1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))) * u ^ (m + 1) := by
            ring
        _ = (qPoch a Q m * (1 - a * Q ^ m)) * psInv (qPoch Q Q m) * (u * u ^ m) := by
            rw [one_sub_mul_psInv_qPoch hQ m, qPoch_succ, pow_succ']
        _ = u * (1 - a * Q ^ m) * (qPoch a Q m * psInv (qPoch Q Q m) * u ^ m) := by ring
    calc qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1) -
          u * (qPoch a Q m * psInv (qPoch Q Q m) * u ^ m)
        = Q ^ (m + 1) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) +
          ((1 - Q ^ (m + 1)) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) -
            u * (qPoch a Q m * psInv (qPoch Q Q m) * u ^ m)) := by ring
      _ = Q ^ (m + 1) * (qPoch a Q (m + 1) * psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) -
            a * u * Q ^ m * (qPoch a Q m * psInv (qPoch Q Q m) * u ^ m) := by
          rw [hrec]; ring

private lemma eulerOneSeries_qdiff {Q : QOmega⟦X⟧} (hQ : Q.constantCoeff = 0)
    (u : QOmega⟦X⟧) :
    (1 - C₂ u * ZVar) * eulerOneSeries u Q = substQ Q (eulerOneSeries u Q) := by
  refine PowerSeries.ext fun r => ?_
  cases r with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [ZVar, coeff_substQ]
  | succ m =>
    have hl : ((1 - C₂ u * ZVar) * eulerOneSeries u Q).coeff (m + 1) =
        (eulerOneSeries u Q).coeff (m + 1) - u * (eulerOneSeries u Q).coeff m := by
      rw [sub_mul, one_mul, map_sub]
      congr 1
      rw [show C₂ u * ZVar * eulerOneSeries u Q =
        PowerSeries.X * (C₂ u * eulerOneSeries u Q) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [hl, coeff_substQ]
    simp only [eulerOneSeries, PowerSeries.coeff_mk]
    have hrec : (1 - Q ^ (m + 1)) * (psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) =
        u * (psInv (qPoch Q Q m) * u ^ m) := by
      calc (1 - Q ^ (m + 1)) * (psInv (qPoch Q Q (m + 1)) * u ^ (m + 1))
          = ((1 - Q ^ (m + 1)) * psInv (qPoch Q Q (m + 1))) * (u * u ^ m) := by
            rw [pow_succ']; ring
        _ = u * (psInv (qPoch Q Q m) * u ^ m) := by
            rw [one_sub_mul_psInv_qPoch hQ m]; ring
    calc psInv (qPoch Q Q (m + 1)) * u ^ (m + 1) - u * (psInv (qPoch Q Q m) * u ^ m)
        = Q ^ (m + 1) * (psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) +
          ((1 - Q ^ (m + 1)) * (psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) -
            u * (psInv (qPoch Q Q m) * u ^ m)) := by ring
      _ = Q ^ (m + 1) * (psInv (qPoch Q Q (m + 1)) * u ^ (m + 1)) := by rw [hrec, sub_self, add_zero]

private lemma substQ_qBinomSeries (Q a u R : QOmega⟦X⟧) :
    substQ R (qBinomSeries a u Q) = qBinomSeries a (u * R) Q := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_substQ]
  simp only [qBinomSeries, PowerSeries.coeff_mk, mul_pow]
  ring

private lemma substQ_eulerOneSeries (Q u R : QOmega⟦X⟧) :
    substQ R (eulerOneSeries u Q) = eulerOneSeries (u * R) Q := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_substQ]
  simp only [eulerOneSeries, PowerSeries.coeff_mk, mul_pow]
  ring

private lemma J_tpia_c0 {Q a b t : QOmega⟦X⟧}
    (hQ : Q.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    JOp Q (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q) =
      qPochInf t Q * ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m := by
  have hbt : ∀ j : ℕ, (b * t * Q ^ j).constantCoeff = 0 := fun j => by simp [ht]
  have hS_bt : ∀ j : ℕ, Summable fun k : ℕ =>
      (-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) * (b * t * Q ^ j) ^ k := by
    intro j
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro k hk
    have hlt : (n : ENat) < (k : ENat) := by exact_mod_cast (by omega : n < k)
    exact hlt.trans_le ((pow_order_ge (hbt j) k).trans (order_le_mul_left _ _))
  have hS_J : Summable fun j : ℕ =>
      Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
        qPochInf (b * t * Q ^ j) Q := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro j hj
    have hat : (-a * t).constantCoeff = 0 := by simp [ht]
    have hlt : (n : ENat) < (j : ENat) := by exact_mod_cast (by omega : n < j)
    exact hlt.trans_le ((pow_order_ge hat j).trans ((order_le_mul_left _ _).trans (order_le_mul_right _ _)))
  have hS_R1 : Summable fun m : ℕ => qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro m hm
    have hlt : (n : ENat) < (m : ENat) := by exact_mod_cast (by omega : n < m)
    exact hlt.trans_le ((pow_order_ge ht m).trans (order_le_mul_left _ _))
  have hS_R2 : ∀ j : ℕ, Summable fun r : ℕ =>
      qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r := by
    intro j
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro r hr
    have hlt : (n : ENat) < (r : ENat) := by exact_mod_cast (by omega : n < r)
    exact hlt.trans_le ((pow_order_ge ht r).trans (order_le_mul_left _ _))
  have hMid : ∀ d : ℕ,
      (JOp Q (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q)).coeff d =
        (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
          qPochInf (b * t * Q ^ j) Q).coeff d := by
    intro d
    rw [coeff_JOp hQ]
    have hRHS_m : (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) *
          (-a * t) ^ j * qPochInf (b * t * Q ^ j) Q).coeff d =
        ∑ j ∈ Finset.range (d + 2), (Q ^ (j * (j - 1) / 2) * qPoch b Q j *
          psInv (qPoch Q Q j) * (-a * t) ^ j * qPochInf (b * t * Q ^ j) Q).coeff d := by
      refine tsum_coeff_eq_sum_of_order_ge hS_J d (d + 2) (by omega) ?_
      intro j hj
      have hat : (-a * t).constantCoeff = 0 := by simp [ht]
      have h1 : ((d + 2 : ℕ) : ENat) ≤ (j : ENat) := by exact_mod_cast (by omega : d + 2 ≤ j)
      exact h1.trans ((pow_order_ge hat j).trans ((order_le_mul_left _ _).trans (order_le_mul_right _ _)))
    rw [hRHS_m]
    calc ∑ N ∈ Finset.range (d + 2),
          (Q ^ (N * (N - 1) / 2) * (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q).coeff N).coeff d
        = ∑ N ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if j + k = N then
              (Q ^ (N * (N - 1) / 2) * (qBinomSeries b (-a * t) Q).coeff j *
                (eulerOneSeries (-b * t) Q).coeff k).coeff d
            else (0 : QOmega) := by
          refine Finset.sum_congr rfl fun N _ => ?_
          rw [coeff_mul_eq_double_sum (qBinomSeries b (-a * t) Q) (eulerOneSeries (-b * t) Q) N,
            Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [mul_assoc]
      _ = ∑ j ∈ Finset.range (d + 2), ∑ k ∈ Finset.range (d + 2),
            if j + k < d + 2 then
              (Q ^ ((j + k) * (j + k - 1) / 2) * (qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                (psInv (qPoch Q Q k) * (-b * t) ^ k)).coeff d
            else 0 := by
          have hstep1 : (∑ N ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
                if j + k = N then
                  (Q ^ (N * (N - 1) / 2) * (qBinomSeries b (-a * t) Q).coeff j *
                    (eulerOneSeries (-b * t) Q).coeff k).coeff d
                else (0 : QOmega)) =
              ∑ N ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (d + 2), ∑ k ∈ Finset.range (d + 2),
                if j + k = N then
                  (Q ^ ((j + k) * (j + k - 1) / 2) *
                    (qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                    (psInv (qPoch Q Q k) * (-b * t) ^ k)).coeff d
                else 0 := by
            refine Finset.sum_congr rfl fun N hN => ?_
            have hN' : N < d + 2 := Finset.mem_range.mp hN
            symm
            rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ d + 2))]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hj' : j < N + 1 := Finset.mem_range.mp hj
              symm
              rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ d + 2))]
              · refine Finset.sum_congr rfl fun k _ => ?_
                split_ifs with heq
                · subst heq; simp [qBinomSeries, eulerOneSeries]
                · rfl
              · intro k _ hk_not
                have : ¬ (j + k = N) := by
                  intro heq; apply hk_not; exact Finset.mem_range.mpr (by omega)
                simp [this]
            · intro j _ hj_not
              refine Finset.sum_eq_zero fun k _ => ?_
              have : ¬ (j + k = N) := by
                intro heq; apply hj_not; exact Finset.mem_range.mpr (by omega)
              simp [this]
          rw [hstep1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hlt : j + k < d + 2
          · rw [Finset.sum_eq_single (j + k), if_pos rfl, if_pos hlt]
            · intro N _ hne; rw [if_neg hne.symm]
            · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hlt)
          · rw [if_neg hlt]
            refine Finset.sum_eq_zero fun N hN => ?_
            have hN' : N < d + 2 := Finset.mem_range.mp hN
            rw [if_neg (by omega)]
      _ = ∑ j ∈ Finset.range (d + 2), ∑ k ∈ Finset.range (d + 2),
            ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              ((-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) *
                (b * t * Q ^ j) ^ k)).coeff d := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hterm : Q ^ ((j + k) * (j + k - 1) / 2) *
                (qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                (psInv (qPoch Q Q k) * (-b * t) ^ k) =
              (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                ((-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) *
                  (b * t * Q ^ j) ^ k) := by
            rw [tri_succ_add j k, pow_add, pow_add, pow_mul, show (-b * t : QOmega⟦X⟧) = (-1) * (b * t) by ring,
              mul_pow, mul_pow]
            ring
          rw [hterm]
          split_ifs with hlt
          · rfl
          · symm
            refine PowerSeries.coeff_of_lt_order d ?_
            have hat : (-a * t).constantCoeff = 0 := by simp [ht]
            have hjkt : ((j + k : ℕ) : ENat) ≤ ((-a * t) ^ j * (b * t * Q ^ j) ^ k).order := by
              rw [show ((j + k : ℕ) : ENat) = (j : ENat) + (k : ENat) by push_cast; rfl]
              exact (add_le_add (pow_order_ge hat j) (pow_order_ge (hbt j) k)).trans
                (PowerSeries.le_order_mul _ _)
            have hord : ((j + k : ℕ) : ENat) ≤
                ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                  ((-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) *
                    (b * t * Q ^ j) ^ k)).order := by
              have hrew : (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                  ((-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k) *
                    (b * t * Q ^ j) ^ k) =
                  (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) *
                    (-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) * psInv (qPoch Q Q k)) *
                  ((-a * t) ^ j * (b * t * Q ^ j) ^ k) := by ring
              rw [hrew]
              exact hjkt.trans (order_le_mul_left _ _)
            have hdlt : (d : ENat) < ((j + k : ℕ) : ENat) := by exact_mod_cast (by omega : d < j + k)
            exact hdlt.trans_le hord
      _ = ∑ j ∈ Finset.range (d + 2),
            ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              qPochInf (b * t * Q ^ j) Q).coeff d := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← map_sum, ← Finset.mul_sum]
          calc ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                ∑ k ∈ Finset.range (d + 2), (-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) *
                  psInv (qPoch Q Q k) * (b * t * Q ^ j) ^ k).coeff d
              = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
                  (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j).coeff pq.1 *
                  (∑ k ∈ Finset.range (d + 2), ((-1 : QOmega⟦X⟧) ^ k * Q ^ (k * (k - 1) / 2) *
                    psInv (qPoch Q Q k) * (b * t * Q ^ j) ^ k).coeff pq.2) := by
                rw [PowerSeries.coeff_mul]
                refine Finset.sum_congr rfl fun pq _ => ?_; rw [map_sum]
            _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
                  (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j).coeff pq.1 *
                  (qPochInf (b * t * Q ^ j) Q).coeff pq.2 := by
                refine Finset.sum_congr rfl fun pq hpq => ?_
                have hpq' : pq.1 + pq.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
                congr 1
                rw [← euler_two (b * t * Q ^ j) Q (hbt j) hQ]
                symm
                refine tsum_coeff_eq_sum_of_order_ge (hS_bt j) pq.2 (d + 2) (by omega) ?_
                intro k hk
                have h1 : ((d + 2 : ℕ) : ENat) ≤ (k : ENat) := by exact_mod_cast (by omega : d + 2 ≤ k)
                exact h1.trans ((pow_order_ge (hbt j) k).trans (order_le_mul_left _ _))
            _ = ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                  qPochInf (b * t * Q ^ j) Q).coeff d := by
                rw [PowerSeries.coeff_mul]
  -- Now prove the same formula for RHS:
  have hRHS_eq : ∀ d : ℕ,
      (qPochInf t Q * ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff d =
        (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
          qPochInf (b * t * Q ^ j) Q).coeff d := by
    intro d
    have hsum_R : (∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff d =
        ∑ m ∈ Finset.range (d + 2),
          (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff d := by
      refine tsum_coeff_eq_sum_of_order_ge hS_R1 d (d + 2) (by omega) ?_
      intro m hm
      have h1 : ((d + 2 : ℕ) : ENat) ≤ (m : ENat) := by exact_mod_cast (by omega : d + 2 ≤ m)
      exact h1.trans ((pow_order_ge ht m).trans (order_le_mul_left _ _))
    -- Even better: prove equality at `.coeff k` for all `k ≤ d` on `∑' m` by `PowerSeries.coeff_mul`!
    have hcoeff_m : ∀ k ≤ d,
        (∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff k =
          (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
            ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r).coeff k := by
      intro k hk
      have hS_J2 : Summable fun j : ℕ =>
          Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
            ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r := by
        apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
        refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
        intro j hj
        have hat : (-a * t).constantCoeff = 0 := by simp [ht]
        have hlt : (n : ENat) < (j : ENat) := by exact_mod_cast (by omega : n < j)
        exact hlt.trans_le ((pow_order_ge hat j).trans ((order_le_mul_left _ _).trans (order_le_mul_right _ _)))
      rw [tsum_coeff_eq_sum_of_order_ge hS_R1 k (d + 2) (by omega)
          (fun m hm => (show ((d + 2 : ℕ) : ENat) ≤ (m : ENat) by exact_mod_cast (by omega : d + 2 ≤ m)).trans
            ((pow_order_ge ht m).trans (order_le_mul_left _ _))),
        tsum_coeff_eq_sum_of_order_ge hS_J2 k (d + 2) (by omega)
          (fun j hj => (show ((d + 2 : ℕ) : ENat) ≤ (j : ENat) by exact_mod_cast (by omega : d + 2 ≤ j)).trans
            ((pow_order_ge (by simp [ht] : (-a * t).constantCoeff = 0) j).trans
              ((order_le_mul_left _ _).trans (order_le_mul_right _ _))))]
      have hLHS_exp : ∑ m ∈ Finset.range (d + 2),
            (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff k =
          ∑ m ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (m + 1),
            ((-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q m j * a ^ j *
              qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff k := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [qPoch_eq_sum_qBinom a Q m, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, map_sum]
      rw [hLHS_exp]
      have hterm_eq : ∀ j r : ℕ,
          (-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q (j + r) j * a ^ j *
            qPoch b Q (j + r) * psInv (qPoch Q Q (j + r)) * t ^ (j + r) =
          (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
            (qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r) := by
        intro j r
        have hqb : qBinom Q (j + r) j * psInv (qPoch Q Q (j + r)) =
            psInv (qPoch Q Q j) * psInv (qPoch Q Q r) := by
          have hne_jr : (qPoch Q Q (j + r)).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ (j + r)
          have hne_j : (qPoch Q Q j).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ j
          have hne_r : (qPoch Q Q r).constantCoeff ≠ 0 := constantCoeff_qPoch_self_ne_zero hQ r
          have hm := qBinom_mul_qPoch Q (j + r) j (Nat.le_add_right j r)
          rw [Nat.add_sub_cancel_left] at hm
          calc qBinom Q (j + r) j * psInv (qPoch Q Q (j + r))
              = qBinom Q (j + r) j * (psInv (qPoch Q Q j) * qPoch Q Q j) *
                  (psInv (qPoch Q Q r) * qPoch Q Q r) * psInv (qPoch Q Q (j + r)) := by
                rw [mul_psInv_cancel hne_j, mul_psInv_cancel hne_r]; ring
            _ = (qBinom Q (j + r) j * qPoch Q Q j * qPoch Q Q r) * psInv (qPoch Q Q (j + r)) *
                  psInv (qPoch Q Q j) * psInv (qPoch Q Q r) := by ring
            _ = psInv (qPoch Q Q j) * psInv (qPoch Q Q r) := by
                rw [hm, psInv_mul_cancel hne_jr, one_mul]
        calc (-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q (j + r) j * a ^ j *
              qPoch b Q (j + r) * psInv (qPoch Q Q (j + r)) * t ^ (j + r)
            = Q ^ (j * (j - 1) / 2) * (-1 : QOmega⟦X⟧) ^ j * a ^ j *
                (qBinom Q (j + r) j * psInv (qPoch Q Q (j + r))) * qPoch b Q (j + r) * t ^ (j + r) := by
              ring
          _ = Q ^ (j * (j - 1) / 2) * (-1 : QOmega⟦X⟧) ^ j * a ^ j *
                (psInv (qPoch Q Q j) * psInv (qPoch Q Q r)) *
                (qPoch b Q j * qPoch (b * Q ^ j) Q r) * (t ^ j * t ^ r) := by
              rw [hqb, qPoch_add, pow_add]
          _ = (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                (qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r) := by
              rw [show (-a * t : QOmega⟦X⟧) = (-1) * a * t by ring, mul_pow, mul_pow]; ring
      -- Swap double sum cleanly over `{ (m, j) | m < d + 2, j ≤ m }` vs `{ (j, r) | j + r < d + 2 }`
      have hRHS_exp : ∑ j ∈ Finset.range (d + 2),
            ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r).coeff k =
          ∑ j ∈ Finset.range (d + 2), ∑ r ∈ Finset.range (d + 2),
            if j + r < d + 2 then
              ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
                (qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r)).coeff k
            else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj_conv : ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r).coeff k =
            ((Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              ∑ r ∈ Finset.range (d + 2), qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r).coeff k := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun pq hpq => ?_
          have hpq' : pq.1 + pq.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
          congr 1
          rw [map_sum]
          refine tsum_coeff_eq_sum_of_order_ge (hS_R2 j) pq.2 (d + 2) (by omega) ?_
          intro r hr
          exact (show ((d + 2 : ℕ) : ENat) ≤ (r : ENat) by exact_mod_cast (by omega : d + 2 ≤ r)).trans
            ((pow_order_ge ht r).trans (order_le_mul_left _ _))
        rw [hj_conv, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hlt
        · rfl
        · refine PowerSeries.coeff_of_lt_order k ?_
          have hrew : (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j) *
              (qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r) =
              (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a) ^ j *
                qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r)) * (t ^ j * t ^ r) := by
            rw [show (-a * t : QOmega⟦X⟧) = (-a) * t by ring, mul_pow]; ring
          rw [hrew, ← pow_add]
          have hklt : (k : ENat) < ((j + r : ℕ) : ENat) := by exact_mod_cast (by omega : k < j + r)
          exact hklt.trans_le ((pow_order_ge ht (j + r)).trans (order_le_mul_left _ _))
      rw [hRHS_exp]
      -- Now match finite sums via `m = j + r`
      have hswap : ∑ m ∈ Finset.range (d + 2), ∑ j ∈ Finset.range (m + 1),
            ((-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q m j * a ^ j *
              qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff k =
          ∑ j ∈ Finset.range (d + 2), ∑ r ∈ Finset.range (d + 2),
            if j + r < d + 2 then
              ((-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q (j + r) j * a ^ j *
                qPoch b Q (j + r) * psInv (qPoch Q Q (j + r)) * t ^ (j + r)).coeff k
            else 0 := by
        have hm_ext : ∀ m ∈ Finset.range (d + 2),
            (∑ j ∈ Finset.range (m + 1),
              ((-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q m j * a ^ j *
                qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff k) =
            (∑ j ∈ Finset.range (d + 2), ∑ r ∈ Finset.range (d + 2),
              if j + r = m then
                ((-1 : QOmega⟦X⟧) ^ j * Q ^ (j * (j - 1) / 2) * qBinom Q (j + r) j * a ^ j *
                  qPoch b Q (j + r) * psInv (qPoch Q Q (j + r)) * t ^ (j + r)).coeff k
              else 0) := by
          intro m hm
          have hm' : m < d + 2 := Finset.mem_range.mp hm
          symm
          rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ d + 2))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < m + 1 := Finset.mem_range.mp hj
            rw [Finset.sum_eq_single (m - j)]
            · rw [if_pos (by omega), show j + (m - j) = m by omega]
            · intro r _ hne; rw [if_neg (by omega)]
            · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
          · intro j _ hj_not
            refine Finset.sum_eq_zero fun r _ => ?_
            rw [if_neg (by intro heq; apply hj_not; exact Finset.mem_range.mpr (by omega))]
        rw [Finset.sum_congr rfl hm_ext]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hlt : j + r < d + 2
        · rw [Finset.sum_eq_single (j + r), if_pos rfl, if_pos hlt]
          · intro m _ hne; rw [if_neg hne.symm]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hlt)
        · rw [if_neg hlt]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm' : m < d + 2 := Finset.mem_range.mp hm
          rw [if_neg (by omega)]
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rw [hterm_eq j r]
      · rfl
    rw [PowerSeries.coeff_mul]
    have h1 : ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, (qPochInf t Q).coeff pq.1 *
          (∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m).coeff pq.2 =
        ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, (qPochInf t Q).coeff pq.1 *
          (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
            ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r).coeff pq.2 := by
      refine Finset.sum_congr rfl fun pq hpq => ?_
      have hpq' : pq.1 + pq.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      rw [hcoeff_m pq.2 (by omega)]
    rw [h1, ← PowerSeries.coeff_mul]
    have hS_J2 : Summable fun j : ℕ =>
        Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
          ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r := by
      apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
      intro j hj
      have hat : (-a * t).constantCoeff = 0 := by simp [ht]
      have hlt : (n : ENat) < (j : ENat) := by exact_mod_cast (by omega : n < j)
      exact hlt.trans_le ((pow_order_ge hat j).trans ((order_le_mul_left _ _).trans (order_le_mul_right _ _)))
    have hmul_sum : qPochInf t Q *
        (∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
          ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r) =
        ∑' j : ℕ, Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
          qPochInf (b * t * Q ^ j) Q := by
      rw [← hS_J2.tsum_mul_left]
      refine tsum_congr fun j => ?_
      have hqb := qBinom_inf (b * Q ^ j) t Q ht hQ
      rw [show (b * Q ^ j) * t = b * t * Q ^ j by ring] at hqb
      calc qPochInf t Q * (Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) *
            (-a * t) ^ j * ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r)
          = Q ^ (j * (j - 1) / 2) * qPoch b Q j * psInv (qPoch Q Q j) * (-a * t) ^ j *
              (qPochInf t Q * ∑' r : ℕ, qPoch (b * Q ^ j) Q r * psInv (qPoch Q Q r) * t ^ r) := by
            ring
        _ = _ := by rw [hqb]
    rw [hmul_sum]
  refine PowerSeries.ext fun d => ?_
  rw [hMid d, hRHS_eq d]

private lemma coeff_X_pow_mul_ite {R : Type*} [CommRing R] (B : R⟦X⟧) (n N : ℕ) :
    (PowerSeries.X ^ n * B).coeff N = if n ≤ N then B.coeff (N - n) else 0 := by
  induction n generalizing N with
  | zero => simp
  | succ n ih =>
    cases N with
    | zero =>
      rw [if_neg (by omega : ¬ (n + 1 ≤ 0)), pow_succ', mul_assoc]
      simp
    | succ m =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih m]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ]

private theorem J_tpia {Q a b c t : QOmega⟦X⟧}
    (hQ : Q.constantCoeff = 0) (hc : c.constantCoeff = 0) (ht : t.constantCoeff = 0) :
    JOp Q (qBinomSeries t (-c) Q * (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q)) =
      qPochInf c Q * qPochInf t Q *
        ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * psInv (qPoch c Q m) * t ^ m := by
  have hcm : ∀ m : ℕ, (c * Q ^ m).constantCoeff = 0 := fun m => by simp [hc]
  have hS_outer_J : Summable fun n : ℕ =>
      qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n * Q ^ (n * (n - 1) / 2) *
        (qPochInf (t * Q ^ n) Q *
          ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m) := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro k hk
    have hlt : (n : ENat) < (k : ENat) := by exact_mod_cast (by omega : n < k)
    have hnc : (-c).constantCoeff = 0 := by simp [hc]
    exact hlt.trans_le ((pow_order_ge hnc k).trans ((order_le_mul_left _ _).trans
      ((order_le_mul_right _ _).trans (order_le_mul_right _ _))))
  have hS_inner_c0 : ∀ n : ℕ, Summable fun m : ℕ =>
      qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m := by
    intro n
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k => Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
    intro m hm
    have hlt : (k : ENat) < (m : ENat) := by exact_mod_cast (by omega : k < m)
    exact hlt.trans_le ((pow_order_ge (by simp [ht] : (t * Q ^ n).constantCoeff = 0) m).trans
      (order_le_mul_left _ _))
  have hS_euler_c : ∀ m : ℕ, Summable fun n : ℕ =>
      (-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * psInv (qPoch Q Q n) * (c * Q ^ m) ^ n := by
    intro m
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k => Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
    intro n hn
    have hlt : (k : ENat) < (n : ENat) := by exact_mod_cast (by omega : k < n)
    exact hlt.trans_le ((pow_order_ge (hcm m) n).trans (order_le_mul_left _ _))
  have hS_RHS : Summable fun m : ℕ =>
      qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * psInv (qPoch c Q m) * t ^ m := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k => Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
    intro m hm
    have hlt : (k : ENat) < (m : ENat) := by exact_mod_cast (by omega : k < m)
    exact hlt.trans_le ((pow_order_ge ht m).trans (order_le_mul_left _ _))
  have hJOp_sum : ∀ (s : Finset ℕ) (f : ℕ → (QOmega⟦X⟧)⟦X⟧),
      JOp Q (∑ n ∈ s, f n) = ∑ n ∈ s, JOp Q (f n) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, JOp, map_zero, mul_zero, tsum_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, JOp_add hQ, ih]
  have hLHS_tsum : JOp Q (qBinomSeries t (-c) Q * (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q)) =
      ∑' n : ℕ, qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n * Q ^ (n * (n - 1) / 2) *
        (qPochInf (t * Q ^ n) Q *
          ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m) := by
    refine PowerSeries.ext fun d => ?_
    rw [coeff_JOp hQ, tsum_coeff_eq_sum_of_order_ge hS_outer_J d (d + 2) (by omega) ?_]
    swap
    · intro k hk
      have hnc : (-c).constantCoeff = 0 := by simp [hc]
      exact (show ((d + 2 : ℕ) : ENat) ≤ (k : ENat) by exact_mod_cast (by omega : d + 2 ≤ k)).trans
        ((pow_order_ge hnc k).trans ((order_le_mul_left _ _).trans
          ((order_le_mul_right _ _).trans (order_le_mul_right _ _))))
    let B : (QOmega⟦X⟧)⟦X⟧ := qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q
    have hcut : ∀ N ∈ Finset.range (d + 2),
        (qBinomSeries t (-c) Q * B).coeff N =
          (∑ n ∈ Finset.range (d + 2),
            C₂ (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n) * ZVar ^ n * B).coeff N := by
      intro N hN
      have hN' : N < d + 2 := Finset.mem_range.mp hN
      rw [map_sum, coeff_mul_eq_double_sum]
      have hswap : ∀ n : ℕ, (C₂ (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n) * ZVar ^ n * B).coeff N =
          if n ≤ N then (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n) * B.coeff (N - n) else 0 := by
        intro n
        rw [mul_assoc, PowerSeries.coeff_C_mul]
        change (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n) * (PowerSeries.X ^ n * B).coeff N = _
        rw [coeff_X_pow_mul_ite]
        split_ifs <;> simp
      simp_rw [hswap]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ d + 2))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [if_pos hn', Finset.sum_eq_single (N - n)]
        · rw [if_pos (by omega), qBinomSeries, PowerSeries.coeff_mk]
        · intro k _ hne; rw [if_neg (by omega)]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      · intro n _ hn_not
        have hn_lt : ¬ (n ≤ N) := by
          intro hle; apply hn_not; exact Finset.mem_range.mpr (by omega)
        rw [if_neg hn_lt]
    have hsum1 : ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) * (qBinomSeries t (-c) Q * B).coeff N).coeff d =
        ∑ N ∈ Finset.range (d + 2), (Q ^ (N * (N - 1) / 2) *
          (∑ n ∈ Finset.range (d + 2),
            C₂ (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n) * ZVar ^ n * B).coeff N).coeff d := by
      refine Finset.sum_congr rfl fun N hN => ?_
      rw [hcut N hN]
    rw [hsum1, ← coeff_JOp hQ, hJOp_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    rw [mul_assoc, JOp_C_mul hQ, JOp_ZVar_pow_mul hQ]
    change qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n *
        (Q ^ (n * (n - 1) / 2) * JOp Q (substQ (Q ^ n) (qBinomSeries b (-a * t) Q * eulerOneSeries (-b * t) Q))) = _
    rw [substQ_mul, substQ_qBinomSeries, substQ_eulerOneSeries,
      show (-a * t) * Q ^ n = -a * (t * Q ^ n) by ring,
      show (-b * t) * Q ^ n = -b * (t * Q ^ n) by ring,
      J_tpia_c0 hQ (by simp [ht])]
    ring
  rw [hLHS_tsum]
  refine PowerSeries.ext fun d => ?_
  have hS_prod_RHS : (qPochInf c Q * qPochInf t Q *
      ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * psInv (qPoch c Q m) * t ^ m).coeff d =
      (∑' m : ℕ, qPochInf c Q * qPochInf t Q *
        (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * psInv (qPoch c Q m) * t ^ m)).coeff d := by
    rw [← hS_RHS.tsum_mul_left]
  rw [hS_prod_RHS,
    tsum_coeff_eq_sum_of_order_ge hS_outer_J d (d + 2) (by omega)
      (fun k hk => (show ((d + 2 : ℕ) : ENat) ≤ (k : ENat) by exact_mod_cast (by omega : d + 2 ≤ k)).trans
        ((pow_order_ge (by simp [hc] : (-c).constantCoeff = 0) k).trans
          ((order_le_mul_left _ _).trans ((order_le_mul_right _ _).trans (order_le_mul_right _ _))))),
    tsum_coeff_eq_sum_of_order_ge (hS_RHS.mul_left (qPochInf c Q * qPochInf t Q)) d (d + 2) (by omega)
      (fun m hm => (show ((d + 2 : ℕ) : ENat) ≤ (m : ENat) by exact_mod_cast (by omega : d + 2 ≤ m)).trans
        ((pow_order_ge ht m).trans ((order_le_mul_left _ _).trans (order_le_mul_left _ _))))]
  have hL_fin : ∑ n ∈ Finset.range (d + 2),
      (qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n * Q ^ (n * (n - 1) / 2) *
        (qPochInf (t * Q ^ n) Q *
          ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m)).coeff d =
      ∑ n ∈ Finset.range (d + 2), ∑ m ∈ Finset.range (d + 2),
        (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
          ((-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * psInv (qPoch Q Q n) * (c * Q ^ m) ^ n)).coeff d := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have hqt : qPoch t Q n * qPochInf (t * Q ^ n) Q = qPochInf t Q :=
      (qPochInf_eq_qPoch_mul_shift t Q hQ n).symm
    have hpull : qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n * Q ^ (n * (n - 1) / 2) *
          (qPochInf (t * Q ^ n) Q *
            ∑' m : ℕ, qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m) =
        ∑' m : ℕ, (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
          ((-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * psInv (qPoch Q Q n) * (c * Q ^ m) ^ n)) := by
      have hfactor : ∀ m : ℕ,
          qPoch t Q n * psInv (qPoch Q Q n) * (-c) ^ n * Q ^ (n * (n - 1) / 2) *
            (qPochInf (t * Q ^ n) Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t * Q ^ n) ^ m)) =
          qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
            ((-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * psInv (qPoch Q Q n) * (c * Q ^ m) ^ n) := by
        intro m
        rw [show (-c : QOmega⟦X⟧) = (-1) * c by ring, mul_pow, mul_pow, mul_pow]
        have hqt' : qPoch t Q n * qPochInf (t * Q ^ n) Q = qPochInf t Q := hqt
        have hqp : (Q ^ n) ^ m = (Q ^ m) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        calc qPoch t Q n * psInv (qPoch Q Q n) * ((-1 : QOmega⟦X⟧) ^ n * c ^ n) * Q ^ (n * (n - 1) / 2) *
              (qPochInf (t * Q ^ n) Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * (t ^ m * (Q ^ n) ^ m)))
            = (qPoch t Q n * qPochInf (t * Q ^ n) Q) *
                (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
                ((-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) * psInv (qPoch Q Q n) * (c ^ n * (Q ^ m) ^ n)) := by
              rw [hqp]; ring
          _ = _ := by rw [hqt']
      rw [← (hS_inner_c0 n).tsum_mul_left, ← ((hS_inner_c0 n).mul_left (qPochInf (t * Q ^ n) Q)).tsum_mul_left]
      exact tsum_congr hfactor
    rw [hpull]
    refine tsum_coeff_eq_sum_of_order_ge ?_ d (d + 2) (by omega) ?_
    · apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k => Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
      intro m hm
      have hlt : (k : ENat) < (m : ENat) := by exact_mod_cast (by omega : k < m)
      exact hlt.trans_le ((pow_order_ge ht m).trans ((order_le_mul_left _ _).trans
        ((order_le_mul_left _ _).trans (order_le_mul_right _ _))))
    · intro m hm
      exact (show ((d + 2 : ℕ) : ENat) ≤ (m : ENat) by exact_mod_cast (by omega : d + 2 ≤ m)).trans
        ((pow_order_ge ht m).trans ((order_le_mul_left _ _).trans
          ((order_le_mul_left _ _).trans (order_le_mul_right _ _))))
  rw [hL_fin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_sum, ← Finset.mul_sum]
  have heul := euler_two (c * Q ^ m) Q (hcm m) hQ
  have hc_rel : qPochInf c Q = qPoch c Q m * qPochInf (c * Q ^ m) Q :=
    qPochInf_eq_qPoch_mul_shift c Q hQ m
  have hc_inv : qPochInf (c * Q ^ m) Q = qPochInf c Q * psInv (qPoch c Q m) := by
    have hne : (qPoch c Q m).constantCoeff ≠ 0 :=
      constantCoeff_qPoch_ne_zero hQ (by rw [hc]; exact zero_ne_one) m
    calc qPochInf (c * Q ^ m) Q
        = (psInv (qPoch c Q m) * qPoch c Q m) * qPochInf (c * Q ^ m) Q := by
          rw [mul_psInv_cancel hne, one_mul]
      _ = qPochInf c Q * psInv (qPoch c Q m) := by rw [mul_assoc, ← hc_rel]; ring
  calc (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
        ∑ n ∈ Finset.range (d + 2), (-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) *
          psInv (qPoch Q Q n) * (c * Q ^ m) ^ n).coeff d
      = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
          (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m)).coeff pq.1 *
          (∑ n ∈ Finset.range (d + 2), ((-1 : QOmega⟦X⟧) ^ n * Q ^ (n * (n - 1) / 2) *
            psInv (qPoch Q Q n) * (c * Q ^ m) ^ n).coeff pq.2) := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun pq _ => ?_; rw [map_sum]
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
          (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m)).coeff pq.1 *
          (qPochInf (c * Q ^ m) Q).coeff pq.2 := by
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hpq' : pq.1 + pq.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        congr 1
        rw [← heul]
        symm
        refine tsum_coeff_eq_sum_of_order_ge (hS_euler_c m) pq.2 (d + 2) (by omega) ?_
        intro n hn
        exact (show ((d + 2 : ℕ) : ENat) ≤ (n : ENat) by exact_mod_cast (by omega : d + 2 ≤ n)).trans
          ((pow_order_ge (hcm m) n).trans (order_le_mul_left _ _))
    _ = (qPochInf t Q * (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * t ^ m) *
          qPochInf (c * Q ^ m) Q).coeff d := by
        rw [PowerSeries.coeff_mul]
    _ = ((qPochInf c Q * qPochInf t Q) *
          (qPoch a Q m * qPoch b Q m * psInv (qPoch Q Q m) * psInv (qPoch c Q m) * t ^ m)).coeff d := by
        rw [hc_inv]; ring_nf

private noncomputable def B3 (N : ℕ) : QOmega⟦X⟧ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
    if i + 2 * j + 3 * k = N then
      (-1 : QOmega⟦X⟧) ^ k * X ^ (3 * k * (k - 1) + 4 * i + 6 * j + 15 * k) *
        psInv (qPoch X X i) * psInv (qPoch (X ^ 4) (X ^ 4) j) * psInv (qPoch (X ^ 6) (X ^ 6) k)
    else 0

private noncomputable def A3 (N : ℕ) : QOmega⟦X⟧ :=
  X ^ (N * (N - 1)) * B3 N

private noncomputable def F3 : QOmega⟦X⟧ := ∑' N : ℕ, A3 N

private noncomputable def E_u : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i => X ^ (4 * i) * psInv (qPoch X X i)

private noncomputable def E_v : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun m => if 2 ∣ m then X ^ (6 * (m / 2)) * psInv (qPoch (X ^ 4) (X ^ 4) (m / 2)) else 0

private noncomputable def P_w : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun m =>
    if 3 ∣ m then
      (-1 : QOmega⟦X⟧) ^ (m / 3) * X ^ (3 * (m / 3) * (m / 3 - 1) + 15 * (m / 3)) *
        psInv (qPoch (X ^ 6) (X ^ 6) (m / 3))
    else 0

private noncomputable def G_F : (QOmega⟦X⟧)⟦X⟧ := E_u * E_v * P_w

private lemma sum_range_dvd_eq (N d : ℕ) (hd : 1 ≤ d) (g : ℕ → QOmega⟦X⟧) :
    (∑ m ∈ Finset.range (N + 1), if d ∣ m then g m else 0) =
      ∑ k ∈ Finset.range (N + 1), if d * k ≤ N then g (d * k) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun m _ => m / d) (fun k _ => d * k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    rcases hm with ⟨hm1, ⟨k, hk⟩⟩
    have hk_eq : m / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd]
    have hkd : d * (m / d) ≤ N := by rw [hk_eq, ← hk]; omega
    have hle : m / d < N + 1 := by
      have : m / d ≤ d * (m / d) := Nat.le_mul_of_pos_left _ hd
      omega
    exact ⟨hle, hkd⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, dvd_mul_right d k⟩
  · intro m hm
    simp only [Finset.mem_filter] at hm
    rcases hm.2 with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left _ hd]
  · intro k _
    exact Nat.mul_div_cancel_left _ hd
  · intro m hm
    simp only [Finset.mem_filter] at hm
    rcases hm.2 with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left _ hd]

private lemma coeff_G_F (N : ℕ) : G_F.coeff N = B3 N := by
  unfold G_F B3
  rw [coeff_mul_eq_double_sum (E_u * E_v) P_w N]
  have hexp1 : ∑ ij ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        (if ij + k' = N then (E_u * E_v).coeff ij * P_w.coeff k' else (0 : QOmega⟦X⟧)) =
      ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        if i + j' + k' = N then E_u.coeff i * E_v.coeff j' * P_w.coeff k' else 0 := by
    have h1 : ∀ ij ∈ Finset.range (N + 1),
        (∑ k' ∈ Finset.range (N + 1),
          if ij + k' = N then (E_u * E_v).coeff ij * P_w.coeff k' else (0 : QOmega⟦X⟧)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
          if i + j' = ij ∧ ij + k' = N then E_u.coeff i * E_v.coeff j' * P_w.coeff k' else 0 := by
      intro ij hij
      have hij' : ij ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hij)
      rw [coeff_mul_eq_double_sum E_u E_v ij]
      have hpad : (∑ i ∈ Finset.range (ij + 1), ∑ j' ∈ Finset.range (ij + 1),
            if i + j' = ij then E_u.coeff i * E_v.coeff j' else (0 : QOmega⟦X⟧)) =
          ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
            if i + j' = ij then E_u.coeff i * E_v.coeff j' else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by omega : ij + 1 ≤ N + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ ij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          symm
          rw [← Finset.sum_subset (Finset.range_mono (by omega : ij + 1 ≤ N + 1))]
          · intro j' _ hj_not
            rw [if_neg (by intro heq; apply hj_not; exact Finset.mem_range.mpr (by omega))]
        · intro i _ hi_not
          refine Finset.sum_eq_zero fun j' _ => ?_
          rw [if_neg (by intro heq; apply hi_not; exact Finset.mem_range.mpr (by omega))]
      rw [hpad]
      have hre : (∑ k' ∈ Finset.range (N + 1),
            if ij + k' = N then
              (∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
                if i + j' = ij then E_u.coeff i * E_v.coeff j' else (0 : QOmega⟦X⟧)) * P_w.coeff k'
            else 0) =
          ∑ k' ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
            if i + j' = ij ∧ ij + k' = N then E_u.coeff i * E_v.coeff j' * P_w.coeff k' else 0 := by
        refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hk : ij + k' = N
        · rw [if_pos hk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j' _ => ?_
          by_cases hij_eq : i + j' = ij
          · rw [if_pos hij_eq, if_pos ⟨hij_eq, hk⟩]
          · rw [if_neg hij_eq, if_neg (fun ⟨ha, _⟩ => hij_eq ha), zero_mul]
        · rw [if_neg hk]
          symm
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j' _ => ?_
          rw [if_neg (fun ⟨_, hb⟩ => hk hb)]
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    by_cases hsum : i + j' + k' = N
    · rw [if_pos hsum, Finset.sum_eq_single (i + j')]
      · rw [if_pos ⟨rfl, hsum⟩]
      · intro ij _ hne; rw [if_neg (by intro ⟨ha, _⟩; exact hne ha.symm)]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero fun ij _ => ?_
      rw [if_neg (by intro ⟨ha, hb⟩; exact hsum (by omega))]
  rw [hexp1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2_sum : (∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        if i + j' + k' = N then E_u.coeff i * E_v.coeff j' * P_w.coeff k' else (0 : QOmega⟦X⟧)) =
      ∑ j ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        if i + 2 * j + k' = N then
          E_u.coeff i * (X ^ (6 * j) * psInv (qPoch (X ^ 4) (X ^ 4) j)) * P_w.coeff k'
        else 0 := by
    have hsplit : ∀ j' : ℕ, (∑ k' ∈ Finset.range (N + 1),
          if i + j' + k' = N then E_u.coeff i * E_v.coeff j' * P_w.coeff k' else (0 : QOmega⟦X⟧)) =
        if 2 ∣ j' then ∑ k' ∈ Finset.range (N + 1),
          if i + j' + k' = N then
            E_u.coeff i * (X ^ (6 * (j' / 2)) * psInv (qPoch (X ^ 4) (X ^ 4) (j' / 2))) * P_w.coeff k'
          else 0
        else 0 := by
      intro j'
      by_cases hd2 : 2 ∣ j'
      · rw [if_pos hd2]
        refine Finset.sum_congr rfl fun k' _ => ?_
        split_ifs with heq
        · simp [E_v, hd2]
        · rfl
      · rw [if_neg hd2]
        refine Finset.sum_eq_zero fun k' _ => ?_
        split_ifs with heq
        · simp [E_v, hd2]
        · rfl
    simp_rw [hsplit]
    rw [sum_range_dvd_eq N 2 (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h2j : 2 * j ≤ N
    · rw [if_pos h2j, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    · rw [if_neg h2j]
      symm
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [if_neg (by omega)]
  rw [h2_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit3 : ∀ k' : ℕ,
      (if i + 2 * j + k' = N then
        E_u.coeff i * (X ^ (6 * j) * psInv (qPoch (X ^ 4) (X ^ 4) j)) * P_w.coeff k' else (0 : QOmega⟦X⟧)) =
      if 3 ∣ k' then
        if i + 2 * j + k' = N then
          (-1 : QOmega⟦X⟧) ^ (k' / 3) *
            X ^ (3 * (k' / 3) * (k' / 3 - 1) + 4 * i + 6 * j + 15 * (k' / 3)) *
            psInv (qPoch X X i) * psInv (qPoch (X ^ 4) (X ^ 4) j) * psInv (qPoch (X ^ 6) (X ^ 6) (k' / 3))
        else 0
      else 0 := by
    intro k'
    by_cases hd3 : 3 ∣ k'
    · rw [if_pos hd3]
      split_ifs with heq
      · simp only [E_u, P_w, PowerSeries.coeff_mk, if_pos hd3]
        rw [pow_add, pow_add, pow_add]; ring
      · rfl
    · rw [if_neg hd3]
      split_ifs with heq
      · simp [P_w, hd3]
      · rfl
  simp_rw [hsplit3]
  rw [sum_range_dvd_eq N 3 (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h3k : 3 * k ≤ N
  · rw [if_pos h3k, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
  · rw [if_neg h3k, if_neg (by omega)]

private lemma summable_A3 : Summable A3 := by
  have hJ := summable_JOp (Q := (X ^ 2 : QOmega⟦X⟧)) (by simp) G_F
  have hfn : A3 = fun N => (X ^ 2 : QOmega⟦X⟧) ^ (N * (N - 1) / 2) * G_F.coeff N := by
    funext N
    rw [A3, coeff_G_F, ← pow_mul, two_mul_tri_div_two N]
  rw [hfn]
  exact hJ

private lemma JOp_G_F : JOp (X ^ 2) G_F = F3 := by
  unfold JOp F3
  refine tsum_congr fun N => ?_
  rw [A3, coeff_G_F, ← pow_mul, two_mul_tri_div_two N]

private lemma coeff_A3_zero : A3 0 = 1 := by
  unfold A3 B3
  simp [qPoch_zero, psInv_one]

private lemma E_u_qdiff_one : (1 - C₂ (X ^ 4) * ZVar) * E_u = substQ X E_u := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [ZVar, coeff_substQ]
  | succ m =>
    have hl : ((1 - C₂ (X ^ 4) * ZVar) * E_u).coeff (m + 1) =
        E_u.coeff (m + 1) - X ^ 4 * E_u.coeff m := by
      rw [sub_mul, one_mul, map_sub]
      congr 1
      rw [show C₂ (X ^ 4) * ZVar * E_u = PowerSeries.X * (C₂ (X ^ 4) * E_u) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [hl, coeff_substQ]
    simp only [E_u, PowerSeries.coeff_mk]
    have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := X) (by simp) m
    have hpow : (X : QOmega⟦X⟧) ^ (4 * (m + 1)) = X ^ 4 * X ^ (4 * m) := by
      rw [← pow_add]; congr 1; omega
    have halg : ∀ a b p : QOmega⟦X⟧, a * p - a * ((1 - b) * p) = b * (a * p) :=
      fun _ _ _ => by ring
    rw [← hid, ← mul_assoc (X ^ 4 : QOmega⟦X⟧) (X ^ (4 * m)), ← hpow]
    exact halg (X ^ (4 * (m + 1))) (X ^ (m + 1)) (psInv (qPoch X X (m + 1)))

private lemma E_u_qdiff :
    (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 5) * ZVar) * E_u = substQ (X ^ 2) E_u := by
  have h1 := congrArg (substQ X) E_u_qdiff_one
  rw [substQ_mul, substQ_sub, substQ_one, substQ_mul, substQ_C, substQ_ZVar, substQ_substQ,
    ← pow_two] at h1
  have hrew : 1 - C₂ (X ^ 4) * (C₂ X * ZVar) = 1 - C₂ (X ^ 5) * ZVar := by
    rw [← mul_assoc, ← map_mul, show (X ^ 4 : QOmega⟦X⟧) * X = X ^ 5 by ring]
  rw [hrew] at h1
  calc (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 5) * ZVar) * E_u
      = (1 - C₂ (X ^ 5) * ZVar) * ((1 - C₂ (X ^ 4) * ZVar) * E_u) := by ring
    _ = (1 - C₂ (X ^ 5) * ZVar) * substQ X E_u := by rw [E_u_qdiff_one]
    _ = substQ (X ^ 2) E_u := h1

private lemma E_v_qdiff : (1 - C₂ (X ^ 6) * ZVar ^ 2) * E_v = substQ (X ^ 2) E_v := by
  refine PowerSeries.ext fun n => ?_
  have hL : ((1 - C₂ (X ^ 6) * ZVar ^ 2) * E_v).coeff n =
      E_v.coeff n - if 2 ≤ n then X ^ 6 * E_v.coeff (n - 2) else 0 := by
    rw [sub_mul, one_mul, map_sub]
    congr 1
    rw [show C₂ (X ^ 6) * ZVar ^ 2 * E_v = C₂ (X ^ 6) * (PowerSeries.X ^ 2 * E_v) by
      simp [ZVar]; ring]
    rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_ite]
    split_ifs <;> ring
  rw [hL, coeff_substQ]
  cases n with
  | zero => simp [E_v]
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceIte, sub_zero, E_v, PowerSeries.coeff_mk]
      have hnd : ¬ 2 ∣ 1 := by omega
      simp [hnd]
    | succ k =>
      have hk2 : 2 ≤ k + 2 := by omega
      rw [if_pos hk2, show k + 1 + 1 - 2 = k by omega]
      simp only [E_v, PowerSeries.coeff_mk]
      by_cases hd2 : 2 ∣ k
      · have hd2' : 2 ∣ k + 2 := by
          rcases hd2 with ⟨j, rfl⟩; exact ⟨j + 1, by omega⟩
        rw [if_pos hd2, if_pos hd2']
        have hkdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        rw [hkdiv]
        have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := (X ^ 4 : QOmega⟦X⟧)) (by simp) (k / 2)
        have hpow1 : ((X ^ 2 : QOmega⟦X⟧) ^ (k + 2)) = (X ^ 4 : QOmega⟦X⟧) ^ (k / 2 + 1) := by
          rcases hd2 with ⟨j, rfl⟩
          rw [show 2 * j / 2 = j by omega, ← pow_mul, ← pow_mul]
          congr 1; omega
        have hpow2 : (X ^ (6 * (k / 2 + 1)) : QOmega⟦X⟧) = X ^ 6 * X ^ (6 * (k / 2)) := by
          rw [← pow_add]; congr 1; omega
        have halg : ∀ a b p : QOmega⟦X⟧, a * p - a * ((1 - b) * p) = b * (a * p) :=
          fun _ _ _ => by ring
        rw [← hid, ← mul_assoc (X ^ 6 : QOmega⟦X⟧) (X ^ (6 * (k / 2))), ← hpow2, hpow1]
        exact halg (X ^ (6 * (k / 2 + 1))) ((X ^ 4) ^ (k / 2 + 1))
          (psInv (qPoch (X ^ 4) (X ^ 4) (k / 2 + 1)))
      · have hd2' : ¬ 2 ∣ k + 2 := by
          intro h; apply hd2
          rcases h with ⟨j, hj⟩
          exact ⟨j - 1, by omega⟩
        simp [hd2, hd2']

private lemma P_w_qdiff : P_w = (1 - C₂ (X ^ 15) * ZVar ^ 3) * substQ (X ^ 2) P_w := by
  refine PowerSeries.ext fun n => ?_
  have hR : ((1 - C₂ (X ^ 15) * ZVar ^ 3) * substQ (X ^ 2) P_w).coeff n =
      (X ^ 2) ^ n * P_w.coeff n -
        if 3 ≤ n then X ^ 15 * ((X ^ 2) ^ (n - 3) * P_w.coeff (n - 3)) else 0 := by
    rw [sub_mul, one_mul, map_sub, coeff_substQ]
    congr 1
    rw [show C₂ (X ^ 15) * ZVar ^ 3 * substQ (X ^ 2) P_w =
      C₂ (X ^ 15) * (PowerSeries.X ^ 3 * substQ (X ^ 2) P_w) by simp [ZVar]; ring]
    rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_ite]
    split_ifs with h
    · rw [coeff_substQ]
    · rw [mul_zero]
  rw [hR]
  by_cases hn3 : n < 3
  · rw [if_neg (by omega)]
    have hp : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hp with rfl | rfl | rfl
    · simp [P_w]
    · simp [P_w]
    · simp [P_w]
  · have h3le : 3 ≤ n := by omega
    rw [if_pos h3le]
    let m := n - 3
    have hm : n = m + 3 := by omega
    rw [hm, Nat.add_sub_cancel]
    simp only [P_w, PowerSeries.coeff_mk]
    by_cases hd3 : 3 ∣ m
    · have hd3' : 3 ∣ m + 3 := by
        rcases hd3 with ⟨k', hk'⟩; exact ⟨k' + 1, by omega⟩
      rw [if_pos hd3, if_pos hd3']
      have hkdiv : (m + 3) / 3 = m / 3 + 1 := by omega
      rw [hkdiv]
      set k := m / 3
      have hmk : m = 3 * k := by omega
      have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := (X ^ 6 : QOmega⟦X⟧)) (by simp) k
      have hpow1 : ((X ^ 2 : QOmega⟦X⟧) ^ (m + 3)) = (X ^ 6 : QOmega⟦X⟧) ^ (k + 1) := by
        rw [hmk, ← pow_mul, ← pow_mul]; congr 1; omega
      have hpow2 : ((X ^ 2 : QOmega⟦X⟧) ^ m) = (X ^ 6 : QOmega⟦X⟧) ^ k := by
        rw [hmk, ← pow_mul, ← pow_mul]; congr 1; omega
      have hexp : 3 * (k + 1) * (k + 1 - 1) + 15 * (k + 1) =
          3 * k * (k - 1) + 15 * k + (15 + 6 * k) := by
        cases k with
        | zero => simp
        | succ r => rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
      have hxp : (X ^ (3 * (k + 1) * (k + 1 - 1) + 15 * (k + 1)) : QOmega⟦X⟧) =
          X ^ 15 * (X ^ 6) ^ k * X ^ (3 * k * (k - 1) + 15 * k) := by
        rw [hexp, pow_add, pow_add, ← pow_mul]; ring
      calc (-1 : QOmega⟦X⟧) ^ (k + 1) * X ^ (3 * (k + 1) * (k + 1 - 1) + 15 * (k + 1)) *
            psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))
          = (-1 : QOmega⟦X⟧) ^ (k + 1) * X ^ (3 * (k + 1) * (k + 1 - 1) + 15 * (k + 1)) *
              ((X ^ 6) ^ (k + 1) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1)) +
                (1 - (X ^ 6) ^ (k + 1)) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))) := by
            ring
        _ = (X ^ 2) ^ (m + 3) * ((-1 : QOmega⟦X⟧) ^ (k + 1) *
              X ^ (3 * (k + 1) * (k + 1 - 1) + 15 * (k + 1)) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))) -
              X ^ 15 * ((X ^ 2) ^ m * ((-1 : QOmega⟦X⟧) ^ k * X ^ (3 * k * (k - 1) + 15 * k) *
                psInv (qPoch (X ^ 6) (X ^ 6) k))) := by
            rw [hid, hpow1, hpow2, hxp, pow_succ (-1 : QOmega⟦X⟧)]
            ring
    · have hd3' : ¬ 3 ∣ m + 3 := by
        intro h; apply hd3
        rcases h with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      simp [hd3, hd3']

private lemma omega_cubic_factor (v : (QOmega⟦X⟧)⟦X⟧) :
    (1 - v) * (1 - C₂ (C QOmega.omega) * v) * (1 - C₂ (C (QOmega.omega ^ 2)) * v) = 1 - v ^ 3 := by
  have hw2 : (C₂ (C (QOmega.omega ^ 2)) : (QOmega⟦X⟧)⟦X⟧) = C₂ (C (-1 - QOmega.omega)) := by
    rw [QOmega.omega_sq]
  have hw : (C₂ (C QOmega.omega) : (QOmega⟦X⟧)⟦X⟧) ^ 2 + C₂ (C QOmega.omega) + 1 = 0 := by
    rw [← map_pow, ← map_pow, QOmega.omega_sq, map_sub, map_neg, map_one, map_sub, map_neg, map_one]
    ring
  rw [hw2]
  simp only [map_sub, map_neg, map_one]
  calc (1 - v) * (1 - C₂ (C QOmega.omega) * v) * (1 - (-1 - C₂ (C QOmega.omega)) * v)
      = 1 - v ^ 3 - v ^ 2 * (1 - v) * ((C₂ (C QOmega.omega)) ^ 2 + C₂ (C QOmega.omega) + 1) := by ring
    _ = 1 - v ^ 3 := by rw [hw, mul_zero, sub_zero]

private lemma G_F_qdiff :
    (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) * G_F =
      (1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) *
        substQ (X ^ 2) G_F := by
  have hmul : (1 - C₂ (X ^ 5) * ZVar) *
        ((1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) * G_F) =
      (1 - C₂ (X ^ 5) * ZVar) *
        ((1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) *
          substQ (X ^ 2) G_F) := by
    have hG : substQ (X ^ 2) G_F = substQ (X ^ 2) E_u * substQ (X ^ 2) E_v * substQ (X ^ 2) P_w := by
      unfold G_F; simp only [substQ_mul]
    have hfac : (1 - C₂ (X ^ 5) * ZVar) * (1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) *
          (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) =
        1 - C₂ (X ^ 15) * ZVar ^ 3 := by
      have h := omega_cubic_factor (C₂ (X ^ 5) * ZVar)
      have hp1 : C₂ (C QOmega.omega) * (C₂ (X ^ 5) * ZVar) = C₂ (C QOmega.omega * X ^ 5) * ZVar := by
        rw [← mul_assoc, ← map_mul]
      have hp2 : C₂ (C (QOmega.omega ^ 2)) * (C₂ (X ^ 5) * ZVar) =
          C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar := by
        rw [← mul_assoc, ← map_mul]
      have hp3 : (C₂ (X ^ 5) * ZVar) ^ 3 = C₂ (X ^ 15) * ZVar ^ 3 := by
        rw [mul_pow, ← map_pow, show ((X ^ 5 : QOmega⟦X⟧) ^ 3) = X ^ 15 by ring]
      rwa [hp1, hp2, hp3] at h
    calc (1 - C₂ (X ^ 5) * ZVar) *
          ((1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) * G_F)
        = ((1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 5) * ZVar) * E_u) *
            ((1 - C₂ (X ^ 6) * ZVar ^ 2) * E_v) * P_w := by
          unfold G_F; ring
      _ = substQ (X ^ 2) E_u * substQ (X ^ 2) E_v *
            ((1 - C₂ (X ^ 15) * ZVar ^ 3) * substQ (X ^ 2) P_w) := by
          rw [E_u_qdiff, E_v_qdiff, ← P_w_qdiff]
      _ = (1 - C₂ (X ^ 15) * ZVar ^ 3) * substQ (X ^ 2) G_F := by
          rw [hG]; ring
      _ = _ := by rw [← hfac]; ring
  have hP0 : (1 - C₂ (X ^ 5) * ZVar).coeff 0 = 1 := by
    simp [ZVar]
  exact mul_left_cancel_of_coeff_zero_one hP0 hmul

private noncomputable def H_rhs : (QOmega⟦X⟧)⟦X⟧ :=
  qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 4) (X ^ 2) *
    (qBinomSeries (-C QOmega.omega * X ^ 2) (-X ^ 3) (X ^ 2) * eulerOneSeries (X ^ 3) (X ^ 2))

private lemma H_rhs_qdiff :
    (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) * H_rhs =
      (1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) *
        substQ (X ^ 2) H_rhs := by
  have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have h1 := qBinomSeries_qdiff hQ2 (C (QOmega.omega ^ 2) * X) (X ^ 4)
  have h2 := qBinomSeries_qdiff hQ2 (-C QOmega.omega * X ^ 2) (-X ^ 3)
  have h3 := eulerOneSeries_qdiff hQ2 (X ^ 3)
  have h1a : (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧) * X ^ 4 = C (QOmega.omega ^ 2) * X ^ 5 := by ring
  have h2a : (-C QOmega.omega * X ^ 2 : QOmega⟦X⟧) * (-X ^ 3) = C QOmega.omega * X ^ 5 := by ring
  rw [h1a] at h1
  rw [h2a] at h2
  have hdiff : (1 - C₂ (-X ^ 3) * ZVar) * (1 - C₂ (X ^ 3) * ZVar) = 1 - C₂ (X ^ 6) * ZVar ^ 2 := by
    have hpow : C₂ (-X ^ 3) * C₂ (X ^ 3) = - C₂ (X ^ 6) := by
      rw [← map_mul, show (-X ^ 3 : QOmega⟦X⟧) * X ^ 3 = -(X ^ 6) by ring, map_neg]
    calc (1 - C₂ (-X ^ 3) * ZVar) * (1 - C₂ (X ^ 3) * ZVar)
        = 1 - (C₂ (-X ^ 3) + C₂ (X ^ 3)) * ZVar + (C₂ (-X ^ 3) * C₂ (X ^ 3)) * ZVar ^ 2 := by ring
      _ = 1 - C₂ (X ^ 6) * ZVar ^ 2 := by
          rw [← map_add, neg_add_cancel, map_zero, zero_mul, sub_zero, hpow]; ring
  have hassocL : ∀ p1 p2 p3 b1 b2 b3 : (QOmega⟦X⟧)⟦X⟧,
      (p1 * (p2 * p3)) * (b1 * (b2 * b3)) = (p1 * b1) * ((p2 * b2) * (p3 * b3)) :=
    fun _ _ _ _ _ _ => by ring
  have hassocR : ∀ s1 s2 sb1 sb2 sb3 : (QOmega⟦X⟧)⟦X⟧,
      (s1 * sb1) * ((s2 * sb2) * sb3) = (s2 * s1) * (sb1 * (sb2 * sb3)) :=
    fun _ _ _ _ _ => by ring
  calc (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) * H_rhs
      = ((1 - C₂ (X ^ 4) * ZVar) * ((1 - C₂ (-X ^ 3) * ZVar) * (1 - C₂ (X ^ 3) * ZVar))) *
          (qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 4) (X ^ 2) *
            (qBinomSeries (-C QOmega.omega * X ^ 2) (-X ^ 3) (X ^ 2) * eulerOneSeries (X ^ 3) (X ^ 2))) := by
        rw [hdiff]; rfl
    _ = ((1 - C₂ (X ^ 4) * ZVar) * qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 4) (X ^ 2)) *
          (((1 - C₂ (-X ^ 3) * ZVar) * qBinomSeries (-C QOmega.omega * X ^ 2) (-X ^ 3) (X ^ 2)) *
            ((1 - C₂ (X ^ 3) * ZVar) * eulerOneSeries (X ^ 3) (X ^ 2))) := hassocL _ _ _ _ _ _
    _ = (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) *
            substQ (X ^ 2) (qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 4) (X ^ 2)) *
          (((1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) *
              substQ (X ^ 2) (qBinomSeries (-C QOmega.omega * X ^ 2) (-X ^ 3) (X ^ 2))) *
            substQ (X ^ 2) (eulerOneSeries (X ^ 3) (X ^ 2))) := by
        rw [h1, h2, h3]
    _ = _ := by
        rw [hassocR]
        simp only [H_rhs, substQ_mul]

private lemma G_F_eq_H_rhs : G_F = H_rhs := by
  have hP0 : ((1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2)).coeff 0 = 1 := by
    simp [ZVar]
  have hS0 : ((1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) *
      (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar)).coeff 0 = 1 := by
    simp [ZVar]
  have hH0 : G_F.coeff 0 = H_rhs.coeff 0 := by
    rw [coeff_G_F 0, show B3 0 = 1 by unfold B3; simp [qPoch_zero, psInv_one]]
    simp [H_rhs, PowerSeries.coeff_zero_eq_constantCoeff, qBinomSeries, eulerOneSeries,
      qPoch_zero, psInv_one]
  exact eq_of_qdiff (by simp) _ _ G_F H_rhs hP0 hS0 hH0 G_F_qdiff H_rhs_qdiff


private lemma neg_X2_mod12_id :
    qPochInf (-X ^ 2 : QOmega⟦X⟧) (X ^ 2) *
      (qPochInf (X ^ 2) (X ^ 12) * qPochInf (X ^ 6) (X ^ 12) * qPochInf (X ^ 10) (X ^ 12)) = 1 := by
  have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hQ4 : (X ^ 4 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hne4 : (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ4 (by rw [hQ4]; exact zero_ne_one)
  have hsplit3 : qPochInf (X ^ 2 : QOmega⟦X⟧) (X ^ 4) =
      qPochInf (X ^ 2) (X ^ 12) * qPochInf (X ^ 6) (X ^ 12) * qPochInf (X ^ 10) (X ^ 12) := by
    rw [qPochInf_split_3 (X ^ 2) (X ^ 4) hQ4]
    have hp1 : ((X ^ 4 : QOmega⟦X⟧) ^ 3) = X ^ 12 := by ring
    have hp2 : (X ^ 2 : QOmega⟦X⟧) * X ^ 4 = X ^ 6 := by ring
    have hp3 : (X ^ 2 : QOmega⟦X⟧) * (X ^ 4) ^ 2 = X ^ 10 := by ring
    rw [hp1, hp2, hp3]
  have hev : qPochInf (X ^ 2 : QOmega⟦X⟧) (X ^ 2) =
      qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 4) (X ^ 4) := by
    rw [qPochInf_split_even_odd (X ^ 2) (X ^ 2) hQ2]
    have hp1 : ((X ^ 2 : QOmega⟦X⟧) ^ 2) = X ^ 4 := by ring
    have hp2 : (X ^ 2 : QOmega⟦X⟧) * X ^ 2 = X ^ 4 := by ring
    rw [hp1, hp2]
  have hneg : qPochInf (X ^ 2 : QOmega⟦X⟧) (X ^ 2) * qPochInf (-X ^ 2) (X ^ 2) =
      qPochInf (X ^ 4) (X ^ 4) := by
    rw [qPochInf_mul_neg (X ^ 2) (X ^ 2) hQ2]
    have hp : ((X ^ 2 : QOmega⟦X⟧) ^ 2) = X ^ 4 := by ring
    rw [hp]
  have hprod4 : qPochInf (-X ^ 2 : QOmega⟦X⟧) (X ^ 2) * qPochInf (X ^ 2) (X ^ 4) *
      qPochInf (X ^ 4) (X ^ 4) = qPochInf (X ^ 4) (X ^ 4) := by
    calc qPochInf (-X ^ 2) (X ^ 2) * qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 4) (X ^ 4)
        = (qPochInf (X ^ 2) (X ^ 4) * qPochInf (X ^ 4) (X ^ 4)) * qPochInf (-X ^ 2) (X ^ 2) := by ring
      _ = qPochInf (X ^ 2) (X ^ 2) * qPochInf (-X ^ 2) (X ^ 2) := by rw [← hev]
      _ = qPochInf (X ^ 4) (X ^ 4) := hneg
  have hcan := congrArg (· * psInv (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 4))) hprod4
  rw [mul_assoc _ (qPochInf (X ^ 4) (X ^ 4)), psInv_mul_cancel hne4, mul_one] at hcan
  rwa [← hsplit3]

private noncomputable def B1 (N : ℕ) : QOmega⟦X⟧ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
    if i + 2 * j + 3 * k = N then
      (-1 : QOmega⟦X⟧) ^ k * X ^ (3 * k * (k - 1) + i + 6 * j + 9 * k) *
        psInv (qPoch X X i) * psInv (qPoch (X ^ 4) (X ^ 4) j) * psInv (qPoch (X ^ 6) (X ^ 6) k)
    else 0

private noncomputable def A1 (N : ℕ) : QOmega⟦X⟧ :=
  X ^ (N * (N - 1)) * B1 N

private noncomputable def F1 : QOmega⟦X⟧ := ∑' N : ℕ, A1 N

private noncomputable def E_u1 : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i => X ^ i * psInv (qPoch X X i)

private noncomputable def P_w1 : (QOmega⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun m =>
    if 3 ∣ m then
      (-1 : QOmega⟦X⟧) ^ (m / 3) * X ^ (3 * (m / 3) * (m / 3 - 1) + 9 * (m / 3)) *
        psInv (qPoch (X ^ 6) (X ^ 6) (m / 3))
    else 0

private noncomputable def G_F1 : (QOmega⟦X⟧)⟦X⟧ := E_u1 * E_v * P_w1

private lemma coeff_G_F1 (N : ℕ) : G_F1.coeff N = B1 N := by
  unfold G_F1 B1
  rw [coeff_mul_eq_double_sum (E_u1 * E_v) P_w1 N]
  have hexp1 : ∑ ij ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        (if ij + k' = N then (E_u1 * E_v).coeff ij * P_w1.coeff k' else (0 : QOmega⟦X⟧)) =
      ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        if i + j' + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else 0 := by
    have h1 : ∀ ij ∈ Finset.range (N + 1),
        (∑ k' ∈ Finset.range (N + 1),
          if ij + k' = N then (E_u1 * E_v).coeff ij * P_w1.coeff k' else (0 : QOmega⟦X⟧)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
          if i + j' = ij ∧ ij + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else 0 := by
      intro ij hij
      have hij' : ij ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hij)
      rw [coeff_mul_eq_double_sum E_u1 E_v ij]
      have hpad : (∑ i ∈ Finset.range (ij + 1), ∑ j' ∈ Finset.range (ij + 1),
            if i + j' = ij then E_u1.coeff i * E_v.coeff j' else (0 : QOmega⟦X⟧)) =
          ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
            if i + j' = ij then E_u1.coeff i * E_v.coeff j' else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by omega : ij + 1 ≤ N + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ ij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          symm
          rw [← Finset.sum_subset (Finset.range_mono (by omega : ij + 1 ≤ N + 1))]
          · intro j' _ hj_not
            rw [if_neg (by intro heq; apply hj_not; exact Finset.mem_range.mpr (by omega))]
        · intro i _ hi_not
          refine Finset.sum_eq_zero fun j' _ => ?_
          rw [if_neg (by intro heq; apply hi_not; exact Finset.mem_range.mpr (by omega))]
      rw [hpad]
      have hre : (∑ k' ∈ Finset.range (N + 1),
            if ij + k' = N then
              (∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
                if i + j' = ij then E_u1.coeff i * E_v.coeff j' else (0 : QOmega⟦X⟧)) * P_w1.coeff k'
            else 0) =
          ∑ k' ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1),
            if i + j' = ij ∧ ij + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else 0 := by
        refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hk : ij + k' = N
        · rw [if_pos hk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j' _ => ?_
          by_cases hij2 : i + j' = ij <;> simp [hij2, hk]
        · rw [if_neg hk]
          symm
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j' _ => ?_
          rw [if_neg (by tauto)]
      rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    have hswap : (∑ ij ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
          ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
            if i + j' = ij ∧ ij + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else (0 : QOmega⟦X⟧)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
          ∑ ij ∈ Finset.range (N + 1),
            if i + j' = ij ∧ ij + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun k' _ => ?_
    by_cases hsum : i + j' + k' = N
    · rw [if_pos hsum, Finset.sum_eq_single (i + j')]
      · rw [if_pos ⟨rfl, hsum⟩]
      · intro ij _ hij; rw [if_neg]; omega
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero fun ij _ => ?_
      rw [if_neg]; omega
  rw [hexp1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit2 : (∑ j' ∈ Finset.range (N + 1), ∑ k' ∈ Finset.range (N + 1),
        if i + j' + k' = N then E_u1.coeff i * E_v.coeff j' * P_w1.coeff k' else (0 : QOmega⟦X⟧)) =
      ∑ j' ∈ Finset.range (N + 1), if 2 ∣ j' then
        ∑ k' ∈ Finset.range (N + 1),
          if i + 2 * (j' / 2) + k' = N then E_u1.coeff i * E_v.coeff (2 * (j' / 2)) * P_w1.coeff k' else 0
      else 0 := by
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hd2 : 2 ∣ j'
    · rw [if_pos hd2]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [show 2 * (j' / 2) = j' by omega]
    · rw [if_neg hd2]
      refine Finset.sum_eq_zero fun k' _ => ?_
      split_ifs
      · simp [E_v, hd2]
      · rfl
  rw [hsplit2, sum_range_dvd_eq N 2 (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h2j : 2 * j ≤ N
  · rw [if_pos h2j, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have hsplit3 : (∑ k' ∈ Finset.range (N + 1),
          if i + 2 * j + k' = N then E_u1.coeff i * E_v.coeff (2 * j) * P_w1.coeff k' else (0 : QOmega⟦X⟧)) =
        ∑ k' ∈ Finset.range (N + 1), if 3 ∣ k' then
          if i + 2 * j + 3 * (k' / 3) = N then
            (-1 : QOmega⟦X⟧) ^ (k' / 3) * X ^ (3 * (k' / 3) * (k' / 3 - 1) + i + 6 * j + 9 * (k' / 3)) *
              psInv (qPoch X X i) * psInv (qPoch (X ^ 4) (X ^ 4) j) * psInv (qPoch (X ^ 6) (X ^ 6) (k' / 3))
          else 0
        else 0 := by
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases hd3 : 3 ∣ k'
      · rw [if_pos hd3]
        have hk' : 3 * (k' / 3) = k' := Nat.mul_div_cancel' hd3
        by_cases heq : i + 2 * j + k' = N
        · rw [if_pos heq, if_pos (by omega)]
          simp only [E_u1, E_v, P_w1, PowerSeries.coeff_mk, if_pos (dvd_mul_right 2 j), if_pos hd3,
            Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
          rw [pow_add, pow_add, pow_add]; ring
        · rw [if_neg heq, if_neg (by omega)]
      · rw [if_neg hd3]
        split_ifs
        · simp [P_w1, hd3]
        · rfl
    simp_rw [hsplit3]
    rw [sum_range_dvd_eq N 3 (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h3k : 3 * k ≤ N
    · rw [if_pos h3k, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    · rw [if_neg h3k, if_neg (by omega)]
  · rw [if_neg h2j]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (by omega)]

private lemma summable_A1 : Summable A1 := by
  have hJ := summable_JOp (Q := (X ^ 2 : QOmega⟦X⟧)) (by simp) G_F1
  have hfn : A1 = fun N => (X ^ 2 : QOmega⟦X⟧) ^ (N * (N - 1) / 2) * G_F1.coeff N := by
    funext N
    rw [A1, coeff_G_F1, ← pow_mul, two_mul_tri_div_two N]
  rw [hfn]
  exact hJ

private lemma JOp_G_F1 : JOp (X ^ 2) G_F1 = F1 := by
  unfold JOp F1
  refine tsum_congr fun N => ?_
  rw [A1, coeff_G_F1, ← pow_mul, two_mul_tri_div_two N]

private lemma coeff_A1_zero : A1 0 = 1 := by
  unfold A1 B1
  simp [qPoch_zero, psInv_one]

private lemma E_u1_qdiff_one : (1 - C₂ X * ZVar) * E_u1 = substQ X E_u1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [ZVar, coeff_substQ]
  | succ m =>
    have hl : ((1 - C₂ X * ZVar) * E_u1).coeff (m + 1) =
        E_u1.coeff (m + 1) - X * E_u1.coeff m := by
      rw [sub_mul, one_mul, map_sub]
      congr 1
      rw [show C₂ X * ZVar * E_u1 = PowerSeries.X * (C₂ X * E_u1) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [hl, coeff_substQ]
    simp only [E_u1, PowerSeries.coeff_mk]
    have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := X) (by simp) m
    have hpow : (X : QOmega⟦X⟧) ^ (m + 1) = X * X ^ m := pow_succ' X m
    have halg : ∀ a b p : QOmega⟦X⟧, a * p - a * ((1 - b) * p) = b * (a * p) :=
      fun _ _ _ => by ring
    rw [← hid, ← mul_assoc (X : QOmega⟦X⟧) (X ^ m), ← hpow]
    exact halg (X ^ (m + 1)) (X ^ (m + 1)) (psInv (qPoch X X (m + 1)))

private lemma E_u1_qdiff :
    (1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * E_u1 = substQ (X ^ 2) E_u1 := by
  have h1 := congrArg (substQ X) E_u1_qdiff_one
  rw [substQ_mul, substQ_sub, substQ_one, substQ_mul, substQ_C, substQ_ZVar, substQ_substQ,
    ← pow_two] at h1
  have hrew : 1 - C₂ X * (C₂ X * ZVar) = 1 - C₂ (X ^ 2) * ZVar := by
    rw [← mul_assoc, ← map_mul, ← pow_two]
  rw [hrew] at h1
  calc (1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * E_u1
      = (1 - C₂ (X ^ 2) * ZVar) * ((1 - C₂ X * ZVar) * E_u1) := by ring
    _ = (1 - C₂ (X ^ 2) * ZVar) * substQ X E_u1 := by rw [E_u1_qdiff_one]
    _ = substQ (X ^ 2) E_u1 := h1

private lemma P_w1_qdiff : P_w1 = (1 - C₂ (X ^ 9) * ZVar ^ 3) * substQ (X ^ 2) P_w1 := by
  refine PowerSeries.ext fun n => ?_
  have hR : ((1 - C₂ (X ^ 9) * ZVar ^ 3) * substQ (X ^ 2) P_w1).coeff n =
      (X ^ 2) ^ n * P_w1.coeff n -
        if 3 ≤ n then X ^ 9 * ((X ^ 2) ^ (n - 3) * P_w1.coeff (n - 3)) else 0 := by
    rw [sub_mul, one_mul, map_sub, coeff_substQ]
    congr 1
    rw [show C₂ (X ^ 9) * ZVar ^ 3 * substQ (X ^ 2) P_w1 =
      C₂ (X ^ 9) * (PowerSeries.X ^ 3 * substQ (X ^ 2) P_w1) by simp [ZVar]; ring]
    rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_ite]
    split_ifs with h
    · rw [coeff_substQ]
    · rw [mul_zero]
  rw [hR]
  by_cases hn3 : n < 3
  · rw [if_neg (by omega)]
    have hp : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hp with rfl | rfl | rfl
    · simp [P_w1]
    · simp [P_w1]
    · simp [P_w1]
  · have h3le : 3 ≤ n := by omega
    rw [if_pos h3le]
    let m := n - 3
    have hm : n = m + 3 := by omega
    rw [hm, Nat.add_sub_cancel]
    simp only [P_w1, PowerSeries.coeff_mk]
    by_cases hd3 : 3 ∣ m
    · have hd3' : 3 ∣ m + 3 := by
        rcases hd3 with ⟨k', hk'⟩; exact ⟨k' + 1, by omega⟩
      rw [if_pos hd3, if_pos hd3']
      have hkdiv : (m + 3) / 3 = m / 3 + 1 := by omega
      rw [hkdiv]
      set k := m / 3
      have hmk : m = 3 * k := by omega
      have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := (X ^ 6 : QOmega⟦X⟧)) (by simp) k
      have hpow1 : ((X ^ 2 : QOmega⟦X⟧) ^ (m + 3)) = (X ^ 6 : QOmega⟦X⟧) ^ (k + 1) := by
        rw [hmk, ← pow_mul, ← pow_mul]; congr 1; omega
      have hpow2 : ((X ^ 2 : QOmega⟦X⟧) ^ m) = (X ^ 6 : QOmega⟦X⟧) ^ k := by
        rw [hmk, ← pow_mul, ← pow_mul]; congr 1; omega
      have hexp : 3 * (k + 1) * (k + 1 - 1) + 9 * (k + 1) =
          3 * k * (k - 1) + 9 * k + (9 + 6 * k) := by
        cases k with
        | zero => simp
        | succ r => rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
      have hxp : (X ^ (3 * (k + 1) * (k + 1 - 1) + 9 * (k + 1)) : QOmega⟦X⟧) =
          X ^ 9 * (X ^ 6) ^ k * X ^ (3 * k * (k - 1) + 9 * k) := by
        rw [hexp, pow_add, pow_add, ← pow_mul]; ring
      calc (-1 : QOmega⟦X⟧) ^ (k + 1) * X ^ (3 * (k + 1) * (k + 1 - 1) + 9 * (k + 1)) *
            psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))
          = (-1 : QOmega⟦X⟧) ^ (k + 1) * X ^ (3 * (k + 1) * (k + 1 - 1) + 9 * (k + 1)) *
              ((X ^ 6) ^ (k + 1) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1)) +
                (1 - (X ^ 6) ^ (k + 1)) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))) := by
            ring
        _ = (X ^ 2) ^ (m + 3) * ((-1 : QOmega⟦X⟧) ^ (k + 1) *
              X ^ (3 * (k + 1) * (k + 1 - 1) + 9 * (k + 1)) * psInv (qPoch (X ^ 6) (X ^ 6) (k + 1))) -
              X ^ 9 * ((X ^ 2) ^ m * ((-1 : QOmega⟦X⟧) ^ k * X ^ (3 * k * (k - 1) + 9 * k) *
                psInv (qPoch (X ^ 6) (X ^ 6) k))) := by
            rw [hid, hpow1, hpow2, hxp, pow_succ (-1 : QOmega⟦X⟧)]
            ring
    · have hd3' : ¬ 3 ∣ m + 3 := by
        intro h; apply hd3
        rcases h with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      simp [hd3, hd3']

private lemma G_F1_qdiff :
    (1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) * G_F1 =
      (1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar) *
        substQ (X ^ 2) G_F1 := by
  have hdiff6 : (1 - C₂ (X ^ 3) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) = 1 - C₂ (X ^ 6) * ZVar ^ 2 := by
    have hpow : C₂ (X ^ 3) * C₂ (X ^ 3) = C₂ (X ^ 6) := by
      rw [← map_mul, show (X ^ 3 : QOmega⟦X⟧) * X ^ 3 = X ^ 6 by ring]
    calc (1 - C₂ (X ^ 3) * ZVar) * (1 + C₂ (X ^ 3) * ZVar)
        = 1 - (C₂ (X ^ 3) * C₂ (X ^ 3)) * ZVar ^ 2 := by ring
      _ = 1 - C₂ (X ^ 6) * ZVar ^ 2 := by rw [hpow]
  have hmul : (1 - C₂ (X ^ 3) * ZVar) *
        ((1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) * G_F1) =
      (1 - C₂ (X ^ 3) * ZVar) *
        ((1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar) *
          substQ (X ^ 2) G_F1) := by
    have hG : substQ (X ^ 2) G_F1 = substQ (X ^ 2) E_u1 * substQ (X ^ 2) E_v * substQ (X ^ 2) P_w1 := by
      unfold G_F1; simp only [substQ_mul]
    have hfac : (1 - C₂ (X ^ 3) * ZVar) * (1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) *
          (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar) =
        1 - C₂ (X ^ 9) * ZVar ^ 3 := by
      have h := omega_cubic_factor (C₂ (X ^ 3) * ZVar)
      have hp1 : C₂ (C QOmega.omega) * (C₂ (X ^ 3) * ZVar) = C₂ (C QOmega.omega * X ^ 3) * ZVar := by
        rw [← mul_assoc, ← map_mul]
      have hp2 : C₂ (C (QOmega.omega ^ 2)) * (C₂ (X ^ 3) * ZVar) =
          C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar := by
        rw [← mul_assoc, ← map_mul]
      have hp3 : (C₂ (X ^ 3) * ZVar) ^ 3 = C₂ (X ^ 9) * ZVar ^ 3 := by
        rw [mul_pow, ← map_pow, show ((X ^ 3 : QOmega⟦X⟧) ^ 3) = X ^ 9 by ring]
      rwa [hp1, hp2, hp3] at h
    calc (1 - C₂ (X ^ 3) * ZVar) *
          ((1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) * G_F1)
        = ((1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * E_u1) *
            (((1 - C₂ (X ^ 3) * ZVar) * (1 + C₂ (X ^ 3) * ZVar)) * E_v) * P_w1 := by
          unfold G_F1; ring
      _ = substQ (X ^ 2) E_u1 * substQ (X ^ 2) E_v *
            ((1 - C₂ (X ^ 9) * ZVar ^ 3) * substQ (X ^ 2) P_w1) := by
          rw [hdiff6, E_u1_qdiff, E_v_qdiff, ← P_w1_qdiff]
      _ = (1 - C₂ (X ^ 9) * ZVar ^ 3) * substQ (X ^ 2) G_F1 := by
          rw [hG]; ring
      _ = _ := by rw [← hfac]; ring
  have hP0 : (1 - C₂ (X ^ 3) * ZVar).coeff 0 = 1 := by
    simp [ZVar]
  exact mul_left_cancel_of_coeff_zero_one hP0 hmul

private noncomputable def H_rhs1 : (QOmega⟦X⟧)⟦X⟧ :=
  qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 2) (X ^ 2) *
    (qBinomSeries (-C QOmega.omega) (-X ^ 3) (X ^ 2) * eulerOneSeries X (X ^ 2))

private lemma H_rhs1_qdiff :
    (1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) * H_rhs1 =
      (1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar) *
        substQ (X ^ 2) H_rhs1 := by
  have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have h1 := qBinomSeries_qdiff hQ2 (C (QOmega.omega ^ 2) * X) (X ^ 2)
  have h2 := qBinomSeries_qdiff hQ2 (-C QOmega.omega) (-X ^ 3)
  have h3 := eulerOneSeries_qdiff hQ2 X
  have h1a : (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧) * X ^ 2 = C (QOmega.omega ^ 2) * X ^ 3 := by ring
  have h2a : (-C QOmega.omega : QOmega⟦X⟧) * (-X ^ 3) = C QOmega.omega * X ^ 3 := by ring
  rw [h1a] at h1
  rw [h2a] at h2
  have hadd : (1 + C₂ (X ^ 3) * ZVar : (QOmega⟦X⟧)⟦X⟧) = 1 - C₂ (-X ^ 3) * ZVar := by
    simp [map_neg, sub_neg_eq_add]
  have hassocL : ∀ p1 p2 p3 b1 b2 b3 : (QOmega⟦X⟧)⟦X⟧,
      (p1 * p2 * p3) * (b1 * (b2 * b3)) = (p2 * b1) * ((p3 * b2) * (p1 * b3)) :=
    fun _ _ _ _ _ _ => by ring
  have hassocR : ∀ s1 s2 sb1 sb2 sb3 : (QOmega⟦X⟧)⟦X⟧,
      (s1 * sb1) * ((s2 * sb2) * sb3) = (s2 * s1) * (sb1 * (sb2 * sb3)) :=
    fun _ _ _ _ _ => by ring
  calc (1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) * H_rhs1
      = ((1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 - C₂ (-X ^ 3) * ZVar)) *
          (qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 2) (X ^ 2) *
            (qBinomSeries (-C QOmega.omega) (-X ^ 3) (X ^ 2) * eulerOneSeries X (X ^ 2))) := by
        rw [hadd]; rfl
    _ = ((1 - C₂ (X ^ 2) * ZVar) * qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 2) (X ^ 2)) *
          (((1 - C₂ (-X ^ 3) * ZVar) * qBinomSeries (-C QOmega.omega) (-X ^ 3) (X ^ 2)) *
            ((1 - C₂ X * ZVar) * eulerOneSeries X (X ^ 2))) := hassocL _ _ _ _ _ _
    _ = (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar) *
            substQ (X ^ 2) (qBinomSeries (C (QOmega.omega ^ 2) * X) (X ^ 2) (X ^ 2)) *
          (((1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) *
              substQ (X ^ 2) (qBinomSeries (-C QOmega.omega) (-X ^ 3) (X ^ 2))) *
            substQ (X ^ 2) (eulerOneSeries X (X ^ 2))) := by
        rw [h1, h2, h3]
    _ = _ := by
        rw [hassocR]
        simp only [H_rhs1, substQ_mul]

private lemma G_F1_eq_H_rhs1 : G_F1 = H_rhs1 := by
  have hP0 : ((1 - C₂ X * ZVar) * (1 - C₂ (X ^ 2) * ZVar) * (1 + C₂ (X ^ 3) * ZVar)).coeff 0 = 1 := by
    simp [ZVar]
  have hS0 : ((1 - C₂ (C QOmega.omega * X ^ 3) * ZVar) *
      (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 3) * ZVar)).coeff 0 = 1 := by
    simp [ZVar]
  have hH0 : G_F1.coeff 0 = H_rhs1.coeff 0 := by
    rw [coeff_G_F1 0, show B1 0 = 1 by unfold B1; simp [qPoch_zero, psInv_one]]
    simp [H_rhs1, PowerSeries.coeff_zero_eq_constantCoeff, qBinomSeries, eulerOneSeries,
      qPoch_zero, psInv_one]
  exact eq_of_qdiff (by simp) _ _ G_F1 H_rhs1 hP0 hS0 hH0 G_F1_qdiff H_rhs1_qdiff

private lemma F1_eq_J_tpia :
    F1 = qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) *
      ∑' k : ℕ, qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
        psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
        (C (QOmega.omega ^ 2) * X) ^ k := by
  have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hc2 : (-X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have htw : (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hj := J_tpia (Q := (X ^ 2 : QOmega⟦X⟧)) (a := C QOmega.omega * X ^ 2) (b := -C QOmega.omega)
    (c := -X ^ 2) (t := C (QOmega.omega ^ 2) * X) hQ2 hc2 htw
  have hneg_c : -(-X ^ 2 : QOmega⟦X⟧) = X ^ 2 := by ring
  have h_at : -(C QOmega.omega * X ^ 2 : QOmega⟦X⟧) * (C (QOmega.omega ^ 2) * X) = -X ^ 3 := by
    rw [neg_mul, mul_assoc, mul_left_comm (X ^ 2), ← mul_assoc (C QOmega.omega), ← map_mul,
      show QOmega.omega * QOmega.omega ^ 2 = QOmega.omega ^ 3 by ring, QOmega.omega_cube, map_one, one_mul]
    ring
  have h_bt : -(-C QOmega.omega : QOmega⟦X⟧) * (C (QOmega.omega ^ 2) * X) = X := by
    rw [neg_neg, ← mul_assoc, ← map_mul,
      show QOmega.omega * QOmega.omega ^ 2 = QOmega.omega ^ 3 by ring, QOmega.omega_cube, map_one, one_mul]
  rw [hneg_c, h_at, h_bt] at hj
  change JOp (X ^ 2) H_rhs1 = _ at hj
  rwa [← G_F1_eq_H_rhs1, JOp_G_F1] at hj

private lemma qPoch_mul_neg {R : Type*} [CommRing R] (a Q : R) (n : ℕ) :
    qPoch a Q n * qPoch (-a) Q n = qPoch (a ^ 2) (Q ^ 2) n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    rw [qPoch_succ, qPoch_succ, qPoch_succ,
      show qPoch a Q k * (1 - a * Q ^ k) * (qPoch (-a) Q k * (1 - (-a) * Q ^ k)) =
        (qPoch a Q k * qPoch (-a) Q k) * ((1 - a * Q ^ k) * (1 - (-a) * Q ^ k)) by ring, ih]
    congr 1
    rw [← pow_mul, mul_comm 2 k, pow_mul]
    ring

private lemma rosengren_445 (k : ℕ) :
    C (1 - QOmega.omega) *
        (qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
          psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
          (C (QOmega.omega ^ 2) * X) ^ k) =
      qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
        ((C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k) := by
  have hden : psInv (qPoch (X ^ 2 : QOmega⟦X⟧) (X ^ 2) k) *
      psInv (qPoch (-X ^ 2 : QOmega⟦X⟧) (X ^ 2) k) = psInv (qPoch (X ^ 4) (X ^ 4) k) := by
    have h1 : qPoch (X ^ 2 : QOmega⟦X⟧) (X ^ 2) k * qPoch (-X ^ 2) (X ^ 2) k = qPoch (X ^ 4) (X ^ 4) k := by
      rw [qPoch_mul_neg]; ring_nf
    have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
    have hQ4 : (X ^ 4 : QOmega⟦X⟧).constantCoeff = 0 := by simp
    have hne1 : (qPoch (X ^ 2 : QOmega⟦X⟧) (X ^ 2) k).constantCoeff ≠ 0 :=
      constantCoeff_qPoch_ne_zero hQ2 (by simp) k
    have hne2 : (qPoch (-X ^ 2 : QOmega⟦X⟧) (X ^ 2) k).constantCoeff ≠ 0 :=
      constantCoeff_qPoch_ne_zero hQ2 (by simp) k
    have hne4 : (qPoch (X ^ 4 : QOmega⟦X⟧) (X ^ 4) k).constantCoeff ≠ 0 :=
      constantCoeff_qPoch_ne_zero hQ4 (by simp) k
    calc psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k)
        = psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
            (qPoch (X ^ 4) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k)) := by
          rw [psInv_mul_cancel hne4, mul_one]
      _ = (psInv (qPoch (X ^ 2) (X ^ 2) k) * qPoch (X ^ 2) (X ^ 2) k) *
            (psInv (qPoch (-X ^ 2) (X ^ 2) k) * qPoch (-X ^ 2) (X ^ 2) k) *
            psInv (qPoch (X ^ 4) (X ^ 4) k) := by
          rw [← h1]; ring
      _ = psInv (qPoch (X ^ 4) (X ^ 4) k) := by
          rw [mul_psInv_cancel hne1, mul_psInv_cancel hne2, one_mul, one_mul]
  have hnum : C (1 - QOmega.omega) *
      (qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k) =
      (1 - C QOmega.omega * (X ^ 2) ^ k) * qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k := by
    have h1mc : C (1 - QOmega.omega) = (1 - C QOmega.omega : QOmega⟦X⟧) := by
      rw [map_sub, map_one]
    have hpos : qPoch (C QOmega.omega : QOmega⟦X⟧) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k =
        qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k := by
      rw [qPoch_mul_neg, ← map_pow, show ((X ^ 2 : QOmega⟦X⟧) ^ 2) = X ^ 4 by ring]
    calc C (1 - QOmega.omega) *
          (qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k)
        = ((1 - C QOmega.omega) * qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k) *
            qPoch (-C QOmega.omega) (X ^ 2) k := by rw [h1mc]; ring
      _ = qPoch (C QOmega.omega) (X ^ 2) (k + 1) * qPoch (-C QOmega.omega) (X ^ 2) k := by
          rw [← qPoch_succ_shift]
      _ = (1 - C QOmega.omega * (X ^ 2) ^ k) *
            (qPoch (C QOmega.omega) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k) := by
          rw [qPoch_succ]; ring
      _ = _ := by rw [hpos]
  have hdiff : (1 - C QOmega.omega * (X ^ 2) ^ k) * (C (QOmega.omega ^ 2) * X) ^ k =
      (C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k := by
    rw [sub_mul, one_mul, mul_assoc, ← mul_pow, show (X ^ 2 : QOmega⟦X⟧) * (C (QOmega.omega ^ 2) * X) =
      C (QOmega.omega ^ 2) * X ^ 3 by ring]
  calc C (1 - QOmega.omega) *
        (qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
          psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
          (C (QOmega.omega ^ 2) * X) ^ k)
      = (C (1 - QOmega.omega) * (qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k *
            qPoch (-C QOmega.omega) (X ^ 2) k)) *
          (psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k)) *
          (C (QOmega.omega ^ 2) * X) ^ k := by ring
    _ = ((1 - C QOmega.omega * (X ^ 2) ^ k) * qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k) *
          psInv (qPoch (X ^ 4) (X ^ 4) k) * (C (QOmega.omega ^ 2) * X) ^ k := by rw [hnum, hden]
    _ = qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
          ((1 - C QOmega.omega * (X ^ 2) ^ k) * (C (QOmega.omega ^ 2) * X) ^ k) := by ring
    _ = _ := by rw [hdiff]

private lemma F1_453_sum :
    (∑' k : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
        ((C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k)) =
      qPochInf (C QOmega.omega * X) (X ^ 4) * psInv (qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4)) -
        C QOmega.omega * (qPochInf (C QOmega.omega * X ^ 3) (X ^ 4) *
          psInv (qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4))) := by
  have hQ4 : (X ^ 4 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have htw1 : (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have htw3 : (C (QOmega.omega ^ 2) * X ^ 3 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hS_a : Summable fun m : ℕ =>
      qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
        (C (QOmega.omega ^ 2) * X) ^ m := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro m hm
    have hlt : (n : ENat) < (m : ENat) := by exact_mod_cast (by omega : n < m)
    exact hlt.trans_le ((pow_order_ge htw1 m).trans (order_le_mul_left _ _))
  have hS_b : Summable fun m : ℕ =>
      qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
        (C (QOmega.omega ^ 2) * X ^ 3) ^ m := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro m hm
    have hlt : (n : ENat) < (m : ENat) := by exact_mod_cast (by omega : n < m)
    exact hlt.trans_le ((pow_order_ge htw3 m).trans (order_le_mul_left _ _))
  have hS_bc : Summable fun m : ℕ =>
      C QOmega.omega * (qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
        (C (QOmega.omega ^ 2) * X ^ 3) ^ m) :=
    hS_b.mul_left (C QOmega.omega)
  have hfn : (fun k : ℕ => qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
        ((C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k)) =
      fun k => qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
          (C (QOmega.omega ^ 2) * X) ^ k -
        C QOmega.omega * (qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
          (C (QOmega.omega ^ 2) * X ^ 3) ^ k) := by
    funext k
    rw [mul_sub, mul_left_comm (C QOmega.omega)]
  rw [hfn, hS_a.tsum_sub hS_bc, hS_b.tsum_mul_left]
  have hqb1 := qBinom_inf (C (QOmega.omega ^ 2) : QOmega⟦X⟧) (C (QOmega.omega ^ 2) * X) (X ^ 4) htw1 hQ4
  have hqb3 := qBinom_inf (C (QOmega.omega ^ 2) : QOmega⟦X⟧) (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) htw3 hQ4
  have hw_p : (C (QOmega.omega ^ 2) : QOmega⟦X⟧) * (C (QOmega.omega ^ 2) * X) = C QOmega.omega * X := by
    rw [← mul_assoc, ← map_mul, show QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega ^ 3 * QOmega.omega by ring,
      QOmega.omega_cube, one_mul]
  have hw_p3 : (C (QOmega.omega ^ 2) : QOmega⟦X⟧) * (C (QOmega.omega ^ 2) * X ^ 3) = C QOmega.omega * X ^ 3 := by
    rw [← mul_assoc, ← map_mul, show QOmega.omega ^ 2 * QOmega.omega ^ 2 = QOmega.omega ^ 3 * QOmega.omega by ring,
      QOmega.omega_cube, one_mul]
  rw [hw_p] at hqb1
  rw [hw_p3] at hqb3
  have hne_w1 : (qPochInf (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧) (X ^ 4)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ4 (by rw [htw1]; exact zero_ne_one)
  have hne_w3 : (qPochInf (C (QOmega.omega ^ 2) * X ^ 3 : QOmega⟦X⟧) (X ^ 4)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ4 (by rw [htw3]; exact zero_ne_one)
  have hinv1 : (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
      (C (QOmega.omega ^ 2) * X) ^ m) =
      qPochInf (C QOmega.omega * X) (X ^ 4) * psInv (qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4)) := by
    calc (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
            (C (QOmega.omega ^ 2) * X) ^ m)
        = (psInv (qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4)) *
            qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4)) *
            (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
              (C (QOmega.omega ^ 2) * X) ^ m) := by
          rw [mul_psInv_cancel hne_w1, one_mul]
      _ = qPochInf (C QOmega.omega * X) (X ^ 4) * psInv (qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4)) := by
          rw [mul_assoc, hqb1, mul_comm]
  have hinv3 : (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
      (C (QOmega.omega ^ 2) * X ^ 3) ^ m) =
      qPochInf (C QOmega.omega * X ^ 3) (X ^ 4) * psInv (qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)) := by
    calc (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
            (C (QOmega.omega ^ 2) * X ^ 3) ^ m)
        = (psInv (qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)) *
            qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)) *
            (∑' m : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) m * psInv (qPoch (X ^ 4) (X ^ 4) m) *
              (C (QOmega.omega ^ 2) * X ^ 3) ^ m) := by
          rw [mul_psInv_cancel hne_w3, one_mul]
      _ = qPochInf (C QOmega.omega * X ^ 3) (X ^ 4) * psInv (qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4)) := by
          rw [mul_assoc, hqb3, mul_comm]
  rw [hinv1, hinv3]

private lemma F1_453 :
    C (1 - QOmega.omega) * F1 =
      qPochInf (-X ^ 2) (X ^ 2) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) := by
  have hQ2 : (X ^ 2 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hQ4 : (X ^ 4 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have htw1 : (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have htw3 : (C (QOmega.omega ^ 2) * X ^ 3 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hS1 : Summable fun k : ℕ =>
      qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
        psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
        (C (QOmega.omega ^ 2) * X) ^ k := by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
    intro k hk
    have hlt : (n : ENat) < (k : ENat) := by exact_mod_cast (by omega : n < k)
    exact hlt.trans_le ((pow_order_ge htw1 k).trans (order_le_mul_left _ _))
  have hsplit_ev : qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) =
      qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) := by
    rw [qPochInf_split_even_odd (C (QOmega.omega ^ 2) * X) (X ^ 2) hQ2]
    have hp1 : ((X ^ 2 : QOmega⟦X⟧) ^ 2) = X ^ 4 := by ring
    have hp2 : C (QOmega.omega ^ 2) * X * X ^ 2 = C (QOmega.omega ^ 2) * X ^ 3 := by ring
    rw [hp1, hp2]
  have hne_w1 : (qPochInf (C (QOmega.omega ^ 2) * X : QOmega⟦X⟧) (X ^ 4)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ4 (by rw [htw1]; exact zero_ne_one)
  have hne_w3 : (qPochInf (C (QOmega.omega ^ 2) * X ^ 3 : QOmega⟦X⟧) (X ^ 4)).constantCoeff ≠ 0 :=
    constantCoeff_qPochInf_ne_zero hQ4 (by rw [htw3]; exact zero_ne_one)
  have hassoc_k : ∀ c1 q1 q2 S : QOmega⟦X⟧, c1 * (q1 * q2 * S) = q1 * q2 * (c1 * S) :=
    fun _ _ _ _ => by ring
  have hmul_sum : C (1 - QOmega.omega) *
        (qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) *
          ∑' k : ℕ, qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
            psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
            (C (QOmega.omega ^ 2) * X) ^ k) =
      qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) *
        ∑' k : ℕ, qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
          ((C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k) := by
    let fL : ℕ → QOmega⟦X⟧ := fun k =>
      qPoch (C QOmega.omega * X ^ 2) (X ^ 2) k * qPoch (-C QOmega.omega) (X ^ 2) k *
        psInv (qPoch (X ^ 2) (X ^ 2) k) * psInv (qPoch (-X ^ 2) (X ^ 2) k) *
        (C (QOmega.omega ^ 2) * X) ^ k
    let fR : ℕ → QOmega⟦X⟧ := fun k =>
      qPoch (C (QOmega.omega ^ 2)) (X ^ 4) k * psInv (qPoch (X ^ 4) (X ^ 4) k) *
        ((C (QOmega.omega ^ 2) * X) ^ k - C QOmega.omega * (C (QOmega.omega ^ 2) * X ^ 3) ^ k)
    change C (1 - QOmega.omega) *
          (qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) * ∑' k, fL k) =
        qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) * ∑' k, fR k
    rw [hassoc_k, ← hS1.tsum_mul_left]
    exact congrArg (qPochInf (-X ^ 2) (X ^ 2) * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 2) * ·)
      (tsum_congr rosengren_445)
  have hassoc1 : ∀ n2 w1 w3 om t1 iw1 t3 iw3 : QOmega⟦X⟧,
      n2 * (w1 * w3) * (t1 * iw1 - om * (t3 * iw3)) =
        n2 * (t1 * (iw1 * w1) * w3 - om * (t3 * (iw3 * w3)) * w1) := by
    intro _ _ _ _ _ _ _ _; ring
  have hassoc2 : ∀ n2 t1 w3 om t3 w1 : QOmega⟦X⟧,
      n2 * (t1 * w3 - om * t3 * w1) = n2 * (t1 * w3 - om * w1 * t3) := by
    intro _ _ _ _ _ _; ring
  rw [F1_eq_J_tpia, hmul_sum, F1_453_sum, hsplit_ev, hassoc1,
    mul_psInv_cancel hne_w1, mul_psInv_cancel hne_w3, mul_one, mul_one, hassoc2]

private noncomputable def P1_prod : QOmega⟦X⟧ :=
  qPochInf X (X ^ 12) * qPochInf (X ^ 4) (X ^ 12) *
    qPochInf (X ^ 6) (X ^ 12) * qPochInf (X ^ 8) (X ^ 12) * qPochInf (X ^ 11) (X ^ 12)

private theorem F1_prod_eq_one : P1_prod * F1 = 1 := by
  have h1 := congrArg (C (1 - QOmega.omega ^ 2) *
      (qPochInf X (X ^ 12) * qPochInf (X ^ 4) (X ^ 12) * qPochInf (X ^ 8) (X ^ 12) *
        qPochInf (X ^ 11) (X ^ 12)) * ·) F1_453
  have hw_eq : (1 - QOmega.omega ^ 2) * (1 - QOmega.omega) = 3 := by
    have hw2 : QOmega.omega ^ 2 = -1 - QOmega.omega := QOmega.omega_sq
    have hw3 : QOmega.omega ^ 3 = 1 := QOmega.omega_cube
    calc (1 - QOmega.omega ^ 2) * (1 - QOmega.omega)
        = 1 - QOmega.omega - QOmega.omega ^ 2 + QOmega.omega ^ 3 := by ring
      _ = 1 - QOmega.omega - (-1 - QOmega.omega) + 1 := by rw [hw2, hw3]
      _ = 3 := by ring
  have hC3 : C (1 - QOmega.omega ^ 2) * C (1 - QOmega.omega) = (3 : QOmega⟦X⟧) := by
    rw [← map_mul, hw_eq, map_ofNat]
  have hassocL : ∀ cw p14811 c1w F : QOmega⟦X⟧,
      cw * p14811 * (c1w * F) = (cw * c1w) * (p14811 * F) := fun _ _ _ _ => by ring
  have hassocR : ∀ cw p14811 n2 diff : QOmega⟦X⟧,
      cw * p14811 * (n2 * diff) = n2 * (cw * p14811 * diff) := fun _ _ _ _ => by ring
  rw [hassocL, hC3] at h1
  conv_rhs at h1 => rw [hassocR]
  have hwqb_rhs : C (1 - QOmega.omega ^ 2) *
        (qPochInf X (X ^ 12) * qPochInf (X ^ 4) (X ^ 12) * qPochInf (X ^ 8) (X ^ 12) *
          qPochInf (X ^ 11) (X ^ 12)) *
        (qPochInf (C QOmega.omega * X) (X ^ 4) * qPochInf (C (QOmega.omega ^ 2) * X ^ 3) (X ^ 4) -
          C QOmega.omega * qPochInf (C (QOmega.omega ^ 2) * X) (X ^ 4) *
            qPochInf (C QOmega.omega * X ^ 3) (X ^ 4)) =
      (3 : QOmega⟦X⟧) * qPochInf (X ^ 2) (X ^ 12) * qPochInf (X ^ 10) (X ^ 12) := by
    have hassocW : ∀ a b c d e f : QOmega⟦X⟧,
        a * (b * c * d * e) * f = a * b * c * d * e * f := fun _ _ _ _ _ _ => by ring
    rw [hassocW]
    exact wqb.symm
  rw [hwqb_rhs] at h1
  have h2 := congrArg (qPochInf (X ^ 6 : QOmega⟦X⟧) (X ^ 12) * ·) h1
  have hassocL2 : ∀ p6 c3 p14811 F : QOmega⟦X⟧,
      p6 * (c3 * (p14811 * F)) = c3 * ((p6 * p14811) * F) := fun _ _ _ _ => by ring
  have hassocP1 : ∀ p1 p4 p6 p8 p11 : QOmega⟦X⟧,
      p6 * (p1 * p4 * p8 * p11) = p1 * p4 * p6 * p8 * p11 := fun _ _ _ _ _ => by ring
  have hP1 : qPochInf (X ^ 6 : QOmega⟦X⟧) (X ^ 12) *
        (qPochInf X (X ^ 12) * qPochInf (X ^ 4) (X ^ 12) * qPochInf (X ^ 8) (X ^ 12) *
          qPochInf (X ^ 11) (X ^ 12)) = P1_prod := by
    unfold P1_prod; exact hassocP1 _ _ _ _ _
  have hassocR2 : ∀ p6 n2 c3 p2 p10 : QOmega⟦X⟧,
      p6 * (n2 * (c3 * p2 * p10)) = c3 * (n2 * (p2 * p6 * p10)) := fun _ _ _ _ _ => by ring
  rw [hassocL2, hP1, hassocR2, neg_X2_mod12_id, mul_one] at h2
  have h3ne : (3 : QOmega) ≠ 0 := by
    intro h; have := congrArg QOmega.re h; change (3 : ℚ) = 0 at this; norm_num at this
  have h3 := congrArg (C ((3 : QOmega)⁻¹) * ·) h2
  have h3c : (3 : QOmega⟦X⟧) = C (3 : QOmega) := (map_ofNat C 3).symm
  have hinv3 : C ((3 : QOmega)⁻¹) * (3 : QOmega⟦X⟧) = (1 : QOmega⟦X⟧) := by
    rw [h3c, ← map_mul, inv_mul_cancel₀ h3ne, map_one]
  rw [← mul_assoc, hinv3, one_mul] at h3
  exact h3

end Block2_Rosengren

section Block3_Recurrence

private lemma coeff_G_F_eq_B3_rec_aux :
    (1 - C₂ (X ^ 4) * ZVar - C₂ (X ^ 6) * ZVar ^ 2 + C₂ (X ^ 10) * ZVar ^ 3) * G_F =
      (1 + C₂ (X ^ 5) * ZVar + C₂ (X ^ 10) * ZVar ^ 2) * substQ (X ^ 2) G_F := by
  have hL : (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2) =
      1 - C₂ (X ^ 4) * ZVar - C₂ (X ^ 6) * ZVar ^ 2 + C₂ (X ^ 10) * ZVar ^ 3 := by
    have hpow : C₂ (X ^ 4) * C₂ (X ^ 6) = C₂ (X ^ 10) := by
      rw [← map_mul, show (X ^ 4 : QOmega⟦X⟧) * X ^ 6 = X ^ 10 by ring]
    calc (1 - C₂ (X ^ 4) * ZVar) * (1 - C₂ (X ^ 6) * ZVar ^ 2)
        = 1 - C₂ (X ^ 4) * ZVar - C₂ (X ^ 6) * ZVar ^ 2 +
            (C₂ (X ^ 4) * C₂ (X ^ 6)) * ZVar ^ 3 := by ring
      _ = _ := by rw [hpow]
  have hR : (1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) *
        (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar) =
      1 + C₂ (X ^ 5) * ZVar + C₂ (X ^ 10) * ZVar ^ 2 := by
    have hsum : C₂ (C QOmega.omega * X ^ 5) + C₂ (C (QOmega.omega ^ 2) * X ^ 5) = - C₂ (X ^ 5) := by
      rw [← map_add, ← map_neg]
      congr 1
      calc C QOmega.omega * X ^ 5 + C (QOmega.omega ^ 2) * X ^ 5
          = (C QOmega.omega + C (QOmega.omega ^ 2)) * X ^ 5 := by rw [← add_mul]
        _ = C (QOmega.omega + QOmega.omega ^ 2) * X ^ 5 := by rw [← map_add]
        _ = C (-1) * X ^ 5 := by rw [QOmega.omega_sq]; ring_nf
        _ = -X ^ 5 := by simp
    have hprod : C₂ (C QOmega.omega * X ^ 5) * C₂ (C (QOmega.omega ^ 2) * X ^ 5) = C₂ (X ^ 10) := by
      rw [← map_mul]
      congr 1
      calc (C QOmega.omega * X ^ 5) * (C (QOmega.omega ^ 2) * X ^ 5)
          = (C QOmega.omega * C (QOmega.omega ^ 2)) * X ^ 10 := by ring
        _ = C (QOmega.omega * QOmega.omega ^ 2) * X ^ 10 := by rw [← map_mul]
        _ = X ^ 10 := by
            rw [show QOmega.omega * QOmega.omega ^ 2 = QOmega.omega ^ 3 by ring, QOmega.omega_cube,
              map_one, one_mul]
    calc (1 - C₂ (C QOmega.omega * X ^ 5) * ZVar) * (1 - C₂ (C (QOmega.omega ^ 2) * X ^ 5) * ZVar)
        = 1 - (C₂ (C QOmega.omega * X ^ 5) + C₂ (C (QOmega.omega ^ 2) * X ^ 5)) * ZVar +
            (C₂ (C QOmega.omega * X ^ 5) * C₂ (C (QOmega.omega ^ 2) * X ^ 5)) * ZVar ^ 2 := by ring
      _ = 1 + C₂ (X ^ 5) * ZVar + C₂ (X ^ 10) * ZVar ^ 2 := by rw [hsum, hprod]; ring
  have h := G_F_qdiff
  rwa [hL, hR] at h

private lemma B3_rec (N : ℕ) :
    B3 N - (if 1 ≤ N then X ^ 4 * B3 (N - 1) else 0) -
        (if 2 ≤ N then X ^ 6 * B3 (N - 2) else 0) +
        (if 3 ≤ N then X ^ 10 * B3 (N - 3) else 0) =
      (X ^ 2) ^ N * B3 N +
        (if 1 ≤ N then X ^ 5 * ((X ^ 2) ^ (N - 1) * B3 (N - 1)) else 0) +
        (if 2 ≤ N then X ^ 10 * ((X ^ 2) ^ (N - 2) * B3 (N - 2)) else 0) := by
  have hc := congrArg (PowerSeries.coeff (R := QOmega⟦X⟧) N) coeff_G_F_eq_B3_rec_aux
  have hpowZ : ∀ (c : QOmega⟦X⟧) (k : ℕ) (H : (QOmega⟦X⟧)⟦X⟧),
      (C₂ c * ZVar ^ k * H).coeff N = if k ≤ N then c * H.coeff (N - k) else 0 := by
    intro c k H
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    change c * (PowerSeries.X ^ k * H).coeff N = _
    rw [coeff_X_pow_mul_ite]
    split_ifs <;> simp
  have hLexp : (1 - C₂ (X ^ 4) * ZVar - C₂ (X ^ 6) * ZVar ^ 2 + C₂ (X ^ 10) * ZVar ^ 3) * G_F =
      G_F - C₂ (X ^ 4) * ZVar ^ 1 * G_F - C₂ (X ^ 6) * ZVar ^ 2 * G_F +
        C₂ (X ^ 10) * ZVar ^ 3 * G_F := by ring
  have hRexp : (1 + C₂ (X ^ 5) * ZVar + C₂ (X ^ 10) * ZVar ^ 2) * substQ (X ^ 2) G_F =
      substQ (X ^ 2) G_F + C₂ (X ^ 5) * ZVar ^ 1 * substQ (X ^ 2) G_F +
        C₂ (X ^ 10) * ZVar ^ 2 * substQ (X ^ 2) G_F := by ring
  rw [hLexp, hRexp, map_add, map_sub, map_sub, map_add, map_add] at hc
  simp only [hpowZ, coeff_substQ, coeff_G_F] at hc
  exact hc

private lemma A3_zero : A3 0 = 1 := coeff_A3_zero

private lemma A3_rec_one : (1 - X ^ 2) * A3 1 = (X ^ 4 + X ^ 5) * A3 0 := by
  have h := B3_rec 1
  simp only [Nat.le_refl, ↓reduceIte, Nat.reduceLeDiff, sub_zero, add_zero, pow_one, Nat.sub_self,
    pow_zero, one_mul] at h
  have ha0 : A3 0 = B3 0 := by simp [A3]
  have ha1 : A3 1 = B3 1 := by simp [A3]
  rw [ha0, ha1]
  calc (1 - X ^ 2) * B3 1 = B3 1 - X ^ 2 * B3 1 := by ring
    _ = (X ^ 2 * B3 1 + X ^ 5 * B3 0) + X ^ 4 * B3 0 - X ^ 2 * B3 1 := by rw [← h]; ring
    _ = (X ^ 4 + X ^ 5) * B3 0 := by ring

private lemma A3_rec_two : (1 - X ^ 4) * A3 2 = (X ^ 6 + X ^ 9) * A3 1 + (X ^ 8 + X ^ 12) * A3 0 := by
  have h := B3_rec 2
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.le_refl, add_zero, Nat.reduceSub, pow_one] at h
  have h2 := congrArg (X ^ 2 * ·) h
  have ha0 : A3 0 = B3 0 := by simp [A3]
  have ha1 : A3 1 = B3 1 := by simp [A3]
  have ha2 : A3 2 = X ^ 2 * B3 2 := by simp [A3]
  rw [ha0, ha1, ha2]
  have hp2 : ((X ^ 2 : QOmega⟦X⟧) ^ 2) = X ^ 4 := by ring
  rw [hp2] at h2
  calc (1 - X ^ 4) * (X ^ 2 * B3 2) = X ^ 2 * B3 2 - X ^ 2 * (X ^ 4 * B3 2) := by ring
    _ = X ^ 2 * (X ^ 4 * B3 2 + X ^ 5 * (X ^ 2 * B3 1) + X ^ 10 * B3 0 + X ^ 4 * B3 1 + X ^ 6 * B3 0) -
          X ^ 2 * (X ^ 4 * B3 2) := by
        have hb : B3 2 = X ^ 4 * B3 2 + X ^ 5 * (X ^ 2 * B3 1) + X ^ 10 * B3 0 +
            X ^ 4 * B3 1 + X ^ 6 * B3 0 := by
          calc B3 2 = (B3 2 - X ^ 4 * B3 1 - X ^ 6 * B3 0) + X ^ 4 * B3 1 + X ^ 6 * B3 0 := by ring
            _ = _ := by rw [h]; ring
        conv_lhs => lhs; rw [hb]
    _ = (X ^ 6 + X ^ 9) * B3 1 + (X ^ 8 + X ^ 12) * B3 0 := by ring

private theorem A3_rec (N : ℕ) (hN : 3 ≤ N) :
    (1 - X ^ (2 * N)) * A3 N =
      (X ^ (2 * N + 2) + X ^ (4 * N + 1)) * A3 (N - 1) +
        (X ^ (4 * N) + X ^ (6 * N)) * A3 (N - 2) -
        X ^ (6 * N - 2) * A3 (N - 3) := by
  have h := B3_rec N
  have h1 : 1 ≤ N := by omega
  have h2 : 2 ≤ N := by omega
  simp only [if_pos h1, if_pos h2, if_pos hN] at h
  have hmul := congrArg (X ^ (N * (N - 1)) * ·) h
  have he_0 : N * (N - 1) = (N - 1) * (N - 2) + 2 * (N - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ring
  have he_hp1 : N * (N - 1) + 4 = (N - 1) * (N - 2) + (2 * N + 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ring
  have he_2 : N * (N - 1) + 6 = (N - 2) * (N - 3) + 4 * N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega]
    ring
  have he_3 : N * (N - 1) + 10 = (N - 3) * (N - 3 - 1) + (6 * N - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    cases m with
    | zero => simp
    | succ r =>
      have he1 : r + 1 + 3 - 1 = r + 3 := by omega
      have he2 : r + 1 + 3 - 3 = r + 1 := by omega
      have he3 : 6 * (r + 1 + 3) - 2 = 22 + r * 6 := by omega
      rw [he1, he2, Nat.add_sub_cancel, he3]
      ring
  have he_hpr2 : N * (N - 1) + 5 + 2 * (N - 1) = (N - 1) * (N - 2) + (4 * N + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ring
  have hp1 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * (X ^ 4 * B3 (N - 1)) =
      X ^ (2 * N + 2) * A3 (N - 1) := by
    rw [A3, show N - 1 - 1 = N - 2 by omega, ← mul_assoc, ← pow_add, he_hp1, pow_add]; ring
  have hp2 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * (X ^ 6 * B3 (N - 2)) =
      X ^ (4 * N) * A3 (N - 2) := by
    rw [A3, show N - 2 - 1 = N - 3 by omega, ← mul_assoc, ← pow_add, he_2, pow_add]; ring
  have hp3 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * (X ^ 10 * B3 (N - 3)) =
      X ^ (6 * N - 2) * A3 (N - 3) := by
    rw [A3, ← mul_assoc, ← pow_add, he_3, pow_add]; ring
  have hpr1 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * ((X ^ 2) ^ N * B3 N) = X ^ (2 * N) * A3 N := by
    rw [A3, ← pow_mul]; ring
  have hpr2 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * (X ^ 5 * ((X ^ 2) ^ (N - 1) * B3 (N - 1))) =
      X ^ (4 * N + 1) * A3 (N - 1) := by
    rw [A3, show N - 1 - 1 = N - 2 by omega, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← pow_add, he_hpr2, pow_add]
    ring
  have hpr3 : (X ^ (N * (N - 1)) : QOmega⟦X⟧) * (X ^ 10 * ((X ^ 2) ^ (N - 2) * B3 (N - 2))) =
      X ^ (6 * N) * A3 (N - 2) := by
    have he_6N : N * (N - 1) + 10 + 2 * (N - 2) = (N - 2) * (N - 3) + 6 * N := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        show m + 3 - 3 = m by omega]
      ring
    rw [A3, show N - 2 - 1 = N - 3 by omega, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← pow_add, he_6N, pow_add]
    ring
  clear he_0
  rw [mul_add, mul_sub, mul_sub, mul_add, mul_add, hp1, hp2, hp3, hpr1, hpr2, hpr3] at hmul
  have hAN : A3 N = X ^ (N * (N - 1)) * B3 N := rfl
  have hsub : A3 N - X ^ (2 * N) * A3 N =
      (X ^ (2 * N + 2) + X ^ (4 * N + 1)) * A3 (N - 1) +
        (X ^ (4 * N) + X ^ (6 * N)) * A3 (N - 2) - X ^ (6 * N - 2) * A3 (N - 3) := by
    calc A3 N - X ^ (2 * N) * A3 N
        = (X ^ (N * (N - 1)) * B3 N - X ^ (2 * N + 2) * A3 (N - 1) -
            X ^ (4 * N) * A3 (N - 2) + X ^ (6 * N - 2) * A3 (N - 3)) +
            (X ^ (2 * N + 2) * A3 (N - 1) + X ^ (4 * N) * A3 (N - 2) -
              X ^ (6 * N - 2) * A3 (N - 3) - X ^ (2 * N) * A3 N) := by
          rw [← hAN]; ring
      _ = _ := by rw [hmul]; ring
  calc (1 - X ^ (2 * N)) * A3 N = A3 N - X ^ (2 * N) * A3 N := by ring
    _ = _ := hsub

end Block3_Recurrence

section Block4_Partitions

private def valid3 (s : Multiset ℕ) : Prop :=
  OMA.S_arxiv_1803_02515.hasSymmetricConditions s ∧ ∀ a ∈ s, 4 ≤ a

private def V3 (N n : ℕ) : Type :=
  {s : Multiset ℕ // valid3 s ∧ s.card = N ∧ s.sum = n}

private noncomputable instance V3_fintype (N n : ℕ) : Fintype (V3 N n) := by
  classical
  exact Fintype.ofEquiv {p : Nat.Partition n // OMA.S_arxiv_1803_02515.sumCond3 p ∧ p.parts.card = N}
    { toFun := fun ⟨p, hp, hN⟩ => ⟨p.parts, ⟨⟨hp.1, fun a ha => by
        have hpos := p.parts_pos ha
        have h1 : a ≠ 1 := fun h => by subst h; exact hp.2.1 ha
        have h2 : a ≠ 2 := fun h => by subst h; exact hp.2.2.1 ha
        have h3 : a ≠ 3 := fun h => by subst h; exact hp.2.2.2 ha
        omega⟩, hN, p.parts_sum⟩⟩
      invFun := fun ⟨s, hs, hN, hsum⟩ =>
        ⟨⟨s, fun {i} hi => by have := hs.2 i hi; omega, hsum⟩,
          ⟨hs.1, fun h => by have := hs.2 1 h; omega,
                 fun h => by have := hs.2 2 h; omega,
                 fun h => by have := hs.2 3 h; omega⟩, hN⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private noncomputable def S3_coeff (N : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => (Fintype.card (V3 N n) : QOmega)

private lemma coeff_S3_coeff (N n : ℕ) :
    (S3_coeff N).coeff n = (Fintype.card (V3 N n) : QOmega) := by
  simp [S3_coeff]

private lemma S3_coeff_zero : S3_coeff 0 = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_S3_coeff, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have hcard : Fintype.card (V3 0 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, ⟨⟨⟨fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h⟩, fun _ h => by simp at h⟩, rfl, rfl⟩⟩, ?_⟩
      rintro ⟨s, _, hcard0, _⟩
      exact Subtype.ext (Multiset.card_eq_zero.mp hcard0)
    simp [hcard]
  | succ m =>
    have hcard : Fintype.card (V3 0 (m + 1)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨s, _, hcard0, hsum⟩ => ?_⟩
      rw [Multiset.card_eq_zero.mp hcard0] at hsum
      simp at hsum
    simp [hcard]

private lemma coeff_X_pow_mul_QOmega (k n : ℕ) (f : QOmega⟦X⟧) :
    (X ^ k * f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  rw [coeff_X_pow_mul_ite]

private lemma valid3_of_le {s t : Multiset ℕ} (hs : valid3 s) (hts : t ≤ s) : valid3 t := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun a ha => hs.2 a (Multiset.mem_of_le hts ha)⟩
  · intro a ha h1
    exact hs.1.1 a (Multiset.mem_of_le hts ha) (Multiset.mem_of_le hts h1)
  · intro a ha hodd
    exact (Multiset.count_le_of_le a hts).trans (hs.1.2.1 a (Multiset.mem_of_le hts ha) hodd)
  · intro a ha heven
    exact (Multiset.count_le_of_le a hts).trans (hs.1.2.2.1 a (Multiset.mem_of_le hts ha) heven)
  · intro a ha heven hcnt b hb
    exact hs.1.2.2.2 a (Multiset.mem_of_le hts ha) heven
      (hcnt.trans (Multiset.count_le_of_le a hts)) b (Multiset.mem_of_le hts hb)

private lemma sum_ge_mul_card {s : Multiset ℕ} {c : ℕ} (h : ∀ a ∈ s, c ≤ a) :
    c * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have hx := h x (Multiset.mem_cons_self x t)
    have ht := ih fun a ha => h a (Multiset.mem_cons_of_mem ha)
    nlinarith

private lemma map_add_sub_cancel (s : Multiset ℕ) (k : ℕ) :
    (s.map (· + k)).map (· - k) = s := by
  rw [Multiset.map_map]
  simp

private lemma map_sub_add_cancel {s : Multiset ℕ} {k : ℕ} (h : ∀ a ∈ s, k ≤ a) :
    (s.map (· - k)).map (· + k) = s := by
  rw [Multiset.map_map]
  have h1 : Multiset.map ((· + k) ∘ (· - k)) s = Multiset.map id s :=
    Multiset.map_congr rfl fun a ha => by have := h a ha; dsimp; omega
  rwa [Multiset.map_id] at h1

private lemma count_map_add (s : Multiset ℕ) (k a : ℕ) :
    (s.map (· + k)).count (a + k) = s.count a :=
  Multiset.count_map_eq_count' (· + k) s (fun _ _ h => by dsimp at h; omega) a

private lemma sum_map_add_const (s : Multiset ℕ) (k : ℕ) :
    (s.map (· + k)).sum = s.sum + k * s.card := by
  have h := Multiset.sum_map_add (m := s) (f := fun x => x) (g := fun _ => k)
  rw [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm] at h
  exact h

private lemma sum_map_sub_const {s : Multiset ℕ} {k : ℕ} (h : ∀ a ∈ s, k ≤ a) :
    (s.map (· - k)).sum = s.sum - k * s.card := by
  have hs := sum_map_add_const (s.map (· - k)) k
  rw [map_sub_add_cancel h, Multiset.card_map] at hs
  omega

private lemma even_add_of_even {a k : ℕ} (hk : Even k) : Even (a + k) ↔ Even a := by
  rcases hk with ⟨m, hm⟩
  rw [hm]
  simp only [Nat.even_iff]
  omega

private lemma odd_add_of_even {a k : ℕ} (hk : Even k) : Odd (a + k) ↔ Odd a := by
  rcases hk with ⟨m, hm⟩
  rw [hm]
  simp only [Nat.odd_iff]
  omega

private lemma valid3_map_add {s : Multiset ℕ} {k : ℕ} (hk : Even k) (hs : valid3 s) :
    valid3 (s.map (· + k)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx h1
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Multiset.mem_map.mp h1 with ⟨b, hb, hbeq⟩
    have hba : b = a + 1 := by omega
    rw [hba] at hb
    exact hs.1.1 a ha hb
  · intro x hx hodd
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rw [count_map_add]
    exact hs.1.2.1 a ha ((odd_add_of_even hk).mp hodd)
  · intro x hx heven
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rw [count_map_add]
    exact hs.1.2.2.1 a ha ((even_add_of_even hk).mp heven)
  · intro x hx heven hcnt y hy
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [count_map_add] at hcnt
    have h := hs.1.2.2.2 a ha ((even_add_of_even hk).mp heven) hcnt b hb
    omega
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have := hs.2 a ha
    omega

private lemma valid3_map_sub {s : Multiset ℕ} {k : ℕ} (hk : Even k)
    (hs : valid3 s) (hle : ∀ a ∈ s, 4 + k ≤ a) : valid3 (s.map (· - k)) := by
  let t := s.map (· - k)
  have hle' : ∀ a ∈ s, k ≤ a := fun a ha => by have := hle a ha; omega
  have hmap : t.map (· + k) = s := map_sub_add_cancel hle'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha h1
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    have h1' : a + 1 + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) h1
    rw [show a + 1 + k = (a + k) + 1 by omega] at h1'
    exact hs.1.1 (a + k) ha' h1'
  · intro a ha hodd
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    rw [← count_map_add t k a, hmap]
    exact hs.1.2.1 (a + k) ha' ((odd_add_of_even hk).mpr hodd)
  · intro a ha heven
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    rw [← count_map_add t k a, hmap]
    exact hs.1.2.2.1 (a + k) ha' ((even_add_of_even hk).mpr heven)
  · intro a ha heven hcnt b hb
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    have hb' : b + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) hb
    rw [← count_map_add t k a, hmap] at hcnt
    have h := hs.1.2.2.2 (a + k) ha' ((even_add_of_even hk).mpr heven) hcnt (b + k) hb'
    omega
  · intro a ha
    rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
    have := hle x hx
    omega

private lemma valid3_four_count_le_two {s : Multiset ℕ} (hs : valid3 s) : s.count 4 ≤ 2 := by
  by_cases h4 : 4 ∈ s
  · exact hs.1.2.2.1 4 h4 (by decide)
  · rw [Multiset.count_eq_zero.mpr h4]; omega

private def V3_A (N n : ℕ) := {v : V3 N n // 4 ∉ v.1 ∧ 5 ∉ v.1}
private def V3_B (N n : ℕ) := {v : V3 N n // v.1.count 4 = 1}
private def V3_C (N n : ℕ) := {v : V3 N n // v.1.count 4 = 2}
private def V3_D (N n : ℕ) := {v : V3 N n // 5 ∈ v.1}

private noncomputable instance V3_A_fintype (N n : ℕ) : Fintype (V3_A N n) := by
  unfold V3_A; infer_instance
private noncomputable instance V3_B_fintype (N n : ℕ) : Fintype (V3_B N n) := by
  unfold V3_B; infer_instance
private noncomputable instance V3_C_fintype (N n : ℕ) : Fintype (V3_C N n) := by
  unfold V3_C; infer_instance
private noncomputable instance V3_D_fintype (N n : ℕ) : Fintype (V3_D N n) := by
  unfold V3_D; infer_instance

private lemma card_V3_split (N n : ℕ) :
    Fintype.card (V3 N n) =
      Fintype.card (V3_A N n) + Fintype.card (V3_B N n) +
        Fintype.card (V3_C N n) + Fintype.card (V3_D N n) := by
  classical
  have e : V3 N n ≃ (V3_A N n ⊕ V3_B N n) ⊕ (V3_C N n ⊕ V3_D N n) :=
    { toFun := fun v =>
        if h5 : 5 ∈ v.1 then Sum.inr (Sum.inr ⟨v, h5⟩)
        else if hc2 : v.1.count 4 = 2 then Sum.inr (Sum.inl ⟨v, hc2⟩)
        else if hc1 : v.1.count 4 = 1 then Sum.inl (Sum.inr ⟨v, hc1⟩)
        else Sum.inl (Sum.inl ⟨v, ⟨fun h4 => by
          have hc0 : v.1.count 4 = 0 := by
            have := valid3_four_count_le_two v.2.1
            have := Multiset.count_pos.mpr h4
            omega
          exact absurd h4 (Multiset.count_eq_zero.mp hc0), h5⟩⟩)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl a) => a.1
        | Sum.inl (Sum.inr b) => b.1
        | Sum.inr (Sum.inl c) => c.1
        | Sum.inr (Sum.inr d) => d.1
      left_inv := fun v => by
        by_cases h5 : 5 ∈ v.1
        · simp [h5]
        · by_cases hc2 : v.1.count 4 = 2
          · simp [h5, hc2]
          · by_cases hc1 : v.1.count 4 = 1
            · simp [h5, hc1]
            · simp [h5, hc2, hc1]
      right_inv := fun x => by
        rcases x with (⟨v, ha⟩ | ⟨v, hb⟩) | (⟨v, hc⟩ | ⟨v, hd⟩)
        · have hc0 : v.1.count 4 = 0 := Multiset.count_eq_zero.mpr ha.1
          simp [ha.2, hc0]
        · have h5 : 5 ∉ v.1 := fun h5 => v.2.1.1.1 4 (Multiset.count_pos.mp (by omega)) h5
          simp [h5, hb]
        · have h5 : 5 ∉ v.1 := fun h5 => v.2.1.1.1 4 (Multiset.count_pos.mp (by omega)) h5
          simp [h5, hc]
        · simp [hd] }
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum] at h
  omega

private lemma card_V3_A (N n : ℕ) :
    Fintype.card (V3_A N n) = if 2 * N ≤ n then Fintype.card (V3 N (n - 2 * N)) else 0 := by
  split_ifs with hle
  · refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨s, hs, hN, hsum⟩, ha⟩ =>
          ⟨s.map (· - 2),
            ⟨valid3_map_sub (by decide : Even 2) hs fun a hm => by
                have := hs.2 a hm; have h4 := ha.1; have h5 := ha.2
                by_contra! hlt; have : a = 4 ∨ a = 5 := by omega
                rcases this with rfl | rfl <;> contradiction,
              by simp [hN],
              by rw [sum_map_sub_const fun a hm => by have := hs.2 a hm; omega, hsum, hN]⟩⟩
        invFun := fun ⟨t, ht, hN, hsum⟩ =>
          ⟨⟨t.map (· + 2),
            ⟨valid3_map_add (by decide : Even 2) ht, by simp [hN],
              by rw [sum_map_add_const, hsum, hN]; omega⟩⟩,
            ⟨fun h4 => by
                rcases Multiset.mem_map.mp h4 with ⟨a, ha, heq⟩
                have := ht.2 a ha; omega,
              fun h5 => by
                rcases Multiset.mem_map.mp h5 with ⟨a, ha, heq⟩
                have := ht.2 a ha; omega⟩⟩
        left_inv := fun ⟨⟨s, hs, _, _⟩, _⟩ => by
          refine Subtype.ext (Subtype.ext ?_)
          exact map_sub_add_cancel fun a ha => by have := hs.2 a ha; omega
        right_inv := fun ⟨t, _, _, _⟩ => by
          refine Subtype.ext ?_
          exact map_add_sub_cancel t 2 }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨s, hs, hN, hsum⟩, ha⟩ => hle ?_⟩
    have h6 : ∀ a ∈ s, 6 ≤ a := fun a hm => by
      have := hs.2 a hm
      have ha4 : a ≠ 4 := fun h => by subst h; exact ha.1 hm
      have ha5 : a ≠ 5 := fun h => by subst h; exact ha.2 hm
      omega
    have hsum_ge := sum_ge_mul_card h6
    rw [hN, hsum] at hsum_ge
    omega

private lemma card_V3_C (N n : ℕ) :
    Fintype.card (V3_C N n) =
      if 2 ≤ N ∧ 4 * N ≤ n then Fintype.card (V3 (N - 2) (n - 4 * N)) else 0 := by
  split_ifs with hc
  · rcases hc with ⟨hN2, hn4⟩
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨s, hs, hN, hsum⟩, hcnt⟩ =>
          let u := (s.erase 4).erase 4
          have hcnt' : s.count 4 = 2 := hcnt
          have h4a : 4 ∈ s := Multiset.count_pos.mp (by omega)
          have h4b : 4 ∈ s.erase 4 := Multiset.count_pos.mp (by rw [Multiset.count_erase_self, hcnt']; omega)
          have hu_le : u ≤ s := (Multiset.erase_le 4 _).trans (Multiset.erase_le 4 s)
          have hu_ge8 : ∀ a ∈ u, 8 ≤ a := fun a ha => by
            have has : a ∈ s := Multiset.mem_of_le hu_le ha
            have ha4 := hs.2 a has
            have hneq4 : a ≠ 4 := fun h => by
              subst h
              have hc0 : u.count 4 = 0 := by
                simp only [u, Multiset.count_erase_self, hcnt']
              exact absurd ha (Multiset.count_eq_zero.mp hc0)
            have hneq5 : a ≠ 5 := fun h => by subst h; exact hs.1.1 4 h4a has
            have h4c := hs.1.2.2.2 4 h4a (by decide) (by omega) a has
            omega
          ⟨u.map (· - 4),
            ⟨valid3_map_sub (by decide : Even 4) (valid3_of_le hs hu_le) hu_ge8,
              by
                rw [Multiset.card_map, Multiset.card_erase_of_mem h4b, Multiset.card_erase_of_mem h4a,
                  Nat.pred_eq_sub_one, Nat.pred_eq_sub_one, hN]
                omega,
              by
                have hu_sum : 8 + u.sum = s.sum := by
                  have hb := Multiset.sum_erase h4b
                  have ha := Multiset.sum_erase h4a
                  dsimp [u]; omega
                have huc : u.card = N - 2 := by
                  rw [Multiset.card_erase_of_mem h4b, Multiset.card_erase_of_mem h4a,
                    Nat.pred_eq_sub_one, Nat.pred_eq_sub_one, hN]
                  omega
                rw [sum_map_sub_const fun a hm => by have := hu_ge8 a hm; omega, huc]
                omega⟩⟩
        invFun := fun ⟨t, ht, hN, hsum⟩ =>
          ⟨⟨4 ::ₘ 4 ::ₘ t.map (· + 4),
            ⟨by
              have htm := valid3_map_add (by decide : Even 4) ht
              have hge8 : ∀ x ∈ t.map (· + 4), 8 ≤ x := fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
                have := ht.2 a ha; omega
              have h4n : 4 ∉ t.map (· + 4) := fun h => by have := hge8 4 h; omega
              refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
              · intro a ha h1
                simp only [Multiset.mem_cons] at ha h1
                rcases ha with rfl | rfl | hat <;> rcases h1 with h1e | h1e | h1t
                · omega
                · omega
                · have := hge8 5 h1t; omega
                · omega
                · omega
                · have := hge8 5 h1t; omega
                · have := hge8 a hat; omega
                · have := hge8 a hat; omega
                · exact htm.1.1 a hat h1t
              · intro a ha hodd
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | rfl | hat
                · exact absurd hodd (by decide)
                · exact absurd hodd (by decide)
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge8 4 hat; omega
                  simpa [Multiset.count_cons_of_ne hne4] using htm.1.2.1 a hat hodd
              · intro a ha heven
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | rfl | hat
                · simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]
                · simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge8 4 hat; omega
                  simpa [Multiset.count_cons_of_ne hne4] using htm.1.2.2.1 a hat heven
              · intro a ha heven hcnt b hb
                simp only [Multiset.mem_cons] at ha hb
                rcases ha with rfl | rfl | hat <;> rcases hb with rfl | rfl | hbt
                · omega
                · omega
                · have := hge8 b hbt; omega
                · omega
                · omega
                · have := hge8 b hbt; omega
                · have := hge8 a hat; omega
                · have := hge8 a hat; omega
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge8 4 hat; omega
                  simp only [Multiset.count_cons_of_ne hne4] at hcnt
                  exact htm.1.2.2.2 a hat heven hcnt b hbt
              · intro a ha
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | rfl | hat
                · omega
                · omega
                · have := hge8 a hat; omega,
              by simp only [Multiset.card_cons, Multiset.card_map, hN]; omega,
              by
                simp only [Multiset.sum_cons, sum_map_add_const, hN, hsum]
                omega⟩⟩,
            by
              have h4n : 4 ∉ t.map (· + 4) := fun h => by
                rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩
                have := ht.2 a ha; omega
              simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]⟩
        left_inv := fun ⟨⟨s, hs, _, _⟩, hcnt⟩ => by
          refine Subtype.ext (Subtype.ext ?_)
          dsimp
          have hcnt' : s.count 4 = 2 := hcnt
          have h4a : 4 ∈ s := Multiset.count_pos.mp (by omega)
          have h4b : 4 ∈ s.erase 4 := Multiset.count_pos.mp (by rw [Multiset.count_erase_self, hcnt']; omega)
          have hu_le : (s.erase 4).erase 4 ≤ s := (Multiset.erase_le 4 _).trans (Multiset.erase_le 4 s)
          have hu_ge4 : ∀ a ∈ (s.erase 4).erase 4, 4 ≤ a := fun a ha => hs.2 a (Multiset.mem_of_le hu_le ha)
          rw [map_sub_add_cancel hu_ge4, Multiset.cons_erase h4b, Multiset.cons_erase h4a]
        right_inv := fun ⟨t, _, _, _⟩ => by
          refine Subtype.ext ?_
          simp only [Multiset.erase_cons_head, map_add_sub_cancel] }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨s, hs, hN, hsum⟩, hcnt⟩ => hc ?_⟩
    have hcnt' : s.count 4 = 2 := hcnt
    have h4a : 4 ∈ s := Multiset.count_pos.mp (by omega)
    have h4b : 4 ∈ s.erase 4 := Multiset.count_pos.mp (by rw [Multiset.count_erase_self, hcnt']; omega)
    have hc2 : 2 ≤ s.card := by
      have hc1 : 1 ≤ (s.erase 4).card :=
        Nat.succ_le_of_lt (Multiset.card_pos.mpr fun he => by rw [he] at h4b; simp at h4b)
      rw [Multiset.card_erase_of_mem h4a, Nat.pred_eq_sub_one] at hc1
      omega
    have hu_le : (s.erase 4).erase 4 ≤ s := (Multiset.erase_le 4 _).trans (Multiset.erase_le 4 s)
    have hu_ge8 : ∀ a ∈ (s.erase 4).erase 4, 8 ≤ a := fun a ha => by
      have has : a ∈ s := Multiset.mem_of_le hu_le ha
      have ha4 := hs.2 a has
      have hneq4 : a ≠ 4 := fun h => by
        subst h
        have hc0 : ((s.erase 4).erase 4).count 4 = 0 := by
          simp only [Multiset.count_erase_self, hcnt']
        exact absurd ha (Multiset.count_eq_zero.mp hc0)
      have hneq5 : a ≠ 5 := fun h => by subst h; exact hs.1.1 4 h4a has
      have h4c := hs.1.2.2.2 4 h4a (by decide) (by omega) a has
      omega
    have hus := sum_ge_mul_card hu_ge8
    have huc : ((s.erase 4).erase 4).card = s.card - 2 := by
      rw [Multiset.card_erase_of_mem h4b, Multiset.card_erase_of_mem h4a,
        Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]
      omega
    have husum : 8 + ((s.erase 4).erase 4).sum = s.sum := by
      have hb := Multiset.sum_erase h4b
      have ha := Multiset.sum_erase h4a
      omega
    rw [huc] at hus
    omega

private lemma card_V3_B_ne2 (N n : ℕ) (hN : 1 ≤ N) :
    Fintype.card (V3_B N n) =
      if 2 * N + 2 ≤ n then Fintype.card {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 ≠ 2} else 0 := by
  split_ifs with hn
  · refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨s, hs, hNs, hsum⟩, hcnt⟩ =>
          let u := s.erase 4
          have hcnt' : s.count 4 = 1 := hcnt
          have h4 : 4 ∈ s := Multiset.count_pos.mp (by omega)
          have hu_le : u ≤ s := Multiset.erase_le 4 s
          have hu_ge6 : ∀ a ∈ u, 6 ≤ a := fun a ha => by
            have has := Multiset.mem_of_le hu_le ha
            have ha4 := hs.2 a has
            have hneq4 : a ≠ 4 := fun h => by
              subst h
              have hc0 : u.count 4 = 0 := by simp [u, Multiset.count_erase_self, hcnt']
              exact absurd ha (Multiset.count_eq_zero.mp hc0)
            have hneq5 : a ≠ 5 := fun h => by subst h; exact hs.1.1 4 h4 has
            omega
          ⟨⟨u.map (· - 2),
            ⟨valid3_map_sub (by decide : Even 2) (valid3_of_le hs hu_le) hu_ge6,
              by simp [u, Multiset.card_erase_of_mem h4, hNs],
              by
                have hu_sum : 4 + u.sum = s.sum := Multiset.sum_erase h4
                have huc : u.card = N - 1 := by simp [u, Multiset.card_erase_of_mem h4, hNs]
                rw [sum_map_sub_const fun a hm => by have := hu_ge6 a hm; omega, huc]
                omega⟩⟩,
            by
              have hc6 : u.count 6 ≤ 1 := by
                by_contra! hc6
                have hc6' : 2 ≤ u.count 6 := hc6
                have h6 : 6 ∈ u := Multiset.count_pos.mp (by omega)
                have h6s := Multiset.mem_of_le hu_le h6
                have hc6s : 2 ≤ s.count 6 := hc6'.trans (Multiset.count_le_of_le 6 hu_le)
                exact (hs.1.2.2.2 6 h6s (by decide) hc6s 4 h4).1 rfl
              have hmap : (u.map (· - 2)).map (· + 2) = u :=
                map_sub_add_cancel fun a ha => by have := hu_ge6 a ha; omega
              have hc4 : (u.map (· - 2)).count 4 = u.count 6 := by
                rw [← count_map_add (u.map (· - 2)) 2 4, hmap]
              dsimp
              omega⟩
        invFun := fun ⟨⟨t, ht, hNt, hsum⟩, hcnt⟩ =>
          ⟨⟨4 ::ₘ t.map (· + 2),
            ⟨by
              have hcnt' : t.count 4 ≠ 2 := hcnt
              have htm := valid3_map_add (by decide : Even 2) ht
              have hge6 : ∀ x ∈ t.map (· + 2), 6 ≤ x := fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
                have := ht.2 a ha; omega
              have h4n : 4 ∉ t.map (· + 2) := fun h => by have := hge6 4 h; omega
              have hc6 : (t.map (· + 2)).count 6 ≤ 1 := by
                rw [show (6 : ℕ) = 4 + 2 by decide, count_map_add]
                have := valid3_four_count_le_two ht
                omega
              refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
              · intro a ha h1
                simp only [Multiset.mem_cons] at ha h1
                rcases ha with rfl | hat <;> rcases h1 with h1e | h1t
                · omega
                · have := hge6 5 h1t; omega
                · have := hge6 a hat; omega
                · exact htm.1.1 a hat h1t
              · intro a ha hodd
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | hat
                · exact absurd hodd (by decide)
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge6 4 hat; omega
                  simpa [Multiset.count_cons_of_ne hne4] using htm.1.2.1 a hat hodd
              · intro a ha heven
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | hat
                · simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge6 4 hat; omega
                  simpa [Multiset.count_cons_of_ne hne4] using htm.1.2.2.1 a hat heven
              · intro a ha heven hcnt2 b hb
                simp only [Multiset.mem_cons] at ha hb
                rcases ha with rfl | hat
                · have : (4 ::ₘ t.map (· + 2)).count 4 = 1 := by
                    simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]
                  omega
                · have hne4 : a ≠ 4 := fun h => by subst h; have := hge6 4 hat; omega
                  rw [Multiset.count_cons_of_ne hne4] at hcnt2
                  rcases hb with rfl | hbt
                  · have ha6 : a ≠ 6 := fun h => by subst h; omega
                    have := hge6 a hat
                    rcases heven with ⟨r, hr⟩
                    omega
                  · exact htm.1.2.2.2 a hat heven hcnt2 b hbt
              · intro a ha
                simp only [Multiset.mem_cons] at ha
                rcases ha with rfl | hat
                · omega
                · have := hge6 a hat; omega,
              by simp [hNt]; omega,
              by simp [Multiset.sum_cons, hsum, hNt]; omega⟩⟩,
            by
              have h4n : 4 ∉ t.map (· + 2) := fun h => by
                rcases Multiset.mem_map.mp h with ⟨a, ha, heq⟩
                have := ht.2 a ha; omega
              simp [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h4n]⟩
        left_inv := fun ⟨⟨s, hs, _, _⟩, hcnt⟩ => by
          refine Subtype.ext (Subtype.ext ?_)
          dsimp
          have hcnt' : s.count 4 = 1 := hcnt
          have h4 : 4 ∈ s := Multiset.count_pos.mp (by omega)
          have hu_ge2 : ∀ a ∈ s.erase 4, 2 ≤ a := fun a ha => by
            have := hs.2 a (Multiset.mem_of_le (Multiset.erase_le 4 s) ha); omega
          rw [map_sub_add_cancel hu_ge2, Multiset.cons_erase h4]
        right_inv := fun ⟨⟨t, _, _, _⟩, _⟩ => by
          refine Subtype.ext (Subtype.ext ?_)
          simp only [Multiset.erase_cons_head, map_add_sub_cancel] }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨s, hs, hNs, hsum⟩, hcnt⟩ => hn ?_⟩
    have hcnt' : s.count 4 = 1 := hcnt
    have h4 : 4 ∈ s := Multiset.count_pos.mp (by omega)
    have hu_le : s.erase 4 ≤ s := Multiset.erase_le 4 s
    have hu_ge6 : ∀ a ∈ s.erase 4, 6 ≤ a := fun a ha => by
      have has := Multiset.mem_of_le hu_le ha
      have ha4 := hs.2 a has
      have hneq4 : a ≠ 4 := fun h => by
        subst h
        have hc0 : (s.erase 4).count 4 = 0 := by simp [Multiset.count_erase_self, hcnt']
        exact absurd ha (Multiset.count_eq_zero.mp hc0)
      have hneq5 : a ≠ 5 := fun h => by subst h; exact hs.1.1 4 h4 has
      omega
    have hus := sum_ge_mul_card hu_ge6
    have huc : (s.erase 4).card = N - 1 := by simp [Multiset.card_erase_of_mem h4, hNs]
    have husum : 4 + (s.erase 4).sum = s.sum := Multiset.sum_erase h4
    rw [huc] at hus
    omega

private lemma card_V3_B_add (N n : ℕ) (hN : 1 ≤ N) :
    Fintype.card (V3_B N n) +
        (if 3 ≤ N ∧ 6 * N - 2 ≤ n then Fintype.card (V3 (N - 3) (n - (6 * N - 2))) else 0) =
      if 2 * N + 2 ≤ n then Fintype.card (V3 (N - 1) (n - (2 * N + 2))) else 0 := by
  rw [card_V3_B_ne2 N n hN]
  split_ifs with hn1 hn2 hn2
  · let e : V3 (N - 1) (n - (2 * N + 2)) ≃
        {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 = 2} ⊕
          {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 ≠ 2} :=
      { toFun := fun t => if h : t.1.count 4 = 2 then Sum.inl ⟨t, h⟩ else Sum.inr ⟨t, h⟩
        invFun := fun x => match x with | Sum.inl t => t.1 | Sum.inr t => t.1
        left_inv := fun t => by by_cases h : t.1.count 4 = 2 <;> simp [h]
        right_inv := fun x => by rcases x with ⟨t, h⟩ | ⟨t, h⟩ <;> simp [h] }
    have hsplit := Fintype.card_congr e
    rw [Fintype.card_sum] at hsplit
    have hC := card_V3_C (N - 1) (n - (2 * N + 2))
    have hcond : (2 ≤ N - 1 ∧ 4 * (N - 1) ≤ n - (2 * N + 2)) ↔ (3 ≤ N ∧ 6 * N - 2 ≤ n) := by omega
    rw [if_pos (hcond.mpr hn2)] at hC
    have hsub1 : N - 1 - 2 = N - 3 := by omega
    have hsub2 : n - (2 * N + 2) - 4 * (N - 1) = n - (6 * N - 2) := by omega
    change Fintype.card (V3 (N - 1) (n - (2 * N + 2))) =
      Fintype.card (V3_C (N - 1) (n - (2 * N + 2))) +
        Fintype.card {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 ≠ 2} at hsplit
    rw [hC, hsub1, hsub2] at hsplit
    omega
  · let e : V3 (N - 1) (n - (2 * N + 2)) ≃
        {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 = 2} ⊕
          {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 ≠ 2} :=
      { toFun := fun t => if h : t.1.count 4 = 2 then Sum.inl ⟨t, h⟩ else Sum.inr ⟨t, h⟩
        invFun := fun x => match x with | Sum.inl t => t.1 | Sum.inr t => t.1
        left_inv := fun t => by by_cases h : t.1.count 4 = 2 <;> simp [h]
        right_inv := fun x => by rcases x with ⟨t, h⟩ | ⟨t, h⟩ <;> simp [h] }
    have hsplit := Fintype.card_congr e
    rw [Fintype.card_sum] at hsplit
    have hC := card_V3_C (N - 1) (n - (2 * N + 2))
    have hcond : ¬(2 ≤ N - 1 ∧ 4 * (N - 1) ≤ n - (2 * N + 2)) := by omega
    rw [if_neg hcond] at hC
    change Fintype.card (V3 (N - 1) (n - (2 * N + 2))) =
      Fintype.card (V3_C (N - 1) (n - (2 * N + 2))) +
        Fintype.card {t : V3 (N - 1) (n - (2 * N + 2)) // t.1.count 4 ≠ 2} at hsplit
    rw [hC] at hsplit
    omega
  · exfalso; omega
  · simp

private def pairsMultiset : ℕ → Multiset ℕ
  | 0 => 0
  | k + 1 => pairsMultiset k + ((4 * k + 4) ::ₘ (4 * k + 4) ::ₘ 0)

private def oddsMultiset : ℕ → Multiset ℕ
  | 0 => 0
  | m + 1 => oddsMultiset m + ((2 * m + 5) ::ₘ 0)

private lemma pairsMultiset_card (k : ℕ) : (pairsMultiset k).card = 2 * k := by
  induction k with
  | zero => simp [pairsMultiset]
  | succ k ih => simp [pairsMultiset, ih]; omega

private lemma pairsMultiset_sum (k : ℕ) : (pairsMultiset k).sum = 4 * k * (k + 1) := by
  induction k with
  | zero => simp [pairsMultiset]
  | succ k ih =>
    simp only [pairsMultiset, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, ih]
    ring

private lemma pairsMultiset_count (k a : ℕ) :
    (pairsMultiset k).count a = if ∃ i < k, a = 4 * i + 4 then 2 else 0 := by
  induction k with
  | zero => simp [pairsMultiset]
  | succ k ih =>
    simp only [pairsMultiset, Multiset.count_add, Multiset.count_cons, Multiset.count_zero, ih]
    by_cases h : a = 4 * k + 4
    · simp [h]
    · have hex : (∃ i < k + 1, a = 4 * i + 4) ↔ (∃ i < k, a = 4 * i + 4) := by
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact ⟨i, hi', rfl⟩
          · exact absurd rfl h
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      simp only [h, ↓reduceIte, add_zero]
      by_cases h1 : ∃ i < k, a = 4 * i + 4
      · have h2 : ∃ i < k + 1, a = 4 * i + 4 := hex.mpr h1
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ ∃ i < k + 1, a = 4 * i + 4 := fun hx => h1 (hex.mp hx)
        rw [if_neg h1, if_neg h2]

private lemma pairsMultiset_mem_iff {k a : ℕ} :
    a ∈ pairsMultiset k ↔ ∃ i < k, a = 4 * i + 4 := by
  rw [← Multiset.count_pos, pairsMultiset_count]
  split_ifs <;> simp [*]

private lemma oddsMultiset_card (m : ℕ) : (oddsMultiset m).card = m := by
  induction m with
  | zero => simp [oddsMultiset]
  | succ m ih => simp [oddsMultiset, ih]

private lemma oddsMultiset_sum (m : ℕ) : (oddsMultiset m).sum = m * (m + 4) := by
  induction m with
  | zero => simp [oddsMultiset]
  | succ m ih =>
    simp only [oddsMultiset, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, ih]
    ring

private lemma oddsMultiset_count (m a : ℕ) :
    (oddsMultiset m).count a = if ∃ j < m, a = 2 * j + 5 then 1 else 0 := by
  induction m with
  | zero => simp [oddsMultiset]
  | succ m ih =>
    simp only [oddsMultiset, Multiset.count_add, Multiset.count_cons, Multiset.count_zero, ih]
    by_cases h : a = 2 * m + 5
    · simp [h]
    · have hex : (∃ j < m + 1, a = 2 * j + 5) ↔ (∃ j < m, a = 2 * j + 5) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact ⟨j, hj', rfl⟩
          · exact absurd rfl h
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      simp only [h, ↓reduceIte, add_zero]
      by_cases h1 : ∃ j < m, a = 2 * j + 5
      · have h2 : ∃ j < m + 1, a = 2 * j + 5 := hex.mpr h1
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ ∃ j < m + 1, a = 2 * j + 5 := fun hx => h1 (hex.mp hx)
        rw [if_neg h1, if_neg h2]

private lemma oddsMultiset_mem_iff {m a : ℕ} :
    a ∈ oddsMultiset m ↔ ∃ j < m, a = 2 * j + 5 := by
  rw [← Multiset.count_pos, oddsMultiset_count]
  split_ifs <;> simp [*]

private def mRunAux (s : Multiset ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if start ∈ s then 1 + mRunAux s (start + 2) fuel else 0

private def mRun (s : Multiset ℕ) : ℕ := mRunAux s 5 (s.card + 1)

private lemma mRunAux_spec (s : Multiset ℕ) : ∀ fuel start : ℕ,
    (s.filter fun a => start ≤ a ∧ (a - start) % 2 = 0).card < fuel →
      (∀ j < mRunAux s start fuel, start + 2 * j ∈ s) ∧
        start + 2 * mRunAux s start fuel ∉ s
  | 0, _, h => by omega
  | fuel + 1, start, h => by
    dsimp [mRunAux]
    by_cases hmem : start ∈ s
    · rw [if_pos hmem]
      have hsub : (s.filter fun a => start + 2 ≤ a ∧ (a - (start + 2)) % 2 = 0) ≤
          (s.filter fun a => start ≤ a ∧ (a - start) % 2 = 0).erase start := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a = start
        · subst ha
          have hz : (s.filter fun x => a + 2 ≤ x ∧ (x - (a + 2)) % 2 = 0).count a = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_filter]; rintro ⟨_, h1, _⟩; omega
          rw [hz]; omega
        · rw [Multiset.count_erase_of_ne ha, Multiset.count_filter, Multiset.count_filter]
          split_ifs with h2 h1 h1
          · exact le_rfl
          · exfalso; apply h1; refine ⟨by omega, ?_⟩
            have hmod := h2.2
            have heq : a - start = (a - (start + 2)) + 2 := by omega
            rw [heq]; omega
          · omega
          · exact le_rfl
      have hcard_lt : (s.filter fun a => start + 2 ≤ a ∧ (a - (start + 2)) % 2 = 0).card < fuel := by
        have hmemf : start ∈ s.filter fun a => start ≤ a ∧ (a - start) % 2 = 0 :=
          Multiset.mem_filter.mpr ⟨hmem, le_rfl, by simp⟩
        have h1 := Multiset.card_le_card hsub
        have h2 := Multiset.card_erase_lt_of_mem hmemf
        omega
      rcases mRunAux_spec s fuel (start + 2) hcard_lt with ⟨ih1, ih2⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simpa using hmem
        | succ j' =>
          have : start + 2 * (j' + 1) = (start + 2) + 2 * j' := by ring
          rw [this]
          exact ih1 j' (by omega)
      · have : start + 2 * (1 + mRunAux s (start + 2) fuel) =
            (start + 2) + 2 * mRunAux s (start + 2) fuel := by ring
        rw [this]
        exact ih2
    · rw [if_neg hmem]
      exact ⟨fun _ hj => by omega, by simpa using hmem⟩

private lemma mRun_spec (s : Multiset ℕ) :
    (∀ j < mRun s, 2 * j + 5 ∈ s) ∧ 2 * mRun s + 5 ∉ s := by
  have hlt : (s.filter fun a => 5 ≤ a ∧ (a - 5) % 2 = 0).card < s.card + 1 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_lt (Nat.lt_succ_self _)
  have h := mRunAux_spec s (s.card + 1) 5 hlt
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h.1 j hj; rwa [add_comm] at this
  · have := h.2; rwa [add_comm] at this

private lemma mRun_eq {s : Multiset ℕ} {m : ℕ}
    (h1 : ∀ j < m, 2 * j + 5 ∈ s) (h2 : 2 * m + 5 ∉ s) : mRun s = m := by
  have hs := mRun_spec s
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hs.2 (h1 (mRun s) hlt)
  · exact h2 (hs.1 m hgt)

private def kRunAux (s : Multiset ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if s.count start = 2 then 1 + kRunAux s (start + 4) fuel else 0

private def kRun (s : Multiset ℕ) : ℕ := kRunAux s 4 (s.card + 1)

private lemma kRunAux_spec (s : Multiset ℕ) : ∀ fuel start : ℕ,
    (s.filter fun a => start ≤ a ∧ (a - start) % 4 = 0).card < fuel →
      (∀ i < kRunAux s start fuel, s.count (start + 4 * i) = 2) ∧
        s.count (start + 4 * kRunAux s start fuel) ≠ 2
  | 0, _, h => by omega
  | fuel + 1, start, h => by
    dsimp [kRunAux]
    by_cases hcnt : s.count start = 2
    · rw [if_pos hcnt]
      have hmem : start ∈ s := Multiset.count_pos.mp (by omega)
      have hsub : (s.filter fun a => start + 4 ≤ a ∧ (a - (start + 4)) % 4 = 0) ≤
          (s.filter fun a => start ≤ a ∧ (a - start) % 4 = 0).erase start := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a = start
        · subst ha
          have hz : (s.filter fun x => a + 4 ≤ x ∧ (x - (a + 4)) % 4 = 0).count a = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_filter]; rintro ⟨_, h1, _⟩; omega
          rw [hz]; omega
        · rw [Multiset.count_erase_of_ne ha, Multiset.count_filter, Multiset.count_filter]
          split_ifs with h2 h1 h1
          · exact le_rfl
          · exfalso; apply h1; refine ⟨by omega, ?_⟩
            have hmod := h2.2
            have heq : a - start = (a - (start + 4)) + 4 := by omega
            rw [heq]; omega
          · omega
          · exact le_rfl
      have hcard_lt : (s.filter fun a => start + 4 ≤ a ∧ (a - (start + 4)) % 4 = 0).card < fuel := by
        have hmemf : start ∈ s.filter fun a => start ≤ a ∧ (a - start) % 4 = 0 :=
          Multiset.mem_filter.mpr ⟨hmem, le_rfl, by simp⟩
        have h1 := Multiset.card_le_card hsub
        have h2 := Multiset.card_erase_lt_of_mem hmemf
        omega
      rcases kRunAux_spec s fuel (start + 4) hcard_lt with ⟨ih1, ih2⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using hcnt
        | succ i' =>
          have : start + 4 * (i' + 1) = (start + 4) + 4 * i' := by ring
          rw [this]
          exact ih1 i' (by omega)
      · have : start + 4 * (1 + kRunAux s (start + 4) fuel) =
            (start + 4) + 4 * kRunAux s (start + 4) fuel := by ring
        rw [this]
        exact ih2
    · rw [if_neg hcnt]
      exact ⟨fun _ hi => by omega, by simpa using hcnt⟩

private lemma kRun_spec (s : Multiset ℕ) :
    (∀ i < kRun s, s.count (4 * i + 4) = 2) ∧ s.count (4 * kRun s + 4) ≠ 2 := by
  have hlt : (s.filter fun a => 4 ≤ a ∧ (a - 4) % 4 = 0).card < s.card + 1 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_lt (Nat.lt_succ_self _)
  have h := kRunAux_spec s (s.card + 1) 4 hlt
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h.1 i hi; rwa [add_comm] at this
  · have := h.2; rwa [add_comm] at this

private lemma kRun_eq {s : Multiset ℕ} {k : ℕ}
    (h1 : ∀ i < k, s.count (4 * i + 4) = 2) (h2 : s.count (4 * k + 4) ≠ 2) : kRun s = k := by
  have hs := kRun_spec s
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hs.2 (h1 (kRun s) hlt)
  · exact h2 (hs.1 k hgt)

private lemma valid3_pairs_add_tail {k : ℕ} {tail : Multiset ℕ}
    (ht : valid3 tail) (hge : ∀ a ∈ tail, 4 * k + 4 ≤ a) (hcnt : tail.count (4 * k + 4) ≤ 1) :
    valid3 (pairsMultiset k + tail) ∧ kRun (pairsMultiset k + tail) = k := by
  have hp_lt : ∀ a ∈ pairsMultiset k, a < 4 * k + 4 := fun a ha => by
    rcases pairsMultiset_mem_iff.mp ha with ⟨i, hi, rfl⟩; omega
  have hnot_tail : ∀ a ∈ pairsMultiset k, a ∉ tail := fun a ha hmem =>
    by have := hp_lt a ha; have := hge a hmem; omega
  have hnot_pairs : ∀ a ∈ tail, a ∉ pairsMultiset k := fun a ha hmem =>
    by have := hp_lt a hmem; have := hge a ha; omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a ha h1
    simp only [Multiset.mem_add] at ha h1
    rcases ha with hap | hat <;> rcases h1 with h1p | h1t
    · rcases pairsMultiset_mem_iff.mp hap with ⟨i, _, rfl⟩
      rcases pairsMultiset_mem_iff.mp h1p with ⟨j, _, heq⟩
      omega
    · rcases pairsMultiset_mem_iff.mp hap with ⟨i, hi, rfl⟩
      have := hge (4 * i + 4 + 1) h1t; omega
    · have := hge a hat; have := hp_lt (a + 1) h1p; omega
    · exact ht.1.1 a hat h1t
  · intro a ha hodd
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hap | hat
    · rcases pairsMultiset_mem_iff.mp hap with ⟨i, _, rfl⟩
      exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨2 * i + 2, by omega⟩)
    · rw [Multiset.count_eq_zero.mpr (hnot_pairs a hat), zero_add]
      exact ht.1.2.1 a hat hodd
  · intro a ha heven
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hap | hat
    · rw [Multiset.count_eq_zero.mpr (hnot_tail a hap), add_zero, pairsMultiset_count,
        if_pos (pairsMultiset_mem_iff.mp hap)]
    · rw [Multiset.count_eq_zero.mpr (hnot_pairs a hat), zero_add]
      exact ht.1.2.2.1 a hat heven
  · intro a ha heven hcnt2 b hb
    simp only [Multiset.mem_add, Multiset.count_add] at ha hb hcnt2
    rcases ha with hap | hat
    · rcases pairsMultiset_mem_iff.mp hap with ⟨i, hi, rfl⟩
      rcases hb with hbp | hbt
      · rcases pairsMultiset_mem_iff.mp hbp with ⟨j, _, rfl⟩; omega
      · have := hge b hbt; omega
    · rw [Multiset.count_eq_zero.mpr (hnot_pairs a hat), zero_add] at hcnt2
      have ha_ne : a ≠ 4 * k + 4 := fun h => by subst h; omega
      have ha_ge : 4 * k + 6 ≤ a := by
        have := hge a hat
        rcases heven with ⟨r, hr⟩
        omega
      rcases hb with hbp | hbt
      · rcases pairsMultiset_mem_iff.mp hbp with ⟨j, hj, rfl⟩; omega
      · exact ht.1.2.2.2 a hat heven hcnt2 b hbt
  · intro a ha
    rcases Multiset.mem_add.mp ha with hap | hat
    · rcases pairsMultiset_mem_iff.mp hap with ⟨i, _, rfl⟩; omega
    · have := hge a hat; omega
  · refine kRun_eq (fun i hi => ?_) ?_
    · rw [Multiset.count_add, pairsMultiset_count, if_pos ⟨i, hi, rfl⟩,
        Multiset.count_eq_zero.mpr (fun h => by have := hge (4 * i + 4) h; omega)]
    · rw [Multiset.count_add, pairsMultiset_count, if_neg (by rintro ⟨i, hi, heq⟩; omega), zero_add]
      omega

private lemma valid3_odds_add_tail {m : ℕ} (hm : 1 ≤ m) {tail : Multiset ℕ}
    (ht : valid3 tail) (hge : ∀ a ∈ tail, 2 * m + 6 ≤ a) (hcnt : tail.count (2 * m + 6) ≤ 1) :
    valid3 (oddsMultiset m + tail) ∧ mRun (oddsMultiset m + tail) = m := by
  have ho_lt : ∀ a ∈ oddsMultiset m, a ≤ 2 * m + 3 := fun a ha => by
    rcases oddsMultiset_mem_iff.mp ha with ⟨j, hj, rfl⟩; omega
  have hnot_tail : ∀ a ∈ oddsMultiset m, a ∉ tail := fun a ha hmem =>
    by have := ho_lt a ha; have := hge a hmem; omega
  have hnot_odds : ∀ a ∈ tail, a ∉ oddsMultiset m := fun a ha hmem =>
    by have := ho_lt a hmem; have := hge a ha; omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a ha h1
    simp only [Multiset.mem_add] at ha h1
    rcases ha with hao | hat <;> rcases h1 with h1o | h1t
    · rcases oddsMultiset_mem_iff.mp hao with ⟨i, _, rfl⟩
      rcases oddsMultiset_mem_iff.mp h1o with ⟨j, _, heq⟩
      omega
    · rcases oddsMultiset_mem_iff.mp hao with ⟨i, hi, rfl⟩
      have := hge (2 * i + 5 + 1) h1t; omega
    · have := hge a hat; have := ho_lt (a + 1) h1o; omega
    · exact ht.1.1 a hat h1t
  · intro a ha hodd
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hao | hat
    · rw [Multiset.count_eq_zero.mpr (hnot_tail a hao), add_zero, oddsMultiset_count,
        if_pos (oddsMultiset_mem_iff.mp hao)]
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add]
      exact ht.1.2.1 a hat hodd
  · intro a ha heven
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hao | hat
    · rcases oddsMultiset_mem_iff.mp hao with ⟨j, _, rfl⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr ⟨j + 2, by omega⟩)
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add]
      exact ht.1.2.2.1 a hat heven
  · intro a ha heven hcnt2 b hb
    simp only [Multiset.mem_add, Multiset.count_add] at ha hb hcnt2
    rcases ha with hao | hat
    · rcases oddsMultiset_mem_iff.mp hao with ⟨j, _, rfl⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr ⟨j + 2, by omega⟩)
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add] at hcnt2
      have ha_ne : a ≠ 2 * m + 6 := fun h => by subst h; omega
      have ha_ge : 2 * m + 8 ≤ a := by
        have := hge a hat
        rcases heven with ⟨r, hr⟩
        omega
      rcases hb with hbo | hbt
      · rcases oddsMultiset_mem_iff.mp hbo with ⟨j, hj, rfl⟩; omega
      · exact ht.1.2.2.2 a hat heven hcnt2 b hbt
  · intro a ha
    rcases Multiset.mem_add.mp ha with hao | hat
    · rcases oddsMultiset_mem_iff.mp hao with ⟨j, _, rfl⟩; omega
    · have := hge a hat; omega
  · refine mRun_eq (fun j hj => ?_) ?_
    · exact Multiset.mem_add.mpr (Or.inl (oddsMultiset_mem_iff.mpr ⟨j, hj, rfl⟩))
    · simp only [Multiset.mem_add, oddsMultiset_mem_iff, not_or]
      refine ⟨by rintro ⟨j, hj, heq⟩; omega, fun h => by have := hge (2 * m + 5) h; omega⟩

private lemma valid3_mRun_extract {s : Multiset ℕ} (hs : valid3 s) (h5 : 5 ∈ s) :
    1 ≤ mRun s ∧ oddsMultiset (mRun s) ≤ s ∧ valid3 (s - oddsMultiset (mRun s)) ∧
      (∀ a ∈ s - oddsMultiset (mRun s), 2 * mRun s + 6 ≤ a) ∧
      (s - oddsMultiset (mRun s)).count (2 * mRun s + 6) ≤ 1 := by
  have hm1 : 1 ≤ mRun s := by
    by_contra! hm0
    have hm0' : mRun s = 0 := by omega
    have hsp := (mRun_spec s).2
    rw [hm0'] at hsp
    exact hsp h5
  have hle : oddsMultiset (mRun s) ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [oddsMultiset_count]
    split_ifs with hex
    · rcases hex with ⟨j, hj, rfl⟩
      exact Multiset.count_pos.mpr ((mRun_spec s).1 j hj)
    · exact Nat.zero_le _
  have hsub_le : s - oddsMultiset (mRun s) ≤ s :=
    Multiset.le_iff_count.mpr fun a => by rw [Multiset.count_sub]; exact Nat.sub_le _ _
  have hvalid : valid3 (s - oddsMultiset (mRun s)) := valid3_of_le hs hsub_le
  have hge : ∀ a ∈ s - oddsMultiset (mRun s), 2 * mRun s + 6 ≤ a := by
    intro a ha
    have has : a ∈ s := Multiset.mem_of_le hsub_le ha
    have ha4 := hs.2 a has
    by_contra! hlt
    by_cases ha4' : a = 4
    · subst ha4'; exact hs.1.1 4 has h5
    · rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hj : r - 3 < mRun s := by omega
        have hmem_odd : 2 * (r - 3) + 5 ∈ s := (mRun_spec s).1 (r - 3) hj
        have ha_eq : (2 * (r - 3) + 5) + 1 = a := by omega
        rw [← ha_eq] at has
        exact hs.1.1 (2 * (r - 3) + 5) hmem_odd has
      · by_cases ha_top : a = 2 * mRun s + 5
        · rw [ha_top] at has
          exact (mRun_spec s).2 has
        · have hj : r - 2 < mRun s := by omega
          have ha_eq : a = 2 * (r - 2) + 5 := by omega
          have hcnt_s : s.count a ≤ 1 := hs.1.2.1 a has ⟨r, hr⟩
          have hcnt_o : (oddsMultiset (mRun s)).count a = 1 := by
            rw [oddsMultiset_count, if_pos ⟨r - 2, hj, ha_eq⟩]
          have hcnt_sub : (s - oddsMultiset (mRun s)).count a = 0 := by
            rw [Multiset.count_sub, hcnt_o]; omega
          exact (Multiset.count_pos.mpr ha).ne' hcnt_sub
  have hcnt_top : (s - oddsMultiset (mRun s)).count (2 * mRun s + 6) ≤ 1 := by
    by_contra! hgt
    have hgt2 : 2 ≤ (s - oddsMultiset (mRun s)).count (2 * mRun s + 6) := hgt
    have hmem_s : 2 * mRun s + 6 ∈ s := Multiset.mem_of_le hsub_le (Multiset.count_pos.mp (by omega))
    have hcnt_s : 2 ≤ s.count (2 * mRun s + 6) := hgt2.trans (Multiset.count_le_of_le _ hsub_le)
    have hprev : 2 * (mRun s - 1) + 5 ∈ s := (mRun_spec s).1 (mRun s - 1) (by omega)
    have hprev' : 2 * mRun s + 3 ∈ s := by
      have heq : 2 * (mRun s - 1) + 5 = 2 * mRun s + 3 := by omega
      rwa [← heq]
    have hev : Even (2 * mRun s + 6) := ⟨mRun s + 3, by omega⟩
    exact (hs.1.2.2.2 (2 * mRun s + 6) hmem_s hev hcnt_s (2 * mRun s + 3) hprev').2.1 (by omega)
  exact ⟨hm1, hle, hvalid, hge, hcnt_top⟩

private lemma valid3_kRun_extract {s : Multiset ℕ} (hs : valid3 s) :
    pairsMultiset (kRun s) ≤ s ∧ valid3 (s - pairsMultiset (kRun s)) ∧
      (∀ a ∈ s - pairsMultiset (kRun s), 4 * kRun s + 4 ≤ a) ∧
      (s - pairsMultiset (kRun s)).count (4 * kRun s + 4) ≤ 1 := by
  have hle : pairsMultiset (kRun s) ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [pairsMultiset_count]
    split_ifs with hex
    · rcases hex with ⟨i, hi, rfl⟩
      rw [(kRun_spec s).1 i hi]
    · exact Nat.zero_le _
  have hsub_le : s - pairsMultiset (kRun s) ≤ s :=
    Multiset.le_iff_count.mpr fun a => by rw [Multiset.count_sub]; exact Nat.sub_le _ _
  have hvalid : valid3 (s - pairsMultiset (kRun s)) := valid3_of_le hs hsub_le
  have hge : ∀ a ∈ s - pairsMultiset (kRun s), 4 * kRun s + 4 ≤ a := by
    intro a ha
    have has : a ∈ s := Multiset.mem_of_le hsub_le ha
    have ha4 := hs.2 a has
    by_contra! hlt
    let i := (a - 4) / 4
    have hi : i < kRun s := by omega
    have hcnt4 : s.count (4 * i + 4) = 2 := (kRun_spec s).1 i hi
    have hmem4 : 4 * i + 4 ∈ s := Multiset.count_pos.mp (by omega)
    have hmod : a = 4 * i + 4 ∨ a = 4 * i + 5 ∨ a = 4 * i + 6 ∨ a = 4 * i + 7 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hcnt_p : (pairsMultiset (kRun s)).count a = 2 := by
        rw [pairsMultiset_count, if_pos ⟨i, hi, h0⟩]
      have hcnt_s : s.count a = 2 := by rw [h0, hcnt4]
      have hcnt_sub : (s - pairsMultiset (kRun s)).count a = 0 := by
        rw [Multiset.count_sub, hcnt_p, hcnt_s]
      exact (Multiset.count_pos.mpr ha).ne' hcnt_sub
    · rw [h1] at has
      exact hs.1.1 (4 * i + 4) hmem4 has
    · exact (hs.1.2.2.2 (4 * i + 4) hmem4 ⟨2 * i + 2, by omega⟩ (by omega) a has).2.2.1 (by omega)
    · exact (hs.1.2.2.2 (4 * i + 4) hmem4 ⟨2 * i + 2, by omega⟩ (by omega) a has).2.2.2 (by omega)
  have hcnt_top : (s - pairsMultiset (kRun s)).count (4 * kRun s + 4) ≤ 1 := by
    have hne2 := (kRun_spec s).2
    have hs_le : s.count (4 * kRun s + 4) ≤ 2 := by
      by_cases hm : 4 * kRun s + 4 ∈ s
      · exact hs.1.2.2.1 _ hm ⟨2 * kRun s + 2, by omega⟩
      · rw [Multiset.count_eq_zero.mpr hm]; omega
    exact (Multiset.count_le_of_le _ hsub_le).trans (by omega)
  exact ⟨hle, hvalid, hge, hcnt_top⟩

private def V3_D1 (N n : ℕ) := {d : V3_D N n // Odd (mRun d.1.1)}
private def V3_D2 (N n : ℕ) := {d : V3_D N n // Even (mRun d.1.1)}

private noncomputable instance V3_D1_fintype (N n : ℕ) : Fintype (V3_D1 N n) := by
  unfold V3_D1; infer_instance
private noncomputable instance V3_D2_fintype (N n : ℕ) : Fintype (V3_D2 N n) := by
  unfold V3_D2; infer_instance

private lemma card_V3_D_split (N n : ℕ) :
    Fintype.card (V3_D N n) = Fintype.card (V3_D1 N n) + Fintype.card (V3_D2 N n) := by
  classical
  have e : V3_D N n ≃ V3_D1 N n ⊕ V3_D2 N n :=
    { toFun := fun d => if ho : Odd (mRun d.1.1) then Sum.inl ⟨d, ho⟩
        else Sum.inr ⟨d, Nat.not_odd_iff_even.mp ho⟩
      invFun := fun x => match x with | Sum.inl d => d.1 | Sum.inr d => d.1
      left_inv := fun d => by by_cases ho : Odd (mRun d.1.1) <;> simp [ho]
      right_inv := fun x => by
        rcases x with ⟨d, ho⟩ | ⟨d, he⟩
        · simp [ho]
        · have hno : ¬ Odd (mRun d.1.1) := Nat.not_odd_iff_even.mpr he
          simp [hno] }
  have h := Fintype.card_congr e
  rwa [Fintype.card_sum] at h

private lemma card_V3_D1 (N n : ℕ) (hN : 1 ≤ N) :
    Fintype.card (V3_D1 N n) =
      if 4 * N + 1 ≤ n then Fintype.card (V3 (N - 1) (n - (4 * N + 1))) else 0 := by
  split_ifs with hn
  · refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨⟨s, hs, hNs, hsum⟩, h5⟩, hm_odd⟩ =>
          let m := mRun s
          let k := (m - 1) / 2
          let tail := s - oddsMultiset m
          have hm_odd' : Odd m := hm_odd
          have hm_eq : m = 2 * k + 1 := by rcases hm_odd' with ⟨r, hr⟩; dsimp [k]; omega
          have hex := valid3_mRun_extract hs h5
          have hle_odds : oddsMultiset m ≤ s := hex.2.1
          have ht_valid : valid3 tail := hex.2.2.1
          have ht_ge : ∀ a ∈ tail, 4 * k + 8 ≤ a := fun a ha => by
            have := hex.2.2.2.1 a ha; omega
          have ht_ge4 : ∀ a ∈ tail, 4 + 4 ≤ a := fun a ha => by have := ht_ge a ha; omega
          have ht_cnt : tail.count (4 * k + 8) ≤ 1 := by
            have hraw := hex.2.2.2.2
            have heq : 2 * m + 6 = 4 * k + 8 := by omega
            rwa [← heq]
          have hcard_s : m + tail.card = N := by
            have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
            have hc := congrArg Multiset.card heq
            rw [Multiset.card_add, oddsMultiset_card, hNs] at hc
            omega
          have hsum_s : m * (m + 4) + tail.sum = n := by
            have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
            have hsu := congrArg Multiset.sum heq
            rw [Multiset.sum_add, oddsMultiset_sum, hsum] at hsu
            omega
          let tsub := tail.map (· - 4)
          have htsub_ge : ∀ a ∈ tsub, 4 * k + 4 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := ht_ge x hx; omega
          have htsub_cnt : tsub.count (4 * k + 4) ≤ 1 := by
            have hmap : tsub.map (· + 4) = tail :=
              map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega
            have heq : tsub.count (4 * k + 4) = tail.count (4 * k + 8) := by
              rw [← count_map_add tsub 4 (4 * k + 4), hmap]
            omega
          have hpair := valid3_pairs_add_tail (valid3_map_sub (by decide : Even 4) ht_valid ht_ge4)
            htsub_ge htsub_cnt
          ⟨pairsMultiset k + tsub,
            ⟨hpair.1,
              by simp [pairsMultiset_card, tsub, Multiset.card_map]; omega,
              by
                have ht_sum_ge : 4 * tail.card ≤ tail.sum := sum_ge_mul_card fun a ha => by
                  have := ht_ge a ha; omega
                rw [Multiset.sum_add, pairsMultiset_sum, sum_map_sub_const fun a ha => by
                  have := ht_ge a ha; omega]
                have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 8 * k + 5 := by rw [hm_eq]; ring
                have hN_alg : 4 * N + 1 = 8 * k + 5 + 4 * tail.card := by omega
                omega⟩⟩
        invFun := fun ⟨t, ht, hNt, hsum⟩ =>
          let k := kRun t
          let t' := t - pairsMultiset k
          have hex := valid3_kRun_extract ht
          have hle_p : pairsMultiset k ≤ t := hex.1
          have ht'_valid : valid3 t' := hex.2.1
          have ht'_ge : ∀ a ∈ t', 4 * k + 4 ≤ a := hex.2.2.1
          have ht'_cnt : t'.count (4 * k + 4) ≤ 1 := hex.2.2.2
          let m := 2 * k + 1
          let tail := t'.map (· + 4)
          have htail_ge : ∀ a ∈ tail, 2 * m + 6 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := ht'_ge x hx; omega
          have htail_cnt : tail.count (2 * m + 6) ≤ 1 := by
            have heq : 2 * m + 6 = (4 * k + 4) + 4 := by omega
            rw [heq]
            dsimp [tail]
            rw [count_map_add]
            exact ht'_cnt
          have hodds := valid3_odds_add_tail (by omega : 1 ≤ m)
            (valid3_map_add (by decide : Even 4) ht'_valid) htail_ge htail_cnt
          have hcard_t : 2 * k + t'.card = N - 1 := by
            have heq : t' + pairsMultiset k = t := Multiset.sub_add_cancel hle_p
            have hc := congrArg Multiset.card heq
            rw [Multiset.card_add, pairsMultiset_card, hNt] at hc
            omega
          have hsum_t : 4 * k * (k + 1) + t'.sum = t.sum := by
            have heq : t' + pairsMultiset k = t := Multiset.sub_add_cancel hle_p
            have hsu := congrArg Multiset.sum heq
            rw [Multiset.sum_add, pairsMultiset_sum] at hsu
            omega
          ⟨⟨⟨oddsMultiset m + tail,
            ⟨hodds.1,
              by simp [oddsMultiset_card, tail, Multiset.card_map]; omega,
              by
                rw [Multiset.sum_add, oddsMultiset_sum, sum_map_add_const]
                have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 8 * k + 5 := by dsimp [m]; ring
                have hN_alg : 4 * N + 1 = 8 * k + 5 + 4 * t'.card := by omega
                omega⟩⟩,
            by
              exact Multiset.mem_add.mpr (Or.inl (oddsMultiset_mem_iff.mpr ⟨0, by omega, by omega⟩))⟩,
            by rw [hodds.2]; exact ⟨k, rfl⟩⟩
        left_inv := fun ⟨⟨⟨s, hs, _, _⟩, h5⟩, hm_odd⟩ => by
          refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
          let m := mRun s
          let k := (m - 1) / 2
          let tail := s - oddsMultiset m
          have hm_odd' : Odd m := hm_odd
          have hm_eq : m = 2 * k + 1 := by rcases hm_odd' with ⟨r, hr⟩; dsimp [k]; omega
          have hex := valid3_mRun_extract hs h5
          have hle_odds : oddsMultiset m ≤ s := hex.2.1
          have ht_valid : valid3 tail := hex.2.2.1
          have ht_ge : ∀ a ∈ tail, 4 * k + 8 ≤ a := fun a ha => by
            have := hex.2.2.2.1 a ha; omega
          have ht_ge4 : ∀ a ∈ tail, 4 + 4 ≤ a := fun a ha => by have := ht_ge a ha; omega
          let tsub := tail.map (· - 4)
          have htsub_ge : ∀ a ∈ tsub, 4 * k + 4 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩; have := ht_ge x hx; omega
          have htsub_cnt : tsub.count (4 * k + 4) ≤ 1 := by
            have hmap : tsub.map (· + 4) = tail :=
              map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega
            have heq : tsub.count (4 * k + 4) = tail.count (4 * k + 8) := by
              rw [← count_map_add tsub 4 (4 * k + 4), hmap]
            have hraw : tail.count (2 * m + 6) ≤ 1 := hex.2.2.2.2
            have heq2 : 2 * m + 6 = 4 * k + 8 := by omega
            rw [heq2] at hraw
            omega
          have hpair := valid3_pairs_add_tail (valid3_map_sub (by decide : Even 4) ht_valid ht_ge4)
            htsub_ge htsub_cnt
          dsimp
          rw [hpair.2, add_comm (pairsMultiset k) tsub, add_tsub_cancel_right]
          rw [map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega]
          rw [← hm_eq, add_comm (oddsMultiset m) tail, Multiset.sub_add_cancel hle_odds]
        right_inv := fun ⟨t, ht, _, _⟩ => by
          refine Subtype.ext ?_
          let k := kRun t
          let t' := t - pairsMultiset k
          have hex := valid3_kRun_extract ht
          have hle_p : pairsMultiset k ≤ t := hex.1
          have ht'_valid : valid3 t' := hex.2.1
          have ht'_ge : ∀ a ∈ t', 4 * k + 4 ≤ a := hex.2.2.1
          have ht'_cnt : t'.count (4 * k + 4) ≤ 1 := hex.2.2.2
          let m := 2 * k + 1
          let tail := t'.map (· + 4)
          have htail_ge : ∀ a ∈ tail, 2 * m + 6 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩; have := ht'_ge x hx; omega
          have htail_cnt : tail.count (2 * m + 6) ≤ 1 := by
            have heq : 2 * m + 6 = (4 * k + 4) + 4 := by omega
            rw [heq]; dsimp [tail]; rw [count_map_add]; exact ht'_cnt
          have hodds := valid3_odds_add_tail (by omega : 1 ≤ m)
            (valid3_map_add (by decide : Even 4) ht'_valid) htail_ge htail_cnt
          dsimp
          rw [hodds.2]
          have hm1 : (m - 1) / 2 = k := by dsimp [m]; omega
          rw [hm1, add_comm (oddsMultiset m) tail, add_tsub_cancel_right]
          rw [map_add_sub_cancel, add_comm (pairsMultiset k) t', Multiset.sub_add_cancel hle_p] }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨⟨s, hs, hNs, hsum⟩, h5⟩, hm_odd⟩ => hn ?_⟩
    let m := mRun s
    let k := (m - 1) / 2
    let tail := s - oddsMultiset m
    have hm_odd' : Odd m := hm_odd
    have hm_eq : m = 2 * k + 1 := by rcases hm_odd' with ⟨r, hr⟩; dsimp [k]; omega
    have hex := valid3_mRun_extract hs h5
    have hle_odds : oddsMultiset m ≤ s := hex.2.1
    have ht_ge : ∀ a ∈ tail, 4 * k + 8 ≤ a := fun a ha => by
      have := hex.2.2.2.1 a ha; omega
    have hcard_s : m + tail.card = N := by
      have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
      have hc := congrArg Multiset.card heq
      rw [Multiset.card_add, oddsMultiset_card, hNs] at hc
      omega
    have hsum_s : m * (m + 4) + tail.sum = n := by
      have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
      have hsu := congrArg Multiset.sum heq
      rw [Multiset.sum_add, oddsMultiset_sum, hsum] at hsu
      omega
    have hts := sum_ge_mul_card fun a ha => by have := ht_ge a ha; omega
    have h4t : 4 * tail.card ≤ tail.sum := by
      have : 4 ≤ 4 * k + 8 := by omega
      nlinarith
    have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 8 * k + 5 := by rw [hm_eq]; ring
    omega

private lemma card_V3_D2 (N n : ℕ) (hN : 1 ≤ N) :
    Fintype.card (V3_D2 N n) =
      if 2 ≤ N ∧ 6 * N ≤ n then Fintype.card (V3 (N - 2) (n - 6 * N)) else 0 := by
  split_ifs with hn
  · rcases hn with ⟨hN2, hn6⟩
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨⟨s, hs, hNs, hsum⟩, h5⟩, hm_even⟩ =>
          let m := mRun s
          let k := m / 2 - 1
          let tail := s - oddsMultiset m
          have hm_even' : Even m := hm_even
          have hex := valid3_mRun_extract hs h5
          have hm1 : 1 ≤ m := hex.1
          have hm_eq : m = 2 * k + 2 := by
            rcases hm_even' with ⟨r, hr⟩
            dsimp [k]; omega
          have hle_odds : oddsMultiset m ≤ s := hex.2.1
          have ht_valid : valid3 tail := hex.2.2.1
          have ht_ge : ∀ a ∈ tail, 4 * k + 10 ≤ a := fun a ha => by
            have := hex.2.2.2.1 a ha; omega
          have ht_ge6 : ∀ a ∈ tail, 4 + 6 ≤ a := fun a ha => by have := ht_ge a ha; omega
          have ht_cnt : tail.count (4 * k + 10) ≤ 1 := by
            have hraw := hex.2.2.2.2
            have heq : 2 * m + 6 = 4 * k + 10 := by omega
            rwa [← heq]
          have hcard_s : m + tail.card = N := by
            have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
            have hc := congrArg Multiset.card heq
            rw [Multiset.card_add, oddsMultiset_card, hNs] at hc
            omega
          have hsum_s : m * (m + 4) + tail.sum = n := by
            have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
            have hsu := congrArg Multiset.sum heq
            rw [Multiset.sum_add, oddsMultiset_sum, hsum] at hsu
            omega
          let tsub := tail.map (· - 6)
          have htsub_ge : ∀ a ∈ tsub, 4 * k + 4 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := ht_ge x hx; omega
          have htsub_cnt : tsub.count (4 * k + 4) ≤ 1 := by
            have hmap : tsub.map (· + 6) = tail :=
              map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega
            have heq : tsub.count (4 * k + 4) = tail.count (4 * k + 10) := by
              rw [← count_map_add tsub 6 (4 * k + 4), hmap]
            omega
          have hpair := valid3_pairs_add_tail (valid3_map_sub (by decide : Even 6) ht_valid ht_ge6)
            htsub_ge htsub_cnt
          ⟨pairsMultiset k + tsub,
            ⟨hpair.1,
              by simp [pairsMultiset_card, tsub, Multiset.card_map]; omega,
              by
                have ht_sum_ge : 6 * tail.card ≤ tail.sum := sum_ge_mul_card fun a ha => by
                  have := ht_ge a ha; omega
                rw [Multiset.sum_add, pairsMultiset_sum, sum_map_sub_const fun a ha => by
                  have := ht_ge a ha; omega]
                have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 12 * k + 12 := by rw [hm_eq]; ring
                have hN_alg : 6 * N = 12 * k + 12 + 6 * tail.card := by omega
                omega⟩⟩
        invFun := fun ⟨t, ht, hNt, hsum⟩ =>
          let k := kRun t
          let t' := t - pairsMultiset k
          have hex := valid3_kRun_extract ht
          have hle_p : pairsMultiset k ≤ t := hex.1
          have ht'_valid : valid3 t' := hex.2.1
          have ht'_ge : ∀ a ∈ t', 4 * k + 4 ≤ a := hex.2.2.1
          have ht'_cnt : t'.count (4 * k + 4) ≤ 1 := hex.2.2.2
          let m := 2 * k + 2
          let tail := t'.map (· + 6)
          have htail_ge : ∀ a ∈ tail, 2 * m + 6 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := ht'_ge x hx; omega
          have htail_cnt : tail.count (2 * m + 6) ≤ 1 := by
            have heq : 2 * m + 6 = (4 * k + 4) + 6 := by omega
            rw [heq]; dsimp [tail]; rw [count_map_add]; exact ht'_cnt
          have hodds := valid3_odds_add_tail (by omega : 1 ≤ m)
            (valid3_map_add (by decide : Even 6) ht'_valid) htail_ge htail_cnt
          have hcard_t : 2 * k + t'.card = N - 2 := by
            have heq : t' + pairsMultiset k = t := Multiset.sub_add_cancel hle_p
            have hc := congrArg Multiset.card heq
            rw [Multiset.card_add, pairsMultiset_card, hNt] at hc
            omega
          have hsum_t : 4 * k * (k + 1) + t'.sum = t.sum := by
            have heq : t' + pairsMultiset k = t := Multiset.sub_add_cancel hle_p
            have hsu := congrArg Multiset.sum heq
            rw [Multiset.sum_add, pairsMultiset_sum] at hsu
            omega
          ⟨⟨⟨oddsMultiset m + tail,
            ⟨hodds.1,
              by simp [oddsMultiset_card, tail, Multiset.card_map]; omega,
              by
                rw [Multiset.sum_add, oddsMultiset_sum, sum_map_add_const]
                have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 12 * k + 12 := by dsimp [m]; ring
                have hN_alg : 6 * N = 12 * k + 12 + 6 * t'.card := by omega
                omega⟩⟩,
            by
              exact Multiset.mem_add.mpr (Or.inl (oddsMultiset_mem_iff.mpr ⟨0, by omega, by omega⟩))⟩,
            by rw [hodds.2]; exact ⟨k + 1, by omega⟩⟩
        left_inv := fun ⟨⟨⟨s, hs, _, _⟩, h5⟩, hm_even⟩ => by
          refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
          let m := mRun s
          let k := m / 2 - 1
          let tail := s - oddsMultiset m
          have hm_even' : Even m := hm_even
          have hex := valid3_mRun_extract hs h5
          have hm1 : 1 ≤ m := hex.1
          have hm_eq : m = 2 * k + 2 := by rcases hm_even' with ⟨r, hr⟩; dsimp [k]; omega
          have hle_odds : oddsMultiset m ≤ s := hex.2.1
          have ht_valid : valid3 tail := hex.2.2.1
          have ht_ge : ∀ a ∈ tail, 4 * k + 10 ≤ a := fun a ha => by
            have := hex.2.2.2.1 a ha; omega
          have ht_ge6 : ∀ a ∈ tail, 4 + 6 ≤ a := fun a ha => by have := ht_ge a ha; omega
          let tsub := tail.map (· - 6)
          have htsub_ge : ∀ a ∈ tsub, 4 * k + 4 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩; have := ht_ge x hx; omega
          have htsub_cnt : tsub.count (4 * k + 4) ≤ 1 := by
            have hmap : tsub.map (· + 6) = tail :=
              map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega
            have heq : tsub.count (4 * k + 4) = tail.count (4 * k + 10) := by
              rw [← count_map_add tsub 6 (4 * k + 4), hmap]
            have hraw : tail.count (2 * m + 6) ≤ 1 := hex.2.2.2.2
            have heq2 : 2 * m + 6 = 4 * k + 10 := by omega
            rw [heq2] at hraw
            omega
          have hpair := valid3_pairs_add_tail (valid3_map_sub (by decide : Even 6) ht_valid ht_ge6)
            htsub_ge htsub_cnt
          dsimp
          rw [hpair.2, add_comm (pairsMultiset k) tsub, add_tsub_cancel_right]
          rw [map_sub_add_cancel fun a ha => by have := ht_ge a ha; omega]
          rw [← hm_eq, add_comm (oddsMultiset m) tail, Multiset.sub_add_cancel hle_odds]
        right_inv := fun ⟨t, ht, _, _⟩ => by
          refine Subtype.ext ?_
          let k := kRun t
          let t' := t - pairsMultiset k
          have hex := valid3_kRun_extract ht
          have hle_p : pairsMultiset k ≤ t := hex.1
          have ht'_valid : valid3 t' := hex.2.1
          have ht'_ge : ∀ a ∈ t', 4 * k + 4 ≤ a := hex.2.2.1
          have ht'_cnt : t'.count (4 * k + 4) ≤ 1 := hex.2.2.2
          let m := 2 * k + 2
          let tail := t'.map (· + 6)
          have htail_ge : ∀ a ∈ tail, 2 * m + 6 ≤ a := fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩; have := ht'_ge x hx; omega
          have htail_cnt : tail.count (2 * m + 6) ≤ 1 := by
            have heq : 2 * m + 6 = (4 * k + 4) + 6 := by omega
            rw [heq]; dsimp [tail]; rw [count_map_add]; exact ht'_cnt
          have hodds := valid3_odds_add_tail (by omega : 1 ≤ m)
            (valid3_map_add (by decide : Even 6) ht'_valid) htail_ge htail_cnt
          dsimp
          rw [hodds.2]
          have hm2 : m / 2 - 1 = k := by dsimp [m]; omega
          rw [hm2, add_comm (oddsMultiset m) tail, add_tsub_cancel_right]
          rw [map_add_sub_cancel, add_comm (pairsMultiset k) t', Multiset.sub_add_cancel hle_p] }
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨⟨s, hs, hNs, hsum⟩, h5⟩, hm_even⟩ => hn ?_⟩
    let m := mRun s
    let k := m / 2 - 1
    let tail := s - oddsMultiset m
    have hm_even' : Even m := hm_even
    have hex := valid3_mRun_extract hs h5
    have hm1 : 1 ≤ m := hex.1
    have hm_eq : m = 2 * k + 2 := by rcases hm_even' with ⟨r, hr⟩; dsimp [k]; omega
    have hle_odds : oddsMultiset m ≤ s := hex.2.1
    have ht_ge : ∀ a ∈ tail, 4 * k + 10 ≤ a := fun a ha => by
      have := hex.2.2.2.1 a ha; omega
    have hcard_s : m + tail.card = N := by
      have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
      have hc := congrArg Multiset.card heq
      rw [Multiset.card_add, oddsMultiset_card, hNs] at hc
      omega
    have hsum_s : m * (m + 4) + tail.sum = n := by
      have heq : tail + oddsMultiset m = s := Multiset.sub_add_cancel hle_odds
      have hsu := congrArg Multiset.sum heq
      rw [Multiset.sum_add, oddsMultiset_sum, hsum] at hsu
      omega
    have hts := sum_ge_mul_card fun a ha => by have := ht_ge a ha; omega
    have h6t : 6 * tail.card ≤ tail.sum := by
      have : 6 ≤ 4 * k + 10 := by omega
      nlinarith
    have hm_alg : m * (m + 4) = 4 * k * (k + 1) + 12 * k + 12 := by rw [hm_eq]; ring
    omega

private lemma card_V3_rec_nat (N n : ℕ) (hN : 1 ≤ N) :
    Fintype.card (V3 N n) +
        (if 3 ≤ N ∧ 6 * N - 2 ≤ n then Fintype.card (V3 (N - 3) (n - (6 * N - 2))) else 0) =
      (if 2 * N ≤ n then Fintype.card (V3 N (n - 2 * N)) else 0) +
        (if 2 * N + 2 ≤ n then Fintype.card (V3 (N - 1) (n - (2 * N + 2))) else 0) +
        (if 4 * N + 1 ≤ n then Fintype.card (V3 (N - 1) (n - (4 * N + 1))) else 0) +
        (if 2 ≤ N ∧ 4 * N ≤ n then Fintype.card (V3 (N - 2) (n - 4 * N)) else 0) +
        (if 2 ≤ N ∧ 6 * N ≤ n then Fintype.card (V3 (N - 2) (n - 6 * N)) else 0) := by
  have hS := card_V3_split N n
  have hA := card_V3_A N n
  have hB := card_V3_B_add N n hN
  have hC := card_V3_C N n
  have hD := card_V3_D_split N n
  have hD1 := card_V3_D1 N n hN
  have hD2 := card_V3_D2 N n hN
  omega

private lemma S3_coeff_rec_one :
    (1 - X ^ 2) * S3_coeff 1 = (X ^ 4 + X ^ 5) * S3_coeff 0 := by
  refine PowerSeries.ext fun n => ?_
  have hnat := card_V3_rec_nat 1 n (by omega)
  simp only [Nat.reduceLeDiff, false_and, ↓reduceIte, Nat.mul_one, Nat.sub_self,
    Nat.reduceAdd, add_zero] at hnat
  have hq : ((Fintype.card (V3 1 n) : ℕ) : QOmega) =
      (((if 2 ≤ n then Fintype.card (V3 1 (n - 2)) else 0) +
        (if 4 ≤ n then Fintype.card (V3 0 (n - 4)) else 0) +
        (if 5 ≤ n then Fintype.card (V3 0 (n - 5)) else 0) : ℕ) : QOmega) :=
    congrArg Nat.cast hnat
  push_cast at hq
  rw [sub_mul, one_mul, add_mul, map_sub, map_add]
  simp only [coeff_X_pow_mul_QOmega, coeff_S3_coeff]
  rw [hq]
  ring

private lemma S3_coeff_rec_two :
    (1 - X ^ 4) * S3_coeff 2 = (X ^ 6 + X ^ 9) * S3_coeff 1 + (X ^ 8 + X ^ 12) * S3_coeff 0 := by
  refine PowerSeries.ext fun n => ?_
  have hnat := card_V3_rec_nat 2 n (by omega)
  simp only [Nat.reduceLeDiff, false_and, ↓reduceIte, Nat.le_refl, true_and,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, add_zero] at hnat
  have hq : ((Fintype.card (V3 2 n) : ℕ) : QOmega) =
      (((if 4 ≤ n then Fintype.card (V3 2 (n - 4)) else 0) +
        (if 6 ≤ n then Fintype.card (V3 1 (n - 6)) else 0) +
        (if 9 ≤ n then Fintype.card (V3 1 (n - 9)) else 0) +
        (if 8 ≤ n then Fintype.card (V3 0 (n - 8)) else 0) +
        (if 12 ≤ n then Fintype.card (V3 0 (n - 12)) else 0) : ℕ) : QOmega) :=
    congrArg Nat.cast hnat
  push_cast at hq
  rw [sub_mul, one_mul, add_mul, add_mul, map_sub, map_add, map_add, map_add]
  simp only [coeff_X_pow_mul_QOmega, coeff_S3_coeff]
  rw [hq]
  ring

private lemma S3_coeff_rec (N : ℕ) (hN : 3 ≤ N) :
    (1 - X ^ (2 * N)) * S3_coeff N =
      (X ^ (2 * N + 2) + X ^ (4 * N + 1)) * S3_coeff (N - 1) +
        (X ^ (4 * N) + X ^ (6 * N)) * S3_coeff (N - 2) -
        X ^ (6 * N - 2) * S3_coeff (N - 3) := by
  refine PowerSeries.ext fun n => ?_
  have hnat := card_V3_rec_nat N n (by omega)
  have hN2 : 2 ≤ N := by omega
  simp only [hN, hN2, true_and] at hnat
  have hq : ((Fintype.card (V3 N n) +
        (if 6 * N - 2 ≤ n then Fintype.card (V3 (N - 3) (n - (6 * N - 2))) else 0) : ℕ) : QOmega) =
      (((if 2 * N ≤ n then Fintype.card (V3 N (n - 2 * N)) else 0) +
        (if 2 * N + 2 ≤ n then Fintype.card (V3 (N - 1) (n - (2 * N + 2))) else 0) +
        (if 4 * N + 1 ≤ n then Fintype.card (V3 (N - 1) (n - (4 * N + 1))) else 0) +
        (if 4 * N ≤ n then Fintype.card (V3 (N - 2) (n - 4 * N)) else 0) +
        (if 6 * N ≤ n then Fintype.card (V3 (N - 2) (n - 6 * N)) else 0) : ℕ) : QOmega) :=
    congrArg Nat.cast hnat
  push_cast at hq
  rw [sub_mul, one_mul, add_mul, add_mul, map_sub, map_sub, map_add, map_add, map_add]
  simp only [coeff_X_pow_mul_QOmega, coeff_S3_coeff]
  have hsub : (Fintype.card (V3 N n) : QOmega) =
      (if 2 * N ≤ n then (Fintype.card (V3 N (n - 2 * N)) : QOmega) else 0) +
        (if 2 * N + 2 ≤ n then (Fintype.card (V3 (N - 1) (n - (2 * N + 2))) : QOmega) else 0) +
        (if 4 * N + 1 ≤ n then (Fintype.card (V3 (N - 1) (n - (4 * N + 1))) : QOmega) else 0) +
        (if 4 * N ≤ n then (Fintype.card (V3 (N - 2) (n - 4 * N)) : QOmega) else 0) +
        (if 6 * N ≤ n then (Fintype.card (V3 (N - 2) (n - 6 * N)) : QOmega) else 0) -
        (if 6 * N - 2 ≤ n then (Fintype.card (V3 (N - 3) (n - (6 * N - 2))) : QOmega) else 0) :=
    eq_sub_of_add_eq hq
  rw [hsub]
  ring

private lemma cancel_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) {f g : QOmega⟦X⟧}
    (h : (1 - X ^ m) * f = (1 - X ^ m) * g) : f = g := by
  have hne : (1 - X ^ m : QOmega⟦X⟧).constantCoeff ≠ 0 := by
    cases m with
    | zero => omega
    | succ k => simp
  have h1 := congrArg (psInv (1 - X ^ m) * ·) h
  simpa only [← mul_assoc, mul_psInv_cancel hne, one_mul] using h1

private theorem S3_coeff_eq_A3 : ∀ N : ℕ, S3_coeff N = A3 N
  | 0 => S3_coeff_zero.trans A3_zero.symm
  | 1 => cancel_one_sub_X_pow (by omega : 1 ≤ 2) (by
      rw [S3_coeff_rec_one, A3_rec_one, S3_coeff_zero, A3_zero])
  | 2 => cancel_one_sub_X_pow (by omega : 1 ≤ 4) (by
      have h0 : S3_coeff 0 = A3 0 := S3_coeff_zero.trans A3_zero.symm
      have h1 : S3_coeff 1 = A3 1 := S3_coeff_eq_A3 1
      rw [S3_coeff_rec_two, A3_rec_two, h0, h1])
  | k + 3 => cancel_one_sub_X_pow (by omega : 1 ≤ 2 * (k + 3)) (by
      have hk2 : S3_coeff (k + 2) = A3 (k + 2) := S3_coeff_eq_A3 (k + 2)
      have hk1 : S3_coeff (k + 1) = A3 (k + 1) := S3_coeff_eq_A3 (k + 1)
      have hk0 : S3_coeff k = A3 k := S3_coeff_eq_A3 k
      rw [S3_coeff_rec (k + 3) (by omega), A3_rec (k + 3) (by omega)]
      simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
        show k + 3 - 3 = k by omega]
      rw [hk2, hk1, hk0])

private theorem tsum_S3_coeff : (∑' N : ℕ, S3_coeff N) = F3 := by
  unfold F3
  refine tsum_congr fun N => S3_coeff_eq_A3 N

end Block4_Partitions

section Block4b_H1

private lemma E_u1_shift_link :
    (1 - C₂ (X ^ 3) * ZVar) * substQ (X ^ 2) E_u1 = E_u := by
  refine PowerSeries.ext fun n => ?_
  have hl : ((1 - C₂ (X ^ 3) * ZVar) * substQ (X ^ 2) E_u1).coeff n =
      (substQ (X ^ 2) E_u1).coeff n -
        if 1 ≤ n then X ^ 3 * (substQ (X ^ 2) E_u1).coeff (n - 1) else 0 := by
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub]
      simp [ZVar, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [sub_mul, one_mul, map_sub]
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      congr 1
      rw [show C₂ (X ^ 3) * ZVar * substQ (X ^ 2) E_u1 =
          PowerSeries.X * (C₂ (X ^ 3) * substQ (X ^ 2) E_u1) by simp [ZVar]; ring]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  rw [hl, coeff_substQ]
  cases n with
  | zero => simp [E_u1, E_u, qPoch_zero, psInv_one]
  | succ m =>
    rw [if_pos (Nat.le_add_left 1 m), show m + 1 - 1 = m by omega, coeff_substQ]
    simp only [E_u1, E_u, PowerSeries.coeff_mk]
    have hid := one_sub_mul_psInv_qPoch (R := QOmega) (Q := X) (by simp) m
    have hpowL : ((X ^ 2 : QOmega⟦X⟧) ^ (m + 1) * X ^ (m + 1)) = X ^ (3 * (m + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpowM : X ^ 3 * ((X ^ 2 : QOmega⟦X⟧) ^ m * X ^ m) = X ^ (3 * (m + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hpowR : (X : QOmega⟦X⟧) ^ (4 * (m + 1)) = X ^ (m + 1) * X ^ (3 * (m + 1)) := by
      rw [← pow_add]; congr 1; omega
    calc (X ^ 2 : QOmega⟦X⟧) ^ (m + 1) * (X ^ (m + 1) * psInv (qPoch X X (m + 1))) -
          X ^ 3 * ((X ^ 2) ^ m * (X ^ m * psInv (qPoch X X m)))
        = X ^ (3 * (m + 1)) * psInv (qPoch X X (m + 1)) -
            X ^ (3 * (m + 1)) * ((1 - X ^ (m + 1)) * psInv (qPoch X X (m + 1))) := by
          rw [← mul_assoc ((X ^ 2 : QOmega⟦X⟧) ^ (m + 1)), hpowL]
          have hR2 : (X : QOmega⟦X⟧) ^ 3 * ((X ^ 2) ^ m * (X ^ m * psInv (qPoch X X m))) =
              (X ^ 3 * ((X ^ 2) ^ m * X ^ m)) * psInv (qPoch X X m) := by ring
          rw [hR2, hpowM, ← hid]
      _ = X ^ (4 * (m + 1)) * psInv (qPoch X X (m + 1)) := by
          rw [hpowR]; ring

private lemma substQ_P_w1 : substQ (X ^ 2) P_w1 = P_w := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_substQ]
  simp only [P_w1, P_w, PowerSeries.coeff_mk]
  by_cases hd3 : 3 ∣ n
  · rw [if_pos hd3, if_pos hd3]
    rcases hd3 with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < 3), ← pow_mul]
    have hpow : (X : QOmega⟦X⟧) ^ (2 * (3 * k)) = X ^ (6 * k) := by congr 1; omega
    have hpow2 : (X : QOmega⟦X⟧) ^ (3 * k * (k - 1) + 15 * k) =
        X ^ (6 * k) * X ^ (3 * k * (k - 1) + 9 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, hpow2]; ring
  · rw [if_neg hd3, if_neg hd3, mul_zero]

private lemma G_F1_link : substQ (X ^ 2) G_F1 = (1 + C₂ (X ^ 3) * ZVar) * G_F := by
  have hdiff : (1 - C₂ (X ^ 3) * ZVar) * substQ (X ^ 2) G_F1 =
      (1 - C₂ (X ^ 3) * ZVar) * ((1 + C₂ (X ^ 3) * ZVar) * G_F) := by
    have hmul : (1 - C₂ (X ^ 3) * ZVar) * (1 + C₂ (X ^ 3) * ZVar) =
        (1 - C₂ (X ^ 6) * ZVar ^ 2 : (QOmega⟦X⟧)⟦X⟧) := by
      have hsq : C₂ (X ^ 3 : QOmega⟦X⟧) * C₂ (X ^ 3) = C₂ (X ^ 6) := by
        rw [← RingHom.map_mul, ← pow_add]
      calc (1 - C₂ (X ^ 3) * ZVar) * (1 + C₂ (X ^ 3) * ZVar)
          = 1 - (C₂ (X ^ 3) * C₂ (X ^ 3)) * ZVar ^ 2 := by ring
        _ = 1 - C₂ (X ^ 6) * ZVar ^ 2 := by rw [hsq]
    have hassocL : ∀ a u v w : (QOmega⟦X⟧)⟦X⟧, a * (u * v * w) = (a * u) * v * w :=
      fun _ _ _ _ => by ring
    have hassocR : ∀ b u v w : (QOmega⟦X⟧)⟦X⟧, b * (u * v * w) = u * (b * v) * w :=
      fun _ _ _ _ => by ring
    calc (1 - C₂ (X ^ 3) * ZVar) * substQ (X ^ 2) G_F1
        = (1 - C₂ (X ^ 3) * ZVar) * (substQ (X ^ 2) E_u1 * substQ (X ^ 2) E_v * substQ (X ^ 2) P_w1) := by
          unfold G_F1; simp only [substQ_mul]
      _ = ((1 - C₂ (X ^ 3) * ZVar) * substQ (X ^ 2) E_u1) * substQ (X ^ 2) E_v * substQ (X ^ 2) P_w1 :=
          hassocL _ _ _ _
      _ = E_u * ((1 - C₂ (X ^ 6) * ZVar ^ 2) * E_v) * P_w := by
          rw [E_u1_shift_link, E_v_qdiff, substQ_P_w1]
      _ = (1 - C₂ (X ^ 6) * ZVar ^ 2) * (E_u * E_v * P_w) := (hassocR _ _ _ _).symm
      _ = (1 - C₂ (X ^ 3) * ZVar) * ((1 + C₂ (X ^ 3) * ZVar) * G_F) := by
          rw [← hmul, mul_assoc]; rfl
  have hP0 : (1 - C₂ (X ^ 3) * ZVar : (QOmega⟦X⟧)⟦X⟧).coeff 0 = 1 := by
    simp [ZVar]
  exact mul_left_cancel_of_coeff_zero_one hP0 hdiff

private lemma A1_zero : A1 0 = 1 := coeff_A1_zero

private lemma A1_link (N : ℕ) (hN : 1 ≤ N) :
    X ^ (2 * N) * A1 N = A3 N + X ^ (2 * N + 1) * A3 (N - 1) := by
  have hc := congrArg (PowerSeries.coeff N) G_F1_link
  rw [coeff_substQ, coeff_G_F1, add_mul, one_mul, map_add, coeff_G_F] at hc
  have hshift : (C₂ (X ^ 3 : QOmega⟦X⟧) * ZVar * G_F).coeff N = X ^ 3 * B3 (N - 1) := by
    have hN' : 1 ≤ N := hN
    have hrew : C₂ (X ^ 3 : QOmega⟦X⟧) * ZVar * G_F = PowerSeries.X * (C₂ (X ^ 3) * G_F) := by
      simp [ZVar]; ring
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
    rw [hrew, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_G_F]
    rfl
  rw [hshift] at hc
  have hm := congrArg (X ^ (N * (N - 1)) * ·) hc
  rw [← pow_mul, mul_add] at hm
  unfold A1 A3
  have hpowL : X ^ (N * (N - 1)) * (X ^ (2 * N) * B1 N) = X ^ (2 * N) * (X ^ (N * (N - 1)) * B1 N) := by
    ring
  have hpowR : X ^ (N * (N - 1)) * (X ^ 3 * B3 (N - 1)) =
      X ^ (2 * N + 1) * (X ^ ((N - 1) * (N - 1 - 1)) * B3 (N - 1)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp
    · rw [show N - 1 - 1 = N - 2 by omega]
      have hexp : N * (N - 1) = (N - 1) * (N - 2) + 2 * (N - 1) := by
        zify [hN, show 2 ≤ N by omega]
        ring
      omega
  rw [hpowL, hpowR] at hm
  exact hm

private def valid1 (s : Multiset ℕ) : Prop :=
  OMA.S_arxiv_1803_02515.hasSymmetricConditions s ∧ s.count 2 ≤ 1 ∧ ∀ a ∈ s, 1 ≤ a

private def V1 (N n : ℕ) : Type :=
  {s : Multiset ℕ // valid1 s ∧ s.card = N ∧ s.sum = n}

private noncomputable instance V1_fintype (N n : ℕ) : Fintype (V1 N n) := by
  classical
  exact Fintype.ofEquiv {p : Nat.Partition n // OMA.S_arxiv_1803_02515.sumCond1 p ∧ p.parts.card = N}
    { toFun := fun ⟨p, hp, hN⟩ => ⟨p.parts, ⟨⟨hp.1, hp.2, fun _ ha => p.parts_pos ha⟩, hN, p.parts_sum⟩⟩
      invFun := fun ⟨s, hs, hN, hsum⟩ =>
        ⟨⟨s, fun {i} hi => hs.2.2 i hi, hsum⟩, ⟨hs.1, hs.2.1⟩, hN⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private noncomputable def S1_coeff (N : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => (Fintype.card (V1 N n) : QOmega)

private lemma coeff_S1_coeff (N n : ℕ) :
    (S1_coeff N).coeff n = (Fintype.card (V1 N n) : QOmega) := by
  simp [S1_coeff]

private lemma S1_coeff_zero : S1_coeff 0 = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_S1_coeff, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have hcard : Fintype.card (V1 0 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, ⟨⟨⟨fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h⟩, by simp, fun _ h => by simp at h⟩, rfl, rfl⟩⟩, ?_⟩
      rintro ⟨s, _, hcard0, _⟩
      exact Subtype.ext (Multiset.card_eq_zero.mp hcard0)
    simp [hcard]
  | succ m =>
    have hcard : Fintype.card (V1 0 (m + 1)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨s, _, hcard0, hsum⟩ => ?_⟩
      rw [Multiset.card_eq_zero.mp hcard0] at hsum
      simp at hsum
    simp [hcard]

private lemma valid1_of_le {s t : Multiset ℕ} (hs : valid1 s) (hts : t ≤ s) : valid1 t := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, (Multiset.count_le_of_le 2 hts).trans hs.2.1,
      fun a ha => hs.2.2 a (Multiset.mem_of_le hts ha)⟩
  · intro a ha h1; exact hs.1.1 a (Multiset.mem_of_le hts ha) (Multiset.mem_of_le hts h1)
  · intro a ha hodd; exact (Multiset.count_le_of_le a hts).trans (hs.1.2.1 a (Multiset.mem_of_le hts ha) hodd)
  · intro a ha heven; exact (Multiset.count_le_of_le a hts).trans (hs.1.2.2.1 a (Multiset.mem_of_le hts ha) heven)
  · intro a ha heven hcnt b hb
    exact hs.1.2.2.2 a (Multiset.mem_of_le hts ha) heven
      (hcnt.trans (Multiset.count_le_of_le a hts)) b (Multiset.mem_of_le hts hb)

private lemma valid1_of_valid3 {s : Multiset ℕ} (hs : valid3 s) : valid1 s :=
  ⟨hs.1, by
      have h2 : 2 ∉ s := fun h => by have := hs.2 2 h; omega
      rw [Multiset.count_eq_zero.mpr h2]; omega,
    fun a ha => by have := hs.2 a ha; omega⟩

private lemma hasSym_map_add {s : Multiset ℕ} {k : ℕ} (hk : Even k)
    (hs : OMA.S_arxiv_1803_02515.hasSymmetricConditions s) :
    OMA.S_arxiv_1803_02515.hasSymmetricConditions (s.map (· + k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h1
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Multiset.mem_map.mp h1 with ⟨b, hb, hbeq⟩
    have hba : b = a + 1 := by omega
    rw [hba] at hb
    exact hs.1 a ha hb
  · intro x hx hodd
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rw [count_map_add]
    exact hs.2.1 a ha ((odd_add_of_even hk).mp hodd)
  · intro x hx heven
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rw [count_map_add]
    exact hs.2.2.1 a ha ((even_add_of_even hk).mp heven)
  · intro x hx heven hcnt y hy
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    rw [count_map_add] at hcnt
    have h := hs.2.2.2 a ha ((even_add_of_even hk).mp heven) hcnt b hb
    omega

private lemma hasSym_map_sub {s : Multiset ℕ} {k : ℕ} (hk : Even k)
    (hs : OMA.S_arxiv_1803_02515.hasSymmetricConditions s) (hle : ∀ a ∈ s, k ≤ a) :
    OMA.S_arxiv_1803_02515.hasSymmetricConditions (s.map (· - k)) := by
  let t := s.map (· - k)
  have hmap : t.map (· + k) = s := map_sub_add_cancel hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha h1
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    have h1' : a + 1 + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) h1
    rw [show a + 1 + k = (a + k) + 1 by omega] at h1'
    exact hs.1 (a + k) ha' h1'
  · intro a ha hodd
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    rw [← count_map_add t k a, hmap]
    exact hs.2.1 (a + k) ha' ((odd_add_of_even hk).mpr hodd)
  · intro a ha heven
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    rw [← count_map_add t k a, hmap]
    exact hs.2.2.1 (a + k) ha' ((even_add_of_even hk).mpr heven)
  · intro a ha heven hcnt b hb
    have ha' : a + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) ha
    have hb' : b + k ∈ s := hmap ▸ Multiset.mem_map_of_mem (· + k) hb
    rw [← count_map_add t k a, hmap] at hcnt
    have h := hs.2.2.2 (a + k) ha' ((even_add_of_even hk).mpr heven) hcnt (b + k) hb'
    omega

private def oddsFrom1 : ℕ → Multiset ℕ
  | 0 => 0
  | m + 1 => (2 * m + 1) ::ₘ oddsFrom1 m

private lemma oddsFrom1_card (m : ℕ) : (oddsFrom1 m).card = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [oddsFrom1, ih]

private lemma oddsFrom1_sum (m : ℕ) : (oddsFrom1 m).sum = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [oddsFrom1, Multiset.sum_cons, ih]
    ring

private lemma oddsFrom1_count (m a : ℕ) :
    (oddsFrom1 m).count a = if ∃ j < m, a = 2 * j + 1 then 1 else 0 := by
  induction m with
  | zero => simp [oddsFrom1]
  | succ m ih =>
    simp only [oddsFrom1, Multiset.count_cons, ih]
    by_cases ha : a = 2 * m + 1
    · subst ha
      have hnex : ¬ ∃ j < m, 2 * m + 1 = 2 * j + 1 := by rintro ⟨j, hj, h⟩; omega
      have hex : ∃ j < m + 1, 2 * m + 1 = 2 * j + 1 := ⟨m, by omega, rfl⟩
      rw [if_pos rfl, if_neg hnex, if_pos hex]
    · have hne : (2 * m + 1) ≠ a := fun h => ha h.symm
      rw [if_neg ha, add_zero]
      have hiff : (∃ j < m, a = 2 * j + 1) ↔ (∃ j < m + 1, a = 2 * j + 1) := by
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have hj' : j < m := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
            · exact h
            · exact absurd rfl ha
          exact ⟨j, hj', rfl⟩
      by_cases hex : ∃ j < m, a = 2 * j + 1
      · rw [if_pos hex, if_pos (hiff.mp hex)]
      · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]

private lemma oddsFrom1_mem_iff {m a : ℕ} :
    a ∈ oddsFrom1 m ↔ ∃ j < m, a = 2 * j + 1 := by
  rw [← Multiset.count_pos, oddsFrom1_count]
  split_ifs <;> simp_all

private def oddRun1 (s : Multiset ℕ) : ℕ := mRunAux s 1 (s.card + 1)

private lemma oddRun1_spec (s : Multiset ℕ) :
    (∀ j < oddRun1 s, 1 + 2 * j ∈ s) ∧ 1 + 2 * oddRun1 s ∉ s :=
  mRunAux_spec s (s.card + 1) 1
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_lt (Nat.lt_succ_self _))

private lemma oddRun1_eq {s : Multiset ℕ} {m : ℕ}
    (h1 : ∀ j < m, 2 * j + 1 ∈ s) (h2 : 2 * m + 1 ∉ s) : oddRun1 s = m := by
  have hs := oddRun1_spec s
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hs.2 (by simpa only [Nat.add_comm 1] using h1 (oddRun1 s) hlt)
  · exact h2 (by simpa only [Nat.add_comm 1] using hs.1 m hgt)

private lemma valid1_oddRun1_extract {s : Multiset ℕ} (hs : valid1 s) (h1 : 1 ∈ s) :
    1 ≤ oddRun1 s ∧ oddsFrom1 (oddRun1 s) ≤ s ∧ valid1 (s - oddsFrom1 (oddRun1 s)) ∧
      (∀ a ∈ s - oddsFrom1 (oddRun1 s), 2 * oddRun1 s + 2 ≤ a) ∧
      (s - oddsFrom1 (oddRun1 s)).count (2 * oddRun1 s + 2) ≤ 1 := by
  have hm1 : 1 ≤ oddRun1 s := by
    by_contra! hm0
    have hm0' : oddRun1 s = 0 := by omega
    have hsp := (oddRun1_spec s).2
    rw [hm0'] at hsp
    exact hsp (by simpa using h1)
  have hle : oddsFrom1 (oddRun1 s) ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [oddsFrom1_count]
    split_ifs with hex
    · rcases hex with ⟨j, hj, rfl⟩
      exact Multiset.count_pos.mpr (by simpa only [Nat.add_comm 1] using (oddRun1_spec s).1 j hj)
    · exact Nat.zero_le _
  have hsub_le : s - oddsFrom1 (oddRun1 s) ≤ s :=
    Multiset.le_iff_count.mpr fun a => by rw [Multiset.count_sub]; exact Nat.sub_le _ _
  have hvalid : valid1 (s - oddsFrom1 (oddRun1 s)) := valid1_of_le hs hsub_le
  have hge : ∀ a ∈ s - oddsFrom1 (oddRun1 s), 2 * oddRun1 s + 2 ≤ a := by
    intro a ha
    have has : a ∈ s := Multiset.mem_of_le hsub_le ha
    have ha1 := hs.2.2 a has
    by_contra! hlt
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr1 : 1 ≤ r := by omega
      have hj : r - 1 < oddRun1 s := by omega
      have hmem_odd : 1 + 2 * (r - 1) ∈ s := (oddRun1_spec s).1 (r - 1) hj
      have ha_eq : (1 + 2 * (r - 1)) + 1 = a := by omega
      rw [← ha_eq] at has
      exact hs.1.1 (1 + 2 * (r - 1)) hmem_odd has
    · by_cases ha_top : a = 2 * oddRun1 s + 1
      · have htop' : a = 1 + 2 * oddRun1 s := by omega
        rw [htop'] at has
        exact (oddRun1_spec s).2 has
      · have hj : r < oddRun1 s := by omega
        have ha_eq : a = 2 * r + 1 := by omega
        have hcnt_s : s.count a ≤ 1 := hs.1.2.1 a has ⟨r, hr⟩
        have hcnt_o : (oddsFrom1 (oddRun1 s)).count a = 1 := by
          rw [oddsFrom1_count, if_pos ⟨r, hj, ha_eq⟩]
        have hcnt_sub : (s - oddsFrom1 (oddRun1 s)).count a = 0 := by
          rw [Multiset.count_sub, hcnt_o]; omega
        exact (Multiset.count_pos.mpr ha).ne' hcnt_sub
  have hcnt_top : (s - oddsFrom1 (oddRun1 s)).count (2 * oddRun1 s + 2) ≤ 1 := by
    by_contra! hgt
    have hgt2 : 2 ≤ (s - oddsFrom1 (oddRun1 s)).count (2 * oddRun1 s + 2) := hgt
    have hmem_s : 2 * oddRun1 s + 2 ∈ s :=
      Multiset.mem_of_le hsub_le (Multiset.count_pos.mp (by omega))
    have hcnt_s : 2 ≤ s.count (2 * oddRun1 s + 2) := hgt2.trans (Multiset.count_le_of_le _ hsub_le)
    have hprev : 1 + 2 * (oddRun1 s - 1) ∈ s := (oddRun1_spec s).1 (oddRun1 s - 1) (by omega)
    have hprev' : 2 * oddRun1 s - 1 ∈ s := by
      have heq : 1 + 2 * (oddRun1 s - 1) = 2 * oddRun1 s - 1 := by omega
      rwa [← heq]
    have hev : Even (2 * oddRun1 s + 2) := ⟨oddRun1 s + 1, by omega⟩
    exact (hs.1.2.2.2 (2 * oddRun1 s + 2) hmem_s hev hcnt_s (2 * oddRun1 s - 1) hprev').2.1 (by omega)
  exact ⟨hm1, hle, hvalid, hge, hcnt_top⟩

private lemma valid1_oddsFrom1_add_tail {m : ℕ} (hm : 1 ≤ m) {tail : Multiset ℕ}
    (ht : valid1 tail) (hge : ∀ a ∈ tail, 2 * m + 2 ≤ a) (hcnt : tail.count (2 * m + 2) ≤ 1) :
    valid1 (oddsFrom1 m + tail) ∧ oddRun1 (oddsFrom1 m + tail) = m := by
  have ho_lt : ∀ a ∈ oddsFrom1 m, a ≤ 2 * m - 1 := fun a ha => by
    rcases oddsFrom1_mem_iff.mp ha with ⟨j, hj, rfl⟩; omega
  have hnot_tail : ∀ a ∈ oddsFrom1 m, a ∉ tail := fun a ha hmem =>
    by have := ho_lt a ha; have := hge a hmem; omega
  have hnot_odds : ∀ a ∈ tail, a ∉ oddsFrom1 m := fun a ha hmem =>
    by have := ho_lt a hmem; have := hge a ha; omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro a ha h1
    simp only [Multiset.mem_add] at ha h1
    rcases ha with hao | hat <;> rcases h1 with h1o | h1t
    · rcases oddsFrom1_mem_iff.mp hao with ⟨i, _, rfl⟩
      rcases oddsFrom1_mem_iff.mp h1o with ⟨j, _, heq⟩
      omega
    · rcases oddsFrom1_mem_iff.mp hao with ⟨i, hi, rfl⟩
      have := hge (2 * i + 1 + 1) h1t; omega
    · have := hge a hat; have := ho_lt (a + 1) h1o; omega
    · exact ht.1.1 a hat h1t
  · intro a ha hodd
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hao | hat
    · rw [Multiset.count_eq_zero.mpr (hnot_tail a hao), add_zero, oddsFrom1_count,
        if_pos (oddsFrom1_mem_iff.mp hao)]
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add]
      exact ht.1.2.1 a hat hodd
  · intro a ha heven
    simp only [Multiset.mem_add, Multiset.count_add] at ha ⊢
    rcases ha with hao | hat
    · rcases oddsFrom1_mem_iff.mp hao with ⟨j, _, rfl⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr ⟨j, by omega⟩)
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add]
      exact ht.1.2.2.1 a hat heven
  · intro a ha heven hcnt2 b hb
    simp only [Multiset.mem_add, Multiset.count_add] at ha hb hcnt2
    rcases ha with hao | hat
    · rcases oddsFrom1_mem_iff.mp hao with ⟨j, _, rfl⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr ⟨j, by omega⟩)
    · rw [Multiset.count_eq_zero.mpr (hnot_odds a hat), zero_add] at hcnt2
      have ha_ne : a ≠ 2 * m + 2 := fun h => by subst h; omega
      have ha_ge : 2 * m + 4 ≤ a := by
        have := hge a hat
        rcases heven with ⟨r, hr⟩
        omega
      rcases hb with hbo | hbt
      · rcases oddsFrom1_mem_iff.mp hbo with ⟨j, hj, rfl⟩; omega
      · exact ht.1.2.2.2 a hat heven hcnt2 b hbt
  · rw [Multiset.count_add,
      Multiset.count_eq_zero.mpr (fun h => by
        rcases oddsFrom1_mem_iff.mp h with ⟨j, _, heq⟩; omega),
      Multiset.count_eq_zero.mpr (fun h => by
        have := hge 2 h; omega)]
    omega
  · intro a ha
    rcases Multiset.mem_add.mp ha with hao | hat
    · rcases oddsFrom1_mem_iff.mp hao with ⟨j, _, rfl⟩; omega
    · have := hge a hat; omega
  · refine oddRun1_eq (fun j hj => ?_) ?_
    · exact Multiset.mem_add.mpr (Or.inl (oddsFrom1_mem_iff.mpr ⟨j, hj, rfl⟩))
    · simp only [Multiset.mem_add, oddsFrom1_mem_iff, not_or]
      refine ⟨by rintro ⟨j, hj, heq⟩; omega, fun h => by have := hge (2 * m + 1) h; omega⟩

private def V1_no1 (N n : ℕ) := {v : V1 N n // 1 ∉ v.1}
private def V1_even (N n : ℕ) := {v : V1 N n // 1 ∈ v.1 ∧ Even (oddRun1 v.1)}
private def V1_odd (N n : ℕ) := {v : V1 N n // 1 ∈ v.1 ∧ Odd (oddRun1 v.1)}
private def V3_k0 (N n : ℕ) := {v : V3 N n // kRun v.1 = 0}
private def V3_kpos (N n : ℕ) := {v : V3 N n // 1 ≤ kRun v.1}

private noncomputable instance V1_no1_fintype (N n : ℕ) : Fintype (V1_no1 N n) := by
  unfold V1_no1; infer_instance
private noncomputable instance V1_even_fintype (N n : ℕ) : Fintype (V1_even N n) := by
  unfold V1_even; infer_instance
private noncomputable instance V1_odd_fintype (N n : ℕ) : Fintype (V1_odd N n) := by
  unfold V1_odd; infer_instance
private noncomputable instance V3_k0_fintype (N n : ℕ) : Fintype (V3_k0 N n) := by
  unfold V3_k0; infer_instance
private noncomputable instance V3_kpos_fintype (N n : ℕ) : Fintype (V3_kpos N n) := by
  unfold V3_kpos; infer_instance

private lemma card_V1_split (N n : ℕ) :
    Fintype.card (V1 N n) =
      Fintype.card (V1_no1 N n) + Fintype.card (V1_even N n) + Fintype.card (V1_odd N n) := by
  classical
  let e : V1 N n ≃ (V1_no1 N n ⊕ (V1_even N n ⊕ V1_odd N n)) :=
    { toFun := fun v =>
        if h1 : 1 ∈ v.1 then
          if hev : Even (oddRun1 v.1) then Sum.inr (Sum.inl ⟨v, h1, hev⟩)
          else Sum.inr (Sum.inr ⟨v, h1, Nat.not_even_iff_odd.mp hev⟩)
        else Sum.inl ⟨v, h1⟩
      invFun := fun
        | Sum.inl ⟨v, _⟩ => v
        | Sum.inr (Sum.inl ⟨v, _⟩) => v
        | Sum.inr (Sum.inr ⟨v, _⟩) => v
      left_inv := fun v => by
        by_cases h1 : 1 ∈ v.1
        · by_cases hev : Even (oddRun1 v.1)
          · simp [h1, hev]
          · simp [h1, hev]
        · simp [h1]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, h1, hev⟩ | ⟨v, h1, hodd⟩)
        · simp [hv]
        · simp [h1, hev]
        · have hev : ¬ Even (oddRun1 v.1) := Nat.not_even_iff_odd.mpr hodd
          simp [h1, hev] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, add_assoc]

private lemma card_V3_split_kRun (N n : ℕ) :
    Fintype.card (V3 N n) = Fintype.card (V3_k0 N n) + Fintype.card (V3_kpos N n) := by
  classical
  let e : V3 N n ≃ (V3_k0 N n ⊕ V3_kpos N n) :=
    { toFun := fun v =>
        if hk : kRun v.1 = 0 then Sum.inl ⟨v, hk⟩
        else Sum.inr ⟨v, by omega⟩
      invFun := fun
        | Sum.inl ⟨v, _⟩ => v
        | Sum.inr ⟨v, _⟩ => v
      left_inv := fun v => by by_cases hk : kRun v.1 = 0 <;> simp [hk]
      right_inv := by
        rintro (⟨v, hk⟩ | ⟨v, hk⟩)
        · simp [hk]
        · have hne : kRun v.1 ≠ 0 := by omega
          simp [hne] }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma card_V1_no1_eq (N n : ℕ) :
    Fintype.card (V1_no1 N n) = Fintype.card (V3_k0 N (n + 2 * N)) := by
  classical
  let e : V1_no1 N n ≃ V3_k0 N (n + 2 * N) :=
    { toFun := fun ⟨⟨s, hs, hN, hsum⟩, h1⟩ =>
        have hge2 : ∀ a ∈ s, 2 ≤ a := fun a ha => by
          have := hs.2.2 a ha
          have ha1 : a ≠ 1 := fun h => by subst h; exact h1 ha
          omega
        let t := s.map (· + 2)
        have ht : valid3 t := ⟨hasSym_map_add (by decide : Even 2) hs.1, fun a ha => by
          rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
          have := hge2 x hx; omega⟩
        have hcnt4 : t.count 4 ≤ 1 := by
          have hc := count_map_add s 2 2
          simpa [t] using hc.trans_le hs.2.1
        have hk0 : kRun t = 0 := by
          by_contra hk
          have hkpos : 0 < kRun t := by omega
          have hc4 := (kRun_spec t).1 0 hkpos
          simp only [mul_zero, zero_add] at hc4
          omega
        ⟨⟨t, ht, by simp [t, hN], by simp [t, hsum, hN, mul_comm]⟩, hk0⟩
      invFun := fun ⟨⟨t, ht, hN, hsum⟩, hk0⟩ =>
        have hge2 : ∀ a ∈ t, 2 ≤ a := fun a ha => by have := ht.2 a ha; omega
        let s := t.map (· - 2)
        have hcnt4 : t.count 4 ≤ 1 := by
          have hle := valid3_four_count_le_two ht
          have hne := (kRun_spec t).2
          have hk0' : kRun t = 0 := hk0
          simp only [hk0', mul_zero, zero_add] at hne
          omega
        have hs : valid1 s := ⟨hasSym_map_sub (by decide : Even 2) ht.1 hge2,
          by
            have hinv : s.map (· + 2) = t := map_sub_add_cancel hge2
            have hc := count_map_add s 2 2
            simp only [Nat.reduceAdd] at hc
            rw [hinv] at hc
            omega,
          fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := ht.2 x hx; omega⟩
        have h1 : 1 ∉ s := by
          intro h
          rcases Multiset.mem_map.mp h with ⟨x, hx, hxeq⟩
          have := ht.2 x hx; omega
        ⟨⟨s, hs, by simp [s, hN], by simp [s, sum_map_sub_const hge2, hsum, hN]⟩, h1⟩
      left_inv := fun ⟨⟨s, hs, hN, hsum⟩, h1⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp
        exact map_add_sub_cancel s 2
      right_inv := fun ⟨⟨t, ht, hN, hsum⟩, hk0⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp
        exact map_sub_add_cancel (fun a ha => by have := ht.2 a ha; omega) }
  exact Fintype.card_congr e

private lemma card_V1_even_eq (N n : ℕ) :
    Fintype.card (V1_even N n) = Fintype.card (V3_kpos N (n + 2 * N)) := by
  classical
  let e : V1_even N n ≃ V3_kpos N (n + 2 * N) :=
    { toFun := fun ⟨⟨s, hs, hN, hsum⟩, h1, hev⟩ =>
        have hrec := valid1_oddRun1_extract hs h1
        let m := oddRun1 s
        let k := m / 2
        have hm_eq : m = 2 * k := by
          rcases hev with ⟨r, hr⟩
          dsimp only [m, k] at *
          omega
        have hk1 : 1 ≤ k := by dsimp only [k]; omega
        let tail := s - oddsFrom1 m
        have hsplit : s = oddsFrom1 m + tail := (add_tsub_cancel_of_le hrec.2.1).symm
        have hcard_tail : m + tail.card = N := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, oddsFrom1_card, hN] at this
          exact this.symm
        have hsum_tail : m * m + tail.sum = n := by
          have := congrArg Multiset.sum hsplit
          rw [Multiset.sum_add, oddsFrom1_sum, hsum] at this
          exact this.symm
        let tail' := tail.map (· + 2)
        have htail_ge : ∀ a ∈ tail, 2 * m + 2 ≤ a := hrec.2.2.2.1
        have htail'_valid : valid3 tail' :=
          ⟨hasSym_map_add (by decide : Even 2) hrec.2.2.1.1, fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := htail_ge x hx; omega⟩
        have htail'_ge : ∀ a ∈ tail', 4 * k + 4 ≤ a := fun a ha => by
          rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
          have := htail_ge x hx; omega
        have htail'_cnt : tail'.count (4 * k + 4) ≤ 1 := by
          have heq : 4 * k + 4 = (2 * m + 2) + 2 := by omega
          rw [heq, count_map_add]
          exact hrec.2.2.2.2
        have hp := valid3_pairs_add_tail htail'_valid htail'_ge htail'_cnt
        have hcard' : (pairsMultiset k + tail').card = N := by
          rw [Multiset.card_add, pairsMultiset_card, Multiset.card_map]; omega
        have hsum' : (pairsMultiset k + tail').sum = n + 2 * N := by
          rw [Multiset.sum_add, pairsMultiset_sum, sum_map_add_const]
          have hmk : m * m = 4 * k * k := by rw [hm_eq]; ring
          nlinarith
        ⟨⟨pairsMultiset k + tail', hp.1, hcard', hsum'⟩, by rw [hp.2]; exact hk1⟩
      invFun := fun ⟨⟨t, ht, hN, hsum⟩, hk1⟩ =>
        have hrec := valid3_kRun_extract ht
        let k := kRun t
        have hk1' : 1 ≤ k := hk1
        let tail' := t - pairsMultiset k
        have hsplit : t = pairsMultiset k + tail' := (add_tsub_cancel_of_le hrec.1).symm
        have hcard_tail' : 2 * k + tail'.card = N := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, pairsMultiset_card, hN] at this
          exact this.symm
        have hsum_tail' : 4 * k * k + 4 * k + tail'.sum = n + 2 * N := by
          have := congrArg Multiset.sum hsplit
          rw [Multiset.sum_add, pairsMultiset_sum, hsum] at this
          have hlin : 4 * k * (k + 1) = 4 * k * k + 4 * k := by ring
          omega
        have htail'_ge : ∀ a ∈ tail', 4 * k + 4 ≤ a := hrec.2.2.1
        have htail'_ge2 : ∀ a ∈ tail', 2 ≤ a := fun a ha => by have := htail'_ge a ha; omega
        let tail := tail'.map (· - 2)
        have htail_ge : ∀ a ∈ tail, 2 * (2 * k) + 2 ≤ a := fun a ha => by
          rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
          have := htail'_ge x hx; omega
        have htail_valid : valid1 tail :=
          ⟨hasSym_map_sub (by decide : Even 2) hrec.2.1.1 htail'_ge2,
            by
              rw [Multiset.count_eq_zero.mpr (fun h => by have := htail_ge 2 h; omega)]
              exact Nat.zero_le 1,
            fun a ha => by have := htail_ge a ha; omega⟩
        have htail_cnt : tail.count (2 * (2 * k) + 2) ≤ 1 := by
          have hc := count_map_add tail 2 (4 * k + 2)
          rw [map_sub_add_cancel htail'_ge2] at hc
          rw [show 2 * (2 * k) + 2 = 4 * k + 2 by omega, ← hc]
          exact hrec.2.2.2
        have ho := valid1_oddsFrom1_add_tail (by omega : 1 ≤ 2 * k) htail_valid htail_ge htail_cnt
        have hcard : (oddsFrom1 (2 * k) + tail).card = N := by
          rw [Multiset.card_add, oddsFrom1_card, Multiset.card_map]; omega
        have hsum_eq : (oddsFrom1 (2 * k) + tail).sum = n := by
          rw [Multiset.sum_add, oddsFrom1_sum, sum_map_sub_const htail'_ge2]
          have h2c : 2 * tail'.card ≤ tail'.sum := sum_ge_mul_card htail'_ge2
          have hsq : 2 * k * (2 * k) = 4 * k * k := by ring
          omega
        have h1 : 1 ∈ oddsFrom1 (2 * k) + tail :=
          Multiset.mem_add.mpr (Or.inl (oddsFrom1_mem_iff.mpr ⟨0, by omega, rfl⟩))
        have hev : Even (oddRun1 (oddsFrom1 (2 * k) + tail)) := by
          rw [ho.2]; exact ⟨k, by omega⟩
        ⟨⟨oddsFrom1 (2 * k) + tail, ho.1, hcard, hsum_eq⟩, h1, hev⟩
      left_inv := fun ⟨⟨s, hs, hN, hsum⟩, h1, hev⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp
        have hrec := valid1_oddRun1_extract hs h1
        have hm_eq : oddRun1 s = 2 * (oddRun1 s / 2) := by
          rcases hev with ⟨r, hr⟩
          dsimp at hr
          have : oddRun1 s = 2 * r := by omega
          omega
        let tail := s - oddsFrom1 (oddRun1 s)
        have htail_ge : ∀ a ∈ tail, 2 * oddRun1 s + 2 ≤ a := hrec.2.2.2.1
        let tail' := tail.map (· + 2)
        have htail'_valid : valid3 tail' :=
          ⟨hasSym_map_add (by decide : Even 2) hrec.2.2.1.1, fun a ha => by
            rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
            have := htail_ge x hx; omega⟩
        have htail'_ge : ∀ a ∈ tail', 4 * (oddRun1 s / 2) + 4 ≤ a := fun a ha => by
          rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
          have := htail_ge x hx; omega
        have htail'_cnt : tail'.count (4 * (oddRun1 s / 2) + 4) ≤ 1 := by
          have heq : 4 * (oddRun1 s / 2) + 4 = (2 * oddRun1 s + 2) + 2 := by omega
          rw [heq, count_map_add]
          exact hrec.2.2.2.2
        have hk_eq : kRun (pairsMultiset (oddRun1 s / 2) + tail') = oddRun1 s / 2 :=
          (valid3_pairs_add_tail htail'_valid htail'_ge htail'_cnt).2
        rw [hk_eq, ← hm_eq, add_tsub_cancel_left]
        rw [map_add_sub_cancel, add_tsub_cancel_of_le hrec.2.1]
      right_inv := fun ⟨⟨t, ht, hN, hsum⟩, hk1⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp
        have hrec := valid3_kRun_extract ht
        have hk1' : 1 ≤ kRun t := hk1
        let tail' := t - pairsMultiset (kRun t)
        have htail'_ge : ∀ a ∈ tail', 4 * kRun t + 4 ≤ a := hrec.2.2.1
        have htail'_ge2 : ∀ a ∈ tail', 2 ≤ a := fun a ha => by have := htail'_ge a ha; omega
        let tail := tail'.map (· - 2)
        have htail_ge : ∀ a ∈ tail, 2 * (2 * kRun t) + 2 ≤ a := fun a ha => by
          rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
          have := htail'_ge x hx; omega
        have htail_valid : valid1 tail :=
          ⟨hasSym_map_sub (by decide : Even 2) hrec.2.1.1 htail'_ge2,
            by rw [Multiset.count_eq_zero.mpr (fun h => by have := htail_ge 2 h; omega)]; exact Nat.zero_le 1,
            fun a ha => by have := htail_ge a ha; omega⟩
        have htail_cnt : tail.count (2 * (2 * kRun t) + 2) ≤ 1 := by
          have hc := count_map_add tail 2 (4 * kRun t + 2)
          rw [map_sub_add_cancel htail'_ge2] at hc
          rw [show 2 * (2 * kRun t) + 2 = 4 * kRun t + 2 by omega, ← hc]
          exact hrec.2.2.2
        have hm_eq : oddRun1 (oddsFrom1 (2 * kRun t) + tail) = 2 * kRun t :=
          (valid1_oddsFrom1_add_tail (by omega : 1 ≤ 2 * kRun t) htail_valid htail_ge htail_cnt).2
        rw [hm_eq, show 2 * kRun t / 2 = kRun t by omega, add_tsub_cancel_left]
        rw [map_sub_add_cancel htail'_ge2, add_tsub_cancel_of_le hrec.1] }
  exact Fintype.card_congr e

private lemma card_V1_odd_eq (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Fintype.card (V1_odd N n) = Fintype.card (V3 (N - 1) (n - 1)) := by
  classical
  let e : V1_odd N n ≃ V3 (N - 1) (n - 1) :=
    { toFun := fun ⟨⟨s, hs, hN_eq, hsum⟩, h1, hodd⟩ =>
        have hrec := valid1_oddRun1_extract hs h1
        let m := oddRun1 s
        let k := (m - 1) / 2
        have hm_eq : m = 2 * k + 1 := by
          rcases hodd with ⟨r, hr⟩
          dsimp only [m, k] at *
          have hm1 : 1 ≤ oddRun1 s := hrec.1
          omega
        let tail := s - oddsFrom1 m
        have hsplit : s = oddsFrom1 m + tail := (add_tsub_cancel_of_le hrec.2.1).symm
        have hcard_tail : m + tail.card = N := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, oddsFrom1_card, hN_eq] at this
          exact this.symm
        have hsum_tail : m * m + tail.sum = n := by
          have := congrArg Multiset.sum hsplit
          rw [Multiset.sum_add, oddsFrom1_sum, hsum] at this
          exact this.symm
        have htail_ge : ∀ a ∈ tail, 4 * k + 4 ≤ a := fun a ha => by
          have := hrec.2.2.2.1 a ha; omega
        have htail_valid3 : valid3 tail :=
          ⟨hrec.2.2.1.1, fun a ha => by have := htail_ge a ha; omega⟩
        have htail_cnt : tail.count (4 * k + 4) ≤ 1 := by
          rw [show 4 * k + 4 = 2 * m + 2 by omega]
          exact hrec.2.2.2.2
        have hp := valid3_pairs_add_tail htail_valid3 htail_ge htail_cnt
        have hcard' : (pairsMultiset k + tail).card = N - 1 := by
          rw [Multiset.card_add, pairsMultiset_card]; omega
        have hsum' : (pairsMultiset k + tail).sum = n - 1 := by
          rw [Multiset.sum_add, pairsMultiset_sum]
          have hmk : m * m = 4 * k * (k + 1) + 1 := by rw [hm_eq]; ring
          omega
        ⟨pairsMultiset k + tail, hp.1, hcard', hsum'⟩
      invFun := fun ⟨t, ht, hN_eq, hsum⟩ =>
        have hrec := valid3_kRun_extract ht
        let k := kRun t
        let tail := t - pairsMultiset k
        have hsplit : t = pairsMultiset k + tail := (add_tsub_cancel_of_le hrec.1).symm
        have hcard_tail : 2 * k + tail.card = N - 1 := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, pairsMultiset_card, hN_eq] at this
          exact this.symm
        have hsum_tail : 4 * k * (k + 1) + tail.sum = n - 1 := by
          have := congrArg Multiset.sum hsplit
          rw [Multiset.sum_add, pairsMultiset_sum, hsum] at this
          exact this.symm
        have htail_ge : ∀ a ∈ tail, 2 * (2 * k + 1) + 2 ≤ a := fun a ha => by
          have := hrec.2.2.1 a ha; omega
        have htail_valid1 : valid1 tail := valid1_of_valid3 hrec.2.1
        have htail_cnt : tail.count (2 * (2 * k + 1) + 2) ≤ 1 := by
          rw [show 2 * (2 * k + 1) + 2 = 4 * k + 4 by omega]
          exact hrec.2.2.2
        have ho := valid1_oddsFrom1_add_tail (by omega : 1 ≤ 2 * k + 1) htail_valid1 htail_ge htail_cnt
        have hcard : (oddsFrom1 (2 * k + 1) + tail).card = N := by
          rw [Multiset.card_add, oddsFrom1_card]; omega
        have hsum_eq : (oddsFrom1 (2 * k + 1) + tail).sum = n := by
          rw [Multiset.sum_add, oddsFrom1_sum]
          have hmk : (2 * k + 1) * (2 * k + 1) = 4 * k * (k + 1) + 1 := by ring
          omega
        have h1 : 1 ∈ oddsFrom1 (2 * k + 1) + tail :=
          Multiset.mem_add.mpr (Or.inl (oddsFrom1_mem_iff.mpr ⟨0, by omega, rfl⟩))
        have hodd : Odd (oddRun1 (oddsFrom1 (2 * k + 1) + tail)) := by
          rw [ho.2]; exact ⟨k, rfl⟩
        ⟨⟨oddsFrom1 (2 * k + 1) + tail, ho.1, hcard, hsum_eq⟩, h1, hodd⟩
      left_inv := fun ⟨⟨s, hs, hN_eq, hsum⟩, h1, hodd⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        dsimp
        have hrec := valid1_oddRun1_extract hs h1
        have hm_eq : oddRun1 s = 2 * ((oddRun1 s - 1) / 2) + 1 := by
          rcases hodd with ⟨r, hr⟩
          have hm1 : 1 ≤ oddRun1 s := hrec.1
          have : oddRun1 s = 2 * r + 1 := by omega
          omega
        let tail := s - oddsFrom1 (oddRun1 s)
        have htail_ge : ∀ a ∈ tail, 4 * ((oddRun1 s - 1) / 2) + 4 ≤ a := fun a ha => by
          have := hrec.2.2.2.1 a ha; omega
        have htail_valid3 : valid3 tail :=
          ⟨hrec.2.2.1.1, fun a ha => by have := htail_ge a ha; omega⟩
        have htail_cnt : tail.count (4 * ((oddRun1 s - 1) / 2) + 4) ≤ 1 := by
          rw [show 4 * ((oddRun1 s - 1) / 2) + 4 = 2 * oddRun1 s + 2 by omega]
          exact hrec.2.2.2.2
        have hk_eq : kRun (pairsMultiset ((oddRun1 s - 1) / 2) + tail) = (oddRun1 s - 1) / 2 :=
          (valid3_pairs_add_tail htail_valid3 htail_ge htail_cnt).2
        rw [hk_eq, ← hm_eq, add_tsub_cancel_left, add_tsub_cancel_of_le hrec.2.1]
      right_inv := fun ⟨t, ht, hN_eq, hsum⟩ => by
        refine Subtype.ext ?_
        dsimp
        have hrec := valid3_kRun_extract ht
        let tail := t - pairsMultiset (kRun t)
        have htail_ge : ∀ a ∈ tail, 2 * (2 * kRun t + 1) + 2 ≤ a := fun a ha => by
          have := hrec.2.2.1 a ha; omega
        have htail_cnt : tail.count (2 * (2 * kRun t + 1) + 2) ≤ 1 := by
          rw [show 2 * (2 * kRun t + 1) + 2 = 4 * kRun t + 4 by omega]
          exact hrec.2.2.2
        have hm_eq : oddRun1 (oddsFrom1 (2 * kRun t + 1) + tail) = 2 * kRun t + 1 :=
          (valid1_oddsFrom1_add_tail (by omega : 1 ≤ 2 * kRun t + 1)
            (valid1_of_valid3 hrec.2.1) htail_ge htail_cnt).2
        rw [hm_eq, show (2 * kRun t + 1 - 1) / 2 = kRun t by omega,
          add_tsub_cancel_left, add_tsub_cancel_of_le hrec.1] }
  exact Fintype.card_congr e

private lemma card_V1_eq_V3 (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Fintype.card (V1 N n) =
      Fintype.card (V3 N (n + 2 * N)) + Fintype.card (V3 (N - 1) (n - 1)) := by
  rw [card_V1_split, card_V1_no1_eq, card_V1_even_eq, card_V1_odd_eq N n hN hn,
    ← card_V3_split_kRun]

private lemma card_V3_eq_zero_of_lt_4N {N d : ℕ} (h : d < 4 * N) :
    Fintype.card (V3 N d) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨s, hs, hN, hsum⟩ => ?_⟩
  have hg := sum_ge_mul_card hs.2
  simp only [hN, hsum] at hg
  omega

private lemma S1_coeff_link (N : ℕ) (hN : 1 ≤ N) :
    X ^ (2 * N) * S1_coeff N = S3_coeff N + X ^ (2 * N + 1) * S3_coeff (N - 1) := by
  refine PowerSeries.ext fun d => ?_
  rw [map_add, coeff_X_pow_mul_QOmega, coeff_X_pow_mul_QOmega, coeff_S3_coeff]
  by_cases hlt : d < 2 * N
  · have hlt1 : ¬ 2 * N ≤ d := by omega
    have hlt2 : ¬ 2 * N + 1 ≤ d := by omega
    rw [if_neg hlt1, if_neg hlt2, card_V3_eq_zero_of_lt_4N (by omega), Nat.cast_zero, add_zero]
  · have hle : 2 * N ≤ d := by omega
    rw [if_pos hle, coeff_S1_coeff]
    by_cases hd0 : d = 2 * N
    · subst hd0
      have hnd : ¬ 2 * N + 1 ≤ 2 * N := by omega
      have hV1_0 : Fintype.card (V1 N 0) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨s, hs, hcard, hsum⟩ => ?_⟩
        have hg := sum_ge_mul_card hs.2.2
        simp only [one_mul, hcard, hsum] at hg
        omega
      rw [Nat.sub_self, hV1_0, if_neg hnd, card_V3_eq_zero_of_lt_4N (by omega), Nat.cast_zero, add_zero]
    · have hle1 : 2 * N + 1 ≤ d := by omega
      rw [if_pos hle1, coeff_S3_coeff]
      let n := d - 2 * N
      have hn : 1 ≤ n := by omega
      have hd_eq : d = n + 2 * N := by omega
      have hd1_eq : d - (2 * N + 1) = n - 1 := by omega
      rw [hd1_eq]
      change (Fintype.card (V1 N n) : QOmega) = _
      rw [card_V1_eq_V3 N n hN hn, ← hd_eq, Nat.cast_add]

private lemma S1_coeff_eq_A1 (N : ℕ) : S1_coeff N = A1 N := by
  cases N with
  | zero => exact S1_coeff_zero.trans A1_zero.symm
  | succ m =>
    have hpow : X ^ (2 * (m + 1)) * S1_coeff (m + 1) = X ^ (2 * (m + 1)) * A1 (m + 1) := by
      rw [S1_coeff_link (m + 1) (by omega), A1_link (m + 1) (by omega),
        show m + 1 - 1 = m by omega, S3_coeff_eq_A3 (m + 1), S3_coeff_eq_A3 m]
    refine PowerSeries.ext fun n => ?_
    have hc := congrArg (PowerSeries.coeff (n + 2 * (m + 1))) hpow
    rw [coeff_X_pow_mul_QOmega, coeff_X_pow_mul_QOmega,
      if_pos (Nat.le_add_left _ _), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel] at hc
    exact hc

private theorem tsum_S1_coeff : (∑' N : ℕ, S1_coeff N) = F1 := by
  unfold F1
  refine tsum_congr fun N => S1_coeff_eq_A1 N

end Block4b_H1

section Block5_Bridge

private lemma card_V3_eq_zero_of_lt {N n : ℕ} (h : n < N) : Fintype.card (V3 N n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨s, hs, hN, hsum⟩ => ?_⟩
  have h1 : ∀ a ∈ s, 1 ≤ a := fun a ha => by have := hs.2 a ha; omega
  have hg := sum_ge_mul_card h1
  simp only [one_mul, hN, hsum] at hg
  omega

private lemma order_ge_S3_coeff (N : ℕ) : (N : ENat) ≤ (S3_coeff N).order := by
  apply le_order_of_forall_coeff_zero
  intro d hd
  rw [coeff_S3_coeff, card_V3_eq_zero_of_lt hd, Nat.cast_zero]

private lemma summable_S3_coeff : Summable S3_coeff := by
  have h : S3_coeff = A3 := funext S3_coeff_eq_A3
  rw [h]
  exact summable_A3

private noncomputable def geom (a : ℕ) : QOmega⟦X⟧ :=
  PowerSeries.mk fun m => if a ∣ m then 1 else 0

private lemma coeff_geom (a m : ℕ) : (geom a).coeff m = if a ∣ m then 1 else 0 := by
  simp [geom]

private lemma one_sub_X_pow_mul_geom {a : ℕ} (ha : 0 < a) :
    (1 - X ^ a : QOmega⟦X⟧) * geom a = 1 := by
  refine PowerSeries.ext fun m => ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_X_pow_mul_QOmega, coeff_geom, coeff_geom]
  cases m with
  | zero =>
    have hna : ¬ a ≤ 0 := by omega
    simp [hna]
  | succ k =>
    by_cases hle : a ≤ k + 1
    · have hiff : a ∣ k + 1 ↔ a ∣ k + 1 - a := by
        constructor
        · rintro ⟨q, hq⟩
          cases q with
          | zero => omega
          | succ q' => refine ⟨q', ?_⟩; rw [Nat.mul_succ] at hq; omega
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩; rw [Nat.mul_succ]; omega
      simp only [hle, ↓reduceIte]
      split_ifs with h1 h2 <;> simp_all
    · have hnd : ¬ a ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
      simp [hle, hnd]

private lemma multiset_split_count (s : Multiset ℕ) (b : ℕ) :
    s = Multiset.replicate (s.count b) b + s.filter (· ≠ b) := by
  refine Multiset.ext.mpr fun x => ?_
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hx : x = b
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private lemma prod_partition_sigma_ext {S : Finset (ℕ × ℕ)} {P : ℕ → Prop}
    {x₁ x₂ : ↥S} (hx : x₁.1 = x₂.1)
    {q₁ : {q : Nat.Partition x₁.1.2 // ∀ a ∈ q.parts, P a}}
    {q₂ : {q : Nat.Partition x₂.1.2 // ∀ a ∈ q.parts, P a}}
    (hq : q₁.1.parts = q₂.1.parts) :
    (⟨x₁, q₁⟩ : Σ x : ↥S, {q : Nat.Partition x.1.2 // ∀ a ∈ q.parts, P a}) = ⟨x₂, q₂⟩ := by
  have hx' : x₁ = x₂ := Subtype.ext hx
  subst hx'
  rcases q₁ with ⟨⟨p₁, _, _⟩, _⟩
  rcases q₂ with ⟨⟨p₂, _, _⟩, _⟩
  dsimp at hq
  subst hq
  rfl

private lemma partition_ext {k : ℕ} {p₁ p₂ : Nat.Partition k} (h : p₁.parts = p₂.parts) :
    p₁ = p₂ := by
  rcases p₁; rcases p₂; dsimp at h; subst h; rfl

private lemma coeff_prod_geom (s : Finset ℕ) (hs : 0 ∉ s) (k : ℕ) :
    (∏ a ∈ s, geom a).coeff k =
      by classical exact (Fintype.card {p : Nat.Partition k // ∀ a ∈ p.parts, a ∈ s} : QOmega) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    cases k with
    | zero =>
      have hcard : Fintype.card {p : Nat.Partition 0 // ∀ a ∈ p.parts, a ∈ (∅ : Finset ℕ)} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨0, fun h => by simp at h, rfl⟩, fun a h => by simp at h⟩, ?_⟩
        rintro ⟨⟨parts, _, hsum⟩, _⟩
        have h0 : parts = 0 := Multiset.sum_eq_zero_iff.mp hsum |> fun h =>
          Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => by
            have := h a ha
            have := ‹∀ {i}, i ∈ parts → 0 < i› ha
            omega
        subst h0; rfl
      rw [hcard, Nat.cast_one]
      simp
    | succ m =>
      have hcard : Fintype.card {p : Nat.Partition (m + 1) // ∀ a ∈ p.parts, a ∈ (∅ : Finset ℕ)} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨p, hp⟩ => ?_⟩
        have he : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => by
          simpa using hp a ha
        have hsum := p.parts_sum
        rw [he, Multiset.sum_zero] at hsum
        omega
      rw [hcard, Nat.cast_zero]
      simp
  | @insert b t hbt ih =>
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 => hs (hb0 ▸ Finset.mem_insert_self b t)
    have ht_zero : 0 ∉ t := fun h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hbt, PowerSeries.coeff_mul]
    let S := (Finset.HasAntidiagonal.antidiagonal k).filter (fun pq => b ∣ pq.1)
    have hsum_eq : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          (geom b).coeff x.1 * (∏ a ∈ t, geom a).coeff x.2) =
        ∑ x ∈ S, (∏ a ∈ t, geom a).coeff x.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coeff_geom]
      split_ifs <;> simp
    rw [hsum_eq]
    have hih : ∀ x ∈ S, (∏ a ∈ t, geom a).coeff x.2 =
          (Fintype.card {q : Nat.Partition x.2 // ∀ a ∈ q.parts, a ∈ t} : QOmega) :=
      fun x _ => ih ht_zero x.2
    rw [Finset.sum_congr rfl hih, ← Nat.cast_sum]
    congr 1
    let e : {p : Nat.Partition k // ∀ a ∈ p.parts, a ∈ insert b t} ≃
        Σ x : ↥S, {q : Nat.Partition x.1.2 // ∀ a ∈ q.parts, a ∈ t} :=
      { toFun := fun ⟨p, hp⟩ =>
          let c := p.parts.count b
          let u := p.parts.filter (· ≠ b)
          have hsp := multiset_split_count p.parts b
          have hsum_sp : c * b + u.sum = k := by
            have := congrArg Multiset.sum hsp
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at this
            exact this.symm
          ⟨⟨(c * b, u.sum), Finset.mem_filter.mpr
              ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_sp, dvd_mul_left b c⟩⟩,
            ⟨⟨u, fun {i} hi => p.parts_pos (Multiset.mem_of_le (Multiset.filter_le _ _) hi), rfl⟩,
              fun a ha => by
                have hmem := Multiset.mem_filter.mp ha
                rcases Finset.mem_insert.mp (hp a hmem.1) with rfl | hat
                · exact absurd rfl hmem.2
                · exact hat⟩⟩
        invFun := fun ⟨⟨⟨m₁, m₂⟩, hm⟩, ⟨q, hq⟩⟩ =>
          have hm_mem := Finset.mem_filter.mp hm
          have hm_add : m₁ + m₂ = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hm_mem.1
          have hm_dvd : b ∣ m₁ := hm_mem.2
          let c := m₁ / b
          have hcb : c * b = m₁ := Nat.div_mul_cancel hm_dvd
          ⟨⟨Multiset.replicate c b + q.parts,
            fun {i} hi => by
              rcases Multiset.mem_add.mp hi with hir | hiq
              · rw [Multiset.mem_replicate] at hir; omega
              · exact q.parts_pos hiq,
            by
              rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcb, q.parts_sum, hm_add]⟩,
            fun a ha => by
              rcases Multiset.mem_add.mp ha with har | haq
              · rw [Multiset.mem_replicate] at har; rw [har.2]; exact Finset.mem_insert_self b t
              · exact Finset.mem_insert_of_mem (hq a haq)⟩
        left_inv := fun ⟨p, hp⟩ => by
          refine Subtype.ext (partition_ext ?_)
          rcases p with ⟨parts, _, _⟩
          dsimp
          rw [Nat.mul_div_cancel _ hb_pos]
          exact (multiset_split_count parts b).symm
        right_inv := fun ⟨⟨⟨m₁, m₂⟩, hm⟩, ⟨q, hq⟩⟩ => by
          have hm_mem := Finset.mem_filter.mp hm
          have hm_dvd : b ∣ m₁ := hm_mem.2
          have hb_not_q : b ∉ q.parts := fun h => hbt (hq b h)
          have hcnt : (Multiset.replicate (m₁ / b) b + q.parts).count b = m₁ / b := by
            rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
              Multiset.count_eq_zero.mpr hb_not_q, add_zero]
          have hcb : (Multiset.replicate (m₁ / b) b + q.parts).count b * b = m₁ := by
            rw [hcnt, Nat.div_mul_cancel hm_dvd]
          have hflt : (Multiset.replicate (m₁ / b) b + q.parts).filter (· ≠ b) = q.parts := by
            rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun a ha => by
                rw [Multiset.mem_replicate] at ha; simp [ha.2]),
              zero_add, Multiset.filter_eq_self.mpr (fun a ha hne => by
                subst hne; exact hb_not_q ha)]
          have hsum_q : ((Multiset.replicate (m₁ / b) b + q.parts).filter (· ≠ b)).sum = m₂ := by
            rw [hflt, q.parts_sum]
          dsimp
          exact prod_partition_sigma_ext (S := S) (P := (· ∈ t))
            (Prod.ext hcb hsum_q) (by simpa using hflt) }
    rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach, Finset.sum_attach
      (s := S)
      (f := fun x => Fintype.card {q : Nat.Partition x.2 // ∀ a ∈ q.parts, a ∈ t})]

private lemma coeff_mul_eq_of_le {f₁ f₂ g₁ g₂ : QOmega⟦X⟧} {N : ℕ}
    (hf : ∀ k ≤ N, f₁.coeff k = f₂.coeff k)
    (hg : ∀ k ≤ N, g₁.coeff k = g₂.coeff k) :
    ∀ k ≤ N, (f₁ * g₁).coeff k = (f₂ * g₂).coeff k := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hpq' : pq.1 + pq.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  rw [hf pq.1 (by omega), hg pq.2 (by omega)]

private lemma card_V1_eq_zero_of_lt {N n : ℕ} (h : n < N) : Fintype.card (V1 N n) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨s, hs, hN, hsum⟩ => ?_⟩
  have hg := sum_ge_mul_card hs.2.2
  simp only [one_mul, hN, hsum] at hg
  omega

private lemma order_ge_S1_coeff (N : ℕ) : (N : ENat) ≤ (S1_coeff N).order := by
  apply le_order_of_forall_coeff_zero
  intro d hd
  rw [coeff_S1_coeff, card_V1_eq_zero_of_lt hd, Nat.cast_zero]

private lemma summable_S1_coeff : Summable S1_coeff := by
  have h : S1_coeff = A1 := funext S1_coeff_eq_A1
  rw [h]
  exact summable_A1

private lemma F1_coeff_eq_sum_V1 (n : ℕ) :
    F1.coeff n = ∑ N ∈ Finset.range (n + 1), (Fintype.card (V1 N n) : QOmega) := by
  rw [← tsum_S1_coeff]
  rw [tsum_coeff_eq_sum_of_order_gt summable_S1_coeff n (n + 1) fun s hs =>
    (show (n : ENat) < (s : ENat) by exact_mod_cast (by omega : n < s)).trans_le (order_ge_S1_coeff s)]
  simp only [coeff_S1_coeff]

private lemma countPartitions_sumCond1_eq_sum_V1 (n : ℕ) :
    OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.sumCond1 =
      ∑ N ∈ Finset.range (n + 1), Fintype.card (V1 N n) := by
  classical
  unfold OMA.S_arxiv_1803_02515.countPartitions
  let e : {p : Nat.Partition n // OMA.S_arxiv_1803_02515.sumCond1 p} ≃
      Σ N : Fin (n + 1), V1 N.1 n :=
    { toFun := fun ⟨p, hp⟩ =>
        have hge : ∀ a ∈ p.parts, 1 ≤ a := fun a ha => p.parts_pos ha
        have hle : p.parts.card ≤ n := by
          have hg := sum_ge_mul_card hge
          simpa [p.parts_sum] using hg
        ⟨⟨p.parts.card, by omega⟩, ⟨p.parts, ⟨hp.1, hp.2, hge⟩, rfl, p.parts_sum⟩⟩
      invFun := fun ⟨_, ⟨s, hs, _, hsum⟩⟩ =>
        ⟨⟨s, fun {i} hi => hs.2.2 i hi, hsum⟩, ⟨hs.1, hs.2.1⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨M, hM⟩, ⟨s, hs, hN, hsum⟩⟩ => by
        dsimp at hN ⊢
        cases hN
        rfl }
  have hc := (Fintype.card_congr e).trans
    (Fintype.card_sigma.trans (Fin.sum_univ_eq_sum_range (fun N => Fintype.card (V1 N n)) (n + 1)))
  convert hc

private lemma F1_coeff_eq_sumCond1 (n : ℕ) :
    F1.coeff n = (OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.sumCond1 : QOmega) := by
  rw [F1_coeff_eq_sum_V1, countPartitions_sumCond1_eq_sum_V1, Nat.cast_sum]

private noncomputable def P1_gen : QOmega⟦X⟧ :=
  PowerSeries.mk fun n => (OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.prodCond1 : QOmega)

private lemma coeff_P1_gen (n : ℕ) :
    P1_gen.coeff n = (OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.prodCond1 : QOmega) := by
  simp [P1_gen]

private def S_mod12_H1 (M : ℕ) : Finset ℕ :=
  (Finset.range (12 * M)).filter (fun a => a % 12 ∈ ({1, 4, 6, 8, 11} : Finset ℕ))

private lemma zero_not_mem_S_mod12_H1 (M : ℕ) : 0 ∉ S_mod12_H1 M := by
  simp [S_mod12_H1]

private lemma S_mod12_H1_succ (M : ℕ) :
    S_mod12_H1 (M + 1) =
      insert (12 * M + 1) (insert (12 * M + 4) (insert (12 * M + 6)
        (insert (12 * M + 8) (insert (12 * M + 11) (S_mod12_H1 M))))) := by
  refine Finset.ext fun a => ?_
  simp only [S_mod12_H1, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ha, hmod⟩
    by_cases hlt : a < 12 * M
    · right; right; right; right; right; exact ⟨hlt, hmod⟩
    · have hmod' : a % 12 = 1 ∨ a % 12 = 4 ∨ a % 12 = 6 ∨ a % 12 = 8 ∨ a % 12 = 11 := by
        simpa using hmod
      have heq : a % 12 = a - 12 * M := by omega
      omega
  · intro ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | ⟨hlt, hmod⟩
    · exact ⟨by omega, by simp [Nat.add_mod]⟩
    · exact ⟨by omega, by simp [Nat.add_mod]⟩
    · exact ⟨by omega, by simp [Nat.add_mod]⟩
    · exact ⟨by omega, by simp [Nat.add_mod]⟩
    · exact ⟨by omega, by simp [Nat.add_mod]⟩
    · exact ⟨by omega, hmod⟩

private lemma prod_one_sub_S_mod12_H1 (M : ℕ) :
    (∏ a ∈ S_mod12_H1 M, (1 - X ^ a : QOmega⟦X⟧)) =
      qPoch X (X ^ 12) M * qPoch (X ^ 4) (X ^ 12) M *
        qPoch (X ^ 6) (X ^ 12) M * qPoch (X ^ 8) (X ^ 12) M * qPoch (X ^ 11) (X ^ 12) M := by
  induction M with
  | zero => simp [S_mod12_H1, qPoch_zero]
  | succ m ih =>
    rw [S_mod12_H1_succ]
    have hlt_S : ∀ x ∈ S_mod12_H1 m, x < 12 * m := fun x hx =>
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    have h1 : 12 * m + 1 ∉ insert (12 * m + 4) (insert (12 * m + 6)
        (insert (12 * m + 8) (insert (12 * m + 11) (S_mod12_H1 m)))) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨by omega, by omega, by omega, by omega, fun h => by have := hlt_S _ h; omega⟩
    have h4 : 12 * m + 4 ∉ insert (12 * m + 6)
        (insert (12 * m + 8) (insert (12 * m + 11) (S_mod12_H1 m))) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨by omega, by omega, by omega, fun h => by have := hlt_S _ h; omega⟩
    have h6 : 12 * m + 6 ∉ insert (12 * m + 8) (insert (12 * m + 11) (S_mod12_H1 m)) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨by omega, by omega, fun h => by have := hlt_S _ h; omega⟩
    have h8 : 12 * m + 8 ∉ insert (12 * m + 11) (S_mod12_H1 m) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨by omega, fun h => by have := hlt_S _ h; omega⟩
    have h11 : 12 * m + 11 ∉ S_mod12_H1 m := fun h => by have := hlt_S _ h; omega
    rw [Finset.prod_insert h1, Finset.prod_insert h4, Finset.prod_insert h6,
      Finset.prod_insert h8, Finset.prod_insert h11, ih]
    rw [qPoch_succ, qPoch_succ, qPoch_succ, qPoch_succ, qPoch_succ]
    have hpow : ∀ r : ℕ, (X ^ r : QOmega⟦X⟧) * (X ^ 12) ^ m = X ^ (12 * m + r) := fun r => by
      rw [← pow_mul, ← pow_add, add_comm r]
    have hpow1 : (X : QOmega⟦X⟧) * (X ^ 12) ^ m = X ^ (12 * m + 1) := by
      simpa only [pow_one] using hpow 1
    rw [hpow1, hpow 4, hpow 6, hpow 8, hpow 11]
    have hassoc : ∀ q1 q4 q6 q8 q11 p1 p4 p6 p8 p11 : QOmega⟦X⟧,
        q1 * (q4 * (q6 * (q8 * (q11 * (p1 * p4 * p6 * p8 * p11))))) =
          (p1 * q1) * (p4 * q4) * (p6 * q6) * (p8 * q8) * (p11 * q11) :=
      fun _ _ _ _ _ _ _ _ _ _ => by ring
    exact hassoc _ _ _ _ _ _ _ _ _ _

private lemma P1_prod_coeff_eq_S_mod12_H1 (n : ℕ) :
    ∀ k ≤ n, P1_prod.coeff k = (∏ a ∈ S_mod12_H1 (n + 1), (1 - X ^ a : QOmega⟦X⟧)).coeff k := by
  rw [prod_one_sub_S_mod12_H1 (n + 1)]
  have hQ12 : (X ^ 12 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have h1 : ∀ k ≤ n, (qPochInf (X : QOmega⟦X⟧) (X ^ 12)).coeff k =
      (qPoch X (X ^ 12) (n + 1)).coeff k := fun k hk => qPochInf_coeff_eq_qPoch_of_le _ _ hQ12 hk
  have h4 : ∀ k ≤ n, (qPochInf (X ^ 4 : QOmega⟦X⟧) (X ^ 12)).coeff k =
      (qPoch (X ^ 4) (X ^ 12) (n + 1)).coeff k := fun k hk => qPochInf_coeff_eq_qPoch_of_le _ _ hQ12 hk
  have h6 : ∀ k ≤ n, (qPochInf (X ^ 6 : QOmega⟦X⟧) (X ^ 12)).coeff k =
      (qPoch (X ^ 6) (X ^ 12) (n + 1)).coeff k := fun k hk => qPochInf_coeff_eq_qPoch_of_le _ _ hQ12 hk
  have h8 : ∀ k ≤ n, (qPochInf (X ^ 8 : QOmega⟦X⟧) (X ^ 12)).coeff k =
      (qPoch (X ^ 8) (X ^ 12) (n + 1)).coeff k := fun k hk => qPochInf_coeff_eq_qPoch_of_le _ _ hQ12 hk
  have h11 : ∀ k ≤ n, (qPochInf (X ^ 11 : QOmega⟦X⟧) (X ^ 12)).coeff k =
      (qPoch (X ^ 11) (X ^ 12) (n + 1)).coeff k := fun k hk => qPochInf_coeff_eq_qPoch_of_le _ _ hQ12 hk
  unfold P1_prod
  exact coeff_mul_eq_of_le (coeff_mul_eq_of_le (coeff_mul_eq_of_le (coeff_mul_eq_of_le h1 h4) h6) h8) h11

private lemma P1_gen_coeff_eq_S_mod12_H1 (n : ℕ) :
    ∀ k ≤ n, P1_gen.coeff k = (∏ a ∈ S_mod12_H1 (n + 1), geom a).coeff k := by
  intro k hk
  rw [coeff_P1_gen, coeff_prod_geom _ (zero_not_mem_S_mod12_H1 (n + 1)) k]
  congr 1
  classical
  unfold OMA.S_arxiv_1803_02515.countPartitions OMA.S_arxiv_1803_02515.prodCond1
  let e : {p : Nat.Partition k // ∀ a ∈ p.parts, a % 12 ∈ ({1, 4, 6, 8, 11} : Finset ℕ)} ≃
      {p : Nat.Partition k // ∀ a ∈ p.parts, a ∈ S_mod12_H1 (n + 1)} :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, fun a ha => by
        have hle : a ≤ k := by
          have hs := Multiset.le_sum_of_mem ha
          rwa [p.parts_sum] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp a ha⟩⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, fun a ha => (Finset.mem_filter.mp (hp a ha)).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  convert Fintype.card_congr e

private lemma P1_prod_mul_gen : P1_prod * P1_gen = 1 := by
  refine PowerSeries.ext fun n => ?_
  have hc := coeff_mul_eq_of_le (P1_prod_coeff_eq_S_mod12_H1 n) (P1_gen_coeff_eq_S_mod12_H1 n) n le_rfl
  rw [hc]
  have hprod : (∏ a ∈ S_mod12_H1 (n + 1), (1 - X ^ a : QOmega⟦X⟧)) *
      (∏ a ∈ S_mod12_H1 (n + 1), geom a) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a ha => ?_
    refine one_sub_X_pow_mul_geom ?_
    have hne : a ≠ 0 := fun h => zero_not_mem_S_mod12_H1 (n + 1) (h ▸ ha)
    omega
  rw [hprod]

private lemma P1_prod_constantCoeff_ne_zero : P1_prod.constantCoeff ≠ 0 := by
  have hQ12 : (X ^ 12 : QOmega⟦X⟧).constantCoeff = 0 := by simp
  have hne : ∀ r : ℕ, 1 ≤ r → (qPochInf (X ^ r : QOmega⟦X⟧) (X ^ 12)).constantCoeff ≠ 0 := by
    intro r hr
    refine constantCoeff_qPochInf_ne_zero hQ12 ?_
    cases r with
    | zero => omega
    | succ k => simp
  have h1 : (qPochInf (X : QOmega⟦X⟧) (X ^ 12)).constantCoeff ≠ 0 := by
    simpa only [pow_one] using hne 1 (by omega)
  unfold P1_prod
  simp only [map_mul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (hne 4 (by omega)))
    (hne 6 (by omega))) (hne 8 (by omega))) (hne 11 (by omega))

private theorem F1_eq_P1_gen : F1 = P1_gen := by
  have h1 := congrArg (psInv P1_prod * ·) F1_prod_eq_one
  have h2 := congrArg (psInv P1_prod * ·) P1_prod_mul_gen
  simp only [← mul_assoc, mul_psInv_cancel P1_prod_constantCoeff_ne_zero, one_mul] at h1 h2
  rw [h1, h2]

end Block5_Bridge

end FormalQSeries

theorem OMA.solution : OMA.R_arxiv_1803_02515_R1.H1 := by
  intro n
  have hc := congrArg (PowerSeries.coeff (R := QOmega) n) F1_eq_P1_gen
  rw [F1_coeff_eq_sumCond1, coeff_P1_gen] at hc
  have hre := congrArg QOmega.re hc
  change (OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.sumCond1 : ℚ) =
    (OMA.S_arxiv_1803_02515.countPartitions n OMA.S_arxiv_1803_02515.prodCond1 : ℚ) at hre
  exact_mod_cast hre
