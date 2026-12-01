import OMAStatements.S_mo_117563
import Mathlib

open OMA.S_mo_117563 SkewPolynomial

noncomputable section

private theorem shiftLow {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p : SkewPolynomial R) {j k : ℕ} (h : j < k) : (p * X ^ k).coeff j = 0 := by
  induction p using SkewPolynomial.induction with
  | h0 => simp [coeff_zero]
  | ha n r q _ _ ih =>
    rw [add_mul, coeff_add, monomial_mul_X_pow, coeff_monomial, if_neg (by omega), ih, add_zero]

private theorem shiftAt {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p : SkewPolynomial R) (j k : ℕ) : (p * X ^ k).coeff (j+k) = p.coeff j := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha n r q _ _ ih => simp only [add_mul, coeff_add, monomial_mul_X_pow, coeff_monomial, Nat.add_right_cancel_iff, ih]

private theorem blocks {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (a p : ℕ → SkewPolynomial R) (ha : ∀ i, a i ≠ 0) (k : ℕ → ℕ)
    (hk : ∀ i j, j ∈ (a i).support → j < k i) (hk' : ∀ i, 0 < k i)
    (hp : ∀ i, p i = a i + p (i+1) * X ^ k i) : False := by
  have big (n : ℕ) : ∀ i, ∃ j, n ≤ j ∧ (p i).coeff j ≠ 0 := by
    induction n with
    | zero =>
      intro i
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => ha i (support_eq_empty.mp h))
      refine ⟨j, Nat.zero_le _, ?_⟩
      rw [hp i, coeff_add, shiftLow _ (hk i j hj), add_zero]
      exact mem_support_iff.mp hj
    | succ n ih =>
      intro i
      obtain ⟨j,hj,hc⟩ := ih (i+1)
      refine ⟨j+k i, by have := hk' i; omega, ?_⟩
      have hz : j+k i ∉ (a i).support := fun h => by have := hk i _ h; omega
      rw [hp i, coeff_add, notMem_support_iff.mp hz, zero_add, shiftAt]
      exact hc
  obtain ⟨j,hj,hc⟩ := big ((p 0).support.sup id + 1) 0
  have h : j ≤ (p 0).support.sup id := Finset.le_sup (f := id) (mem_support_iff.mpr hc)
  omega

private def approxFam {A : Type*} [Ring A] (a b : ℕ → A) : ℕ → ℕ → A
  | 0, _ => 0
  | d+1, i => a i + approxFam a b d (i+1) * b i

private theorem completeRec {S : Type*} [Ring S] [MulSemiringAction (Multiplicative ℕ) S]
    (a b : ℕ → SkewPowerSeries S) (ha : ∀ i n, n ≤ i → (a i).val n = 0) :
    ∃ p : ℕ → SkewPowerSeries S, ∀ i, p i = a i + p (i+1) * b i := by
  let f := approxFam a b
  have z (d i n : ℕ) (h : n ≤ i) : (f d i).val n = 0 := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      change (a i).val n + (f d (i+1)).val n * (b i).val n = 0
      rw [ha i n h, ih _ (by omega), zero_mul, zero_add]
  have stab (d t i n : ℕ) (h : n ≤ i+d) : (f (t+d) i).val n = (f d i).val n := by
    induction d generalizing i with
    | zero => simpa [f, approxFam] using z t i n (by omega)
    | succ d ih =>
      change (a i).val n + (f (t+d) (i+1)).val n * (b i).val n = (a i).val n + (f d (i+1)).val n * (b i).val n
      rw [ih _ (by omega)]
  let p (i : ℕ) : SkewPowerSeries S := ⟨fun n => (f n i).val n, by
    intro m n h
    rw [(f n i).property m n h]
    simpa [Nat.sub_add_cancel h] using stab m (n-m) i m (by omega)⟩
  refine ⟨p, fun i => Subtype.ext (funext fun n => ?_)⟩
  change (f n i).val n = (f (n+1) i).val n
  simpa [Nat.add_comm 1 n] using (stab n 1 i n (by omega)).symm

private theorem impossible {R S : Type*} [Ring R] [Ring S] [Nontrivial S]
    [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]
    (e : SkewPolynomial R ≃+* SkewPowerSeries S) : False := by
  let a (i : ℕ) : SkewPowerSeries S := ⟨fun n => Ideal.Quotient.mk (truncationIdeal S n) (X ^ i), by intro m n h; rfl⟩
  have ha (i : ℕ) : a i ≠ 0 := by
    intro h
    have hz := congrArg (fun x : SkewPowerSeries S => x.val (i+1)) h
    change Ideal.Quotient.mk (truncationIdeal S (i+1)) (X ^ i) = 0 at hz
    have hm : X ^ i ∈ truncationIdeal S (i+1) := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton'.mp hm
    have hc := shiftLow q (j := i) (k := i+1) (by omega)
    rw [hq, X_pow_eq_monomial, coeff_monomial, if_pos rfl] at hc
    exact one_ne_zero hc
  let c (i : ℕ) := e.symm (a i)
  let k (i : ℕ) := (c i).support.sup id + 1
  obtain ⟨p,hp⟩ := completeRec a (fun i => e (X ^ k i)) (by
    intro i n h
    change Ideal.Quotient.mk (truncationIdeal S n) (X ^ i) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨X ^ (i-n), by rw [← pow_add, Nat.sub_add_cancel h]⟩)
  have hc (i : ℕ) : c i ≠ 0 := by
    intro h; apply ha i; simpa [c] using congrArg e h
  apply blocks c (fun i => e.symm (p i)) hc k
  · intro i j hj
    have h : j ≤ (c i).support.sup id := Finset.le_sup (f := id) hj
    exact Nat.lt_succ_of_le h
  · intro i; exact Nat.zero_lt_succ _
  · intro i; simpa [c] using congrArg e.symm (hp i)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117563.main) := by
  rintro ⟨R,S,r,s,hr,hs,σ,τ,⟨e⟩⟩
  letI := skewAction σ
  letI := skewAction τ
  exact impossible e
