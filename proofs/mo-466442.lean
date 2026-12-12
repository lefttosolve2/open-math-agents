import OMAStatements.S_mo_466442
import Mathlib
open OMA.S_mo_466442 MvPolynomial

theorem OMA.S_mo_466442.X_pow_mem {R : Type*} [CommRing R] (q : ℕ) (a b : R) (i : Fin 2)
    (c : R) (hi : X i - C c ∈ pointIdeal2 q a b) :
    X i ^ q - C (c ^ q) ∈ pointIdeal2 q a b ^ 2 := by
  set I := pointIdeal2 q a b
  set d : MvPolynomial (Fin 2) R := X i - C c
  have hq : C (q : R) ∈ I := Ideal.subset_span (by simp)
  obtain ⟨k, hk⟩ := sq_dvd_add_pow_sub_sub d (C c) q
  have e : X i ^ q - C (c ^ q) = d ^ 2 * k + C c ^ (q - 1) * (d * C (q : R)) := by
    have hx : C c + d = X i := by simp [d]
    rw [hx] at hk
    rw [map_pow, map_natCast]
    linear_combination hk
  rw [e]
  refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hi 2)) ?_
  refine Ideal.mul_mem_left _ _ ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul hi hq

theorem OMA.S_mo_466442.key {R : Type*} [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    frobPullback q f - C (eval2 a b (frobPullback q f)) ∈ pointIdeal2 q a b ^ 2 := by
  have hX : ∀ i : Fin 2, X i ^ q - C ((if i = 0 then a else b) ^ q) ∈ pointIdeal2 q a b ^ 2 := by
    intro i
    fin_cases i
    · exact OMA.S_mo_466442.X_pow_mem q a b 0 a (Ideal.subset_span (by simp))
    · exact OMA.S_mo_466442.X_pow_mem q a b 1 b (Ideal.subset_span (by simp))
  induction f using MvPolynomial.induction_on with
  | C r => simp [frobPullback, eval2]
  | add p r hp hr =>
    have e : frobPullback q (p + r) - C (eval2 a b (frobPullback q (p + r))) =
        (frobPullback q p - C (eval2 a b (frobPullback q p))) +
          (frobPullback q r - C (eval2 a b (frobPullback q r))) := by
      simp only [frobPullback, eval2, eval₂_add, map_add]; ring
    rw [e]; exact Ideal.add_mem _ hp hr
  | mul_X p n hp =>
    have e : frobPullback q (p * X n) - C (eval2 a b (frobPullback q (p * X n))) =
        (frobPullback q p - C (eval2 a b (frobPullback q p))) * X n ^ q +
          C (eval2 a b (frobPullback q p)) *
            (X n ^ q - C ((if n = 0 then a else b) ^ q)) := by
      simp only [frobPullback, eval2, eval₂_mul, eval₂_X, map_mul, map_pow, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hX n))

theorem OMA.S_mo_466442.C_mem_iff {R : Type*} [CommRing R] (q : ℕ) (a b e : R) :
    C e ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ^ 2 ∣ e := by
  constructor
  · intro h
    let φ : MvPolynomial (Fin 2) R →+* R := MvPolynomial.eval (fun i => if i = 0 then a else b)
    have hle : Ideal.map φ (pointIdeal2 q a b) ≤ Ideal.span {(q : R)} := by
      rw [pointIdeal2, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simp [φ]
      · simp [φ]
      · simp only [φ, eval_C, SetLike.mem_coe]; exact Ideal.subset_span rfl
    have h1 : φ (C e) ∈ Ideal.map φ (pointIdeal2 q a b ^ 2) := Ideal.mem_map_of_mem φ h
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hle 2 h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    simpa [φ] using h2
  · rintro ⟨k, rfl⟩
    have hq : C (q : R) ∈ pointIdeal2 q a b := Ideal.subset_span (by simp)
    rw [map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hq 2)

theorem OMA.S_mo_466442.mem_iff {R : Type*} [CommRing R] (q : ℕ) (a b : R)
    (f : MvPolynomial (Fin 2) R) :
    frobPullback q f ∈ pointIdeal2 q a b ^ 2 ↔ (q : R) ^ 2 ∣ eval2 a b (frobPullback q f) := by
  rw [← OMA.S_mo_466442.C_mem_iff]
  have hk := OMA.S_mo_466442.key q a b f
  constructor
  · intro h
    have := Ideal.sub_mem _ h hk
    simpa using this
  · intro h
    have := Ideal.add_mem _ hk h
    simpa using this

theorem OMA.S_mo_466442.frob_sq {R : Type*} [CommRing R] (q : ℕ) (a a' : R)
    (h : (q : R) ∣ a - a') : (q : R) ^ 2 ∣ a ^ q - a' ^ q := by
  have := dvd_sub_pow_of_dvd_sub h 1
  simpa using this

theorem OMA.S_mo_466442.crit {R : Type*} [CommRing R] [IsDomain R] (q : ℕ) (hq : Prime (q : R))
    (a b : R) (hab : (q : R) ∣ b - a) :
    (q : R) ^ 2 ∣ b ^ q - (1 + (q : R)) * a ^ q ↔ (q : R) ∣ a ∧ (q : R) ∣ b := by
  have h1 := OMA.S_mo_466442.frob_sq q b a hab
  have e : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
  rw [e, dvd_sub_right h1]
  have hq0 : (q : R) ≠ 0 := hq.ne_zero
  rw [pow_two, mul_dvd_mul_iff_left hq0]
  constructor
  · intro h
    have ha := hq.dvd_of_dvd_pow h
    refine ⟨ha, ?_⟩
    have := dvd_add hab ha
    simpa using this
  · rintro ⟨ha, -⟩
    exact dvd_pow ha (by
      intro h0
      subst h0
      simp at hq)

/-- A prime cannot be u·tᵐ (m ≥ 2) since it would divide t and become a unit; (q ∣ a−a') ⇒
q² ∣ aᵠ−a'ᵠ; the m-adic expansion Xᵢ^q ≡ cᵢ^q mod m² (squared binomial plus q·(Xᵢ−cᵢ) ∈ m²)
gives f(x^q,y^q) ≡ f(a^q,b^q) mod m², and evaluation at (a,b) maps m² into (q²), giving the
criterion; the explicit lines reduce to q ∣ a via Frobenius congruences. -/
theorem OMA.solution : type_of% @OMA.S_mo_466442.main := by
  refine ⟨?_, fun R _ q a a' _ h => OMA.S_mo_466442.frob_sq q a a' h, ?_, ?_, ?_⟩
  · intro R _ _ pi u t m hpi hu hm heq
    have h1 : pi ∣ t := by
      have : pi ∣ u * t ^ m := heq ▸ dvd_refl pi
      rcases hpi.dvd_or_dvd this with h | h
      · exact absurd (isUnit_of_dvd_unit h hu) hpi.not_isUnit
      · exact hpi.dvd_of_dvd_pow h
    obtain ⟨s, rfl⟩ := h1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h2 : pi * (u * pi ^ (k + 1) * s ^ (k + 2)) = pi * 1 := by
      linear_combination -heq
    have h3 := mul_left_cancel₀ hpi.ne_zero h2
    apply hpi.not_isUnit
    exact IsUnit.of_mul_eq_one (u * pi ^ k * s ^ (k + 2)) (by rw [← h3]; ring)
  · intro R _ q a b f hq
    refine ⟨OMA.S_mo_466442.key q a b f, OMA.S_mo_466442.mem_iff q a b f, fun h => ?_⟩
    rw [OMA.S_mo_466442.mem_iff, h]
    exact dvd_zero _
  · intro R _ _ q hq3 hqN hq
    have hqp : q.Prime := Nat.prime_iff.mpr hqN
    have hq0 : (q : R) ≠ 0 := hq.ne_zero
    have hz : eval2 (0 : R) (0 : R) (frobPullback q (lineZero q)) = 0 := by
      simp [eval2, frobPullback, lineZero, zero_pow (by omega : q ≠ 0)]
    have ev0 : ∀ a b : R, eval2 a b (frobPullback q (lineZero q)) = b ^ q - (1 + (q : R)) * a ^ q := by
      intro a b; simp [eval2, frobPullback, lineZero]
    have ev1 : ∀ a b : R, eval2 a b (frobPullback q (lineNoLift q)) =
        b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
      intro a b; simp [eval2, frobPullback, lineNoLift]
    have ev2 : ∀ a b : R, eval2 a b (frobPullback q (lineReg q)) = b ^ q - a ^ q - (q : R) := by
      intro a b; simp [eval2, frobPullback, lineReg]
    refine ⟨fun a b hab => ?_, hz, fun a b hab => ?_, fun a b h => ?_, fun a b hab h => ?_⟩
    · rw [OMA.S_mo_466442.mem_iff, ev0]
      exact OMA.S_mo_466442.crit q hq a b hab
    · rw [OMA.S_mo_466442.mem_iff, ev1, dvd_sub_left (dvd_refl _)]
      exact OMA.S_mo_466442.crit q hq a b hab
    · rw [ev1] at h
      have hb : b ^ q = (1 + (q : R)) * a ^ q + (q : R) ^ 2 := by linear_combination h
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hqp a (b - a)
      have hba : (q : R) ∣ b - a := by
        apply hq.dvd_of_dvd_pow (n := q)
        refine ⟨a ^ q + (q : R) - a * (b - a) * r, ?_⟩
        have : a + (b - a) = b := by ring
        rw [this, hb] at hr
        linear_combination -hr
      have hcrit := (OMA.S_mo_466442.crit q hq a b hba).mp ⟨1, by linear_combination h⟩
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hcrit
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
      have h4 : ((k + 3 : ℕ) : R) ^ 2 * (((k + 3 : ℕ) : R) ^ (k + 1) *
          (b' ^ (k + 3) - (1 + ((k + 3 : ℕ) : R)) * a' ^ (k + 3))) = ((k + 3 : ℕ) : R) ^ 2 * 1 := by
        linear_combination h
      have h5 := mul_left_cancel₀ (pow_ne_zero 2 hq0) h4
      apply hq.not_isUnit
      refine IsUnit.of_mul_eq_one (((k + 3 : ℕ) : R) ^ k *
          (b' ^ (k + 3) - (1 + ((k + 3 : ℕ) : R)) * a' ^ (k + 3))) ?_
      linear_combination h5
    · rw [OMA.S_mo_466442.mem_iff, ev2] at h
      have h1 := OMA.S_mo_466442.frob_sq q b a hab
      have : (q : R) ^ 2 ∣ (q : R) := by
        have := dvd_sub h1 h
        have e : b ^ q - a ^ q - (b ^ q - a ^ q - (q : R)) = (q : R) := by ring
        rwa [e] at this
      obtain ⟨c, hc⟩ := this
      apply hq.not_isUnit
      refine IsUnit.of_mul_eq_one c ?_
      have : (q : R) * ((q : R) * c) = (q : R) * 1 := by linear_combination -hc
      exact mul_left_cancel₀ hq0 this
  · exact ⟨Nat.prime_iff.mp Nat.prime_three, Int.prime_three⟩
