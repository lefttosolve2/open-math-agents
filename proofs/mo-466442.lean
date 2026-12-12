import OMAStatements.S_mo_466442
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_466442

namespace X171w4B

theorem notPow {R : Type} [CommRing R] [IsDomain R] (pi u t : R) (m : ℕ)
    (hp : Prime pi) (hu : IsUnit u) (hm : 2 ≤ m) : pi ≠ u * t ^ m := by
  intro h
  have h1 : pi ∣ t ^ m := by
    have : pi ∣ u * t ^ m := h ▸ dvd_refl pi
    exact (hu.dvd_mul_left).1 this
  have h2 : pi ∣ t := hp.dvd_of_dvd_pow h1
  have h3 : pi ^ 2 ∣ t ^ m := (pow_dvd_pow_of_dvd h2 2).trans (pow_dvd_pow t hm)
  have h4 : pi ^ 2 ∣ pi := by
    calc pi ^ 2 ∣ u * t ^ m := Dvd.dvd.mul_left h3 u
      _ = pi := h.symm
  obtain ⟨c, hc⟩ := h4
  have h5 : pi * 1 = pi * (pi * c) := by rw [mul_one]; nth_rewrite 1 [hc]; ring
  have h6 := mul_left_cancel₀ hp.ne_zero h5
  exact hp.not_isUnit ⟨⟨pi, c, h6.symm, by rw [mul_comm]; exact h6.symm⟩, rfl⟩

theorem powCong {S : Type*} [CommRing S] (I : Ideal S) (q : ℕ) (x y : S)
    (hxy : x - y ∈ I) (hq : (q : S) ∈ I) : x ^ q - y ^ q ∈ I ^ 2 := by
  rw [← geom_sum₂_mul, pow_two]
  refine Ideal.mul_mem_mul ?_ hxy
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hm : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := Ideal.Quotient.eq.2 hxy
  have hq' : Ideal.Quotient.mk I (q : S) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hq
  simp only [map_sum, map_mul, map_pow, hm]
  rw [Finset.sum_congr rfl (g := fun _ => (Ideal.Quotient.mk I y) ^ (q - 1)) (fun i hi => by
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show ((q : S ⧸ I)) = Ideal.Quotient.mk I (q : S) by simp, hq', zero_mul]

theorem part2 {R : Type} [CommRing R] (q : ℕ) (a a' : R) (h : (q : R) ∣ (a - a')) :
    (q : R) ^ 2 ∣ (a ^ q - a' ^ q) := by
  have := powCong (Ideal.span {(q : R)}) q a a' (Ideal.mem_span_singleton.2 h)
    (Ideal.mem_span_singleton_self _)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

theorem congPoly {R : Type} [CommRing R] (J : Ideal (MvPolynomial (Fin 2) R))
    (v : Fin 2 → MvPolynomial (Fin 2) R) (pt : Fin 2 → R)
    (hv : ∀ i, v i - MvPolynomial.C (MvPolynomial.eval pt (v i)) ∈ J)
    (g : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval₂ MvPolynomial.C v g -
      MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v g)) ∈ J := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p r hp hr =>
    have : MvPolynomial.eval₂ MvPolynomial.C v (p + r) -
        MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v (p + r))) =
        (MvPolynomial.eval₂ MvPolynomial.C v p -
          MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v p))) +
        (MvPolynomial.eval₂ MvPolynomial.C v r -
          MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v r))) := by
      simp only [MvPolynomial.eval₂_add, map_add]; ring
    rw [this]; exact J.add_mem hp hr
  | mul_X p i hp =>
    have : MvPolynomial.eval₂ MvPolynomial.C v (p * MvPolynomial.X i) -
        MvPolynomial.C (MvPolynomial.eval pt
          (MvPolynomial.eval₂ MvPolynomial.C v (p * MvPolynomial.X i))) =
        (MvPolynomial.eval₂ MvPolynomial.C v p -
          MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v p))) * v i +
        MvPolynomial.C (MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C v p)) *
          (v i - MvPolynomial.C (MvPolynomial.eval pt (v i))) := by
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]; ring
    rw [this]; exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hv i))

theorem part3a {R : Type} [CommRing R] (q : ℕ) (a b : R) (f : MvPolynomial (Fin 2) R) :
    frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f)) ∈
      (pointIdeal2 q a b) ^ 2 := by
  apply congPoly
  intro i
  have hq : ((q : MvPolynomial (Fin 2) R)) ∈ pointIdeal2 q a b := by
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := R))]
    exact Ideal.subset_span (by simp)
  simp only [map_pow, MvPolynomial.eval_X]
  apply powCong _ q _ _ _ hq
  fin_cases i
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

theorem evalLe {R : Type} [CommRing R] (q : ℕ) (a b : R) :
    pointIdeal2 q a b ≤ Ideal.comap (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then a else b))
      (Ideal.span {(q : R)}) := by
  unfold pointIdeal2
  rw [Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> simp

theorem part3b {R : Type} [CommRing R] (q : ℕ) (a b : R) (f : MvPolynomial (Fin 2) R) :
    (frobPullback q f ∈ (pointIdeal2 q a b) ^ 2 ↔
      (q : R) ^ 2 ∣ eval2 a b (frobPullback q f)) := by
  have D := part3a q a b f
  set c := eval2 a b (frobPullback q f)
  constructor
  · intro h
    have hC : MvPolynomial.C c ∈ (pointIdeal2 q a b) ^ 2 := by
      have := Ideal.sub_mem _ h D
      simpa using this
    have h2 := (Ideal.pow_right_mono (evalLe q a b) 2).trans (Ideal.le_comap_pow _ 2) hC
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    simpa using h2
  · rintro ⟨r, hr⟩
    have hC : MvPolynomial.C c ∈ (pointIdeal2 q a b) ^ 2 := by
      rw [hr, map_mul, map_pow]
      apply Ideal.mul_mem_right
      exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2
    have := Ideal.add_mem _ D hC
    simpa using this

theorem ev0 {R : Type} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineZero q)) = b ^ q - (1 + (q : R)) * a ^ q := by
  simp [eval2, frobPullback, lineZero]

theorem ev1 {R : Type} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) = b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
  simp [eval2, frobPullback, lineNoLift]

theorem ev2 {R : Type} [CommRing R] (q : ℕ) (a b : R) :
    eval2 a b (frobPullback q (lineReg q)) = b ^ q - a ^ q - (q : R) := by
  simp [eval2, frobPullback, lineReg]

theorem keyDvd {R : Type} [CommRing R] [IsDomain R] (q : ℕ) (hp : Prime (q : R)) (a b : R)
    (hba : (q : R) ∣ (b - a)) :
    ((q : R) ^ 2 ∣ b ^ q - (1 + (q : R)) * a ^ q ↔ (q : R) ∣ a ∧ (q : R) ∣ b) := by
  have h2 := part2 q b a hba
  have e : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
  rw [e, dvd_sub_right h2, pow_two, mul_dvd_mul_iff_left hp.ne_zero]
  constructor
  · intro h
    have ha := hp.dvd_of_dvd_pow h
    refine ⟨ha, ?_⟩
    have : b = (b - a) + a := by ring
    rw [this]; exact dvd_add hba ha
  · rintro ⟨ha, _⟩
    exact dvd_pow ha (by
      rintro rfl
      exact hp.ne_zero (by simp))

theorem frobDvd {R : Type} [CommRing R] [IsDomain R] (q : ℕ) (hq : Nat.Prime q)
    (hp : Prime (q : R)) (a b : R) (h : (q : R) ∣ b ^ q - a ^ q) : (q : R) ∣ b - a := by
  have : Fact q.Prime := ⟨hq⟩
  have : (Ideal.span {(q : R)}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have : CharP (R ⧸ Ideal.span {(q : R)}) q := CharP.quotient R q (mem_nonunits_iff.2 hp.not_isUnit)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  rw [map_sub, map_pow, map_pow, ← sub_pow_char] at h
  rw [map_sub]
  exact pow_eq_zero_iff hq.ne_zero |>.1 h

theorem noLift {R : Type} [CommRing R] [IsDomain R] (q : ℕ) (hq3 : 3 ≤ q) (hq : Nat.Prime q)
    (hp : Prime (q : R)) (a b : R) : b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 ≠ 0 := by
  intro h
  have e : b ^ q - a ^ q = (q : R) * (a ^ q + (q : R)) := by linear_combination h
  have hba : (q : R) ∣ b - a := frobDvd q hq hp a b ⟨_, e⟩
  have hab := (keyDvd q hp a b hba).1 ⟨1, by linear_combination h⟩
  have h3a : (q : R) ^ 3 ∣ a ^ q := (pow_dvd_pow_of_dvd hab.1 3).trans (pow_dvd_pow a hq3)
  have h3b : (q : R) ^ 3 ∣ b ^ q := (pow_dvd_pow_of_dvd hab.2 3).trans (pow_dvd_pow b hq3)
  have h3 : (q : R) ^ 3 ∣ (q : R) ^ 2 := by
    have : (q : R) ^ 2 = b ^ q - (1 + (q : R)) * a ^ q := by linear_combination -h
    rw [this]; exact dvd_sub h3b (dvd_mul_of_dvd_right h3a _)
  have h4 : (q : R) ^ 2 * (q : R) ∣ (q : R) ^ 2 * 1 := by
    rw [mul_one, ← pow_succ]; exact h3
  have h5 := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).1 h4
  exact hp.not_isUnit (isUnit_of_dvd_one h5)

theorem regNot {R : Type} [CommRing R] [IsDomain R] (q : ℕ)
    (hp : Prime (q : R)) (a b : R) (hba : (q : R) ∣ b - a) :
    ¬ (q : R) ^ 2 ∣ b ^ q - a ^ q - (q : R) := by
  intro h
  have h2 := part2 q b a hba
  have h3 : (q : R) ^ 2 ∣ (q : R) := by
    have := dvd_sub h2 h
    simpa using this
  have h4 : (q : R) * (q : R) ∣ (q : R) * 1 := by rw [mul_one, ← pow_two]; exact h3
  have h5 := (mul_dvd_mul_iff_left hp.ne_zero).1 h4
  exact hp.not_isUnit (isUnit_of_dvd_one h5)

end X171w4B

theorem OMA.solution : type_of% @OMA.S_mo_466442.main := by
  refine ⟨fun R _ _ pi u t m hp hu hm => X171w4B.notPow pi u t m hp hu hm,
    fun R _ q a a' _ h => X171w4B.part2 q a a' h,
    fun R _ q a b f _ => ⟨X171w4B.part3a q a b f, X171w4B.part3b q a b f,
      fun h => (X171w4B.part3b q a b f).2 (by rw [h]; exact dvd_zero _)⟩,
    fun R _ _ q hq3 hqN hp => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨Nat.prime_three.prime, Int.prime_three⟩⟩
  · intro a b hba
    rw [X171w4B.part3b, X171w4B.ev0]
    exact X171w4B.keyDvd q hp a b hba
  · rw [X171w4B.ev0]
    simp [zero_pow (show q ≠ 0 by omega)]
  · intro a b hba
    rw [X171w4B.part3b, X171w4B.ev1]
    rw [dvd_sub_left (dvd_refl _)]
    exact X171w4B.keyDvd q hp a b hba
  · intro a b
    rw [X171w4B.ev1]
    exact X171w4B.noLift q hq3 (Nat.prime_iff.2 hqN) hp a b
  · intro a b hba
    rw [X171w4B.part3b, X171w4B.ev2]
    exact X171w4B.regNot q hp a b hba
