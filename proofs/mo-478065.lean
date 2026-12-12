import OMAStatements.S_mo_478065
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

open OMA.S_mo_478065

namespace OMA.P_mo_478065

theorem homCoprime (e : ℤ) {p q r : ℕ} (h : PairwiseCoprime p q r) :
    IsCoprime (homologyOrder e p q r) ((p : ℤ) * q * r) := by
  have hpq := h.1.isCoprime
  have hqr := h.2.1.isCoprime
  have hrp := h.2.2.isCoprime
  apply IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
  · convert (hpq.symm.mul_left hrp).add_mul_left_left
      (e * q * r + q + r) using 1 <;> first | rfl | unfold homologyOrder <;> ring
  · convert (hpq.mul_left hqr.symm).add_mul_left_left
      (e * p * r + p + r) using 1 <;> first | rfl | unfold homologyOrder <;> ring
  · convert (hrp.symm.mul_left hqr).add_mul_left_left
      (e * p * q + q + p) using 1 <;> first | rfl | unfold homologyOrder <;> ring

theorem homNe (e : ℤ) {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) : homologyOrder e p q r ≠ 0 := by
  intro hz
  have hh := Int.isCoprime_iff_gcd_eq_one.mp (homCoprime e h)
  rw [hz, Int.gcd_zero_left] at hh
  simp only [← Int.natCast_mul, Int.natAbs_natCast] at hh
  have hle := Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
  omega

theorem eulerNe (e : ℤ) {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) : seifertEulerNumber (standardSeifert e p q r hp hq hr) ≠ 0 := by
  intro hz
  apply homNe e hp hq hr h
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  change -((e : ℚ) + 1 / p + 1 / q + 1 / r) = 0 at hz
  field_simp at hz
  suffices (↑(homologyOrder e p q r) : ℚ) = 0 by exact_mod_cast this
  push_cast [homologyOrder]
  linear_combination -hz

theorem chiNe {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) : orbifoldEulerChar p q r ≠ 0 := by
  intro hz
  apply eulerNe (-1) hp hq hr h
  unfold orbifoldEulerChar at hz
  change -(((-1 : ℤ) : ℚ) + 1 / p + 1 / q + 1 / r) = 0
  push_cast
  linarith

theorem spherical {p q r : ℕ} (hp : 2 ≤ p) (h : PairwiseCoprime p q r)
    (hord : p < q ∧ q < r) : 0 < orbifoldEulerChar p q r ↔ p = 2 ∧ q = 3 ∧ r = 5 := by
  have bound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : (1 : ℚ) / b ≤ 1 / a :=
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  constructor
  · intro ht
    unfold orbifoldEulerChar at ht
    have hp2 : p = 2 := by
      by_contra hn
      have h1 := bound 3 p (by decide) (by omega)
      have h2 := bound 4 q (by decide) (by omega)
      have h3 := bound 5 r (by decide) (by omega)
      linarith
    have hq3 : q = 3 := by
      by_contra hn
      have h2 := bound 4 q (by decide) (by omega)
      have h3 := bound 5 r (by decide) (by omega)
      rw [hp2] at ht
      linarith
    have hr6 : r < 6 := by
      by_contra hn
      have h3 := bound 6 r (by decide) (by omega)
      rw [hp2, hq3] at ht
      linarith
    have hr4 : r ≠ 4 := by
      intro he
      rw [he, hp2] at h
      have := h.2.2
      contradiction
    exact ⟨hp2, hq3, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [orbifoldEulerChar]

theorem twoTrivial {G : Type*} [Group G] {a b : G} {p q : ℕ}
    (h : Nat.Coprime p q) (ha : a ^ p = 1) (hb : b ^ q = 1) (hab : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have hi := eq_inv_of_mul_eq_one_left hab
  have ho : orderOf a = orderOf b := by rw [hi, orderOf_inv]
  have hd := orderOf_dvd_of_pow_eq_one ha
  rw [ho] at hd
  have hb1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    (show orderOf b ∣ 1 by simpa only [h.gcd_eq_one] using Nat.dvd_gcd hd (orderOf_dvd_of_pow_eq_one hb)))
  exact ⟨by simpa [hb1] using hi, hb1⟩

theorem rigidity {p q r : ℕ} (h : PairwiseCoprime p q r) {G : Type} [Group G] [Fintype G]
    (C : RegularOrbifoldCover p q r G) :
    orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree ∧
    (1 < C.degree → 2 ≤ orderOf C.g1 ∧ 2 ≤ orderOf C.g2 ∧ 2 ≤ orderOf C.g3 ∧
      (C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers) ∧ C.numExceptionalFibers ≠ 3) := by
  have hp := orderOf_dvd_of_pow_eq_one C.hp
  have hq := orderOf_dvd_of_pow_eq_one C.hq
  have hr := orderOf_dvd_of_pow_eq_one C.hr
  have hd : orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ Fintype.card G :=
    ((h.2.2.symm.of_dvd hp hr).mul_left (h.2.1.of_dvd hq hr)).mul_dvd_of_dvd_of_dvd
      ((h.1.of_dvd hp hq).mul_dvd_of_dvd_of_dvd orderOf_dvd_card orderOf_dvd_card)
      orderOf_dvd_card
  refine ⟨hd, fun hm => ?_⟩
  have bad (ha : C.g1 = 1) (hb : C.g2 = 1) (hc : C.g3 = 1) : False := by
    have hbot : Subgroup.closure ({C.g1, C.g2, C.g3} : Set G) = ⊥ :=
      Subgroup.closure_eq_bot_iff.mpr (by simp [ha, hb, hc])
    have ht : (⊥ : Subgroup G) = ⊤ := hbot.symm.trans C.hgen
    have hall (x : G) : x = 1 := by
      have hx : x ∈ (⊤ : Subgroup G) := Subgroup.mem_top x
      rw [← ht] at hx
      simpa using hx
    have he := Fintype.card_eq_one_iff.mpr ⟨(1 : G), hall⟩
    exact (Nat.ne_of_gt hm) he
  have ha : C.g1 ≠ 1 := by
    intro he
    obtain ⟨hb, hc⟩ := twoTrivial h.2.1 C.hq C.hr (by simpa [he] using C.hprod)
    exact bad he hb hc
  have hb : C.g2 ≠ 1 := by
    intro he
    obtain ⟨ha', _⟩ := twoTrivial h.2.2.symm C.hp C.hr (by simpa [he] using C.hprod)
    exact ha ha'
  have hc : C.g3 ≠ 1 := by
    intro he
    obtain ⟨ha', _⟩ := twoTrivial h.1 C.hp C.hq (by simpa [he] using C.hprod)
    exact ha ha'
  have two (x : G) (hx : x ≠ 1) : 2 ≤ orderOf x :=
    Nat.lt_of_le_of_ne (orderOf_pos x) (Ne.symm (orderOf_eq_one_iff.not.mpr hx))
  have ha2 := two _ ha
  have hb2 := two _ hb
  have hc2 := two _ hc
  have hcard := Nat.le_of_dvd (by exact Nat.zero_lt_of_lt hm) hd
  have bound (x y z : ℕ) (hx : 0 < x) (hy : 2 ≤ y) (hz : 2 ≤ z)
      (hyz : Nat.Coprime y z) (hh : x * y * z ≤ Fintype.card G) :
      6 ≤ Fintype.card G / x := by
    have hyz' : 6 ≤ y * z := by
      by_cases hY : 3 ≤ y
      · exact Nat.mul_le_mul hY hz
      by_cases hZ : 3 ≤ z
      · exact Nat.mul_le_mul hy hZ
      have ey : y = 2 := by omega
      have ez : z = 2 := by omega
      subst y
      subst z
      contradiction
    apply (Nat.le_div_iff_mul_le hx).2
    calc
      6 * x = x * 6 := by ring
      _ ≤ x * (y * z) := Nat.mul_le_mul_left _ hyz'
      _ = x * y * z := by ring
      _ ≤ _ := hh
  have h1 := bound _ _ _ (orderOf_pos C.g1) hb2 hc2 (h.2.1.of_dvd hq hr) hcard
  have h2 := bound _ _ _ (orderOf_pos C.g2) ha2 hc2 (h.2.2.symm.of_dvd hp hr)
    (by simpa only [mul_comm (orderOf C.g2) (orderOf C.g1)] using hcard)
  have h3 := bound _ _ _ (orderOf_pos C.g3) ha2 hb2 (h.1.of_dvd hp hq)
    (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hcard)
  refine ⟨ha2, hb2, hc2, ?_, ?_⟩
  · unfold RegularOrbifoldCover.numExceptionalFibers
    split <;> split <;> split
    all_goals omega
  · unfold RegularOrbifoldCover.numExceptionalFibers
    split <;> split <;> split
    all_goals omega

theorem linearIdentity {R : Type*} [CommRing R] (p q r a b c e : R)
    (ha : p * a + 1 = 0) (hb : q * b + 1 = 0) (hc : r * c + 1 = 0) :
    p * q * r * (e - (a + b + c)) = e * p * q * r + p * q + q * r + r * p := by
  linear_combination -(q*r)*ha - (p*r)*hb - (p*q)*hc

theorem sharp :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (C : RegularOrbifoldCover 2 5 10 G),
      C.degree = 2 ∧ C.numExceptionalFibers = 3 ∧
      orbifoldEulerChar 5 5 5 = 2 * orbifoldEulerChar 2 5 10 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : orderOf g = 2 := (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one 2)
  let C : RegularOrbifoldCover 2 5 10 (Multiplicative (ZMod 2)) :=
    ⟨g, 1, g, by simpa [pow_two] using (orderOf_dvd_iff_pow_eq_one.mp (show orderOf g ∣ 2 by simp [hg])),
      orderOf_dvd_iff_pow_eq_one.mp (by simp [hg]), by simp,
      orderOf_dvd_iff_pow_eq_one.mp (by rw [hg]; decide), by
        apply top_unique
        intro x _
        have hx := ZMod.val_lt (Multiplicative.toAdd x)
        have he : x = 1 ∨ x = g := by
          rcases (show (Multiplicative.toAdd x).val = 0 ∨ (Multiplicative.toAdd x).val = 1 by omega) with h | h
          · exact Or.inl (ZMod.val_injective 2 (show (Multiplicative.toAdd x).val = (0 : ZMod 2).val by rw [h]; decide))
          · exact Or.inr (ZMod.val_injective 2 (show (Multiplicative.toAdd x).val = (1 : ZMod 2).val by rw [h]; decide))
        rcases he with rfl | rfl
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (by simp)⟩
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  refine ⟨_, _, _, C, hcard, ?_, by norm_num [orbifoldEulerChar]⟩
  norm_num [RegularOrbifoldCover.numExceptionalFibers, C, hg, hcard, orderOf_one]

end OMA.P_mo_478065

namespace OMA.P_mo_478065

theorem coordinate {R : Type*} [CommRing R] {p a b : R}
    (ha : p * a + 1 = 0) (hb : p * b + 1 = 0) : a = b := by
  linear_combination a * hb - b * ha

theorem coordinateLift {ℓ p : ℕ} (h : IsCoprime (ℓ : ℤ) (p : ℤ)) :
    ∃ a b : ℤ, (ℓ : ℤ) * b = (p : ℤ) * a + 1 ∧
      Int.gcd b p = 1 ∧ ((ℓ : ℤ) * b - 1) % p = 0 := by
  obtain ⟨b, v, hv⟩ := h
  have he : (ℓ : ℤ) * b = (p : ℤ) * (-v) + 1 := by linear_combination hv
  refine ⟨-v, b, he, Int.isCoprime_iff_gcd_eq_one.mp ⟨ℓ, v, by linear_combination hv⟩, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  exact ⟨-v, by linear_combination he⟩

theorem liftCovers {p q r ℓ : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) (e : ℤ) (hl : 1 ≤ ℓ)
    (hd : (ℓ : ℤ) ∣ homologyOrder e p q r) :
    Nonempty (PureFiberQuotient e p q r ℓ) ∧
      ∃ M' : SeifertSpace,
        M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
        ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
        ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
        ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
        IsFiberCoverData (standardSeifert e p q r hp hq hr) M' 1 ℓ ∧
        (ℓ : ℚ) = seifertEulerNumber (standardSeifert e p q r hp hq hr) / seifertEulerNumber M' := by
  have hcop := (homCoprime e h).of_isCoprime_of_dvd_left hd
  obtain ⟨a, A, ha, hA, hmA⟩ := coordinateLift hcop.of_mul_right_left.of_mul_right_left
  obtain ⟨b, B, hb, hB, hmB⟩ := coordinateLift hcop.of_mul_right_left.of_mul_right_right
  obtain ⟨c, C, hc, hC, hmC⟩ := coordinateLift hcop.of_mul_right_right
  have modEq (n : ℕ) (x y : ℤ) (hyp : (ℓ : ℤ) * y = (n : ℤ) * x + 1) :
      (n : ZMod ℓ) * (x : ZMod ℓ) + 1 = 0 := by
    have hm := congrArg (Int.castRingHom (ZMod ℓ)) hyp
    simpa using hm.symm
  have ea := modEq p a A ha
  have eb := modEq q b B hb
  have ec := modEq r c C hc
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast [homologyOrder] at hz
  have he := linearIdentity (p : ZMod ℓ) q r (a : ZMod ℓ) (b : ZMod ℓ) (c : ZMod ℓ) (e : ZMod ℓ) ea eb ec
  rw [hz] at he
  obtain ⟨x, y, hxy⟩ := hcop
  have hbez := congrArg (Int.castRingHom (ZMod ℓ)) hxy
  have hbez' : (y : ZMod ℓ) * ((p : ZMod ℓ) * q * r) = 1 := by simpa using hbez
  have he' : (a : ZMod ℓ) + (b : ZMod ℓ) + (c : ZMod ℓ) = (e : ZMod ℓ) := by
    linear_combination -(y : ZMod ℓ) * he +
      ((e : ZMod ℓ) - ((a : ZMod ℓ) + (b : ZMod ℓ) + (c : ZMod ℓ))) * hbez'
  refine ⟨⟨⟨a, b, c, ea, eb, ec, he'⟩⟩, ?_⟩
  have hd' : (ℓ : ℤ) ∣ e - (a + b + c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [he', sub_self]
  obtain ⟨E, hE⟩ := hd'
  let M' : SeifertSpace := ⟨E, p, q, r, A, B, C, hp, hq, hr, hA, hB, hC⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hl0 : (ℓ : ℚ) ≠ 0 := by positivity
  have heuler : seifertEulerNumber (standardSeifert e p q r hp hq hr) =
      (ℓ : ℚ) * seifertEulerNumber M' := by
    change -((e : ℚ) + 1 / p + 1 / q + 1 / r) =
      (ℓ : ℚ) * -((E : ℚ) + (A : ℚ) / p + (B : ℚ) / q + (C : ℚ) / r)
    have ha' : (ℓ : ℚ) * (A : ℚ) = (p : ℚ) * (a : ℚ) + 1 := by exact_mod_cast ha
    have hb' : (ℓ : ℚ) * (B : ℚ) = (q : ℚ) * (b : ℚ) + 1 := by exact_mod_cast hb
    have hc' : (ℓ : ℚ) * (C : ℚ) = (r : ℚ) * (c : ℚ) + 1 := by exact_mod_cast hc
    have hE' : (e : ℚ) - ((a : ℚ) + (b : ℚ) + (c : ℚ)) = (ℓ : ℚ) * (E : ℚ) := by
      exact_mod_cast hE
    field_simp
    linear_combination (q : ℚ) * r * ha' + (p : ℚ) * r * hb' + (p : ℚ) * q * hc' -
      (p : ℚ) * q * r * hE'
  refine ⟨M', rfl, rfl, rfl, hmA, hmB, hmC, ⟨le_rfl, hl, ?_, ?_⟩, ?_⟩
  · simp [M', standardSeifert]
  · rw [heuler]
    push_cast
    field_simp
  · apply (eq_div_iff ?_).2 heuler.symm
    intro hz
    exact eulerNe e hp hq hr h (by rw [heuler, hz, mul_zero])

theorem totalDegree {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) (e : ℤ) (M' : SeifertSpace) (m ℓ : ℕ)
    (hd : IsFiberCoverData (standardSeifert e p q r hp hq hr) M' m ℓ) :
    (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
    (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
      (seifertEulerNumber (standardSeifert e p q r hp hq hr) / seifertEulerNumber M') ∧
    ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
      (seifertEulerNumber (standardSeifert e p q r hp hq hr) / seifertEulerNumber M') := by
  rcases hd with ⟨hm, hl, hbase, hfiber⟩
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hl0 : (ℓ : ℚ) ≠ 0 := by positivity
  have he := eulerNe e hp hq hr h
  have hχ := chiNe hp hq hr h
  have hb : (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r :=
    (eq_div_iff hχ).2 hbase.symm
  have hℓ : (ℓ : ℚ) = (m : ℚ) *
      (seifertEulerNumber (standardSeifert e p q r hp hq hr) / seifertEulerNumber M') := by
    rw [hfiber]
    field_simp
  refine ⟨hb, hb ▸ hℓ, ?_⟩
  rw [← hb, Nat.cast_mul]
  linear_combination (m : ℚ) * hℓ

end OMA.P_mo_478065

open OMA.P_mo_478065

theorem OMA.solution : type_of% @OMA.S_mo_478065.main := by
  refine ⟨?_, ?_, ?_, sharp⟩
  · intro p q r hp hq hr h
    exact ⟨chiNe hp hq hr h, spherical hp h,
      fun e hp hq hr => ⟨eulerNe e hp hq hr h, homNe e hp hq hr h,
        Int.isCoprime_iff_gcd_eq_one.mp (homCoprime e h)⟩⟩
  · intro p q r _ _ _ h G _ _ C
    exact rigidity h C
  · intro p q r hp hq hr h e
    refine ⟨?_, totalDegree hp hq hr h e⟩
    intro ℓ hl
    refine ⟨⟨?_, fun hd => (liftCovers hp hq hr h e hl hd).1⟩,
      ?_, fun hd => (liftCovers hp hq hr h e hl hd).2⟩
    · rintro ⟨φ⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      have hi := linearIdentity (p : ZMod ℓ) q r φ.fa φ.fb φ.fc (e : ZMod ℓ) φ.ha φ.hb φ.hc
      rw [φ.habc, sub_self, mul_zero] at hi
      push_cast [homologyOrder]
      exact hi.symm
    · rintro ⟨a, b, c, ha, hb, hc, _⟩ ⟨a', b', c', ha', hb', hc', _⟩
      cases coordinate ha ha'
      cases coordinate hb hb'
      cases coordinate hc hc'
      rfl
