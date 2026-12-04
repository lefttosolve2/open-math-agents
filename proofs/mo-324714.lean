import OMAStatements.S_mo_324714

namespace MO324714

open OMA.S_mo_324714

open Polynomial
open scoped Pointwise

noncomputable section

def coordinates (R : Type*) [CommRing R] : ℕ → Polynomial R × Polynomial R
  | 0 => (X, 1)
  | n + 1 =>
    let (p, q) := coordinates R n
    (2 * p * q, q ^ 2 - p ^ 2)

abbrev numerator (R : Type*) [CommRing R] (n : ℕ) := (coordinates R n).1
abbrev denominator (R : Type*) [CommRing R] (n : ℕ) := (coordinates R n).2

theorem numerator_succ {R : Type*} [CommRing R] (n : ℕ) :
    numerator R (n + 1) = 2 * numerator R n * denominator R n := by
  simp [numerator, denominator, coordinates]

theorem denominator_succ {R : Type*} [CommRing R] (n : ℕ) :
    denominator R (n + 1) = denominator R n ^ 2 - numerator R n ^ 2 := by
  simp [numerator, denominator, coordinates]

theorem eval_at_zero {R : Type*} [CommRing R] (n : ℕ) :
    (numerator R n).eval 0 = 0 ∧ (denominator R n).eval 0 = 1 := by
  induction n with
  | zero => simp [numerator, denominator, coordinates]
  | succ n ih => simp [numerator_succ, denominator_succ, ih.1, ih.2]

theorem numerator_at_pole {R : Type*} [Field R] [CharZero R] (n : ℕ) (z : R)
    (hz : (denominator R n).eval z = 0) : (numerator R n).eval z ≠ 0 := by
  induction n with
  | zero => simp [denominator, coordinates] at hz
  | succ n ih =>
    rw [denominator_succ, eval_sub, eval_pow, eval_pow, sub_eq_zero] at hz
    rw [numerator_succ, eval_mul, eval_mul, eval_ofNat]
    by_cases hq : (denominator R n).eval z = 0
    · exact False.elim (pow_ne_zero 2 (ih hq) (by simpa [hq] using hz.symm))
    · refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) hq
      intro hp
      exact pow_ne_zero 2 hq (by simpa [hp] using hz)

theorem next_defined_at_pole {R : Type*} [Field R] [CharZero R] (n : ℕ) (z : R)
    (hz : (denominator R n).eval z = 0) :
    (denominator R (n + 1)).eval z ≠ 0 ∧ (numerator R (n + 1)).eval z = 0 := by
  have hp := numerator_at_pole n z hz
  simp [numerator_succ, denominator_succ, hz, hp]

theorem angle_coordinates (n : ℕ) (t : ℝ) (hc : Real.cos t ≠ 0) :
    (numerator ℝ n).eval (Real.tan t) * Real.cos t ^ (2 ^ n : ℕ) =
        Real.sin ((2 : ℝ) ^ n * t) ∧
    (denominator ℝ n).eval (Real.tan t) * Real.cos t ^ (2 ^ n : ℕ) =
        Real.cos ((2 : ℝ) ^ n * t) := by
  induction n with
  | zero =>
    simp [numerator, denominator, coordinates, Real.tan_eq_sin_div_cos, hc]
  | succ n ih =>
    have hexp : (2 : ℝ) ^ (n + 1) * t = 2 * ((2 : ℝ) ^ n * t) := by
      rw [pow_succ]
      ring
    simp only [numerator_succ, denominator_succ, eval_mul, eval_sub, eval_pow, eval_ofNat,
      pow_succ (2 : ℕ), pow_mul, hexp, Real.sin_two_mul, Real.cos_two_mul]
    constructor
    · rw [← ih.1, ← ih.2]
      ring
    · rw [← ih.2]
      have htrig := Real.sin_sq_add_cos_sq ((2 : ℝ) ^ n * t)
      rw [← ih.1, ← ih.2] at htrig
      linear_combination htrig.symm

def angle (n j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) * (Real.pi / (2 : ℝ) ^ (n + 1))

theorem angle_interval (n j : ℕ) (hj : j < 2 ^ n) :
    0 < angle n j ∧ angle n j < Real.pi / 2 := by
  have hj' : (j : ℝ) + 1 / 2 < (2 : ℝ) ^ n := by
    have : (j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (show j + 1 ≤ 2 ^ n by omega)
    linarith
  constructor
  · unfold angle
    positivity
  · have hp : 0 < (2 : ℝ) ^ (n + 1) := by positivity
    unfold angle
    rw [← mul_div_assoc, div_lt_iff₀ hp, pow_succ]
    have := mul_lt_mul_of_pos_right hj' Real.pi_pos
    linarith

theorem real_pole (n j : ℕ) (hj : j < 2 ^ n) :
    (denominator ℝ (n + 1)).eval (Real.tan (angle n j)) = 0 := by
  have ht := angle_interval n j hj
  have hc : 0 < Real.cos (angle n j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hcos : Real.cos ((2 : ℝ) ^ (n + 1) * angle n j) = 0 := by
    have hd : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hang : (2 : ℝ) ^ (n + 1) * angle n j = Real.pi / 2 + (j : ℤ) * Real.pi := by
      unfold angle
      push_cast
      field_simp
      ring
    rw [hang, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have h := (angle_coordinates (n + 1) (angle n j) hc.ne').2
  rw [hcos] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hc.ne')

theorem pole_family (n : ℕ) :
    ∃ s : Finset ℝ, s.card = 2 ^ n ∧
      ∀ z ∈ s, 0 < z ∧ (denominator ℝ (n + 1)).eval z = 0 := by
  let e : ℕ → ℝ := fun j => Real.tan (angle n j)
  refine ⟨(Finset.range (2 ^ n)).image e, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := angle_interval n i (Finset.mem_range.mp hi)
    have hj' := angle_interval n j (Finset.mem_range.mp hj)
    have heq := Real.strictMonoOn_tan.injOn
      (x₁ := angle n i) (x₂ := angle n j)
      ⟨by linarith [hi'.1, Real.pi_pos], hi'.2⟩
      ⟨by linarith [hj'.1, Real.pi_pos], hj'.2⟩ hij
    unfold angle at heq
    have hpos : 0 < Real.pi / (2 : ℝ) ^ (n + 1) := by positivity [Real.pi_pos]
    have : (i : ℝ) + 1 / 2 = (j : ℝ) + 1 / 2 := mul_right_cancel₀ hpos.ne' heq
    exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    have ht := angle_interval n j hj'
    exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2, real_pole n j hj'⟩

def valueAt (z : ℂ) (hz : z ≠ 0) : L →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z hz)

theorem valueAt_toLaurent (z : ℂ) (hz : z ≠ 0) (p : Polynomial ℂ) :
    valueAt z hz p.toLaurent = p.eval z := by
  rw [valueAt, LaurentPolynomial.eval₂_toLaurent]
  rfl

abbrev terms (p : L) : ℕ := p.coeff.support.card

theorem terms_const (a : ℂ) : terms (LaurentPolynomial.C a) ≤ 1 := by
  have h := LaurentPolynomial.support_C_mul_T (R := ℂ) a 0
  simpa using Finset.card_le_card h

theorem terms_T (m : ℤ) : terms (LaurentPolynomial.T m) ≤ 1 := by
  have h := LaurentPolynomial.support_C_mul_T (R := ℂ) 1 m
  simpa using Finset.card_le_card h

theorem terms_add (p q : L) : terms (p + q) ≤ terms p + terms q := by
  classical
  exact (Finset.card_le_card (Finsupp.support_add (g₁ := p.coeff) (g₂ := q.coeff))).trans
    (Finset.card_union_le _ _)

theorem terms_mul (p q : L) : terms (p * q) ≤ terms p * terms q := by
  exact (Finset.card_le_card (AddMonoidAlgebra.support_coeff_mul_subset p q)).trans
    (Finset.card_image₂_le (· + ·) _ _)

theorem terms_mul_T (p : L) (m : ℤ) : terms (p * LaurentPolynomial.T m) = terms p := by
  have h (q : L) (k : ℤ) : terms (q * LaurentPolynomial.T k) ≤ terms q := by
    simpa using (terms_mul q (LaurentPolynomial.T k)).trans
      (Nat.mul_le_mul_left _ (terms_T k))
  refine le_antisymm (h p m) ?_
  have hh := h (p * LaurentPolynomial.T m) (-m)
  rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at hh
  exact hh

theorem not_unit_of_root (p : Polynomial ℂ) (z : ℂ) (hz : z ≠ 0) (hp : p.IsRoot z) :
    ¬ IsUnit p.toLaurent := by
  intro hu
  have h := hu.map (valueAt z hz)
  rw [valueAt_toLaurent, hp] at h
  exact not_isUnit_zero h

theorem irreducible_degree_of_constant_ne_zero (p : Polynomial ℂ)
    (h0 : p.eval 0 ≠ 0) (hi : Irreducible p.toLaurent) : p.natDegree ≤ 1 := by
  by_contra! hd
  have hp : p ≠ 0 := fun he => h0 (by simp [he])
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
    have h := Polynomial.degree_eq_natDegree hp
    rw [h]
    exact_mod_cast (show p.natDegree ≠ 0 by omega))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 ha
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hq0 : q.eval 0 ≠ 0 := by
    intro hz
    apply h0
    simp [hq, hz]
  have hqn : q ≠ 0 := fun he => hq0 (by simp [he])
  have hdeg : p.natDegree = 1 + q.natDegree := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero a) hqn, natDegree_X_sub_C]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root q (by
    rw [Polynomial.degree_eq_natDegree hqn]
    exact_mod_cast (show q.natDegree ≠ 0 by omega))
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hq0 hb
  have ha' : (X - C a : Polynomial ℂ).IsRoot a := by simp [Polynomial.IsRoot]
  have hfac := hi.isUnit_or_isUnit (show p.toLaurent = _ * _ by rw [hq, map_mul])
  exact hfac.elim (not_unit_of_root _ a ha0 ha') (not_unit_of_root _ b hb0 hb)

theorem irreducible_terms (y : L) (hy : Irreducible y) : terms y ≤ 2 := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow y
  have hi : Irreducible f.toLaurent := by
    rw [hf]
    exact irreducible_mul_iff.mpr (Or.inl ⟨hy, LaurentPolynomial.isUnit_T _⟩)
  have hfn : f ≠ 0 := Polynomial.toLaurent_ne_zero.mp hi.ne_zero
  let m := f.natTrailingDegree
  obtain ⟨p, hp⟩ : X ^ m ∣ f :=
    X_pow_dvd_iff.mpr (fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
  have hshift : f.toLaurent = p.toLaurent * LaurentPolynomial.T m := by
    rw [hp, map_mul, Polynomial.toLaurent_X_pow, mul_comm]
  have hpi : Irreducible p.toLaurent := by
    have h := irreducible_mul_iff.mp (hshift ▸ hi)
    exact h.elim And.left (fun hh => (hh.1.not_isUnit (LaurentPolynomial.isUnit_T _)).elim)
  have h0 : p.eval 0 ≠ 0 := by
    have he : f.coeff m = p.coeff 0 := by
      simpa [← hp] using (coeff_X_pow_mul p m 0)
    rw [← coeff_zero_eq_eval_zero, ← he]
    exact trailingCoeff_nonzero_iff_nonzero.mpr hfn
  have hdeg := irreducible_degree_of_constant_ne_zero p h0 hpi
  calc
    terms y = terms (y * LaurentPolynomial.T n) := (terms_mul_T y n).symm
    _ = terms f.toLaurent := by rw [hf]
    _ = terms p.toLaurent := by rw [hshift, terms_mul_T]
    _ = p.support.card := by
      simp [terms, support_toFinsupp]
    _ ≤ 2 := by
      have hb := Finset.card_le_card (p.supp_subset_range (m := 2) (by omega))
      simpa using hb

theorem uniform_terms {l : ℕ} (q : MvPolynomial (Fin l) ℂ) :
    ∃ M : ℕ, ∀ y : Fin l → L, (∀ j, Irreducible (y j)) →
      terms (MvPolynomial.aeval y q) ≤ M := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨1, fun y _ => by simpa using terms_const a⟩
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, fun y hy => ?_⟩
    rw [map_add]
    exact (terms_add _ _).trans (Nat.add_le_add (hA y hy) (hB y hy))
  | mul_X p j hp =>
    obtain ⟨A, hA⟩ := hp
    refine ⟨A * 2, fun y hy => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact (terms_mul _ _).trans (Nat.mul_le_mul (hA y hy) (irreducible_terms _ (hy j)))

def project (g : ℂ →ₗ[ℝ] ℝ) (p : Polynomial ℂ) : Polynomial ℝ :=
  ofFinsupp (AddMonoidAlgebra.ofCoeff (p.toFinsupp.coeff.mapRange g (map_zero g)))

@[simp]
theorem coeff_project (g : ℂ →ₗ[ℝ] ℝ) (p : Polynomial ℂ) (i : ℕ) :
    (project g p).coeff i = g (p.coeff i) := Finsupp.mapRange_apply (hf := map_zero g)

theorem eval_project (g : ℂ →ₗ[ℝ] ℝ) (p : Polynomial ℂ) (x : ℝ) :
    (project g p).eval x = g (p.eval (x : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : project g (p + q) = project g p + project g q := by ext; simp
    rw [hadd, eval_add, hp, hq, eval_add, map_add]
  | monomial d a =>
    have hm : project g (monomial d a) = monomial d (g a) := by
      ext i
      by_cases h : d = i <;> simp [coeff_monomial, h]
    rw [hm, eval_monomial, eval_monomial, ← Complex.ofReal_pow, mul_comm a]
    change g a * x ^ d = g (x ^ d • a)
    rw [map_smul]
    exact mul_comm _ _

theorem support_project (g : ℂ →ₗ[ℝ] ℝ) (p : Polynomial ℂ) :
    (project g p).support ⊆ p.support := by
  intro i hi
  simp only [mem_support_iff, coeff_project] at hi ⊢
  exact fun h => hi (by simp [h])

theorem some_nonzero_projection (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ g : ℂ →ₗ[ℝ] ℝ, project g p ≠ 0 := by
  by_contra! h
  apply hp
  ext i
  apply Complex.ext
  · have he := congrArg (fun q : Polynomial ℝ => q.coeff i) (h Complex.reLm)
    simpa using he
  · have he := congrArg (fun q : Polynomial ℝ => q.coeff i) (h Complex.imLm)
    simpa using he

theorem signVariations_le_terms (p : Polynomial ℝ) :
    p.signVariations ≤ p.support.card := by
  induction h : p.support.card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : p = 0
    · subst p
      simp
    · have hlt : p.eraseLead.support.card < n := h ▸ (eraseLead_support_card_lt hp)
      have hrec := ih _ hlt p.eraseLead rfl
      exact (signVariations_le_eraseLead_succ p).trans
        (by have he := card_support_eraseLead_add_one hp; omega)

theorem positive_roots_bound (p : Polynomial ℝ) (hp : p ≠ 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 < x ∧ p.eval x = 0) : s.card ≤ p.support.card := by
  have hm : s.val ≤ p.roots.filter (0 < ·) :=
    Finset.val_le_iff_val_subset.mpr (fun a ha =>
      Multiset.mem_filter.mpr ⟨(mem_roots hp).mpr (hs a ha).2, (hs a ha).1⟩)
  calc
    s.card ≤ (p.roots.filter (0 < ·)).card := Multiset.card_le_card hm
    _ = p.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
    _ ≤ p.signVariations := roots_countP_pos_le_signVariations p
    _ ≤ p.support.card := signVariations_le_terms p

theorem laurent_positive_roots_bound (p : L) (hp : p ≠ 0) (s : Finset ℝ)
    (hpos : ∀ x ∈ s, 0 < x)
    (hroot : ∀ (x : ℝ) (_hx : x ∈ s) (h0 : (x : ℂ) ≠ 0), valueAt (x : ℂ) h0 p = 0) :
    s.card ≤ terms p := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have hqn : q ≠ 0 := by
    intro hz
    have he := (LaurentPolynomial.isUnit_T (R := ℂ) n).ne_zero
    exact mul_ne_zero hp he (by simpa [hz] using hq.symm)
  obtain ⟨g, hg⟩ := some_nonzero_projection q hqn
  have hr : ∀ x ∈ s, 0 < x ∧ (project g q).eval x = 0 := by
    intro x hx
    refine ⟨hpos x hx, ?_⟩
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    have he : q.eval (x : ℂ) = 0 := by
      rw [← valueAt_toLaurent _ hx0, hq, map_mul, hroot x hx hx0, zero_mul]
    rw [eval_project, he, map_zero]
  calc
    s.card ≤ (project g q).support.card := positive_roots_bound _ hg s hr
    _ ≤ q.support.card := Finset.card_le_card (support_project _ _)
    _ = terms q.toLaurent := by simp [terms, support_toFinsupp]
    _ = terms p := by rw [hq, terms_mul_T]

abbrev toRat (p : Polynomial ℂ) : RatFunc ℂ := algebraMap _ _ p

theorem intoRat_toLaurent (p : Polynomial ℂ) : intoRat p.toLaurent = toRat p := by
  have he : intoRat.comp Polynomial.toLaurent = algebraMap (Polynomial ℂ) (RatFunc ℂ) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [intoRat]
    · simp [intoRat, LaurentPolynomial.eval₂_T]
  exact DFunLike.congr_fun he p

theorem intoRat_injective : Function.Injective intoRat := by
  have hzero (p : L) (hp : intoRat p = 0) : p = 0 := by
    obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
    have he := congrArg intoRat hq
    rw [intoRat_toLaurent, map_mul, hp, zero_mul] at he
    have hqz : q = 0 := (RatFunc.algebraMap_injective ℂ) (he.trans (map_zero _).symm)
    rw [hqz, map_zero] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero
  intro p q hpq
  exact sub_eq_zero.mp (hzero (p - q) (by rw [map_sub, hpq, sub_self]))

/-- The reduced presentation is valid if and only if any presentation is valid,
and has the same value as every valid presentation. -/
theorem substitutes_iff {l : ℕ} (q : MultiRat l) (y : Fin l → L) (v : RatFunc ℂ) :
    Substitutes q y v ↔ ∃ a b : MvPolynomial (Fin l) ℂ,
      MvPolynomial.aeval y b ≠ 0 ∧
      algebraMap (MvPolynomial (Fin l) ℂ) (MultiRat l) a /
        algebraMap (MvPolynomial (Fin l) ℂ) (MultiRat l) b = q ∧
      v = intoRat (MvPolynomial.aeval y a) / intoRat (MvPolynomial.aeval y b) := by
  let A := MvPolynomial (Fin l) ℂ
  let c := IsFractionRing.num A q
  let d := (IsFractionRing.den A q : A)
  let e : A →+* L := (MvPolynomial.aeval y).toRingHom
  have hcd : algebraMap A (MultiRat l) c / algebraMap A (MultiRat l) d = q :=
    IsFractionRing.mk'_num_den' A q
  change e d ≠ 0 ∧ v = intoRat (e c) / intoRat (e d) ↔ _
  constructor
  · rintro ⟨hd, hv⟩
    exact ⟨c, d, hd, hcd, hv⟩
  · rintro ⟨a, b, hb, hq, hv⟩
    change e b ≠ 0 at hb
    change v = intoRat (e a) / intoRat (e b) at hv
    have hb0 : b ≠ 0 := fun he => hb (by simp [he])
    have hi := FaithfulSMul.algebraMap_injective A (MultiRat l)
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A q).property
    have hprod : c * b = a * d := hi (by
      simp only [map_mul]
      exact (div_eq_div_iff (fun he => hd0 (hi (he.trans (map_zero _).symm)))
        (fun he => hb0 (hi (he.trans (map_zero _).symm)))).mp (hcd.trans hq.symm))
    obtain ⟨s, hs⟩ : d ∣ b :=
      (IsFractionRing.num_den_reduced A q).symm.dvd_of_dvd_mul_left
        (by rw [hprod]; exact dvd_mul_left _ _)
    have hdz : e d ≠ 0 := fun h => hb (by change e b = 0; rw [hs, map_mul, h, zero_mul])
    have hf (x : A) (hx : e x ≠ 0) : intoRat (e x) ≠ 0 :=
      fun h => hx (intoRat_injective (h.trans intoRat.map_zero.symm))
    refine ⟨hdz, hv.trans ?_⟩
    symm
    exact (div_eq_div_iff (hf d hdz) (hf b hb)).mpr
      (by simpa only [map_mul] using congrArg (fun p => intoRat (e p)) hprod)

theorem denominator_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    denominator R n ≠ 0 := by
  intro he
  have h := (eval_at_zero (R := R) n).2
  rw [he, eval_zero] at h
  exact zero_ne_one h

theorem step_div {F : Type*} [Field F] (p q : F) (hq : q ≠ 0) (hn : q ^ 2 - p ^ 2 ≠ 0) :
    2 * (p / q) / (1 - (p / q) ^ 2) = (2 * p * q) / (q ^ 2 - p ^ 2) := by
  have hh : 1 - (p / q) ^ 2 = (q ^ 2 - p ^ 2) / q ^ 2 := by
    field_simp
  rw [hh]
  field_simp

theorem orbit_coordinates (n : ℕ) :
    orbit n = toRat (numerator ℂ n) / toRat (denominator ℂ n) := by
  induction n with
  | zero => simp [orbit, numerator, denominator, coordinates]
  | succ n ih =>
    change step^[n + 1] RatFunc.X = _
    rw [Function.iterate_succ_apply']
    change step (orbit n) = _
    rw [ih, numerator_succ, denominator_succ]
    simp only [toRat, map_mul, map_sub, map_pow, map_ofNat]
    have hn := RatFunc.algebraMap_ne_zero (denominator_ne_zero (R := ℂ) (n + 1))
    rw [denominator_succ, map_sub, map_pow, map_pow] at hn
    simpa [step] using step_div (toRat (numerator ℂ n)) (toRat (denominator ℂ n))
      (RatFunc.algebraMap_ne_zero (denominator_ne_zero (R := ℂ) n)) hn

theorem denominator_zeros (n : ℕ) (z : ℂ) :
    (orbit n).denom.eval z = 0 ↔ (denominator ℂ n).eval z = 0 := by
  constructor
  · intro hz
    have h := RatFunc.denom_div_dvd (numerator ℂ n) (denominator ℂ n)
    rw [← orbit_coordinates] at h
    exact eval_eq_zero_of_dvd_of_eval_eq_zero h hz
  · intro hz
    have he := (RatFunc.num_mul_eq_mul_denom_iff
      (denominator_ne_zero (R := ℂ) n)).mpr (orbit_coordinates n)
    have h := congrArg (Polynomial.eval z) he
    simp only [eval_mul, hz, mul_zero, eq_comm (a := (0 : ℂ))] at h
    exact (mul_eq_zero.mp h).resolve_left (numerator_at_pole n z hz)

theorem map_coordinates {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (numerator R n).map f = numerator S n ∧ (denominator R n).map f = denominator S n := by
  induction n with
  | zero => simp [numerator, denominator, coordinates]
  | succ n ih => simp [numerator_succ, denominator_succ, Polynomial.map_mul, ih.1, ih.2]

theorem complex_pole_of_real (n : ℕ) (z : ℝ) (hz : (denominator ℝ n).eval z = 0) :
    (denominator ℂ n).eval (z : ℂ) = 0 := by
  rw [← (map_coordinates Complex.ofRealHom n).2, eval_map]
  exact (eval₂_at_apply (p := denominator ℝ n) Complex.ofRealHom z).trans
    (by rw [hz, map_zero])

theorem no_laurentification : ¬ HasLaurentification orbit := by
  intro h
  obtain ⟨l, N, -, -, q, y, hy, -, hblock⟩ := h
  let P := IsFractionRing.num (MvPolynomial (Fin l) ℂ) q
  let Q := (IsFractionRing.den (MvPolynomial (Fin l) ℂ) q : MvPolynomial (Fin l) ℂ)
  obtain ⟨M, hM⟩ := uniform_terms Q
  let n := max N (M + 1)
  let b : Fin l → L := fun i => y ((n + 1 - 1) * l + i.val)
  let A := MvPolynomial.aeval b P
  let B := MvPolynomial.aeval b Q
  have hn : N ≤ n + 1 := (le_max_left N (M + 1)).trans (Nat.le_succ n)
  obtain ⟨hB, he⟩ : B ≠ 0 ∧ orbit (n + 1) = intoRat A / intoRat B :=
    hblock (n + 1) hn
  rw [orbit_coordinates] at he
  have he' := (div_eq_div_iff
    (RatFunc.algebraMap_ne_zero (denominator_ne_zero (R := ℂ) (n + 1)))
    (fun he0 => hB (intoRat_injective (he0.trans intoRat.map_zero.symm)))).mp he
  have hL : (numerator ℂ (n + 1)).toLaurent * B = A * (denominator ℂ (n + 1)).toLaurent :=
    intoRat_injective (by simpa only [map_mul, intoRat_toLaurent] using he')
  obtain ⟨s, hcard, hs⟩ := pole_family n
  have hzeros (x : ℝ) (hx : x ∈ s) (h0 : (x : ℂ) ≠ 0) : valueAt (x : ℂ) h0 B = 0 := by
    have hden := complex_pole_of_real _ x (hs x hx).2
    have hva := congrArg (valueAt (x : ℂ) h0) hL
    simp only [map_mul, valueAt_toLaurent, hden, mul_zero] at hva
    exact (mul_eq_zero.mp hva).resolve_left (numerator_at_pole _ _ hden)
  have hle := (laurent_positive_roots_bound B hB s (fun x hx => (hs x hx).1) hzeros).trans
    (hM b (fun i => hy _))
  have hgt : M < 2 ^ n := (Nat.lt_of_succ_le (le_max_right N (M + 1))).trans n.lt_two_pow_self
  exact hgt.not_ge (hcard ▸ hle)

end

end MO324714

open OMA.S_mo_324714 MO324714 in
theorem OMA.solution : type_of% @OMA.S_mo_324714.main := by
  refine ⟨?_, ?_, no_laurentification⟩
  · exact (denominator_zeros 1 1).mpr (by simp [denominator, coordinates])
  · intro z n hz
    exact fun h =>
      (next_defined_at_pole n z ((denominator_zeros n z).mp hz)).1
        ((denominator_zeros (n + 1) z).mp h)
