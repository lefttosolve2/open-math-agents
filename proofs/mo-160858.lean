/-
AI-assisted (Claude). Credit @timlantin.

mo-160858: a biquadratic X^4 + u X^2 + v that is not irreducible over ZMod (p^r)
splits as a product of two monic quadratics.

Proof, following the asker's self-answer on MathOverflow 160858 (GreginGre):
over a ring R with an element pi such that pi^r = 0 and every element is a unit
or a multiple of pi, every polynomial g with some unit coefficient satisfies
g * w = m with w a unit and m monic (successive approximation modulo pi^n, the
Hensel step being done by division with remainder by the monic approximant).
Hence a factorization f = g * h into non-units gives f = m1 * m2 with m1, m2
monic of positive degree.  If a factor is linear, X + a, then f(-a) = 0 and
f = (X^2 - a^2) (X^2 + u + a^2) since f is a polynomial in X^2.
-/
import OMAStatements.S_mo_160858

namespace OMA.P160858

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Unit-times-monic preparation. -/
theorem prep (π : R) (r : ℕ) (hπ : π ^ r = 0) (hd : ∀ x : R, IsUnit x ∨ π ∣ x)
    (g : R[X]) (hg : ¬ C π ∣ g) :
    ∃ w m : R[X], IsUnit w ∧ m.Monic ∧ g * w = m := by
  classical
  have hx : (C π : R[X]) ^ r = 0 := by rw [← C_pow, hπ, C_0]
  -- the top unit coefficient
  have hex : ∃ i, ¬ π ∣ g.coeff i := by
    by_contra hcon
    push Not at hcon
    exact hg ((C_dvd_iff_dvd_coeff _ _).2 hcon)
  obtain ⟨i0, hi0⟩ := hex
  have hi0u : IsUnit (g.coeff i0) := (hd _).resolve_right hi0
  have hi0le : i0 ≤ g.natDegree := by
    by_contra hlt
    push Not at hlt
    exact hi0 (by rw [coeff_eq_zero_of_natDegree_lt hlt]; exact dvd_zero _)
  set d := Nat.findGreatest (fun i => IsUnit (g.coeff i)) g.natDegree with hddef
  have hdu : IsUnit (g.coeff d) :=
    Nat.findGreatest_spec (P := fun i => IsUnit (g.coeff i)) hi0le hi0u
  have hdgt : ∀ i, d < i → π ∣ g.coeff i := by
    intro i hi
    by_cases hin : i ≤ g.natDegree
    · have hnu : ¬ IsUnit (g.coeff i) :=
        Nat.findGreatest_is_greatest (P := fun i => IsUnit (g.coeff i)) hi hin
      exact (hd _).resolve_left hnu
    · push Not at hin
      rw [coeff_eq_zero_of_natDegree_lt hin]
      exact dvd_zero _
  obtain ⟨c, hc⟩ := hdu
  -- induction: approximate modulo (C π)^(n+1)
  have key : ∀ n : ℕ, ∃ w m e : R[X], IsUnit w ∧ m.Monic ∧
      g * w = m + (C π) ^ (n + 1) * e := by
    intro n
    induction n with
    | zero =>
      set a : R := ((c⁻¹ : Rˣ) : R) with ha
      have hca : g.coeff d * a = 1 := by rw [← hc, ha]; exact c.mul_inv
      set q : R[X] := ∑ i ∈ Finset.range d, monomial i (g.coeff i * a) with hq
      have hqc : ∀ j, q.coeff j = if j < d then g.coeff j * a else 0 := by
        intro j
        rw [hq, finsetSum_coeff]
        simp only [coeff_monomial]
        rw [Finset.sum_ite_eq' (Finset.range d) j]
        simp only [Finset.mem_range]
      have hqdeg : q.degree < (d : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        rw [hqc, if_neg (by omega)]
      have hmon : (X ^ d + q : R[X]).Monic := monic_X_pow_add hqdeg
      have hdvd : C π ∣ g * C a - (X ^ d + q) := by
        rw [C_dvd_iff_dvd_coeff]
        intro j
        rw [coeff_sub, coeff_add, coeff_mul_C, coeff_X_pow, hqc]
        rcases lt_trichotomy j d with hj | hj | hj
        · rw [if_neg (by omega), if_pos hj]; simp
        · subst hj; rw [if_pos rfl, if_neg (by omega), hca]; simp
        · rw [if_neg (by omega), if_neg (by omega)]
          simpa using Dvd.dvd.mul_right (hdgt j hj) a
      obtain ⟨e, he⟩ := hdvd
      refine ⟨C a, X ^ d + q, e, ?_, hmon, ?_⟩
      · exact (Units.isUnit c⁻¹).map C
      · rw [zero_add, pow_one, ← he]; ring
    | succ n ih =>
      obtain ⟨w, m, e, hw, hm, hgw⟩ := ih
      set s := e %ₘ m with hs
      set t := e /ₘ m with ht
      have hdiv : s + m * t = e := modByMonic_add_div e m
      have hsdeg : s.degree < m.degree := degree_modByMonic_lt e hm
      have hnil : IsNilpotent ((C π) ^ (n + 1) * t) := by
        refine ⟨r, ?_⟩
        rw [mul_pow, ← pow_mul, mul_comm (n + 1) r, pow_mul, hx, zero_pow (Nat.succ_ne_zero n),
          zero_mul]
      refine ⟨w * (1 - (C π) ^ (n + 1) * t), m + (C π) ^ (n + 1) * s,
        (C π) ^ n * (-(m * t ^ 2 + s * t)), ?_, ?_, ?_⟩
      · exact hw.mul hnil.isUnit_one_sub
      · apply hm.add_of_left
        refine lt_of_le_of_lt ?_ hsdeg
        rw [← C_pow, ← smul_eq_C_mul]
        exact degree_smul_le _ _
      · rw [← mul_assoc, hgw, ← hdiv]
        ring
  obtain ⟨w, m, e, hw, hm, hgw⟩ := key r
  refine ⟨w, m, hw, hm, ?_⟩
  rw [hgw, pow_succ, hx, zero_mul, zero_mul, add_zero]

/-- A monic unit polynomial is 1. -/
theorem monic_unit_eq_one (W : R[X]) (hW : W.Monic) (hu : IsUnit W) : W = 1 := by
  rw [← hW.natDegree_eq_zero]
  by_contra hne
  have h := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 hu).2 W.natDegree hne
  rw [coeff_natDegree, hW.leadingCoeff] at h
  exact not_isNilpotent_one h

/-- The abstract statement. -/
theorem abstract (π : R) (r : ℕ) (hπ : π ^ r = 0) (hd : ∀ x : R, IsUnit x ∨ π ∣ x)
    (u v : R) (hirr : ¬ Irreducible (X ^ 4 + C u * X ^ 2 + C v : R[X])) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧
      X ^ 4 + C u * X ^ 2 + C v = g * h := by
  set f : R[X] := X ^ 4 + C u * X ^ 2 + C v with hf
  have hfm : f.Monic := by rw [hf]; monicity!
  have hfd : f.natDegree = 4 := by rw [hf]; compute_degree!
  have hπu : ¬ IsUnit π := by
    intro h
    have := h.pow r
    rw [hπ] at this
    exact not_isUnit_zero this
  have hfnd : ¬ C π ∣ f := by
    intro h
    have h1 := (C_dvd_iff_dvd_coeff _ _).1 h f.natDegree
    rw [coeff_natDegree, hfm.leadingCoeff] at h1
    exact hπu (isUnit_of_dvd_one h1)
  have hfnu : ¬ IsUnit f := by
    intro h
    have := monic_unit_eq_one f hfm h
    rw [this, natDegree_one] at hfd
    omega
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨a, b, hab, hna, hnb⟩ := hirr hfnu
  have hand : ¬ C π ∣ a := fun h => hfnd (hab ▸ Dvd.dvd.mul_right h b)
  have hbnd : ¬ C π ∣ b := fun h => hfnd (hab ▸ Dvd.dvd.mul_left h a)
  obtain ⟨w1, m1, hw1, hm1, e1⟩ := prep π r hπ hd a hand
  obtain ⟨w2, m2, hw2, hm2, e2⟩ := prep π r hπ hd b hbnd
  have hprod : f * (w1 * w2) = m1 * m2 := by rw [hab, ← e1, ← e2]; ring
  have hWm : (w1 * w2).Monic := by
    have h12 : (f * (w1 * w2)).Monic := by rw [hprod]; exact hm1.mul hm2
    have hl : (f * (w1 * w2)).leadingCoeff = (w1 * w2).leadingCoeff := by
      rw [leadingCoeff_monic_mul hfm]
    unfold Monic at h12 ⊢
    rw [← hl]; exact h12
  have hW1 : w1 * w2 = 1 := monic_unit_eq_one _ hWm (hw1.mul hw2)
  rw [hW1, mul_one] at hprod
  have hm1ne : m1.natDegree ≠ 0 := by
    intro h0
    rw [hm1.natDegree_eq_zero] at h0
    rw [h0] at e1
    exact hna (IsUnit.of_mul_eq_one _ e1)
  have hm2ne : m2.natDegree ≠ 0 := by
    intro h0
    rw [hm2.natDegree_eq_zero] at h0
    rw [h0] at e2
    exact hnb (IsUnit.of_mul_eq_one _ e2)
  have hsum : m1.natDegree + m2.natDegree = 4 := by
    rw [← hm1.natDegree_mul hm2, ← hprod, hfd]
  -- a linear monic factor gives a quadratic splitting
  have lin : ∀ m n : R[X], m.Monic → m.natDegree = 1 → f = m * n →
      ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.natDegree = 2 ∧ h.natDegree = 2 ∧ f = g * h := by
    intro m n hm hm1d hmn
    have hmX : m = X + C (m.coeff 0) := hm.eq_X_add_C hm1d
    set α := m.coeff 0 with hα
    have hev : eval (-α) f = 0 := by
      rw [hmn, eval_mul, hmX]; simp
    have hrel : α ^ 4 + u * α ^ 2 + v = 0 := by
      rw [hf] at hev
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
      linear_combination hev
    have hv : v = -(α ^ 2) * (u + α ^ 2) := by linear_combination hrel
    refine ⟨X ^ 2 + C (-(α ^ 2)), X ^ 2 + C (u + α ^ 2), monic_X_pow_add_C _ two_ne_zero,
      monic_X_pow_add_C _ two_ne_zero, natDegree_X_pow_add_C, natDegree_X_pow_add_C, ?_⟩
    rw [hf, hv]
    simp only [C_neg, C_add, C_mul, C_pow]
    ring
  have h3 : m1.natDegree = 1 ∨ m1.natDegree = 2 ∨ m2.natDegree = 1 := by omega
  rcases h3 with h | h | h
  · exact lin m1 m2 hm1 h hprod
  · exact ⟨m1, m2, hm1, hm2, h, by omega, hprod⟩
  · exact lin m2 m1 hm2 h (by rw [hprod, mul_comm])

end OMA.P160858

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_160858.main := by
  intro p r hp hr u v hirr
  have : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hπ : ((p : ℕ) : ZMod (p ^ r)) ^ r = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hd : ∀ x : ZMod (p ^ r), IsUnit x ∨ ((p : ℕ) : ZMod (p ^ r)) ∣ x := by
    intro x
    rw [← ZMod.natCast_zmod_val x]
    by_cases hpx : p ∣ x.val
    · right
      exact Nat.cast_dvd_cast hpx
    · left
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp).2 hpx).symm
  exact OMA.P160858.abstract _ r hπ hd _ _ hirr
