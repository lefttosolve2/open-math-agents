import OMAStatements.S_mo_287713
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

namespace MO287713Proof

open Polynomial

-- 1. Pure 12-line Gaussian elimination: column independence over F persists over F'
private lemma col_indep_map {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') :
    ∀ {m d : ℕ} (M : Fin m → Fin d → F),
      (∀ c : Fin d → F, (∀ i, ∑ j, M i j * c j = 0) → ∀ j, c j = 0) →
      ∀ c : Fin d → F', (∀ i, ∑ j, φ (M i j) * c j = 0) → ∀ j, c j = 0 := by
  intro m d
  induction d with
  | zero => intro _ _ _ _ j; exact Fin.elim0 j
  | succ d ih =>
    intro M hM c hc
    have hex : ∃ i₀ : Fin m, M i₀ 0 ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := hM (fun j => if j = 0 then 1 else 0) (fun i => by
        rw [Finset.sum_eq_single 0]
        · simp [h i]
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ 0) h0) 0
      simp at h0
    rcases hex with ⟨i₀, hi₀⟩
    let M' : Fin m → Fin d → F :=
      fun i j => M i j.succ - M i 0 * (M i₀ 0)⁻¹ * M i₀ j.succ
    have hM' : ∀ c' : Fin d → F, (∀ i, ∑ j, M' i j * c' j = 0) → ∀ j, c' j = 0 := by
      intro c' hc'
      let c0 : F := -((M i₀ 0)⁻¹ * ∑ j, M i₀ j.succ * c' j)
      let cfull : Fin (d + 1) → F := Fin.cons c0 c'
      have hfull : ∀ i, ∑ j, M i j * cfull j = 0 := by
        intro i
        rw [Fin.sum_univ_succ]
        have hi := hc' i
        simp only [M', sub_mul, Finset.sum_sub_distrib] at hi
        simp only [cfull, Fin.cons_zero, Fin.cons_succ]
        have hpull : ∑ j : Fin d, M i 0 * (M i₀ 0)⁻¹ * M i₀ j.succ * c' j =
            M i 0 * (M i₀ 0)⁻¹ * ∑ j : Fin d, M i₀ j.succ * c' j := by
          rw [Finset.mul_sum]
          congr 1; ext j; ring
        rw [hpull] at hi
        have hc0 : c0 = -((M i₀ 0)⁻¹ * ∑ j, M i₀ j.succ * c' j) := rfl
        rw [hc0]
        linear_combination hi
      intro j
      exact hM cfull hfull j.succ
    have hc' : ∀ i, ∑ j, φ (M' i j) * c j.succ = 0 := by
      intro i
      have hi := hc i
      have hi0 := hc i₀
      rw [Fin.sum_univ_succ] at hi hi0
      have hsub : ∑ j : Fin d, φ (M' i j) * c j.succ =
          (∑ j : Fin d, φ (M i j.succ) * c j.succ) -
            φ (M i 0) * (φ (M i₀ 0))⁻¹ * (∑ j : Fin d, φ (M i₀ j.succ) * c j.succ) := by
        simp only [M', map_sub, map_mul, map_inv₀, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1; ext j; ring
      rw [hsub]
      have h1 : ∑ j : Fin d, φ (M i j.succ) * c j.succ = -(φ (M i 0) * c 0) :=
        eq_neg_of_add_eq_zero_right hi
      have h2 : ∑ j : Fin d, φ (M i₀ j.succ) * c j.succ = -(φ (M i₀ 0) * c 0) :=
        eq_neg_of_add_eq_zero_right hi0
      rw [h1, h2]
      have hφi₀ : φ (M i₀ 0) ≠ 0 := map_ne_zero_iff φ φ.injective |>.mpr hi₀
      field_simp [hφi₀]
      ring
    have hsucc : ∀ j : Fin d, c j.succ = 0 := ih M' hM' (fun j => c j.succ) hc'
    have h0 : c 0 = 0 := by
      have hi0 := hc i₀
      rw [Fin.sum_univ_succ] at hi0
      simp only [hsucc, mul_zero, Finset.sum_const_zero, add_zero] at hi0
      have hφi₀ : φ (M i₀ 0) ≠ 0 := map_ne_zero_iff φ φ.injective |>.mpr hi₀
      exact (mul_eq_zero.mp hi0).resolve_left hφi₀
    intro j
    refine Fin.cases h0 hsucc j

-- 2. Finite spanning + linearly independent extraction for any ring hom F →+* E
private lemma exists_indep_span_ext {F E : Type*} [Field F] [Field E] (ι : F →+* E)
    {d₀ : ℕ} (b₀ : Fin d₀ → E)
    (hb₀ : ∀ c : Fin d₀ → F, ∑ i, ι (c i) * b₀ i = 0 → ∀ i, c i = 0)
    (T : Finset E) :
    ∃ (d : ℕ) (b : Fin (d₀ + d) → E),
      (∀ i : Fin d₀, b (Fin.castAdd d i) = b₀ i) ∧
      (∀ c : Fin (d₀ + d) → F, ∑ i, ι (c i) * b i = 0 → ∀ i, c i = 0) ∧
      ∀ x ∈ T, ∃ c : Fin (d₀ + d) → F, x = ∑ i, ι (c i) * b i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0, fun i => b₀ (i.cast (Nat.add_zero d₀)), fun i => rfl, ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
    intro c hc i
    have h' := hb₀ (fun j => c (j.cast (Nat.add_zero d₀).symm)) (by
      simpa using hc) (i.cast (Nat.add_zero d₀))
    simpa using h'
  | @insert a S ha ih =>
    rcases ih with ⟨d, b, hcast, hind, hspan⟩
    by_cases hmem : ∃ c : Fin (d₀ + d) → F, a = ∑ i, ι (c i) * b i
    · refine ⟨d, b, hcast, hind, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hmem
      · exact hspan x hxS
    · let b' : Fin (d₀ + (d + 1)) → E :=
        fun i => if h : (i : ℕ) < d₀ + d then b ⟨i, h⟩ else a
      refine ⟨d + 1, b', ?_, ?_, ?_⟩
      · intro i
        have hlt : (Fin.castAdd (d + 1) i : ℕ) < d₀ + d := by
          have := i.isLt; simp; omega
        simp only [b', dif_pos hlt]
        exact hcast i
      · intro c hc
        have hsum : ∑ i : Fin (d₀ + (d + 1)), ι (c i) * b' i =
            (∑ i : Fin (d₀ + d), ι (c ⟨i, by omega⟩) * b i) +
            ι (c (Fin.last (d₀ + d))) * a := by
          have h1 := Fin.sum_univ_castSucc (n := d₀ + d) (fun i => ι (c i) * b' i)
          rw [show (∑ i : Fin (d₀ + (d + 1)), ι (c i) * b' i) =
              ∑ i : Fin ((d₀ + d) + 1), ι (c i) * b' i from rfl, h1]
          congr 1
          · congr 1; ext i
            have hlt : (i.castSucc : ℕ) < d₀ + d := i.isLt
            simp only [b', dif_pos hlt]; rfl
          · have hnot : ¬ ((Fin.last (d₀ + d) : Fin ((d₀ + d) + 1)) : ℕ) < d₀ + d := by simp
            simp only [b', dif_neg hnot]
        rw [hsum] at hc
        have hlast : c (Fin.last (d₀ + d)) = 0 := by
          by_contra hne
          apply hmem
          refine ⟨fun i => -(c (Fin.last (d₀ + d)))⁻¹ * c ⟨i, by omega⟩, ?_⟩
          have hι : ι (c (Fin.last (d₀ + d))) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hne
          have h1 : ι (c (Fin.last (d₀ + d))) * a = -∑ i : Fin (d₀ + d), ι (c ⟨i, by omega⟩) * b i :=
            eq_neg_of_add_eq_zero_right hc
          calc a = (ι (c (Fin.last (d₀ + d))))⁻¹ * (ι (c (Fin.last (d₀ + d))) * a) := by
                rw [inv_mul_cancel_left₀ hι]
            _ = (ι (c (Fin.last (d₀ + d))))⁻¹ * (-∑ i : Fin (d₀ + d), ι (c ⟨i, by omega⟩) * b i) := by
                rw [h1]
            _ = ∑ i : Fin (d₀ + d), ι (-(c (Fin.last (d₀ + d)))⁻¹ * c ⟨i, by omega⟩) * b i := by
                rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                congr 1; ext i; simp only [map_mul, map_neg, map_inv₀]; ring
        rw [hlast, map_zero, zero_mul, add_zero] at hc
        have hprev := hind (fun i => c ⟨i, by omega⟩) hc
        intro i
        by_cases hlt : (i : ℕ) < d₀ + d
        · exact hprev ⟨i, hlt⟩
        · have heq : i = Fin.last (d₀ + d) := by ext; simp; omega
          rw [heq]; exact hlast
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · let lastIdx : Fin (d₀ + (d + 1)) := ⟨d₀ + d, by omega⟩
          refine ⟨fun i => if i = lastIdx then 1 else 0, ?_⟩
          have hsum : ∑ i : Fin (d₀ + (d + 1)),
              ι (if i = lastIdx then 1 else 0) * b' i = x := by
            rw [Finset.sum_eq_single lastIdx]
            · have hnot : ¬ (lastIdx : ℕ) < d₀ + d := by simp [lastIdx]
              simp [b', dif_neg hnot]
            · intro i _ hi; simp [hi]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          exact hsum.symm
        · rcases hspan x hxS with ⟨c, rfl⟩
          refine ⟨fun i => if h : (i : ℕ) < d₀ + d then c ⟨i, h⟩ else 0, ?_⟩
          have h1 := Fin.sum_univ_castSucc (n := d₀ + d)
            (fun i : Fin ((d₀ + d) + 1) =>
              ι (if h : (i : ℕ) < d₀ + d then c ⟨i, h⟩ else 0) * b' i)
          rw [show (∑ i : Fin (d₀ + (d + 1)),
                ι (if h : (i : ℕ) < d₀ + d then c ⟨i, h⟩ else 0) * b' i) =
              ∑ i : Fin ((d₀ + d) + 1),
                ι (if h : (i : ℕ) < d₀ + d then c ⟨i, h⟩ else 0) * b' i from rfl, h1]
          have hlast0 : ¬ ((Fin.last (d₀ + d) : Fin ((d₀ + d) + 1)) : ℕ) < d₀ + d := by simp
          rw [dif_neg hlast0, map_zero, zero_mul, add_zero]
          congr 1; ext i
          have hlt : (i.castSucc : ℕ) < d₀ + d := i.isLt
          simp only [b', dif_pos hlt]; rfl

private lemma exists_indep_span {F E : Type*} [Field F] [Field E] (ι : F →+* E) (T : Finset E) :
    ∃ (d : ℕ) (b : Fin d → E),
      (∀ c : Fin d → F, ∑ i, ι (c i) * b i = 0 → ∀ i, c i = 0) ∧
      ∀ x ∈ T, ∃ c : Fin d → F, x = ∑ i, ι (c i) * b i := by
  rcases exists_indep_span_ext ι (Fin.elim0 : Fin 0 → E) (fun _ _ i => Fin.elim0 i) T
    with ⟨d, b, _, hind, hspan⟩
  refine ⟨d, fun i => b (i.cast (Nat.zero_add d).symm), ?_, ?_⟩
  · intro c hc i
    have h := hind (fun j => c (j.cast (Nat.zero_add d))) (by
      rw [← hc]
      refine Finset.sum_equiv (finCongr (Nat.zero_add d)) (fun _ => by simp) fun j _ => by
        simp [finCongr]) (i.cast (Nat.zero_add d).symm)
    simpa using h
  · intro x hx
    rcases hspan x hx with ⟨c, rfl⟩
    refine ⟨fun i => c (i.cast (Nat.zero_add d).symm), ?_⟩
    refine Finset.sum_equiv (finCongr (Nat.zero_add d)) (fun _ => by simp) fun j _ => by
      simp [finCongr]

private lemma sum_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

-- 3. Frobenius and expand helpers in CharP p
private lemma expand_frobenius_eq_pow {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : F[X]) : (g.map (frobenius F p)).expand F p = g ^ p := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, map_add, ih₁, ih₂, add_pow_char]
  | monomial n a =>
    rw [Polynomial.map_monomial, expand_monomial, monomial_pow, frobenius_def]

private lemma exists_expand_of_derivative_eq_zero {F : Type*} [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] {h : F[X]} (hd : derivative h = 0) :
    ∃ h₁ : F[X], h = h₁.expand F p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨∑ i ∈ Finset.range (h.natDegree + 1), C (h.coeff (p * i)) * X ^ i, ?_⟩
  ext n
  rw [map_sum]
  simp only [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hdiv : p ∣ n
  · rcases hdiv with ⟨q, rfl⟩
    by_cases hq : q < h.natDegree + 1
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hi
        have : p * q ≠ p * i := fun heq => hi (Nat.eq_of_mul_eq_mul_left hp heq).symm
        simp [this]
      · intro hnot; exact absurd (Finset.mem_range.mpr hq) hnot
    · rw [Finset.sum_eq_zero]
      · have hgt : h.natDegree < p * q := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have : h.natDegree < q := by omega
          nlinarith
        exact coeff_eq_zero_of_natDegree_lt hgt
      · intro i hi
        have hlt : i < h.natDegree + 1 := Finset.mem_range.mp hi
        have : p * q ≠ p * i := fun heq => by
          have := Nat.eq_of_mul_eq_mul_left hp heq; omega
        simp [this]
  · rw [Finset.sum_eq_zero]
    · have h0 : (derivative h).coeff (n - 1) = 0 := by rw [hd, coeff_zero]
      have hn : 1 ≤ n := by
        by_contra hlt; push Not at hlt
        have : n = 0 := by omega
        subst this; exact hdiv (dvd_zero p)
      rw [coeff_derivative, Nat.sub_add_cancel hn] at h0
      have hcast : ((n - 1 : ℕ) : F) + 1 = (n : F) := by
        rw [← Nat.cast_succ]
        exact congrArg Nat.cast (by omega)
      rw [hcast] at h0
      have hne : (n : F) ≠ 0 := by
        intro hzero
        exact hdiv ((CharP.cast_eq_zero_iff F p n).mp hzero)
      exact (mul_eq_zero.mp h0).resolve_right hne
    · intro i _
      have : n ≠ p * i := fun heq => hdiv ⟨i, heq⟩
      simp [this]

-- 4. Key lemma: for irreducible q in L[X], if g^2 | q.expand L p then q = C u * g_p
private lemma factor_in_frobenius_of_sq_dvd_expand {L : Type*} [Field L] (p : ℕ)
    [Fact p.Prime] [CharP L p] {q g : L[X]}
    (hq : Irreducible q) (hg : Irreducible g) (hsq : g * g ∣ q.expand L p) :
    ∃ u : Lˣ, q = C (u : L) * g.map (frobenius L p) := by
  classical
  have hp : p.Prime := Fact.out
  let gp : L[X] := g.map (frobenius L p)
  have hgp_exp : gp.expand L p = g ^ p := expand_frobenius_eq_pow p g
  have hq_dvd_gp : q ∣ gp := by
    by_contra hndvd
    have hcop : IsCoprime q gp := (hq.coprime_iff_not_dvd).mpr hndvd
    have hcop_exp : IsCoprime (q.expand L p) (gp.expand L p) := by
      rcases hcop with ⟨a, b, hab⟩
      refine ⟨a.expand L p, b.expand L p, ?_⟩
      simpa only [map_add, map_mul, map_one] using congrArg (expand L p) hab
    rw [hgp_exp] at hcop_exp
    have hg_q : g ∣ q.expand L p := dvd_trans (dvd_mul_right g g) hsq
    have hg_gp : g ∣ g ^ p := dvd_pow_self g hp.ne_zero
    exact hg.not_isUnit (hcop_exp.isUnit_of_dvd' hg_q hg_gp)
  have hq_exp_dvd : q.expand L p ∣ g ^ p := by
    rw [← hgp_exp]
    rcases hq_dvd_gp with ⟨w, hw⟩
    exact ⟨w.expand L p, by rw [hw, map_mul]⟩
  rcases (dvd_prime_pow hg.prime p).mp hq_exp_dvd with ⟨m, hmle, hass⟩
  rcases hass.symm with ⟨u, hu⟩
  -- hu : g ^ m * ↑u = q.expand L p
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · rw [pow_zero, one_mul] at hu
      have hunit : IsUnit (q.expand L p) := hu ▸ u.isUnit
      have hdeg0 : (q.expand L p).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [natDegree_expand] at hdeg0
      have hqdeg : q.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right hp.ne_zero
      have hqne : q ≠ 0 := hq.ne_zero
      exact hq.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hqne, hqdeg]; rfl))
    · rw [pow_one] at hu
      rcases hsq with ⟨w, hw⟩
      have h1 : g * g * w = g * (u : L[X]) := by rw [← hw, ← hu]
      have h2 : g * w = (u : L[X]) := mul_left_cancel₀ hg.ne_zero (by linear_combination h1)
      exact hg.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w * (u⁻¹ : L[X]ˣ), by
        rw [← mul_assoc, h2, Units.mul_inv]⟩)
  by_cases hmp : m = p
  · rw [hmp, ← hgp_exp] at hu
    have hu_deg : (u : L[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : L[X]) = C ((u : L[X]).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hu0_ne : (u : L[X]).coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hu_eq; exact u.ne_zero hu_eq
    let u0 : Lˣ := Units.mk0 ((u : L[X]).coeff 0) hu0_ne
    refine ⟨u0, ?_⟩
    have hexp_eq : (C (u0 : L) * gp).expand L p = q.expand L p := by
      rw [map_mul, expand_C, ← hu, mul_comm, hu_eq]; rfl
    exact (expand_injective hp.pos hexp_eq).symm
  · -- 2 ≤ m < p: differentiate to get derivative g = 0, contradicting Irreducible q!
    exfalso
    have hm_lt : m < p := lt_of_le_of_ne hmle hmp
    have hderiv_lhs : derivative (q.expand L p) = 0 := by
      rw [derivative_expand]
      simp
    have hu_deg : (u : L[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu_eq : (u : L[X]) = C ((u : L[X]).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hderiv_rhs : derivative (g ^ m * (u : L[X])) =
        C ((m : L) * (u : L[X]).coeff 0) * g ^ (m - 1) * derivative g := by
      rw [hu_eq, derivative_mul, derivative_C, mul_zero, add_zero, derivative_pow, C_mul,
        C_eq_natCast, coeff_C_zero]
      ring
    rw [← hu, hderiv_rhs] at hderiv_lhs
    have hm_ne : (m : L) ≠ 0 := by
      intro hz
      have hdiv := (CharP.cast_eq_zero_iff L p m).mp hz
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    have hu0_ne : (u : L[X]).coeff 0 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hu_eq; exact u.ne_zero hu_eq
    have hc_ne : C ((m : L) * (u : L[X]).coeff 0) ≠ 0 :=
      C_ne_zero.mpr (mul_ne_zero hm_ne hu0_ne)
    have hgp_ne : g ^ (m - 1) ≠ 0 := pow_ne_zero _ hg.ne_zero
    have hdg : derivative g = 0 :=
      (mul_eq_zero.mp hderiv_lhs).resolve_left (mul_ne_zero hc_ne hgp_ne)
    rcases exists_expand_of_derivative_eq_zero p hdg with ⟨g₀, rfl⟩
    have hu_exp : (C ((u : L[X]).coeff 0) * g₀ ^ m).expand L p = q.expand L p := by
      rw [map_mul, expand_C, map_pow, ← hu, hu_eq, coeff_C_zero, mul_comm]
    have hq_eq : q = C ((u : L[X]).coeff 0) * g₀ ^ m := (expand_injective hp.pos hu_exp).symm
    have hg₀_not_unit : ¬ IsUnit g₀ := by
      intro hunit
      have : IsUnit (g₀.expand L p) := hunit.map (expand L p)
      exact hg.not_isUnit this
    have hm_sub : m = (m - 1) + 1 := by omega
    rw [hm_sub, pow_succ] at hq_eq
    have hpow_not_unit : ¬ IsUnit (C ((u : L[X]).coeff 0) * g₀ ^ (m - 1)) := by
      intro hunit
      have hg_dvd : g₀ ∣ C ((u : L[X]).coeff 0) * g₀ ^ (m - 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self g₀ (by omega)) _
      exact hg₀_not_unit (isUnit_of_dvd_unit hg_dvd hunit)
    rw [← mul_assoc] at hq_eq
    rcases hq.isUnit_or_isUnit hq_eq with h1 | h2
    · exact hpow_not_unit h1
    · exact hg₀_not_unit h2

-- 5. Linear disjointness of K = Frac(k[x]) and L^p over K^p (L = Frac(k[[x]]))
private lemma coeToPowerSeries_inj {k : Type*} [Semiring k] :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := k)) := by
  intro a b h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using this

private noncomputable def fracMap {k : Type*} [Field k] :
    FractionRing (Polynomial k) →+* FractionRing (PowerSeries k) :=
  IsLocalization.map (M := nonZeroDivisors (Polynomial k)) (T := nonZeroDivisors (PowerSeries k))
    (FractionRing (PowerSeries k)) Polynomial.coeToPowerSeries.ringHom (by
      intro r hr
      change Polynomial.coeToPowerSeries.ringHom r ∈ nonZeroDivisors (PowerSeries k)
      rw [mem_nonZeroDivisors_iff_ne_zero] at hr ⊢
      exact (map_ne_zero_iff Polynomial.coeToPowerSeries.ringHom coeToPowerSeries_inj).mpr hr)

private lemma fracMap_algebraMap {k : Type*} [Field k] (r : Polynomial k) :
    fracMap (algebraMap (Polynomial k) (FractionRing (Polynomial k)) r) =
      algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (Polynomial.coeToPowerSeries.ringHom r) :=
  IsLocalization.map_eq (M := nonZeroDivisors (Polynomial k)) (T := nonZeroDivisors (PowerSeries k))
    (Q := FractionRing (PowerSeries k)) (g := Polynomial.coeToPowerSeries.ringHom) _ r

private lemma powerSeries_frobenius_coeff {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (s ^ p) =
      if p ∣ n then (PowerSeries.coeff (n / p) s) ^ p else 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (PowerSeries k) p := charP_of_injective_ringHom (PowerSeries.C (R := k)).injective p
  -- Prove by comparing with the truncated polynomial sum mod X^(n+1)!
  let f : k[X] := ∑ i ∈ Finset.range (n + 1), C (PowerSeries.coeff i s) * X ^ i
  have hdiff : ∀ j ≤ n, PowerSeries.coeff j (s - (f : PowerSeries k)) = 0 := by
    intro j hj
    rw [map_sub, Polynomial.coeff_coe]
    simp only [f, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hpow_diff : PowerSeries.coeff n (s ^ p - (f : PowerSeries k) ^ p) = 0 := by
    rw [← sub_pow_char]
    have hX : PowerSeries.X ^ (n + 1) ∣ s - (f : PowerSeries k) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      exact hdiff j (by omega)
    have hXp : PowerSeries.X ^ (n + 1) ∣ (s - (f : PowerSeries k)) ^ p :=
      dvd_trans (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ hp.pos))
        (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hX p)
    exact (PowerSeries.X_pow_dvd_iff.mp hXp) n (Nat.lt_succ_self n)
  have heq : PowerSeries.coeff n (s ^ p) = PowerSeries.coeff n ((f : PowerSeries k) ^ p) :=
    sub_eq_zero.mp (by simpa [map_sub] using hpow_diff)
  rw [heq, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hfp : f ^ p = ∑ i ∈ Finset.range (n + 1), C ((PowerSeries.coeff i s) ^ p) * X ^ (p * i) := by
    dsimp only [f]
    rw [sum_pow_char p]
    congr 1; ext i
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm i p]
  rw [hfp, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hdiv : p ∣ n
  · rw [if_pos hdiv]
    rcases hdiv with ⟨q, rfl⟩
    have hq_le : q < p * q + 1 := by
      have hp1 : 1 ≤ p := hp.one_le
      nlinarith
    rw [Finset.sum_eq_single q]
    · simp [Nat.mul_div_cancel_left q hp.pos]
    · intro i _ hi
      have : p * q ≠ p * i := fun h => hi (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
      simp [this]
    · intro hnot; exact absurd (Finset.mem_range.mpr hq_le) hnot
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro i _
    have : n ≠ p * i := fun h => hdiv ⟨i, h⟩
    simp [this]

private lemma linear_disjoint_frac_powerSeries {k : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {d : ℕ} (b : Fin d → FractionRing (Polynomial k))
    (hb : ∀ c : Fin d → FractionRing (Polynomial k), ∑ i, (c i) ^ p * b i = 0 → ∀ i, c i = 0)
    (c : Fin d → FractionRing (PowerSeries k))
    (hc : ∑ i, (c i) ^ p * fracMap (b i) = 0) : ∀ i, c i = 0 := by
  classical
  let R := Polynomial k
  let S := PowerSeries k
  let φ : R →+* S := Polynomial.coeToPowerSeries.ringHom
  let K := FractionRing R
  let L := FractionRing S
  let j : K →+* L := fracMap
  have hp : p.Prime := Fact.out
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP L p := charP_of_injective_ringHom (algebraMap k L).injective p
  -- Clear denominators of b_i in R: multiply each b_i by (D : K)^p where D ∈ R \ {0}
  have hden_b : ∃ D : R, D ≠ 0 ∧ ∀ i : Fin d, ∃ r : R, algebraMap R K r = algebraMap R K D * b i := by
    have : ∀ i : Fin d, ∃ r : R, ∃ s : nonZeroDivisors R, algebraMap R K r = algebraMap R K s * b i := by
      intro i
      rcases IsLocalization.mk'_surjective (nonZeroDivisors R) (b i) with ⟨⟨r, s⟩, hs⟩
      refine ⟨r, s, ?_⟩
      rw [← hs, IsLocalization.mk'_spec']
    choose r s hrs using this
    refine ⟨∏ i : Fin d, (s i : R), Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
    refine ⟨(∏ l ∈ Finset.univ.erase i, (s l : R)) * r i, ?_⟩
    rw [map_mul, hrs i, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rcases hden_b with ⟨D, hD0, hDb⟩
  choose rB hrB using hDb
  -- Replace b_i by b_i' = (D^(p-1)) * (D * b_i) = D^p * b_i = algebraMap R K (D^(p-1) * rB i)
  let r' : Fin d → R := fun i => D ^ (p - 1) * rB i
  have hr'_eq : ∀ i, algebraMap R K (r' i) = (algebraMap R K D) ^ p * b i := by
    intro i
    simp only [r', map_mul, map_pow, hrB i]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le]
  have hD_K : algebraMap R K D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hD0
  have hr'_indep : ∀ c0 : Fin d → K, ∑ i, (c0 i) ^ p * algebraMap R K (r' i) = 0 → ∀ i, c0 i = 0 := by
    intro c0 hc0 i
    have h1 : (algebraMap R K D) ^ p * ∑ l, (c0 l) ^ p * b l = 0 := by
      rw [Finset.mul_sum]
      simpa only [hr'_eq, mul_left_comm] using hc0
    have h2 : ∑ l, (c0 l) ^ p * b l = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero p hD_K)
    exact hb c0 h2 i
  -- Clear denominators of c_i in S: multiply c_i by E ∈ S \ {0}
  have hden_c : ∃ E : S, E ≠ 0 ∧ ∀ i : Fin d, ∃ s : S, algebraMap S L s = algebraMap S L E * c i := by
    have : ∀ i : Fin d, ∃ s : S, ∃ t : nonZeroDivisors S, algebraMap S L s = algebraMap S L t * c i := by
      intro i
      rcases IsLocalization.mk'_surjective (nonZeroDivisors S) (c i) with ⟨⟨s, t⟩, ht⟩
      refine ⟨s, t, ?_⟩
      rw [← ht, IsLocalization.mk'_spec']
    choose s t hst using this
    refine ⟨∏ i : Fin d, (t i : S), Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (t i).2, fun i => ?_⟩
    refine ⟨(∏ l ∈ Finset.univ.erase i, (t l : S)) * s i, ?_⟩
    rw [map_mul, hst i, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rcases hden_c with ⟨E, hE0, hEc⟩
  choose sC hsC using hEc
  have hE_L : algebraMap S L E ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hE0
  -- In S = k[[x]], we have ∑_i (sC i)^p * φ (r' i) = 0!
  have hsum_S : ∑ i : Fin d, (sC i) ^ p * φ (r' i) = 0 := by
    apply IsFractionRing.injective S L
    rw [map_zero, map_sum]
    have hstep : ∑ i : Fin d, algebraMap S L ((sC i) ^ p * φ (r' i)) =
        (algebraMap S L E) ^ p * (j (algebraMap R K D)) ^ p * ∑ i : Fin d, (c i) ^ p * j (b i) := by
      rw [Finset.mul_sum]
      congr 1; ext i
      rw [map_mul, map_pow, hsC i, mul_pow]
      have hcomm : algebraMap S L (φ (r' i)) = j (algebraMap R K (r' i)) :=
        (fracMap_algebraMap (r' i)).symm
      rw [hcomm, hr'_eq i, map_mul, map_pow]
      ring
    rw [hstep, hc, mul_zero]
  -- Extract a finite k^p-basis {e_u} of all coefficients of all r' i in k
  let coeffSet : Finset k :=
    Finset.univ.biUnion fun i : Fin d => (Finset.range ((r' i).natDegree + 1)).image fun n => (r' i).coeff n
  rcases exists_indep_span (frobenius k p) coeffSet with ⟨w, e, he_indep, he_span⟩
  -- Express each coeff n (r' i) = ∑ u, (coeffU i n u)^p * e u
  have hex_coeff : ∀ (i : Fin d) (n : ℕ), ∃ a : Fin w → k, (r' i).coeff n = ∑ u, (a u) ^ p * e u := by
    intro i n
    by_cases hn : n < (r' i).natDegree + 1
    · have hmem : (r' i).coeff n ∈ coeffSet :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩⟩
      rcases he_span _ hmem with ⟨a, ha⟩
      exact ⟨a, by simpa [frobenius_def] using ha⟩
    · refine ⟨0, ?_⟩
      simp [coeff_eq_zero_of_natDegree_lt (by omega : (r' i).natDegree < n), zero_pow hp.ne_zero]
  choose aU haU using hex_coeff
  -- Build polynomials C_pol (u, rem) i ∈ R such that r' i = ∑ u, ∑ rem : Fin p, C (e u) * X^rem * (C_pol (u, rem) i)^p!
  let degM : ℕ := Finset.univ.sup (fun i : Fin d => (r' i).natDegree) + 1
  let Cpol : (Fin w × Fin p) → Fin d → R := fun ur i =>
    ∑ q ∈ Finset.range (degM + 1), C (aU i (p * q + ur.2.val) ur.1) * X ^ q
  have hr'_decomp : ∀ i : Fin d,
      r' i = ∑ u : Fin w, ∑ rem : Fin p, C (e u) * X ^ rem.val * (Cpol (u, rem) i) ^ p := by
    intro i
    ext n
    change (r' i).coeff n =
      (∑ u : Fin w, (∑ rem : Fin p, C (e u) * X ^ rem.val * (Cpol (u, rem) i) ^ p : k[X]) : k[X]).coeff n
    simp only [finsetSum_coeff]
    -- Each (Cpol (u, rem) i)^p has coeff m = if p ∣ m then (aU i (m + rem) u)^p else 0
    have hCpow : ∀ u rem, (Cpol (u, rem) i) ^ p =
        ∑ q ∈ Finset.range (degM + 1), C ((aU i (p * q + rem.val) u) ^ p) * X ^ (p * q) := by
      intro u rem
      dsimp only [Cpol]
      rw [sum_pow_char p]
      congr 1; ext q
      rw [mul_pow, ← C_pow, ← pow_mul, mul_comm q p]
    simp_rw [hCpow, mul_assoc, coeff_C_mul]
    let r0 : Fin p := ⟨n % p, Nat.mod_lt n hp.pos⟩
    let q0 : ℕ := n / p
    have hnq : p * q0 + r0.val = n := Nat.div_add_mod n p
    have hcoeff_inner : ∀ (u : Fin w) (rem : Fin p),
        (X ^ rem.val * ∑ q ∈ Finset.range (degM + 1),
          C ((aU i (p * q + rem.val) u) ^ p) * X ^ (p * q)).coeff n =
          if rem = r0 ∧ q0 < degM + 1 then (aU i n u) ^ p else 0 := by
      intro u rem
      rw [Finset.mul_sum, finsetSum_coeff]
      have hterm : ∀ q, (X ^ rem.val * (C ((aU i (p * q + rem.val) u) ^ p) * X ^ (p * q))).coeff n =
          if p * q + rem.val = n then (aU i (p * q + rem.val) u) ^ p else 0 := by
        intro q
        have : X ^ rem.val * (C ((aU i (p * q + rem.val) u) ^ p) * X ^ (p * q)) =
            C ((aU i (p * q + rem.val) u) ^ p) * X ^ (p * q + rem.val) := by
          rw [pow_add]; ring
        rw [this, coeff_C_mul, coeff_X_pow]
        by_cases h : p * q + rem.val = n
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      by_cases hcond : rem = r0 ∧ q0 < degM + 1
      · rw [if_pos hcond]
        rcases hcond with ⟨rfl, hq0⟩
        rw [Finset.sum_eq_single q0]
        · rw [if_pos hnq, hnq]
        · intro q _ hq
          have : p * q + r0.val ≠ n := fun heq => hq (Nat.eq_of_mul_eq_mul_left hp.pos (by omega))
          rw [if_neg this]
        · intro hnot; exact absurd (Finset.mem_range.mpr hq0) hnot
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro q hq
        have hq_lt : q < degM + 1 := Finset.mem_range.mp hq
        have hne : p * q + rem.val ≠ n := by
          intro heq
          have hrem_eq : rem.val = n % p := by
            rw [← heq, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.isLt]
          have hq_eq : q = q0 := by
            have := congrArg (· / p) heq
            rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt rem.isLt, add_zero] at this
            exact this
          exact hcond ⟨Fin.ext hrem_eq, hq_eq ▸ hq_lt⟩
        rw [if_neg hne]
    simp_rw [hcoeff_inner]
    by_cases hq0 : q0 < degM + 1
    · rw [haU i n]
      congr 1; ext u
      rw [Finset.sum_eq_single r0]
      · simp [hq0, mul_comm]
      · intro rem _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
    · have hgt : (r' i).natDegree < n := by
        have hle : (r' i).natDegree < degM :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin d => (r' i).natDegree) (Finset.mem_univ i))
        have hp1 : 1 ≤ p := hp.one_le
        have : degM + 1 ≤ q0 := by omega
        nlinarith
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      symm
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro rem _
      simp [hq0]
  -- Now deduce that for EVERY (u, rem), ∑ i, (Cpol (u, rem) i)^p * (sC i)^p = 0 in S!
  -- Because sC i * φ (Cpol (u, rem) i) ∈ S, its p-th power only has multiples of p!
  have hzero_S : ∀ ur : Fin w × Fin p, ∑ i : Fin d, φ (Cpol ur i) * sC i = 0 := by
    intro ⟨u, rem⟩
    -- First show (∑ i, φ (Cpol (u, rem) i) * sC i)^p = 0 in S
    have hpow0 : (∑ i : Fin d, φ (Cpol (u, rem) i) * sC i) ^ p = 0 := by
      ext m
      rw [map_zero]
      by_cases hdiv : p ∣ m
      · rcases hdiv with ⟨q, rfl⟩
        -- Look at coeff (p * q + rem.val) of hsum_S = 0!
        have hcoef := congrArg (PowerSeries.coeff (p * q + rem.val)) hsum_S
        rw [map_zero, map_sum] at hcoef
        -- Expand r' i in hcoef using hr'_decomp
        have hexpand : ∀ i : Fin d,
            PowerSeries.coeff (p * q + rem.val) ((sC i) ^ p * φ (r' i)) =
            ∑ u' : Fin w, e u' * PowerSeries.coeff (p * q) (((φ (Cpol (u', rem) i)) * sC i) ^ p) := by
          intro i
          rw [hr'_decomp i, map_sum, Finset.mul_sum, map_sum]
          congr 1; ext u'
          rw [map_sum, Finset.mul_sum, map_sum]
          rw [Finset.sum_eq_single rem]
          · have h1 : (sC i) ^ p * φ (C (e u') * X ^ rem.val * (Cpol (u', rem) i) ^ p) =
                PowerSeries.C (e u') * (PowerSeries.X ^ rem.val * (φ (Cpol (u', rem) i) * sC i) ^ p) := by
              rw [map_mul, map_mul, map_pow, map_pow]
              have hC : φ (C (e u')) = PowerSeries.C (e u') := Polynomial.coe_C (e u')
              have hX : φ (X : R) = PowerSeries.X := Polynomial.coe_X
              rw [hC, hX, mul_pow]; ring
            rw [h1, PowerSeries.coeff_C_mul]
            congr 1
            rw [PowerSeries.coeff_X_pow_mul']
            simp
          · intro rem' _ hne
            have h1 : (sC i) ^ p * φ (C (e u') * X ^ rem'.val * (Cpol (u', rem') i) ^ p) =
                PowerSeries.C (e u') * (PowerSeries.X ^ rem'.val * (φ (Cpol (u', rem') i) * sC i) ^ p) := by
              rw [map_mul, map_mul, map_pow, map_pow]
              have hC : φ (C (e u')) = PowerSeries.C (e u') := Polynomial.coe_C (e u')
              have hX : φ (X : R) = PowerSeries.X := Polynomial.coe_X
              rw [hC, hX, mul_pow]; ring
            rw [h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · have hndiv : ¬ p ∣ (p * q + rem.val - rem'.val) := by
                intro ⟨t, ht⟩
                have hrem : rem.val = rem'.val := by
                  have h1 : p * q + rem.val = p * t + rem'.val := by omega
                  have h2 := congrArg (· % p) h1
                  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.isLt,
                    Nat.mod_eq_of_lt rem'.isLt] at h2
                  exact h2
                exact hne (Fin.ext hrem).symm
              rw [powerSeries_frobenius_coeff p _ _, if_neg hndiv, mul_zero]
            · rw [mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ rem) hnot
        simp_rw [hexpand] at hcoef
        rw [Finset.sum_comm] at hcoef
        have hlin : ∑ u' : Fin w, frobenius k p (∑ i : Fin d, PowerSeries.coeff q (φ (Cpol (u', rem) i) * sC i)) * e u' = 0 := by
          rw [← hcoef]
          congr 1; ext u'
          rw [← Finset.mul_sum, mul_comm]
          congr 1
          rw [frobenius_def, sum_pow_char p]
          congr 1; ext i
          rw [powerSeries_frobenius_coeff p _ _, if_pos (dvd_mul_right p q),
            Nat.mul_div_cancel_left q hp.pos]
        have hu0 := he_indep _ hlin u
        rw [powerSeries_frobenius_coeff p _ _, if_pos (dvd_mul_right p q),
          Nat.mul_div_cancel_left q hp.pos, map_sum, hu0, zero_pow hp.ne_zero]
      · rw [powerSeries_frobenius_coeff p _ _, if_neg hdiv]
    by_contra hne
    exact pow_ne_zero p hne hpow0
  -- Map hzero_S to L: ∑ i, j (algebraMap R K (Cpol ur i)) * c i = 0!
  -- Wait: Cpol ur i is in R ⊆ K, and we prove its columns are K-linearly independent!
  let M : (Fin w × Fin p) → Fin d → K := fun ur i => algebraMap R K (Cpol ur i)
  have hM_indep : ∀ v : Fin d → K, (∀ ur, ∑ i, M ur i * v i = 0) → ∀ i, v i = 0 := by
    intro v hv
    apply hr'_indep v
    have hdecomp_K : ∀ i : Fin d,
        algebraMap R K (r' i) = ∑ u : Fin w, ∑ rem : Fin p,
          algebraMap R K (C (e u) * X ^ rem.val) * (M (u, rem) i) ^ p := by
      intro i
      conv_lhs => rw [hr'_decomp i]
      rw [map_sum]; congr 1; ext u
      rw [map_sum]; congr 1; ext rem
      rw [map_mul, map_pow]
    simp_rw [hdecomp_K, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro rem _
    have hfactor : ∑ i : Fin d, (v i) ^ p * (algebraMap R K (C (e u) * X ^ rem.val) * (M (u, rem) i) ^ p) =
        algebraMap R K (C (e u) * X ^ rem.val) * (∑ i : Fin d, M (u, rem) i * v i) ^ p := by
      rw [sum_pow_char p, Finset.mul_sum]
      congr 1; ext i; rw [mul_pow]; ring
    rw [hfactor, hv (u, rem), zero_pow hp.ne_zero, mul_zero]
  have hM_L : ∀ ur : Fin w × Fin p, ∑ i : Fin d, j (M ur i) * c i = 0 := by
    intro ur
    have hE_mul : algebraMap S L E * ∑ i : Fin d, j (M ur i) * c i = 0 := by
      rw [Finset.mul_sum]
      have : ∑ i : Fin d, algebraMap S L E * (j (M ur i) * c i) =
          algebraMap S L (∑ i : Fin d, φ (Cpol ur i) * sC i) := by
        rw [map_sum]; congr 1; ext i
        rw [map_mul, hsC i]
        have hcomm : algebraMap S L (φ (Cpol ur i)) = j (algebraMap R K (Cpol ur i)) :=
          (fracMap_algebraMap (Cpol ur i)).symm
        rw [hcomm]; dsimp only [M]; ring
      rw [this, hzero_S ur, map_zero]
    exact (mul_eq_zero.mp hE_mul).resolve_left hE_L
  -- Reindex Fin w × Fin p by Fintype.equivFin to invoke col_indep_map!
  let eqv := Fintype.equivFin (Fin w × Fin p)
  exact col_indep_map j (fun idx i => M (eqv.symm idx) i)
    (fun v hv => hM_indep v (fun ur => by simpa using hv (eqv ur)))
    c (fun idx => hM_L (eqv.symm idx))

-- 6. Main field-level theorem: Squarefree h in K[y] → Squarefree (h.map j) in L[y]!
private lemma finset_gcd_bezout {K : Type*} [Field K] {d : ℕ} (Q : Fin d → K[X]) :
    ∃ D : K[X], (∀ t : Fin d, D ∣ Q t) ∧ ∃ A : Fin d → K[X], D = ∑ t : Fin d, A t * Q t := by
  classical
  have hgen : ∀ (S : Finset (Fin d)),
      ∃ D : K[X], (∀ t ∈ S, D ∣ Q t) ∧ ∃ A : Fin d → K[X], D = ∑ t ∈ S, A t * Q t := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _), 0, by simp⟩
    | @insert a S' ha ihS =>
      rcases ihS with ⟨D', hD'dvd, A', hD'eq⟩
      refine ⟨EuclideanDomain.gcd D' (Q a), ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact EuclideanDomain.gcd_dvd_right D' (Q t)
        · exact dvd_trans (EuclideanDomain.gcd_dvd_left D' (Q a)) (hD'dvd t htS)
      · let u := EuclideanDomain.gcdA D' (Q a)
        let v := EuclideanDomain.gcdB D' (Q a)
        refine ⟨fun t => if t = a then v else u * A' t, ?_⟩
        rw [Finset.sum_insert ha]
        dsimp only
        rw [if_pos rfl, EuclideanDomain.gcd_eq_gcd_ab D' (Q a)]
        change D' * u + Q a * v = v * Q a + ∑ x ∈ S', (if x = a then v else u * A' x) * Q x
        rw [hD'eq, Finset.sum_mul, add_comm, mul_comm (Q a) v]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        have hta : t ≠ a := fun h => ha (h ▸ ht)
        rw [if_neg hta]; ring
  rcases hgen Finset.univ with ⟨D, hD, A, hA⟩
  exact ⟨D, fun t => hD t (Finset.mem_univ t), A, hA⟩

private lemma squarefree_map_field {k : Type*} [Field k] (N : ℕ)
    (h : (FractionRing (Polynomial k))[X]) (hdeg : h.natDegree ≤ N) (hsq : Squarefree h) :
    Squarefree (h.map fracMap) := by
  classical
  let R := Polynomial k
  let S := PowerSeries k
  let φ : R →+* S := Polynomial.coeToPowerSeries.ringHom
  let K := FractionRing R
  let L := FractionRing S
  let j : K →+* L := fracMap
  have hj_inj : Function.Injective j := j.injective
  induction N using Nat.strong_induction_on generalizing h with
  | h N ih =>
    have hne : h ≠ 0 := hsq.ne_zero
    by_cases hd0 : h.natDegree = 0
    · have hu : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hne, hd0]; rfl)
      exact (hu.map (Polynomial.mapRingHom j)).squarefree
    · by_cases hirr : Irreducible h
      · by_cases hderiv : derivative h = 0
        · -- derivative h = 0 implies CharP k p with p prime!
          rcases CharP.exists k with ⟨p, hp_char⟩
          have : CharP k p := hp_char
          have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
          have : CharP L p := charP_of_injective_ringHom (algebraMap k L).injective p
          have hp_prime : p.Prime := by
            rcases CharP.char_is_prime_or_zero k p with hp' | rfl
            · exact hp'
            · exfalso
              have : CharZero K := CharP.charP_to_charZero K
              have hlc : (derivative h).coeff (h.natDegree - 1) = (h.natDegree : K) * h.leadingCoeff := by
                rw [coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0),
                  Polynomial.coeff_natDegree, mul_comm]
                have hcast : ((h.natDegree - 1 : ℕ) : K) + 1 = (h.natDegree : K) := by
                  rw [← Nat.cast_succ]
                  exact congrArg Nat.cast (by have := Nat.pos_of_ne_zero hd0; omega)
                rw [hcast]
              rw [hderiv, coeff_zero] at hlc
              have hn0 : (h.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hd0
              exact mul_ne_zero hn0 (leadingCoeff_ne_zero.mpr hne) hlc.symm
          have : Fact p.Prime := ⟨hp_prime⟩
          rcases exists_expand_of_derivative_eq_zero p hderiv with ⟨h₁, hh₁⟩
          have hh₁_deg : h₁.natDegree < h.natDegree := by
            rw [hh₁, natDegree_expand]
            have h1pos : 0 < h₁.natDegree := by
              by_contra hz
              have : h₁.natDegree = 0 := by omega
              rw [hh₁, natDegree_expand, this, zero_mul] at hd0
              exact hd0 rfl
            have hp2 : 2 ≤ p := hp_prime.two_le
            nlinarith
          have hh₁_irr : Irreducible h₁ := by
            refine ⟨fun hu => hirr.not_isUnit (hh₁ ▸ hu.map (expand K p)), fun a b hab => ?_⟩
            have hab' : h = a.expand K p * b.expand K p := by rw [hh₁, hab, map_mul]
            rcases hirr.isUnit_or_isUnit hab' with ha | hb
            · left
              have hda : (a.expand K p).natDegree = 0 := natDegree_eq_zero_of_isUnit ha
              rw [natDegree_expand] at hda
              have ha0 : a.natDegree = 0 := (mul_eq_zero.mp hda).resolve_right hp_prime.ne_zero
              have hane : a ≠ 0 := fun hz => by subst hz; rw [zero_mul] at hab; exact hne (by rw [hh₁, hab, map_zero])
              exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hane, ha0]; rfl)
            · right
              have hdb : (b.expand K p).natDegree = 0 := natDegree_eq_zero_of_isUnit hb
              rw [natDegree_expand] at hdb
              have hb0 : b.natDegree = 0 := (mul_eq_zero.mp hdb).resolve_right hp_prime.ne_zero
              have hbne : b ≠ 0 := fun hz => by subst hz; rw [mul_zero] at hab; exact hne (by rw [hh₁, hab, map_zero])
              exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hbne, hb0]; rfl)
          have hh₁_sqL : Squarefree (h₁.map j) :=
            ih h₁.natDegree (lt_of_lt_of_le hh₁_deg hdeg) h₁ le_rfl hh₁_irr.squarefree
          -- Suppose for contradiction ¬ Squarefree (h.map j)
          by_contra hnsq
          rw [Squarefree] at hnsq
          push Not at hnsq
          rcases hnsq with ⟨g0, hg0_dvd, hg0_nu⟩
          have hmap_ne : h.map j ≠ 0 := Polynomial.map_ne_zero hne
          have hg0_ne : g0 ≠ 0 := fun hz => by
            subst hz; rw [zero_mul, zero_dvd_iff] at hg0_dvd; exact hmap_ne hg0_dvd
          rcases WfDvdMonoid.exists_irreducible_factor hg0_nu hg0_ne with ⟨g, hg_irr, hg_dvd_g0⟩
          have hg_sq_dvd : g * g ∣ (h₁.map j).expand L p := by
            have h1 : g * g ∣ g0 * g0 := mul_dvd_mul hg_dvd_g0 hg_dvd_g0
            have h2 : h.map j = (h₁.map j).expand L p := by
              rw [hh₁, Polynomial.map_expand]
            rw [← h2]
            exact dvd_trans h1 hg0_dvd
          -- Find an irreducible factor q of h₁.map j such that g ∣ q.expand L p
          have hex_q : ∃ q : L[X], Irreducible q ∧ q ∣ h₁.map j ∧ g ∣ q.expand L p := by
            have hfac : ∀ (fL : L[X]), fL ≠ 0 → g ∣ fL.expand L p →
                ∃ q : L[X], Irreducible q ∧ q ∣ fL ∧ g ∣ q.expand L p := by
              intro fL
              induction fL using WfDvdMonoid.induction_on_irreducible with
              | zero => intro h0; exact absurd rfl h0
              | unit u hu =>
                intro _ hdvd
                exfalso
                exact hg_irr.not_isUnit (isUnit_of_dvd_unit hdvd (hu.map (expand L p)))
              | mul a b ha hbirr ihb =>
                intro _ hdvd
                rw [map_mul] at hdvd
                rcases hg_irr.prime.dvd_or_dvd hdvd with hga | hgb
                · exact ⟨b, hbirr, dvd_mul_right b a, hga⟩
                · rcases ihb ha hgb with ⟨q, hqi, hqd, hqg⟩
                  exact ⟨q, hqi, dvd_mul_of_dvd_right hqd b, hqg⟩
            exact hfac (h₁.map j) (Polynomial.map_ne_zero hh₁_irr.ne_zero)
              (dvd_trans (dvd_mul_right g g) hg_sq_dvd)
          rcases hex_q with ⟨q, hq_irr, hq_dvd, hg_dvd_q⟩
          rcases hq_dvd with ⟨rL, hrL⟩
          have hcop_qr : IsCoprime q rL := by
            refine (hq_irr.coprime_iff_not_dvd).mpr fun hqr => ?_
            have : q * q ∣ h₁.map j := by rw [hrL]; exact mul_dvd_mul_left q hqr
            exact hq_irr.not_isUnit (hh₁_sqL q this)
          have hcop_exp : IsCoprime (q.expand L p) (rL.expand L p) := by
            rcases hcop_qr with ⟨a, b, hab⟩
            refine ⟨a.expand L p, b.expand L p, ?_⟩
            simpa only [map_add, map_mul, map_one] using congrArg (expand L p) hab
          have hgg_q : g * g ∣ q.expand L p := by
            have hcop_gg : IsCoprime (g * g) (rL.expand L p) := by
              have hc1 : IsCoprime g (rL.expand L p) :=
                (hg_irr.coprime_iff_not_dvd).mpr fun hgr =>
                  hg_irr.not_isUnit (hcop_exp.isUnit_of_dvd' hg_dvd_q hgr)
              exact hc1.mul_left hc1
            rw [hrL, map_mul] at hg_sq_dvd
            exact hcop_gg.dvd_of_dvd_mul_right hg_sq_dvd
          rcases factor_in_frobenius_of_sq_dvd_expand p hq_irr hg_irr hgg_q with ⟨uL, hq_eq⟩
          -- So q' := g.map (frobenius L p) divides h₁.map j and has degree ≥ 1!
          let q' : L[X] := g.map (frobenius L p)
          have hq'_dvd : q' ∣ h₁.map j := by
            refine ⟨C (uL : L) * rL, ?_⟩
            rw [hrL, hq_eq]; ring
          have hq'_deg : 1 ≤ q'.natDegree := by
            have hg_deg : 1 ≤ g.natDegree := by
              by_contra hlt
              have hg0 : g.natDegree = 0 := by omega
              exact hg_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
                rw [degree_eq_natDegree hg_irr.ne_zero, hg0]; rfl))
            have : q'.natDegree = g.natDegree :=
              Polynomial.natDegree_map_eq_of_injective (frobenius L p).injective g
            omega
          -- Now use linear disjointness to show h₁ is divisible by a nonconstant polynomial in K^p[y]!
          let coeffsK : Finset K :=
            (Finset.range (h₁.natDegree + 1)).image fun i => h₁.coeff i
          rcases exists_indep_span (frobenius K p) coeffsK with ⟨d, bK, hbK_indep, hbK_span⟩
          have hcoeff_h₁ : ∀ n : ℕ, ∃ c : Fin d → K, h₁.coeff n = ∑ t, (c t) ^ p * bK t := by
            intro n
            by_cases hn : n < h₁.natDegree + 1
            · rcases hbK_span _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩) with ⟨c, hc⟩
              exact ⟨c, by simpa [frobenius_def] using hc⟩
            · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (by omega : h₁.natDegree < n), zero_pow hp_prime.ne_zero]⟩
          choose cK hcK using hcoeff_h₁
          let QK : Fin d → K[X] := fun t =>
            ∑ n ∈ Finset.range (h₁.natDegree + 1), C (cK n t) * X ^ n
          have hh₁_decomp : h₁ = ∑ t : Fin d, C (bK t) * (QK t).map (frobenius K p) := by
            ext n
            rw [finsetSum_coeff, hcK n]
            congr 1; ext t
            rw [coeff_C_mul, coeff_map, frobenius_def, mul_comm]
            congr 1
            dsimp only [QK]
            rw [finsetSum_coeff]
            simp only [coeff_C_mul, coeff_X_pow]
            by_cases hn : n < h₁.natDegree + 1
            · rw [Finset.sum_eq_single n]
              · simp
              · intro i _ hi; simp [hi.symm]
              · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
            · rw [Finset.sum_eq_zero]
              · have h0 : h₁.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hcK n] at h0
                rw [hbK_indep (fun t => cK n t) (by simpa [frobenius_def] using h0) t]
              · intro i hi
                have : n ≠ i := by have := Finset.mem_range.mp hi; omega
                simp [this]
          -- Extend j ∘ bK to an L^p-independent set spanning all coefficients of r' (where h₁.map j = q' * r')
          rcases hq'_dvd with ⟨r', hr'⟩
          have hjbK_indep : ∀ c : Fin d → L, ∑ t, frobenius L p (c t) * j (bK t) = 0 → ∀ t, c t = 0 :=
            linear_disjoint_frac_powerSeries p bK (fun c hc => hbK_indep c (by simpa [frobenius_def] using hc))
          let coeffsR' : Finset L :=
            (Finset.range (r'.natDegree + 1)).image fun i => r'.coeff i
          rcases exists_indep_span_ext (frobenius L p) (fun t => j (bK t)) hjbK_indep coeffsR'
            with ⟨d₂, bL, hbL_cast, hbL_indep, hbL_span⟩
          have hcoeff_r' : ∀ n : ℕ, ∃ c : Fin (d + d₂) → L, r'.coeff n = ∑ t, (c t) ^ p * bL t := by
            intro n
            by_cases hn : n < r'.natDegree + 1
            · rcases hbL_span _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩) with ⟨c, hc⟩
              exact ⟨c, by simpa [frobenius_def] using hc⟩
            · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (by omega : r'.natDegree < n), zero_pow hp_prime.ne_zero]⟩
          choose cL hcL using hcoeff_r'
          let RL : Fin (d + d₂) → L[X] := fun t =>
            ∑ n ∈ Finset.range (r'.natDegree + 1), C (cL n t) * X ^ n
          have hr'_decomp : r' = ∑ t : Fin (d + d₂), C (bL t) * (RL t).map (frobenius L p) := by
            ext n
            rw [finsetSum_coeff, hcL n]
            congr 1; ext t
            rw [coeff_C_mul, coeff_map, frobenius_def, mul_comm]
            congr 1
            dsimp only [RL]
            rw [finsetSum_coeff]
            simp only [coeff_C_mul, coeff_X_pow]
            by_cases hn : n < r'.natDegree + 1
            · rw [Finset.sum_eq_single n]
              · simp
              · intro i _ hi; simp [hi.symm]
              · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
            · rw [Finset.sum_eq_zero]
              · have h0 : r'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hcL n] at h0
                rw [hbL_indep (fun t => cL n t) (by simpa [frobenius_def] using h0) t]
              · intro i hi
                have : n ≠ i := by have := Finset.mem_range.mp hi; omega
                simp [this]
          -- Compare coeff n of h₁.map j = q' * r' using L^p-independence of bL!
          have hq'_dvd_QK : ∀ t : Fin d, q' ∣ ((QK t).map (frobenius K p)).map j := by
            intro t
            refine ⟨(RL (Fin.castAdd d₂ t)).map (frobenius L p), ?_⟩
            ext n
            have hcoef := congrArg (fun P : L[X] => P.coeff n) hr'
            -- LHS: coeff n of h₁.map j
            have hlhs : (h₁.map j).coeff n =
                ∑ u : Fin (d + d₂),
                  frobenius L p (if hu : u.val < d then j ((QK ⟨u.val, hu⟩).coeff n) else 0) * bL u := by
              rw [hh₁_decomp, Polynomial.map_sum, finsetSum_coeff]
              rw [Fin.sum_univ_add]
              have hright0 : ∑ u : Fin d₂,
                  frobenius L p (if hu : (Fin.natAdd d u).val < d then j ((QK ⟨_, hu⟩).coeff n) else 0) * bL (Fin.natAdd d u) = 0 := by
                apply Finset.sum_eq_zero; intro u _
                simp
              rw [hright0, add_zero]
              congr 1; ext u
              have hlt : (Fin.castAdd d₂ u).val < d := u.isLt
              rw [dif_pos hlt, hbL_cast u, Polynomial.map_mul, Polynomial.map_C, coeff_C_mul,
                Polynomial.map_map, coeff_map, mul_comm]
              congr 1
              have hcomm : j.comp (frobenius K p) = (frobenius L p).comp j := by
                ext x; simp [frobenius_def]
              rw [hcomm, RingHom.comp_apply]
              have hu_eq : (⟨(Fin.castAdd d₂ u).val, hlt⟩ : Fin d) = u := by ext; rfl
              rw [hu_eq]
            have hrhs : (q' * r').coeff n =
                ∑ u : Fin (d + d₂),
                  frobenius L p ((g * RL u).coeff n) * bL u := by
              rw [hr'_decomp, Finset.mul_sum, finsetSum_coeff]
              congr 1; ext u
              have : q' * (C (bL u) * (RL u).map (frobenius L p)) =
                  C (bL u) * (g * RL u).map (frobenius L p) := by
                dsimp only [q']
                rw [Polynomial.map_mul]; ring
              rw [this, coeff_C_mul, coeff_map, mul_comm]
            rw [hlhs, hrhs] at hcoef
            have hdiff0 : ∑ u : Fin (d + d₂),
                frobenius L p ((if hu : u.val < d then j ((QK ⟨u.val, hu⟩).coeff n) else 0) - (g * RL u).coeff n) * bL u = 0 := by
              simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hcoef, sub_self]
            have hu0 := hbL_indep _ hdiff0 (Fin.castAdd d₂ t)
            have hlt : (Fin.castAdd d₂ t).val < d := t.isLt
            rw [dif_pos hlt] at hu0
            have heq : j ((QK t).coeff n) = (g * RL (Fin.castAdd d₂ t)).coeff n := sub_eq_zero.mp hu0
            have hcomm : j.comp (frobenius K p) = (frobenius L p).comp j := by
              ext x; simp [frobenius_def]
            rw [Polynomial.map_map, hcomm, coeff_map, RingHom.comp_apply, heq]
            have : q' * (RL (Fin.castAdd d₂ t)).map (frobenius L p) =
                (g * RL (Fin.castAdd d₂ t)).map (frobenius L p) := by
              dsimp only [q']; rw [Polynomial.map_mul]
            rw [this, coeff_map]
          -- Take D = gcd of QK t in the PID K[X]: D divides every QK t AND D = ∑ A_t * QK t!
          rcases finset_gcd_bezout QK with ⟨D, hDdvd, A, hDeq⟩
          let Dp : K[X] := D.map (frobenius K p)
          have hDp_dvd_h₁ : Dp ∣ h₁ := by
            rw [hh₁_decomp]
            apply Finset.dvd_sum
            intro t _
            exact dvd_mul_of_dvd_right (Polynomial.map_dvd (frobenius K p) (hDdvd t)) _
          have hq'_dvd_Dp : q' ∣ Dp.map j := by
            have hDp_eq : Dp.map j =
                ∑ t : Fin d, ((A t).map (frobenius K p)).map j * ((QK t).map (frobenius K p)).map j := by
              dsimp only [Dp]
              rw [hDeq, Polynomial.map_sum, Polynomial.map_sum]
              congr 1; ext t
              rw [Polynomial.map_mul, Polynomial.map_mul]
            rw [hDp_eq]
            apply Finset.dvd_sum
            intro t _
            exact dvd_mul_of_dvd_right (hq'_dvd_QK t) _
          have hDp_ne : Dp ≠ 0 := fun hz => hh₁_irr.ne_zero (zero_dvd_iff.mp (hz ▸ hDp_dvd_h₁))
          have hDp_deg : 1 ≤ Dp.natDegree := by
            have h1 := Polynomial.natDegree_le_of_dvd hq'_dvd_Dp (Polynomial.map_ne_zero hDp_ne)
            rw [Polynomial.natDegree_map_eq_of_injective hj_inj] at h1
            omega
          have hDp_not_unit : ¬ IsUnit Dp := fun hu => by
            have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
          rcases hDp_dvd_h₁ with ⟨w, hw⟩
          rcases hh₁_irr.isUnit_or_isUnit hw with h1 | h2
          · exact hDp_not_unit h1
          · -- h₁ = Dp * w with w a unit, so h = h₁.expand = D^p * w.expand!
            have hD_deg : 1 ≤ D.natDegree := by
              have : Dp.natDegree = D.natDegree :=
                Polynomial.natDegree_map_eq_of_injective (frobenius K p).injective D
              omega
            have hD_not_unit : ¬ IsUnit D := fun hu => by
              have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            have hh_pow : h = D * (D ^ (p - 1) * w.expand K p) := by
              rw [hh₁, hw, map_mul, expand_frobenius_eq_pow p D, ← mul_assoc, ← pow_succ',
                Nat.sub_add_cancel hp_prime.one_le]
            rcases hirr.isUnit_or_isUnit hh_pow with h1' | h2'
            · exact hD_not_unit h1'
            · have hD_dvd : D ∣ D ^ (p - 1) * w.expand K p :=
                dvd_mul_of_dvd_left (dvd_pow_self D (by have := hp_prime.two_le; omega)) _
              exact hD_not_unit (isUnit_of_dvd_unit hD_dvd h2')
        · -- derivative h ≠ 0 and Irreducible h: h is separable!
          have hndvd : ¬ h ∣ derivative h := by
            intro hdvd
            have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv
            have hlt : (derivative h).natDegree < h.natDegree :=
              Polynomial.natDegree_derivative_lt hd0
            omega
          have hsep : h.Separable := (hirr.coprime_iff_not_dvd).mpr hndvd
          exact (hsep.map (f := j)).squarefree
      · -- h is reducible: split h = a * b with smaller degrees!
        have hnu : ¬ IsUnit h := fun hu => hd0 (natDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr
        push Not at hirr
        rcases hirr hnu with ⟨a, b, hab, ha_nu, hb_nu⟩
        have ha_ne : a ≠ 0 := fun hz => hne (by rw [hab, hz, zero_mul])
        have hb_ne : b ≠ 0 := fun hz => hne (by rw [hab, hz, mul_zero])
        have ha_pos : 0 < a.natDegree := by
          by_contra hz
          have ha0 : a.natDegree = 0 := by omega
          exact ha_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha_ne, ha0]; rfl))
        have hb_pos : 0 < b.natDegree := by
          by_contra hz
          have hb0 : b.natDegree = 0 := by omega
          exact hb_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb_ne, hb0]; rfl))
        have hdeg_sum : h.natDegree = a.natDegree + b.natDegree := by
          rw [hab, Polynomial.natDegree_mul ha_ne hb_ne]
        have hsq_ab : Squarefree (a * b) := hab ▸ hsq
        have hsq_a : Squarefree a := hsq_ab.of_mul_left
        have hsq_b : Squarefree b := hsq_ab.of_mul_right
        have hsq_aL : Squarefree (a.map j) := ih a.natDegree (by omega) a le_rfl hsq_a
        have hsq_bL : Squarefree (b.map j) := ih b.natDegree (by omega) b le_rfl hsq_b
        have hcop_ab : IsCoprime a b := by
          have hg : IsUnit (EuclideanDomain.gcd a b) := by
            apply hsq
            rw [hab]
            exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
          rcases hg.exists_right_inv with ⟨u, hu⟩
          refine ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, ?_⟩
          have heq := EuclideanDomain.gcd_eq_gcd_ab a b
          linear_combination hu - u * heq
        have hcop_abL : IsCoprime (a.map j) (b.map j) := hcop_ab.map (Polynomial.mapRingHom j)
        rw [hab, Polynomial.map_mul]
        intro u hu
        by_contra hnu
        have hu_ne : u ≠ 0 := fun hz => by
          subst hz; rw [zero_mul, zero_dvd_iff] at hu
          exact (Polynomial.map_ne_zero (f := j) hne) (by rw [hab, Polynomial.map_mul]; exact hu)
        rcases WfDvdMonoid.exists_irreducible_factor hnu hu_ne with ⟨p0, hp0, hp0_dvd⟩
        have hp0_sq : p0 * p0 ∣ a.map j * b.map j := dvd_trans (mul_dvd_mul hp0_dvd hp0_dvd) hu
        rcases hp0.prime.dvd_or_dvd (dvd_trans (dvd_mul_right p0 p0) hp0_sq) with hpa | hpb
        · have hcop_pb : IsCoprime (p0 * p0) (b.map j) := by
            have hc1 : IsCoprime p0 (b.map j) :=
              (hp0.coprime_iff_not_dvd).mpr fun hpb => hp0.not_isUnit (hcop_abL.isUnit_of_dvd' hpa hpb)
            exact hc1.mul_left hc1
          exact hp0.not_isUnit (hsq_aL p0 (hcop_pb.dvd_of_dvd_mul_right hp0_sq))
        · have hcop_pa : IsCoprime (p0 * p0) (a.map j) := by
            have hc1 : IsCoprime p0 (a.map j) :=
              (hp0.coprime_iff_not_dvd).mpr fun hpa => hp0.not_isUnit (hcop_abL.isUnit_of_dvd' hpa hpb)
            exact hc1.mul_left hc1
          exact hp0.not_isUnit (hsq_bL p0 (hcop_pa.dvd_of_dvd_mul_left hp0_sq))

-- 7. Gauss's lemma lifting Squarefree from k[x][y] to Frac(k[x])[y]
private lemma squarefree_map_frac {k : Type*} [Field k] {f : (k[X])[X]} (hf : Squarefree f) :
    Squarefree (f.map (algebraMap k[X] (FractionRing k[X]))) := by
  classical
  let R := k[X]
  let K := FractionRing R
  intro u hu
  have hne : f.map (algebraMap R K) ≠ 0 := by
    intro h0
    exact hf.ne_zero ((Polynomial.map_injective _ (IsFractionRing.injective R K)) (by simpa using h0))
  have hu_ne : u ≠ 0 := fun hz => by
    subst hz; rw [zero_mul, zero_dvd_iff] at hu; exact hne hu
  by_cases hudeg : u.natDegree = 0
  · exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hu_ne, hudeg]; rfl)
  · exfalso
    -- Clear denominators of u in R = k[X]
    have hden : ∃ d : R, d ≠ 0 ∧ ∃ v : R[X], v.map (algebraMap R K) = C (algebraMap R K d) * u := by
      have : ∀ i ∈ Finset.range (u.natDegree + 1),
          ∃ r : R, ∃ s : nonZeroDivisors R, algebraMap R K r = algebraMap R K s * u.coeff i := by
        intro i _
        rcases IsLocalization.mk'_surjective (nonZeroDivisors R) (u.coeff i) with ⟨⟨r, s⟩, hs⟩
        exact ⟨r, s, by rw [← hs, IsLocalization.mk'_spec']⟩
      choose r s hrs using this
      let d : R := ∏ i ∈ Finset.range (u.natDegree + 1), if hi : i ∈ Finset.range (u.natDegree + 1) then (s i hi : R) else 1
      have hd0 : d ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi; rw [dif_pos hi]; exact nonZeroDivisors.ne_zero (s i hi).2
      refine ⟨d, hd0, ∑ i ∈ Finset.range (u.natDegree + 1),
        C (if hi : i ∈ Finset.range (u.natDegree + 1) then
          (∏ l ∈ (Finset.range (u.natDegree + 1)).erase i,
            if hl : l ∈ Finset.range (u.natDegree + 1) then (s l hl : R) else 1) * r i hi
        else 0) * X ^ i, ?_⟩
      ext n
      rw [coeff_map, coeff_C_mul]
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow]
      by_cases hn : n < u.natDegree + 1
      · have hmem : n ∈ Finset.range (u.natDegree + 1) := Finset.mem_range.mpr hn
        rw [Finset.sum_eq_single n]
        · rw [if_pos rfl, mul_one, dif_pos hmem, map_mul, hrs n hmem, ← mul_assoc, ← map_mul]
          congr 2
          have hmul := Finset.prod_erase_mul (Finset.range (u.natDegree + 1))
            (fun l => if hl : l ∈ Finset.range (u.natDegree + 1) then (s l hl : R) else 1) hmem
          rw [dif_pos hmem] at hmul
          exact hmul
        · intro i _ hi; simp [hi.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        intro i hi
        have : n ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [this]
    rcases hden with ⟨d, hd0, v, hv⟩
    have hv_ne : v ≠ 0 := fun hz => by
      subst hz; rw [Polynomial.map_zero] at hv
      exact mul_ne_zero (C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd0)) hu_ne hv.symm
    let p0 : R[X] := v.primPart
    have hp0_prim : p0.IsPrimitive := v.isPrimitive_primPart
    have hv_eq : C v.content * p0 = v := v.eq_C_content_mul_primPart.symm
    have hcont_ne : v.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hv_ne
    have hp0_dvd_K : (p0 * p0).map (algebraMap R K) ∣ f.map (algebraMap R K) := by
      rw [Polynomial.map_mul]
      have hu_assoc : p0.map (algebraMap R K) ∣ u := by
        refine ⟨C ((algebraMap R K d)⁻¹ * algebraMap R K v.content), ?_⟩
        have h1 : C (algebraMap R K v.content) * p0.map (algebraMap R K) = C (algebraMap R K d) * u := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, hv_eq, hv]
        have hdK : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd0
        calc u = C (algebraMap R K d)⁻¹ * (C (algebraMap R K d) * u) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdK, C_1, one_mul]
          _ = C (algebraMap R K d)⁻¹ * (C (algebraMap R K v.content) * p0.map (algebraMap R K)) := by rw [h1]
          _ = p0.map (algebraMap R K) * C ((algebraMap R K d)⁻¹ * algebraMap R K v.content) := by
              rw [C_mul]; ring
      exact dvd_trans (mul_dvd_mul hu_assoc hu_assoc) hu
    have hp0_dvd_R : p0 * p0 ∣ f :=
      (IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map K (hp0_prim.mul hp0_prim)).mpr hp0_dvd_K
    have hp0_unit : IsUnit p0 := hf p0 hp0_dvd_R
    have hp0_deg0 : p0.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hp0_unit
    have hv_deg0 : v.natDegree = 0 := by
      rw [← hv_eq, Polynomial.natDegree_C_mul hcont_ne, hp0_deg0]
    have hu_deg0 : u.natDegree = 0 := by
      have hdK : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd0
      have h1 : (v.map (algebraMap R K)).natDegree = u.natDegree := by
        rw [hv, Polynomial.natDegree_C_mul hdK]
      rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K), hv_deg0] at h1
      exact h1.symm
    exact hudeg hu_deg0

end MO287713Proof

open Polynomial MO287713Proof in
theorem OMA.solution : type_of% @OMA.S_mo_287713.main := by
  intro k _ f hf
  let R := Polynomial k
  let S := PowerSeries k
  let φ : R →+* S := Polynomial.coeToPowerSeries.ringHom
  let K := FractionRing R
  let L := FractionRing S
  let j : K →+* L := fracMap
  intro g hg
  by_cases hg0 : g.natDegree = 0
  · -- Degree 0 in y: g = C s for s ∈ k[[x]]
    have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
    by_cases hconst : PowerSeries.constantCoeff (g.coeff 0) = 0
    · exfalso
      have hX_dvd : PowerSeries.X ∣ g.coeff 0 := PowerSeries.X_dvd_iff.mpr hconst
      have hX2_dvd : C (PowerSeries.X ^ 2) ∣ f.map φ := by
        have h1 : C (PowerSeries.X ^ 2) ∣ g * g := by
          rw [hgC, ← C_mul, sq]
          exact map_dvd C (mul_dvd_mul hX_dvd hX_dvd)
        exact dvd_trans h1 hg
      have hCX2_dvd_f : (C Polynomial.X) * (C Polynomial.X) ∣ f := by
        rw [← C_mul, ← sq]
        rcases hX2_dvd with ⟨w, hw⟩
        have hcoeff_dvd : ∀ n : ℕ, Polynomial.X ^ 2 ∣ f.coeff n := by
          intro n
          rw [Polynomial.X_pow_dvd_iff]
          intro m hm
          have hc := congrArg (fun P : S[X] => PowerSeries.coeff m (P.coeff n)) hw
          rw [coeff_map, coeff_C_mul] at hc
          have h0 : PowerSeries.coeff m (PowerSeries.X ^ 2 * w.coeff n) = 0 :=
            (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) m hm
          rw [h0] at hc
          change PowerSeries.coeff m (Polynomial.coeToPowerSeries.ringHom (f.coeff n)) = 0 at hc
          rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at hc
          exact hc
        choose q hq using hcoeff_dvd
        refine ⟨∑ n ∈ Finset.range (f.natDegree + 1), C (q n) * X ^ n, ?_⟩
        apply Polynomial.ext; intro n
        rw [coeff_C_mul, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow]
        by_cases hn : n < f.natDegree + 1
        · rw [Finset.sum_eq_single n]
          · simp [hq n]
          · intro i _ hi; simp [hi.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
        · rw [Finset.sum_eq_zero, mul_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
          intro i hi
          have : n ≠ i := by have := Finset.mem_range.mp hi; omega
          simp [this]
      have hunit : IsUnit (C (Polynomial.X : R) : R[X]) := hf _ hCX2_dvd_f
      have hX_unit : IsUnit (Polynomial.X : R) := Polynomial.isUnit_C.mp hunit
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hX_unit
      simp at hdeg
    · rw [hgC]
      exact Polynomial.isUnit_C.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit hconst))
  · -- Degree ≥ 1 in y: map to L[y] and contradict squarefree_map_field!
    exfalso
    have hsq_K : Squarefree (f.map (algebraMap R K)) := squarefree_map_frac hf
    have hsq_L : Squarefree ((f.map (algebraMap R K)).map j) :=
      squarefree_map_field _ _ le_rfl hsq_K
    have hcomm : (f.map (algebraMap R K)).map j = (f.map φ).map (algebraMap S L) := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      apply RingHom.ext; intro r
      exact fracMap_algebraMap r
    rw [hcomm] at hsq_L
    have hgL_dvd : g.map (algebraMap S L) * g.map (algebraMap S L) ∣ (f.map φ).map (algebraMap S L) := by
      rw [← Polynomial.map_mul]
      exact Polynomial.map_dvd (algebraMap S L) hg
    have hgL_unit : IsUnit (g.map (algebraMap S L)) := hsq_L _ hgL_dvd
    have hgL_deg : (g.map (algebraMap S L)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hgL_unit
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective S L)] at hgL_deg
    exact hg0 hgL_deg

