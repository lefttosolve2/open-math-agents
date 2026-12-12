import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.EquicharZeroDescent)
-- Credit: @Oceanswave

/-!
# Spread-Out Descent from Algebraic Power Series in Characteristic 0 to Prime Characteristic

This file proves `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1.H2`:
given a tuple `a : Fin n → MvPowerSeries (Fin d) k` of power series algebraic over
`MvPolynomial (Fin d) k` (for a field `k` of characteristic `0`) solving a finite system of
polynomial equations over `ℤ[X₀, …, X_{d-1}]` with `a ν₀ ≠ 0`, there exist a prime `p`, a finite
field `kp` of characteristic `p`, and a solution `yp : Fin n → MvPowerSeries (Fin d) kp` with
`yp ν₀ ≠ 0`.

## Proof outline

1. **Finite-generation of coefficient ring**: for each algebraic power series `f` over `k[X]`,
   take a minimal-degree annihilating polynomial `P`, grade `MvPowerSeries (Fin d) k` by total
   degree into `PowerSeries (MvPolynomial (Fin d) k)`, and use a first-order Taylor expansion of
   `P` together with lexicographic leading-term division to show by strong induction on total
   degree that all coefficients of `f` lie in a finitely generated `ℤ`-subring `Subring.closure S`.
2. **Jacobson descent to a finite field**: adjoin the inverse of a nonzero coefficient of `a ν₀`
   to form a finite-type `ℤ`-subring `A₀ ⊆ k`, pick a maximal ideal `𝔪₀` of `A₀`, and apply
   Zariski's lemma over the Jacobson ring `ℤ` to see that `kp = A₀ ⧸ 𝔪₀` is a finite field of
   prime characteristic `p`. Reducing the `A₀`-valued lift of `a` modulo `𝔪₀` gives `yp`.
-/

namespace EquicharZeroDescentH2

open MvPowerSeries

section SubringCoeff

/-- Finite-variable degree addition on `Finsupp`. -/
private lemma degree_add_finsupp {σ : Type*} (α β : σ →₀ ℕ) :
    (α + β).degree = α.degree + β.degree :=
  map_add Finsupp.degree α β

/-- Every `MvPolynomial` whose product with a nonzero polynomial `d₀` has all coefficients in a
subring `A₀ ⊆ k` (where `A₀` also contains the coefficients of `d₀` and the inverse of the
`Lex`-leading coefficient of `d₀`) itself has all coefficients in `A₀`. -/
private lemma coeff_mem_subring_of_mul_mem {k : Type*} [Field k] {d : ℕ}
    (A₀ : Subring k) (d₀ q : MvPolynomial (Fin d) k)
    (hd₀_mem : ∀ α, d₀.coeff α ∈ A₀)
    (hinv_mem : ∃ α₀ ∈ d₀.support,
      (∀ α ∈ d₀.support, toLex α ≤ toLex α₀) ∧ (d₀.coeff α₀)⁻¹ ∈ A₀)
    (hmul_mem : ∀ γ, (d₀ * q).coeff γ ∈ A₀) :
    ∀ β, q.coeff β ∈ A₀ := by
  classical
  obtain ⟨α₀, hα₀_supp, hα₀_max, hα₀_inv⟩ := hinv_mem
  have hα₀_ne : d₀.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀_supp
  let S_bad : Finset (Fin d →₀ ℕ) := q.support.filter (fun β ↦ q.coeff β ∉ A₀)
  by_contra hnot
  push Not at hnot
  obtain ⟨β_bad, hβ_bad⟩ := hnot
  have hbad_mem : β_bad ∈ S_bad := Finset.mem_filter.mpr
    ⟨MvPolynomial.mem_support_iff.mpr fun h0 ↦ hβ_bad (h0 ▸ A₀.zero_mem), hβ_bad⟩
  have hne : S_bad.Nonempty := ⟨β_bad, hbad_mem⟩
  let S_lex : Finset (Lex (Fin d →₀ ℕ)) := S_bad.image toLex
  have hne_lex : S_lex.Nonempty := hne.image toLex
  obtain ⟨β₀_lex, hβ₀_lex_mem, hβ₀_lex_max⟩ := S_lex.exists_max_image id hne_lex
  obtain ⟨β₀, hβ₀_bad, hβ₀_eq⟩ := Finset.mem_image.mp hβ₀_lex_mem
  have hβ₀_notMem : q.coeff β₀ ∉ A₀ := (Finset.mem_filter.mp hβ₀_bad).2
  have hβ₀_max : ∀ β ∈ S_bad, toLex β ≤ toLex β₀ := by
    intro β hβ
    have hmem : toLex β ∈ S_lex := Finset.mem_image_of_mem toLex hβ
    exact hβ₀_eq ▸ hβ₀_lex_max (toLex β) hmem
  have hprod : (d₀ * q).coeff (α₀ + β₀) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (α₀ + β₀), d₀.coeff p.1 * q.coeff p.2 :=
    MvPolynomial.coeff_mul d₀ q (α₀ + β₀)
  have hpair_mem : (α₀, β₀) ∈ Finset.HasAntidiagonal.antidiagonal (α₀ + β₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hother : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
      d₀.coeff p.1 * q.coeff p.2 ∈ A₀ := by
    intro p hp
    have hp_ne : p ≠ (α₀, β₀) := (Finset.mem_erase.mp hp).1
    have hp_sum : p.1 + p.2 = α₀ + β₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    by_cases hp1_supp : p.1 ∈ d₀.support
    · have hle : toLex p.1 ≤ toLex α₀ := hα₀_max p.1 hp1_supp
      have hlt : toLex p.1 < toLex α₀ := by
        refine lt_of_le_of_ne hle fun heq ↦ hp_ne ?_
        have hp1_eq : p.1 = α₀ := toLex.injective heq
        have hp2_eq : p.2 = β₀ := by
          have : α₀ + p.2 = α₀ + β₀ := hp1_eq ▸ hp_sum
          exact add_left_cancel this
        exact Prod.ext hp1_eq hp2_eq
      have hp2_gt : toLex β₀ < toLex p.2 := by
        by_contra hle2
        have h2 : toLex p.2 ≤ toLex β₀ := not_lt.mp hle2
        have hsum_lt : toLex (p.1 + p.2) < toLex (α₀ + β₀) := by
          change toLex p.1 + toLex p.2 < toLex α₀ + toLex β₀
          exact add_lt_add_of_lt_of_le hlt h2
        rw [hp_sum] at hsum_lt
        exact lt_irrefl _ hsum_lt
      have hp2_not_bad : p.2 ∉ S_bad := fun hbad ↦ not_lt_of_ge (hβ₀_max p.2 hbad) hp2_gt
      have hp2_mem : q.coeff p.2 ∈ A₀ := by
        by_cases hsupp2 : p.2 ∈ q.support
        · by_contra hnot2
          exact hp2_not_bad (Finset.mem_filter.mpr ⟨hsupp2, hnot2⟩)
        · rw [MvPolynomial.notMem_support_iff.mp hsupp2]
          exact A₀.zero_mem
      exact A₀.mul_mem (hd₀_mem p.1) hp2_mem
    · rw [MvPolynomial.notMem_support_iff.mp hp1_supp, zero_mul]
      exact A₀.zero_mem
  have hsum_other : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
      d₀.coeff p.1 * q.coeff p.2) ∈ A₀ :=
    A₀.sum_mem hother
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀))
    (fun p ↦ d₀.coeff p.1 * q.coeff p.2) hpair_mem
  have hlead_mem : d₀.coeff α₀ * q.coeff β₀ ∈ A₀ := by
    have heq : d₀.coeff α₀ * q.coeff β₀ = (d₀ * q).coeff (α₀ + β₀) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
          d₀.coeff p.1 * q.coeff p.2 := by
      rw [hprod, ← hsplit]
      ring
    rw [heq]
    exact A₀.sub_mem (hmul_mem (α₀ + β₀)) hsum_other
  have hq_mem : q.coeff β₀ ∈ A₀ := by
    have heq : q.coeff β₀ = (d₀.coeff α₀)⁻¹ * (d₀.coeff α₀ * q.coeff β₀) := by
      field_simp [hα₀_ne]
    rw [heq]
    exact A₀.mul_mem hα₀_inv hlead_mem
  exact hβ₀_notMem hq_mem

/-- Homogeneous degree-`n` polynomial component of a multivariate power series. -/
private noncomputable def homogPoly {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f : MvPowerSeries (Fin d) k) : MvPolynomial (Fin d) k :=
  f.truncTotal (n + 1) - f.truncTotal n

private lemma coeff_homogPoly {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    (homogPoly n f).coeff α = if α.degree = n then MvPowerSeries.coeff α f else 0 := by
  rw [homogPoly, MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_truncTotal_eq_ite]
  by_cases h1 : α.degree = n
  · simp [h1]
  · by_cases h2 : α.degree < n
    · have hlt1 : α.degree < n + 1 := by omega
      simp [h1, h2, hlt1]
    · have hlt1 : ¬ α.degree < n + 1 := by omega
      simp [h1, h2, hlt1]

private lemma homogPoly_add {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f g : MvPowerSeries (Fin d) k) :
    homogPoly n (f + g) = homogPoly n f + homogPoly n g := by
  ext α
  simp only [coeff_homogPoly, MvPolynomial.coeff_add, map_add]
  split_ifs <;> simp

private lemma homogPoly_one {k : Type*} [CommRing k] {d : ℕ} (n : ℕ) :
    homogPoly n (1 : MvPowerSeries (Fin d) k) = if n = 0 then 1 else 0 := by
  ext α
  rw [coeff_homogPoly]
  split_ifs with h1 h2 h2
  · subst h2
    have h0 : α = 0 := by
      ext i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hm : i ∈ α.support
      · exact Nat.eq_zero_of_le_zero (h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
      · exact Finsupp.notMem_support_iff.mp hm
    subst h0
    simp
  · simp only [MvPowerSeries.coeff_one]
    have hne : (0 : Fin d →₀ ℕ) ≠ α := fun h0 ↦ h2 (by subst h0; simpa using h1.symm)
    simp [hne.symm]
  · simp only [MvPolynomial.coeff_one]
    have hne : (0 : Fin d →₀ ℕ) ≠ α := fun h0 ↦ h1 (by subst h0; simp [h2])
    simp [hne]
  · simp

private lemma coeff_sum_homogPoly_mul {k : Type*} [CommRing k] {d : ℕ} (n : ℕ)
    (f g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, homogPoly p.1 f * homogPoly p.2 g).coeff α =
      if α.degree = n then MvPowerSeries.coeff α (f * g) else 0 := by
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (homogPoly p.1 f * homogPoly p.2 g).coeff α =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α,
          (if q.1.degree = p.1 ∧ q.2.degree = p.2 then
            MvPowerSeries.coeff q.1 f * MvPowerSeries.coeff q.2 g
          else 0) := by
    intro p _
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_homogPoly, coeff_homogPoly]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, MvPowerSeries.coeff_mul]
  by_cases hdeg : α.degree = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have hq_deg : q.1.degree + q.2.degree = n := by
      rw [← degree_add_finsupp, hq_sum, hdeg]
    have hp_mem : (q.1.degree, q.2.degree) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hq_deg
    rw [Finset.sum_eq_single (q.1.degree, q.2.degree)]
    · simp
    · intro p _ hp_ne
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hp_ne (Prod.ext h1.symm h2.symm))
    · intro hnot
      exact False.elim (hnot hp_mem)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hdeg ?_)
    rw [← hq_sum, degree_add_finsupp, h1, h2, hp_sum]

/-- Grading `MvPowerSeries (Fin d) k →+* PowerSeries (MvPolynomial (Fin d) k)` by total degree. -/
private noncomputable def scaleHom (k : Type*) [CommRing k] (d : ℕ) :
    MvPowerSeries (Fin d) k →+* PowerSeries (MvPolynomial (Fin d) k) where
  toFun f := PowerSeries.mk fun n ↦ homogPoly n f
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, homogPoly_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext n α
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact ((coeff_sum_homogPoly_mul n f g α).trans (coeff_homogPoly n (f * g) α).symm).symm
  map_zero' := by
    ext n α
    simp [coeff_homogPoly]
  map_add' f g := by
    ext n
    rw [PowerSeries.coeff_mk, homogPoly_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private lemma coeff_scaleHom (k : Type*) [CommRing k] (d n : ℕ)
    (f : MvPowerSeries (Fin d) k) :
    PowerSeries.coeff n (scaleHom k d f) = homogPoly n f := by
  dsimp only [scaleHom]
  exact PowerSeries.coeff_mk n (fun n ↦ homogPoly n f)

private lemma scaleHom_injective {k : Type*} [CommRing k] {d : ℕ} :
    Function.Injective (scaleHom k d) := by
  intro f g hfg
  ext α
  have h1 := congrArg (fun s ↦ (PowerSeries.coeff α.degree s).coeff α) hfg
  simp only [coeff_scaleHom, coeff_homogPoly, ↓reduceIte] at h1
  exact h1

/-- First-order Taylor remainder formula for powers in any commutative ring. -/
private lemma add_pow_taylor {S : Type*} [CommRing S] (u v : S) :
    ∀ m : ℕ, ∃ r : S, (u + v) ^ m = u ^ m + (m : S) * u ^ (m - 1) * v + v ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | m + 2 => by
    obtain ⟨r, hr⟩ := add_pow_taylor u v (m + 1)
    refine ⟨(m + 1 : S) * u ^ m + r * (u + v), ?_⟩
    have hm1 : (m + 1) - 1 = m := rfl
    have hm2 : (m + 2) - 1 = m + 1 := rfl
    rw [hm2]
    rw [hm1] at hr
    calc (u + v) ^ (m + 2) = (u + v) ^ (m + 1) * (u + v) := pow_succ _ (m + 1)
      _ = (u ^ (m + 1) + ((m + 1 : ℕ) : S) * u ^ m * v + v ^ 2 * r) * (u + v) := by rw [hr]
      _ = u ^ (m + 2) + ((m + 2 : ℕ) : S) * u ^ (m + 1) * v +
            v ^ 2 * ((m + 1 : S) * u ^ m + r * (u + v)) := by
          push_cast
          ring

/-- First-order Taylor remainder formula for univariate polynomials in any commutative ring. -/
private lemma poly_eval_taylor {S : Type*} [CommRing S] (Q : Polynomial S) (u v : S) :
    ∃ r : S, Q.eval (u + v) = Q.eval u + Q.derivative.eval u * v + v ^ 2 * r := by
  classical
  have hr_term : ∀ m ∈ Q.support,
      ∃ r : S, (u + v) ^ m = u ^ m + (m : S) * u ^ (m - 1) * v + v ^ 2 * r :=
    fun m _ ↦ add_pow_taylor u v m
  choose r hr using hr_term
  refine ⟨∑ m ∈ Q.support.attach, Q.coeff m.1 * r m.1 m.2, ?_⟩
  have hLHS : Q.eval (u + v) =
      ∑ m ∈ Q.support.attach,
        Q.coeff m.1 * (u ^ m.1 + (m.1 : S) * u ^ (m.1 - 1) * v + v ^ 2 * r m.1 m.2) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support
      (fun m ↦ Polynomial.eval (u + v) (Polynomial.C (Q.coeff m) * Polynomial.X ^ m))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hr m.1 m.2]
  have hRHS1 : Q.eval u = ∑ m ∈ Q.support.attach, Q.coeff m.1 * u ^ m.1 := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hRHS2 : Q.derivative.eval u =
      ∑ m ∈ Q.support.attach, Q.coeff m.1 * (m.1 : S) * u ^ (m.1 - 1) := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow, Polynomial.derivative_sum]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_attach Q.support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hLHS, hRHS1, hRHS2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- `coeff k (v * w) = 0` whenever `v` has vanishing coefficients below `n` and `k < n`. -/
private lemma powerSeries_coeff_mul_eq_zero_of_lt {R₀ : Type*} [CommRing R₀]
    {v : PowerSeries R₀} {n : ℕ} (hv : ∀ j < n, PowerSeries.coeff j v = 0)
    (w : PowerSeries R₀) {k : ℕ} (hk : k < n) :
    PowerSeries.coeff k (v * w) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hv p.1 (by omega), zero_mul]

/-- Every power series `f : MvPowerSeries (Fin d) k` algebraic over `MvPolynomial (Fin d) k`
(for a field `k` of characteristic `0`) has all its coefficients contained in a finitely
generated subring `Subring.closure S ⊆ k`. -/
private lemma exists_finset_mem_subring_of_isAlgebraic {k : Type*} [Field k] [CharZero k] {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (hf_alg : IsAlgebraic (MvPolynomial (Fin d) k) f) :
    ∃ S : Finset k, ∀ α : Fin d →₀ ℕ,
      MvPowerSeries.coeff α f ∈ Subring.closure (S : Set k) := by
  classical
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := hf_alg
  let ι : MvPolynomial (Fin d) k →+* MvPowerSeries (Fin d) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  let degSet : ℕ → Prop := fun m ↦ ∃ P : Polynomial (MvPolynomial (Fin d) k),
    P ≠ 0 ∧ P.natDegree = m ∧ Polynomial.aeval f P = 0
  have hdeg_ex : ∃ m, degSet m := ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let m_min := Nat.find hdeg_ex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hdeg_ex
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP_ne (by rw [hP_eq, h, map_zero])
    have hev : (P.coeff 0 : MvPowerSeries (Fin d) k) = 0 := by
      have h1 := hP_eval
      rw [hP_eq, Polynomial.aeval_C] at h1
      exact h1
    exact hc0 (MvPolynomial.coe_injective (R := k) (σ := Fin d) (by simpa using hev))
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    have hc := congrArg
      (fun Q : Polynomial (MvPolynomial (Fin d) k) ↦ Q.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hsub : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hP_deg_pos
    rw [← Nat.cast_add_one, hsub] at hc
    have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hnat : ((P.natDegree : ℕ) : MvPolynomial (Fin d) k) ≠ 0 :=
      Nat.cast_ne_zero.mpr hP_deg_pos.ne'
    exact (mul_ne_zero hlead hnat) hc
  have hP'_deg_lt : P.derivative.natDegree < m_min := by
    dsimp only [m_min]
    rw [← hP_deg]
    exact Polynomial.natDegree_derivative_lt hP_deg_pos.ne'
  have hP'_eval_ne : Polynomial.aeval f P.derivative ≠ 0 := by
    intro hev0
    exact Nat.find_min hdeg_ex hP'_deg_lt ⟨P.derivative, hP'_ne, rfl, hev0⟩
  let scale := scaleHom k d
  let evalPolyScale : MvPolynomial (Fin d) k →+* PowerSeries (MvPolynomial (Fin d) k) :=
    scale.comp ι
  let Q : Polynomial (PowerSeries (MvPolynomial (Fin d) k)) := P.map evalPolyScale
  have hQ_eval : Q.eval (scale f) = 0 := by
    change (P.map evalPolyScale).eval₂ (RingHom.id _) (scale f) = 0
    rw [Polynomial.eval₂_map, RingHom.id_comp, ← Polynomial.hom_eval₂]
    have hev : P.eval₂ ι f = 0 := hP_eval
    rw [hev, map_zero]
  have hQ'_eval_ne : Q.derivative.eval (scale f) ≠ 0 := by
    intro h0
    change (P.map evalPolyScale).derivative.eval₂ (RingHom.id _) (scale f) = 0 at h0
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, RingHom.id_comp,
      ← Polynomial.hom_eval₂] at h0
    have h0' : Polynomial.aeval f P.derivative = 0 := by
      rw [Polynomial.aeval_def]
      exact scaleHom_injective (h0.trans (map_zero scale).symm)
    exact hP'_eval_ne h0'
  have hex_e : ∃ e : ℕ, PowerSeries.coeff e (Q.derivative.eval (scale f)) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hQ'_eval_ne (PowerSeries.ext hnone)
  let e : ℕ := Nat.find hex_e
  let d₀ : MvPolynomial (Fin d) k := PowerSeries.coeff e (Q.derivative.eval (scale f))
  have hd₀_ne : d₀ ≠ 0 := Nat.find_spec hex_e
  have hd₀_min : ∀ j < e, PowerSeries.coeff j (Q.derivative.eval (scale f)) = 0 := by
    intro j hj
    have h := Nat.find_min hex_e hj
    push Not at h
    exact h
  have hd₀_supp_ne : d₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hd₀_ne
  have hd₀_lex : (d₀.support.image toLex).Nonempty := hd₀_supp_ne.image toLex
  obtain ⟨α₀_lex, hα₀_lex_mem, hα₀_lex_max⟩ :=
    (d₀.support.image toLex).exists_max_image id hd₀_lex
  obtain ⟨α₀, hα₀_supp, hα₀_eq⟩ := Finset.mem_image.mp hα₀_lex_mem
  let ftrunc : MvPolynomial (Fin d) k := f.truncTotal (e + 1)
  let S_P : Finset k := P.support.biUnion fun i ↦
    (P.coeff i).support.image fun α ↦ (P.coeff i).coeff α
  let S_f : Finset k := ftrunc.support.image fun α ↦ ftrunc.coeff α
  let S_d : Finset k := d₀.support.image fun α ↦ d₀.coeff α
  let S : Finset k := S_P ∪ S_f ∪ S_d ∪ {(d₀.coeff α₀)⁻¹}
  let A₀ : Subring k := Subring.closure (S : Set k)
  refine ⟨S, ?_⟩
  have hP_coeff_mem : ∀ i : ℕ, ∀ α : Fin d →₀ ℕ, (P.coeff i).coeff α ∈ A₀ := by
    intro i α
    by_cases hi : i ∈ P.support
    · by_cases hα : α ∈ (P.coeff i).support
      · exact Subring.subset_closure (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_image_of_mem _ hα⟩))))
      · rw [MvPolynomial.notMem_support_iff.mp hα]; exact A₀.zero_mem
    · rw [Polynomial.notMem_support_iff.mp hi, MvPolynomial.coeff_zero]; exact A₀.zero_mem
  have hd₀_coeff_mem : ∀ α : Fin d →₀ ℕ, d₀.coeff α ∈ A₀ := by
    intro α
    by_cases hα : α ∈ d₀.support
    · exact Subring.subset_closure (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hα)))
    · rw [MvPolynomial.notMem_support_iff.mp hα]; exact A₀.zero_mem
  have hd₀_inv_mem : ∃ α₀' ∈ d₀.support,
      (∀ α ∈ d₀.support, toLex α ≤ toLex α₀') ∧ (d₀.coeff α₀')⁻¹ ∈ A₀ :=
    ⟨α₀, hα₀_supp,
      fun α hα ↦ hα₀_eq ▸ hα₀_lex_max (toLex α) (Finset.mem_image_of_mem _ hα),
      Subring.subset_closure (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩
  have hdeg_ind : ∀ n : ℕ, ∀ α : Fin d →₀ ℕ,
      α.degree < n → MvPowerSeries.coeff α f ∈ A₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases le_or_gt n (e + 1) with hle | hgt
      · intro α hα
        have hlt : α.degree < e + 1 := lt_of_lt_of_le hα hle
        have heq : MvPowerSeries.coeff α f = ftrunc.coeff α := by
          dsimp only [ftrunc]
          rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        rw [heq]
        by_cases hsupp : α ∈ ftrunc.support
        · exact Subring.subset_closure (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsupp))))
        · rw [MvPolynomial.notMem_support_iff.mp hsupp]; exact A₀.zero_mem
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hme : e < m := by omega
        let f_lt : MvPowerSeries (Fin d) k := (f.truncTotal m : MvPowerSeries (Fin d) k)
        let u : PowerSeries (MvPolynomial (Fin d) k) := scale f_lt
        let v : PowerSeries (MvPolynomial (Fin d) k) := scale f - u
        have hv_lt : ∀ j < m, PowerSeries.coeff j v = 0 := by
          intro j hj
          have hs1 : PowerSeries.coeff j (scale f) = homogPoly j f := coeff_scaleHom k d j f
          have hs2 : PowerSeries.coeff j u = homogPoly j f_lt := coeff_scaleHom k d j f_lt
          rw [map_sub, hs1, hs2, sub_eq_zero]
          ext α
          rw [coeff_homogPoly, coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change MvPowerSeries.coeff α f = (f.truncTotal m).coeff α
            rw [MvPowerSeries.coeff_truncTotal_eq_ite,
              ite_eq_left_iff.mpr fun h ↦ absurd (hdeg ▸ hj) h]
          · rfl
        have hv_at : PowerSeries.coeff m v = homogPoly m f := by
          have hs1 : PowerSeries.coeff m (scale f) = homogPoly m f := coeff_scaleHom k d m f
          have hs2 : PowerSeries.coeff m u = homogPoly m f_lt := coeff_scaleHom k d m f_lt
          rw [map_sub, hs1, hs2, sub_eq_self]
          ext α
          rw [coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change (f.truncTotal m).coeff α = 0
            rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right_iff.mpr fun h ↦ by omega]
          · simp
        have hQf'_agree : ∀ j < m, PowerSeries.coeff j (Q.derivative.eval u) =
            PowerSeries.coeff j (Q.derivative.eval (scale f)) := by
          intro j hj
          have hdiv := Polynomial.sub_dvd_eval_sub (scale f) u Q.derivative
          obtain ⟨w, hw⟩ := hdiv
          have hsub_eq : Q.derivative.eval (scale f) - Q.derivative.eval u = v * w := hw
          have hj0 := powerSeries_coeff_mul_eq_zero_of_lt hv_lt w hj
          rw [← hsub_eq, map_sub, sub_eq_zero] at hj0
          exact hj0.symm
        obtain ⟨r, hr⟩ := poly_eval_taylor Q u v
        have hadd : u + v = scale f := by simp [v]
        rw [hadd, hQ_eval] at hr
        have hcoeff_sum := congrArg (PowerSeries.coeff (m + e)) hr.symm
        rw [map_zero, map_add, map_add] at hcoeff_sum
        have hv2_zero : PowerSeries.coeff (m + e) (v ^ 2 * r) = 0 := by
          rw [sq, mul_assoc, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < m
          · rw [hv_lt p.1 hp1, zero_mul]
          · have hp2 : p.2 < m := by omega
            rw [powerSeries_coeff_mul_eq_zero_of_lt hv_lt r hp2, mul_zero]
        have hderiv_mul : PowerSeries.coeff (m + e) (Q.derivative.eval u * v) =
            d₀ * homogPoly m f := by
          rw [PowerSeries.coeff_mul]
          have hmem_em : (e, m) ∈ Finset.HasAntidiagonal.antidiagonal (m + e) :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_comm e m)
          rw [Finset.sum_eq_single (e, m)]
          · rw [hQf'_agree e hme, hv_at]
          · intro p hp hp_ne
            have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            by_cases hp2 : p.2 < m
            · rw [hv_lt p.2 hp2, mul_zero]
            · have hp1_le : p.1 ≤ e := by omega
              have hp1_lt : p.1 < e := lt_of_le_of_ne hp1_le fun h1 ↦
                hp_ne (Prod.ext h1 (by omega))
              rw [hQf'_agree p.1 (lt_trans hp1_lt hme), hd₀_min p.1 hp1_lt, zero_mul]
          · intro hnot
            exact False.elim (hnot hmem_em)
        rw [hv2_zero, add_zero, hderiv_mul] at hcoeff_sum
        have hmul_eq : d₀ * homogPoly m f = - PowerSeries.coeff (m + e) (Q.eval u) :=
          eq_neg_of_add_eq_zero_right hcoeff_sum
        let subPoly : Subring (PowerSeries (MvPolynomial (Fin d) k)) :=
          { carrier := {s | ∀ j α, (PowerSeries.coeff j s).coeff α ∈ A₀}
            mul_mem' := fun {s₁ s₂} hs₁ hs₂ j α ↦ by
              rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
              refine A₀.sum_mem fun p _ ↦ ?_
              rw [MvPolynomial.coeff_mul]
              exact A₀.sum_mem fun q _ ↦ A₀.mul_mem (hs₁ p.1 q.1) (hs₂ p.2 q.2)
            one_mem' := fun j α ↦ by
              rw [PowerSeries.coeff_one]
              split_ifs
              · rw [MvPolynomial.coeff_one]
                split_ifs <;> [exact A₀.one_mem; exact A₀.zero_mem]
              · simp [A₀.zero_mem]
            add_mem' := fun {s₁ s₂} hs₁ hs₂ j α ↦ by
              rw [map_add, MvPolynomial.coeff_add]
              exact A₀.add_mem (hs₁ j α) (hs₂ j α)
            zero_mem' := fun j α ↦ by simp [A₀.zero_mem]
            neg_mem' := fun {s} hs j α ↦ by
              rw [map_neg, MvPolynomial.coeff_neg]
              exact A₀.neg_mem (hs j α) }
        have hu_mem : u ∈ subPoly := by
          intro j α
          have hs_coeff : PowerSeries.coeff j u = homogPoly j f_lt := coeff_scaleHom k d j f_lt
          rw [hs_coeff, coeff_homogPoly]
          split_ifs with hdeg
          · dsimp only [f_lt]
            change (f.truncTotal m).coeff α ∈ A₀
            rw [MvPowerSeries.coeff_truncTotal_eq_ite]
            split_ifs with hlt_m
            · exact ih m (Nat.lt_succ_self m) α hlt_m
            · exact A₀.zero_mem
          · exact A₀.zero_mem
        have hQcoeff_mem : ∀ i : ℕ, Q.coeff i ∈ subPoly := by
          intro i j α
          dsimp only [Q]
          rw [Polynomial.coeff_map]
          have hs_coeff : PowerSeries.coeff j (evalPolyScale (P.coeff i)) =
              homogPoly j (ι (P.coeff i)) := by
            dsimp only [evalPolyScale, scale, RingHom.comp_apply]
            exact coeff_scaleHom k d j (ι (P.coeff i))
          rw [hs_coeff, coeff_homogPoly]
          split_ifs
          · exact hP_coeff_mem i α
          · exact A₀.zero_mem
        have hQu_mem : Q.eval u ∈ subPoly := by
          rw [Q.as_sum_support_C_mul_X_pow, ← Polynomial.coe_evalRingHom, map_sum,
            Polynomial.coe_evalRingHom]
          refine subPoly.sum_mem fun i _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact subPoly.mul_mem (hQcoeff_mem i) (subPoly.pow_mem hu_mem i)
        have hhm_mem : ∀ γ : Fin d →₀ ℕ, (d₀ * homogPoly m f).coeff γ ∈ A₀ := by
          intro γ
          rw [hmul_eq, MvPolynomial.coeff_neg]
          exact A₀.neg_mem (hQu_mem (m + e) γ)
        have hhom_mem := coeff_mem_subring_of_mul_mem A₀ d₀ (homogPoly m f)
          hd₀_coeff_mem hd₀_inv_mem hhm_mem
        intro α hα
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hα) with hlt | heq
        · exact ih m (Nat.lt_succ_self m) α hlt
        · have heq_coeff : MvPowerSeries.coeff α f = (homogPoly m f).coeff α := by
            rw [coeff_homogPoly, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          rw [heq_coeff]
          exact hhom_mem α
  intro α
  exact hdeg_ind (α.degree + 1) α (Nat.lt_succ_self _)

end SubringCoeff

section Descent

/-- `ℤ` is a Jacobson ring. -/
private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    have hu1 := Ideal.mem_jacobson_bot.mp ha 1
    have hu2 := Ideal.mem_jacobson_bot.mp ha (-1)
    rw [Int.isUnit_iff] at hu1 hu2
    omega
  · have hmax : P.IsMaximal := hP.isMaximal hbot
    exact le_antisymm (sInf_le ⟨le_rfl, hmax⟩) Ideal.le_jacobson

/-- A maximal ideal of a finite-type algebra over a Jacobson ring `R` contracts to a maximal
ideal in any intermediate `R`-algebra. -/
private lemma isMaximal_under_of_finiteType (R : Type*) {A B : Type*} [CommRing R]
    [IsJacobsonRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.FiniteType R B] (q : Ideal B) [q.IsMaximal] :
    (q.under A).IsMaximal := by
  let _ := Ideal.Quotient.field q
  have _ : Module.Finite R (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing R (B ⧸ q)
  have _ : Module.Finite A (B ⧸ q) := .of_restrictScalars_finite R A (B ⧸ q)
  have hker : (⊥ : Ideal (B ⧸ q)).under A = q.under A := by
    ext a
    simp [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
  exact hker ▸ Ideal.IsMaximal.under A ⊥

/-- A finitely generated subring `Subring.closure S ⊆ k` is of finite type over `ℤ`. -/
private lemma finiteType_subring_closure {k : Type*} [CommRing k] (S : Finset k) :
    Algebra.FiniteType ℤ (Subring.closure (S : Set k)) := by
  let A₀ := Subring.closure (S : Set k)
  let φ : MvPolynomial S ℤ →ₐ[ℤ] A₀ :=
    MvPolynomial.aeval fun s : S ↦ (⟨s.1, Subring.subset_closure s.2⟩ : A₀)
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    suffices h : ∃ p : MvPolynomial S ℤ, (φ p : k) = x by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, Subtype.ext hp⟩
    induction hx using Subring.closure_induction with
    | mem s hs => exact ⟨MvPolynomial.X ⟨s, hs⟩, by simp [φ]⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add _ _ _ _ hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p + q, by simp⟩
    | neg _ _ hp =>
      obtain ⟨p, rfl⟩ := hp
      exact ⟨-p, by simp⟩
    | mul _ _ _ _ hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p * q, by simp⟩
  have _ : Algebra.FiniteType ℤ (MvPolynomial S ℤ) := inferInstance
  exact Algebra.FiniteType.of_surjective φ hsurj

private lemma mvPowerSeries_map_comp_coe_intCast {A B : Type*} [CommRing A] [CommRing B]
    (d : ℕ) (f : A →+* B) :
    (MvPowerSeries.map (σ := Fin d) f).comp
      (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom A))) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom B)) := by
  apply MvPolynomial.ringHom_ext
  · intro n
    ext α
    simp
  · intro i
    ext α
    simp

private lemma mvPowerSeries_map_eval₂_intCast {A B : Type*} [CommRing A] [CommRing B]
    {d n : ℕ} (f : A →+* B) (a : Fin n → MvPowerSeries (Fin d) A)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ)) :
    MvPolynomial.eval₂
      (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom B)))
      (fun j ↦ MvPowerSeries.map f (a j)) P =
    MvPowerSeries.map f
      (MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom A)))
        a P) := by
  rw [← mvPowerSeries_map_comp_coe_intCast d f, MvPolynomial.hom_eval₂]

/-- Spread-out descent from algebraic power series over a characteristic-0 field to a finite field
of prime characteristic. -/
private theorem spread_out_descent :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k _ _ d m n ν₀ F a ha_alg ha_sol ha_nz
  classical
  have _ : IsJacobsonRing ℤ := isJacobsonRing_int
  have hex0 : ∃ α₀ : Fin d →₀ ℕ, MvPowerSeries.coeff α₀ (a ν₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact ha_nz (MvPowerSeries.ext hnone)
  obtain ⟨α₀, ha0_coeff⟩ := hex0
  choose S_a hS_a using fun ν : Fin n ↦
    exists_finset_mem_subring_of_isAlgebraic (a ν) (ha_alg ν)
  let S : Finset k := (Finset.univ.biUnion S_a) ∪ {(MvPowerSeries.coeff α₀ (a ν₀))⁻¹}
  let A₀ : Subring k := Subring.closure (S : Set k)
  have ha_mem : ∀ (ν : Fin n) (α : Fin d →₀ ℕ), MvPowerSeries.coeff α (a ν) ∈ A₀ := by
    intro ν α
    have hle : Subring.closure (S_a ν : Set k) ≤ A₀ :=
      Subring.closure_mono (Finset.coe_subset.mpr (le_trans
        (Finset.subset_biUnion_of_mem _ (Finset.mem_univ ν)) Finset.subset_union_left))
    exact hle (hS_a ν α)
  have hinv_mem : (MvPowerSeries.coeff α₀ (a ν₀))⁻¹ ∈ A₀ :=
    Subring.subset_closure (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have _ : Algebra.FiniteType ℤ A₀ := finiteType_subring_closure S
  obtain ⟨𝔪₀, _, h𝔪₀_max⟩ := Ideal.exists_le_maximal (⊥ : Ideal A₀) bot_ne_top
  let _ : Field (↥A₀ ⧸ 𝔪₀) := Ideal.Quotient.field 𝔪₀
  let 𝔪ℤ : Ideal ℤ := 𝔪₀.under ℤ
  have _ : 𝔪ℤ.IsMaximal := isMaximal_under_of_finiteType ℤ 𝔪₀
  have hfin_ℤ : Finite (ℤ ⧸ 𝔪ℤ) := by
    have hne : 𝔪ℤ ≠ ⊥ := by
      intro h0
      have hle_lt : 𝔪ℤ < Ideal.span {(2 : ℤ)} := by
        rw [h0, bot_lt_iff_ne_bot]
        intro hsp
        have h2m : (2 : ℤ) ∈ (⊥ : Ideal ℤ) :=
          hsp ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
        rw [Ideal.mem_bot] at h2m
        omega
      have heq_sp : 𝔪ℤ = Ideal.span {(2 : ℤ)} :=
        ‹𝔪ℤ.IsMaximal›.eq_of_le (by
          intro htop
          rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
          obtain ⟨r, hr⟩ := htop
          omega) hle_lt.le
      exact hle_lt.ne heq_sp
    obtain ⟨xℤ, hxℤ_mem, hxℤ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have _ : NeZero xℤ.natAbs := ⟨Int.natAbs_ne_zero.mpr hxℤ_ne⟩
    have _ : Finite (ℤ ⧸ Ideal.span {xℤ}) :=
      Finite.of_equiv _ (Int.quotientSpanEquivZMod xℤ).symm.toEquiv
    exact Finite.of_surjective
      (Ideal.quotientMap 𝔪ℤ (.id ℤ)
        ((Ideal.span_singleton_le_iff_mem 𝔪ℤ).mpr hxℤ_mem))
      (Ideal.quotientMap_surjective Function.surjective_id)
  have _ : Module.Finite ℤ (↥A₀ ⧸ 𝔪₀) :=
    finite_of_finite_type_of_isJacobsonRing ℤ (↥A₀ ⧸ 𝔪₀)
  let kp : Type := ↥A₀ ⧸ 𝔪₀
  let φℤ : ℤ ⧸ 𝔪ℤ →+* ↥A₀ ⧸ 𝔪₀ :=
    Ideal.Quotient.lift 𝔪ℤ (algebraMap ℤ (↥A₀ ⧸ 𝔪₀)) fun r hr ↦ by
      change ((r : ℤ) : ↥A₀ ⧸ 𝔪₀) = 0
      have hr' : (r : A₀) ∈ 𝔪₀ := hr
      rw [← map_intCast (Ideal.Quotient.mk 𝔪₀) r, Ideal.Quotient.eq_zero_iff_mem]
      exact hr'
  let _ : Algebra (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) := φℤ.toAlgebra
  have _ : IsScalarTower ℤ (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) := ⟨fun r x y ↦ by
    change φℤ (r • x) * y = r • (φℤ x * y)
    rw [← Int.cast_smul_eq_zsmul (ℤ ⧸ 𝔪ℤ),
      ← Int.cast_smul_eq_zsmul (↥A₀ ⧸ 𝔪₀),
      smul_eq_mul, smul_eq_mul, map_mul, map_intCast, mul_assoc]⟩
  have _ : Module.Finite (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀) :=
    .of_restrictScalars_finite ℤ (ℤ ⧸ 𝔪ℤ) (↥A₀ ⧸ 𝔪₀)
  have _ : Finite kp := Module.finite_of_finite (ℤ ⧸ 𝔪ℤ)
  let p : ℕ := ringChar kp
  have hchar_pos : p ≠ 0 := by
    intro h0
    have _ : CharZero kp := charZero_of_inj_zero fun n hn ↦ by
      have hn' : p ∣ n := (ringChar.spec kp n).mp hn
      rw [h0, zero_dvd_iff] at hn'
      exact hn'
    exact (Set.toFinite (Set.range ((↑) : ℕ → kp))).not_infinite
      (Set.infinite_range_of_injective Nat.cast_injective)
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero kp p).resolve_right hchar_pos
  have hcharP : CharP kp p := ringChar.charP kp
  let a₀ : Fin n → MvPowerSeries (Fin d) A₀ :=
    fun ν α ↦ ⟨MvPowerSeries.coeff α (a ν), ha_mem ν α⟩
  let qk : A₀ →+* kp := Ideal.Quotient.mk 𝔪₀
  let yp : Fin n → MvPowerSeries (Fin d) kp :=
    fun ν ↦ MvPowerSeries.map qk (a₀ ν)
  have ha₀_sol : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp
          (MvPolynomial.map (Int.castRingHom A₀)))
        a₀ (F i) = 0 := by
    intro i
    have hmap : MvPowerSeries.map A₀.subtype
        (MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.map (Int.castRingHom A₀)))
          a₀ (F i)) = 0 := by
      rw [← mvPowerSeries_map_eval₂_intCast A₀.subtype a₀ (F i)]
      have ha_map : (fun j ↦ MvPowerSeries.map A₀.subtype (a₀ j)) = a := by
        ext j β
        rfl
      rw [ha_map]
      exact ha_sol i
    ext α
    have hcoeff := congrArg (MvPowerSeries.coeff α) hmap
    simpa [MvPowerSeries.coeff_map] using hcoeff
  refine ⟨p, hp_prime, kp, inferInstance, hcharP, yp, fun i ↦ ?_, ?_⟩
  · dsimp only [yp]
    rw [mvPowerSeries_map_eval₂_intCast qk a₀ (F i), ha₀_sol i, map_zero]
  · intro h0
    have hcoeff0 : MvPowerSeries.coeff α₀ (yp ν₀) = 0 := by rw [h0]; simp
    rw [MvPowerSeries.coeff_map] at hcoeff0
    have hunit : IsUnit (a₀ ν₀ α₀) := by
      refine ⟨⟨a₀ ν₀ α₀, ⟨_, hinv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
      · exact mul_inv_cancel₀ ha0_coeff
      · exact inv_mul_cancel₀ ha0_coeff
    exact (hunit.map qk).ne_zero hcoeff0

end Descent

end EquicharZeroDescentH2

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1.H2 :=
  EquicharZeroDescentH2.spread_out_descent
