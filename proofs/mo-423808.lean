import OMAStatements.S_mo_423808
import Mathlib

open scoped BigOperators
open MvPolynomial

namespace OMA_Helpers

private theorem component_off {σ : Type*} {p : MvPolynomial σ Complex} {d e : ℕ}
    (hp : IsHomogeneous p e) (hde : d ≠ e) :
    homogeneousComponent d p = 0 := by
  ext u
  by_cases hu : u.degree = d
  · have h : u.degree ≠ e := fun he => hde (hu.symm.trans he)
    simp [coeff_homogeneousComponent, hu, hp.coeff_eq_zero h]
  · simp [coeff_homogeneousComponent, hu]

private theorem component_mul_hom {σ : Type*} (d : ℕ) {e : ℕ}
    (q : MvPolynomial σ Complex) {g : MvPolynomial σ Complex}
    (hg : IsHomogeneous g e) :
    homogeneousComponent (d + e) (q * g) = homogeneousComponent d q * g := by
  classical
  have hm (u : σ →₀ ℕ) (a : Complex) :
      homogeneousComponent (d + e) (monomial u a * g) =
        homogeneousComponent d (monomial u a) * g := by
    by_cases hu : u.degree = d
    · have h := isHomogeneous_monomial a hu
      rw [homogeneousComponent_eq_self (h.mul hg), homogeneousComponent_eq_self h]
    · have h := isHomogeneous_monomial a (rfl : u.degree = u.degree)
      rw [component_off (h.mul hg) (by omega), component_off h (Ne.symm hu), zero_mul]
  calc
    _ = homogeneousComponent (d + e) ((∑ u ∈ q.support, monomial u (coeff u q)) * g) :=
      congrArg (fun r => homogeneousComponent (d + e) (r * g)) q.as_sum
    _ = homogeneousComponent d (∑ u ∈ q.support, monomial u (coeff u q)) * g := by
      simp only [Finset.sum_mul, map_sum, hm]
    _ = _ := congrArg (fun r => homogeneousComponent d r * g) q.as_sum.symm

private theorem saturation_bound {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ Complex)) :
    ∃ B : ℕ, ∀ (d : ℕ) (p : MvPolynomial σ Complex), B ≤ d →
      IsHomogeneous p d → (∀ i : σ, ∃ t : ℕ, X i ^ t * p ∈ J) → p ∈ J := by
  classical
  let R := MvPolynomial σ Complex
  let S : Set R := {p | (∃ d : ℕ, IsHomogeneous p d) ∧
    ∀ i : σ, ∃ t : ℕ, X i ^ t * p ∈ J}
  obtain ⟨G, hGS, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset S).mp
      (IsNoetherian.noetherian (Submodule.span R S))
  have hgen (g : ↥G) : (∃ d : ℕ, IsHomogeneous (g : R) d) ∧
      ∀ i : σ, ∃ t : ℕ, X i ^ t * (g : R) ∈ J :=
    hGS g.property
  choose deg hdeg using fun g => (hgen g).1
  choose expo hexpo using fun (g : ↥G) (i : σ) => (hgen g).2 i
  let D : ℕ := Finset.univ.sup deg
  let L : ℕ := Finset.univ.sup (fun g : ↥G => Finset.univ.sup (expo g))
  have hD (g : ↥G) : deg g ≤ D := Finset.le_sup (Finset.mem_univ g)
  have hL (g : ↥G) (i : σ) : expo g i ≤ L :=
    (Finset.le_sup (f := expo g) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun g : ↥G => Finset.univ.sup (expo g)) (Finset.mem_univ g))
  refine ⟨D + Fintype.card σ * L + 1, ?_⟩
  intro d p hd hp ht
  have hterm (g : ↥G) (q : R) : homogeneousComponent d (q * (g : R)) ∈ J := by
    have hsum : q * (g : R) =
        ∑ u ∈ q.support, monomial u (coeff u q) * (g : R) := by
      rw [← Finset.sum_mul]
      exact congrArg (fun r : R => r * (g : R)) q.as_sum
    rw [hsum, map_sum]
    apply J.sum_mem
    intro u hu
    have hhom :=
      (isHomogeneous_monomial (coeff u q) (rfl : u.degree = u.degree)).mul (hdeg g)
    by_cases he : d = u.degree + deg g
    · rw [he, homogeneousComponent_eq_self hhom]
      have hlarge : Fintype.card σ * L < u.degree := by
        have := hD g
        omega
      obtain ⟨i, hi⟩ : ∃ i : σ, L ≤ u i := by
        by_contra! hc
        have hle : (∑ i : σ, u i) ≤ ∑ _i : σ, L :=
          Finset.sum_le_sum (fun i _ => (hc i).le)
        apply hlarge.not_ge
        calc
          u.degree = ∑ i : σ, u i := Finsupp.degree_eq_sum u
          _ ≤ ∑ _i : σ, L := hle
          _ = Fintype.card σ * L := by simp
      have hei : Finsupp.single i (expo g i) ≤ u :=
        Finsupp.single_le_iff.mpr ((hL g i).trans hi)
      have hfactor :
          monomial u (coeff u q) =
            monomial (u - Finsupp.single i (expo g i)) (coeff u q) * X i ^ expo g i := by
        rw [X_pow_eq_monomial, monomial_mul, tsub_add_cancel_of_le hei, mul_one]
      rw [hfactor, mul_assoc]
      exact J.mul_mem_left _ (hexpo g i)
    · rw [component_off hhom he]
      exact J.zero_mem
  have hspanp : p ∈ Submodule.span R (↑G : Set R) := by
    rw [← hspan]
    exact Submodule.subset_span (show p ∈ S from ⟨⟨d, hp⟩, ht⟩)
  have hmul (r : R) (hr : r ∈ Submodule.span R (↑G : Set R)) :
      ∀ q : R, homogeneousComponent d (q * r) ∈ J := by
    induction hr using Submodule.span_induction with
    | mem g hg =>
        intro q
        exact hterm ⟨g, hg⟩ q
    | zero => simp
    | add x y _ _ hx hy =>
        intro q
        simpa only [mul_add, map_add] using J.add_mem (hx q) (hy q)
    | smul a x _ hx =>
        intro q
        simpa only [smul_eq_mul, mul_assoc] using hx (q * a)
  simpa only [one_mul, homogeneousComponent_eq_self hp] using hmul p hspanp 1

end OMA_Helpers

open OMA_Helpers

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_423808.main := by
  classical
  intro n I hI hprime
  let C₀ : Set (Fin (n + 1) → Complex) := zeroLocus Complex I \ {0}
  change C₀.Nonempty → _
  intro hC
  have coord (v : ↥C₀) : ∃ i : Fin (n + 1), v.val i ≠ 0 := by
    by_contra! h
    apply v.property.2
    exact Set.mem_singleton_iff.mpr (funext h)
  obtain ⟨v, hv⟩ := hC
  obtain ⟨j, hj⟩ := coord ⟨v, hv⟩
  have heval {w : Fin (n + 1) → Complex} (hw : w ∈ zeroLocus Complex I)
      {p : MvPolynomial (Fin (n + 1)) Complex} (hp : p ∈ I) : eval w p = 0 :=
    (mem_zeroLocus_iff.mp hw) p hp
  have hjI : X j ∉ I := by
    intro h
    exact hj (by simpa only [eval_X] using heval hv.1 h)
  let J := I ⊔ Ideal.span {X j}
  have hjJ : X j ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨B, hB⟩ := saturation_bound J
  refine ⟨B, ?_⟩
  intro k hk hkB s hs
  choose m p hp hr using hs
  have cross {q : MvPolynomial (Fin (n + 1)) Complex} {a : ℕ}
      (hq : ∀ w : ↥C₀, w.val j ≠ 0 → s w * (w.val j) ^ a = eval w.val q)
      (i : Fin (n + 1)) :
      X i * (q * X i ^ m i - p i * X j ^ a) ∈ I := by
    refine (hprime.mem_or_mem ?_).resolve_left hjI
    rw [← hprime.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := Complex) I]
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    change eval w (X j * (X i * (q * X i ^ m i - p i * X j ^ a))) = 0
    by_cases hwj : w j = 0
    · simp [hwj]
    by_cases hwi : w i = 0
    · simp [hwi]
    have hwC : w ∈ C₀ := ⟨hw, by
      intro he
      have hh : w = 0 := Set.mem_singleton_iff.mp he
      exact hwj (by simp [hh])⟩
    have ha := hq ⟨w, hwC⟩ hwj
    have hb := hr i ⟨w, hwC⟩ hwi
    change s ⟨w, hwC⟩ * w j ^ a = eval w q at ha
    change s ⟨w, hwC⟩ * w i ^ m i = eval w (p i) at hb
    simp only [map_mul, map_sub, map_pow, eval_X, ← ha, ← hb]
    ring
  have lower (a : ℕ) (q : MvPolynomial (Fin (n + 1)) Complex)
      (hq : IsHomogeneous q (k + a))
      (hrep : ∀ w : ↥C₀, w.val j ≠ 0 → s w * (w.val j) ^ a = eval w.val q) :
      ∃ r : MvPolynomial (Fin (n + 1)) Complex, IsHomogeneous r k ∧
        ∀ w : ↥C₀, w.val j ≠ 0 → s w = eval w.val r := by
    induction a generalizing q with
    | zero =>
        exact ⟨q, by simpa using hq, by simpa using hrep⟩
    | succ a ih =>
        have ht (i : Fin (n + 1)) : ∃ t : ℕ, X i ^ t * q ∈ J := by
          refine ⟨m i + 1, ?_⟩
          have hd : X i * (q * X i ^ m i - p i * X j ^ (a + 1)) ∈ J :=
            Ideal.mem_sup_left (cross hrep i)
          have hprod : X i * (p i * X j ^ (a + 1)) ∈ J := by
            rw [pow_succ, ← mul_assoc, ← mul_assoc]
            exact J.mul_mem_left _ hjJ
          rw [show X i ^ (m i + 1) * q =
              X i * (q * X i ^ m i - p i * X j ^ (a + 1)) +
                X i * (p i * X j ^ (a + 1)) by ring]
          exact J.add_mem hd hprod
        have hqJ := hB (k + (a + 1)) q (by omega) hq ht
        obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hqJ
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hc
        have hdiff : q - u * X j ∈ I := by
          rw [hu, ← hbc, add_sub_cancel_right]
          exact hb
        let r := homogeneousComponent (k + a) u
        have hrI : q - r * X j ∈ I := by
          have h := hI _ hdiff (k + a + 1)
          have hq' : IsHomogeneous q (k + a + 1) := by
            simpa only [Nat.add_assoc] using hq
          rw [map_sub, homogeneousComponent_eq_self hq',
            component_mul_hom (k + a) u (isHomogeneous_X (σ := Fin (n + 1)) (R := Complex) j)] at h
          exact h
        refine ih r (homogeneousComponent_isHomogeneous _ _) ?_
        intro w hwj
        have he : eval w.val q = eval w.val r * w.val j := by
          simpa only [map_sub, map_mul, eval_X, sub_eq_zero] using heval w.property.1 hrI
        apply mul_right_cancel₀ hwj
        rw [← he, ← hrep w hwj, pow_succ, mul_assoc]
  obtain ⟨r, hrdeg, hrep⟩ := lower (m j) (p j) (hp j) (hr j)
  refine ⟨r, hrdeg, ?_⟩
  intro w
  obtain ⟨i, hi⟩ := coord w
  have hc := cross (q := r) (a := 0) (by simpa using hrep) i
  have hz := heval w.property.1 hc
  simp only [map_mul, map_pow, map_sub, eval_X, pow_zero, mul_one] at hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)
  exact mul_right_cancel₀ (pow_ne_zero _ hi) (he.trans (hr i w hi).symm)
