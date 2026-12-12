import OMAStatements.S_mo_308960
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NthRewrite

/-
Crux:
  ∀ (n : ℕ), 1 ≤ n → ∀ (p : veroneseChart n), vertexIdeal n p →
    ((∀ m : Fin 2 →₀ ℕ, m 0 + m 1 = n → MvPolynomial.coeff m p.1 = 0) ↔
      inVertexIdealSq n p)

When the degree-n coefficients vanish, each supported monomial has degree
greater than n. Split off exponents (min (m 0) n, n - min (m 0) n).
-/

open OMA.S_mo_308960

open scoped BigOperators
open MvPolynomial

private abbrev Exp (k : ℕ) := Fin k →₀ ℕ

private noncomputable def ex2 (x y : ℕ) : Exp 2 := Finsupp.single 0 x + Finsupp.single 1 y

private theorem ex2_zero (x y : ℕ) : ex2 x y 0 = x := by simp [ex2]
private theorem ex2_one (x y : ℕ) : ex2 x y 1 = y := by simp [ex2]

private theorem ex2_eta (m : Exp 2) : ex2 (m 0) (m 1) = m := by
  ext i
  fin_cases i <;> first | exact ex2_zero _ _ | exact ex2_one _ _

private theorem ex2_add (x y z t : ℕ) : ex2 x y + ex2 z t = ex2 (x + z) (y + t) := by
  ext i
  fin_cases i
  · change (ex2 x y + ex2 z t) 0 = ex2 (x + z) (y + t) 0
    simp only [Finsupp.add_apply, ex2_zero]
  · change (ex2 x y + ex2 z t) 1 = ex2 (x + z) (y + t) 1
    simp only [Finsupp.add_apply, ex2_one]

private noncomputable def vmon (n : ℕ) (m : Exp 2) (c : ℚ) (h : n ∣ m 0 + m 1) :
    veroneseChart n :=
  ⟨monomial m c, by
    intro j hj
    have he : j = m := by
      by_contra hne
      exact (mem_support_iff.mp hj) (by simp [coeff_monomial, Ne.symm hne])
    simpa [he] using h⟩

private theorem vmon_vertex {n : ℕ} {m : Exp 2} {c : ℚ} {h : n ∣ m 0 + m 1}
    (hm : 0 < m 0 + m 1) : vertexIdeal n (vmon n m c h) := by
  have hne : m ≠ 0 := by
    intro he
    simp [he] at hm
  change coeff 0 (monomial m c) = 0
  simp [coeff_monomial, hne]

private theorem vertex_coeff {n : ℕ} {p : veroneseChart n} :
    vertexIdeal n p ↔ coeff 0 p.1 = 0 := Iff.rfl

private theorem vertex_of_degree {n : ℕ} {p : veroneseChart n} (hp : vertexIdeal n p)
    {m : Exp 2} (hm : m ∈ p.1.support) (hn : 0 < n) : n ≤ m 0 + m 1 := by
  have hpos : 0 < m 0 + m 1 := by
    by_contra h
    have hz : m = 0 := by
      rw [← ex2_eta m]
      have h0 : m 0 = 0 := by omega
      have h1 : m 1 = 0 := by omega
      simp [h0, h1, ex2]
    exact (mem_support_iff.mp hm) (by simpa [hz] using vertex_coeff.mp hp)
  exact Nat.le_of_dvd hpos (p.property _ hm)

private theorem coeff_vertex_mul {n : ℕ} (hn : 0 < n) (a b : veroneseChart n)
    (ha : vertexIdeal n a) (hb : vertexIdeal n b) (m : Exp 2) (hm : m 0 + m 1 = n) :
    coeff m (a * b : veroneseChart n).1 = 0 := by
  change coeff m (a.1 * b.1) = 0
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  by_contra hne
  have h1 := vertex_of_degree ha (mem_support_iff.mpr (left_ne_zero_of_mul hne)) hn
  have h2 := vertex_of_degree hb (mem_support_iff.mpr (right_ne_zero_of_mul hne)) hn
  have he : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← he, Finsupp.add_apply, Finsupp.add_apply] at hm
  omega

private theorem sq_zero (n : ℕ) : inVertexIdealSq n 0 :=
  ⟨∅, 0, 0, by simp, by simp⟩

private theorem sq_add_prod {n : ℕ} {p a b : veroneseChart n}
    (hp : inVertexIdealSq n p) (ha : vertexIdeal n a) (hb : vertexIdeal n b) :
    inVertexIdealSq n (a * b + p) := by
  obtain ⟨s, f, g, hfg, hp⟩ := hp
  let F : ℕ → veroneseChart n := fun i => Nat.casesOn i a f
  let G : ℕ → veroneseChart n := fun i => Nat.casesOn i b g
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hz : 0 ∉ s.map e := by simp [e]
  refine ⟨insert 0 (s.map e), F, G, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨ha, hb⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact hfg j hj
  · rw [Finset.sum_insert hz, Finset.sum_map, hp]
    rfl

private theorem vertex_square {n : ℕ} (hn : 0 < n) (p : veroneseChart n)
    (hp : vertexIdeal n p) :
    (∀ m : Exp 2, m 0 + m 1 = n → coeff m p.1 = 0) ↔ inVertexIdealSq n p := by
  constructor
  · intro h
    have hs : ∀ m (hm : m ∈ p.1.support), ∃ a b : veroneseChart n,
        vertexIdeal n a ∧ vertexIdeal n b ∧
        vmon n m (coeff m p.1) (p.property m hm) = a * b := by
      intro m hm
      have hd := vertex_of_degree hp hm hn
      have hlt : n < m 0 + m 1 := by
        by_contra hh
        exact (mem_support_iff.mp hm) (h m (by omega))
      let x := min (m 0) n
      let y := n - x
      have hx : x ≤ m 0 := min_le_left _ _
      have hy : y ≤ m 1 := by dsimp [y, x]; omega
      have hxy : x + y = n := by dsimp [y, x]; omega
      let r := ex2 x y
      let s := ex2 (m 0 - x) (m 1 - y)
      have hr : r 0 + r 1 = n := by simpa [r, ex2_zero, ex2_one] using hxy
      have hsum : r + s = m := by
        have h0 : x + (m 0 - x) = m 0 := by omega
        have h1 : y + (m 1 - y) = m 1 := by omega
        dsimp only [r, s]
        rw [ex2_add, h0, h1, ex2_eta]
      have hds : n ∣ s 0 + s 1 := by
        have hh := p.property m hm
        rw [← hsum, Finsupp.add_apply, Finsupp.add_apply] at hh
        have he : r 0 + s 0 + (r 1 + s 1) = n + (s 0 + s 1) := by omega
        rw [he] at hh
        simpa using Nat.dvd_sub hh (dvd_refl n)
      have hps : 0 < s 0 + s 1 := by
        have hs0 := congrArg (fun t : Exp 2 => t 0) hsum
        have hs1 := congrArg (fun t : Exp 2 => t 1) hsum
        simp only [Finsupp.add_apply] at hs0 hs1
        omega
      refine ⟨vmon n r (coeff m p.1) (hr ▸ dvd_refl n), vmon n s 1 hds,
        vmon_vertex (hr.symm ▸ hn), vmon_vertex hps, ?_⟩
      apply Subtype.ext
      change monomial m (coeff m p.1) = monomial r (coeff m p.1) * monomial s 1
      rw [monomial_mul, hsum, mul_one]
    let term (m : Exp 2) : veroneseChart n :=
      if hm : m ∈ p.1.support then vmon n m (coeff m p.1) (p.property m hm) else 0
    have he : p = ∑ m ∈ p.1.support, term m := by
      apply Subtype.ext
      change p.1 = (∑ m ∈ p.1.support, term m : veroneseChart n).1
      rw [show (∑ m ∈ p.1.support, term m : veroneseChart n).1 =
          ∑ m ∈ p.1.support, (term m).1 from map_sum (veroneseChart n).subtype _ _]
      trans ∑ m ∈ p.1.support, monomial m (coeff m p.1)
      · exact p.1.as_sum
      · apply Finset.sum_congr rfl
        intro m hm
        rw [show term m = vmon n m (coeff m p.1) (p.property m hm) by exact dif_pos hm]
        rfl
    rw [he]
    have all : ∀ m ∈ p.1.support, ∃ a b : veroneseChart n,
        vertexIdeal n a ∧ vertexIdeal n b ∧ term m = a * b := by
      intro m hm
      rw [show term m = vmon n m (coeff m p.1) (p.property m hm) by exact dif_pos hm]
      exact hs m hm
    generalize p.1.support = t at all ⊢
    induction t using Finset.induction_on with
    | empty => simpa using sq_zero n
    | @insert m t hm ih =>
      obtain ⟨a, b, ha, hb, heq⟩ := all m (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert hm, heq]
      exact sq_add_prod (ih fun j hj => all j (Finset.mem_insert_of_mem hj)) ha hb
  · rintro ⟨s, a, b, h, rfl⟩ m hm
    change coeff m ((veroneseChart n).subtype (∑ i ∈ s, a i * b i)) = 0
    rw [map_sum, coeff_sum]
    exact Finset.sum_eq_zero fun i hi => coeff_vertex_mul hn _ _ (h i hi).1 (h i hi).2 m hm

private theorem scale_at {A : Type*} [Zero A] (m : ℕ) (hm : 0 < m)
    (g : ℕ → A → A) (d : ℕ) (a : A) :
    scaleGrading m g (m * d) a = g d a := by
  simp [scaleGrading, Nat.mul_comm m d, Nat.mul_div_cancel _ hm]

private theorem scale_comp {A : Type*} [Zero A] (g : ℕ → A → A)
    (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    scaleGrading m (scaleGrading t g) = scaleGrading (m * t) g := by
  funext d a
  by_cases h : m ∣ d
  · obtain ⟨k, rfl⟩ := h
    rw [scale_at m hm]
    by_cases h' : t ∣ k
    · obtain ⟨j, rfl⟩ := h'
      rw [scale_at t ht, ← Nat.mul_assoc, scale_at _ (Nat.mul_pos hm ht)]
    · have hne : ¬ m * t ∣ m * k := by
        rintro ⟨j, hj⟩
        apply h'
        exact ⟨j, Nat.eq_of_mul_eq_mul_left hm (by simpa [Nat.mul_assoc] using hj)⟩
      simp [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, h', hne]
  · have hne : ¬ m * t ∣ d := fun hh => h ((dvd_mul_right m t).trans hh)
    simp [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, h, hne]

private theorem grading_scale {A : Type*} [CommRing A] (g : ℕ → A → A)
    (hg : isNatGrading g) (m : ℕ) (hm : 0 < m) :
    isNatGrading (scaleGrading m g) := by
  obtain ⟨hadd, hproj, hfin, hone, hmul⟩ := hg
  have hg0 (d : ℕ) : g d 0 = 0 := by
    have h := hadd d 0 0
    simp only [add_zero] at h
    exact add_left_cancel (show g d 0 + g d 0 = g d 0 + 0 by simpa using h.symm)
  have dead (d : ℕ) (hd : ¬ m ∣ d) (a : A) : scaleGrading m g d a = 0 := by
    simp [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, hd]
  have zero (d : ℕ) : scaleGrading m g d 0 = 0 := by simp [scaleGrading, hg0]
  have inj : Function.Injective (m * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    by_cases hd : m ∣ d
    · obtain ⟨j, rfl⟩ := hd
      simpa only [scale_at m hm] using hadd j a b
    · simp [dead d hd]
  · intro d e a
    by_cases hd : m ∣ d
    · obtain ⟨i, rfl⟩ := hd
      by_cases he : m ∣ e
      · obtain ⟨j, rfl⟩ := he
        simpa only [scale_at m hm, inj.eq_iff] using hproj i j a
      · have hne : m * i ≠ e := fun hh => he ⟨i, hh.symm⟩
        simp [dead e he, zero, hne]
    · simp [dead d hd]
  · intro a
    obtain ⟨N, hN, hsum⟩ := hfin a
    refine ⟨m * N, ?_, ?_⟩
    · intro d hd
      by_cases hh : m ∣ d
      · obtain ⟨k, rfl⟩ := hh
        rw [scale_at m hm]
        exact hN k ((Nat.mul_le_mul_left_iff hm).mp hd)
      · exact dead d hh a
    · let e : ℕ ↪ ℕ := ⟨(m * ·), inj⟩
      have hsub : (Finset.range N).map e ⊆ Finset.range (m * N) := by
        intro d hd
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hd
        exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hm)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        simpa only [e, Function.Embedding.coeFn_mk, scale_at m hm] using hsum
      · intro d hd hnot
        apply dead
        rintro ⟨k, rfl⟩
        apply hnot
        exact Finset.mem_map.mpr ⟨k,
          Finset.mem_range.mpr (by
            have hlt := Finset.mem_range.mp hd
            by_contra h
            exact (Nat.not_le_of_gt hlt) (Nat.mul_le_mul_left m (Nat.le_of_not_gt h))), rfl⟩
  · simpa [scaleGrading] using hone
  · intro d i j a b
    by_cases hi : m ∣ i
    · obtain ⟨u, rfl⟩ := hi
      by_cases hj : m ∣ j
      · obtain ⟨v, rfl⟩ := hj
        rw [← Nat.mul_add]
        by_cases hd : m ∣ d
        · obtain ⟨k, rfl⟩ := hd
          simpa only [scale_at m hm, inj.eq_iff] using hmul k u v a b
        · simp [dead d hd, show d ≠ m * (u + v) from fun h => hd ⟨u + v, h⟩]
      · simp [dead j hj, zero]
    · simp [dead i hi, zero]

private theorem proj_change {A : Type*} [CommRing A] {g h : ℕ → A → A}
    (P : A → Prop) (hp : isProjPoint g P)
    (hir : ∀ a, isIrrelevant g a → isIrrelevant h a)
    (hhom : ∀ a, P a → ∀ d, P (h d a)) : isProjPoint h P := by
  obtain ⟨h0, hadd, hmul, h1, hprime, _, a, ha, hPa⟩ := hp
  exact ⟨h0, hadd, hmul, h1, hprime, hhom, a, hir a ha, hPa⟩

private theorem proj_scale {A : Type*} [CommRing A] (g : ℕ → A → A)
    (m : ℕ) (hm : 0 < m) (P : A → Prop) :
    isProjPoint (scaleGrading m g) P ↔ isProjPoint g P := by
  have hir (a : A) : isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a := by
    simp [isIrrelevant, scaleGrading]
  constructor
  · intro hp
    refine proj_change P hp (fun a => (hir a).mp) ?_
    intro a ha d
    simpa only [scale_at m hm] using hp.2.2.2.2.2.1 a ha (m * d)
  · intro hp
    refine proj_change P hp (fun a => (hir a).mpr) ?_
    intro a ha d
    by_cases hd : m ∣ d
    · obtain ⟨i, rfl⟩ := hd
      simpa only [scale_at m hm] using hp.2.2.2.2.2.1 a ha i
    · simpa [scaleGrading, ← Nat.dvd_iff_mod_eq_zero, hd] using hp.1

private def wt {k : ℕ} (w : Fin k → ℕ) (m : Exp k) : ℕ :=
  ∑ i, w i * m i

private theorem wt_add {k : ℕ} (w : Fin k → ℕ) (m j : Exp k) :
    wt w (m + j) = wt w m + wt w j := by
  simp [wt, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem coeff_weight {k : ℕ} (w : Fin k → ℕ) (d : ℕ)
    (p : MvPolynomial (Fin k) ℚ) (m : Exp k) :
    coeff m (weightGrading w d p) = if wt w m = d then coeff m p else 0 := by
  classical
  unfold weightGrading
  rw [coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · by_cases h : wt w m = d <;> simp [wt, coeff_monomial] at h ⊢ <;> simp [h]
    · intro j _ hj
      by_cases h : wt w j = d <;> simp [wt, coeff_monomial] at h ⊢ <;> simp [h, hj]
    · exact fun h => (h hm).elim
  · have hz : coeff m p = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
    simp only [hz, ite_self]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ m := fun h => hm (h ▸ hj)
    by_cases h : wt w j = d <;> simp [wt, coeff_monomial] at h ⊢ <;> simp [h, hne]

private theorem weight_homog {k : ℕ} (w : Fin k → ℕ) (d : ℕ)
    (p : MvPolynomial (Fin k) ℚ) :
    isHomog (weightGrading w) d p ↔ ∀ m ∈ p.support, wt w m = d := by
  constructor
  · intro h m hm
    by_contra hne
    have he := congrArg (coeff m) h
    rw [coeff_weight, if_neg hne] at he
    exact (mem_support_iff.mp hm) he.symm
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [coeff_weight]
    by_cases hm : m ∈ p.support
    · simp [h m hm]
    · have hz : coeff m p = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
      simp [hz]

private theorem weight_support {k : ℕ} (w : Fin k → ℕ) (d : ℕ)
    (p : MvPolynomial (Fin k) ℚ) {m : Exp k} (hm : m ∈ (weightGrading w d p).support) :
    wt w m = d := by
  by_contra h
  exact (mem_support_iff.mp hm) (by simp [coeff_weight, h])

private theorem grading_weight {k : ℕ} (w : Fin k → ℕ) :
    isNatGrading (weightGrading w) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    ext m
    simp only [coeff_weight, coeff_add]
    split <;> simp
  · intro d e a
    ext m
    simp only [coeff_weight]
    by_cases hde : d = e
    · subst e
      by_cases h : wt w m = d <;> simp [coeff_weight, h]
    · by_cases hd : wt w m = d
      · have he : wt w m ≠ e := hd ▸ hde
        simp [hd, he, hde]
      · simp [hd, hde]
  · intro a
    let N := a.support.sup (wt w) + 1
    have bound (m : Exp k) (hm : m ∈ a.support) : wt w m < N :=
      Nat.lt_succ_of_le (Finset.le_sup hm)
    refine ⟨N, ?_, ?_⟩
    · intro d hd
      ext m
      rw [coeff_weight, coeff_zero]
      by_cases hm : m ∈ a.support
      · exact if_neg (by have := bound m hm; omega)
      · have hz : coeff m a = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
        simp [hz]
    · ext m
      simp only [coeff_sum, coeff_weight]
      by_cases hm : m ∈ a.support
      · rw [Finset.sum_eq_single (wt w m)]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · exact fun h => (h (Finset.mem_range.mpr (bound m hm))).elim
      · have hz : coeff m a = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
        simp [hz]
  · apply (weight_homog w 0 1).mpr
    intro m hm
    have hz : m = 0 := by
      by_contra h
      exact (mem_support_iff.mp hm) (by simp [coeff_one, Ne.symm h])
    simp [hz, wt]
  · intro d i j a b
    let p := weightGrading w i a
    let q := weightGrading w j b
    have h : ∀ m ∈ (p * q).support, wt w m = i + j := by
      intro m hm
      rw [mem_support_iff, coeff_mul] at hm
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have h1 : x.1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h2 : x.2 ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have he : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [← he, wt_add,
        weight_support w i a h1, weight_support w j b h2]
    change weightGrading w d (p * q) = if d = i + j then p * q else 0
    by_cases hd : d = i + j
    · subst d
      simpa [isHomog] using (weight_homog w (i + j) (p * q)).mpr h
    · rw [if_neg hd]
      ext m
      rw [coeff_weight, coeff_zero]
      by_cases hm : m ∈ (p * q).support
      · simp [h m hm, Ne.symm hd]
      · have hz : coeff m (p * q) = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hm)
        simp [hz]

private theorem wt_two (a b : ℕ) (m : Exp 2) :
    wt (fun i : Fin 2 => if i = 0 then a else b) m = a * m 0 + b * m 1 := by
  simp [wt, Fin.sum_univ_two]

private noncomputable def ex3 (x y z : ℕ) : Exp 3 :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z

private theorem ex3_zero (x y z : ℕ) : ex3 x y z 0 = x := by simp [ex3]
private theorem ex3_one (x y z : ℕ) : ex3 x y z 1 = y := by simp [ex3]
private theorem ex3_two (x y z : ℕ) : ex3 x y z 2 = z := by simp [ex3]

private theorem wt_three (n : ℕ) (m : Exp 3) :
    wt (fun i : Fin 3 => if i = 2 then n else 1) m = m 0 + m 1 + n * m 2 := by
  simp [wt, Fin.sum_univ_three]

private theorem mon_two (m : Exp 2) (c : ℚ) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, ← monomial_zero']
  rw [monomial_mul, monomial_mul, zero_add, mul_one, mul_one]
  exact congrArg (fun e => monomial e c) (ex2_eta m).symm

private theorem eval_two (m : Exp 2) (c : ℚ) :
    eval2AtX1 (monomial m c) = Polynomial.monomial (m 1) c := by
  rw [eval2AtX1, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_three_X (m : Exp 3) (c : ℚ) :
    eval3AtX1 (monomial m c) = monomial (ex2 (m 1) (m 2)) c := by
  rw [eval3AtX1, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  change C c * (1 ^ m 0 * X 0 ^ m 1 * X 1 ^ m 2) = _
  rw [one_pow, one_mul]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, ← monomial_zero', monomial_mul]
  simp [ex2]

private theorem eval_three_Z (m : Exp 3) (c : ℚ) :
    eval3AtZ1 (monomial m c) = monomial (ex2 (m 0) (m 1)) c := by
  rw [eval3AtZ1, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  change C c * (X 0 ^ m 0 * X 1 ^ m 1 * 1 ^ m 2) = _
  rw [one_pow, mul_one]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, ← monomial_zero', monomial_mul]
  simp [ex2]

private theorem mon_homog {k : ℕ} (w : Fin k → ℕ) (m : Exp k) (c : ℚ) :
    isHomog (weightGrading w) (wt w m) (monomial m c) := by
  apply (weight_homog _ _ _).mpr
  intro j hj
  have he := Finset.mem_singleton.mp (support_monomial_subset hj)
  rw [he]

private theorem homog_lift_sum {k : ℕ} {B : Type*} [CommRing B] {ι : Type*}
    (w : Fin k → ℕ) (d : ℕ) (e : MvPolynomial (Fin k) ℚ →+* B)
    (s : Finset ι) (u : ι → B)
    (h : ∀ i ∈ s, ∃ m : Exp k, ∃ c : ℚ, wt w m = d ∧ e (monomial m c) = u i) :
    ∃ f, isHomog (weightGrading w) d f ∧ e f = ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, (weight_homog _ _ _).mpr (by simp), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m, c, hm, he⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨f, hf, hfe⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hmon := mon_homog w m c
    rw [hm] at hmon
    change weightGrading w d (monomial m c) = _ at hmon
    change weightGrading w d f = f at hf
    refine ⟨monomial m c + f, ?_, by rw [map_add, he, hfe, Finset.sum_insert hi]⟩
    change weightGrading w d (monomial m c + f) = _
    rw [(grading_weight w).1, hmon, hf]

private theorem chart_two_homog (a b : ℕ) (ha : 0 < a) (p : Polynomial ℚ) :
    p ∈ chart2X a b ↔
      ∃ k f, isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b))
        (k * a) f ∧ eval2AtX1 f = p := by
  constructor
  · intro hp
    let K := p.support.sup (fun j => b * j)
    obtain ⟨f, hf, he⟩ := homog_lift_sum (fun i : Fin 2 => if i = 0 then a else b)
      (K * a) eval2AtX1 p.support (fun j => Polynomial.monomial j (p.coeff j)) (by
        intro j hj
        obtain ⟨q, hq⟩ := hp j hj
        have hK : b * j ≤ K := Finset.le_sup hj
        have hqK : q ≤ K := by
          have hqa : q ≤ a * q := by
            simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ a by omega)
          omega
        refine ⟨ex2 (K - q) j, p.coeff j, ?_, by rw [eval_two, ex2_one]⟩
        rw [wt_two, ex2_zero, ex2_one, hq, ← mul_add, Nat.sub_add_cancel hqK, mul_comm])
    exact ⟨K, f, hf, he.trans p.as_sum_support.symm⟩
  · rintro ⟨k, f, hf, rfl⟩
    have hwt := (weight_homog _ _ _).mp hf
    rw [f.as_sum, map_sum]
    apply (chart2X a b).sum_mem
    intro m hm
    rw [eval_two]
    intro j hj
    have he : j = m 1 := by
      by_contra h
      exact (Polynomial.mem_support_iff.mp hj) (by simp [Polynomial.coeff_monomial, Ne.symm h])
    subst j
    have hd := hwt m hm
    rw [wt_two] at hd
    have h : a ∣ a * m 0 + b * m 1 := by rw [hd, mul_comm]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub h (dvd_mul_right a (m 0))

private theorem chart_X_three (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    ∃ k f, isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1))
      k f ∧ eval3AtX1 f = p := by
  let K := p.support.sup (fun m => m 0 + n * m 1)
  obtain ⟨f, hf, he⟩ := homog_lift_sum (fun i : Fin 3 => if i = 2 then n else 1)
    K eval3AtX1 p.support (fun m => monomial m (coeff m p)) (by
      intro m hm
      have hK : m 0 + n * m 1 ≤ K := Finset.le_sup (f := fun j => j 0 + n * j 1) hm
      refine ⟨ex3 (K - (m 0 + n * m 1)) (m 0) (m 1), coeff m p, ?_, ?_⟩
      · rw [wt_three, ex3_zero, ex3_one, ex3_two]
        omega
      · rw [eval_three_X, ex3_one, ex3_two, ex2_eta])
  exact ⟨K, f, hf, he.trans p.as_sum.symm⟩

private theorem chart_Z_three (n : ℕ) (hn : 0 < n) (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ veroneseChart n ↔ ∃ k f, isHomog
      (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) (k * n) f ∧ eval3AtZ1 f = p := by
  constructor
  · intro hp
    let K := p.support.sup (fun m => m 0 + m 1)
    obtain ⟨f, hf, he⟩ := homog_lift_sum (fun i : Fin 3 => if i = 2 then n else 1)
      (K * n) eval3AtZ1 p.support (fun m => monomial m (coeff m p)) (by
        intro m hm
        obtain ⟨q, hq⟩ := hp m hm
        have hK : m 0 + m 1 ≤ K := Finset.le_sup (f := fun j => j 0 + j 1) hm
        have hqK : q ≤ K := by
          have hqn : q ≤ n * q := by
            simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ n by omega)
          omega
        refine ⟨ex3 (m 0) (m 1) (K - q), coeff m p, ?_, ?_⟩
        · rw [wt_three, ex3_zero, ex3_one, ex3_two, hq, ← mul_add]
          rw [Nat.add_sub_of_le hqK, mul_comm]
        · rw [eval_three_Z, ex3_zero, ex3_one, ex2_eta])
    exact ⟨K, f, hf, he.trans p.as_sum.symm⟩
  · rintro ⟨k, f, hf, rfl⟩
    have hwt := (weight_homog _ _ _).mp hf
    rw [f.as_sum, map_sum]
    apply (veroneseChart n).sum_mem
    intro m hm
    rw [eval_three_Z]
    have hd := hwt m hm
    rw [wt_three] at hd
    have h : n ∣ (m 0 + m 1) + n * m 2 := by rw [hd, mul_comm]; exact dvd_mul_right _ _
    have h' : n ∣ m 0 + m 1 := by
      simpa using Nat.dvd_sub h (dvd_mul_right n (m 2))
    exact (vmon n (ex2 (m 0) (m 1)) _ (by simpa only [ex2_zero, ex2_one] using h')).property

private theorem proj_sum {A : Type*} [CommRing A] {g : ℕ → A → A}
    {P : A → Prop} (hp : isProjPoint g P) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hp.2.1 _ _ (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem proj_zero_weight (P : MvPolynomial (Fin 2) ℚ → Prop) :
    ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P := by
  intro hp
  obtain ⟨p, hp0, hpP⟩ := hp.2.2.2.2.2.2
  have he : weightGrading (fun _ : Fin 2 => 0) 0 p = p := by
    ext m
    simp [coeff_weight, wt]
  exact hpP (show P p by
    have hz : p = 0 := he.symm.trans hp0
    rw [hz]
    exact hp.1)

private theorem proj_weight_witness (a b : ℕ) (P : MvPolynomial (Fin 2) ℚ → Prop)
    (hp : isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P) :
    ∃ (p : MvPolynomial (Fin 2) ℚ) (m : Exp 2), m ∈ p.support ∧
      0 < a * m 0 + b * m 1 ∧ ¬ P (monomial m (coeff m p)) := by
  classical
  obtain ⟨p, hp0, hpP⟩ := hp.2.2.2.2.2.2
  have h0 : weightGrading (fun i : Fin 2 => if i = 0 then a else b) 0 p = 0 := hp0
  have hm : ∃ m ∈ p.support, ¬ P (monomial m (coeff m p)) := by
    by_contra! h
    exact hpP (p.as_sum ▸ proj_sum hp p.support _ h)
  obtain ⟨m, hm, hP⟩ := hm
  refine ⟨p, m, hm, ?_, hP⟩
  by_contra! h
  have hh := congrArg (coeff m) h0
  rw [coeff_weight, wt_two, if_pos (Nat.eq_zero_of_le_zero h), coeff_zero] at hh
  exact mem_support_iff.mp hm hh

private theorem proj_mon_two {a b : ℕ} {P : MvPolynomial (Fin 2) ℚ → Prop}
    (hp : isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P)
    (m : Exp 2) (c : ℚ)
    (h : (P (X 0) ∧ 0 < m 0) ∨ (P (X 1) ∧ 0 < m 1)) :
    P (monomial m c) := by
  rw [mon_two]
  rcases h with ⟨hP, hm⟩ | ⟨hP, hm⟩
  · have he : m 0 = (m 0 - 1) + 1 := by omega
    nth_rw 1 [he]
    rw [pow_succ]
    have heq : (C c : MvPolynomial (Fin 2) ℚ) * (X 0 ^ (m 0 - 1) * X 0) * X 1 ^ m 1 =
        (C c * X 0 ^ (m 0 - 1) * X 1 ^ m 1) * X 0 := by ac_rfl
    rw [heq]
    exact hp.2.2.1 _ _ hP
  · have he : m 1 = (m 1 - 1) + 1 := by omega
    nth_rw 1 [he]
    rw [pow_succ, ← mul_assoc]
    exact hp.2.2.1 _ _ hP

private theorem proj_weight_axis (a : ℕ) (P : MvPolynomial (Fin 2) ℚ → Prop)
    (hp : isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P) :
    ¬ P (X 0) := by
  intro h
  obtain ⟨p, m, _, hm, hP⟩ := proj_weight_witness a 0 P hp
  have h0 : 0 < m 0 := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hm
  exact hP (proj_mon_two hp m _ (Or.inl ⟨h, h0⟩))

private theorem proj_weight_cover (a b : ℕ) (P : MvPolynomial (Fin 2) ℚ → Prop)
    (hp : isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P) :
    ¬ P (X 0) ∨ ¬ P (X 1) := by
  classical
  by_contra! h
  obtain ⟨p, m, _, hm, hP⟩ := proj_weight_witness a b P hp
  by_cases h0 : 0 < m 0
  · exact hP (proj_mon_two hp m _ (Or.inl ⟨h.1, h0⟩))
  · have h1 : 0 < m 1 := by
      by_contra! h1
      simp [Nat.eq_zero_of_not_pos h0, Nat.eq_zero_of_le_zero h1] at hm
    exact hP (proj_mon_two hp m _ (Or.inr ⟨h.2, h1⟩))

private theorem chart_two_iso (a b : ℕ) (ha : 0 < a) :
    Nonempty (chart2X a b ≃+* Polynomial ℚ) := by
  classical
  let d := a.gcd b
  let r := a / d
  let s := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d * r = a := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hdb : d * s = b := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hr : 0 < r := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hda
    omega
  have hc : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hd
  have iff_dvd (j : ℕ) : a ∣ b * j ↔ r ∣ j := by
    rw [← hda, ← hdb, Nat.mul_assoc]
    constructor
    · intro h
      exact hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd h)
    · intro h
      exact Nat.mul_dvd_mul_left d (dvd_mul_of_dvd_right h s)
  have hmem (p : Polynomial ℚ) : Polynomial.expand ℚ r p ∈ chart2X a b := by
    intro j hj
    apply (iff_dvd j).mpr
    by_contra h
    exact (Polynomial.mem_support_iff.mp hj) (by rw [Polynomial.coeff_expand hr, if_neg h])
  let e : Polynomial ℚ →+* chart2X a b :=
    (Polynomial.expand ℚ r).toRingHom.codRestrict (chart2X a b) hmem
  have he : Function.Bijective e := by
    constructor
    · intro p q h
      exact Polynomial.expand_injective hr (congrArg Subtype.val h)
    · intro p
      let f (j : ℕ) := Polynomial.monomial (j / r) (p.1.coeff j)
      refine ⟨∑ j ∈ p.1.support, f j, ?_⟩
      apply Subtype.ext
      change Polynomial.expand ℚ r (∑ j ∈ p.1.support, f j) = p.1
      rw [map_sum]
      trans ∑ j ∈ p.1.support, Polynomial.monomial j (p.1.coeff j)
      · apply Finset.sum_congr rfl
        intro j hj
        dsimp only [f]
        rw [Polynomial.expand_monomial, Nat.div_mul_cancel ((iff_dvd j).mp (p.property j hj))]
      · exact p.1.as_sum_support.symm
  exact ⟨(RingEquiv.ofBijective e he).symm⟩

private noncomputable def coord (n : ℕ) : veroneseChart n →+ (Fin (n + 1) → ℚ) where
  toFun p i := coeff (ex2 i (n - i)) p.1
  map_zero' := by ext i; exact coeff_zero _
  map_add' p q := by ext i; exact coeff_add _ _ _

private theorem coord_scalar (n : ℕ) (c : ℚ) (p : veroneseChart n)
    (hc : C c ∈ veroneseChart n) :
    coord n (⟨C c, hc⟩ * p) = fun i => c * coord n p i := by
  ext i
  exact coeff_C_mul _ _ _

private theorem coord_surj (n : ℕ) (hn : 0 < n) (v : Fin (n + 1) → ℚ) :
    ∃ p : veroneseChart n, vertexIdeal n p ∧ coord n p = v := by
  classical
  let m (i : Fin (n + 1)) : Exp 2 := ex2 i (n - i)
  have hdeg (i : Fin (n + 1)) : m i 0 + m i 1 = n := by
    simp only [m, ex2_zero, ex2_one]
    have := i.isLt
    omega
  let t (i : Fin (n + 1)) := vmon n (m i) (v i) (hdeg i ▸ dvd_refl n)
  refine ⟨∑ i, t i, ?_, ?_⟩
  · rw [vertex_coeff]
    change coeff 0 ((veroneseChart n).subtype (∑ i, t i)) = 0
    rw [map_sum, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => vertex_coeff.mp (vmon_vertex ((hdeg i).symm ▸ hn))
  · ext i
    change coeff (m i) ((veroneseChart n).subtype (∑ j, t j)) = v i
    rw [map_sum, coeff_sum, Finset.sum_eq_single i]
    · simp [t, vmon, coeff_monomial]
    · intro j _ hj
      have he : m j ≠ m i := by
        intro hh
        apply hj
        apply Fin.ext
        simpa [m, ex2_zero] using congrArg (fun e : Exp 2 => e 0) hh
      simp [t, vmon, coeff_monomial, he]
    · simp

private theorem coord_kernel {n : ℕ} (hn : 0 < n) (p : veroneseChart n)
    (hp : vertexIdeal n p) : coord n p = 0 ↔ inVertexIdealSq n p := by
  rw [← vertex_square hn p hp]
  constructor
  · intro h m hm
    let i : Fin (n + 1) := ⟨m 0, by omega⟩
    have h1 : n - m 0 = m 1 := by omega
    have hh := congrFun h i
    change coeff (ex2 (m 0) (n - m 0)) p.1 = 0 at hh
    simpa only [h1, ex2_eta] using hh
  · intro h
    ext i
    apply h
    simp only [ex2_zero, ex2_one]
    have := i.isLt
    omega

private theorem vertex_sub {n : ℕ} {p q : veroneseChart n}
    (hp : vertexIdeal n p) (hq : vertexIdeal n q) : vertexIdeal n (p - q) := by
  change constantCoeff (p.1 - q.1) = 0
  change constantCoeff p.1 = 0 at hp
  change constantCoeff q.1 = 0 at hq
  rw [map_sub, hp, hq, sub_zero]

private theorem vertex_add {n : ℕ} {p q : veroneseChart n}
    (hp : vertexIdeal n p) (hq : vertexIdeal n q) : vertexIdeal n (p + q) := by
  change constantCoeff (p.1 + q.1) = 0
  change constantCoeff p.1 = 0 at hp
  change constantCoeff q.1 = 0 at hq
  rw [map_add, hp, hq, add_zero]

private theorem vertex_sq_map {n t : ℕ} (e : veroneseChart n ≃+* veroneseChart t)
    (he : ∀ p, vertexIdeal n p → vertexIdeal t (e p)) (p : veroneseChart n)
    (hp : inVertexIdealSq n p) : inVertexIdealSq t (e p) := by
  obtain ⟨s, a, b, h, rfl⟩ := hp
  refine ⟨s, e ∘ a, e ∘ b, fun i hi => ⟨he _ (h i hi).1, he _ (h i hi).2⟩, ?_⟩
  rw [map_sum]
  simp only [map_mul, Function.comp_apply]

private theorem vertex_dimension (n t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (e : veroneseChart n ≃+* veroneseChart t)
    (he : ∀ p, vertexIdeal t (e p) ↔ vertexIdeal n p) : n = t := by
  have he' (q : veroneseChart t) (hq : vertexIdeal t q) : vertexIdeal n (e.symm q) :=
    (he _).mp (by simpa using hq)
  have hsq (p : veroneseChart n) : inVertexIdealSq t (e p) ↔ inVertexIdealSq n p := by
    constructor
    · intro hp
      simpa using vertex_sq_map e.symm he' (e p) hp
    · exact vertex_sq_map e (fun p => (he p).mpr) p
  have same (p q : veroneseChart n) (hp : vertexIdeal n p) (hq : vertexIdeal n q) :
      coord t (e p) = coord t (e q) ↔ coord n p = coord n q := by
    have hd := vertex_sub hp hq
    have h := (coord_kernel ht (e (p - q)) ((he _).mpr hd)).trans
      ((hsq _).trans (coord_kernel hn (p - q) hd).symm)
    simpa only [map_sub, sub_eq_zero] using h
  let lift (v : Fin (n + 1) → ℚ) := Classical.choose (coord_surj n hn v)
  have hl (v : Fin (n + 1) → ℚ) : vertexIdeal n (lift v) ∧ coord n (lift v) = v :=
    Classical.choose_spec (coord_surj n hn v)
  let f : (Fin (n + 1) → ℚ) →+ (Fin (t + 1) → ℚ) := AddMonoidHom.mk'
    (fun v => coord t (e (lift v))) (by
      intro v w
      change coord t (e (lift (v + w))) = coord t (e (lift v)) + coord t (e (lift w))
      rw [← map_add, ← map_add]
      exact (same _ _ (hl _).1 (vertex_add (hl _).1 (hl _).1)).mpr
        (by rw [(hl _).2, map_add, (hl v).2, (hl w).2]))
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      change coord t (e (lift v)) = coord t (e (lift w)) at h
      simpa only [(hl v).2, (hl w).2] using (same _ _ (hl v).1 (hl w).1).mp h
    · intro w
      obtain ⟨q, hq, hw⟩ := coord_surj t ht w
      refine ⟨coord n (e.symm q), ?_⟩
      change coord t (e (lift (coord n (e.symm q)))) = w
      calc
        _ = coord t (e (e.symm q)) := (same _ _ (hl _).1 (he' q hq)).mpr (hl _).2
        _ = w := by simpa using hw
  let E := LinearEquiv.ofBijective f.toRatLinearMap hf
  have hdim := LinearEquiv.finrank_eq E
  simpa using hdim

private theorem degree_sum_two (m : Exp 2) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem chart_small_degree {n : ℕ} (p : veroneseChart n) (h : p.1.totalDegree < n) :
    p.1.totalDegree = 0 := by
  apply (totalDegree_eq_zero_iff (Fin 2) p.1).mpr
  intro m hm i
  have hle := le_totalDegree hm
  rw [degree_sum_two] at hle
  have hz := Nat.eq_zero_of_dvd_of_lt (p.property m hm) (show m 0 + m 1 < n by omega)
  have h0 : m 0 = 0 := by omega
  have h1 : m 1 = 0 := by omega
  fin_cases i
  · exact h0
  · exact h1

private theorem chart_unit_of_degree_zero {n : ℕ} (p : veroneseChart n)
    (hp : p ≠ 0) (hd : p.1.totalDegree = 0) : IsUnit p := by
  let c := coeff 0 p.1
  have he : p.1 = C c := by
    ext m
    by_cases hm : m = 0
    · subst m
      simp [c, coeff_C]
    · have hnot : m ∉ p.1.support := fun hs => hm (Finsupp.ext (by
        intro i
        exact (totalDegree_eq_zero_iff (Fin 2) p.1).mp hd m hs i))
      have hz : coeff m p.1 = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hnot)
      simp [coeff_C, Ne.symm hm, hz]
  have hc : c ≠ 0 := by
    intro hz
    apply hp
    apply Subtype.ext
    simpa [hz] using he
  refine isUnit_iff_exists_inv.mpr ⟨vmon n 0 c⁻¹ (by simp), ?_⟩
  apply Subtype.ext
  change p.1 * monomial 0 c⁻¹ = 1
  rw [he, monomial_zero', ← map_mul, mul_inv_cancel₀ hc, map_one]

private theorem chart_irred_degree {n : ℕ} (a : veroneseChart n)
    (ha : a ≠ 0) (hd : a.1.totalDegree = n)
    (u v : veroneseChart n) (h : a = u * v) : IsUnit u ∨ IsUnit v := by
  have hu : u ≠ 0 := by
    intro hu
    exact ha (by simp [h, hu])
  have hv : v ≠ 0 := by
    intro hv
    exact ha (by simp [h, hv])
  have hu' : u.1 ≠ 0 := fun hz => hu (Subtype.ext hz)
  have hv' : v.1 ≠ 0 := fun hz => hv (Subtype.ext hz)
  have hadd : n = u.1.totalDegree + v.1.totalDegree := by
    calc
      n = a.1.totalDegree := hd.symm
      _ = (u.1 * v.1).totalDegree := congrArg (fun p : veroneseChart n => p.1.totalDegree) h
      _ = _ := totalDegree_mul_of_isDomain hu' hv'
  by_cases hu0 : u.1.totalDegree < n
  · exact Or.inl (chart_unit_of_degree_zero u hu (chart_small_degree u hu0))
  · by_cases hv0 : v.1.totalDegree < n
    · exact Or.inr (chart_unit_of_degree_zero v hv (chart_small_degree v hv0))
    · have hz : n = 0 := by omega
      exact Or.inl (chart_unit_of_degree_zero u hu (by omega))

private theorem chart_monomial_nondiv {n : ℕ} {m j : Exp 2}
    (hm : n ∣ m 0 + m 1) (hj : n ∣ j 0 + j 1) (hlt : j 0 < m 0) :
    ¬ (vmon n m 1 hm ∣ vmon n j 1 hj) := by
  rintro ⟨p, hp⟩
  have he : monomial j (1 : ℚ) = monomial m 1 * p.1 := congrArg Subtype.val hp
  have h := congrArg (coeff j) he
  rw [coeff_monomial, if_pos rfl, coeff_mul] at h
  have hnz : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal j,
      coeff x.1 (monomial m (1 : ℚ)) * coeff x.2 p.1) ≠ 0 := by
    rw [← h]
    exact one_ne_zero
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hs : x.1 = m := Finset.mem_singleton.mp
    (support_monomial_subset (mem_support_iff.mpr (left_ne_zero_of_mul hxne)))
  have hxj : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h0 := congrArg (fun e : Exp 2 => e 0) hxj
  rw [Finsupp.add_apply, hs] at h0
  omega

private theorem chart_nonunique (n : ℕ) (hn : 2 ≤ n) :
    ∃ a b c d : veroneseChart n,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      ¬ IsUnit a ∧ ¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit d ∧
      (∀ u v : veroneseChart n, a = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, b = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, c = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, d = u * v → IsUnit u ∨ IsUnit v) ∧
      a * b = c * d ∧ ¬ (a ∣ c) ∧ ¬ (a ∣ d) := by
  let t (x y : ℕ) (h : x + y = n) : veroneseChart n :=
    vmon n (ex2 x y) 1 (by simp [ex2_zero, ex2_one, h])
  have nz (x y : ℕ) (h : x + y = n) : t x y h ≠ 0 := by
    intro he
    have hh := congrArg (fun p : veroneseChart n => coeff (ex2 x y) p.1) he
    change coeff (ex2 x y) (monomial (ex2 x y) (1 : ℚ)) = coeff (ex2 x y) 0 at hh
    simp [coeff_monomial] at hh
  have deg (x y : ℕ) (h : x + y = n) : (t x y h).1.totalDegree = n := by
    change (monomial (ex2 x y) (1 : ℚ)).totalDegree = n
    rw [totalDegree_monomial _ one_ne_zero, degree_sum_two, ex2_zero, ex2_one, h]
  have nu (x y : ℕ) (h : x + y = n) : ¬ IsUnit (t x y h) := by
    intro hh
    have hu : IsUnit (t x y h).1 := hh.map (veroneseChart n).subtype
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [deg x y h] at hz
    omega
  have ha : n + 0 = n := by omega
  have hb : 0 + n = n := by omega
  have hc : n - 1 + 1 = n := by omega
  have hd : 1 + (n - 1) = n := by omega
  let a := t n 0 ha
  let b := t 0 n hb
  let c := t (n - 1) 1 hc
  let d := t 1 (n - 1) hd
  refine ⟨a, b, c, d, nz _ _ ha, nz _ _ hb, nz _ _ hc, nz _ _ hd,
    nu _ _ ha, nu _ _ hb, nu _ _ hc, nu _ _ hd,
    chart_irred_degree a (nz _ _ ha) (deg _ _ ha),
    chart_irred_degree b (nz _ _ hb) (deg _ _ hb),
    chart_irred_degree c (nz _ _ hc) (deg _ _ hc),
    chart_irred_degree d (nz _ _ hd) (deg _ _ hd), ?_, ?_, ?_⟩
  · apply Subtype.ext
    change monomial (ex2 n 0) (1 : ℚ) * monomial (ex2 0 n) 1 =
      monomial (ex2 (n - 1) 1) 1 * monomial (ex2 1 (n - 1)) 1
    rw [monomial_mul, monomial_mul, ex2_add, ex2_add]
    simp [hc, hd]
  · exact chart_monomial_nondiv _ _ (by simp only [ex2_zero]; omega)
  · exact chart_monomial_nondiv _ _ (by simp only [ex2_zero]; omega)

theorem OMA.solution : type_of% @OMA.S_mo_308960.main := by
  refine ⟨?_, ?_, grading_weight, proj_zero_weight, ?_, ?_, grading_weight, ?_,
    vertex_dimension, chart_nonunique⟩
  · intro A _ g hg
    refine ⟨?_, scale_comp g, ?_⟩
    · funext d a
      simpa only [one_mul] using scale_at 1 (by omega) g d a
    · intro m hm
      refine ⟨grading_scale g hg m hm, ?_, proj_scale g m hm, ?_⟩
      · intro a
        simp [isIrrelevant, scaleGrading]
      · intro d f k a hf
        constructor
        · simpa [isHomog, scale_at m hm] using hf
        · rw [isHomog, isHomog, show k * (m * d) = m * (k * d) by ac_rfl, scale_at m hm]
  · intro A _ g h _ _ hir P hp hhom
    exact proj_change P hp hir hhom
  · intro a _
    exact ⟨proj_weight_axis a, fun p j hj => by simp⟩
  · intro a b ha _
    exact ⟨proj_weight_cover a b, chart_two_homog a b ha, chart_two_iso a b ha⟩
  · intro n hn
    refine ⟨chart_X_three n, chart_Z_three n hn, coord n, (coord n).map_add, ?_,
      coord_surj n hn, coord_kernel hn⟩
    intro c p
    exact coord_scalar n c p _
