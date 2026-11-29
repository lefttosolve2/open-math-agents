import OMAStatements.S_mo_480878

/-!
The zero-field Ising polynomial determines all matching counts modulo four
for finite simple cubic graphs. The proof uses the Nagle matching expansion
(J. F. Nagle, Phys. Rev. 152, 190, 1966) and its Watanabe--Fukumizu form
(arXiv:0908.3850, Theorem 8 and equation (29)).
-/

section
open Finset Polynomial
open OMA.S_mo_480878

namespace IsingLoop

theorem incident_sum {n : ℕ} (F : Finset (Sym2 (Fin n)))
    (hf : ∀ e ∈ F, ¬ e.IsDiag) :
    (∑ v, incidentCount F v) = 2 * F.card := by
  classical
  simp_rw [incidentCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have inner (e : Sym2 (Fin n)) (he : e ∈ F) :
      (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := by
    rw [← Finset.sum_filter]
    have heq : (univ.filter fun v => v ∈ e) = e.toFinset := by ext; simp
    rw [heq, ← Finset.card_eq_sum_ones, Sym2.card_toFinset_of_not_isDiag _ (hf _ he)]
  rw [Finset.sum_congr rfl inner]
  simp only [Finset.sum_const, nsmul_eq_mul, one_mul, Nat.mul_comm]

theorem incident_le {n : ℕ} {F E : Finset (Sym2 (Fin n))} (h : F ⊆ E)
    (v : Fin n) : incidentCount F v ≤ incidentCount E v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

noncomputable def coreMod {n : ℕ} (G : SimpleGraph (Fin n)) : (ZMod 4)[X] :=
  ∑ F ∈ (edges G).powerset, X ^ F.card * (1 - X) ^ ((edges G).card - F.card) *
    C (∏ v, (1 - (incidentCount F v : ZMod 4)))

noncomputable def evenSubsets {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact E.powerset.filter fun F => ∀ v, Even (incidentCount F v)

theorem coreMod_eq_even {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : ∀ v, incidentCount (edges G) v = 3) :
    coreMod G = ∑ F ∈ evenSubsets (edges G),
      (-X) ^ F.card * (1 - X) ^ ((edges G).card - F.card) := by
  classical
  unfold coreMod evenSubsets
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F hF
  have hsub := Finset.mem_powerset.mp hF
  have hdeg (v : Fin n) : incidentCount F v ≤ 3 := (incident_le hsub v).trans (hg v).le
  have hdiag : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    have heG := hsub he
    have hm : e ∈ G.edgeSet := by
      simpa [edges] using heG
    exact G.not_isDiag_of_mem_edgeSet hm
  have hcount := incident_sum F hdiag
  by_cases h1 : ∃ v, incidentCount F v = 1
  · obtain ⟨v, hv⟩ := h1
    have hp : ∏ u, (1 - (incidentCount F u : ZMod 4)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    have he : ¬ ∀ u, Even (incidentCount F u) := by
      intro hh
      have := hh v
      simp [hv] at this
    simp [hp, he]
  push Not at h1
  let two := univ.filter fun v => incidentCount F v = 2
  let three := univ.filter fun v => incidentCount F v = 3
  have hdegrees (v : Fin n) :
      incidentCount F v = (if v ∈ two then 2 else 0) + (if v ∈ three then 3 else 0) := by
    have hl := hdeg v
    have hn := h1 v
    simp only [two, three, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hs : 2 * two.card + 3 * three.card = 2 * F.card := by
    calc
      _ = ∑ v, ((if v ∈ two then 2 else 0) + (if v ∈ three then 3 else 0)) := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_mem, Nat.mul_comm]
      _ = ∑ v, incidentCount F v := Finset.sum_congr rfl (fun v _ => (hdegrees v).symm)
      _ = _ := hcount
  have hfactor (v : Fin n) :
      1 - (incidentCount F v : ZMod 4) =
        (if v ∈ two then -1 else 1) * (if v ∈ three then -2 else 1) := by
    rw [hdegrees]
    split_ifs <;> norm_num
    have ha : incidentCount F v = 2 := (Finset.mem_filter.mp ‹v ∈ two›).2
    have hb : incidentCount F v = 3 := (Finset.mem_filter.mp ‹v ∈ three›).2
    omega
  have hp : ∏ v, (1 - (incidentCount F v : ZMod 4)) =
      (-1 : ZMod 4)^two.card * (-2 : ZMod 4)^three.card := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_const]
    simp only [Finset.univ_inter]
  by_cases ht : three.card = 0
  · have he : ∀ v, Even (incidentCount F v) := by
      intro v
      have hv : v ∉ three := fun hv => (Finset.card_pos.mpr ⟨v, hv⟩).ne' ht
      rw [hdegrees, if_neg hv, add_zero]
      split_ifs <;> decide
    have htwo : two.card = F.card := by omega
    simp only [if_pos he, hp, ht, pow_zero, mul_one, htwo, map_pow, map_neg, map_one]
    rw [show (-(X : (ZMod 4)[X])) = X * -1 by simp, mul_pow]
    ac_rfl
  · have he : ¬ ∀ v, Even (incidentCount F v) := by
      intro hh
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ht)
      have hv' : incidentCount F v = 3 := (Finset.mem_filter.mp hv).2
      exact (by decide : ¬ Even 3) (hv' ▸ hh v)
    have hh : 2 ≤ three.card := by omega
    have hpow : (-2 : ZMod 4)^three.card = 0 := by
      have hz : (-2 : ZMod 4)^2 = 0 := by decide
      conv_lhs => rw [show three.card = 2 + (three.card - 2) by omega, pow_add, hz, zero_mul]
    simp [hp, hpow, he]
end IsingLoop
end

section
open Finset MvPolynomial
open scoped Polynomial

namespace IsingLoop

section Squarefree

variable {R : Type*} [CommRing R] {n : ℕ}

def Agree (p q : MvPolynomial (Fin n) R) : Prop :=
  ∀ d : Fin n →₀ ℕ, (∀ v, d v ≤ 1) → p.coeff d = q.coeff d

theorem agree_refl (p : MvPolynomial (Fin n) R) : Agree p p :=
  fun _ _ => rfl

theorem agree_add {p q r s : MvPolynomial (Fin n) R}
    (hp : Agree p q) (hr : Agree r s) : Agree (p + r) (q + s) := by
  intro d hd
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp d hd, hr d hd]

theorem agree_mul {p q r s : MvPolynomial (Fin n) R}
    (hp : Agree p q) (hr : Agree r s) : Agree (p * r) (q * s) := by
  intro d hd
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have hs (v : Fin n) : z.1 v + z.2 v = d v := by
    simpa only [Finsupp.add_apply] using congrArg (fun f : Fin n →₀ ℕ => f v)
      (HasAntidiagonal.mem_antidiagonal.mp hz)
  have hleft (v : Fin n) : z.1 v ≤ 1 := by have := hs v; have := hd v; omega
  have hright (v : Fin n) : z.2 v ≤ 1 := by have := hs v; have := hd v; omega
  rw [hp _ hleft, hr _ hright]

theorem agree_prod {ι : Type*} (s : Finset ι) {p q : ι → MvPolynomial (Fin n) R}
    (h : ∀ i ∈ s, Agree (p i) (q i)) : Agree (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agree_refl]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact agree_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem agree_square (u : Fin n) (p : MvPolynomial (Fin n) R) :
    Agree ((X u)^2 * p) 0 := by
  intro d hd
  have heq : (X u : MvPolynomial (Fin n) R)^2 = monomial (Finsupp.single u 2) 1 := by
    simp [MvPolynomial.monomial_eq]
  have hlt : ¬ Finsupp.single u 2 ≤ d := by
    intro h
    have hu : 2 ≤ d u := by simpa using h u
    exact (by have := hd u; omega : ¬ 2 ≤ d u) hu
  rw [heq, MvPolynomial.coeff_monomial_mul', if_neg hlt, MvPolynomial.coeff_zero]

theorem agree_edge (u v : Fin n) (t : R) :
    Agree (1 - C t + C t * ((1 - X u) * (1 - X v)))
      (((1 - C t * X u) * (1 - C t * X v)) *
        (1 + C (t * (1 - t)) * (X u * X v))) := by
  let a : MvPolynomial (Fin n) R := C t
  let b : MvPolynomial (Fin n) R := C (t * (1 - t))
  have hb : b = a * (1 - a) := by simp [a, b]
  have heq : (1 - a * X u) * (1 - a * X v) * (1 + b * (X u * X v)) =
      ((1 - a + a * ((1 - X u) * (1 - X v))) +
        (X u)^2 * (-(a*b) * X v + a^2*b*(X v)^2)) +
          (X v)^2 * (-(a*b) * X u) := by
    rw [hb]
    ring
  change Agree (1 - a + a * ((1 - X u) * (1 - X v))) _
  rw [heq]
  intro d hd
  simp only [MvPolynomial.coeff_add]
  rw [agree_square u _ d hd, agree_square v _ d hd]
  simp

noncomputable def oneVar (v : Fin n) (p : R[X]) : MvPolynomial (Fin n) R :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X v)

theorem oneVar_product_coeff (p : Fin n → R[X]) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (∏ v, oneVar v (p v)) = ∏ v, (p v).coeff (d v) := by
  induction n with
  | zero =>
    have hd : d = 0 := Subsingleton.elim _ _
    simp [hd]
  | succ n ih =>
    have hcm : ((MvPolynomial.finSuccEquiv R n).toRingHom).comp MvPolynomial.C =
        Polynomial.C.comp MvPolynomial.C := by
      ext r
      simp [MvPolynomial.finSuccEquiv_apply]
    have hg0 : (MvPolynomial.finSuccEquiv R n).toRingHom (X 0) = Polynomial.X :=
      MvPolynomial.finSuccEquiv_X_zero
    have hgs (v : Fin n) : (MvPolynomial.finSuccEquiv R n).toRingHom (X v.succ) =
        Polynomial.C (X v) := MvPolynomial.finSuccEquiv_X_succ
    have hz (f : R[X]) :
        MvPolynomial.finSuccEquiv R n (oneVar 0 f) = f.map MvPolynomial.C := by
      calc
        _ = f.eval₂ (Polynomial.C.comp MvPolynomial.C) (Polynomial.X) := by
          have he := Polynomial.hom_eval₂ f MvPolynomial.C
            (MvPolynomial.finSuccEquiv R n).toRingHom (X 0)
          rw [hcm, hg0] at he
          exact he
        _ = _ := by rw [← Polynomial.eval₂_map, Polynomial.eval₂_C_X]
    have hs (v : Fin n) (f : R[X]) :
        MvPolynomial.finSuccEquiv R n (oneVar v.succ f) = Polynomial.C (oneVar v f) := by
      have he := Polynomial.hom_eval₂ f MvPolynomial.C (MvPolynomial.finSuccEquiv R n).toRingHom (X v.succ)
      have hh := Polynomial.hom_eval₂ f MvPolynomial.C Polynomial.C (X v)
      rw [hcm, hgs] at he
      exact he.trans hh.symm
    conv_lhs => rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [Fin.prod_univ_succ, map_mul, map_prod, hz, hs]
    rw [← map_prod Polynomial.C, Polynomial.coeff_mul_C, Polynomial.coeff_map,
      MvPolynomial.coeff_C_mul]
    rw [ih]
    rfl

end Squarefree
end IsingLoop
end

section
open Finset
open scoped Polynomial
open OMA.S_mo_480878

namespace IsingLoop

section Loop

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def incidenceVector (F : Finset (Sym2 (Fin n))) : Fin n →₀ ℕ :=
  Finsupp.indicator univ fun v _ => incidentCount F v

noncomputable def fullVector (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.indicator univ fun _ _ => 1

@[simp] theorem incidenceVector_apply (F : Finset (Sym2 (Fin n))) (v : Fin n) :
    incidenceVector F v = incidentCount F v := by simp [incidenceVector, Finsupp.indicator_apply]

@[simp] theorem fullVector_apply (n : ℕ) (v : Fin n) :
    fullVector n v = 1 := by simp [fullVector, Finsupp.indicator_apply]

theorem incident_product {A : Type*} [CommMonoid A] (F : Finset (Sym2 (Fin n)))
    (f : Fin n → A) :
    (∏ e ∈ F, ∏ v ∈ e.toFinset, f v) = ∏ v, (f v) ^ (incidentCount F v) := by
  classical
  have hu : (∏ e ∈ F, ∏ v ∈ e.toFinset, f v) =
      ∏ e ∈ F, ∏ v, if v ∈ e.toFinset then f v else 1 :=
    Finset.prod_congr rfl fun e _ => by
      simpa only [Finset.univ_inter] using (Finset.prod_ite_mem Finset.univ e.toFinset f).symm
  rw [hu, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  have he (e : Sym2 (Fin n)) : (v ∈ e.toFinset) ↔ v ∈ e := by simp
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp only [incidentCount, Finset.prod_const]

noncomputable def vertexBase (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ v, (1 + MvPolynomial.X v)

noncomputable def edgeSpin (e : Sym2 (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ v ∈ e.toFinset, (1 - MvPolynomial.X v)

noncomputable def edgeChosen (e : Sym2 (Fin n)) (t : R) : MvPolynomial (Fin n) R :=
  ∏ v ∈ e.toFinset, (1 - MvPolynomial.C t * MvPolynomial.X v)

noncomputable def edgeMark (e : Sym2 (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ v ∈ e.toFinset, MvPolynomial.X v

theorem edge_factored (e : Sym2 (Fin n)) (he : ¬e.IsDiag) (t : R) :
    Agree ((1 - MvPolynomial.C t) + MvPolynomial.C t * edgeSpin e)
      (edgeChosen e t * (1 + MvPolynomial.C (t * (1 - t)) * edgeMark e)) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b := by rintro rfl; exact he (by simp)
    simpa [edgeSpin, edgeChosen, edgeMark, Sym2.toFinset_mk_eq, Finset.prod_pair hab] using
      agree_edge a b t

theorem local_poly_coeff_zero (a : R) (d : ℕ) :
    (((1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d : R[X]).coeff 0) = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem local_poly_coeff_one (a : R) (d : ℕ) :
    (((1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d : R[X]).coeff 1) =
      1 - d * a := by
  induction d with
  | zero => simp [Polynomial.coeff_one]
  | succ d ih =>
    let P : R[X] := (1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d
    have heq : (1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^(d+1) =
        P - (P * Polynomial.C a) * Polynomial.X := by
      dsimp [P]
      rw [pow_succ]
      ring
    have hx : ((P * Polynomial.C a) * Polynomial.X).coeff 1 =
        (P * Polynomial.C a).coeff 0 := by
      simpa only [Nat.zero_add] using Polynomial.coeff_mul_X (P * Polynomial.C a) 0
    rw [heq, Polynomial.coeff_sub, hx, Polynomial.coeff_mul_C]
    change (((1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d : R[X]).coeff 1) -
      (((1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d : R[X]).coeff 0) * a = _
    rw [ih, local_poly_coeff_zero]
    push_cast
    ring

theorem oneVar_local (v : Fin n) (a : R) (d : ℕ) :
    oneVar v ((1 + Polynomial.X) * (1 - Polynomial.C a * Polynomial.X)^d) =
      (1 + MvPolynomial.X v) * (1 - MvPolynomial.C a * MvPolynomial.X v)^d := by
  let h := Polynomial.eval₂RingHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
    (MvPolynomial.X v)
  change h _ = _
  rw [map_mul, map_add, map_one, map_pow, map_sub, map_one, map_mul]
  simp [h]

theorem spinCoeff (F : Finset (Sym2 (Fin n))) :
    MvPolynomial.coeff (fullVector n) (vertexBase n *
      (∏ e ∈ F, edgeSpin (R := R) e)) =
      ∏ v, (1 - (incidentCount F v : R)) := by
  classical
  unfold vertexBase edgeSpin
  rw [incident_product, ← Finset.prod_mul_distrib]
  have hl (v : Fin n) :
      ((1 + MvPolynomial.X v) * (1 - MvPolynomial.X v)^(incidentCount F v) : MvPolynomial (Fin n) R) =
        oneVar v ((1 + Polynomial.X) * (1 - Polynomial.C 1 * Polynomial.X)^(incidentCount F v)) := by
    simpa only [map_one, one_mul] using (oneVar_local v (1 : R) (incidentCount F v)).symm
  simp_rw [hl]
  rw [oneVar_product_coeff]
  simp_rw [fullVector_apply, local_poly_coeff_one, mul_one]

theorem core_by_edges (E : Finset (Sym2 (Fin n))) (t : R) :
    MvPolynomial.coeff (fullVector n) (vertexBase n *
      (∏ e ∈ E, ((1 - MvPolynomial.C t) + MvPolynomial.C t * edgeSpin e))) =
      ∑ F ∈ E.powerset, t^F.card * (1-t)^(E.card - F.card) *
        (∏ v, (1 - (incidentCount F v : R))) := by
  classical
  simp_rw [add_comm (1 - MvPolynomial.C t)]
  rw [Finset.prod_add, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro F hF
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hF)]
  simp only [← map_one MvPolynomial.C, ← map_sub, ← map_pow]
  rw [show vertexBase n * ((MvPolynomial.C (t^F.card) * (∏ e ∈ F, edgeSpin e)) *
      MvPolynomial.C ((1-t)^(E.card - F.card))) =
      MvPolynomial.C (t^F.card * (1-t)^(E.card - F.card)) *
        (vertexBase n * ∏ e ∈ F, edgeSpin e) by
      rw [map_mul]
      ac_rfl]
  rw [MvPolynomial.coeff_C_mul, spinCoeff]

theorem marked_product (F : Finset (Sym2 (Fin n))) (x : R) :
    (∏ e ∈ F, MvPolynomial.C x * edgeMark e) =
      MvPolynomial.monomial (incidenceVector F) (x ^ F.card) := by
  classical
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
  unfold edgeMark
  rw [incident_product, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [incidenceVector_apply]

theorem marked_coeff (F E : Finset (Sym2 (Fin n))) (t : R)
    (hn : ∀ v, incidentCount E v = 3)
    (hdiag : ∀ e ∈ F, ¬e.IsDiag) :
    MvPolynomial.coeff (fullVector n) (vertexBase n * (∏ e ∈ E, edgeChosen e t) *
      (∏ e ∈ F, MvPolynomial.C (t*(1-t)) * edgeMark e)) =
        if ∀ v, incidentCount F v ≤ 1 then
          (t*(1-t))^F.card * (1-3*t)^(n - 2*F.card) else 0 := by
  classical
  rw [marked_product, MvPolynomial.coeff_mul_monomial']
  have iff : incidenceVector F ≤ fullVector n ↔ ∀ v, incidentCount F v ≤ 1 := by
    change (∀ v, incidenceVector F v ≤ fullVector n v) ↔ _
    simp
  by_cases hm : ∀ v, incidentCount F v ≤ 1
  · rw [if_pos (iff.mpr hm), if_pos hm]
    unfold vertexBase edgeChosen
    rw [incident_product, ← Finset.prod_mul_distrib]
    simp_rw [hn, ← oneVar_local]
    rw [oneVar_product_coeff]
    have hc (v : Fin n) :
        (((1 + Polynomial.X) * (1 - Polynomial.C t * Polynomial.X)^3 : R[X]).coeff
          ((fullVector n - incidenceVector F) v)) =
          if incidentCount F v = 0 then 1-3*t else 1 := by
      have hv := hm v
      simp only [Finsupp.tsub_apply, fullVector_apply, incidenceVector_apply]
      rcases show incidentCount F v = 0 ∨ incidentCount F v = 1 by omega with h | h
      · rw [h]
        simp [local_poly_coeff_one]
      · rw [h]
        simpa only [Nat.sub_self, show ¬ (1 : ℕ) = 0 by decide, if_false] using local_poly_coeff_zero t 3
    simp_rw [hc, ← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun v : Fin n => incidentCount F v = 0).card = n - 2*F.card := by
      have hs := incident_sum F hdiag
      have hc : (∑ v : Fin n, incidentCount F v) =
          (Finset.univ.filter fun v : Fin n => incidentCount F v ≠ 0).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        have ht := hm v
        split_ifs <;> omega
      rw [hc] at hs
      have ht := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun v => incidentCount F v = 0)
      rw [Finset.card_univ, Fintype.card_fin] at ht
      have hnot : (univ.filter fun v : Fin n => ¬ incidentCount F v = 0).card =
          2 * F.card := hs
      rw [hnot] at ht
      exact Nat.eq_sub_of_add_eq ht
    rw [hcard, mul_comm]
  · rw [if_neg (iff.not.mpr hm), if_neg hm]

theorem matching_by_edges (E : Finset (Sym2 (Fin n))) (t : R)
    (hn : ∀ v, incidentCount E v = 3)
    (hdiag : ∀ e ∈ E, ¬e.IsDiag) :
    MvPolynomial.coeff (fullVector n) (vertexBase n *
      (∏ e ∈ E, ((1 - MvPolynomial.C t) + MvPolynomial.C t * edgeSpin e))) =
      ∑ F ∈ E.powerset, if ∀ v, incidentCount F v ≤ 1 then
        (t*(1-t))^F.card * (1-3*t)^(n - 2*F.card) else 0 := by
  classical
  have ha := agree_prod E (fun e he => edge_factored e (hdiag e he) t)
  have hb := agree_mul (agree_refl (vertexBase n)) ha (fullVector n) (by simp)
  rw [hb, Finset.prod_mul_distrib, ← mul_assoc, Finset.prod_one_add, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun F hF =>
    marked_coeff F E t hn (fun e he => hdiag e (Finset.mem_powerset.mp hF he))

end Loop
end IsingLoop
end

section
open Finset Polynomial
open scoped BigOperators Classical

namespace IsingHighTemperature
open OMA.S_mo_480878

private def spin (b : Bool) : ℤ := if b then -1 else 1

private def edgeSpin {n : ℕ} (σ : Fin n → Bool) (e : Sym2 (Fin n)) : ℤ :=
  ∏ v : Fin n, if v ∈ e then spin (σ v) else 1

private theorem prod_edgeSpin {n : ℕ} (σ : Fin n → Bool) (F : Finset (Sym2 (Fin n))) :
    ∏ e ∈ F, edgeSpin σ e = ∏ v : Fin n, spin (σ v) ^ incidentCount F v := by
  unfold edgeSpin incidentCount
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v hv
  rw [← Finset.prod_filter, Finset.prod_const]

private theorem spin_powers (k : ℕ) :
    (∑ b : Bool, spin b ^ k) = if Even k then 2 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : Even k
  · simp [spin, h, h.neg_one_pow]
  · have ho : Odd k := Nat.not_even_iff_odd.mp h
    simp [spin, h, ho.neg_one_pow]

theorem spin_sum {n : ℕ} (F : Finset (Sym2 (Fin n))) :
    (∑ σ : Fin n → Bool, ∏ e ∈ F, edgeSpin σ e) =
      if ∀ v, Even (incidentCount F v) then (2 : ℤ)^n else 0 := by
  classical
  simp_rw [prod_edgeSpin]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun v b => spin b ^ incidentCount F v)]
  simp_rw [spin_powers]
  by_cases h : ∀ v, Even (incidentCount F v)
  · simp [h]
  · obtain ⟨v,hv⟩ := not_forall.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [hv]

private theorem edgeSpin_mk {n : ℕ} (σ : Fin n → Bool) (a b : Fin n) (h : a ≠ b) :
    edgeSpin σ s(a,b) = spin (σ a) * spin (σ b) := by
  unfold edgeSpin
  have hf : (Finset.univ.filter fun v : Fin n => v ∈ s(a,b)) = {a,b} := by
    ext v
    simp [Sym2.mem_iff]
  rw [← Finset.prod_filter, hf, Finset.prod_insert (by simpa using h)]
  simp

private theorem edgeSpin_eq_ite {n : ℕ} (σ : Fin n → Bool) (e : Sym2 (Fin n)) (h : ¬e.IsDiag) :
    edgeSpin σ e = if crosses σ e then -1 else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using h
    rw [edgeSpin_mk σ a b hab]
    have hc : crosses σ s(a,b) ↔ σ a ≠ σ b := Iff.rfl
    cases ha : σ a <;> cases hb : σ b <;> simp [spin,hc,ha,hb]

/-- The integer polynomial counting even edge sets by their size. -/
noncomputable def evenPolynomial {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℤ[X] :=
  ∑ F ∈ E.powerset, if ∀ v, Even (incidentCount F v) then X ^ F.card else 0

private noncomputable def partitionPolynomial {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℤ[X] :=
  ∑ σ : Fin n → Bool, ∏ e ∈ E, (1 + X * C (edgeSpin σ e))

private theorem partition_is_even {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    partitionPolynomial E = C ((2 : ℤ)^n) * evenPolynomial E := by
  have expand (σ : Fin n → Bool) :
      ∏ e ∈ E, (1 + X * C (edgeSpin σ e)) =
        ∑ F ∈ E.powerset, X ^ F.card * C (∏ e ∈ F, edgeSpin σ e) := by
    calc
      _ = ∏ e ∈ E, (X * C (edgeSpin σ e) + 1) :=
        Finset.prod_congr rfl (fun e he => add_comm _ _)
      _ = _ := by
        rw [Finset.prod_add]
        simp [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  unfold partitionPolynomial
  simp_rw [expand]
  rw [Finset.sum_comm, evenPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  rw [← Finset.mul_sum, ← map_sum, spin_sum]
  split_ifs <;> simp [mul_comm]

private theorem product_by_cut {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hedge : ∀ e ∈ E, ¬e.IsDiag) (σ : Fin n → Bool) :
    ∏ e ∈ E, (1 + X * C (edgeSpin σ e)) =
      (1 - X) ^ (E.filter (crosses σ)).card *
        (1 + X) ^ (E.card - (E.filter (crosses σ)).card) := by
  rw [← E.prod_filter_mul_prod_filter_not (crosses σ)]
  have plus (e) (he : e ∈ E.filter (crosses σ)) :
      (1 + X * C (edgeSpin σ e)) = (1 - X : ℤ[X]) := by
    have ⟨he',hσ⟩ := Finset.mem_filter.mp he
    rw [edgeSpin_eq_ite σ e (hedge e he'), if_pos hσ]
    simp [sub_eq_add_neg]
  have minus (e) (he : e ∈ E.filter (fun a => ¬ crosses σ a)) :
      (1 + X * C (edgeSpin σ e)) = (1 + X : ℤ[X]) := by
    have ⟨he',hσ⟩ := Finset.mem_filter.mp he
    rw [edgeSpin_eq_ite σ e (hedge e he'), if_neg hσ]
    simp
  rw [Finset.prod_congr rfl plus, Finset.prod_congr rfl minus]
  rw [Finset.prod_const, Finset.prod_const]
  congr 2
  have := E.card_filter_add_card_filter_not (crosses σ)
  omega

private theorem partition_by_cut {n : ℕ} (G : SimpleGraph (Fin n)) :
    partitionPolynomial (edges G) =
      ∑ k ∈ range ((edges G).card + 1),
        C (cutCount G k : ℤ) * ((1-X)^k * (1+X)^((edges G).card-k)) := by
  unfold partitionPolynomial
  have hdiag : ∀ e ∈ edges G, ¬e.IsDiag := by
    intro e he
    exact G.not_isDiag_of_mem_edgeFinset he
  simp_rw [product_by_cut (edges G) hdiag]
  let key (σ : Fin n → Bool) := ((edges G).filter (crosses σ)).card
  let value (k : ℕ) : ℤ[X] := (1-X)^k * (1+X)^((edges G).card-k)
  change (∑ σ : Fin n → Bool, value (key σ)) = _
  have hm : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)), key σ ∈ range ((edges G).card + 1) :=
    fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun σ => value (key σ))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_congr rfl (fun σ hσ => congrArg value (Finset.mem_filter.mp hσ).2)]
  simp [cutCount, key, value, Finset.sum_const, nsmul_eq_mul]

theorem evenPolynomial_eq {n : ℕ} (G H : SimpleGraph (Fin n))
    (hsize : (edges G).card = (edges H).card)
    (hcut : ∀ k, cutCount G k = cutCount H k) :
    evenPolynomial (edges G) = evenPolynomial (edges H) := by
  have h : partitionPolynomial (edges G) = partitionPolynomial (edges H) := by
    rw [partition_by_cut, partition_by_cut, hsize]
    simp_rw [hcut]
  rw [partition_is_even, partition_is_even] at h
  exact mul_left_cancel₀ (by simp : C ((2 : ℤ) ^ n) ≠ 0) h

private noncomputable def evenSets {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    Finset (Finset (Sym2 (Fin n))) :=
  E.powerset.filter (fun F => ∀ v, Even (incidentCount F v))

private theorem evenPoly_coeff {n : ℕ} (E : Finset (Sym2 (Fin n))) (k : ℕ) :
    (evenPolynomial E).coeff k =
      ((evenSets E).filter fun F => F.card = k).card := by
  unfold evenPolynomial evenSets
  rw [← Finset.sum_filter, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have hx (F : Finset (Sym2 (Fin n))) :
      (if k = F.card then (1 : ℤ) else 0) = if F.card = k then 1 else 0 := by
    by_cases h : F.card = k
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [hx]
  rw [← Finset.sum_filter]
  simp

private theorem evenWeighted_group {n : ℕ} {R : Type*} [CommRing R]
    (E : Finset (Sym2 (Fin n))) (weight : ℕ → R) :
    (∑ F ∈ E.powerset, if ∀ v, Even (incidentCount F v) then weight F.card else 0) =
      ∑ k ∈ range (E.card+1), ((evenSets E).filter fun F => F.card = k).card * weight k := by
  rw [← Finset.sum_filter]
  change (∑ F ∈ evenSets E, weight F.card) = _
  have hm : ∀ F ∈ evenSets E, F.card ∈ range (E.card+1) := by
    intro F hF
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hF).1)))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun F => weight F.card)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_congr rfl (fun F hF => congrArg weight (Finset.mem_filter.mp hF).2)]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem evenWeighted_eq {n : ℕ} {R : Type*} [CommRing R] (G H : SimpleGraph (Fin n))
    (hsize : (edges G).card = (edges H).card)
    (hcut : ∀ k, cutCount G k = cutCount H k) (weight : ℕ → R) :
    (∑ F ∈ (edges G).powerset, if ∀ v, Even (incidentCount F v) then weight F.card else 0) =
      ∑ F ∈ (edges H).powerset, if ∀ v, Even (incidentCount F v) then weight F.card else 0 := by
  have hp := evenPolynomial_eq G H hsize hcut
  have hc (k : ℕ) :
      ((evenSets (edges G)).filter fun F => F.card = k).card =
        ((evenSets (edges H)).filter fun F => F.card = k).card := by
    have ht := congrArg (fun p : ℤ[X] => p.coeff k) hp
    rw [evenPoly_coeff,evenPoly_coeff] at ht
    exact_mod_cast ht
  rw [evenWeighted_group,evenWeighted_group,hsize]
  simp_rw [hc]

end IsingHighTemperature
end

section
open Finset Polynomial

namespace IsingTriangular

theorem invert {R : Type*} [CommRing R] (n : ℕ) (basis : ℕ → R[X])
    (below : ∀ s d, d < s → (basis s).coeff d = 0)
    (diagonal : ∀ k, (basis k).coeff k = 1)
    (a b : ℕ → R)
    (h : (∑ k ∈ range (n + 1), C (a k) * basis k) =
      ∑ k ∈ range (n + 1), C (b k) * basis k) :
    ∀ d ≤ n, a d = b d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hcoeff := congrArg (fun p : R[X] => p.coeff d) h
    simp only [finsetSum_coeff, coeff_C_mul] at hcoeff
    have cutoff (c : ℕ → R) :
        (∑ k ∈ range (d + 1), c k * (basis k).coeff d) =
          ∑ k ∈ range (n + 1), c k * (basis k).coeff d := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      rw [mem_range] at hk
      rw [below k d (by omega), mul_zero]
    rw [← cutoff a, ← cutoff b, sum_range_succ, sum_range_succ,
      diagonal d, mul_one, mul_one] at hcoeff
    have hlower :
        (∑ k ∈ range d, a k * (basis k).coeff d) =
          ∑ k ∈ range d, b k * (basis k).coeff d := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega)]
    rw [hlower] at hcoeff
    exact add_left_cancel hcoeff

noncomputable def matchingBasis (n k : ℕ) : (ZMod 4)[X] :=
  X ^ k * ((1 - X) ^ k * (1 - 3 * X) ^ (n - 2 * k))

theorem matchingBasis_below (n k d : ℕ) (h : d < k) :
    (matchingBasis n k).coeff d = 0 := by
  rw [matchingBasis, coeff_X_pow_mul', if_neg (not_le.mpr h)]

theorem matchingBasis_diagonal (n k : ℕ) :
    (matchingBasis n k).coeff k = 1 := by
  rw [matchingBasis, coeff_X_pow_mul', if_pos (le_refl k), Nat.sub_self,
    coeff_zero_eq_eval_zero]
  simp

theorem invertMatchingUpTo (n N : ℕ) (a b : ℕ → ZMod 4)
    (h : (∑ k ∈ range (N + 1), C (a k) * X ^ k * (1 - X) ^ k *
          (1 - 3 * X) ^ (n - 2 * k)) =
        ∑ k ∈ range (N + 1), C (b k) * X ^ k * (1 - X) ^ k *
          (1 - 3 * X) ^ (n - 2 * k)) :
    ∀ d ≤ N, a d = b d := by
  apply invert N (matchingBasis n) (matchingBasis_below n) (matchingBasis_diagonal n) a b
  simpa only [matchingBasis, mul_assoc] using h

theorem invertMatching (n : ℕ) (a b : ℕ → ZMod 4)
    (h : (∑ k ∈ range (n + 1), C (a k) * X ^ k * (1 - X) ^ k *
          (1 - 3 * X) ^ (n - 2 * k)) =
        ∑ k ∈ range (n + 1), C (b k) * X ^ k * (1 - X) ^ k *
          (1 - 3 * X) ^ (n - 2 * k)) :
    ∀ d ≤ n, a d = b d :=
  invertMatchingUpTo n n a b h

end IsingTriangular
end

section
open Finset Polynomial
open OMA.S_mo_480878

namespace IsingLoop

theorem edge_nondiagonal {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ e ∈ edges G, ¬ e.IsDiag := by
  classical
  intro e he
  have he' : e ∈ G.edgeSet := by simpa [edges] using he
  exact G.not_isDiag_of_mem_edgeSet he'

theorem core_eq_matches {n : ℕ} (G : SimpleGraph (Fin n))
    (hg : ∀ v, incidentCount (edges G) v = 3) :
    coreMod G = ∑ k ∈ range ((edges G).card + 1),
      C (matchingCount G k : ZMod 4) * X ^ k * (1 - X)^k * (1 - 3 * X)^(n - 2*k) := by
  classical
  let R := (ZMod 4)[X]
  let t : R := X
  let E := edges G
  calc
    coreMod G = ∑ F ∈ E.powerset, t^F.card * (1-t)^(E.card-F.card) *
        ∏ v, (1 - (incidentCount F v : R)) := by
      simp only [coreMod, t, E, map_prod, map_sub, map_one, Polynomial.C_eq_natCast]
    _ = MvPolynomial.coeff (fullVector n) (vertexBase n *
        (∏ e ∈ E, ((1 - MvPolynomial.C t) + MvPolynomial.C t * edgeSpin e))) :=
      (core_by_edges E t).symm
    _ = ∑ F ∈ E.powerset, if ∀ v, incidentCount F v ≤ 1 then
        (t*(1-t))^F.card * (1-3*t)^(n - 2*F.card) else 0 :=
      matching_by_edges E t hg (edge_nondiagonal G)
    _ = _ := by
      let S := E.powerset.filter fun F => ∀ v, incidentCount F v ≤ 1
      let w (k : ℕ) : R := (t*(1-t))^k * (1-3*t)^(n - 2*k)
      change (∑ F ∈ E.powerset, if ∀ v, incidentCount F v ≤ 1 then w F.card else 0) = _
      rw [← Finset.sum_filter]
      change (∑ F ∈ S, w F.card) = _
      have hr : ∀ F ∈ S, F.card ∈ range (E.card + 1) := by
        intro F hF
        exact mem_range.mpr (by
          have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
          omega)
      rw [← Finset.sum_fiberwise_of_maps_to hr (fun F => w F.card)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_congr rfl (fun F hF => congrArg w (Finset.mem_filter.mp hF).2)]
      have hc : (S.filter fun F => F.card = k).card = matchingCount G k := by
        congr 1
        ext F
        simp only [S, E, Finset.mem_filter]
        tauto
      simp only [Finset.sum_const, hc, nsmul_eq_mul, w, t, mul_pow, Polynomial.C_eq_natCast]
      ac_rfl

theorem match_zero_beyond {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : (edges G).card < k) :
    matchingCount G k = 0 := by
  classical
  unfold matchingCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hf
  have := Finset.card_le_card (Finset.mem_powerset.mp hF)
  omega

end IsingLoop

theorem OMA.solution : type_of% @OMA.S_mo_480878.main := by
  classical
  intro n G H hG hH hc k
  have hcard : (edges G).card = (edges H).card := by
    have hg := IsingLoop.incident_sum (edges G) (IsingLoop.edge_nondiagonal G)
    have hh := IsingLoop.incident_sum (edges H) (IsingLoop.edge_nondiagonal H)
    simp [hG] at hg
    simp [hH] at hh
    omega
  have hcore : IsingLoop.coreMod G = IsingLoop.coreMod H := by
    rw [IsingLoop.coreMod_eq_even G hG, IsingLoop.coreMod_eq_even H hH,
      ← hcard, IsingLoop.evenSubsets, IsingLoop.evenSubsets, Finset.sum_filter, Finset.sum_filter]
    exact IsingHighTemperature.evenWeighted_eq G H hcard hc
      (fun j => (-X : (ZMod 4)[X])^j * (1-X)^((edges G).card-j))
  rw [IsingLoop.core_eq_matches G hG, IsingLoop.core_eq_matches H hH, ← hcard] at hcore
  by_cases hk : k ≤ (edges G).card
  · rw [← ZMod.natCast_eq_natCast_iff']
    exact IsingTriangular.invertMatchingUpTo n _ _ _ hcore k hk
  · rw [IsingLoop.match_zero_beyond G (by omega), IsingLoop.match_zero_beyond H (by omega)]
end
