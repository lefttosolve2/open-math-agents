import OMAStatements.S_mo_131869
import Mathlib

-- Problem: mo-131869
-- Upstream: https://mathoverflow.net/questions/131869
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_131869
open OMA.S_mo_131869
open MvPolynomial

theorem map_monomial (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (u : Fin m →₀ ℕ) (a : k) :
    toricPresentationHom k H (monomial u a) = AddMonoidAlgebra.single (hilbertMap H u) a := by
  rw [toricPresentationHom, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

theorem ker_eq (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) :
    RingHom.ker (toricPresentationHom k H) = toricIdeal k H := by
  classical
  let I := toricIdeal k H
  let q := Ideal.Quotient.mk I
  let f := toricPresentationHom k H
  let r : dualConeSubmonoid P → Fin m →₀ ℕ := Function.invFun (hilbertMap H)
  have hr (u : Fin m →₀ ℕ) : hilbertMap H (r (hilbertMap H u)) = hilbertMap H u :=
    Function.invFun_eq ⟨u, rfl⟩
  have hq (u v : Fin m →₀ ℕ) (h : hilbertMap H u = hilbertMap H v) :
      q (monomial u (1 : k)) = q (monomial v 1) := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨u, v, h, rfl⟩
  let g : (dualConeSubmonoid P →₀ k) →+ (MvPolynomial (Fin m) k ⧸ I) :=
    Finsupp.liftAddHom (fun s => q.toAddMonoidHom.comp (monomial (r s)).toAddMonoidHom)
  have hg (p : MvPolynomial (Fin m) k) : g (f p).coeff = q p := by
    induction p using MvPolynomial.induction_on' with
    | monomial u a =>
      change g (toricPresentationHom k H (monomial u a)).coeff = _
      rw [map_monomial, AddMonoidAlgebra.coeff_single]
      dsimp only [g]
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_single_index (by simp)]
      change q (monomial (r (hilbertMap H u)) a) = q (monomial u a)
      rw [← mul_one a, ← C_mul_monomial, ← C_mul_monomial, map_mul, map_mul,
        hq _ _ (hr u)]
    | add p t hp ht =>
      rw [map_add, AddMonoidAlgebra.coeff_add, map_add, hp, ht, map_add]
  apply le_antisymm
  · intro p hp
    have hz : f p = 0 := hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hg, hz, AddMonoidAlgebra.coeff_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro p ⟨u, v, h, rfl⟩
    change toricPresentationHom k H (monomial u 1 - monomial v 1) = 0
    rw [map_sub, map_monomial, map_monomial, h, sub_self]

theorem map_surj (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (h : IsGeneratingSet H) :
    Function.Surjective (toricPresentationHom k H) := by
  intro p
  obtain ⟨a, ha⟩ := Finsupp.mapDomain_surjective (M := k) h p.coeff
  refine ⟨AddMonoidAlgebra.ofCoeff a, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  simpa [toricPresentationHom, AddMonoidAlgebra.mapDomainRingHom_apply] using ha

theorem gen_presentation (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (h : IsGeneratingSet H) :
    Nonempty (MvPolynomial (Fin m) k ⧸ toricIdeal k H ≃+*
      AddMonoidAlgebra k (dualConeSubmonoid P)) := by
  rw [← ker_eq]
  exact ⟨RingHom.quotientKerEquivOfSurjective (map_surj k H h)⟩

theorem map_X (k : Type) [CommRing k] {d m : ℕ} {P : LatticePolytope d}
    (H : Fin m → dualConeSubmonoid P) (i : Fin m) :
    toricPresentationHom k H (X i) = AddMonoidAlgebra.single (H i) 1 := by
  rw [X, map_monomial]
  congr 1
  simp [hilbertMap, Finsupp.single_apply]


theorem cone_ineq (s : dualConeSubmonoid conifoldPolytope) :
    0 ≤ s.val 2 ∧ 0 ≤ s.val 0 + s.val 2 ∧ 0 ≤ s.val 1 + s.val 2 ∧
      0 ≤ s.val 0 + s.val 1 + s.val 2 := by
  have h := s.property
  change ∀ v ∈ conifoldPolytope.verts, 0 ≤ dotProd s.val v at h
  simpa [conifoldPolytope, dotProd, Fin.sum_univ_succ, vec3, add_assoc] using h

theorem hilbert_coords (u : Fin 4 →₀ ℕ) :
    (hilbertMap conifoldHilbert u).val 0 = (u 0 : ℤ) - u 2 ∧
    (hilbertMap conifoldHilbert u).val 1 = (u 1 : ℤ) - u 3 ∧
    (hilbertMap conifoldHilbert u).val 2 = (u 2 : ℤ) + u 3 := by
  constructor
  · simp [hilbertMap, Fin.sum_univ_succ, conifoldHilbert, vec3, nsmul_eq_mul, sub_eq_add_neg]
  constructor
  · simp [hilbertMap, Fin.sum_univ_succ, conifoldHilbert, vec3, nsmul_eq_mul, sub_eq_add_neg]
  · simp [hilbertMap, Fin.sum_univ_succ, conifoldHilbert, vec3, nsmul_eq_mul]

theorem conifold_gen : IsGeneratingSet conifoldHilbert := by
  intro s
  obtain ⟨hc, hx, hy, hxy⟩ := cone_ineq s
  let a : ℤ := max 0 (-s.val 0)
  let b : ℤ := s.val 2 - a
  have ha : 0 ≤ a := le_max_left _ _
  have hax : 0 ≤ s.val 0 + a := by dsimp [a]; omega
  have hb : 0 ≤ b := by dsimp [a, b]; omega
  have hby : 0 ≤ s.val 1 + b := by dsimp [a, b]; omega
  let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm
    ![(s.val 0 + a).toNat, (s.val 1 + b).toNat, a.toNat, b.toNat]
  have hu0 : (u 0 : ℤ) = s.val 0 + a := by
    simpa [u] using Int.toNat_of_nonneg hax
  have hu1 : (u 1 : ℤ) = s.val 1 + b := by
    simpa [u] using Int.toNat_of_nonneg hby
  have hu2 : (u 2 : ℤ) = a := by
    simpa [u] using Int.toNat_of_nonneg ha
  have hu3 : (u 3 : ℤ) = b := by
    simpa [u] using Int.toNat_of_nonneg hb
  refine ⟨u, Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨h0, h1, h2⟩ := hilbert_coords u
  rw [hu0, hu2] at h0
  rw [hu1, hu3] at h1
  rw [hu2, hu3] at h2
  fin_cases i
  · change (hilbertMap conifoldHilbert u).val 0 = s.val 0
    omega
  · change (hilbertMap conifoldHilbert u).val 1 = s.val 1
    omega
  · change (hilbertMap conifoldHilbert u).val 2 = s.val 2
    dsimp [b] at h2
    omega

def weight (s : dualConeSubmonoid conifoldPolytope) : ℤ :=
  s.val 0 + s.val 1 + 2 * s.val 2

theorem weight_nonneg (s : dualConeSubmonoid conifoldPolytope) : 0 ≤ weight s := by
  obtain ⟨_, hx, hy, _⟩ := cone_ineq s
  dsimp [weight]
  omega

theorem eq_zero_of_weight_zero (s : dualConeSubmonoid conifoldPolytope)
    (h : weight s = 0) : s = 0 := by
  obtain ⟨hc, hx, hy, hxy⟩ := cone_ineq s
  dsimp [weight] at h
  apply Subtype.ext
  funext i
  fin_cases i
  · change s.val 0 = 0
    omega
  · change s.val 1 = 0
    omega
  · change s.val 2 = 0
    omega

theorem weight_hilbert (i : Fin 4) : weight (conifoldHilbert i) = 1 := by
  fin_cases i <;> decide

theorem weight_add (a b : dualConeSubmonoid conifoldPolytope) :
    weight (a + b) = weight a + weight b := by
  change (a.val 0 + b.val 0) + (a.val 1 + b.val 1) + 2 * (a.val 2 + b.val 2) = _
  unfold weight
  ring

theorem conifold_irred (i : Fin 4) : IsIrreducible (conifoldHilbert i) := by
  have hh := weight_hilbert i
  constructor
  · intro h
    rw [h] at hh
    change (0 : ℤ) = 1 at hh
    omega
  · intro a b hab
    have hw := congrArg weight hab
    rw [weight_add, hh] at hw
    have ha := weight_nonneg a
    have hb := weight_nonneg b
    have hz : weight a = 0 ∨ weight b = 0 := by omega
    exact hz.imp (eq_zero_of_weight_zero a) (eq_zero_of_weight_zero b)

noncomputable def conifoldRel (k : Type) [CommRing k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {X 0 * X 2 - X 1 * X 3}

noncomputable def expA : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
noncomputable def expB : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1

theorem rel_monomial (k : Type) [CommRing k] :
    monomial expA (1 : k) = X 0 * X 2 ∧ monomial expB (1 : k) = X 1 * X 3 := by
  constructor <;> simp [X, expA, expB, monomial_mul]

theorem binomial_ordered (k : Type) [CommRing k] (u v : Fin 4 →₀ ℕ)
    (h : hilbertMap conifoldHilbert u = hilbertMap conifoldHilbert v)
    (hle : v 2 ≤ u 2) :
    Ideal.Quotient.mk (conifoldRel k) (monomial u 1) =
      Ideal.Quotient.mk (conifoldRel k) (monomial v 1) := by
  obtain ⟨hu0, hu1, hu2⟩ := hilbert_coords u
  obtain ⟨hv0, hv1, hv2⟩ := hilbert_coords v
  rw [h] at hu0 hu1 hu2
  let n := u 2 - v 2
  have hn0 : u 0 = v 0 + n := by dsimp [n]; omega
  have hn1 : v 1 = u 1 + n := by dsimp [n]; omega
  have hn2 : u 2 = v 2 + n := by dsimp [n]; omega
  have hn3 : v 3 = u 3 + n := by dsimp [n]; omega
  let w : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![v 0, u 1, v 2, u 3]
  have hw0 : w 0 = v 0 := by simp [w]
  have hw1 : w 1 = u 1 := by simp [w]
  have hw2 : w 2 = v 2 := by simp [w]
  have hw3 : w 3 = u 3 := by simp [w]
  have hwu : u = w + n • expA := by
    ext i
    fin_cases i
    · change u 0 = (w + n • expA) 0
      simpa [expA, Finsupp.add_apply, Finsupp.single_apply, hw0] using hn0
    · change u 1 = (w + n • expA) 1
      simp [expA, Finsupp.add_apply, hw1]
    · change u 2 = (w + n • expA) 2
      simpa [expA, Finsupp.add_apply, Finsupp.single_apply, hw2] using hn2
    · change u 3 = (w + n • expA) 3
      simp [expA, Finsupp.add_apply, hw3]
  have hwv : v = w + n • expB := by
    ext i
    fin_cases i
    · change v 0 = (w + n • expB) 0
      simp [expB, Finsupp.add_apply, hw0]
    · change v 1 = (w + n • expB) 1
      simpa [expB, Finsupp.add_apply, Finsupp.single_apply, hw1] using hn1
    · change v 2 = (w + n • expB) 2
      simp [expB, Finsupp.add_apply, hw2]
    · change v 3 = (w + n • expB) 3
      simpa [expB, Finsupp.add_apply, Finsupp.single_apply, hw3] using hn3
  have hq : Ideal.Quotient.mk (conifoldRel k) (monomial expA 1) =
      Ideal.Quotient.mk (conifoldRel k) (monomial expB 1) := by
    apply Ideal.Quotient.eq.mpr
    rw [(rel_monomial k).1, (rel_monomial k).2]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hm (e : Fin 4 →₀ ℕ) :
      (monomial (w + n • e) (1 : k)) = monomial w 1 * (monomial e 1)^n := by
    rw [monomial_pow, monomial_mul, one_pow, mul_one]
  rw [hwu, hwv, hm, hm, map_mul, map_mul, map_pow, map_pow, hq]


theorem exp_eq : hilbertMap conifoldHilbert expA = hilbertMap conifoldHilbert expB := by
  obtain ⟨ha0, ha1, ha2⟩ := hilbert_coords expA
  obtain ⟨hb0, hb1, hb2⟩ := hilbert_coords expB
  simp [expA, Finsupp.add_apply] at ha0 ha1 ha2
  simp [expB, Finsupp.add_apply] at hb0 hb1 hb2
  apply Subtype.ext
  funext i
  fin_cases i
  · change (hilbertMap conifoldHilbert expA).val 0 = (hilbertMap conifoldHilbert expB).val 0
    simpa [expA, expB] using ha0.trans hb0.symm
  · change (hilbertMap conifoldHilbert expA).val 1 = (hilbertMap conifoldHilbert expB).val 1
    simpa [expA, expB] using ha1.trans hb1.symm
  · change (hilbertMap conifoldHilbert expA).val 2 = (hilbertMap conifoldHilbert expB).val 2
    simpa [expA, expB] using ha2.trans hb2.symm

theorem conifold_ideal (k : Type) [CommRing k] :
    toricIdeal k conifoldHilbert = conifoldRel k := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨u, v, h, rfl⟩
    apply Ideal.Quotient.eq.mp
    rcases le_total (v 2) (u 2) with hle | hle
    · exact binomial_ordered k u v h hle
    · exact (binomial_ordered k v u h.symm hle).symm
  · apply Ideal.span_le.mpr
    intro p hp
    have he : p = X 0 * X 2 - X 1 * X 3 := hp
    rw [he, ← (rel_monomial k).1, ← (rel_monomial k).2]
    exact Ideal.subset_span ⟨expA, expB, exp_eq, rfl⟩

end OMA.Aux_mo_131869

open OMA.S_mo_131869 OMA.Aux_mo_131869 in
theorem OMA.solution : type_of% @OMA.S_mo_131869.main := by
  constructor
  · intro k inst d m P H
    exact ⟨map_X k H, ker_eq k H, fun h => ⟨map_surj k H h, gen_presentation k H h⟩⟩
  · refine ⟨⟨conifold_gen, conifold_irred⟩, ?_⟩
    intro k inst
    refine ⟨conifold_ideal k, ?_⟩
    change Nonempty (MvPolynomial (Fin 4) k ⧸ conifoldRel k ≃+*
      AddMonoidAlgebra k (dualConeSubmonoid conifoldPolytope))
    rw [← conifold_ideal]
    exact gen_presentation k conifoldHilbert conifold_gen
