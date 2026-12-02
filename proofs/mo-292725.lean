import OMAStatements.S_mo_292725
import Mathlib

theorem OMA.S211.irr_mirror {D : Type*} [CommRing D] [IsDomain D] {p : Polynomial D}
    (hp : Irreducible p) : Irreducible p.mirror := by
  have unit_of : ∀ q : Polynomial D, IsUnit q.mirror → IsUnit q := by
    intro q hq
    obtain ⟨r, hr, hrq⟩ := Polynomial.isUnit_iff.1 hq
    have : q = Polynomial.C r := by
      rw [← Polynomial.mirror_mirror q, ← hrq, Polynomial.mirror_C]
    rw [this]
    exact Polynomial.isUnit_C.2 hr
  refine ⟨fun h => hp.not_isUnit (unit_of p h), ?_⟩
  intro g h hgh
  have : p = g.mirror * h.mirror := by
    rw [← Polynomial.mirror_mul_of_domain, ← hgh, Polynomial.mirror_mirror]
  rcases hp.isUnit_or_isUnit this with h1 | h1
  · exact Or.inl (unit_of g h1)
  · exact Or.inr (unit_of h h1)

theorem OMA.S211.mirror_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Injective φ) (p : Polynomial A) (h0 : p.coeff 0 ≠ 0) :
    (p.map φ).mirror = p.mirror.map φ := by
  have h0' : (p.map φ).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => h0 (hφ (by rw [h, map_zero]))
  have t1 : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h0)
  have t2 : (p.map φ).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h0')
  ext n
  rw [Polynomial.coeff_mirror, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_mirror, t1, t2, Polynomial.natDegree_map_eq_of_injective hφ]

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set g := Polynomial.taylor a f with hgdef
  have hg : Irreducible g := by
    have := (MulEquiv.irreducible_iff (Polynomial.taylorEquiv a) (x := f)).2 hf
    rw [hgdef]
    exact this
  have hg0 : g.coeff 0 = f.eval a := by rw [hgdef]; exact Polynomial.taylor_coeff_zero a f
  rw [← hg0] at hu
  have hne : g.coeff 0 ≠ 0 := hu.ne_zero
  set m := g.mirror with hmdef
  have hm : Irreducible m := OMA.S211.irr_mirror hg
  have hlc : m.leadingCoeff = g.coeff 0 := by
    rw [hmdef, Polynomial.mirror_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero hne]
  set c : R := ((hu.unit⁻¹ : Rˣ) : R) with hc
  have hcu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.2 (Units.isUnit _)
  have hmon : (m * Polynomial.C c).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul_C_of_isUnit (Units.isUnit _), hlc]
    exact hu.mul_val_inv
  have hirr : Irreducible (m * Polynomial.C c) := (irreducible_mul_isUnit hcu).2 hm
  have hK := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hirr
  rw [Polynomial.map_mul] at hK
  have hcu' : IsUnit ((Polynomial.C c).map (algebraMap R K)) := by
    rw [Polynomial.map_C]
    exact Polynomial.isUnit_C.2 ((Units.isUnit _).map _)
  have hmK : Irreducible (m.map (algebraMap R K)) := (irreducible_mul_isUnit hcu').1 hK
  rw [hmdef, ← OMA.S211.mirror_map _ hinj g hne] at hmK
  have hgK : Irreducible (g.map (algebraMap R K)) := by
    have := OMA.S211.irr_mirror hmK
    rwa [Polynomial.mirror_mirror] at this
  rw [hgdef, Polynomial.map_taylor] at hgK
  have := (MulEquiv.irreducible_iff
    (Polynomial.taylorEquiv (-(algebraMap R K a)))
      (x := Polynomial.taylor (algebraMap R K a) (f.map (algebraMap R K)))).2 hgK
  have e : Polynomial.taylorEquiv (-(algebraMap R K a))
      (Polynomial.taylor (algebraMap R K a) (f.map (algebraMap R K))) =
      Polynomial.taylor (-(algebraMap R K a))
      (Polynomial.taylor (algebraMap R K a) (f.map (algebraMap R K))) := rfl
  rwa [e, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero] at this
