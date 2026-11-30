import OMAStatements.S_mo_292725

open Polynomial

private theorem revDegree {R : Type*} [Semiring R] (p : R[X]) (h : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  rw [reverse_natDegree, (natTrailingDegree_eq_zero.mpr (Or.inr h)), Nat.sub_zero]

private theorem revRev {R : Type*} [Semiring R] (p : R[X]) (h : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  conv_lhs => rw [reverse, revDegree p h, reverse]
  exact reflect_reflect

private theorem unitRev {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} :
    IsUnit p → IsUnit p.reverse := by
  intro h
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp h
  have he : reverse (C r) = C r := by
    ext j
    simp [coeff_C]
  rwa [he, isUnit_C]

private theorem irredRev {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (h : p.coeff 0 ≠ 0) (hi : Irreducible p) : Irreducible p.reverse := by
  refine ⟨fun hu => hi.not_isUnit (revRev p h ▸ unitRev hu), ?_⟩
  intro q r hp
  have hq : q.coeff 0 ≠ 0 := by
    have hz : p.reverse.coeff 0 ≠ 0 := by simp [hi.ne_zero]
    rw [hp, coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero] at hz
    exact left_ne_zero_of_mul hz
  have hr : r.coeff 0 ≠ 0 := by
    have hz : p.reverse.coeff 0 ≠ 0 := by simp [hi.ne_zero]
    rw [hp, coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero] at hz
    exact right_ne_zero_of_mul hz
  have hpr : p = q.reverse * r.reverse := by
    rw [← revRev p h, hp, reverse_mul_of_domain]
  exact (hi.isUnit_or_isUnit hpr).imp
    (fun hu => revRev q hq ▸ unitRev hu) (fun hu => revRev r hr ▸ unitRev hu)

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf ha
  let m := algebraMap R K
  let F := algEquivAevalXAddC a f
  have htrans : ∀ (b : R) (p : R[X]),
      (algEquivAevalXAddC b p).map m = algEquivAevalXAddC (m b) (p.map m) := by
    intro b p
    simp [algEquivAevalXAddC_apply, ← comp_eq_aeval, map_comp]
  have hF : Irreducible F := hf.map (algEquivAevalXAddC a).toMulEquiv
  have hF0 : IsUnit (F.coeff 0) := by
    simpa [F, algEquivAevalXAddC_apply, ← comp_eq_aeval, coeff_zero_eq_eval_zero, eval_comp] using ha
  have hR := irredRev F hF0.ne_zero hF
  let u := hF0.unit
  have hu : F.reverse.leadingCoeff = ↑u := by
    rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hF0.ne_zero)]
    exact hF0.unit_spec.symm
  let Q := F.reverse * C (↑u⁻¹ : R)
  have hQ : Q.Monic := by
    change (F.reverse * C (↑u⁻¹ : R)).leadingCoeff = 1
    simp [leadingCoeff_mul, hu]
  have hQu : IsUnit (C (↑u⁻¹ : R)) := (u⁻¹).isUnit.map C
  have hQi : Irreducible Q := (irreducible_mul_isUnit hQu).2 hR
  have hK := (hQ.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hQi
  have hmap : (F.reverse.map m) = (F.map m).reverse := by
    unfold reverse
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R K), reflect_map]
  have hFK : Irreducible (F.map m).reverse := by
    change Irreducible ((F.reverse * C (↑u⁻¹ : R)).map m) at hK
    rw [Polynomial.map_mul, hmap] at hK
    have hU : IsUnit ((C (↑u⁻¹ : R)).map m) := hQu.map (Polynomial.mapRingHom m)
    exact (irreducible_mul_isUnit hU).1 hK
  have hFK0 : (F.map m).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (hF0.map m).ne_zero
  have hz : (F.map m).reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse, leadingCoeff_ne_zero]
    exact fun h => hFK0 (by simp [h])
  have hfin := irredRev (F.map m).reverse hz hFK
  rw [revRev _ hFK0] at hfin
  change Irreducible ((algEquivAevalXAddC a f).map m) at hfin
  rw [htrans] at hfin
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (m a)).toMulEquiv).1 hfin
