import OMAStatements.S_mo_235100

-- Problem: mo-235100 (statement written in this run, statements/mo-235100.lean)
-- Credit: @julianibarz

open Polynomial IsDedekindDomain Filter
open OMA.S_mo_235100
open scoped Topology

namespace CarlitzCounterexample

abbrev Monics (i : ℕ) := {f : Polynomial (ZMod 2) // f.Monic ∧ f.natDegree = i}

def coeffs (i : ℕ) (f : Monics i) (j : Fin i) : ZMod 2 := f.val.coeff j

theorem coeffs_injective (i : ℕ) : Function.Injective (coeffs i) := by
  intro f g h
  apply Subtype.ext
  ext j
  rcases lt_trichotomy j i with hj | hj | hj
  · exact congrFun h ⟨j, hj⟩
  · subst j
    have hf : f.val.coeff i = 1 := by
      simpa only [f.property.2] using f.property.1.coeff_natDegree
    have hg : g.val.coeff i = 1 := by
      simpa only [g.property.2] using g.property.1.coeff_natDegree
    exact hf.trans hg.symm
  · have hf : f.val.natDegree < j := by simpa only [f.property.2] using hj
    have hg : g.val.natDegree < j := by simpa only [g.property.2] using hj
    rw [coeff_eq_zero_of_natDegree_lt hf, coeff_eq_zero_of_natDegree_lt hg]

instance (i : ℕ) : Finite (Monics i) := Finite.of_injective _ (coeffs_injective i)

noncomputable def place : HeightOneSpectrum (Polynomial (ZMod 2)) where
  asIdeal := Ideal.span {X}
  isPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  ne_bot := by simp

noncomputable def mulX {i : ℕ} (f : Monics i) : Monics (i + 1) :=
  ⟨X * f.val, monic_X.mul f.property.1, by
    rw [natDegree_mul X_ne_zero f.property.1.ne_zero, natDegree_X, f.property.2, Nat.add_comm]⟩

theorem valuation_succ (i : ℕ) [Fintype (Monics i)] [Fintype (Monics (i + 1))] :
    place.intValuation (carlitzD (ZMod 2) (i + 1)) =
      place.intValuation X ^ Fintype.card (Monics i) *
      place.intValuation (carlitzD (ZMod 2) i) := by
  classical
  have mainProd :
      (∏ f ∈ (Finset.univ : Finset (Monics (i + 1))).filter (fun f => X ∣ f.val),
          place.intValuation f.val) =
        ∏ f : Monics i, place.intValuation (X * f.val) := by
    symm
    refine Finset.prod_bij (fun f _ => mulX f) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro f _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right X f.val⟩
    · intro f _ g _ h
      exact Subtype.ext (mul_left_cancel₀ X_ne_zero (congrArg Subtype.val h))
    · intro f hf
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hf).2
      have hg0 : g ≠ 0 := by
        intro he
        exact f.property.1.ne_zero (by simpa [he] using hg)
      have hm : g.Monic := by
        simpa [hg, Monic, leadingCoeff_mul, leadingCoeff_X] using f.property.1
      have hd := f.property.2
      rw [hg, natDegree_mul X_ne_zero hg0, natDegree_X] at hd
      exact ⟨⟨g, hm, by omega⟩, Finset.mem_univ _, Subtype.ext hg.symm⟩
  unfold carlitzD
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod, map_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun f : Monics (i + 1) => X ∣ f.val),
    mainProd]
  have hunit : (∏ f ∈ (Finset.univ : Finset (Monics (i + 1))).filter (fun f => ¬ X ∣ f.val),
      place.intValuation f.val) = 1 := by
    apply Finset.prod_eq_one
    intro f hf
    apply place.intValuation_eq_one_iff.mpr
    simpa [place, Ideal.mem_span_singleton] using (Finset.mem_filter.mp hf).2
  rw [hunit, mul_one]
  simp only [map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem valuation_bound (i : ℕ) :
    place.intValuation X ^ (2 ^ i : ℕ) ≤ place.intValuation (carlitzD (ZMod 2) i) := by
  classical
  induction i with
  | zero =>
    let := Fintype.ofFinite (Monics 0)
    have h : carlitzD (ZMod 2) 0 = 1 := by
      unfold carlitzD
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_one fun f _ => eq_one_of_monic_natDegree_zero f.property.1 f.property.2
    simpa [h] using place.intValuation_le_one X
  | succ i ih =>
    let := Fintype.ofFinite (Monics i)
    let := Fintype.ofFinite (Monics (i + 1))
    have hc : Fintype.card (Monics i) ≤ 2 ^ i := by
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (coeffs_injective i)
    rw [valuation_succ, pow_succ, Nat.mul_two, pow_add]
    exact mul_le_mul' (pow_le_pow_right_of_le_one' (place.intValuation_le_one X) hc) ih

theorem factorial_two_pow (i : ℕ) :
    carlitzFactorial (ZMod 2) (2 ^ i) = carlitzD (ZMod 2) i := by
  have hd : Nat.digits 2 (2 ^ i) = List.replicate i 0 ++ [1] := by
    simpa [Nat.digits_of_lt 2 1 (by decide) (by decide)] using
      (Nat.digits_base_pow_mul (b := 2) (k := i) (m := 1) (by decide) (by decide))
  unfold carlitzFactorial
  rw [ZMod.card, hd]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    Nat.zero_add, Finset.prod_range_succ]
  have hzero : (∏ j ∈ Finset.range i,
      carlitzD (ZMod 2) j ^ (List.replicate i 0 ++ [1]).getD j 0) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hji := Finset.mem_range.mp hj
    rw [List.getD_append _ _ _ _ (by simpa using hji), List.getD_replicate 0 hji, pow_zero]
  rw [hzero, one_mul, List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem divergent (P : HeightOneSpectrum (Polynomial (ZMod 2)))
    (bound : ∀ i : ℕ, P.intValuation X ^ (2 ^ i : ℕ) ≤ P.intValuation (carlitzD (ZMod 2) i)) :
    ¬ Summable (fun n : ℕ => algebraMap (Polynomial (ZMod 2)) (P.adicCompletion (RatFunc (ZMod 2)))
      (carlitzFactorial (ZMod 2) n) *
      (algebraMap (Polynomial (ZMod 2)) (P.adicCompletion (RatFunc (ZMod 2))) X)⁻¹ ^ n) := by
  intro h
  let K := RatFunc (ZMod 2)
  let C := P.adicCompletion K
  let a := algebraMap (Polynomial (ZMod 2)) C
  let v : Valuation C (WithZero (Multiplicative ℤ)) := Valued.v
  have hv (f : Polynomial (ZMod 2)) : v (a f) = P.intValuation f := by
    change Valued.v (algebraMap (Polynomial (ZMod 2)) C f) = P.intValuation f
    rw [P.valuedAdicCompletion_eq_valuation, P.valuation_of_algebraMap]
  have hn : {x : C | v x < 1} ∈ 𝓝 (0 : C) := by
    refine Valued.mem_nhds_zero.mpr ⟨1, ?_⟩
    intro x hx
    simpa [Valuation.restrict_lt_iff_lt_embedding] using hx
  have he : ∀ᶠ n : ℕ in atTop,
      v (a (carlitzFactorial (ZMod 2) n) * (a X)⁻¹ ^ n) < 1 := h.tendsto_atTop_zero hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hlt := hN (2 ^ N) (Nat.lt_pow_self (by decide : 1 < 2)).le
  rw [factorial_two_pow, map_mul, map_pow, map_inv₀, hv, hv, inv_pow] at hlt
  have hx : P.intValuation (X : Polynomial (ZMod 2)) ≠ 0 :=
    P.intValuation_ne_zero X X_ne_zero
  have hge : 1 ≤ P.intValuation (carlitzD (ZMod 2) N) *
      (P.intValuation X ^ (2 ^ N : ℕ))⁻¹ := by
    exact (le_mul_inv_iff₀ (pow_pos (pos_iff_ne_zero.mpr hx) _)).2 (by simpa using bound N)
  exact (not_lt_of_ge hge) hlt

end CarlitzCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235100.main) := by
  intro h
  exact CarlitzCounterexample.divergent CarlitzCounterexample.place
    CarlitzCounterexample.valuation_bound (h (ZMod 2) CarlitzCounterexample.place _)
