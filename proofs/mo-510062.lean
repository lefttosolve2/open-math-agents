import OMAStatements.S_mo_510062
open OMA.S_mo_510062
open scoped BigOperators
open MvPolynomial
namespace OMAAux_S_mo_510062
open MvPolynomial
theorem main_aux : ∀ (K : Type*) [Field K] (n : ℕ)
    (v : Valuation K Value) (s : Value → K),
    s 1 = 1 →
    (∀ x : K, x ≠ 0 → v (s (v x)) = v x) →
    (∀ x y : K, x ≠ 0 → y ≠ 0 → s (v (x * y)) = s (v x) * s (v y)) →
    ∀ (W : Fin n → Kˣ), (∀ i, s (v (W i : K)) = (W i : K)) →
    ∀ (I : Ideal (MvPolynomial (Fin n) K)),
      (Ideal.span (initialForms v s W I) : Set _) = initialForms v s W I  := by
  intro K _ n v s hs1 hsv hsm W hW I
  have hunit : ∀ x : v.valuationSubring, v (x : K) = 1 → IsUnit x := by
    intro x hx
    have hx0 : (x : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : K)⁻¹ ∈ v.valuationSubring := by
      show v (x : K)⁻¹ ≤ 1
      rw [map_inv₀, hx, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  have hval : ∀ x : v.valuationSubring, IsUnit x → v (x : K) = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
    have h1 : v (x : K) * v (y : K) = 1 := by
      rw [← map_mul]
      have : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
      rw [this, map_one]
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    exact le_antisymm hx1 (h1 ▸ mul_le_of_le_one_right' hy1)
  set S := OMA.S_mo_510062.initialForms v s W I with hS
  have h0 : (0 : MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) ∈ S :=
    Or.inl rfl
  have hadd : ∀ p q, p ∈ S → q ∈ S → p + q ∈ S := by
    intro p q hp hq
    rcases eq_or_ne p 0 with rfl | hp0
    · rwa [zero_add]
    rcases eq_or_ne q 0 with rfl | hq0
    · rwa [add_zero]
    rcases eq_or_ne (p + q) 0 with hpq | hpq
    · rw [hpq]; exact h0
    obtain ⟨f1, hf1, c1, F1, hc1, hF1, ⟨m1, hm1⟩, hr1⟩ := hp.resolve_left hp0
    obtain ⟨f2, hf2, c2, F2, hc2, hF2, ⟨m2, hm2⟩, hr2⟩ := hq.resolve_left hq0
    have hc10 : c1 ≠ 0 := by
      intro h
      have : F1 = 0 := by
        apply map_injective v.valuationSubring.subtype Subtype.val_injective
        rw [hF1, h, map_zero, zero_mul, map_zero]
      rw [this, coeff_zero] at hm1
      simp at hm1
    have hres : map (IsLocalRing.residue _) (F1 + F2) = p + q := by
      rw [map_add, hr1, hr2]
    refine Or.inr ⟨f1 + C (c2 / c1) * f2, I.add_mem hf1 (I.mul_mem_left _ hf2), c1, F1 + F2, hc1, ?_,
      ?_, hres⟩
    · have e : C c1 * OMA.S_mo_510062.rescale W (C (c2 / c1) * f2)
          = C c2 * OMA.S_mo_510062.rescale W f2 := by
        have hC : OMA.S_mo_510062.rescale W (C (c2 / c1)) = C (c2 / c1) :=
          AlgHom.commutes (OMA.S_mo_510062.rescale W) (c2 / c1)
        rw [map_mul, hC, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hc10]
      rw [map_add, hF1, hF2, map_add, mul_add, e]
    · rw [← hres] at hpq
      obtain ⟨m, hm⟩ := ne_zero_iff.1 hpq
      rw [coeff_map] at hm
      exact ⟨m, hval _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hm)⟩
  have hC : ∀ a p, p ∈ S → C a * p ∈ S := by
    intro a p hp
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, zero_mul]; exact h0
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [mul_zero]; exact h0
    obtain ⟨f, hf, c, F, hc, hF, ⟨m, hm⟩, hr⟩ := hp.resolve_left hp0
    obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective a
    have huu : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).1 (hu ▸ ha)
    refine Or.inr ⟨C (u : K) * f, I.mul_mem_left _ hf, c, C u * F, hc, ?_, ⟨m, ?_⟩, ?_⟩
    · have hCu : OMA.S_mo_510062.rescale W (C (u : K)) = C (u : K) :=
        AlgHom.commutes (OMA.S_mo_510062.rescale W) (u : K)
      have : map v.valuationSubring.subtype (C u : MvPolynomial (Fin n) v.valuationSubring)
          = (C (u : K) : MvPolynomial (Fin n) K) := map_C _ _
      rw [map_mul, this, hF, map_mul, hCu]
      ring
    · rw [coeff_C_mul]
      show v ((u : K) * ((coeff m F : v.valuationSubring) : K)) = 1
      rw [map_mul, hval u huu, hm, one_mul]
    · rw [map_mul, map_C, hu, hr]
  have hX : ∀ i p, p ∈ S → p * X i ∈ S := by
    intro i p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_mul]; exact h0
    obtain ⟨f, hf, c, F, hc, hF, ⟨m, hm⟩, hr⟩ := hp.resolve_left hp0
    refine Or.inr ⟨C ((W i : K)⁻¹) * (f * X i), I.mul_mem_left _ (I.mul_mem_right _ hf), c, F * X i,
      hc, ?_, ⟨m + Finsupp.single i 1, ?_⟩, ?_⟩
    · have hCw : OMA.S_mo_510062.rescale W (C ((W i : K)⁻¹)) = C ((W i : K)⁻¹) :=
        AlgHom.commutes (OMA.S_mo_510062.rescale W) ((W i : K)⁻¹)
      have hXi : OMA.S_mo_510062.rescale W (X i) = C (W i : K) * X i := by
        simp [OMA.S_mo_510062.rescale]
      have hcancel : (C ((W i : K)⁻¹) : MvPolynomial (Fin n) K) * C (W i : K) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one]
      rw [map_mul, map_X, hF, map_mul, map_mul, hCw, hXi]
      linear_combination (-(C c * OMA.S_mo_510062.rescale W f * X i)) * hcancel
    · rw [coeff_mul_X]
      exact hm
    · rw [map_mul, map_X, hr]
  have hmul : ∀ g p, p ∈ S → g * p ∈ S := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => exact fun p hp => hC a p hp
    | add g1 g2 h1 h2 =>
      intro p hp
      rw [add_mul]
      exact hadd _ _ (h1 p hp) (h2 p hp)
    | mul_X g i h =>
      intro p hp
      rw [mul_assoc, mul_comm (X i)]
      exact h _ (hX i p hp)
  let J : Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) :=
    { carrier := S
      add_mem' := fun {p q} hp hq => hadd p q hp hq
      zero_mem' := h0
      smul_mem' := fun g p hp => hmul g p hp }
  exact congrArg (fun t : Ideal (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)) =>
    (t : Set (MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring)))) (Ideal.span_eq J)
end OMAAux_S_mo_510062

theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by exact @OMAAux_S_mo_510062.main_aux
