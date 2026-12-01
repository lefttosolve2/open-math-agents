import OMAReductions.R_mo_218298_R1

/-!
# Reduction `mo-218298.R1.H1.R1` of polynomial composition certificate `OMA.R_mo_218298_R1.H1`

We reduce the polynomial composition divisibility certificate `OMA.R_mo_218298_R1.H1`
(MathOverflow 218298) by proving four structural results unconditionally in this file:

1. **Linear base and target cases (`deg f ≤ 1` or `deg g ≤ 1`):** solved directly over `ℚ[X]`.
2. **Tschirnhaus depression (`coeff (natDegree - 1) = 0`):** any certificate for the depressed
   shifts `f(X - a_{m-1}/m)` and `g(X - b_{n-1}/n)` lifts back to `(f, g)`.
3. **Capelli / `AlgebraicClosure ℚ` preimage transfer (`poly_cert_of_field_preimage`):**
   eliminates the witness polynomial `Q` and the composition divisibility `f(P) ∣ g(Q)` in favor
   of a single algebraic preimage `aeval γ P = α` satisfying
   `(minpoly ℚ γ).natDegree = f.natDegree * P.natDegree` and `β ∈ ℚ(γ)`.
4. **All depressed quadratic-quadratic and cubic-quadratic pairs (`deg f ∈ {2, 3}`, `deg g = 2`):**
   proved unconditionally via the explicit twisted preimages `γ = β * (1 + α)` (resolving
   Magidin's `ℚ(√2, √3)` MathOverflow example and all biquadratic pairs) and
   `γ = β * (p / 2 + α ^ 2)` (for `f = X ^ 3 + p X + q`), using field inversion inside `ℚ(γ)`.

The remaining depressed pairs with `deg f, deg g ≥ 2` split into three clean preimage steps:
- `H1`: depressed quadratic base over depressed cubic target (`deg f = 2, deg g = 3`), where the
  trace-zero elimination variety is Fano (a rational conic).
- `H2`: depressed higher-degree base over quadratic target (`deg f ≥ 4, deg g = 2`), governed by
  norm sums of two squares `U(X)^2 + c V(X)^2 = a⁻¹ (P(X) - α)` over `ℚ(α)[X]`.
- `H3`: remaining higher-degree depressed target extensions (`deg f, deg g ≥ 3` or
  `deg f = 2, deg g ≥ 4`).
-/

namespace OMA.R_mo_218298_R1_H1_R1

open Polynomial

/-- Depressed quadratic base (`deg f = 2`) and depressed cubic target (`deg g = 3`) admit an
algebraic preimage `γ` of `α` of exact relative degree `deg P` generating `β` over `ℚ`. -/
def H1 : Prop :=
  ∀ f g : ℚ[X], f.Monic → Irreducible f → g.Monic → Irreducible g →
    f.natDegree = 2 → g.natDegree = 3 → f.coeff 1 = 0 → g.coeff 2 = 0 →
    ∃ α β γ : AlgebraicClosure ℚ, ∃ P : ℚ[X],
      0 < P.natDegree ∧ aeval α f = 0 ∧ aeval β g = 0 ∧ aeval γ P = α ∧
      (minpoly ℚ γ).natDegree = 2 * P.natDegree ∧
      β ∈ IntermediateField.adjoin ℚ {γ}

/-- Depressed base of degree at least `4` over a depressed quadratic target (`deg g = 2`) admits
an algebraic preimage `γ` of `α` of exact relative degree `deg P` generating `β` over `ℚ`. -/
def H2 : Prop :=
  ∀ f g : ℚ[X], f.Monic → Irreducible f → g.Monic → Irreducible g →
    4 ≤ f.natDegree → g.natDegree = 2 → f.coeff (f.natDegree - 1) = 0 → g.coeff 1 = 0 →
    ∃ α β γ : AlgebraicClosure ℚ, ∃ P : ℚ[X],
      0 < P.natDegree ∧ aeval α f = 0 ∧ aeval β g = 0 ∧ aeval γ P = α ∧
      (minpoly ℚ γ).natDegree = f.natDegree * P.natDegree ∧
      β ∈ IntermediateField.adjoin ℚ {γ}

/-- Remaining higher-degree depressed non-quadratic target pairs (`deg f, deg g ≥ 3`, or
`deg f = 2` with `deg g ≥ 4`) admit an algebraic preimage `γ` of `α` of exact relative degree
`deg P` generating `β` over `ℚ`. -/
def H3 : Prop :=
  ∀ f g : ℚ[X], f.Monic → Irreducible f → g.Monic → Irreducible g →
    f.coeff (f.natDegree - 1) = 0 → g.coeff (g.natDegree - 1) = 0 →
    ((3 ≤ f.natDegree ∧ 3 ≤ g.natDegree) ∨ (f.natDegree = 2 ∧ 4 ≤ g.natDegree)) →
    ∃ α β γ : AlgebraicClosure ℚ, ∃ P : ℚ[X],
      0 < P.natDegree ∧ aeval α f = 0 ∧ aeval β g = 0 ∧ aeval γ P = α ∧
      (minpoly ℚ γ).natDegree = f.natDegree * P.natDegree ∧
      β ∈ IntermediateField.adjoin ℚ {γ}

lemma monic_linear_eq {f : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 1) :
    f = X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · have h1 : f.coeff 1 = 1 := by
      have h := hf.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at h
    simp [h1]
  · have hlt : f.natDegree < n + 2 := by omega
    have hlt2 : (X + C (f.coeff 0) : ℚ[X]).natDegree < n + 2 := by
      have : (X + C (f.coeff 0) : ℚ[X]).natDegree ≤ 1 := by compute_degree
      omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt hlt2]

lemma cert_of_natDegree_left_eq_one {f g : ℚ[X]} (hf : f.Monic)
    (hg_irr : Irreducible g) (hd : f.natDegree = 1) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  have hgd : 0 < g.natDegree := hg_irr.natDegree_pos
  let c0 := f.coeff 0
  have hf_eq : f = X + C c0 := monic_linear_eq hf hd
  refine ⟨g + C (-c0), X, ?_, ?_, ?_⟩
  · rw [natDegree_add_C]
    exact hgd
  · have hcomp : f.comp (g + C (-c0)) = g := by
      rw [hf_eq, add_comp, X_comp, C_comp, add_assoc, ← C.map_add, neg_add_cancel, C_0, add_zero]
    rw [hcomp]
    exact hg_irr
  · have hcomp : f.comp (g + C (-c0)) = g := by
      rw [hf_eq, add_comp, X_comp, C_comp, add_assoc, ← C.map_add, neg_add_cancel, C_0, add_zero]
    rw [hcomp, comp_X]

lemma cert_of_natDegree_right_eq_one {f g : ℚ[X]} (hf_irr : Irreducible f)
    (hg : g.Monic) (hd : g.natDegree = 1) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  let d0 := g.coeff 0
  have hg_eq : g = X + C d0 := monic_linear_eq hg hd
  refine ⟨X, C (-d0), ?_, ?_, ?_⟩
  · simp
  · simpa using hf_irr
  · have hcomp : g.comp (C (-d0)) = 0 := by
      rw [hg_eq, add_comp, X_comp, C_comp, ← C.map_add, neg_add_cancel, C_0]
    rw [hcomp]
    exact dvd_zero _

lemma coeff_X_add_C_pow_pred (s : ℚ) :
    ∀ m : ℕ, 1 ≤ m → ((X + C s : ℚ[X]) ^ m).coeff (m - 1) = (m : ℚ) * s
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := coeff_X_add_C_pow_pred s (m + 1) (by omega)
    have hmon : ((X + C s : ℚ[X]) ^ (m + 1)).Monic := (monic_X_add_C s).pow (m + 1)
    have hdeg : ((X + C s : ℚ[X]) ^ (m + 1)).natDegree = m + 1 := by
      rw [natDegree_pow' (by simp), natDegree_X_add_C, mul_one]
    have hlead : ((X + C s : ℚ[X]) ^ (m + 1)).coeff (m + 1) = 1 := by
      have h := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at h
    calc
      ((X + C s : ℚ[X]) ^ (m + 2)).coeff (m + 1)
          = (((X + C s : ℚ[X]) ^ (m + 1)) * X + ((X + C s : ℚ[X]) ^ (m + 1)) * C s).coeff (m + 1) := by
            rw [pow_succ, mul_add]
      _ = ((X + C s : ℚ[X]) ^ (m + 1)).coeff m +
            ((X + C s : ℚ[X]) ^ (m + 1)).coeff (m + 1) * s := by
            rw [coeff_add, coeff_mul_X, coeff_mul_C]
      _ = ((m + 1 : ℕ) : ℚ) * s + 1 * s := by
            simpa using congrArg₂ (· + ·) ih (congrArg (· * s) hlead)
      _ = ((m + 2 : ℕ) : ℚ) * s := by push_cast; ring

lemma irreducible_comp_X_add_C {f : ℚ[X]} (hf : Irreducible f) (s : ℚ) :
    Irreducible (f.comp (X + C s)) := by
  let e : ℚ[X] ≃+* ℚ[X] :=
    { toFun := fun p => p.comp (X + C s)
      invFun := fun p => p.comp (X + C (-s))
      left_inv := fun p => by
        dsimp only
        rw [comp_assoc]
        simp [add_comp, add_assoc]
      right_inv := fun p => by
        dsimp only
        rw [comp_assoc]
        simp [add_comp, add_assoc]
      map_mul' := fun p q => by simp [mul_comp]
      map_add' := fun p q => by simp [add_comp] }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).2 hf

lemma depress_properties {f : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hd : 2 ≤ f.natDegree) :
    ∃ s : ℚ,
      (f.comp (X + C s)).Monic ∧
      Irreducible (f.comp (X + C s)) ∧
      (f.comp (X + C s)).natDegree = f.natDegree ∧
      (f.comp (X + C s)).coeff (f.natDegree - 1) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f.natDegree = k + 2 := ⟨f.natDegree - 2, by omega⟩
  let m := k + 2
  let s : ℚ := -f.coeff (k + 1) / (m : ℚ)
  refine ⟨s, ?_, irreducible_comp_X_add_C hf_irr s, ?_, ?_⟩
  · exact hf_mon.comp (monic_X_add_C s) (by simp)
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]
  · have hsum := Polynomial.as_sum_range_C_mul_X_pow f
    rw [hk] at hsum ⊢
    have hf_lead : f.coeff (k + 2) = 1 := by
      have h := hf_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hk] at h
    have hcomp : f.comp (X + C s) =
        (∑ i ∈ Finset.range (k + 1), C (f.coeff i) * (X + C s) ^ i) +
        C (f.coeff (k + 1)) * (X + C s) ^ (k + 1) +
        C (f.coeff (k + 2)) * (X + C s) ^ (k + 2) := by
      conv_lhs => rw [hsum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp [add_comp, mul_comp, pow_comp, sum_comp]
    have hlow : (∑ i ∈ Finset.range (k + 1), C (f.coeff i) * (X + C s) ^ i).coeff (k + 1) = 0 := by
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [coeff_C_mul]
      have hdeg_i : ((X + C s : ℚ[X]) ^ i).natDegree = i := by
        rw [natDegree_pow' (by simp), natDegree_X_add_C, mul_one]
      have hlt_i : ((X + C s : ℚ[X]) ^ i).natDegree < k + 1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt_i, mul_zero]
    have hmid : (C (f.coeff (k + 1)) * (X + C s) ^ (k + 1)).coeff (k + 1) = f.coeff (k + 1) := by
      have hmon_m : ((X + C s : ℚ[X]) ^ (k + 1)).Monic := (monic_X_add_C s).pow (k + 1)
      have hdeg_m : ((X + C s : ℚ[X]) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow' (by simp), natDegree_X_add_C, mul_one]
      have hlead_m : ((X + C s : ℚ[X]) ^ (k + 1)).coeff (k + 1) = 1 := by
        have h := hmon_m.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg_m] at h
      rw [coeff_C_mul, hlead_m, mul_one]
    have htop : (C (f.coeff (k + 2)) * (X + C s) ^ (k + 2)).coeff (k + 1) =
        ((k + 2 : ℕ) : ℚ) * s := by
      rw [hf_lead, C_1, one_mul]
      exact coeff_X_add_C_pow_pred s (k + 2) (by omega)
    change (f.comp (X + C s)).coeff (k + 1) = 0
    rw [hcomp, coeff_add, coeff_add, hlow, hmid, htop]
    have hm_ne : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    dsimp [s, m] at hm_ne ⊢
    field_simp
    ring

/-- Capelli / `AlgebraicClosure ℚ` transfer: an algebraic preimage `aeval γ P = α` of exact
degree `f.natDegree * P.natDegree` whose generated field `ℚ(γ)` contains a root `β` of `g`
yields a polynomial `Q : ℚ[X]` with `Irreducible (f.comp P)` and `f.comp P ∣ g.comp Q`. -/
lemma poly_cert_of_field_preimage {f g : ℚ[X]} (hf_irr : Irreducible f)
    (α β γ : AlgebraicClosure ℚ) (P : ℚ[X]) (hP : 0 < P.natDegree)
    (hα : aeval α f = 0) (hβ : aeval β g = 0) (hγ : aeval γ P = α)
    (hdeg : (minpoly ℚ γ).natDegree = f.natDegree * P.natDegree)
    (hmem : β ∈ IntermediateField.adjoin ℚ {γ}) :
    ∃ Q : ℚ[X], Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  have hfd_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have hfp_deg : (f.comp P).natDegree = f.natDegree * P.natDegree := natDegree_comp
  have hfp_ne : f.comp P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hfp_deg
    exact (Nat.mul_pos hfd_pos hP).ne hfp_deg
  have hroot : aeval γ (f.comp P) = 0 := by
    rw [aeval_comp, hγ, hα]
  have hint : IsIntegral ℚ γ := IsAlgebraic.isIntegral ⟨f.comp P, hfp_ne, hroot⟩
  have hm_irr : Irreducible (minpoly ℚ γ) := minpoly.irreducible hint
  have hdvd_fp : minpoly ℚ γ ∣ f.comp P := minpoly.dvd ℚ γ hroot
  obtain ⟨r, hr⟩ := hdvd_fp
  have hm_ne : minpoly ℚ γ ≠ 0 := minpoly.ne_zero hint
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hfp_ne hr
  have hr_deg : r.natDegree = 0 := by
    have hmul_deg := natDegree_mul hm_ne hr_ne
    rw [← hr, hfp_deg, hdeg] at hmul_deg
    omega
  have hr_unit : IsUnit r := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have hc_ne : r.coeff 0 ≠ 0 := by
      intro hc0
      apply hr_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, hc0, C_0]
    exact IsUnit.map C hc_ne.isUnit
  have hassoc : Associated (minpoly ℚ γ) (f.comp P) := ⟨hr_unit.unit, by simpa using hr.symm⟩
  have hfp_irr : Irreducible (f.comp P) := hassoc.irreducible hm_irr
  obtain ⟨Q₁, R₁, hβ_div⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ β).mp hmem
  by_cases hR0 : aeval γ R₁ = 0
  · refine ⟨0, hfp_irr, ?_⟩
    have hβ0 : β = 0 := by rw [hβ_div, hR0, div_zero]
    have hg0 : aeval γ (g.comp 0) = 0 := by
      rw [aeval_comp, map_zero]
      simpa [hβ0] using hβ
    exact hassoc.dvd_iff_dvd_left.mp (minpoly.dvd ℚ γ hg0)
  · have hndvd : ¬ (minpoly ℚ γ ∣ R₁) := by
      intro hdvd
      obtain ⟨q, hq⟩ := hdvd
      apply hR0
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hcop : IsCoprime (minpoly ℚ γ) R₁ := hm_irr.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨A, B, hAB⟩ := hcop
    have hinv : aeval γ B * aeval γ R₁ = 1 := by
      have h1 := congrArg (aeval γ) hAB
      simpa [minpoly.aeval] using h1
    refine ⟨Q₁ * B, hfp_irr, ?_⟩
    have hQ : aeval γ (Q₁ * B) = β := by
      rw [hβ_div, div_eq_mul_inv, map_mul]
      have hinv' : (aeval γ R₁)⁻¹ = aeval γ B :=
        inv_eq_of_mul_eq_one_left hinv
      rw [hinv']
    have hgQ : aeval γ (g.comp (Q₁ * B)) = 0 := by
      rw [aeval_comp, hQ, hβ]
    exact hassoc.dvd_iff_dvd_left.mp (minpoly.dvd ℚ γ hgQ)

lemma depressed_quad_eq {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 2)
    (hc1 : g.coeff 1 = 0) : g = X ^ 2 + C (g.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp [hc1]
  · have h2 : g.coeff 2 = 1 := by
      have h := hg.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at h
    simp [h2]
  · have hlt : g.natDegree < n + 3 := by omega
    have hlt2 : (X ^ 2 + C (g.coeff 0) : ℚ[X]).natDegree < n + 3 := by
      have : (X ^ 2 + C (g.coeff 0) : ℚ[X]).natDegree ≤ 2 := by compute_degree
      omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt hlt2]

lemma depressed_cubic_eq {f : ℚ[X]} (hf : f.Monic) (hd : f.natDegree = 3)
    (hc2 : f.coeff 2 = 0) : f = X ^ 3 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp
  · simp [hc2]
  · have h3 : f.coeff 3 = 1 := by
      have h := hf.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at h
    simp [h3]
  · have hlt : f.natDegree < n + 4 := by omega
    have hlt2 : (X ^ 3 + C (f.coeff 1) * X + C (f.coeff 0) : ℚ[X]).natDegree < n + 4 := by
      have : (X ^ 3 + C (f.coeff 1) * X + C (f.coeff 0) : ℚ[X]).natDegree ≤ 3 := by compute_degree
      omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt hlt2]

lemma quadratic_extension_degree_of_not_mem (α β : AlgebraicClosure ℚ) (c : ℚ)
    (hα_int : IsIntegral ℚ α)
    (hβ_sq : β ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) c = 0)
    (hnot_mem : β ∉ IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ)))
    (γ : AlgebraicClosure ℚ) (hγ_int : IsIntegral ℚ γ)
    (hγ_in : γ ∈ IntermediateField.adjoin ℚ ({α, β} : Set (AlgebraicClosure ℚ)))
    (hα_in : α ∈ IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ)))
    (hβ_in : β ∈ IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))) :
    (minpoly ℚ γ).natDegree = (minpoly ℚ α).natDegree * 2 := by
  let K := IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
  let L := IntermediateField.adjoin ℚ ({α, β} : Set (AlgebraicClosure ℚ))
  let M := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
  have hML : M = L := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hγ_in)
    · apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rcases hx with rfl | rfl
      · exact hα_in
      · exact hβ_in
  have hβ_int : IsIntegral ℚ β :=
    ⟨X ^ 2 + C c, monic_X_pow_add_C c (by decide : 2 ≠ 0), by simpa [map_add, map_pow] using hβ_sq⟩
  have hM_deg : (minpoly ℚ γ).natDegree = Module.finrank ℚ M :=
    (IntermediateField.adjoin.finrank hγ_int).symm
  have hK_deg : (minpoly ℚ α).natDegree = Module.finrank ℚ K :=
    (IntermediateField.adjoin.finrank hα_int).symm
  let LK := IntermediateField.adjoin K ({β} : Set (AlgebraicClosure ℚ))
  have hLK_eq : LK.restrictScalars ℚ = L := by
    have hadj := IntermediateField.adjoin_adjoin_left ℚ
      ({α} : Set (AlgebraicClosure ℚ)) ({β} : Set (AlgebraicClosure ℚ))
    have hset : ({α} : Set (AlgebraicClosure ℚ)) ∪ {β} = {α, β} := Set.singleton_union
    rw [hset] at hadj
    exact hadj
  have hβ_intK : IsIntegral K β := IsIntegral.tower_top hβ_int
  have hLK_deg : Module.finrank K LK = (minpoly K β).natDegree :=
    IntermediateField.adjoin.finrank hβ_intK
  have hpolyK : aeval β (X ^ 2 + C (algebraMap ℚ K c) : K[X]) = 0 := by
    simpa [map_add, map_pow] using hβ_sq
  have hdvdK : minpoly K β ∣ (X ^ 2 + C (algebraMap ℚ K c) : K[X]) :=
    minpoly.dvd K β hpolyK
  have hquad_ne : (X ^ 2 + C (algebraMap ℚ K c) : K[X]) ≠ 0 :=
    (monic_X_pow_add_C (algebraMap ℚ K c) (by decide : 2 ≠ 0)).ne_zero
  have hle2 : (minpoly K β).natDegree ≤ 2 := by
    calc
      (minpoly K β).natDegree ≤ (X ^ 2 + C (algebraMap ℚ K c) : K[X]).natDegree :=
        natDegree_le_of_dvd hdvdK hquad_ne
      _ ≤ 2 := by compute_degree
  have hposK : 0 < (minpoly K β).natDegree := minpoly.natDegree_pos hβ_intK
  have hne1 : (minpoly K β).natDegree ≠ 1 := by
    intro h1
    have hmonK := minpoly.monic hβ_intK
    have hlin : minpoly K β = X + C ((minpoly K β).coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · have hc1 : (minpoly K β).coeff 1 = 1 := by
          have h := hmonK.leadingCoeff
          rwa [Polynomial.leadingCoeff, h1] at h
        simp [hc1]
      · have hlt1 : (minpoly K β).natDegree < n + 2 := by omega
        have hlt2 : (X + C ((minpoly K β).coeff 0) : K[X]).natDegree < n + 2 := by
          have : (X + C ((minpoly K β).coeff 0) : K[X]).natDegree ≤ 1 := by compute_degree
          omega
        rw [coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt2]
    have hev := minpoly.aeval K β
    rw [hlin] at hev
    simp only [map_add, aeval_X, aeval_C] at hev
    have hβ_eq : β = -(((minpoly K β).coeff 0 : K) : AlgebraicClosure ℚ) :=
      eq_neg_of_add_eq_zero_left hev
    apply hnot_mem
    rw [hβ_eq]
    exact neg_mem ((minpoly K β).coeff 0).2
  have hK2 : (minpoly K β).natDegree = 2 := by omega
  have hfin_tower : Module.finrank ℚ LK = Module.finrank ℚ K * Module.finrank K LK :=
    (Module.finrank_mul_finrank ℚ K LK).symm
  have hfin_eq : Module.finrank ℚ M = Module.finrank ℚ LK := by
    rw [hML, ← hLK_eq]
    rfl
  rw [hM_deg, hfin_eq, hfin_tower, ← hK_deg, hLK_deg, hK2]

lemma cert_of_depressed_quad_quad {f g : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hg_mon : g.Monic) (hg_irr : Irreducible g) (hfd : f.natDegree = 2) (hgd : g.natDegree = 2)
    (hfc : f.coeff 1 = 0) (hgc : g.coeff 1 = 0) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  have hf_eq := depressed_quad_eq hf_mon hfd hfc
  have hg_eq := depressed_quad_eq hg_mon hgd hgc
  let b := f.coeff 0
  let c := g.coeff 0
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hg0 : g = X * X := by rw [hg_eq, show g.coeff 0 = 0 from hc0, C_0, add_zero, sq]
    rw [hg0] at hg_irr
    rcases hg_irr.isUnit_or_isUnit rfl with hu | hu <;>
      exact not_isUnit_X hu
  have hf_deg_ne0 : f.degree ≠ 0 := by
    intro hd0
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  have hg_deg_ne0 : g.degree ≠ 0 := by
    intro hd0
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f hf_deg_ne0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) g hg_deg_ne0
  have hmin_α : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon).symm
  by_cases hmem : β ∈ IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
  · obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf_irr α β α X (by simp) hα hβ
      (by simp) (by simp [hmin_α]) hmem
    exact ⟨X, Q, by simp, hirr, hdvd⟩
  · have hα_sq : α ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) b = 0 := by
      have h := hα
      rw [hf_eq] at h
      simpa [b] using h
    have hβ_sq : β ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) c = 0 := by
      have h := hβ
      rw [hg_eq] at h
      simpa [c] using h
    let v₀ : AlgebraicClosure ℚ := 1 + α
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have hα_neg1 : α = -1 := eq_neg_of_add_eq_zero_right hv0
      have hdeg1 : (minpoly ℚ α).natDegree = 1 := by
        rw [hα_neg1, show (-1 : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) (-1) by simp,
          minpoly.eq_X_sub_C_of_algebraMap_inj _ (RingHom.injective _), natDegree_X_sub_C]
      rw [hmin_α, hfd] at hdeg1
      omega
    let γ : AlgebraicClosure ℚ := β * v₀
    let P : ℚ[X] := C (-1 / (2 * c)) * X ^ 2 + C ((b - 1) / 2)
    have hlead_ne : (-1 / (2 * c) : ℚ) ≠ 0 := by
      rw [div_ne_zero_iff]
      exact ⟨by norm_num, mul_ne_zero (by norm_num) hc_ne⟩
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]
      rw [natDegree_add_C, natDegree_C_mul hlead_ne, natDegree_X_pow]
    have hγP : aeval γ P = α := by
      have hα2 : α ^ 2 = -algebraMap ℚ (AlgebraicClosure ℚ) b := eq_neg_of_add_eq_zero_left hα_sq
      have hβ2 : β ^ 2 = -algebraMap ℚ (AlgebraicClosure ℚ) c := eq_neg_of_add_eq_zero_left hβ_sq
      have hc_alg : algebraMap ℚ (AlgebraicClosure ℚ) c ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (RingHom.injective _)).mpr hc_ne
      have hv02 : v₀ ^ 2 = 1 + 2 * α - algebraMap ℚ (AlgebraicClosure ℚ) b := by
        dsimp [v₀]
        calc (1 + α) ^ 2 = 1 + 2 * α + α ^ 2 := by ring
          _ = 1 + 2 * α - algebraMap ℚ (AlgebraicClosure ℚ) b := by rw [hα2]; ring
      dsimp [P, γ]
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, mul_pow]
      rw [hβ2, hv02]
      simp only [map_div₀, map_neg, map_one, map_mul, map_ofNat, map_sub]
      field_simp [hc_alg]
      ring
    let M := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
    have hγ_memM : γ ∈ M := IntermediateField.mem_adjoin_simple_self ℚ γ
    have hα_memM : α ∈ M := by
      rw [← hγP]
      exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨P, 1, by simp⟩
    have hv₀_memM : v₀ ∈ M := add_mem (one_mem M) hα_memM
    have hβ_memM : β ∈ M := by
      have : β = γ * v₀⁻¹ := by
        dsimp [γ]
        rw [mul_assoc, mul_inv_cancel₀ hv₀_ne, mul_one]
      rw [this]
      exact mul_mem hγ_memM (inv_mem hv₀_memM)
    let L := IntermediateField.adjoin ℚ ({α, β} : Set (AlgebraicClosure ℚ))
    have hα_memL : α ∈ L := IntermediateField.subset_adjoin ℚ {α, β} (by simp)
    have hβ_memL : β ∈ L := IntermediateField.subset_adjoin ℚ {α, β} (by simp)
    have hγ_memL : γ ∈ L := mul_mem hβ_memL (add_mem (one_mem L) hα_memL)
    have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
    have hβ_int : IsIntegral ℚ β := ⟨g, hg_mon, hβ⟩
    have hγ_int : IsIntegral ℚ γ := hβ_int.mul (isIntegral_one.add hα_int)
    have hdeg_γ := quadratic_extension_degree_of_not_mem α β c hα_int hβ_sq hmem γ hγ_int
      hγ_memL hα_memM hβ_memM
    have hdeg_goal : (minpoly ℚ γ).natDegree = f.natDegree * P.natDegree := by
      rw [hmin_α] at hdeg_γ
      rw [hdeg_γ, hP_deg]
    obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf_irr α β γ P (by omega) hα hβ hγP
      hdeg_goal hβ_memM
    exact ⟨P, Q, by omega, hirr, hdvd⟩

lemma cert_of_depressed_cubic_quad {f g : ℚ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hg_mon : g.Monic) (hg_irr : Irreducible g) (hfd : f.natDegree = 3) (hgd : g.natDegree = 2)
    (hfc : f.coeff 2 = 0) (hgc : g.coeff 1 = 0) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  have hf_eq := depressed_cubic_eq hf_mon hfd hfc
  have hg_eq := depressed_quad_eq hg_mon hgd hgc
  let p := f.coeff 1
  let q := f.coeff 0
  let c := g.coeff 0
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hf0 : f = X * (X ^ 2 + C p) := by
      rw [hf_eq, show f.coeff 0 = 0 from hq0, C_0, add_zero]
      ring
    rw [hf0] at hf_irr
    rcases hf_irr.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_X hu
    · have hdeg2 : (X ^ 2 + C p : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C (n := 2) (r := p)
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hg0 : g = X * X := by rw [hg_eq, show g.coeff 0 = 0 from hc0, C_0, add_zero, sq]
    rw [hg0] at hg_irr
    rcases hg_irr.isUnit_or_isUnit rfl with hu | hu <;>
      exact not_isUnit_X hu
  have hf_deg_ne0 : f.degree ≠ 0 := by
    intro hd0
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  have hg_deg_ne0 : g.degree ≠ 0 := by
    intro hd0
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f hf_deg_ne0
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) g hg_deg_ne0
  have hmin_α : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic hf_irr hα hf_mon).symm
  by_cases hmem : β ∈ IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
  · obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf_irr α β α X (by simp) hα hβ
      (by simp) (by simp [hmin_α]) hmem
    exact ⟨X, Q, by simp, hirr, hdvd⟩
  · have hα_cub : α ^ 3 + algebraMap ℚ (AlgebraicClosure ℚ) p * α +
        algebraMap ℚ (AlgebraicClosure ℚ) q = 0 := by
      have h := hα
      rw [hf_eq] at h
      simpa [p, q] using h
    have hβ_sq : β ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) c = 0 := by
      have h := hβ
      rw [hg_eq] at h
      simpa [c] using h
    let v₀ : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) (p / 2) + α ^ 2
    have hv₀_sq : v₀ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (p ^ 2 / 4) -
        algebraMap ℚ (AlgebraicClosure ℚ) q * α := by
      have hα3 : α ^ 3 = -algebraMap ℚ (AlgebraicClosure ℚ) p * α -
          algebraMap ℚ (AlgebraicClosure ℚ) q := by
        linear_combination hα_cub
      dsimp [v₀]
      simp only [map_div₀, map_pow, map_ofNat]
      calc
        (algebraMap ℚ (AlgebraicClosure ℚ) p / 2 + α ^ 2) ^ 2
          = (algebraMap ℚ (AlgebraicClosure ℚ) p) ^ 2 / 4 +
              algebraMap ℚ (AlgebraicClosure ℚ) p * α ^ 2 + α * α ^ 3 := by ring
        _ = (algebraMap ℚ (AlgebraicClosure ℚ) p) ^ 2 / 4 -
              algebraMap ℚ (AlgebraicClosure ℚ) q * α := by
              rw [hα3]; ring
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have hv02 : v₀ ^ 2 = 0 := by rw [hv0, sq, zero_mul]
      rw [hv₀_sq] at hv02
      have hq_alg : algebraMap ℚ (AlgebraicClosure ℚ) q ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (RingHom.injective _)).mpr hq_ne
      have hα_rat : α = algebraMap ℚ (AlgebraicClosure ℚ) (p ^ 2 / (4 * q)) := by
        simp only [map_div₀, map_pow, map_mul, map_ofNat] at hv02 ⊢
        field_simp [hq_alg] at hv02 ⊢
        linear_combination -hv02
      have hdeg1 : (minpoly ℚ α).natDegree = 1 := by
        rw [hα_rat, minpoly.eq_X_sub_C_of_algebraMap_inj _ (RingHom.injective _), natDegree_X_sub_C]
      rw [hmin_α, hfd] at hdeg1
      omega
    let γ : AlgebraicClosure ℚ := β * v₀
    let P : ℚ[X] := C (1 / (c * q)) * X ^ 2 + C (p ^ 2 / (4 * q))
    have hcq_ne : c * q ≠ 0 := mul_ne_zero hc_ne hq_ne
    have hlead_ne : (1 / (c * q) : ℚ) ≠ 0 := one_div_ne_zero hcq_ne
    have hP_deg : P.natDegree = 2 := by
      dsimp [P]
      rw [natDegree_add_C, natDegree_C_mul hlead_ne, natDegree_X_pow]
    have hγP : aeval γ P = α := by
      have hβ2 : β ^ 2 = -algebraMap ℚ (AlgebraicClosure ℚ) c := eq_neg_of_add_eq_zero_left hβ_sq
      have hc_alg : algebraMap ℚ (AlgebraicClosure ℚ) c ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (RingHom.injective _)).mpr hc_ne
      have hq_alg : algebraMap ℚ (AlgebraicClosure ℚ) q ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (RingHom.injective _)).mpr hq_ne
      dsimp [P, γ]
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, mul_pow]
      rw [hβ2, hv₀_sq]
      simp only [map_div₀, map_one, map_mul, map_pow, map_ofNat]
      field_simp [hc_alg, hq_alg]
      ring
    let M := IntermediateField.adjoin ℚ ({γ} : Set (AlgebraicClosure ℚ))
    have hγ_memM : γ ∈ M := IntermediateField.mem_adjoin_simple_self ℚ γ
    have hα_memM : α ∈ M := by
      rw [← hγP]
      exact (IntermediateField.mem_adjoin_simple_iff ℚ _).mpr ⟨P, 1, by simp⟩
    have hv₀_memM : v₀ ∈ M :=
      add_mem (algebraMap_mem M (p / 2)) (pow_mem hα_memM 2)
    have hβ_memM : β ∈ M := by
      have : β = γ * v₀⁻¹ := by
        dsimp [γ]
        rw [mul_assoc, mul_inv_cancel₀ hv₀_ne, mul_one]
      rw [this]
      exact mul_mem hγ_memM (inv_mem hv₀_memM)
    let L := IntermediateField.adjoin ℚ ({α, β} : Set (AlgebraicClosure ℚ))
    have hα_memL : α ∈ L := IntermediateField.subset_adjoin ℚ {α, β} (by simp)
    have hβ_memL : β ∈ L := IntermediateField.subset_adjoin ℚ {α, β} (by simp)
    have hγ_memL : γ ∈ L :=
      mul_mem hβ_memL (add_mem (algebraMap_mem L (p / 2)) (pow_mem hα_memL 2))
    have hα_int : IsIntegral ℚ α := ⟨f, hf_mon, hα⟩
    have hβ_int : IsIntegral ℚ β := ⟨g, hg_mon, hβ⟩
    have hγ_int : IsIntegral ℚ γ :=
      hβ_int.mul (isIntegral_algebraMap.add (hα_int.pow 2))
    have hdeg_γ := quadratic_extension_degree_of_not_mem α β c hα_int hβ_sq hmem γ hγ_int
      hγ_memL hα_memM hβ_memM
    have hdeg_goal : (minpoly ℚ γ).natDegree = f.natDegree * P.natDegree := by
      rw [hmin_α] at hdeg_γ
      rw [hdeg_γ, hP_deg]
    obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf_irr α β γ P (by omega) hα hβ hγP
      hdeg_goal hβ_memM
    exact ⟨P, Q, by omega, hirr, hdvd⟩

lemma lift_depressed_cert {f g : ℚ[X]} (sf sg : ℚ)
    (hcert : ∃ P Q : ℚ[X], 0 < P.natDegree ∧
      Irreducible ((f.comp (X + C sf)).comp P) ∧
      (f.comp (X + C sf)).comp P ∣ (g.comp (X + C sg)).comp Q) :
    ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f.comp P) ∧ f.comp P ∣ g.comp Q := by
  obtain ⟨P', Q', hP', hirr', hdvd'⟩ := hcert
  refine ⟨P' + C sf, Q' + C sg, ?_, ?_, ?_⟩
  · rw [natDegree_add_C]
    exact hP'
  · have heq : f.comp (P' + C sf) = (f.comp (X + C sf)).comp P' := by
      rw [comp_assoc, add_comp, X_comp, C_comp]
    rw [heq]
    exact hirr'
  · have heq1 : f.comp (P' + C sf) = (f.comp (X + C sf)).comp P' := by
      rw [comp_assoc, add_comp, X_comp, C_comp]
    have heq2 : g.comp (Q' + C sg) = (g.comp (X + C sg)).comp Q' := by
      rw [comp_assoc, add_comp, X_comp, C_comp]
    rw [heq1, heq2]
    exact hdvd'

theorem main : H1 → H2 → H3 → OMA.R_mo_218298_R1.H1 := by
  intro h1 h2 h3 f g hf_mon hf_irr hg_mon hg_irr
  have hfd_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  have hgd_pos : 0 < g.natDegree := hg_irr.natDegree_pos
  by_cases hfd1 : f.natDegree = 1
  · exact cert_of_natDegree_left_eq_one hf_mon hg_irr hfd1
  by_cases hgd1 : g.natDegree = 1
  · exact cert_of_natDegree_right_eq_one hf_irr hg_mon hgd1
  have hfd2 : 2 ≤ f.natDegree := by omega
  have hgd2 : 2 ≤ g.natDegree := by omega
  obtain ⟨sf, hf'_mon, hf'_irr, hf'_deg, hf'_dep⟩ := depress_properties hf_mon hf_irr hfd2
  obtain ⟨sg, hg'_mon, hg'_irr, hg'_deg, hg'_dep⟩ := depress_properties hg_mon hg_irr hgd2
  apply lift_depressed_cert sf sg
  let f' := f.comp (X + C sf)
  let g' := g.comp (X + C sg)
  change ∃ P Q : ℚ[X], 0 < P.natDegree ∧ Irreducible (f'.comp P) ∧ f'.comp P ∣ g'.comp Q
  have hf'_deg' : f'.natDegree = f.natDegree := hf'_deg
  have hg'_deg' : g'.natDegree = g.natDegree := hg'_deg
  have hf'_dep' : f'.coeff (f'.natDegree - 1) = 0 := by
    change (f.comp (X + C sf)).coeff (f'.natDegree - 1) = 0
    rw [hf'_deg']
    exact hf'_dep
  have hg'_dep' : g'.coeff (g'.natDegree - 1) = 0 := by
    change (g.comp (X + C sg)).coeff (g'.natDegree - 1) = 0
    rw [hg'_deg']
    exact hg'_dep
  have hf'2 : 2 ≤ f'.natDegree := by omega
  have hg'2 : 2 ≤ g'.natDegree := by omega
  by_cases hg_is2 : g'.natDegree = 2
  · have hgc1 : g'.coeff 1 = 0 := by simpa [hg_is2] using hg'_dep'
    by_cases hf_is2 : f'.natDegree = 2
    · have hfc1 : f'.coeff 1 = 0 := by simpa [hf_is2] using hf'_dep'
      exact cert_of_depressed_quad_quad hf'_mon hf'_irr hg'_mon hg'_irr hf_is2 hg_is2 hfc1 hgc1
    by_cases hf_is3 : f'.natDegree = 3
    · have hfc2 : f'.coeff 2 = 0 := by simpa [hf_is3] using hf'_dep'
      exact cert_of_depressed_cubic_quad hf'_mon hf'_irr hg'_mon hg'_irr hf_is3 hg_is2 hfc2 hgc1
    have hf_ge4 : 4 ≤ f'.natDegree := by omega
    obtain ⟨α, β, γ, P, hP, hα, hβ, hγ, hdeg, hmem⟩ :=
      h2 f' g' hf'_mon hf'_irr hg'_mon hg'_irr hf_ge4 hg_is2 hf'_dep' hgc1
    obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf'_irr α β γ P hP hα hβ hγ hdeg hmem
    exact ⟨P, Q, hP, hirr, hdvd⟩
  · have hg_ge3 : 3 ≤ g'.natDegree := by omega
    by_cases hcase23 : f'.natDegree = 2 ∧ g'.natDegree = 3
    · obtain ⟨hf_is2, hg_is3⟩ := hcase23
      have hfc1 : f'.coeff 1 = 0 := by simpa [hf_is2] using hf'_dep'
      have hgc2 : g'.coeff 2 = 0 := by simpa [hg_is3] using hg'_dep'
      obtain ⟨α, β, γ, P, hP, hα, hβ, hγ, hdeg, hmem⟩ :=
        h1 f' g' hf'_mon hf'_irr hg'_mon hg'_irr hf_is2 hg_is3 hfc1 hgc2
      have hdeg' : (minpoly ℚ γ).natDegree = f'.natDegree * P.natDegree := by
        rw [hf_is2]
        exact hdeg
      obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf'_irr α β γ P hP hα hβ hγ hdeg' hmem
      exact ⟨P, Q, hP, hirr, hdvd⟩
    · have hrem : (3 ≤ f'.natDegree ∧ 3 ≤ g'.natDegree) ∨ (f'.natDegree = 2 ∧ 4 ≤ g'.natDegree) := by
        omega
      obtain ⟨α, β, γ, P, hP, hα, hβ, hγ, hdeg, hmem⟩ :=
        h3 f' g' hf'_mon hf'_irr hg'_mon hg'_irr hf'_dep' hg'_dep' hrem
      obtain ⟨Q, hirr, hdvd⟩ := poly_cert_of_field_preimage hf'_irr α β γ P hP hα hβ hγ hdeg hmem
      exact ⟨P, Q, hP, hirr, hdvd⟩

end OMA.R_mo_218298_R1_H1_R1
