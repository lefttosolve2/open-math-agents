import OMAStatements.S_mo_32426
import Mathlib

open OMA.S_mo_32426 Polynomial
open scoped Classical

private lemma algebraMap_poly_mem_span {k : Type} [Field k] (p : Polynomial k) :
    algebraMap (Polynomial k) (RatFunc k) p ∈ Submodule.span k (Set.range (basisVec k)) := by
  have hrep : p = ∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using p.as_sum_support
  rw [hrep, map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨BasisIdx.poly n, rfl⟩)

private lemma algebraMap_div_pow_irred_mem_span {k : Type} [Field k]
    {f : Polynomial k} (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    ∀ (s : ℕ) (r : Polynomial k),
      algebraMap (Polynomial k) (RatFunc k) r /
        (algebraMap (Polynomial k) (RatFunc k) f) ^ s ∈
        Submodule.span k (Set.range (basisVec k)) := by
  intro s
  induction s with
  | zero =>
    intro r
    simpa using algebraMap_poly_mem_span r
  | succ s ih =>
    intro r
    have hdiv : r = f * (r /ₘ f) + r %ₘ f := (Polynomial.modByMonic_add_div r f).symm.trans
      (add_comm _ _)
    have hf_ne : (algebraMap (Polynomial k) (RatFunc k) f) ≠ 0 := by
      intro h0
      have := FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h0)
      exact hf_irr.ne_zero this
    have hsplit : algebraMap (Polynomial k) (RatFunc k) r /
        (algebraMap (Polynomial k) (RatFunc k) f) ^ (s + 1) =
        algebraMap (Polynomial k) (RatFunc k) (r /ₘ f) /
          (algebraMap (Polynomial k) (RatFunc k) f) ^ s +
        algebraMap (Polynomial k) (RatFunc k) (r %ₘ f) /
          (algebraMap (Polynomial k) (RatFunc k) f) ^ (s + 1) := by
      conv_lhs => rw [hdiv]
      rw [map_add, map_mul, add_div, pow_succ', mul_div_mul_left _ _ hf_ne]
    rw [hsplit]
    refine Submodule.add_mem _ (ih (r /ₘ f)) ?_
    set rem := r %ₘ f
    have hrep : rem = ∑ m ∈ rem.support, Polynomial.C (rem.coeff m) * Polynomial.X ^ m := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using rem.as_sum_support
    rw [hrep, map_sum, Finset.sum_div]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hrem_ne : rem ≠ 0 := by
      intro h0; simp [h0] at hm
    have hdeg_lt : rem.natDegree < f.natDegree := by
      have hdeg := Polynomial.degree_modByMonic_lt r hf_monic
      rw [Polynomial.degree_eq_natDegree hrem_ne,
          Polynomial.degree_eq_natDegree hf_irr.ne_zero] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
    have hm_lt : m < f.natDegree :=
      lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp m hm) hdeg_lt
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        mul_div_assoc, ← RatFunc.smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨BasisIdx.frac f hf_monic hf_irr s ⟨m, hm_lt⟩, rfl⟩)

private lemma exists_monic_irred_factor {k : Type} [Field k] {q : Polynomial k}
    (hq_monic : q.Monic) (hq_deg : 0 < q.natDegree) :
    ∃ f : Polynomial k, f.Monic ∧ Irreducible f ∧ f ∣ q := by
  have hnotunit : ¬ IsUnit q := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rcases WfDvdMonoid.exists_irreducible_factor hnotunit hq_monic.ne_zero with ⟨f₀, hf₀_irr, hf₀_dvd⟩
  have hlc : f₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf₀_irr.ne_zero
  let u : (Polynomial k)ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 f₀.leadingCoeff⁻¹ (inv_ne_zero hlc))
  let f : Polynomial k := Polynomial.C f₀.leadingCoeff⁻¹ * f₀
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  have hf_assoc : Associated f₀ f := by
    refine ⟨u, ?_⟩
    dsimp [u, f]
    ring
  have hf_irr : Irreducible f := hf_assoc.irreducible hf₀_irr
  have hf_dvd : f ∣ q := (hf_assoc.dvd_iff_dvd_left).mp hf₀_dvd
  exact ⟨f, hf_monic, hf_irr, hf_dvd⟩

private lemma split_pow_factor {k : Type} [Field k] {f : Polynomial k}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    ∀ (d : ℕ) (q : Polynomial k), q.natDegree ≤ d → q ≠ 0 →
      ∃ (s : ℕ) (q₁ : Polynomial k), q = f ^ s * q₁ ∧ ¬ f ∣ q₁ ∧ q₁ ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro q hdeg hq0
    have hf_deg : 0 < f.natDegree := by
      by_contra h0
      have h0' : f.natDegree = 0 := by omega
      have h1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic h0'
      rw [h1] at hf_irr
      exact hf_irr.not_isUnit isUnit_one
    have hndvd : ¬ f ∣ q := fun hdvd => by
      have := Polynomial.natDegree_le_of_dvd hdvd hq0
      omega
    exact ⟨0, q, by simp, hndvd, hq0⟩
  | succ d ih =>
    intro q hdeg hq0
    by_cases hdvd : f ∣ q
    · rcases hdvd with ⟨q', rfl⟩
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
      have hf_deg : 0 < f.natDegree := by
        by_contra h0
        have h0' : f.natDegree = 0 := by omega
        have h1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic h0'
        rw [h1] at hf_irr
        exact hf_irr.not_isUnit isUnit_one
      have hdeg_q' : q'.natDegree ≤ d := by
        rw [Polynomial.natDegree_mul hf_irr.ne_zero hq'0] at hdeg
        omega
      rcases ih q' hdeg_q' hq'0 with ⟨s, q₁, hq'eq, hndvd, hq₁0⟩
      refine ⟨s + 1, q₁, ?_, hndvd, hq₁0⟩
      rw [hq'eq, pow_succ']
      ring
    · exact ⟨0, q, by simp, hdvd, hq0⟩

private lemma algebraMap_div_mem_span {k : Type} [Field k] :
    ∀ (d : ℕ) (p q : Polynomial k), q.natDegree ≤ d → q ≠ 0 →
      algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q ∈
        Submodule.span k (Set.range (basisVec k)) := by
  intro d
  induction d with
  | zero =>
    intro p q hdeg hq0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hqC
      exact hq0 hqC
    have hrat : algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q =
        (q.coeff 0)⁻¹ • algebraMap (Polynomial k) (RatFunc k) p := by
      rw [hqC, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul, div_eq_mul_inv, mul_comm, ← map_inv₀,
        Polynomial.coeff_C_zero]
    rw [hrat]
    exact Submodule.smul_mem _ _ (algebraMap_poly_mem_span p)
  | succ d ih =>
    intro p q hdeg hq0
    by_cases hdeg0 : q.natDegree = 0
    · have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : q.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hqC
        exact hq0 hqC
      have hrat : algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q =
          (q.coeff 0)⁻¹ • algebraMap (Polynomial k) (RatFunc k) p := by
        rw [hqC, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul, div_eq_mul_inv, mul_comm, ← map_inv₀,
        Polynomial.coeff_C_zero]
      rw [hrat]
      exact Submodule.smul_mem _ _ (algebraMap_poly_mem_span p)
    · have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
      let qm : Polynomial k := Polynomial.C q.leadingCoeff⁻¹ * q
      have hqm_monic : qm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ hlc
      have hqm_deg : qm.natDegree = q.natDegree := by
        dsimp [qm]
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
      have hrat_scale : algebraMap (Polynomial k) (RatFunc k) p /
          algebraMap (Polynomial k) (RatFunc k) q =
          q.leadingCoeff⁻¹ • (algebraMap (Polynomial k) (RatFunc k) p /
            algebraMap (Polynomial k) (RatFunc k) qm) := by
        dsimp [qm]
        rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
        have hCne : RatFunc.C q.leadingCoeff⁻¹ ≠ 0 := by
          intro h0
          exact inv_ne_zero hlc (RatFunc.C_injective (by simpa using h0))
        rw [mul_div_assoc', mul_div_mul_left _ _ hCne]
      rw [hrat_scale]
      refine Submodule.smul_mem _ _ ?_
      rcases exists_monic_irred_factor hqm_monic (by omega) with ⟨f, hf_monic, hf_irr, hf_dvd⟩
      rcases split_pow_factor hf_monic hf_irr qm.natDegree qm le_rfl hqm_monic.ne_zero with
        ⟨s, q₁, hqm_eq, hndvd, hq₁0⟩
      have hs_pos : 0 < s := by
        by_contra hs0
        have hs0' : s = 0 := by omega
        rw [hs0', pow_zero, one_mul] at hqm_eq
        rw [hqm_eq] at hf_dvd
        exact hndvd hf_dvd
      have hcop : IsCoprime (f ^ s) q₁ :=
        (hf_irr.coprime_iff_not_dvd.mpr hndvd).pow_left
      rcases hcop with ⟨u, v, huv⟩
      have hfs_ne : (algebraMap (Polynomial k) (RatFunc k) f) ^ s ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have := FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h0)
        exact hf_irr.ne_zero this
      have hq₁_ne : algebraMap (Polynomial k) (RatFunc k) q₁ ≠ 0 := by
        intro h0
        have := FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h0)
        exact hq₁0 this
      have hsplit : algebraMap (Polynomial k) (RatFunc k) p /
          algebraMap (Polynomial k) (RatFunc k) qm =
          algebraMap (Polynomial k) (RatFunc k) (p * u) /
            algebraMap (Polynomial k) (RatFunc k) q₁ +
          algebraMap (Polynomial k) (RatFunc k) (p * v) /
            (algebraMap (Polynomial k) (RatFunc k) f) ^ s := by
        rw [hqm_eq, map_mul, map_pow]
        have huv' : algebraMap (Polynomial k) (RatFunc k) u *
            (algebraMap (Polynomial k) (RatFunc k) f) ^ s +
            algebraMap (Polynomial k) (RatFunc k) v *
            algebraMap (Polynomial k) (RatFunc k) q₁ = 1 := by
          have := congrArg (algebraMap (Polynomial k) (RatFunc k)) huv
          simpa [map_add, map_mul, map_pow, map_one] using this
        rw [map_mul, map_mul]
        field_simp [hfs_ne, hq₁_ne]
        linear_combination -(algebraMap (Polynomial k) (RatFunc k) p) * huv'
      rw [hsplit]
      refine Submodule.add_mem _ ?_ (algebraMap_div_pow_irred_mem_span hf_monic hf_irr s (p * v))
      have hf_deg : 0 < f.natDegree := by
        by_contra h0
        have h0' : f.natDegree = 0 := by omega
        have h1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic h0'
        rw [h1] at hf_irr
        exact hf_irr.not_isUnit isUnit_one
      have hq₁_deg : q₁.natDegree ≤ d := by
        have hdeg_eq : qm.natDegree = (f ^ s).natDegree + q₁.natDegree := by
          rw [hqm_eq, Polynomial.natDegree_mul (pow_ne_zero s hf_irr.ne_zero) hq₁0]
        have hpow_deg : (f ^ s).natDegree = s * f.natDegree := Polynomial.natDegree_pow f s
        have hpos : 0 < s * f.natDegree := Nat.mul_pos hs_pos hf_deg
        omega
      exact ih (p * u) q₁ hq₁_deg hq₁0

private lemma span_eq_top {k : Type} [Field k] :
    Submodule.span k (Set.range (basisVec k)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact algebraMap_div_mem_span (RatFunc.denom x).natDegree (RatFunc.num x) (RatFunc.denom x)
    le_rfl (RatFunc.denom_ne_zero x)

private lemma monic_irred_dvd_iff_eq {k : Type} [Field k] {f g : Polynomial k}
    (hf_m : f.Monic) (hf_i : Irreducible f) (hg_m : g.Monic) (hg_i : Irreducible g) :
    f ∣ g ↔ f = g := by
  constructor
  · intro hdvd
    rcases hdvd with ⟨u, hgu⟩
    have hu_unit : IsUnit u := (hg_i.isUnit_or_isUnit hgu).resolve_left hf_i.not_isUnit
    have hdeg0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlc : (f * u).leadingCoeff = 1 := by rw [← hgu]; exact hg_m
    rw [Polynomial.leadingCoeff_mul, hf_m.leadingCoeff, one_mul, huC, Polynomial.leadingCoeff_C] at hlc
    rw [huC, hlc, map_one, mul_one] at hgu
    exact hgu.symm
  · rintro rfl; exact dvd_rfl

private lemma linearIndependent_basisVec {k : Type} [Field k] :
    LinearIndependent k (basisVec k) := by
  rw [linearIndependent_iff']
  intro t c hsum
  let P : Polynomial k :=
    ∑ i ∈ t, match i with
      | .poly n => Polynomial.C (c i) * Polynomial.X ^ n
      | .frac _ _ _ _ _ => 0
  let R (f : Polynomial k) (s : ℕ) : Polynomial k :=
    ∑ i ∈ t, match i with
      | .poly _ => 0
      | .frac g _ _ s' m => if g = f ∧ s' = s then Polynomial.C (c i) * Polynomial.X ^ (m : ℕ) else 0
  have hR_deg : ∀ f s, R f s ≠ 0 → (R f s).natDegree < f.natDegree := by
    intro f s hne
    have hlt : (R f s).degree < (f.natDegree : WithBot ℕ) := by
      dsimp only [R]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le t _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i _
      cases i with
      | poly n => simp
      | frac g _ _ s' m =>
        dsimp only
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          calc
            (Polynomial.C (c _) * Polynomial.X ^ (m : ℕ)).degree
                ≤ (Polynomial.C (c _)).degree + (Polynomial.X ^ (m : ℕ)).degree :=
                  Polynomial.degree_mul_le _ _
            _ ≤ 0 + (m : ℕ) := by
                  gcongr
                  · exact Polynomial.degree_C_le
                  · rw [Polynomial.degree_X_pow]
            _ = (m : ℕ) := zero_add _
            _ < (g.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr m.2
        · simp
    rw [Polynomial.degree_eq_natDegree hne] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  let S_pair : Finset (Polynomial k × ℕ) :=
    t.biUnion fun i => match i with
      | .poly _ => ∅
      | .frac g _ _ s _ => {(g, s)}
  have hsum_grouped :
      algebraMap (Polynomial k) (RatFunc k) P +
        ∑ p ∈ S_pair, algebraMap (Polynomial k) (RatFunc k) (R p.1 p.2) /
          (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1) = 0 := by
    have hP_eq : algebraMap (Polynomial k) (RatFunc k) P =
        ∑ i ∈ t, match i with
          | .poly n => c i • basisVec k i
          | .frac _ _ _ _ _ => 0 := by
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | poly n =>
        simp [basisVec, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          RatFunc.smul_eq_C_mul]
      | frac _ _ _ _ _ => simp
    have hF_eq : (∑ p ∈ S_pair, algebraMap (Polynomial k) (RatFunc k) (R p.1 p.2) /
          (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1)) =
        ∑ i ∈ t, match i with
          | .poly _ => 0
          | .frac _ _ _ _ _ => c i • basisVec k i := by
      have hterm : ∀ p ∈ S_pair,
          algebraMap (Polynomial k) (RatFunc k) (R p.1 p.2) /
            (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1) =
          ∑ i ∈ t, match i with
            | .poly _ => 0
            | .frac g _ _ s' _ =>
              if g = p.1 ∧ s' = p.2 then c i • basisVec k i else 0 := by
        intro p _
        dsimp only [R]
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases i with
        | poly _ => simp
        | frac g _ _ s' m =>
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩
            simp [basisVec, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
              mul_div_assoc, RatFunc.smul_eq_C_mul]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      cases i with
      | poly _ => simp
      | frac g hm hi' s' m =>
        have hmem : (g, s') ∈ S_pair := Finset.mem_biUnion.mpr ⟨_, hi, Finset.mem_singleton_self _⟩
        rw [Finset.sum_eq_single (g, s')]
        · simp
        · intro p _ hpne
          have : ¬ (g = p.1 ∧ s' = p.2) := fun ⟨h1, h2⟩ => hpne (Prod.ext h1.symm h2.symm)
          simp [this]
        · intro hnot; exact absurd hmem hnot
    rw [hP_eq, hF_eq, ← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ t,
        (match i with | .poly _ => c i • basisVec k i | .frac _ _ _ _ _ => 0) +
        (match i with | .poly _ => 0 | .frac _ _ _ _ _ => c i • basisVec k i) =
        c i • basisVec k i := by
      intro i _; cases i <;> simp
    rw [Finset.sum_congr rfl hcomb]
    exact hsum
  have hS_pair_prop : ∀ p ∈ S_pair, p.1.Monic ∧ Irreducible p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    cases i with
    | poly _ => simp at hi
    | frac g hm hirr s _ =>
      have heq := Finset.mem_singleton.mp hi
      subst heq
      exact ⟨hm, hirr⟩
  have hR_zero : ∀ p ∈ S_pair, R p.1 p.2 = 0 := by
    by_contra hex
    push Not at hex
    rcases hex with ⟨⟨f, s₀⟩, hp₀, hRne⟩
    have hf_prop := hS_pair_prop (f, s₀) hp₀
    have hf_monic : f.Monic := hf_prop.1
    have hf_irr : Irreducible f := hf_prop.2
    let sf_set : Finset ℕ := (S_pair.filter (fun p => p.1 = f ∧ R p.1 p.2 ≠ 0)).image Prod.snd
    have hsf_nonempty : sf_set.Nonempty :=
      ⟨s₀, Finset.mem_image.mpr ⟨(f, s₀), Finset.mem_filter.mpr ⟨hp₀, rfl, hRne⟩, rfl⟩⟩
    let smax : ℕ := sf_set.max' hsf_nonempty
    have hsmax_mem : smax ∈ sf_set := Finset.max'_mem sf_set hsf_nonempty
    have hsmax_pair : (f, smax) ∈ S_pair ∧ R f smax ≠ 0 := by
      rcases Finset.mem_image.mp hsmax_mem with ⟨⟨g, s⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hp, rfl, hne⟩
      exact ⟨hp, hne⟩
    have hsmax_le : ∀ s, (f, s) ∈ S_pair → R f s ≠ 0 → s ≤ smax := by
      intro s hp hne
      exact Finset.le_max' sf_set s
        (Finset.mem_image.mpr ⟨(f, s), Finset.mem_filter.mpr ⟨hp, rfl, hne⟩, rfl⟩)
    let S_other : Finset (Polynomial k × ℕ) := S_pair.filter (fun p => p.1 ≠ f)
    let Q : Polynomial k := ∏ p ∈ S_other, p.1 ^ (p.2 + 1)
    have hf_ndvd_Q : ¬ f ∣ Q := by
      intro hdvd
      have hf_prime : Prime f := hf_irr.prime
      rcases hf_prime.dvd_finset_prod_iff.mp hdvd with ⟨p, hp_other, hdvd_pow⟩
      have hdvd_p : f ∣ p.1 := hf_prime.dvd_of_dvd_pow hdvd_pow
      have hp_pair : p ∈ S_pair := (Finset.mem_filter.mp hp_other).1
      have hp_ne : p.1 ≠ f := (Finset.mem_filter.mp hp_other).2
      have hp_prop := hS_pair_prop p hp_pair
      have hfeq : f = p.1 := (monic_irred_dvd_iff_eq hf_monic hf_irr hp_prop.1 hp_prop.2).mp hdvd_p
      exact hp_ne hfeq.symm
    let polyTerm (p : Polynomial k × ℕ) : Polynomial k :=
      if h : p.1 = f then
        if hR0 : R p.1 p.2 = 0 then 0 else R p.1 p.2 * f ^ (smax - p.2) * Q
      else
        R p.1 p.2 * f ^ (smax + 1) * (∏ q ∈ S_other.erase p, q.1 ^ (q.2 + 1))
    have hclear : ∀ p ∈ S_pair,
        algebraMap (Polynomial k) (RatFunc k) (f ^ (smax + 1) * Q) *
          (algebraMap (Polynomial k) (RatFunc k) (R p.1 p.2) /
            (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1)) =
        algebraMap (Polynomial k) (RatFunc k) (polyTerm p) := by
      intro p hp
      have hp_ne : algebraMap (Polynomial k) (RatFunc k) p.1 ≠ 0 := by
        intro h0
        have := FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h0)
        exact (hS_pair_prop p hp).2.ne_zero this
      dsimp only [polyTerm]
      split_ifs with hpf hR0
      · rw [hR0, map_zero, zero_div, mul_zero]
      · have hle : p.2 ≤ smax := hsmax_le p.2 (by rwa [← hpf]) (by rwa [← hpf])
        have hexp : smax + 1 = (smax - p.2) + (p.2 + 1) := by omega
        rw [hpf, hexp, pow_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
        have hfp_ne : (algebraMap (Polynomial k) (RatFunc k) f) ^ (p.2 + 1) ≠ 0 := by
          rw [← hpf]; exact pow_ne_zero _ hp_ne
        field_simp [hfp_ne]
      · have hp_other : p ∈ S_other := Finset.mem_filter.mpr ⟨hp, hpf⟩
        have hQ_eq : Q = p.1 ^ (p.2 + 1) * ∏ q ∈ S_other.erase p, q.1 ^ (q.2 + 1) :=
          (Finset.mul_prod_erase S_other (fun q => q.1 ^ (q.2 + 1)) hp_other).symm
        rw [hQ_eq]
        simp only [map_mul, map_pow]
        have hpp_ne : (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1) ≠ 0 :=
          pow_ne_zero _ hp_ne
        field_simp [hpp_ne]
    have hmul0 := congrArg (algebraMap (Polynomial k) (RatFunc k) (f ^ (smax + 1) * Q) * ·) hsum_grouped
    rw [mul_zero, mul_add, Finset.mul_sum, ← map_mul, Finset.sum_congr rfl hclear,
        ← map_sum, ← map_add] at hmul0
    have hpoly0 : f ^ (smax + 1) * Q * P + ∑ p ∈ S_pair, polyTerm p = 0 :=
      FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using hmul0)
    have hdvd_other : ∀ p ∈ S_pair.erase (f, smax), f ∣ polyTerm p := by
      intro p hp
      have hp_pair : p ∈ S_pair := Finset.mem_of_mem_erase hp
      have hp_ne : p ≠ (f, smax) := Finset.ne_of_mem_erase hp
      dsimp only [polyTerm]
      split_ifs with hpf hR0
      · exact dvd_zero f
      · have hle : p.2 ≤ smax := hsmax_le p.2 (by rwa [← hpf]) (by rwa [← hpf])
        have hlt : p.2 < smax := by
          by_contra hge
          have heq : p.2 = smax := by omega
          exact hp_ne (Prod.ext hpf heq)
        have hpow : f ∣ f ^ (smax - p.2) := dvd_pow_self f (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
      · have hpow : f ∣ f ^ (smax + 1) := dvd_pow_self f (Nat.succ_ne_zero _)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
    have hsum_split : ∑ p ∈ S_pair, polyTerm p =
        polyTerm (f, smax) + ∑ p ∈ S_pair.erase (f, smax), polyTerm p :=
      (Finset.add_sum_erase S_pair polyTerm hsmax_pair.1).symm
    have hmain_term : polyTerm (f, smax) = R f smax * Q := by
      dsimp only [polyTerm]
      simp [hsmax_pair.2]
    rw [hsum_split, hmain_term] at hpoly0
    have hdvd_first : f ∣ f ^ (smax + 1) * Q * P :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self f (Nat.succ_ne_zero _)) _) _
    have hdvd_rest : f ∣ ∑ p ∈ S_pair.erase (f, smax), polyTerm p :=
      Finset.dvd_sum hdvd_other
    have hdvd_RQ : f ∣ R f smax * Q := by
      have heq : R f smax * Q = -(f ^ (smax + 1) * Q * P + ∑ p ∈ S_pair.erase (f, smax), polyTerm p) := by
        linear_combination hpoly0
      rw [heq]
      exact (dvd_add hdvd_first hdvd_rest).neg_right
    have hdvd_R : f ∣ R f smax :=
      (hf_irr.prime.dvd_mul.mp hdvd_RQ).resolve_right hf_ndvd_Q
    have hdeg_ge : f.natDegree ≤ (R f smax).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_R hsmax_pair.2
    have hdeg_lt : (R f smax).natDegree < f.natDegree := hR_deg f smax hsmax_pair.2
    omega
  have hP_zero : P = 0 := by
    have hF0 : (∑ p ∈ S_pair, algebraMap (Polynomial k) (RatFunc k) (R p.1 p.2) /
        (algebraMap (Polynomial k) (RatFunc k) p.1) ^ (p.2 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [hR_zero p hp, map_zero, zero_div]
    rw [hF0, add_zero] at hsum_grouped
    exact FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using hsum_grouped)
  intro i hi
  cases i with
  | poly n =>
    have hcoeff := congrArg (fun p : Polynomial k => p.coeff n) hP_zero
    dsimp only [P] at hcoeff
    rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hcoeff
    rw [Finset.sum_eq_single (BasisIdx.poly n)] at hcoeff
    · simpa using hcoeff
    · intro j _ hjne
      cases j with
      | poly n' =>
        have hn : n' ≠ n := fun h => hjne (congrArg BasisIdx.poly h)
        simp [Polynomial.coeff_C_mul_X_pow, hn]
      | frac _ _ _ _ _ => simp
    · intro hnot; exact absurd hi hnot
  | frac f hm hirr s m =>
    have hp : (f, s) ∈ S_pair := Finset.mem_biUnion.mpr ⟨_, hi, Finset.mem_singleton_self _⟩
    have hcoeff := congrArg (fun p : Polynomial k => p.coeff (m : ℕ)) (hR_zero (f, s) hp)
    dsimp only [R] at hcoeff
    rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hcoeff
    rw [Finset.sum_eq_single (BasisIdx.frac f hm hirr s m)] at hcoeff
    · simpa using hcoeff
    · intro j _ hjne
      cases j with
      | poly _ => simp
      | frac g hm' hirr' s' m' =>
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          have hmne : (m' : ℕ) ≠ (m : ℕ) := fun heq => hjne (by
            have : m' = m := Fin.ext heq
            subst this; rfl)
          simp [Polynomial.coeff_C_mul_X_pow, hmne]
        · simp
    · intro hnot; exact absurd hi hnot

theorem OMA.solution : type_of% @OMA.S_mo_32426.main := by
  intro k _
  exact ⟨linearIndependent_basisVec, span_eq_top⟩
