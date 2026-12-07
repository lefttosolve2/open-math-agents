import OMAStatements.S_mo_81133

/-!
# Proof of `OMA.S_mo_81133.main`

We prove the explicit formula for the Hilbert symbol $(a, b)_F$ over any finite unramified
extension $F$ of $\mathbb{Q}_2$ (given by a complete discrete valuation ring `O` with uniformizer
`2`, finite residue field `k`, and fraction field `F`):
1. Quadratic Hensel lemma (`hensel_quad`): using `IsAdicComplete`, any $a t^2 + t + c = 0$ with
   $2 \mid (a t_0^2 + t_0 + c)$ lifts to an exact root in `O`.
2. Finite-field Frobenius & Artin–Schreier (`artin_schreier_trace_eq_zero`): over a finite field
   `k` of characteristic `2`, $y \mapsto y^2$ is bijective and $\operatorname{Tr}_{k/\mathbb{F}_2}(x) = 0$
   iff $x = y^2 + y$ for some $y \in k$.
3. Existence of unramified decompositions (`exists_unramifiedDecomp`) and scaling invariance of
   `hilbertSymbol` reduce general $(a, b)$ to the parity cases $(m \bmod 2, n \bmod 2) \in \{0,1\}^2$,
   each solved by primitive reduction mod 2/4, `artin_schreier_trace_eq_zero`, and `hensel_quad`.
-/

namespace OMA.P_mo_81133

open OMA.S_mo_81133

section Helpers

/-- Every discrete valuation ring `O` with irreducible `2` has residue field of characteristic `2`. -/
lemma residueField_charP_two (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h2 : Irreducible (2 : O)) :
    CharP (IsLocalRing.ResidueField O) 2 := by
  have h2_mem : (2 : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer (2 : O)).mp h2]
    exact Ideal.subset_span rfl
  have h2_res : IsLocalRing.residue O (2 : O) = 0 :=
    (IsLocalRing.residue_eq_zero_iff (2 : O)).mpr h2_mem
  have h2f : (2 : IsLocalRing.ResidueField O) = 0 := by
    simpa only [map_ofNat] using h2_res
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hcast : (n : IsLocalRing.ResidueField O) =
          (2 : IsLocalRing.ResidueField O) * ((n / 2 : ℕ) : IsLocalRing.ResidueField O) + 1 := by
        calc
          (n : IsLocalRing.ResidueField O)
              = ((2 * (n / 2) + n % 2 : ℕ) : IsLocalRing.ResidueField O) := by rw [← hdiv]
          _ = 2 * ((n / 2 : ℕ) : IsLocalRing.ResidueField O) + 1 := by
              rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [h2f, zero_mul, zero_add] at hcast
      rw [hcast] at hn
      exact one_ne_zero hn
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, h2f, zero_mul]

lemma maxIdeal_eq_span_two {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h2 : Irreducible (2 : O)) :
    IsLocalRing.maximalIdeal O = Ideal.span {(2 : O)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (2 : O)).mp h2

lemma two_dvd_iff_residue_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h2 : Irreducible (2 : O)) (x : O) :
    (2 : O) ∣ x ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, maxIdeal_eq_span_two h2, Ideal.mem_span_singleton]

lemma two_pow_dvd_iff_mem_smul {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h2 : Irreducible (2 : O)) (n : ℕ) (x : O) :
    (2 : O) ^ n ∣ x ↔ x ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O O)) := by
  rw [maxIdeal_eq_span_two h2, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- Unified quadratic Hensel lemma: if `2 ∣ (a * t₀ ^ 2 + t₀ + c)`, then `∃ t, a * t ^ 2 + t + c = 0`. -/
lemma hensel_quad {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (h2 : Irreducible (2 : O)) (a c t₀ : O)
    (hinit : (2 : O) ∣ a * t₀ ^ 2 + t₀ + c) :
    ∃ t : O, a * t ^ 2 + t + c = 0 := by
  let f : O → O := fun t => a * t ^ 2 + t + c
  let seq : ℕ → O := Nat.rec t₀ (fun _ t => t - f t)
  have hstep : ∀ t : O, f (t - f t) = f t * (a * f t - 2 * a * t) := by
    intro t
    simp only [f]
    ring
  have hf_dvd : ∀ n : ℕ, (2 : O) ^ (n + 1) ∣ f (seq n) := by
    intro n
    induction n with
    | zero => simpa [seq, f] using hinit
    | succ n ih =>
      change (2 : O) ^ (n + 1 + 1) ∣ f (seq n - f (seq n))
      rw [hstep (seq n), pow_succ]
      have hdvd2 : (2 : O) ∣ a * f (seq n) - 2 * a * seq n := by
        have h1 : (2 : O) ∣ f (seq n) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ih
        rcases h1 with ⟨q, hq⟩
        refine ⟨a * q - a * seq n, ?_⟩
        rw [hq]
        ring
      exact mul_dvd_mul ih hdvd2
  have hcauchy_step : ∀ n : ℕ, (2 : O) ^ n ∣ seq n - seq (n + 1) := by
    intro n
    have hsub : seq n - seq (n + 1) = f (seq n) := by
      change seq n - (seq n - f (seq n)) = f (seq n)
      ring
    rw [hsub]
    exact dvd_trans (pow_dvd_pow (2 : O) (Nat.le_succ n)) (hf_dvd n)
  have hcauchy :
      ∀ {m n : ℕ}, m ≤ n →
        seq m ≡ seq n [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))] := by
    intro m n hmn
    rw [SModEq.sub_mem, ← two_pow_dvd_iff_mem_smul h2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_add_right m k)
      have h2' : (2 : O) ^ m ∣ seq (m + k) - seq (m + (k + 1)) :=
        dvd_trans (pow_dvd_pow (2 : O) (Nat.le_add_right m k)) (hcauchy_step (m + k))
      have heq : seq m - seq (m + (k + 1)) =
          (seq m - seq (m + k)) + (seq (m + k) - seq (m + (k + 1))) := by ring
      rw [heq]
      exact dvd_add h1 h2'
  obtain ⟨L, hL⟩ := IsAdicComplete.toIsPrecomplete.prec hcauchy
  refine ⟨L, ?_⟩
  apply (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O) O).haus
  intro n
  rw [SModEq.zero, ← two_pow_dvd_iff_mem_smul h2]
  have hdiff_L : (2 : O) ^ n ∣ L - seq n := by
    have hs := SModEq.sub_mem.mp (hL n)
    rw [← two_pow_dvd_iff_mem_smul h2] at hs
    exact dvd_neg.mp (by simpa using hs)
  have hf_diff : (2 : O) ^ n ∣ f L - f (seq n) := by
    have hfac : f L - f (seq n) = (L - seq n) * (a * (L + seq n) + 1) := by
      simp only [f]; ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hdiff_L _
  have hf_seq : (2 : O) ^ n ∣ f (seq n) :=
    dvd_trans (pow_dvd_pow (2 : O) (Nat.le_succ n)) (hf_dvd n)
  have heq : f L = (f L - f (seq n)) + f (seq n) := by ring
  change (2 : O) ^ n ∣ f L
  rw [heq]
  exact dvd_add hf_diff hf_seq

lemma charTwo_add_sq {k : Type*} [Field k] [CharP k 2] (a b : k) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  calc
    (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

lemma charTwo_neg_eq {k : Type*} [Field k] [CharP k 2] (a : k) : -a = a := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have h : a + a = 0 := by
    calc
      a + a = 2 * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact neg_eq_iff_add_eq_zero.mpr h

lemma charTwo_sub_eq_add {k : Type*} [Field k] [CharP k 2] (a b : k) : a - b = a + b := by
  rw [sub_eq_add_neg, charTwo_neg_eq]

lemma sq_bijective_of_finite_charTwo {k : Type*} [Field k] [Finite k] [CharP k 2] :
    Function.Bijective (fun z : k => z ^ 2) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro a b hab
  have hab' : a ^ 2 = b ^ 2 := hab
  have h0 : (a + b) ^ 2 = 0 := by
    rw [charTwo_add_sq, hab', ← charTwo_sub_eq_add, sub_self]
  have hab0 : a + b = 0 := sq_eq_zero_iff.mp h0
  have ha : a = -b := eq_neg_of_add_eq_zero_left hab0
  rwa [charTwo_neg_eq] at ha

lemma residue_sq_surjective {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)]
    (h2 : Irreducible (2 : O)) (y : IsLocalRing.ResidueField O) :
    ∃ x : O, IsLocalRing.residue O (x ^ 2) = y := by
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  obtain ⟨z, rfl⟩ := sq_bijective_of_finite_charTwo.surjective y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, by rw [map_pow]⟩

/-- Artin–Schreier trace theorem over a finite field `k` of characteristic 2. -/
lemma artin_schreier_trace_eq_zero {k : Type*} [Field k] [Finite k] [CharP k 2] :
    letI : Algebra (ZMod 2) k := ZMod.algebra k 2
    ∀ x : k, Algebra.trace (ZMod 2) k x = 0 ↔ ∃ y : k, y ^ 2 + y = x := by
  let _ : Algebra (ZMod 2) k := ZMod.algebra k 2
  have _ : Module.Finite (ZMod 2) k := Module.Finite.of_finite
  have _ : PerfectField (ZMod 2) := PerfectField.ofFinite
  have _ : Algebra.IsAlgebraic (ZMod 2) k := Algebra.IsAlgebraic.of_finite (ZMod 2) k
  have _ : Algebra.IsSeparable (ZMod 2) k := inferInstance
  let wp : k →ₗ[ZMod 2] k :=
    { toFun := fun y => y ^ 2 + y
      map_add' := fun a b => by
        rw [charTwo_add_sq]; ring
      map_smul' := fun c a => by
        change (c • a) ^ 2 + c • a = c • (a ^ 2 + a)
        have hc : c ^ 2 = c := by fin_cases c <;> rfl
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hc]
        ring }
  let Fmap : k →ₗ[ZMod 2] k :=
    { toFun := fun y => y ^ 2
      map_add' := charTwo_add_sq
      map_smul' := fun c a => by
        change (c • a) ^ 2 = c • a ^ 2
        have hc : c ^ 2 = c := by fin_cases c <;> rfl
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hc] }
  let Feq : k ≃ₗ[ZMod 2] k := LinearEquiv.ofBijective Fmap sq_bijective_of_finite_charTwo
  have htrace_sq : ∀ y : k, Algebra.trace (ZMod 2) k (y ^ 2) = Algebra.trace (ZMod 2) k y := by
    intro y
    have hconj : Feq.conj (Algebra.lmul (ZMod 2) k y) = Algebra.lmul (ZMod 2) k (y ^ 2) := by
      ext z
      change (y * Feq.symm z) ^ 2 = y ^ 2 * z
      rw [mul_pow]
      have hz : (Feq.symm z) ^ 2 = z := Feq.apply_symm_apply z
      rw [hz]
    have htr := LinearMap.trace_conj' (Algebra.lmul (ZMod 2) k y) Feq
    change (LinearMap.trace (ZMod 2) k) (Feq.conj (Algebra.lmul (ZMod 2) k y)) =
        Algebra.trace (ZMod 2) k y at htr
    rw [hconj] at htr
    exact htr
  have htrace_wp : ∀ y : k, Algebra.trace (ZMod 2) k (wp y) = 0 := by
    intro y
    change Algebra.trace (ZMod 2) k (y ^ 2 + y) = 0
    rw [map_add, htrace_sq y]
    have hz2 : ∀ t : ZMod 2, t + t = 0 := by decide
    exact hz2 _
  have hle : LinearMap.range wp ≤ LinearMap.ker (Algebra.trace (ZMod 2) k) := by
    rintro x ⟨y, rfl⟩
    exact htrace_wp y
  have hker_wp : LinearMap.ker wp = Submodule.span (ZMod 2) {(1 : k)} := by
    apply le_antisymm
    · intro y hy
      have hy0 : y * (y + 1) = 0 := by
        have h1 : y ^ 2 + y = 0 := hy
        linear_combination h1
      rcases mul_eq_zero.mp hy0 with rfl | h1
      · exact Submodule.zero_mem _
      · have hy1 : y = 1 := by
          have : y = -1 := eq_neg_of_add_eq_zero_left h1
          rwa [charTwo_neg_eq] at this
        rw [hy1]
        exact Submodule.subset_span (Set.mem_singleton 1)
    · rw [Submodule.span_singleton_le_iff_mem]
      change (1 : k) ^ 2 + 1 = 0
      have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
      calc
        (1 : k) ^ 2 + 1 = 2 := by norm_num
        _ = 0 := h2
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker wp) = 1 := by
    rw [hker_wp, finrank_span_singleton (one_ne_zero : (1 : k) ≠ 0)]
  have hfin_wp : Module.finrank (ZMod 2) (LinearMap.range wp) + 1 = Module.finrank (ZMod 2) k := by
    have h := LinearMap.finrank_range_add_finrank_ker wp
    rwa [hfin_ker] at h
  have hsurj_tr : Function.Surjective (Algebra.trace (ZMod 2) k) :=
    Algebra.trace_surjective (ZMod 2) k
  have hrange_tr : LinearMap.range (Algebra.trace (ZMod 2) k) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj_tr
  have hfin_tr : Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) k)) + 1 =
      Module.finrank (ZMod 2) k := by
    have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod 2) k)
    rw [hrange_tr, finrank_top, Module.finrank_self, add_comm] at h
    linarith
  have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range wp) =
      Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) k)) := by
    linarith
  have heq_sub : LinearMap.range wp = LinearMap.ker (Algebra.trace (ZMod 2) k) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  intro x
  rw [← LinearMap.mem_ker, ← heq_sub, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩

end Helpers

section MainProof

lemma two_ne_zero_F {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] (h2 : Irreducible (2 : O)) : (2 : F) ≠ 0 := by
  intro h0
  apply h2.ne_zero
  have h0' : algebraMap O F 2 = algebraMap O F 0 := by
    simpa only [map_ofNat, map_zero] using h0
  exact IsFractionRing.injective O F h0'

lemma exists_unramifiedDecomp {O F : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (h2 : Irreducible (2 : O)) (a : F) (ha : a ≠ 0) :
    ∃ m : ℤ, ∃ u : Oˣ, ∃ r w x₀ s : O, IsUnramifiedDecomp O F a m u r w x₀ s := by
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  obtain ⟨num, den, hden_ne, ha_eq⟩ := IsFractionRing.div_surjective (A := O) a
  have hnum_ne : num ≠ 0 := by
    intro h0
    apply ha
    rw [← ha_eq, h0, map_zero, zero_div]
  have hden_ne0 : (den : O) ≠ 0 := nonZeroDivisors.ne_zero hden_ne
  obtain ⟨e₁, u₁, hnum_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hnum_ne h2
  obtain ⟨e₂, u₂, hden_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden_ne0 h2
  set m : ℤ := (e₁ : ℤ) - (e₂ : ℤ)
  set u : Oˣ := u₁ * u₂⁻¹
  have h2F : (2 : F) ≠ 0 := two_ne_zero_F (O := O) (F := F) h2
  have ha_repr : a = (2 : F) ^ m * algebraMap O F (u : O) := by
    rw [← ha_eq, hnum_eq, hden_eq]
    simp only [map_mul, map_pow, map_ofNat, Units.val_mul, u]
    have h2_inv : ((algebraMap O F (u₂ : O))⁻¹) = algebraMap O F ((u₂⁻¹ : Oˣ) : O) := by
      have hm : algebraMap O F (u₂ : O) * algebraMap O F ((u₂⁻¹ : Oˣ) : O) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      exact (eq_inv_of_mul_eq_one_right hm).symm
    rw [div_eq_mul_inv, mul_inv, ← h2_inv, zpow_sub₀ h2F, zpow_natCast, zpow_natCast]
    ring
  obtain ⟨r, hr_res⟩ := residue_sq_surjective (O := O) h2 (IsLocalRing.residue O (u : O))
  have hr_unit : IsUnit r := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    intro hr0
    have hsq0 : IsLocalRing.residue O (r ^ 2) = 0 := by rw [map_pow, hr0]; simp
    rw [hr_res] at hsq0
    have hu_unit : IsUnit (IsLocalRing.residue O (u : O)) := u.isUnit.map _
    exact hu_unit.ne_zero hsq0
  rcases hr_unit with ⟨ru, rfl⟩
  have hw_dvd : (2 : O) ∣ (u : O) * ((ru⁻¹ : Oˣ) : O) ^ 2 - 1 := by
    rw [two_dvd_iff_residue_eq_zero h2, map_sub, map_mul, map_pow, map_one, ← hr_res, map_pow]
    have hm : IsLocalRing.residue O (ru : O) * IsLocalRing.residue O ((ru⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      IsLocalRing.residue O (ru : O) ^ 2 * IsLocalRing.residue O ((ru⁻¹ : Oˣ) : O) ^ 2 - 1
          = (IsLocalRing.residue O (ru : O) * IsLocalRing.residue O ((ru⁻¹ : Oˣ) : O)) ^ 2 - 1 := by ring
      _ = 1 ^ 2 - 1 := by rw [hm]
      _ = 0 := by ring
  rcases hw_dvd with ⟨w, hw⟩
  have hu_eq : (u : O) = (ru : O) ^ 2 * (1 + 2 * w) := by
    have hmul : (u : O) * ((ru⁻¹ : Oˣ) : O) ^ 2 = 1 + 2 * w := sub_eq_iff_eq_add'.mp hw
    calc
      (u : O) = (u : O) * ((ru : O) * ((ru⁻¹ : Oˣ) : O)) ^ 2 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
      _ = (ru : O) ^ 2 * ((u : O) * ((ru⁻¹ : Oˣ) : O) ^ 2) := by ring
      _ = (ru : O) ^ 2 * (1 + 2 * w) := by rw [hmul]
  obtain ⟨x₀, hx₀⟩ := residue_sq_surjective (O := O) h2 (IsLocalRing.residue O w)
  have hs_dvd : (2 : O) ∣ x₀ ^ 2 + w := by
    rw [two_dvd_iff_residue_eq_zero h2, map_add, hx₀]
    have h2res : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
    calc
      IsLocalRing.residue O w + IsLocalRing.residue O w = 2 * IsLocalRing.residue O w := by ring
      _ = 0 := by rw [h2res, zero_mul]
  rcases hs_dvd with ⟨s, hs⟩
  exact ⟨m, u, ru, w, x₀, s, ha_repr, ru.isUnit, hr_res, hu_eq, hx₀, hs⟩

lemma hilbertSymbol_symm {F : Type*} [Field F] (a b : F) :
    hilbertSymbol F a b = hilbertSymbol F b a := by
  classical
  simp only [hilbertSymbol]
  have heq : (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) ↔
      ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ b * x ^ 2 + a * y ^ 2 = z ^ 2 := by
    constructor <;> rintro ⟨x, y, z, hne, h⟩ <;> exact ⟨y, x, z, by tauto, by rw [add_comm]; exact h⟩
  simp [heq]

lemma hilbertSymbol_sq_mul {F : Type*} [Field F] {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) (a b : F) :
    hilbertSymbol F (c ^ 2 * a) (d ^ 2 * b) = hilbertSymbol F a b := by
  classical
  simp only [hilbertSymbol]
  have heq :
      (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (c ^ 2 * a) * x ^ 2 + (d ^ 2 * b) * y ^ 2 = z ^ 2) ↔
      (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) := by
    constructor
    · rintro ⟨x, y, z, hne, h⟩
      refine ⟨c * x, d * y, z, ?_, ?_⟩
      · rcases hne with hx | hy | hz
        · exact Or.inl (mul_ne_zero hc hx)
        · exact Or.inr (Or.inl (mul_ne_zero hd hy))
        · exact Or.inr (Or.inr hz)
      · linear_combination h
    · rintro ⟨x, y, z, hne, h⟩
      refine ⟨x / c, y / d, z, ?_, ?_⟩
      · rcases hne with hx | hy | hz
        · exact Or.inl (div_ne_zero hx hc)
        · exact Or.inr (Or.inl (div_ne_zero hy hd))
        · exact Or.inr (Or.inr hz)
      · field_simp [hc, hd]
        linear_combination h
  simp [heq]

/-- Any nontrivial solution in `F` to `a₀ * X^2 + b₀ * Y^2 = Z^2` (`a₀, b₀ : O`) scales to a
primitive solution in `O` (not all three divisible by `2`). -/
lemma exists_primitive_solution {O F : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    (h2 : Irreducible (2 : O)) {a₀ b₀ : O}
    (hsol : ∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
      algebraMap O F a₀ * X ^ 2 + algebraMap O F b₀ * Y ^ 2 = Z ^ 2) :
    ∃ X Y Z : O, (¬ (2 : O) ∣ X ∨ ¬ (2 : O) ∣ Y ∨ ¬ (2 : O) ∣ Z) ∧
      a₀ * X ^ 2 + b₀ * Y ^ 2 = Z ^ 2 := by
  classical
  rcases hsol with ⟨X, Y, Z, hne, hEq⟩
  obtain ⟨nx, dx, hdx, hX⟩ := IsFractionRing.div_surjective (A := O) X
  obtain ⟨ny, dy, hdy, hY⟩ := IsFractionRing.div_surjective (A := O) Y
  obtain ⟨nz, dz, hdz, hZ⟩ := IsFractionRing.div_surjective (A := O) Z
  let D : O := (dx : O) * (dy : O) * (dz : O)
  have inj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hdx)
    (nonZeroDivisors.ne_zero hdy)) (nonZeroDivisors.ne_zero hdz)
  have hDF_ne : algebraMap O F D ≠ 0 := fun h0 => hD_ne (inj (by simpa using h0))
  have hdxF : algebraMap O F (dx : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hdx (inj (by simpa using h0))
  have hdyF : algebraMap O F (dy : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hdy (inj (by simpa using h0))
  have hdzF : algebraMap O F (dz : O) ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hdz (inj (by simpa using h0))
  let X₀ : O := nx * (dy : O) * (dz : O)
  let Y₀ : O := (dx : O) * ny * (dz : O)
  let Z₀ : O := (dx : O) * (dy : O) * nz
  have hX0 : algebraMap O F X₀ = algebraMap O F D * X := by
    rw [← hX]; simp only [X₀, D, map_mul]; field_simp
  have hY0 : algebraMap O F Y₀ = algebraMap O F D * Y := by
    rw [← hY]; simp only [Y₀, D, map_mul]; field_simp
  have hZ0 : algebraMap O F Z₀ = algebraMap O F D * Z := by
    rw [← hZ]; simp only [Z₀, D, map_mul]; field_simp
  have hEq0 : a₀ * X₀ ^ 2 + b₀ * Y₀ ^ 2 = Z₀ ^ 2 := by
    apply inj
    simp only [map_add, map_mul, map_pow, hX0, hY0, hZ0]
    linear_combination (algebraMap O F D) ^ 2 * hEq
  have hne0 : X₀ ≠ 0 ∨ Y₀ ≠ 0 ∨ Z₀ ≠ 0 := by
    rcases hne with hx | hy | hz
    · left; intro h0; apply hDF_ne
      have : algebraMap O F D * X = 0 := by rw [← hX0, h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_right hx
    · right; left; intro h0; apply hDF_ne
      have : algebraMap O F D * Y = 0 := by rw [← hY0, h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_right hy
    · right; right; intro h0; apply hDF_ne
      have : algebraMap O F D * Z = 0 := by rw [← hZ0, h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_right hz
  have hexp : ∀ t : O, ∃ e : ℕ, ∃ q : O, t = (2 : O) ^ e * q ∧ (t = 0 ∨ ¬ (2 : O) ∣ q) := by
    intro t
    by_cases ht : t = 0
    · exact ⟨0, 0, by simp [ht], Or.inl ht⟩
    · obtain ⟨e, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht h2
      refine ⟨e, (u : O), by ring, Or.inr ?_⟩
      intro hd
      exact h2.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)
  obtain ⟨ex, qx, hqx, hpx⟩ := hexp X₀
  obtain ⟨ey, qy, hqy, hpy⟩ := hexp Y₀
  obtain ⟨ez, qz, hqz, hpz⟩ := hexp Z₀
  let mx : ℕ := if X₀ = 0 then ey + ez + 1 else ex
  let my : ℕ := if Y₀ = 0 then ex + ez + 1 else ey
  let mz : ℕ := if Z₀ = 0 then ex + ey + 1 else ez
  let k : ℕ := min mx (min my mz)
  have hk_le : ∀ (t : O) (et : ℕ) (qt : O) (ht_eq : t = (2 : O) ^ et * qt),
      (t ≠ 0 → k ≤ et) → ∃ T : O, t = (2 : O) ^ k * T ∧ (t ≠ 0 → k = et → ¬ (2 : O) ∣ qt → ¬ (2 : O) ∣ T) := by
    intro t et qt ht_eq hle
    by_cases ht0 : t = 0
    · refine ⟨0, by simp [ht0], fun h => absurd ht0 h⟩
    · have hk := hle ht0
      refine ⟨(2 : O) ^ (et - k) * qt, ?_, ?_⟩
      · rw [ht_eq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
      · intro _ hke hndvd
        rw [hke, Nat.sub_self, pow_zero, one_mul]
        exact hndvd
  have hkx_le : X₀ ≠ 0 → k ≤ ex := by
    intro hx
    have : mx = ex := by dsimp only [mx]; exact if_neg hx
    omega
  have hky_le : Y₀ ≠ 0 → k ≤ ey := by
    intro hy
    have : my = ey := by dsimp only [my]; exact if_neg hy
    omega
  have hkz_le : Z₀ ≠ 0 → k ≤ ez := by
    intro hz
    have : mz = ez := by dsimp only [mz]; exact if_neg hz
    omega
  obtain ⟨X', hX', hX'_nd⟩ := hk_le X₀ ex qx hqx hkx_le
  obtain ⟨Y', hY', hY'_nd⟩ := hk_le Y₀ ey qy hqy hky_le
  obtain ⟨Z', hZ', hZ'_nd⟩ := hk_le Z₀ ez qz hqz hkz_le
  have hprim : ¬ (2 : O) ∣ X' ∨ ¬ (2 : O) ∣ Y' ∨ ¬ (2 : O) ∣ Z' := by
    have hk_eq : k = mx ∨ k = my ∨ k = mz := by omega
    rcases hk_eq with h1 | h2' | h3
    · by_cases hx : X₀ = 0
      · have hmx : mx = ey + ez + 1 := by dsimp only [mx]; exact if_pos hx
        exfalso
        rcases hne0 with h | hy | hz
        · exact h hx
        · have := hky_le hy
          have hmy : my = ey := by dsimp only [my]; exact if_neg hy
          omega
        · have := hkz_le hz
          have hmz : mz = ez := by dsimp only [mz]; exact if_neg hz
          omega
      · left
        have hmx : mx = ex := by dsimp only [mx]; exact if_neg hx
        exact hX'_nd hx (by omega) (hpx.resolve_left hx)
    · by_cases hy : Y₀ = 0
      · have hmy : my = ex + ez + 1 := by dsimp only [my]; exact if_pos hy
        exfalso
        rcases hne0 with hx | h | hz
        · have := hkx_le hx
          have hmx : mx = ex := by dsimp only [mx]; exact if_neg hx
          omega
        · exact h hy
        · have := hkz_le hz
          have hmz : mz = ez := by dsimp only [mz]; exact if_neg hz
          omega
      · right; left
        have hmy : my = ey := by dsimp only [my]; exact if_neg hy
        exact hY'_nd hy (by omega) (hpy.resolve_left hy)
    · by_cases hz : Z₀ = 0
      · have hmz : mz = ex + ey + 1 := by dsimp only [mz]; exact if_pos hz
        exfalso
        rcases hne0 with hx | hy | h
        · have := hkx_le hx
          have hmx : mx = ex := by dsimp only [mx]; exact if_neg hx
          omega
        · have := hky_le hy
          have hmy : my = ey := by dsimp only [my]; exact if_neg hy
          omega
        · exact h hz
      · right; right
        have hmz : mz = ez := by dsimp only [mz]; exact if_neg hz
        exact hZ'_nd hz (by omega) (hpz.resolve_left hz)
  refine ⟨X', Y', Z', hprim, ?_⟩
  have h2k_ne : ((2 : O) ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero k h2.ne_zero)
  apply mul_left_cancel₀ h2k_ne
  have hcalc : ((2 : O) ^ k) ^ 2 * (a₀ * X' ^ 2 + b₀ * Y' ^ 2) = ((2 : O) ^ k) ^ 2 * Z' ^ 2 := by
    calc
      ((2 : O) ^ k) ^ 2 * (a₀ * X' ^ 2 + b₀ * Y' ^ 2)
          = a₀ * ((2 : O) ^ k * X') ^ 2 + b₀ * ((2 : O) ^ k * Y') ^ 2 := by ring
      _ = a₀ * X₀ ^ 2 + b₀ * Y₀ ^ 2 := by rw [← hX', ← hY']
      _ = Z₀ ^ 2 := hEq0
      _ = ((2 : O) ^ k * Z') ^ 2 := by rw [hZ']
      _ = ((2 : O) ^ k) ^ 2 * Z' ^ 2 := by ring
  exact hcalc

/-- Helper: lift `Z : O` with `¬ 2 ∣ Z` to a unit, and express `t ≡ u (mod 2)` as `t = u + 2 * q`. -/
lemma isUnit_of_not_two_dvd {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h2 : Irreducible (2 : O)) {t : O} (ht : ¬ (2 : O) ∣ t) : IsUnit t := by
  rw [← IsLocalRing.notMem_maximalIdeal, maxIdeal_eq_span_two h2, Ideal.mem_span_singleton]
  exact ht

lemma eq_add_two_mul_of_residue_eq {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h2 : Irreducible (2 : O)) {x y : O}
    (hxy : IsLocalRing.residue O x = IsLocalRing.residue O y) :
    ∃ q : O, x = y + 2 * q := by
  have hd : (2 : O) ∣ x - y := by
    rw [two_dvd_iff_residue_eq_zero h2, map_sub, hxy, sub_self]
  rcases hd with ⟨q, hq⟩
  exact ⟨q, eq_add_of_sub_eq' hq⟩

/-- Case `(m₀ = 0, n₀ = 0)`: `(1 + 2 w_u, 1 + 2 w_v)_F = 1 ↔ Tr(w_u * w_v) = 0`. -/
lemma hilbert_case_00 {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (h2 : Irreducible (2 : O)) (w_u w_v : O) :
    let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
    let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
    hilbertSymbol F (algebraMap O F (1 + 2 * w_u)) (algebraMap O F (1 + 2 * w_v)) = 1 ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  classical
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
  simp only [hilbertSymbol]
  have hiff :
      (∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
        algebraMap O F (1 + 2 * w_u) * X ^ 2 + algebraMap O F (1 + 2 * w_v) * Y ^ 2 = Z ^ 2) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
    constructor
    · intro hsol
      obtain ⟨X, Y, Z, hprim, hEq⟩ := exists_primitive_solution h2 hsol
      have hresZ : IsLocalRing.residue O Z =
          IsLocalRing.residue O X + IsLocalRing.residue O Y := by
        have hsq : IsLocalRing.residue O (X ^ 2 + Y ^ 2 - Z ^ 2) = 0 := by
          have := congrArg (IsLocalRing.residue O) hEq
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          simp only [map_add, map_mul, map_one, h2r, zero_mul, add_zero, one_mul] at this
          rw [map_sub, map_add, this, sub_self]
        have hsq' : (IsLocalRing.residue O X + IsLocalRing.residue O Y +
            IsLocalRing.residue O Z) ^ 2 = 0 := by
          rw [charTwo_add_sq, charTwo_add_sq, ← map_pow, ← map_pow, ← map_pow,
            ← map_add, ← map_add]
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          have heq_id : X ^ 2 + Y ^ 2 + Z ^ 2 = (X ^ 2 + Y ^ 2 - Z ^ 2) + 2 * Z ^ 2 := by ring
          rw [heq_id, map_add, map_mul, hsq, zero_add, h2r, zero_mul]
        have h0 := sq_eq_zero_iff.mp hsq'
        have h1 := eq_neg_of_add_eq_zero_right h0
        rwa [charTwo_neg_eq] at h1
      have hnot_both : ¬ ((2 : O) ∣ X ∧ (2 : O) ∣ Y) := by
        rintro ⟨hx, hy⟩
        have hx0 : IsLocalRing.residue O X = 0 := (two_dvd_iff_residue_eq_zero h2 X).mp hx
        have hy0 : IsLocalRing.residue O Y = 0 := (two_dvd_iff_residue_eq_zero h2 Y).mp hy
        have hz0 : IsLocalRing.residue O Z = 0 := by rw [hresZ, hx0, hy0, add_zero]
        have hz := (two_dvd_iff_residue_eq_zero h2 Z).mpr hz0
        rcases hprim with h | h | h <;> exact h (by assumption)
      obtain ⟨W, hZ⟩ := eq_add_two_mul_of_residue_eq h2 hresZ
      have hdiv2 : (2 : O) * (w_u * X ^ 2 + w_v * Y ^ 2 - X * Y - 2 * W * (X + Y) - 2 * W ^ 2) = 0 := by
        have hZ2 : Z ^ 2 = (X + Y + 2 * W) ^ 2 := by rw [hZ]
        linear_combination hEq + hZ2
      have hmod0 : w_u * X ^ 2 + w_v * Y ^ 2 - X * Y - 2 * W * (X + Y) - 2 * W ^ 2 = 0 :=
        (mul_eq_zero.mp hdiv2).resolve_left h2.ne_zero
      have hres_eq : IsLocalRing.residue O w_u * IsLocalRing.residue O X ^ 2 +
          IsLocalRing.residue O w_v * IsLocalRing.residue O Y ^ 2 =
          IsLocalRing.residue O X * IsLocalRing.residue O Y := by
        have := congrArg (IsLocalRing.residue O) hmod0
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_sub, map_mul, map_pow, map_add, h2r, zero_mul, sub_zero, map_zero] at this
        exact sub_eq_zero.mp this
      by_cases hY0 : IsLocalRing.residue O Y = 0
      · have hX_ne : IsLocalRing.residue O X ≠ 0 := by
          intro hx0
          exact hnot_both ⟨(two_dvd_iff_residue_eq_zero h2 X).mpr hx0,
            (two_dvd_iff_residue_eq_zero h2 Y).mpr hY0⟩
        rw [hY0, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hres_eq
        have hwu0 : IsLocalRing.residue O w_u = 0 :=
          (mul_eq_zero.mp hres_eq).resolve_right (pow_ne_zero 2 hX_ne)
        rw [hwu0, zero_mul, map_zero]
      · set t := IsLocalRing.residue O X / IsLocalRing.residue O Y
        have hquad : IsLocalRing.residue O w_u * t ^ 2 + t + IsLocalRing.residue O w_v = 0 := by
          have hcalc : IsLocalRing.residue O w_u * t ^ 2 + t + IsLocalRing.residue O w_v =
              (IsLocalRing.residue O w_u * IsLocalRing.residue O X ^ 2 +
                IsLocalRing.residue O w_v * IsLocalRing.residue O Y ^ 2 -
                IsLocalRing.residue O X * IsLocalRing.residue O Y) /
                IsLocalRing.residue O Y ^ 2 := by
            have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
            simp only [t]
            field_simp [hY0]
            linear_combination (IsLocalRing.residue O X * IsLocalRing.residue O Y) * h2k
          rw [hcalc, hres_eq, sub_self, zero_div]
        have has : (IsLocalRing.residue O w_u * t) ^ 2 + (IsLocalRing.residue O w_u * t) =
            IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
          have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
          linear_combination IsLocalRing.residue O w_u * hquad -
            (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) * h2k
        exact (artin_schreier_trace_eq_zero _).mpr ⟨_, has⟩
    · intro htr
      obtain ⟨y, hy⟩ := (artin_schreier_trace_eq_zero _).mp htr
      by_cases hwu0 : IsLocalRing.residue O w_u = 0
      · have hw_dvd : (2 : O) ∣ w_u * (-w_v) ^ 2 + (-w_v) + w_v := by
          rw [two_dvd_iff_residue_eq_zero h2]
          simp only [map_add, map_mul, map_pow, map_neg, hwu0, zero_mul, zero_add]
          ring
        obtain ⟨t, ht⟩ := hensel_quad h2 w_u w_v (-w_v) hw_dvd
        refine ⟨algebraMap O F t, 1, algebraMap O F (t - 1), Or.inr (Or.inl one_ne_zero), ?_⟩
        simp only [one_pow, mul_one, ← map_pow, ← map_mul, ← map_add]
        congr 1
        linear_combination 2 * ht
      · obtain ⟨t₀, ht₀⟩ := IsLocalRing.residue_surjective (y / IsLocalRing.residue O w_u)
        have hquad_res : IsLocalRing.residue O (w_u * t₀ ^ 2 + t₀ + w_v) = 0 := by
          simp only [map_add, map_mul, map_pow, ht₀]
          have h1 : IsLocalRing.residue O w_u * (y / IsLocalRing.residue O w_u) ^ 2 +
              y / IsLocalRing.residue O w_u + IsLocalRing.residue O w_v =
              (y ^ 2 + y + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) /
                IsLocalRing.residue O w_u := by
            field_simp [hwu0]
          rw [h1, hy]
          have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
          have hzero : IsLocalRing.residue O w_u * IsLocalRing.residue O w_v +
              IsLocalRing.residue O w_u * IsLocalRing.residue O w_v = 0 := by
            calc
              _ = 2 * (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) := by ring
              _ = 0 := by rw [h2k, zero_mul]
          rw [hzero, zero_div]
        have hw_dvd : (2 : O) ∣ w_u * t₀ ^ 2 + t₀ + w_v :=
          (two_dvd_iff_residue_eq_zero h2 _).mpr hquad_res
        obtain ⟨t, ht⟩ := hensel_quad h2 w_u w_v t₀ hw_dvd
        refine ⟨algebraMap O F t, 1, algebraMap O F (t - 1), Or.inr (Or.inl one_ne_zero), ?_⟩
        simp only [one_pow, mul_one, ← map_pow, ← map_mul, ← map_add]
        congr 1
        linear_combination 2 * ht
  by_cases h : (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      algebraMap O F (1 + 2 * w_u) * x ^ 2 + algebraMap O F (1 + 2 * w_v) * y ^ 2 = z ^ 2)
  · rw [if_pos h]
    exact iff_of_true rfl (hiff.mp h)
  · rw [if_neg h]
    exact iff_of_false (by norm_num) (fun htr => h (hiff.mpr htr))

/-- Case `(m₀ = 1, n₀ = 0)`: `(2 * (1 + 2 w_u), 1 + 2 w_v)_F = 1 ↔ Tr(s_v + w_u * w_v) = 0`. -/
lemma hilbert_case_10 {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (h2 : Irreducible (2 : O)) (w_u w_v x_v s_v : O)
    (hx_v : IsLocalRing.residue O (x_v ^ 2) = IsLocalRing.residue O w_v)
    (hs_v : x_v ^ 2 + w_v = 2 * s_v) :
    let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
    let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
    hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u)) (algebraMap O F (1 + 2 * w_v)) = 1 ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  classical
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
  simp only [hilbertSymbol]
  have hiff :
      (∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
        (2 * algebraMap O F (1 + 2 * w_u)) * X ^ 2 + algebraMap O F (1 + 2 * w_v) * Y ^ 2 = Z ^ 2) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
    constructor
    · intro hsol
      have hsol' : ∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
          algebraMap O F (2 * (1 + 2 * w_u)) * X ^ 2 + algebraMap O F (1 + 2 * w_v) * Y ^ 2 = Z ^ 2 := by
        simpa [map_mul, map_ofNat] using hsol
      obtain ⟨X, Y, Z, hprim, hEq⟩ := exists_primitive_solution h2 hsol'
      have hresYZ : IsLocalRing.residue O Y = IsLocalRing.residue O Z := by
        have hsq : (IsLocalRing.residue O Y + IsLocalRing.residue O Z) ^ 2 = 0 := by
          have := congrArg (IsLocalRing.residue O) hEq
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          simp only [map_add, map_mul, map_one, h2r, zero_mul, zero_add, add_zero, one_mul, map_pow] at this
          rw [charTwo_add_sq, this]
          have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
          calc
            IsLocalRing.residue O Z ^ 2 + IsLocalRing.residue O Z ^ 2
                = 2 * IsLocalRing.residue O Z ^ 2 := by ring
            _ = 0 := by rw [h2k, zero_mul]
        have h0 := sq_eq_zero_iff.mp hsq
        have h1 := eq_neg_of_add_eq_zero_left h0
        rwa [charTwo_neg_eq] at h1
      have hY_nd : ¬ (2 : O) ∣ Y := by
        intro hY2
        have hY0 : IsLocalRing.residue O Y = 0 := (two_dvd_iff_residue_eq_zero h2 Y).mp hY2
        have hZ0 : IsLocalRing.residue O Z = 0 := by rw [← hresYZ, hY0]
        have hZ2 : (2 : O) ∣ Z := (two_dvd_iff_residue_eq_zero h2 Z).mpr hZ0
        rcases hY2 with ⟨Y₁, rfl⟩
        rcases hZ2 with ⟨Z₁, rfl⟩
        have hd : (2 : O) * (2 * Z₁ ^ 2 - 2 * (1 + 2 * w_v) * Y₁ ^ 2 - (1 + 2 * w_u) * X ^ 2) = 0 := by
          linear_combination -hEq
        have hm0 : 2 * Z₁ ^ 2 - 2 * (1 + 2 * w_v) * Y₁ ^ 2 - (1 + 2 * w_u) * X ^ 2 = 0 :=
          (mul_eq_zero.mp hd).resolve_left h2.ne_zero
        have hX0 : IsLocalRing.residue O X = 0 := by
          have hresX := congrArg (IsLocalRing.residue O) hm0
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          simp only [map_sub, map_mul, map_add, map_one, map_pow, h2r, zero_mul,
            zero_sub, add_zero, one_mul, map_zero] at hresX
          have hresX' : IsLocalRing.residue O X ^ 2 = 0 := by linear_combination -hresX
          exact sq_eq_zero_iff.mp hresX'
        have hX2 : (2 : O) ∣ X := (two_dvd_iff_residue_eq_zero h2 X).mpr hX0
        rcases hprim with h | h | h
        · exact h hX2
        · exact h ⟨Y₁, rfl⟩
        · exact h ⟨Z₁, rfl⟩
      have hYu : IsUnit Y := isUnit_of_not_two_dvd h2 hY_nd
      rcases hYu with ⟨Yu, rfl⟩
      set X₁ : O := X * ((Yu⁻¹ : Oˣ) : O)
      set Z₁ : O := Z * ((Yu⁻¹ : Oˣ) : O)
      have hEq1 : 2 * (1 + 2 * w_u) * X₁ ^ 2 + (1 + 2 * w_v) = Z₁ ^ 2 := by
        have hmul : (Yu : O) * ((Yu⁻¹ : Oˣ) : O) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [show X₁ = X * ((Yu⁻¹ : Oˣ) : O) from rfl, show Z₁ = Z * ((Yu⁻¹ : Oˣ) : O) from rfl]
        calc
          2 * (1 + 2 * w_u) * (X * ((Yu⁻¹ : Oˣ) : O)) ^ 2 + (1 + 2 * w_v)
              = 2 * (1 + 2 * w_u) * X ^ 2 * ((Yu⁻¹ : Oˣ) : O) ^ 2 +
                  (1 + 2 * w_v) * ((Yu : O) * ((Yu⁻¹ : Oˣ) : O)) ^ 2 := by
                rw [hmul, one_pow, mul_one]
                ring
          _ = (2 * (1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * (Yu : O) ^ 2) *
                ((Yu⁻¹ : Oˣ) : O) ^ 2 := by ring
          _ = Z ^ 2 * ((Yu⁻¹ : Oˣ) : O) ^ 2 := by rw [hEq]
          _ = (Z * ((Yu⁻¹ : Oˣ) : O)) ^ 2 := by ring
      have hresZ1 : IsLocalRing.residue O Z₁ = 1 := by
        have hm : IsLocalRing.residue O (Yu : O) * IsLocalRing.residue O ((Yu⁻¹ : Oˣ) : O) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        rw [show Z₁ = Z * ((Yu⁻¹ : Oˣ) : O) from rfl, map_mul, ← hresYZ, hm]
      obtain ⟨W, hZ1⟩ := eq_add_two_mul_of_residue_eq h2 hresZ1
      have hdiv2a : (2 : O) * ((1 + 2 * w_u) * X₁ ^ 2 + w_v - 2 * (W ^ 2 + W)) = 0 := by
        have hZ1sq : Z₁ ^ 2 = (1 + 2 * W) ^ 2 := by rw [hZ1]
        linear_combination hEq1 + hZ1sq
      have hmod2a : (1 + 2 * w_u) * X₁ ^ 2 + w_v - 2 * (W ^ 2 + W) = 0 :=
        (mul_eq_zero.mp hdiv2a).resolve_left h2.ne_zero
      have hresX1 : IsLocalRing.residue O X₁ = IsLocalRing.residue O x_v := by
        have := congrArg (IsLocalRing.residue O) hmod2a
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_sub, map_add, map_mul, map_one, map_pow, h2r, zero_mul, add_zero,
          one_mul, sub_zero, map_zero] at this
        have hsq : (IsLocalRing.residue O X₁ + IsLocalRing.residue O x_v) ^ 2 = 0 := by
          rw [charTwo_add_sq, ← map_pow (IsLocalRing.residue O) X₁ 2,
            ← map_pow (IsLocalRing.residue O) x_v 2, hx_v]
          exact this
        have h0 := sq_eq_zero_iff.mp hsq
        have h1 := eq_neg_of_add_eq_zero_left h0
        rwa [charTwo_neg_eq] at h1
      obtain ⟨U, hX1⟩ := eq_add_two_mul_of_residue_eq h2 hresX1
      have hdiv2b : (2 : O) * (s_v + w_u * x_v ^ 2 + 2 * (1 + 2 * w_u) * (x_v * U + U ^ 2) -
          (W ^ 2 + W)) = 0 := by
        rw [hX1] at hmod2a
        have hs_v' : x_v ^ 2 + w_v - 2 * s_v = 0 := sub_eq_zero.mpr hs_v
        linear_combination hmod2a - hs_v'
      have hmod2b : s_v + w_u * x_v ^ 2 + 2 * (1 + 2 * w_u) * (x_v * U + U ^ 2) -
          (W ^ 2 + W) = 0 :=
        (mul_eq_zero.mp hdiv2b).resolve_left h2.ne_zero
      have hres_as : IsLocalRing.residue O W ^ 2 + IsLocalRing.residue O W =
          IsLocalRing.residue O s_v + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
        have := congrArg (IsLocalRing.residue O) hmod2b
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_sub, map_add, map_mul, map_pow, h2r, zero_mul, add_zero, map_zero] at this
        rw [← map_pow, hx_v] at this
        exact (sub_eq_zero.mp this).symm
      exact (artin_schreier_trace_eq_zero _).mpr ⟨_, hres_as⟩
    · intro htr
      obtain ⟨y, hy⟩ := (artin_schreier_trace_eq_zero _).mp htr
      obtain ⟨W₀, hW₀⟩ := IsLocalRing.residue_surjective y
      have hdvd : (2 : O) ∣ 1 * W₀ ^ 2 + W₀ + (-(s_v + w_u * x_v ^ 2)) := by
        rw [two_dvd_iff_residue_eq_zero h2]
        simp only [one_mul, map_add, map_neg, map_mul, map_pow, hW₀, hy]
        have : IsLocalRing.residue O x_v ^ 2 = IsLocalRing.residue O w_v := by
          rw [← map_pow, hx_v]
        rw [this]
        exact add_neg_cancel _
      obtain ⟨W, hW⟩ := hensel_quad h2 1 (-(s_v + w_u * x_v ^ 2)) W₀ hdvd
      refine ⟨algebraMap O F x_v, 1, algebraMap O F (1 + 2 * W), Or.inr (Or.inl one_ne_zero), ?_⟩
      have hO : (2 * (1 + 2 * w_u)) * x_v ^ 2 + (1 + 2 * w_v) * 1 ^ 2 = (1 + 2 * W) ^ 2 := by
        have hs_v' : x_v ^ 2 + w_v - 2 * s_v = 0 := sub_eq_zero.mpr hs_v
        linear_combination 2 * hs_v' - 4 * hW
      have hF := congrArg (algebraMap O F) hO
      simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, one_pow, mul_one] using hF
  by_cases h : (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (2 * algebraMap O F (1 + 2 * w_u)) * x ^ 2 + algebraMap O F (1 + 2 * w_v) * y ^ 2 = z ^ 2)
  · rw [if_pos h]
    exact iff_of_true rfl (hiff.mp h)
  · rw [if_neg h]
    exact iff_of_false (by norm_num) (fun htr => h (hiff.mpr htr))

/-- Case `(m₀ = 1, n₀ = 1)`: `(2 * (1 + 2 w_u), 2 * (1 + 2 w_v))_F = 1 ↔ Tr(s_v + s_u + w_u * w_v) = 0`. -/
lemma hilbert_case_11 {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [Field F] [Algebra O F] [IsFractionRing O F]
    (h2 : Irreducible (2 : O)) (w_u w_v x_u s_u x_v s_v : O)
    (hx_u : IsLocalRing.residue O (x_u ^ 2) = IsLocalRing.residue O w_u)
    (hs_u : x_u ^ 2 + w_u = 2 * s_u)
    (hx_v : IsLocalRing.residue O (x_v ^ 2) = IsLocalRing.residue O w_v)
    (hs_v : x_v ^ 2 + w_v = 2 * s_v) :
    let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
    let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
    hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u)) (2 * algebraMap O F (1 + 2 * w_v)) = 1 ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O s_u +
          IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  classical
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
  simp only [hilbertSymbol]
  have hiff :
      (∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
        (2 * algebraMap O F (1 + 2 * w_u)) * X ^ 2 +
          (2 * algebraMap O F (1 + 2 * w_v)) * Y ^ 2 = Z ^ 2) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O s_u +
          IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
    constructor
    · intro hsol
      have hsol' : ∃ X Y Z : F, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
          algebraMap O F (2 * (1 + 2 * w_u)) * X ^ 2 +
            algebraMap O F (2 * (1 + 2 * w_v)) * Y ^ 2 = Z ^ 2 := by
        simpa [map_mul, map_ofNat] using hsol
      obtain ⟨X, Y, Z, hprim, hEq⟩ := exists_primitive_solution h2 hsol'
      have hZ_dvd : (2 : O) ∣ Z := by
        rw [two_dvd_iff_residue_eq_zero h2]
        have := congrArg (IsLocalRing.residue O) hEq
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_add, map_mul, map_pow, h2r, zero_mul, add_zero] at this
        exact sq_eq_zero_iff.mp this.symm
      rcases hZ_dvd with ⟨Z₁, rfl⟩
      have hdiv2a : (2 : O) * ((1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * Y ^ 2 - 2 * Z₁ ^ 2) = 0 := by
        linear_combination hEq
      have hEq_div2 : (1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * Y ^ 2 = 2 * Z₁ ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiv2a).resolve_left h2.ne_zero)
      have hresXY : IsLocalRing.residue O X = IsLocalRing.residue O Y := by
        have hsq : (IsLocalRing.residue O X + IsLocalRing.residue O Y) ^ 2 = 0 := by
          have := congrArg (IsLocalRing.residue O) hEq_div2
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          simp only [map_add, map_mul, map_one, map_pow, h2r, zero_mul, add_zero, one_mul] at this
          rwa [charTwo_add_sq]
        have h0 := sq_eq_zero_iff.mp hsq
        have h1 := eq_neg_of_add_eq_zero_left h0
        rwa [charTwo_neg_eq] at h1
      have hY_nd : ¬ (2 : O) ∣ Y := by
        intro hY2
        have hY0 : IsLocalRing.residue O Y = 0 := (two_dvd_iff_residue_eq_zero h2 Y).mp hY2
        have hX0 : IsLocalRing.residue O X = 0 := by rw [hresXY, hY0]
        have hX2 : (2 : O) ∣ X := (two_dvd_iff_residue_eq_zero h2 X).mpr hX0
        rcases hprim with h | h | h
        · exact h hX2
        · exact h hY2
        · exact h ⟨Z₁, rfl⟩
      have hYu : IsUnit Y := isUnit_of_not_two_dvd h2 hY_nd
      rcases hYu with ⟨Yu, rfl⟩
      set X₁ : O := X * ((Yu⁻¹ : Oˣ) : O)
      set Z₂ : O := Z₁ * ((Yu⁻¹ : Oˣ) : O)
      have hEq1 : (1 + 2 * w_u) * X₁ ^ 2 + (1 + 2 * w_v) = 2 * Z₂ ^ 2 := by
        have hmul : (Yu : O) * ((Yu⁻¹ : Oˣ) : O) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [show X₁ = X * ((Yu⁻¹ : Oˣ) : O) from rfl, show Z₂ = Z₁ * ((Yu⁻¹ : Oˣ) : O) from rfl]
        calc
          (1 + 2 * w_u) * (X * ((Yu⁻¹ : Oˣ) : O)) ^ 2 + (1 + 2 * w_v)
              = (1 + 2 * w_u) * X ^ 2 * ((Yu⁻¹ : Oˣ) : O) ^ 2 +
                  (1 + 2 * w_v) * ((Yu : O) * ((Yu⁻¹ : Oˣ) : O)) ^ 2 := by
                rw [hmul, one_pow, mul_one]
                ring
          _ = ((1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * (Yu : O) ^ 2) *
                ((Yu⁻¹ : Oˣ) : O) ^ 2 := by ring
          _ = (2 * Z₁ ^ 2) * ((Yu⁻¹ : Oˣ) : O) ^ 2 := by rw [hEq_div2]
          _ = 2 * (Z₁ * ((Yu⁻¹ : Oˣ) : O)) ^ 2 := by ring
      have hresX1 : IsLocalRing.residue O X₁ = 1 := by
        have hm : IsLocalRing.residue O (Yu : O) * IsLocalRing.residue O ((Yu⁻¹ : Oˣ) : O) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        rw [show X₁ = X * ((Yu⁻¹ : Oˣ) : O) from rfl, map_mul, hresXY, hm]
      obtain ⟨U, hX1⟩ := eq_add_two_mul_of_residue_eq h2 hresX1
      have hdiv2b : (2 : O) * (1 + w_u + w_v + 2 * (1 + 2 * w_u) * (U ^ 2 + U) - Z₂ ^ 2) = 0 := by
        have hX1sq : (1 + 2 * w_u) * X₁ ^ 2 = (1 + 2 * w_u) * (1 + 2 * U) ^ 2 := by rw [hX1]
        linear_combination hEq1 - hX1sq
      have hEq2 : 1 + w_u + w_v + 2 * (1 + 2 * w_u) * (U ^ 2 + U) = Z₂ ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiv2b).resolve_left h2.ne_zero)
      have hresZ2 : IsLocalRing.residue O Z₂ = IsLocalRing.residue O (1 + x_u + x_v) := by
        have hsq : (IsLocalRing.residue O Z₂ + IsLocalRing.residue O (1 + x_u + x_v)) ^ 2 = 0 := by
          have := congrArg (IsLocalRing.residue O) hEq2
          have h2r : IsLocalRing.residue O (2 : O) = 0 :=
            (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
          simp only [map_add, map_mul, map_one, map_pow, h2r, zero_mul, add_zero] at this
          rw [charTwo_add_sq, ← this]
          simp only [map_add, map_one, charTwo_add_sq, one_pow, ← map_pow, hx_u, hx_v]
          have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
          calc
            1 + IsLocalRing.residue O w_u + IsLocalRing.residue O w_v +
                (1 + IsLocalRing.residue O w_u + IsLocalRing.residue O w_v)
                = 2 * (1 + IsLocalRing.residue O w_u + IsLocalRing.residue O w_v) := by ring
            _ = 0 := by rw [h2k, zero_mul]
        have h0 := sq_eq_zero_iff.mp hsq
        have h1 := eq_neg_of_add_eq_zero_left h0
        rwa [charTwo_neg_eq] at h1
      obtain ⟨W, hZ2⟩ := eq_add_two_mul_of_residue_eq h2 hresZ2
      have hdiv2c : (2 : O) * (x_u ^ 2 + x_u + x_v ^ 2 + x_v + x_u * x_v - s_u - s_v -
          (1 + 2 * w_u) * (U ^ 2 + U) + 2 * W * (1 + x_u + x_v + W)) = 0 := by
        rw [hZ2] at hEq2
        have hs_u' : x_u ^ 2 + w_u - 2 * s_u = 0 := sub_eq_zero.mpr hs_u
        have hs_v' : x_v ^ 2 + w_v - 2 * s_v = 0 := sub_eq_zero.mpr hs_v
        linear_combination -hEq2 + hs_u' + hs_v'
      have hmod2c : x_u ^ 2 + x_u + x_v ^ 2 + x_v + x_u * x_v - s_u - s_v -
          (1 + 2 * w_u) * (U ^ 2 + U) + 2 * W * (1 + x_u + x_v + W) = 0 :=
        (mul_eq_zero.mp hdiv2c).resolve_left h2.ne_zero
      let y : IsLocalRing.ResidueField O :=
        IsLocalRing.residue O x_u + IsLocalRing.residue O x_v + IsLocalRing.residue O U +
          IsLocalRing.residue O x_u * IsLocalRing.residue O x_v
      have hy : y ^ 2 + y = IsLocalRing.residue O s_v + IsLocalRing.residue O s_u +
          IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
        have hres_eq := congrArg (IsLocalRing.residue O) hmod2c
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_add, map_sub, map_mul, map_one, map_pow, h2r, zero_mul, add_zero,
          one_mul, map_zero] at hres_eq
        have hxu : IsLocalRing.residue O x_u ^ 2 = IsLocalRing.residue O w_u := by
          rw [← map_pow, hx_u]
        have hxv : IsLocalRing.residue O x_v ^ 2 = IsLocalRing.residue O w_v := by
          rw [← map_pow, hx_v]
        have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
        dsimp only [y]
        rw [charTwo_add_sq, charTwo_add_sq, charTwo_add_sq, mul_pow, hxu, hxv]
        rw [hxu, hxv] at hres_eq
        linear_combination hres_eq + (IsLocalRing.residue O U ^ 2 + IsLocalRing.residue O U) * h2k
      exact (artin_schreier_trace_eq_zero _).mpr ⟨y, hy⟩
    · intro htr
      obtain ⟨y, hy⟩ := (artin_schreier_trace_eq_zero _).mp htr
      let z : IsLocalRing.ResidueField O :=
        y + IsLocalRing.residue O x_u + IsLocalRing.residue O x_v +
          IsLocalRing.residue O x_u * IsLocalRing.residue O x_v
      obtain ⟨U₀, hU₀⟩ := IsLocalRing.residue_surjective z
      have h12_unit : IsUnit (1 + 2 * w_u) := by
        apply isUnit_of_not_two_dvd h2
        intro hd
        have h0 : IsLocalRing.residue O (1 + 2 * w_u) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 _).mp hd
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        simp only [map_add, map_mul, map_one, h2r, zero_mul, add_zero] at h0
        exact one_ne_zero h0
      rcases h12_unit with ⟨u_inv, hu_inv⟩
      let inv : O := ((u_inv⁻¹ : Oˣ) : O)
      have hmul_inv : (1 + 2 * w_u) * inv = 1 := by
        dsimp only [inv]
        rw [← hu_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hres_inv : IsLocalRing.residue O inv = 1 := by
        have h1 : IsLocalRing.residue O (1 + 2 * w_u) * IsLocalRing.residue O inv = 1 := by
          rw [← map_mul, hmul_inv, map_one]
        have h2r : IsLocalRing.residue O (2 : O) = 0 :=
          (two_dvd_iff_residue_eq_zero h2 2).mp dvd_rfl
        have hl : IsLocalRing.residue O (1 + 2 * w_u) = 1 := by
          simp [map_add, map_mul, map_one, h2r]
        rwa [hl, one_mul] at h1
      let c₀ : O := -(s_u + s_v - w_u - w_v + x_u + x_v + x_u * x_v) * inv
      have hdvd : (2 : O) ∣ 1 * U₀ ^ 2 + U₀ + c₀ := by
        rw [two_dvd_iff_residue_eq_zero h2]
        have hxu : IsLocalRing.residue O x_u ^ 2 = IsLocalRing.residue O w_u := by
          rw [← map_pow, hx_u]
        have hxv : IsLocalRing.residue O x_v ^ 2 = IsLocalRing.residue O w_v := by
          rw [← map_pow, hx_v]
        have h2k : (2 : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ 2
        simp only [one_mul, map_add, map_neg, map_sub, map_mul, map_pow, hU₀, c₀, hres_inv, mul_one]
        dsimp only [z]
        rw [charTwo_add_sq, charTwo_add_sq, charTwo_add_sq, mul_pow, hxu, hxv]
        linear_combination hy +
          (IsLocalRing.residue O w_u + IsLocalRing.residue O w_v +
            IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) * h2k
      obtain ⟨U, hU⟩ := hensel_quad h2 1 c₀ U₀ hdvd
      refine ⟨algebraMap O F (1 + 2 * U), 1, algebraMap O F (2 * (1 + x_u + x_v)),
        Or.inr (Or.inl one_ne_zero), ?_⟩
      have hO : (2 * (1 + 2 * w_u)) * (1 + 2 * U) ^ 2 + (2 * (1 + 2 * w_v)) * 1 ^ 2 =
          (2 * (1 + x_u + x_v)) ^ 2 := by
        have hU' : (1 + 2 * w_u) * (U ^ 2 + U) - (s_u + s_v - w_u - w_v + x_u + x_v + x_u * x_v) = 0 := by
          have hU1 : (1 + 2 * w_u) * (1 * U ^ 2 + U + c₀) = 0 := by rw [hU, mul_zero]
          dsimp only [c₀] at hU1
          linear_combination hU1 + (s_u + s_v - w_u - w_v + x_u + x_v + x_u * x_v) * hmul_inv
        have hs_u' : x_u ^ 2 + w_u - 2 * s_u = 0 := sub_eq_zero.mpr hs_u
        have hs_v' : x_v ^ 2 + w_v - 2 * s_v = 0 := sub_eq_zero.mpr hs_v
        linear_combination 8 * hU' - 4 * hs_u' - 4 * hs_v'
      have hF := congrArg (algebraMap O F) hO
      simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, one_pow, mul_one] using hF
  by_cases h : (∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (2 * algebraMap O F (1 + 2 * w_u)) * x ^ 2 + (2 * algebraMap O F (1 + 2 * w_v)) * y ^ 2 = z ^ 2)
  · rw [if_pos h]
    exact iff_of_true rfl (hiff.mp h)
  · rw [if_neg h]
    exact iff_of_false (by norm_num) (fun htr => h (hiff.mpr htr))

end MainProof

end OMA.P_mo_81133

open OMA.S_mo_81133 OMA.P_mo_81133 in
theorem OMA.solution : type_of% @OMA.S_mo_81133.main := by
  intro O F _ _ _ _ _ h2 _ _ _
  refine ⟨fun a ha => exists_unramifiedDecomp h2 a ha, ?_⟩
  intro instAlg
  let _ : CharP (IsLocalRing.ResidueField O) 2 := residueField_charP_two O h2
  have hAlgEq : instAlg = ZMod.algebra (IsLocalRing.ResidueField O) 2 := by
    let alg2 := ZMod.algebra (IsLocalRing.ResidueField O) 2
    have hrh : instAlg.algebraMap = alg2.algebraMap := by
      ext x
      fin_cases x
      · exact (map_zero instAlg.algebraMap).trans (map_zero alg2.algebraMap).symm
      · exact (map_one instAlg.algebraMap).trans (map_one alg2.algebraMap).symm
    have hsmul : instAlg.toSMul = alg2.toSMul := by
      have hsd1 := instAlg.smul_def'
      have hsd2 := alg2.smul_def'
      cases h1 : instAlg.toSMul with | mk f1 =>
      cases h2s : alg2.toSMul with | mk f2 =>
      congr 1
      funext r x
      have hf1 : f1 r x = instAlg.algebraMap r * x := by
        have e1 := hsd1 r x
        rw [show @HSMul.hSMul _ _ _ (@instHSMul _ _ instAlg.toSMul) r x =
          @SMul.smul _ _ instAlg.toSMul r x from rfl, h1] at e1
        exact e1
      have hf2 : f2 r x = alg2.algebraMap r * x := by
        have e2 := hsd2 r x
        rw [show @HSMul.hSMul _ _ _ (@instHSMul _ _ alg2.toSMul) r x =
          @SMul.smul _ _ alg2.toSMul r x from rfl, h2s] at e2
        exact e2
      rw [hf1, hf2, hrh]
    cases instAlg
    cases alg2
    congr 1
  rw [hAlgEq]
  clear hAlgEq instAlg
  let _ : Algebra (ZMod 2) (IsLocalRing.ResidueField O) := ZMod.algebra _ 2
  intro a b m n u v r_u w_u x_u s_u r_v w_v x_v s_v ha hb
  rcases ha with ⟨ha_eq, hru_unit, _, hu_eq, hxu, hsu⟩
  rcases hb with ⟨hb_eq, hrv_unit, _, hv_eq, hxv, hsv⟩
  have h2F : (2 : F) ≠ 0 := two_ne_zero_F (O := O) (F := F) h2
  have hruF : algebraMap O F r_u ≠ 0 := by
    intro h0
    apply hru_unit.ne_zero
    apply IsFractionRing.injective O F
    simpa only [map_zero] using h0
  have hrvF : algebraMap O F r_v ≠ 0 := by
    intro h0
    apply hrv_unit.ne_zero
    apply IsFractionRing.injective O F
    simpa only [map_zero] using h0
  have hm_div : m = 2 * (m / 2) + m % 2 := by omega
  have hn_div : n = 2 * (n / 2) + n % 2 := by omega
  have ha_sq : a = ((2 : F) ^ (m / 2) * algebraMap O F r_u) ^ 2 *
      ((2 : F) ^ (m % 2) * algebraMap O F (1 + 2 * w_u)) := by
    rw [ha_eq, hu_eq, map_mul, map_pow]
    conv_lhs =>
      rw [hm_div, zpow_add₀ h2F, show 2 * (m / 2) = (m / 2) * 2 by ring, zpow_mul, zpow_two]
    ring
  have hb_sq : b = ((2 : F) ^ (n / 2) * algebraMap O F r_v) ^ 2 *
      ((2 : F) ^ (n % 2) * algebraMap O F (1 + 2 * w_v)) := by
    rw [hb_eq, hv_eq, map_mul, map_pow]
    conv_lhs =>
      rw [hn_div, zpow_add₀ h2F, show 2 * (n / 2) = (n / 2) * 2 by ring, zpow_mul, zpow_two]
    ring
  have hc_ne : (2 : F) ^ (m / 2) * algebraMap O F r_u ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ h2F) hruF
  have hd_ne : (2 : F) ^ (n / 2) * algebraMap O F r_v ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ h2F) hrvF
  have hred : hilbertSymbol F a b =
      hilbertSymbol F ((2 : F) ^ (m % 2) * algebraMap O F (1 + 2 * w_u))
        ((2 : F) ^ (n % 2) * algebraMap O F (1 + 2 * w_v)) := by
    rw [ha_sq, hb_sq, hilbertSymbol_sq_mul hc_ne hd_ne]
  have hm_zmod : (m : ZMod 2) = ((m % 2 : ℤ) : ZMod 2) := by
    have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
    conv_lhs => rw [hm_div, Int.cast_add, Int.cast_mul, h2z, zero_mul, zero_add]
  have hn_zmod : (n : ZMod 2) = ((n % 2 : ℤ) : ZMod 2) := by
    have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
    conv_lhs => rw [hn_div, Int.cast_add, Int.cast_mul, h2z, zero_mul, zero_add]
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1 <;>
    rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
  · rw [hred, hm0, hn0, zpow_zero, one_mul, one_mul]
    rw [hm_zmod, hn_zmod, hm0, hn0]
    simp only [Int.cast_zero, zero_smul, zero_add]
    have hiff := hilbert_case_00 (F := F) h2 w_u w_v
    split_ifs with htr
    · exact hiff.mpr htr
    · by_contra hne
      have h1 : hilbertSymbol F (algebraMap O F (1 + 2 * w_u)) (algebraMap O F (1 + 2 * w_v)) = 1 ∨
          hilbertSymbol F (algebraMap O F (1 + 2 * w_u)) (algebraMap O F (1 + 2 * w_v)) = -1 := by
        simp only [hilbertSymbol]; split_ifs <;> simp
      rcases h1 with h1 | h1
      · exact htr (hiff.mp h1)
      · exact hne h1
  · rw [hred, hm0, hn1, zpow_zero, one_mul, zpow_one]
    rw [hm_zmod, hn_zmod, hm0, hn1]
    simp only [Int.cast_zero, zero_smul, Int.cast_one, one_smul, zero_add]
    have hiff : hilbertSymbol F (algebraMap O F (1 + 2 * w_u))
          (2 * algebraMap O F (1 + 2 * w_v)) = 1 ↔
        Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
          (IsLocalRing.residue O s_u + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
      have h10 := hilbert_case_10 (F := F) h2 w_v w_u x_u s_u hxu hsu
      dsimp only at h10
      rw [hilbertSymbol_symm, h10, mul_comm]
    split_ifs with htr
    · exact hiff.mpr htr
    · by_contra hne
      have h1 : hilbertSymbol F (algebraMap O F (1 + 2 * w_u))
            (2 * algebraMap O F (1 + 2 * w_v)) = 1 ∨
          hilbertSymbol F (algebraMap O F (1 + 2 * w_u))
            (2 * algebraMap O F (1 + 2 * w_v)) = -1 := by
        simp only [hilbertSymbol]; split_ifs <;> simp
      rcases h1 with h1 | h1
      · exact htr (hiff.mp h1)
      · exact hne h1
  · rw [hred, hm1, hn0, zpow_one, zpow_zero, one_mul]
    rw [hm_zmod, hn_zmod, hm1, hn0]
    simp only [Int.cast_zero, zero_smul, Int.cast_one, one_smul, add_zero]
    have hiff := hilbert_case_10 (F := F) h2 w_u w_v x_v s_v hxv hsv
    split_ifs with htr
    · exact hiff.mpr htr
    · by_contra hne
      have h1 : hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u))
            (algebraMap O F (1 + 2 * w_v)) = 1 ∨
          hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u))
            (algebraMap O F (1 + 2 * w_v)) = -1 := by
        simp only [hilbertSymbol]; split_ifs <;> simp
      rcases h1 with h1 | h1
      · exact htr (hiff.mp h1)
      · exact hne h1
  · rw [hred, hm1, hn1, zpow_one]
    rw [hm_zmod, hn_zmod, hm1, hn1]
    simp only [Int.cast_one, one_smul]
    have hiff := hilbert_case_11 (F := F) h2 w_u w_v x_u s_u x_v s_v hxu hsu hxv hsv
    split_ifs with htr
    · exact hiff.mpr htr
    · by_contra hne
      have h1 : hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u))
            (2 * algebraMap O F (1 + 2 * w_v)) = 1 ∨
          hilbertSymbol F (2 * algebraMap O F (1 + 2 * w_u))
            (2 * algebraMap O F (1 + 2 * w_v)) = -1 := by
        simp only [hilbertSymbol]; split_ifs <;> simp
      rcases h1 with h1 | h1
      · exact htr (hiff.mp h1)
      · exact hne h1
