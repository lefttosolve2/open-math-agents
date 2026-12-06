import OMAStatements.S_mo_511709
import Mathlib

/-!
# Disproof for mo-511709

The conjecture in `OMA.S_mo_511709.main` asserts that `DivisibleModuloTorsion K` is
equivalent to `TorsionModuloDivisible K` and holds precisely when `K` is algebraically
closed, real closed, or algebraic over a finite field.

We construct a counterexample `K` in any universe `u` as a maximal subfield of
`AlgebraicClosure (ULift.{u} ℚ)` containing a primitive `3`-rd root of unity `z 0` and
avoiding a `9`-th root of unity `z 1` (`z 1 ^ 3 = z 0`):
- Every finite extension `L / K` embeds over `K` as `K(z r)` for some `r`, of degree `3 ^ r`.
- Consequently, `K` is neither algebraically closed (`X ^ 3 - z 0` has no root in `K`), nor real
  closed (every finite extension of `K` has odd degree `3 ^ r`, so `-1` is a square in `K`),
  nor algebraic over a finite field (`CharZero K`).
- Yet for every finite extension `L / K`, `Lˣ ⧸ tors(Lˣ)` is divisible: for primes `q ≠ 3`,
  `q`-th roots already exist in `Lˣ` via norms and Bézout's identity, while `3`-rd roots exist
  modulo `μ_{3^{r+1}} ⊆ tors(Lˣ)`.
-/

namespace OMA.P_mo_511709

open Polynomial IntermediateField

universe u

section AlgebraicRoots

lemma exists_root_tower (Qbar : Type u) [Field Qbar] [IsAlgClosed Qbar] :
    ∃ z : ℕ → Qbar, z 0 ^ 2 + z 0 + 1 = 0 ∧ ∀ n, z (n + 1) ^ 3 = z n := by
  have hz0 : ∃ r : Qbar, r ^ 2 + r + 1 = 0 := by
    have hdeg : (X ^ 2 + X + 1 : Qbar[X]).degree ≠ 0 := by
      intro h0
      have hc : (X ^ 2 + X + 1 : Qbar[X]).coeff 2 = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_eq_zero_iff_degree_le_zero.mpr h0.le]; norm_num)
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one] at hc
      norm_num at hc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : Qbar[X]) hdeg
    exact ⟨r, by simpa using hr⟩
  obtain ⟨r0, hr0⟩ := hz0
  have hstep : ∀ x : Qbar, ∃ y : Qbar, y ^ 3 = x := fun x =>
    ⟨_, (IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3)).choose_spec⟩
  choose f hf using hstep
  exact ⟨Nat.rec r0 (fun _ acc => f acc), hr0, fun n => hf _⟩

lemma root_cube_eq_one_cases {F : Type*} [Field F] {z0 x : F}
    (hz0 : z0 ^ 2 + z0 + 1 = 0) (hx : x ^ 3 = 1) :
    x = 1 ∨ x = z0 ∨ x = z0 ^ 2 := by
  have hprod : (x - 1) * (x - z0) * (x - z0 ^ 2) = 0 := by
    linear_combination hx - (x - 1) * (x - z0 + 1) * hz0
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

lemma z_pow_eq_one {F : Type*} [Field F] {z : ℕ → F}
    (hz0 : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n) :
    ∀ n : ℕ, z n ^ (3 ^ (n + 1)) = 1 := by
  intro n
  induction n with
  | zero =>
      simp only [zero_add, pow_one]
      linear_combination (z 0 - 1) * hz0
  | succ n ih =>
      rw [pow_succ', pow_mul, hzstep n, ih]

lemma z_ne_zero {F : Type*} [Field F] {z : ℕ → F}
    (hz0 : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n) (n : ℕ) :
    z n ≠ 0 := by
  intro h
  have h1 := z_pow_eq_one hz0 hzstep n
  rw [h, zero_pow (pow_ne_zero _ (by norm_num))] at h1
  exact zero_ne_one h1

lemma no_cube_root_in_subfield {F Qbar : Type*} [Field F] [Field Qbar] [Algebra F Qbar]
    {z0 a x : Qbar} (hz0_mem : ∃ c : F, algebraMap F Qbar c = z0)
    (hz0sq : z0 ^ 2 + z0 + 1 = 0) (hx3 : x ^ 3 = a) (hx_ne : x ≠ 0)
    (hx_not : x ∉ (algebraMap F Qbar).range)
    (r : F) : algebraMap F Qbar r ^ 3 ≠ a := by
  intro hr
  have hrcoe : algebraMap F Qbar r ^ 3 = x ^ 3 := hr.trans hx3.symm
  have hdiv3 : (algebraMap F Qbar r / x) ^ 3 = 1 := by
    rw [div_pow, hrcoe, div_self (pow_ne_zero 3 hx_ne)]
  obtain ⟨z0F, hz0F⟩ := hz0_mem
  have hdiv_mem : algebraMap F Qbar r / x ∈ (algebraMap F Qbar).range := by
    rcases root_cube_eq_one_cases hz0sq hdiv3 with h1 | h2 | h3
    · exact ⟨1, by rw [map_one, h1]⟩
    · exact ⟨z0F, by rw [hz0F, h2]⟩
    · exact ⟨z0F ^ 2, by rw [map_pow, hz0F, h3]⟩
  obtain ⟨d, hd⟩ := hdiv_mem
  have hd_ne : d ≠ 0 := fun h => by
    rw [h, map_zero] at hd
    rw [← hd, zero_pow (by norm_num)] at hdiv3
    exact zero_ne_one hdiv3
  have hdiv_ne : algebraMap F Qbar r / x ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num)] at hdiv3
    exact zero_ne_one hdiv3
  have hr_ne : algebraMap F Qbar r ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num)] at hrcoe
    exact pow_ne_zero 3 hx_ne hrcoe.symm
  apply hx_not
  refine ⟨r / d, ?_⟩
  rw [map_div₀, hd]
  field_simp [hx_ne, hdiv_ne, hr_ne]

lemma cube_extension_step (E : Type u) (Qbar : Type u) [Field E] [Field Qbar] [Algebra E Qbar]
    {z0 x y : Qbar} (hz0_mem : ∃ c : E, algebraMap E Qbar c = z0)
    (hz0sq : z0 ^ 2 + z0 + 1 = 0) {a : E} (hx3 : x ^ 3 = algebraMap E Qbar a)
    (hy3 : y ^ 3 = x) (hx_ne : x ≠ 0) (hx_not : x ∉ (algebraMap E Qbar).range)
    (hx_int : IsIntegral E x) :
    Module.finrank E (IntermediateField.adjoin E {x}) = 3 ∧
      y ∉ IntermediateField.adjoin E {x} := by
  let P : E[X] := X ^ 3 - C a
  have hno_root : ∀ r : E, ¬ P.IsRoot r := fun r hr => by
    have hr3 : r ^ 3 = a := sub_eq_zero.mp (by simpa [P] using hr)
    exact no_cube_root_in_subfield hz0_mem hz0sq hx3 hx_ne hx_not r
      (by rw [← map_pow, hr3])
  have hPdeg : P.natDegree = 3 := natDegree_X_pow_sub_C
  have hPirr : Irreducible P :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hPdeg]; decide) hno_root
  have hPmonic : P.Monic := monic_X_pow_sub_C a (by norm_num)
  have haeval : aeval x P = 0 := by simp [P, hx3]
  have hmin : minpoly E x = P :=
    (minpoly.eq_of_irreducible_of_monic hPirr haeval hPmonic).symm
  have hfin : Module.finrank E (IntermediateField.adjoin E {x}) = 3 := by
    rw [IntermediateField.adjoin.finrank hx_int, hmin, hPdeg]
  refine ⟨hfin, fun hy_mem => ?_⟩
  let F := IntermediateField.adjoin E {x}
  let yF : F := ⟨y, hy_mem⟩
  let pb := IntermediateField.adjoin.powerBasis hx_int
  have hyF3 : yF ^ 3 = pb.gen := Subtype.ext (by
    rw [IntermediateField.adjoin.powerBasis_gen]
    exact hy3)
  have hnorm_pow : Algebra.norm E yF ^ 3 = Algebra.norm E pb.gen := by
    rw [← map_pow, hyF3]
  have hmin_gen : minpoly E pb.gen = P := by
    rw [IntermediateField.adjoin.powerBasis_gen, minpoly_eq]
    exact hmin
  have hdim : pb.dim = 3 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin, hPdeg]
  have hnorm_gen : Algebra.norm E pb.gen = a := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmin_gen, hdim]
    simp [P]
    ring
  rw [hnorm_gen] at hnorm_pow
  refine hno_root (Algebra.norm E yF) ?_
  rw [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C]
  exact sub_eq_zero.mpr hnorm_pow

end AlgebraicRoots

section FiniteGroupHelpers

private lemma eq_prime_pow_of_prime_dvd_eq {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ m → q = p) : ∃ s : ℕ, m = p ^ s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases eq_or_ne m 1 with rfl | hm1
      · exact ⟨0, by simp⟩
      · have hmin_prime : m.minFac.Prime := Nat.minFac_prime hm1
        have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
        have hmin_eq : m.minFac = p := hdiv m.minFac hmin_prime hmin_dvd
        have hp_dvd : p ∣ m := hmin_eq ▸ hmin_dvd
        have hdiv_lt : m / p < m := Nat.div_lt_self hm hp.one_lt
        have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hp_dvd) hp.pos
        obtain ⟨s, hs⟩ := ih (m / p) hdiv_lt hdiv_pos fun q hq hqm =>
          hdiv q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hp_dvd))
        exact ⟨s + 1, by rw [pow_succ', ← hs, Nat.mul_div_cancel' hp_dvd]⟩

private lemma cyclic_three_pow_of_unique_max {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (hNne : N ≠ ⊤) (hNidx : Nat.card G = 3 * Nat.card N)
    (hmax : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ N) :
    (∃ g : G, Subgroup.zpowers g = ⊤) ∧ ∃ s : ℕ, Nat.card G = 3 ^ s := by
  have hg : ∃ g : G, g ∉ N := by
    by_contra h
    push Not at h
    exact hNne (top_le_iff.mp fun x _ => h x)
  obtain ⟨g, hgN⟩ := hg
  have hgen : Subgroup.zpowers g = ⊤ := by
    by_contra hne
    exact hgN (hmax _ hne (Subgroup.mem_zpowers g))
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hgen, Subgroup.card_top]
  refine ⟨⟨g, hgen⟩, eq_prime_pow_of_prime_dvd_eq Nat.card_pos (by norm_num) fun p hp hpdvd => ?_⟩
  by_contra hp3
  let H : Subgroup G := Subgroup.zpowers (g ^ p)
  have hcardH : Nat.card H = Nat.card G / p := by
    rw [Nat.card_zpowers, orderOf_pow, hord, Nat.gcd_eq_right hpdvd]
  have hHlt : Nat.card H < Nat.card G := by
    rw [hcardH]
    exact Nat.div_lt_self Nat.card_pos hp.one_lt
  have hHne : H ≠ ⊤ := fun h => by
    rw [h, Subgroup.card_top] at hHlt
    exact lt_irrefl _ hHlt
  have hHdvd : Nat.card H ∣ Nat.card N := Subgroup.card_dvd_of_le (hmax H hHne)
  have hp_dvd_N : p ∣ Nat.card N := by
    rw [hNidx] at hpdvd
    exact (hp.dvd_mul.mp hpdvd).resolve_left fun h3 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3)
  obtain ⟨k, hk⟩ := hp_dvd_N
  have hk_pos : 0 < k := by
    have hN_pos : 0 < Nat.card N := Nat.card_pos
    rw [hk] at hN_pos
    exact Nat.pos_of_mul_pos_left hN_pos
  have hcardH_eq : Nat.card H = 3 * k := by
    rw [hcardH, hNidx, hk]
    have : 3 * (p * k) = p * (3 * k) := by ring
    rw [this, Nat.mul_div_cancel_left _ hp.pos]
  rw [hcardH_eq, hk] at hHdvd
  have h3p : 3 ∣ p := Nat.dvd_of_mul_dvd_mul_right hk_pos hHdvd
  exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p).symm

private lemma subgroup_eq_of_zpowers_top_of_card_eq {G : Type*} [Group G] [Finite G]
    {g : G} (hg : Subgroup.zpowers g = ⊤) {H₁ H₂ : Subgroup G}
    (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  have : Fintype G := Fintype.ofFinite G
  have hord : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  set d := Nat.card H₁
  have hd_pos : 0 < d := Nat.card_pos
  have hd_dvd : d ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H₁
  set k := Nat.card G / d
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd_dvd) hd_pos
  have hkd : k * d = Nat.card G := Nat.div_mul_cancel hd_dvd
  let K : Subgroup G := Subgroup.zpowers (g ^ k)
  have hcardK : Nat.card K = d := by
    rw [Nat.card_zpowers, orderOf_pow, hord, ← hkd, Nat.gcd_eq_right (dvd_mul_right k d),
      Nat.mul_div_cancel_left _ hk_pos]
  have sub_eq_K : ∀ H : Subgroup G, Nat.card H = d → H = K := fun H hHd => by
    have : Fintype H := Fintype.ofFinite H
    have hle : H ≤ K := fun x hx => by
      have hx_mem : x ∈ Subgroup.zpowers g := hg ▸ Subgroup.mem_top x
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
      have hpow : (⟨g ^ n, hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
      have hxpow : (g ^ n) ^ d = 1 := by
        rw [← hHd, Nat.card_eq_fintype_card]
        exact congr_arg Subtype.val hpow
      rw [← zpow_natCast, ← zpow_mul] at hxpow
      have hdvd_ord : (orderOf g : ℤ) ∣ n * d := orderOf_dvd_iff_zpow_eq_one.mpr hxpow
      rw [hord, ← hkd, Nat.cast_mul] at hdvd_ord
      have hkdvd : (k : ℤ) ∣ n :=
        Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hd_pos.ne') hdvd_ord
      obtain ⟨t, rfl⟩ := hkdvd
      rw [Subgroup.mem_zpowers_iff]
      exact ⟨t, by rw [← zpow_natCast, ← zpow_mul]⟩
    have hcard_K_le : Nat.card K ≤ Nat.card H := by rw [hHd, hcardK]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_K_le
  exact (sub_eq_K H₁ rfl).trans (sub_eq_K H₂ hcard.symm).symm

end FiniteGroupHelpers

section TowerStructure

variable (K Qbar : Type u) [Field K] [Field Qbar] [Algebra K Qbar]
  [IsAlgClosed Qbar] [CharZero K] [Algebra.IsAlgebraic K Qbar]

omit [IsAlgClosed Qbar] [CharZero K] [Algebra.IsAlgebraic K Qbar] in
private lemma comap_map_eq_of_le {M : IntermediateField K Qbar}
    (A : IntermediateField K Qbar) (hAM : A ≤ M) :
    (A.comap (IsScalarTower.toAlgHom K M Qbar)).map (IsScalarTower.toAlgHom K M Qbar) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hAM hx⟩, hx, rfl⟩

private def comapInclusionEquiv {M : IntermediateField K Qbar}
    (A : IntermediateField K Qbar) (hAM : A ≤ M) :
    A ≃ₐ[K] A.comap (IsScalarTower.toAlgHom K M Qbar) where
  toFun x := ⟨⟨x.1, hAM x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [IsAlgClosed Qbar] [CharZero K] in
private lemma z_tower {z : ℕ → Qbar}
    (hz0_mem : z 0 ∈ (⊥ : IntermediateField K Qbar))
    (hz1_not : z 1 ∉ (⊥ : IntermediateField K Qbar))
    (hz0sq : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n) :
    ∀ n : ℕ, Module.finrank K (IntermediateField.adjoin K {z n}) = 3 ^ n ∧
      z (n + 1) ∉ IntermediateField.adjoin K {z n} := by
  intro n
  induction n with
  | zero =>
      have hbot : IntermediateField.adjoin K {z 0} = ⊥ := by
        rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact hz0_mem
      rw [hbot, pow_zero]
      exact ⟨IntermediateField.finrank_bot, fun hz1 => hz1_not hz1⟩
  | succ n ih =>
      set En := IntermediateField.adjoin K {z n}
      set En1 := IntermediateField.adjoin K {z (n + 1)}
      have hEn_le : En ≤ En1 := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        rw [← hzstep n]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self K (z (n + 1))) 3
      have hz0_En : ∃ c : En, algebraMap En Qbar c = z 0 := by
        have hz0_in : z 0 ∈ En := le_trans (bot_le : ⊥ ≤ En) (fun _ h => h) hz0_mem
        exact ⟨⟨z 0, hz0_in⟩, rfl⟩
      have hzn_mem : z n ∈ En := IntermediateField.mem_adjoin_simple_self K (z n)
      have : Algebra.IsAlgebraic En Qbar := Algebra.IsAlgebraic.tower_top (K := K) En
      obtain ⟨hstep_rank, hz2_not_step⟩ := cube_extension_step (↥En) Qbar
        hz0_En hz0sq (a := ⟨z n, hzn_mem⟩) (hzstep n) (hzstep (n + 1))
        (z_ne_zero hz0sq hzstep (n + 1))
        (by
          rintro ⟨c, hc⟩
          exact ih.2 (hc ▸ c.2))
        (Algebra.IsIntegral.isIntegral (R := ↥En) (z (n + 1)))
      have hstep_eq : (IntermediateField.adjoin (↥En) ({z (n + 1)} : Set Qbar)).restrictScalars K = En1 := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup]
        exact sup_eq_right.mpr hEn_le
      have hfin_step : En.relfinrank En1 = 3 := by
        rw [IntermediateField.relfinrank_eq_finrank_of_le hEn_le]
        let iso : ↥(IntermediateField.extendScalars hEn_le) ≃ₗ[↥En]
            ↥(IntermediateField.adjoin (↥En) ({z (n + 1)} : Set Qbar)) :=
          { toFun := fun x => ⟨x.1, by
              change x.1 ∈ (IntermediateField.adjoin (↥En) ({z (n + 1)} : Set Qbar)).restrictScalars K
              rw [hstep_eq]
              exact x.2⟩
            invFun := fun x => ⟨x.1, by
              change x.1 ∈ En1
              rw [← hstep_eq]
              exact x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [LinearEquiv.finrank_eq iso, hstep_rank]
      have hfin_En1 : Module.finrank K En1 = 3 ^ (n + 1) := by
        rw [← IntermediateField.finrank_bot_mul_relfinrank hEn_le, ih.1, hfin_step, pow_succ]
      refine ⟨hfin_En1, fun hz2 => hz2_not_step ?_⟩
      change z (n + 2) ∈ (IntermediateField.adjoin (↥En) {z (n + 1)}).restrictScalars K
      rw [hstep_eq]
      exact hz2

private lemma galois_cyclic_3group {z : ℕ → Qbar}
    (hz0_mem : z 0 ∈ (⊥ : IntermediateField K Qbar))
    (hz1_not : z 1 ∉ (⊥ : IntermediateField K Qbar))
    (hz0sq : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n)
    (hmem_z1 : ∀ E : IntermediateField K Qbar, E ≠ ⊥ → z 1 ∈ E)
    (E : IntermediateField K Qbar) [FiniteDimensional K E] :
    ∃ M : IntermediateField K Qbar, E ≤ M ∧ IntermediateField.adjoin K {z 1} ≤ M ∧
      FiniteDimensional K M ∧ IsGalois K M ∧
      (∃ g : M ≃ₐ[K] M, Subgroup.zpowers g = ⊤) ∧
      (∃ s : ℕ, Nat.card (M ≃ₐ[K] M) = 3 ^ s) := by
  have : Normal K Qbar := by
    have : IsAlgClosure K Qbar := ⟨‹_›, ‹_›⟩
    exact IsAlgClosure.normal K Qbar
  let F₁ := IntermediateField.adjoin K {z 1}
  have : FiniteDimensional K F₁ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z 1))
  have : FiniteDimensional K ↥(E ⊔ F₁) := IntermediateField.finiteDimensional_sup E F₁
  let M : IntermediateField K Qbar := IntermediateField.normalClosure K ↥(E ⊔ F₁) Qbar
  have hEF_le_M : E ⊔ F₁ ≤ M := by
    have hf := AlgHom.fieldRange_le_normalClosure (IsScalarTower.toAlgHom K ↥(E ⊔ F₁) Qbar)
    intro x hx
    exact hf ⟨⟨x, hx⟩, rfl⟩
  have hE_le_M : E ≤ M := le_trans le_sup_left hEF_le_M
  have hF₁_le_M : F₁ ≤ M := le_trans le_sup_right hEF_le_M
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K ↥(E ⊔ F₁) Qbar
  have : Normal K M := normalClosure.normal K ↥(E ⊔ F₁) Qbar
  have : Algebra.IsSeparable K M := inferInstance
  have : IsGalois K M := ⟨⟩
  let incl : M →ₐ[K] Qbar := IsScalarTower.toAlgHom K M Qbar
  let F₁M : IntermediateField K M :=
    IntermediateField.adjoin K {⟨z 1, hF₁_le_M (IntermediateField.mem_adjoin_simple_self K (z 1))⟩}
  let N : Subgroup (M ≃ₐ[K] M) := F₁M.fixingSubgroup
  have hF₁M_map : F₁M.map incl = F₁ := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact IntermediateField.mem_adjoin_simple_self K (z 1)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨⟨z 1, hF₁_le_M (IntermediateField.mem_adjoin_simple_self K (z 1))⟩,
        IntermediateField.mem_adjoin_simple_self K _, rfl⟩
  have eF₁M : F₁M ≃ₐ[K] F₁ :=
    (IntermediateField.equivMap F₁M incl).trans (IntermediateField.equivOfEq hF₁M_map)
  have hF₁_rank : Module.finrank K F₁ = 3 :=
    (z_tower K Qbar hz0_mem hz1_not hz0sq hzstep 1).1
  have hF₁M_rank : Module.finrank K F₁M = 3 := by
    rw [LinearEquiv.finrank_eq eF₁M.toLinearEquiv, hF₁_rank]
  have hcardG : Nat.card (M ≃ₐ[K] M) = Module.finrank K M :=
    IsGalois.card_aut_eq_finrank K M
  have hcardN : Nat.card N = Module.finrank F₁M M := by
    have := IntermediateField.finrank_fixedField_eq_card N
    rw [IsGalois.fixedField_fixingSubgroup F₁M] at this
    exact this.symm
  have hNidx : Nat.card (M ≃ₐ[K] M) = 3 * Nat.card N := by
    rw [hcardG, hcardN, ← hF₁M_rank, Module.finrank_mul_finrank K F₁M M]
  have hNne : N ≠ ⊤ := fun h => by
    rw [h, Subgroup.card_top] at hNidx
    have hpos : 0 < Nat.card (M ≃ₐ[K] M) := Nat.card_pos
    omega
  have hmax_N : ∀ H : Subgroup (M ≃ₐ[K] M), H ≠ ⊤ → H ≤ N := fun H hHne => by
    set fixH : IntermediateField K M := IntermediateField.fixedField H
    have hfix_ne : fixH ≠ ⊥ := fun hbot => by
      apply hHne
      rw [← IntermediateField.fixingSubgroup_fixedField H,
        show IntermediateField.fixedField H = ⊥ from hbot, IntermediateField.fixingSubgroup_bot]
    let fixQ : IntermediateField K Qbar := fixH.map incl
    have hfixQ_ne : fixQ ≠ ⊥ := fun hbot => by
      apply hfix_ne
      rw [eq_bot_iff]
      intro x hx
      have hxQ : (x : Qbar) ∈ fixQ := ⟨x, hx, rfl⟩
      rw [hbot, IntermediateField.mem_bot] at hxQ
      obtain ⟨k, hk⟩ := hxQ
      exact IntermediateField.mem_bot.mpr ⟨k, Subtype.ext hk⟩
    have hz1Q : z 1 ∈ fixQ := hmem_z1 fixQ hfixQ_ne
    obtain ⟨y, hyH, hy_eq⟩ := hz1Q
    have hF₁M_le : F₁M ≤ fixH := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      have hxy : (⟨z 1, hF₁_le_M (IntermediateField.mem_adjoin_simple_self K (z 1))⟩ : M) = y :=
        Subtype.ext hy_eq.symm
      rw [hxy]
      exact hyH
    exact fun σ hσ ⟨x, hx⟩ => (hF₁M_le hx) ⟨σ, hσ⟩
  obtain ⟨hg, hs⟩ := cyclic_three_pow_of_unique_max N hNne hNidx hmax_N
  exact ⟨M, hE_le_M, hF₁_le_M, inferInstance, inferInstance, hg, hs⟩

private lemma exists_finrank_eq_three_pow_and_eq_adjoin {z : ℕ → Qbar}
    (hz0_mem : z 0 ∈ (⊥ : IntermediateField K Qbar))
    (hz1_not : z 1 ∉ (⊥ : IntermediateField K Qbar))
    (hz0sq : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n)
    (hmem_z1 : ∀ E : IntermediateField K Qbar, E ≠ ⊥ → z 1 ∈ E)
    (E : IntermediateField K Qbar) [FiniteDimensional K E] :
    ∃ r : ℕ, Module.finrank K E = 3 ^ r ∧ E = IntermediateField.adjoin K {z r} := by
  obtain ⟨M₀, hEM₀, _, _, hGal₀, _, s₀, hs₀⟩ :=
    galois_cyclic_3group K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 E
  let EM₀ := E.comap (IsScalarTower.toAlgHom K M₀ Qbar)
  have hfin_dvd : Module.finrank K E ∣ 3 ^ s₀ := by
    have hrk : Module.finrank K EM₀ = Module.finrank K E :=
      (LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar E hEM₀).toLinearEquiv).symm
    rw [← hs₀, IsGalois.card_aut_eq_finrank K M₀, ← hrk,
      ← Module.finrank_mul_finrank K EM₀ M₀]
    exact dvd_mul_right _ _
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hfin_dvd
  set Zr := IntermediateField.adjoin K {z r}
  have : FiniteDimensional K Zr :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z r))
  have : FiniteDimensional K ↥(E ⊔ Zr) := IntermediateField.finiteDimensional_sup E Zr
  obtain ⟨M, hsupM, _, _, hGalM, ⟨g, hg⟩, _⟩ :=
    galois_cyclic_3group K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 (E ⊔ Zr)
  have hEM : E ≤ M := le_trans le_sup_left hsupM
  have hZrM : Zr ≤ M := le_trans le_sup_right hsupM
  let incl : M →ₐ[K] Qbar := IsScalarTower.toAlgHom K M Qbar
  let EM := E.comap incl
  let ZrM := Zr.comap incl
  have hfinEM : Module.finrank K EM = 3 ^ r := by
    rw [← LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar E hEM).toLinearEquiv, hr]
  have hfinZrM : Module.finrank K ZrM = 3 ^ r := by
    rw [← LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar Zr hZrM).toLinearEquiv,
      (z_tower K Qbar hz0_mem hz1_not hz0sq hzstep r).1]
  have hcard_eq : Nat.card EM.fixingSubgroup = Nat.card ZrM.fixingSubgroup := by
    have h1 : Nat.card EM.fixingSubgroup * 3 ^ r = Module.finrank K M := by
      have hc := IntermediateField.finrank_fixedField_eq_card EM.fixingSubgroup
      rw [IsGalois.fixedField_fixingSubgroup EM] at hc
      rw [← hc, ← hfinEM, mul_comm, Module.finrank_mul_finrank K EM M]
    have h2 : Nat.card ZrM.fixingSubgroup * 3 ^ r = Module.finrank K M := by
      have hc := IntermediateField.finrank_fixedField_eq_card ZrM.fixingSubgroup
      rw [IsGalois.fixedField_fixingSubgroup ZrM] at hc
      rw [← hc, ← hfinZrM, mul_comm, Module.finrank_mul_finrank K ZrM M]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) r) (h1.trans h2.symm)
  have hsub_eq : EM.fixingSubgroup = ZrM.fixingSubgroup :=
    subgroup_eq_of_zpowers_top_of_card_eq hg hcard_eq
  have hEM_eq_ZrM : EM = ZrM := by
    rw [← IsGalois.fixedField_fixingSubgroup EM, hsub_eq, IsGalois.fixedField_fixingSubgroup ZrM]
  refine ⟨r, hr, ?_⟩
  have hmap_eq := congrArg (IntermediateField.map incl) hEM_eq_ZrM
  rwa [comap_map_eq_of_le K Qbar E hEM, comap_map_eq_of_le K Qbar Zr hZrM] at hmap_eq

private lemma not_listedClass_of_tower {z : ℕ → Qbar}
    (hz0_mem : z 0 ∈ (⊥ : IntermediateField K Qbar))
    (hz1_not : z 1 ∉ (⊥ : IntermediateField K Qbar))
    (hz0sq : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n)
    (hmem_z1 : ∀ E : IntermediateField K Qbar, E ≠ ⊥ → z 1 ∈ E) :
    ¬ OMA.S_mo_511709.ListedClass K := by
  rintro (hAC | hRC | ⟨F, hF, hfin, hAlg, _⟩)
  · obtain ⟨z0K, hz0K⟩ := IntermediateField.mem_bot.mp hz0_mem
    have hdeg : (X ^ 3 - C z0K : K[X]).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (by norm_num)]
      decide
    obtain ⟨r, hr⟩ := @IsAlgClosed.exists_root K _ hAC _ hdeg
    have hr3 : r ^ 3 = z0K := sub_eq_zero.mp (by simpa using hr)
    exact no_cube_root_in_subfield (F := K) ⟨z0K, hz0K⟩ hz0sq (hzstep 0)
      (z_ne_zero hz0sq hzstep 1) (fun ⟨k, hk⟩ => hz1_not (IntermediateField.mem_bot.mpr ⟨k, hk⟩)) r
      (by rw [← map_pow, hr3, hz0K])
  · have hdeg : (X ^ 2 + 1 : Qbar[X]).degree ≠ 0 := by
      intro h0
      have hc : (X ^ 2 + 1 : Qbar[X]).coeff 2 = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_eq_zero_iff_degree_le_zero.mpr h0.le]; norm_num)
      rw [coeff_add, coeff_X_pow, coeff_one] at hc
      norm_num at hc
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : Qbar[X]) hdeg
    have hi2 : i ^ 2 + 1 = 0 := by simpa using hi
    let Ei := IntermediateField.adjoin K {i}
    have : FiniteDimensional K Ei :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
    obtain ⟨r, hr, _⟩ :=
      exists_finrank_eq_three_pow_and_eq_adjoin K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 Ei
    have hle2 : Module.finrank K Ei ≤ 2 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral i)]
      have hdvd : minpoly K i ∣ (X ^ 2 + 1 : K[X]) := by
        refine minpoly.dvd _ _ ?_
        simp [hi2]
      have hne : (X ^ 2 + 1 : K[X]) ≠ 0 := by
        intro h0
        have hc := congr_arg (fun p : K[X] => p.coeff 2) h0
        rw [coeff_add, coeff_X_pow, coeff_one, coeff_zero] at hc
        norm_num at hc
      calc
        (minpoly K i).natDegree ≤ (X ^ 2 + 1 : K[X]).natDegree :=
          natDegree_le_of_dvd hdvd hne
        _ ≤ 2 := by
          refine le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
    have hr0 : r = 0 := by
      by_contra hr_ne
      have h3le : 3 ≤ 3 ^ r := le_self_pow₀ (by norm_num) hr_ne
      omega
    have hfin1 : Module.finrank K Ei = 1 := by rw [hr, hr0, pow_zero]
    have hbot : Ei = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin1
    have hi_mem : i ∈ (⊥ : IntermediateField K Qbar) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self K i
    obtain ⟨i₀, hi₀⟩ := IntermediateField.mem_bot.mp hi_mem
    have hi₀sq : i₀ ^ 2 = -1 := by
      apply (algebraMap K Qbar).injective
      rw [map_pow, hi₀, map_neg, map_one]
      exact eq_neg_of_add_eq_zero_left hi2
    have hsq : IsSumSq (-1 : K) := hi₀sq ▸ IsSquare.isSumSq ⟨i₀, by rw [sq]⟩
    exact @IsSemireal.not_isSumSq_neg_one K _ _ _ hRC.toIsSemireal hsq
  · have : Infinite ℕ := inferInstance
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (n : F))
    have hex : ∃ n : ℕ, n ≠ 0 ∧ (n : F) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨b - a, Nat.sub_ne_zero_of_lt hlt, by rw [Nat.cast_sub hlt.le, sub_eq_zero, heq]⟩
      · exact ⟨a - b, Nat.sub_ne_zero_of_lt hlt, by rw [Nat.cast_sub hlt.le, sub_eq_zero, ← heq]⟩
    obtain ⟨n, hn0, hnF⟩ := hex
    have hnK : (n : K) = 0 := by
      rw [← map_natCast (algebraMap F K), hnF, map_zero]
    exact hn0 (Nat.cast_eq_zero.mp hnK)

private lemma quotient_pow_surj_of_prime_surj {G : Type*} [CommGroup G]
    (hprime : ∀ p : ℕ, p.Prime → Function.Surjective fun x : G => x ^ p) :
    ∀ {n : ℕ}, n ≠ 0 → Function.Surjective fun x : G => x ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn0 g
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨g, pow_one g⟩
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        let m := n / p
        have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdvd) hp.pos).ne'
        have hmlt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
        obtain ⟨y, hy⟩ := ih m hmlt hm0 g
        obtain ⟨x, hx⟩ := hprime p hp y
        refine ⟨x, ?_⟩
        dsimp only at *
        rw [show n = p * m from (Nat.mul_div_cancel' hpdvd).symm, pow_mul, hx, hy]

omit [IsAlgClosed Qbar] [CharZero K] [Algebra.IsAlgebraic K Qbar] in
private lemma fixed_zpow_by_aut {M : IntermediateField K Qbar}
    (σ : M ≃ₐ[K] M) {y : M} (hσy : σ y = y) :
    ∀ τ ∈ Subgroup.zpowers σ, τ • y = y := fun τ hτ => by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
  clear hτ
  change (σ ^ k) y = y
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hσy, ih]
  | pred k ih =>
      have hinv : σ⁻¹ y = y := by conv_lhs => rw [← hσy]; simp
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

omit [IsAlgClosed Qbar] [CharZero K] [Algebra.IsAlgebraic K Qbar] in
private lemma mem_intermediate_of_index_three_aut
    {M : IntermediateField K Qbar} [FiniteDimensional K M] [IsGalois K M]
    {E F : IntermediateField K M} (hEF : E ≤ F)
    (hidx : Nat.card E.fixingSubgroup = 3 * Nat.card F.fixingSubgroup)
    {σ : M ≃ₐ[K] M} (hσE : σ ∈ E.fixingSubgroup) (hσF : σ ∉ F.fixingSubgroup)
    {y : M} (hyF : y ∈ F) (hσy : σ y = y) : y ∈ E := by
  set H := (E ⊔ IntermediateField.adjoin K {y}).fixingSubgroup
  have hHF : F.fixingSubgroup ≤ H := by
    apply IntermediateField.fixingSubgroup_antitone
    exact sup_le hEF (IntermediateField.adjoin_le_iff.mpr (by simpa using hyF))
  have hHE : H ≤ E.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left
  have hσH : σ ∈ H := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hfix : E ⊔ IntermediateField.adjoin K {y} ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      refine sup_le ?_ ?_
      · exact fun e he τ => by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp τ.2
          change (τ : M ≃ₐ[K] M) e = e
          rw [← hk]
          exact (Subgroup.zpow_mem E.fixingSubgroup hσE k) ⟨e, he⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro w hw
        rcases Set.mem_singleton_iff.mp hw with rfl
        exact fun τ => fixed_zpow_by_aut K Qbar σ hσy τ.1 τ.2
    exact (hfix hx) ⟨σ, Subgroup.mem_zpowers σ⟩
  have hlt : Nat.card F.fixingSubgroup < Nat.card H := by
    refine Nat.lt_of_le_of_ne (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hHF)) ?_
    intro hcard
    have heq : F.fixingSubgroup = H := Subgroup.eq_of_le_of_card_ge hHF hcard.ge
    exact hσF (heq ▸ hσH)
  have hdvd1 : Nat.card F.fixingSubgroup ∣ Nat.card H := Subgroup.card_dvd_of_le hHF
  have hdvd2 : Nat.card H ∣ 3 * Nat.card F.fixingSubgroup := by
    rw [← hidx]
    exact Subgroup.card_dvd_of_le hHE
  obtain ⟨t, ht⟩ := hdvd1
  have hposF : 0 < Nat.card F.fixingSubgroup := Nat.card_pos
  have ht_gt : 1 < t := by
    rw [ht] at hlt
    exact (Nat.lt_mul_iff_one_lt_right hposF).mp hlt
  have ht_dvd : t ∣ 3 := by
    rw [ht, mul_comm (Nat.card F.fixingSubgroup) t] at hdvd2
    exact Nat.dvd_of_mul_dvd_mul_right hposF hdvd2
  have ht3 : t = 3 := ((Nat.Prime.dvd_iff_eq (by norm_num) ht_gt.ne').mp ht_dvd).symm
  have hHE_card : Nat.card E.fixingSubgroup ≤ Nat.card H := by
    rw [hidx, ht, ht3, mul_comm]
  have hHE_eq : H = E.fixingSubgroup := Subgroup.eq_of_le_of_card_ge hHE hHE_card
  have hsup_eq : E ⊔ IntermediateField.adjoin K {y} = E := by
    rw [← IsGalois.fixedField_fixingSubgroup (E ⊔ IntermediateField.adjoin K {y}),
      show (E ⊔ IntermediateField.adjoin K {y}).fixingSubgroup = E.fixingSubgroup from hHE_eq,
      IsGalois.fixedField_fixingSubgroup E]
  have hy_sup : y ∈ E ⊔ IntermediateField.adjoin K {y} :=
    (le_sup_right : IntermediateField.adjoin K {y} ≤ E ⊔ IntermediateField.adjoin K {y})
      (IntermediateField.mem_adjoin_simple_self K y)
  rwa [hsup_eq] at hy_sup

private lemma divisibleModuloTorsion_of_tower {z : ℕ → Qbar}
    (hz0_mem : z 0 ∈ (⊥ : IntermediateField K Qbar))
    (hz1_not : z 1 ∉ (⊥ : IntermediateField K Qbar))
    (hz0sq : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n)
    (hmem_z1 : ∀ E : IntermediateField K Qbar, E ≠ ⊥ → z 1 ∈ E) :
    OMA.S_mo_511709.DivisibleModuloTorsion K := by
  intro L hL hAlg hFin
  let φ : L →ₐ[K] Qbar := IsAlgClosed.lift
  let E : IntermediateField K Qbar := φ.fieldRange
  let e : L ≃ₐ[K] E := φ.equivFieldRange
  have : FiniteDimensional K E := LinearEquiv.finiteDimensional e.toLinearEquiv
  let qE : (Eˣ ⧸ CommGroup.torsion Eˣ) ≃* (Lˣ ⧸ CommGroup.torsion Lˣ) :=
    QuotientGroup.congr (CommGroup.torsion Eˣ) (CommGroup.torsion Lˣ)
      (Units.mapEquiv e.symm.toMulEquiv) (Units.mapEquiv e.symm.toMulEquiv).map_torsion
  suffices hrootE : Nonempty (RootableBy (Eˣ ⧸ CommGroup.torsion Eˣ) ℕ) by
    obtain ⟨rE⟩ := hrootE
    refine ⟨{
      root := fun x n => qE (rE.root (qE.symm x) n)
      root_zero := fun x => by simp [rE.root_zero]
      root_cancel := fun x hn => by
        rw [← map_pow, rE.root_cancel _ hn, MulEquiv.apply_symm_apply] }⟩
  refine ⟨rootableByOfPowLeftSurj _ _ (quotient_pow_surj_of_prime_surj fun p hp => ?_)⟩
  intro qx
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qx
  obtain ⟨r, hr_rank, hE_eq⟩ :=
    exists_finrank_eq_three_pow_and_eq_adjoin K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 E
  by_cases hp3 : p = 3
  · subst hp3
    by_cases hcube : ∃ c : E, c ^ 3 = (a : E)
    · obtain ⟨c, hc⟩ := hcube
      have hc0 : c ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num)] at hc
        exact a.ne_zero hc.symm
      refine ⟨QuotientGroup.mk (Units.mk0 c hc0), ?_⟩
      dsimp only
      rw [← QuotientGroup.mk_pow]
      congr 1
      exact Units.ext hc
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qbar) (by norm_num : 0 < 3)
      obtain ⟨yα, hyα⟩ := IsAlgClosed.exists_pow_nat_eq α (by norm_num : 0 < 3)
      have hz0_E : ∃ c : E, algebraMap E Qbar c = z 0 := by
        have h : z 0 ∈ E := le_trans (bot_le : ⊥ ≤ E) (fun _ hx => hx) hz0_mem
        exact ⟨⟨z 0, h⟩, rfl⟩
      have hα_not_E : α ∉ (algebraMap E Qbar).range := by
        rintro ⟨c, hc⟩
        apply hcube ⟨c, Subtype.ext _⟩
        change (c : Qbar) ^ 3 = (a : Qbar)
        have hc' : (c : Qbar) = α := hc
        rw [hc', hα]
      have : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := K) E
      obtain ⟨hstep_rank, _⟩ := cube_extension_step (↥E) Qbar hz0_E hz0sq hα
        hyα (fun h => by rw [h, zero_pow (by norm_num)] at hα; exact a.ne_zero (Subtype.ext hα.symm))
        hα_not_E (Algebra.IsIntegral.isIntegral (R := ↥E) α)
      let F₁ : IntermediateField K Qbar := E ⊔ IntermediateField.adjoin K {α}
      have hEF₁ : E ≤ F₁ := le_sup_left
      have hF₁_eq : (IntermediateField.adjoin (↥E) ({α} : Set Qbar)).restrictScalars K = F₁ := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      have hfin_E_F₁ : E.relfinrank F₁ = 3 := by
        rw [IntermediateField.relfinrank_eq_finrank_of_le hEF₁]
        let iso : ↥(IntermediateField.extendScalars hEF₁) ≃ₗ[↥E]
            ↥(IntermediateField.adjoin (↥E) ({α} : Set Qbar)) :=
          { toFun := fun x => ⟨x.1, by
              change x.1 ∈ (IntermediateField.adjoin (↥E) ({α} : Set Qbar)).restrictScalars K
              rw [hF₁_eq]
              exact x.2⟩
            invFun := fun x => ⟨x.1, by
              change x.1 ∈ F₁
              rw [← hF₁_eq]
              exact x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        rw [LinearEquiv.finrank_eq iso, hstep_rank]
      have hfin_F₁ : Module.finrank K F₁ = 3 ^ (r + 1) := by
        rw [← IntermediateField.finrank_bot_mul_relfinrank hEF₁, hr_rank, hfin_E_F₁, pow_succ]
      let F₂ := IntermediateField.adjoin K {z (r + 1)}
      have hfin_F₂ : Module.finrank K F₂ = 3 ^ (r + 1) :=
        (z_tower K Qbar hz0_mem hz1_not hz0sq hzstep (r + 1)).1
      have hE_le_F₂ : E ≤ F₂ := by
        rw [hE_eq, IntermediateField.adjoin_le_iff]
        intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        rw [← hzstep r]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self K (z (r + 1))) 3
      have : FiniteDimensional K F₁ := Module.finite_of_finrank_pos (by rw [hfin_F₁]; positivity)
      have : FiniteDimensional K F₂ :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z (r + 1)))
      have : FiniteDimensional K ↥(F₁ ⊔ F₂) := IntermediateField.finiteDimensional_sup F₁ F₂
      obtain ⟨M, hsupM, _, _, hGalM, ⟨g, hg⟩, _⟩ :=
        galois_cyclic_3group K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 (F₁ ⊔ F₂)
      have hF₁M : F₁ ≤ M := le_trans le_sup_left hsupM
      have hF₂M : F₂ ≤ M := le_trans le_sup_right hsupM
      have hEM : E ≤ M := le_trans hE_le_F₂ hF₂M
      let incl : M →ₐ[K] Qbar := IsScalarTower.toAlgHom K M Qbar
      let EM := E.comap incl
      let F₁M := F₁.comap incl
      let F₂M := F₂.comap incl
      have hfinF₁M : Module.finrank K F₁M = 3 ^ (r + 1) := by
        rw [← LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar F₁ hF₁M).toLinearEquiv, hfin_F₁]
      have hfinF₂M : Module.finrank K F₂M = 3 ^ (r + 1) := by
        rw [← LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar F₂ hF₂M).toLinearEquiv, hfin_F₂]
      have hfinEM : Module.finrank K EM = 3 ^ r := by
        rw [← LinearEquiv.finrank_eq (comapInclusionEquiv K Qbar E hEM).toLinearEquiv, hr_rank]
      have hcard_F₁F₂ : Nat.card F₁M.fixingSubgroup = Nat.card F₂M.fixingSubgroup := by
        have h1 : Nat.card F₁M.fixingSubgroup * 3 ^ (r + 1) = Module.finrank K M := by
          have hc := IntermediateField.finrank_fixedField_eq_card F₁M.fixingSubgroup
          rw [IsGalois.fixedField_fixingSubgroup F₁M] at hc
          rw [← hc, ← hfinF₁M, mul_comm, Module.finrank_mul_finrank K F₁M M]
        have h2 : Nat.card F₂M.fixingSubgroup * 3 ^ (r + 1) = Module.finrank K M := by
          have hc := IntermediateField.finrank_fixedField_eq_card F₂M.fixingSubgroup
          rw [IsGalois.fixedField_fixingSubgroup F₂M] at hc
          rw [← hc, ← hfinF₂M, mul_comm, Module.finrank_mul_finrank K F₂M M]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) (r + 1)) (h1.trans h2.symm)
      have hfix_eq : F₁M.fixingSubgroup = F₂M.fixingSubgroup :=
        subgroup_eq_of_zpowers_top_of_card_eq hg hcard_F₁F₂
      have hF₁M_eq_F₂M : F₁M = F₂M := by
        rw [← IsGalois.fixedField_fixingSubgroup F₁M, hfix_eq,
          IsGalois.fixedField_fixingSubgroup F₂M]
      have hEF₂M : EM ≤ F₂M := fun x hx => hE_le_F₂ hx
      have hidx : Nat.card EM.fixingSubgroup = 3 * Nat.card F₂M.fixingSubgroup := by
        have h1 : Nat.card EM.fixingSubgroup * 3 ^ r = Module.finrank K M := by
          have hc := IntermediateField.finrank_fixedField_eq_card EM.fixingSubgroup
          rw [IsGalois.fixedField_fixingSubgroup EM] at hc
          rw [← hc, ← hfinEM, mul_comm, Module.finrank_mul_finrank K EM M]
        have h2 : Nat.card F₂M.fixingSubgroup * 3 ^ (r + 1) = Module.finrank K M := by
          have hc := IntermediateField.finrank_fixedField_eq_card F₂M.fixingSubgroup
          rw [IsGalois.fixedField_fixingSubgroup F₂M] at hc
          rw [← hc, ← hfinF₂M, mul_comm, Module.finrank_mul_finrank K F₂M M]
        have hmul : Nat.card EM.fixingSubgroup * 3 ^ r =
            (3 * Nat.card F₂M.fixingSubgroup) * 3 ^ r := by
          rw [h1, ← h2, pow_succ]
          ring
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) r) hmul
      have hσ_ex : ∃ σ ∈ EM.fixingSubgroup, σ ∉ F₂M.fixingSubgroup := by
        by_contra h
        push Not at h
        have hle : EM.fixingSubgroup ≤ F₂M.fixingSubgroup := fun σ hσ => h σ hσ
        have hc : Nat.card EM.fixingSubgroup ≤ Nat.card F₂M.fixingSubgroup :=
          Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)
        rw [hidx] at hc
        have hpos : 0 < Nat.card F₂M.fixingSubgroup := Nat.card_pos
        omega
      obtain ⟨σ, hσE, hσF₂⟩ := hσ_ex
      have hσF₁ : σ ∉ F₁M.fixingSubgroup := hfix_eq ▸ hσF₂
      have hw_mem_M : z (r + 1) ∈ M := hF₂M (IntermediateField.mem_adjoin_simple_self K (z (r + 1)))
      have hα_mem_M : α ∈ M := hF₁M ((le_sup_right : IntermediateField.adjoin K {α} ≤ F₁)
        (IntermediateField.mem_adjoin_simple_self K α))
      have hz0_mem_M : z 0 ∈ M := le_trans (bot_le : ⊥ ≤ M) (fun _ h => h) hz0_mem
      let w : M := ⟨z (r + 1), hw_mem_M⟩
      let αM : M := ⟨α, hα_mem_M⟩
      let z0M : M := ⟨z 0, hz0_mem_M⟩
      have hz0M_sq : z0M ^ 2 + z0M + 1 = 0 := Subtype.ext hz0sq
      have hw_ne : w ≠ 0 := fun h => z_ne_zero hz0sq hzstep (r + 1) (congr_arg Subtype.val h)
      have hα_ne : αM ≠ 0 := fun h => by
        have hα0 : α = 0 := congr_arg Subtype.val h
        rw [hα0, zero_pow (by norm_num)] at hα
        exact a.ne_zero (Subtype.ext hα.symm)
      have hσw_ne : σ w ≠ w := fun h => by
        apply hσF₂
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hx' : x ∈ IntermediateField.adjoin K {w} := by
          have : (x : Qbar) ∈ F₂ := hx
          have hmap : (IntermediateField.adjoin K {w}).map incl = F₂ := by
            apply le_antisymm
            · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
              intro u hu
              rcases Set.mem_singleton_iff.mp hu with rfl
              exact IntermediateField.mem_adjoin_simple_self K (z (r + 1))
            · rw [IntermediateField.adjoin_le_iff]
              intro u hu
              rcases Set.mem_singleton_iff.mp hu with rfl
              exact ⟨w, IntermediateField.mem_adjoin_simple_self K w, rfl⟩
          rw [← hmap] at this
          obtain ⟨y, hy, hyx⟩ := this
          rwa [Subtype.ext hyx.symm]
        have hfix : IntermediateField.adjoin K {w} ≤
            IntermediateField.fixedField (Subgroup.zpowers σ) := by
          rw [IntermediateField.adjoin_le_iff]
          intro u hu
          rcases Set.mem_singleton_iff.mp hu with rfl
          exact fun τ => fixed_zpow_by_aut K Qbar σ h τ.1 τ.2
        exact (hfix hx') ⟨σ, Subgroup.mem_zpowers σ⟩
      have hσα_ne : σ αM ≠ αM := fun h => by
        apply hσF₁
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hle : F₁M ≤ EM ⊔ IntermediateField.adjoin K {αM} := by
          intro u hu
          have hu1 : (u : Qbar) ∈ F₁ := hu
          have hmap : (EM ⊔ IntermediateField.adjoin K {αM}).map incl = F₁ := by
            apply le_antisymm
            · rw [IntermediateField.map_le_iff_le_comap]
              refine sup_le ?_ ?_
              · exact fun t ht => (le_sup_left : E ≤ F₁) ht
              · rw [IntermediateField.adjoin_le_iff]
                intro t ht
                rcases Set.mem_singleton_iff.mp ht with rfl
                exact (le_sup_right : IntermediateField.adjoin K {α} ≤ F₁)
                  (IntermediateField.mem_adjoin_simple_self K α)
            · refine sup_le ?_ ?_
              · exact fun t ht => ⟨⟨t, hEM ht⟩,
                  (le_sup_left : EM ≤ EM ⊔ IntermediateField.adjoin K {αM}) ht, rfl⟩
              · rw [IntermediateField.adjoin_le_iff]
                intro t ht
                rcases Set.mem_singleton_iff.mp ht with rfl
                exact ⟨αM, (le_sup_right : IntermediateField.adjoin K {αM} ≤
                  EM ⊔ IntermediateField.adjoin K {αM}) (IntermediateField.mem_adjoin_simple_self K αM), rfl⟩
          have hu2 : (u : Qbar) ∈ (EM ⊔ IntermediateField.adjoin K {αM}).map incl := hmap ▸ hu1
          obtain ⟨v, hv, hvu⟩ := hu2
          rwa [Subtype.ext hvu.symm]
        have hfix : EM ⊔ IntermediateField.adjoin K {αM} ≤
            IntermediateField.fixedField (Subgroup.zpowers σ) := by
          refine sup_le ?_ ?_
          · exact fun e he τ => by
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp τ.2
              change (τ : M ≃ₐ[K] M) e = e
              rw [← hk]
              exact (Subgroup.zpow_mem EM.fixingSubgroup hσE k) ⟨e, he⟩
          · rw [IntermediateField.adjoin_le_iff]
            intro u hu
            rcases Set.mem_singleton_iff.mp hu with rfl
            exact fun τ => fixed_zpow_by_aut K Qbar σ h τ.1 τ.2
        exact (hfix (hle hx)) ⟨σ, Subgroup.mem_zpowers σ⟩
      have hzr_mem_E : z r ∈ E := by
        rw [hE_eq]; exact IntermediateField.mem_adjoin_simple_self K (z r)
      have hσw3 : (σ w) ^ 3 = w ^ 3 := by
        rw [← map_pow]
        refine hσE ⟨w ^ 3, ?_⟩
        change (w : Qbar) ^ 3 ∈ E
        rw [show (w : Qbar) ^ 3 = z r from hzstep r]
        exact hzr_mem_E
      have hσα3 : (σ αM) ^ 3 = αM ^ 3 := by
        rw [← map_pow]
        refine hσE ⟨αM ^ 3, ?_⟩
        change (αM : Qbar) ^ 3 ∈ E
        rw [hα]
        exact (a : E).2
      have huw3 : (σ w / w) ^ 3 = 1 := by rw [div_pow, hσw3, div_self (pow_ne_zero 3 hw_ne)]
      have huα3 : (σ αM / αM) ^ 3 = 1 := by rw [div_pow, hσα3, div_self (pow_ne_zero 3 hα_ne)]
      have huw_cases : σ w / w = z0M ∨ σ w / w = z0M ^ 2 := by
        rcases root_cube_eq_one_cases hz0M_sq huw3 with h1 | h2 | h3
        · exfalso; exact hσw_ne ((div_eq_one_iff_eq hw_ne).mp h1)
        · exact Or.inl h2
        · exact Or.inr h3
      have huα_cases : σ αM / αM = z0M ∨ σ αM / αM = z0M ^ 2 := by
        rcases root_cube_eq_one_cases hz0M_sq huα3 with h1 | h2 | h3
        · exfalso; exact hσα_ne ((div_eq_one_iff_eq hα_ne).mp h1)
        · exact Or.inl h2
        · exact Or.inr h3
      have hzr_unit_tors : Units.mk0 (⟨z r, hzr_mem_E⟩ : E)
          (fun h => z_ne_zero hz0sq hzstep r (congr_arg Subtype.val h)) ∈ CommGroup.torsion Eˣ := by
        rw [CommGroup.mem_torsion]
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨3 ^ (r + 1), pow_pos (by norm_num) _, ?_⟩
        ext
        exact z_pow_eq_one hz0sq hzstep r
      have hw_F₂M : w ∈ F₂M := IntermediateField.mem_adjoin_simple_self K (z (r + 1))
      have hα_F₂M : αM ∈ F₂M :=
        hF₁M_eq_F₂M ▸ (le_sup_right (a := E) (b := IntermediateField.adjoin K {α})
          (IntermediateField.mem_adjoin_simple_self K α))
      have hz0M_cube : z0M ^ 3 = 1 := by linear_combination (z0M - 1) * hz0M_sq
      have hz0M_ne0 : z0M ≠ 0 := fun h => by
        rw [h, zero_pow (by norm_num)] at hz0M_cube
        exact zero_ne_one hz0M_cube
      have h_or : (σ (αM / w) = αM / w) ∨ (σ (αM / w ^ 2) = αM / w ^ 2) := by
        rcases huw_cases with huw | huw <;> rcases huα_cases with huα | huα
        · left
          rw [map_div₀, (div_eq_iff hα_ne).mp huα, (div_eq_iff hw_ne).mp huw]
          field_simp [hw_ne, hz0M_ne0]
        · right
          rw [map_div₀, map_pow, (div_eq_iff hα_ne).mp huα, (div_eq_iff hw_ne).mp huw]
          field_simp [hw_ne, hz0M_ne0]
        · right
          rw [map_div₀, map_pow, (div_eq_iff hα_ne).mp huα, (div_eq_iff hw_ne).mp huw]
          have hz4 : z0M ^ 4 = z0M := by
            calc z0M ^ 4 = z0M ^ 3 * z0M := by ring
            _ = z0M := by rw [hz0M_cube, one_mul]
          calc
            (z0M * αM) / (z0M ^ 2 * w) ^ 2 = (z0M * αM) / (z0M ^ 4 * w ^ 2) := by ring
            _ = (z0M * αM) / (z0M * w ^ 2) := by rw [hz4]
            _ = αM / w ^ 2 := by field_simp [hw_ne, hz0M_ne0]
        · left
          rw [map_div₀, (div_eq_iff hα_ne).mp huα, (div_eq_iff hw_ne).mp huw]
          field_simp [hw_ne, hz0M_ne0]
      let u : Eˣ := Units.mk0 ⟨z r, hzr_mem_E⟩
        (fun h => z_ne_zero hz0sq hzstep r (congr_arg Subtype.val h))
      have mk_cube_eq : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2),
          σ (αM / w ^ k) = αM / w ^ k →
          ∃ x : Eˣ ⧸ CommGroup.torsion Eˣ, x ^ 3 = QuotientGroup.mk a := by
        intro k hk hσy
        have hy_F₂M : αM / w ^ k ∈ F₂M := F₂M.div_mem hα_F₂M (pow_mem hw_F₂M k)
        have hy_EM : αM / w ^ k ∈ EM :=
          mem_intermediate_of_index_three_aut K Qbar hEF₂M hidx hσE hσF₂ hy_F₂M hσy
        let b0 : E := ⟨(αM / w ^ k : Qbar), hy_EM⟩
        have hb0_ne : b0 ≠ 0 := by
          intro h
          have hval : α / z (r + 1) ^ k = 0 := congr_arg Subtype.val h
          rcases div_eq_zero_iff.mp hval with h0 | h0
          · exact hα_ne (Subtype.ext h0)
          · exact pow_ne_zero k (z_ne_zero hz0sq hzstep (r + 1)) h0
        let b : Eˣ := Units.mk0 b0 hb0_ne
        have hba : b ^ 3 * u ^ k = a := by
          ext
          change (α / z (r + 1) ^ k) ^ 3 * z r ^ k = (a : Qbar)
          rw [div_pow, ← pow_mul, mul_comm k 3, pow_mul, hzstep r,
            div_mul_cancel₀ _ (pow_ne_zero k (z_ne_zero hz0sq hzstep r)), hα]
        refine ⟨QuotientGroup.mk b, ?_⟩
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem]
        have hdiv : b ^ 3 / a = (u ^ k)⁻¹ := by
          rw [← hba, div_mul_eq_div_div, div_self', one_div]
        rw [hdiv]
        exact Subgroup.inv_mem _ (Subgroup.pow_mem _ hzr_unit_tors k)
      rcases h_or with h1 | h2
      · exact mk_cube_eq 1 (Or.inl rfl) (by simpa using h1)
      · exact mk_cube_eq 2 (Or.inr rfl) h2
  · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qbar) hp.pos
    let F : IntermediateField K Qbar := E ⊔ IntermediateField.adjoin K {α}
    have hEF : E ≤ F := le_sup_left
    have : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    have : FiniteDimensional K F :=
      IntermediateField.finiteDimensional_sup E (IntermediateField.adjoin K {α})
    obtain ⟨s, hs, _⟩ :=
      exists_finrank_eq_three_pow_and_eq_adjoin K Qbar hz0_mem hz1_not hz0sq hzstep hmem_z1 F
    set d := E.relfinrank F
    have hd_dvd : d ∣ 3 ^ s := by
      have hmul : Module.finrank K E * d = Module.finrank K F :=
        IntermediateField.finrank_bot_mul_relfinrank hEF
      rw [hs] at hmul
      exact ⟨Module.finrank K E, by rw [← hmul, mul_comm]⟩
    have hcop : Nat.Coprime d p := by
      refine (hp.coprime_iff_not_dvd.mpr fun hpd => hp3 ?_).symm
      have h3p : p ∣ 3 := hp.dvd_of_dvd_pow (dvd_trans hpd hd_dvd)
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3p
    let : Algebra (↥E) (↥F) := (IntermediateField.inclusion hEF).toAlgebra
    let β : F := ⟨α, (le_sup_right : IntermediateField.adjoin K {α} ≤ F)
      (IntermediateField.mem_adjoin_simple_self K α)⟩
    have hβp : β ^ p = algebraMap (↥E) (↥F) (a : E) := Subtype.ext hα
    let u0 : E := Algebra.norm (↥E) β
    have hd_eq : Module.finrank (↥E) (↥F) = d :=
      (IntermediateField.relfinrank_eq_finrank_of_le hEF).symm
    have hu0p : u0 ^ p = (a : E) ^ d := by
      rw [← map_pow, hβp, Algebra.norm_algebraMap, hd_eq]
    have hu0_ne : u0 ≠ 0 := fun h => by
      rw [h, zero_pow hp.ne_zero] at hu0p
      exact pow_ne_zero d (Units.ne_zero a) hu0p.symm
    let u : Eˣ := Units.mk0 u0 hu0_ne
    have hup : u ^ p = a ^ d := Units.ext hu0p
    let x := Nat.gcdA d p
    let y := Nat.gcdB d p
    have hbez : (d : ℤ) * x + (p : ℤ) * y = 1 := by
      have h := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    let b : Eˣ := u ^ x * a ^ y
    have zpow_comm : ∀ (g : Eˣ) (e : ℤ), (g ^ e) ^ p = (g ^ p) ^ e := fun g e => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm e (p : ℤ), zpow_mul, zpow_natCast]
    have hbp : b ^ p = a := by
      have had : (a ^ d) ^ x = a ^ ((d : ℤ) * x) := by rw [← zpow_natCast a d, ← zpow_mul]
      have hap : (a ^ p) ^ y = a ^ ((p : ℤ) * y) := by rw [← zpow_natCast a p, ← zpow_mul]
      calc
        (u ^ x * a ^ y) ^ p = (u ^ x) ^ p * (a ^ y) ^ p := mul_pow _ _ _
        _ = (u ^ p) ^ x * (a ^ p) ^ y := by rw [zpow_comm u x, zpow_comm a y]
        _ = (a ^ d) ^ x * a ^ ((p : ℤ) * y) := by rw [hup, hap]
        _ = a ^ ((d : ℤ) * x + (p : ℤ) * y) := by rw [had, ← zpow_add]
        _ = a := by rw [hbez, zpow_one]
    refine ⟨QuotientGroup.mk b, ?_⟩
    dsimp only
    rw [← QuotientGroup.mk_pow, hbp]

end TowerStructure

section CounterexampleConstruction

noncomputable def uliftRatEquiv : ℚ ≃+* ULift.{u, 0} ℚ where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma charZero_uliftRat : CharZero (ULift.{u, 0} ℚ) :=
  uliftRatEquiv.{u}.symm.toRingHom.charZero

lemma isAlgebraic_rat_algClosure :
    letI : CharZero (ULift.{u, 0} ℚ) := charZero_uliftRat.{u}
    Algebra.IsAlgebraic ℚ (AlgebraicClosure (ULift.{u, 0} ℚ)) := by
  have : CharZero (ULift.{u, 0} ℚ) := charZero_uliftRat.{u}
  let Q := ULift.{u, 0} ℚ
  let Qbar := AlgebraicClosure Q
  have : CharZero Qbar := inferInstance
  have hmap : (algebraMap ℚ Qbar).comp uliftRatEquiv.{u}.symm.toRingHom = algebraMap Q Qbar := by
    ext ⟨q⟩
    simp only [RingHom.coe_comp, Function.comp_apply]
    change algebraMap ℚ Qbar q = algebraMap Q Qbar (q : Q)
    have h1 : algebraMap ℚ Qbar q = (q : Qbar) := rfl
    have h2 : algebraMap Q Qbar (q : Q) = (q : Qbar) := by
      rw [Rat.cast_def, Rat.cast_def, map_div₀, map_intCast, map_natCast]
    exact h1.trans h2.symm
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Q) x
  refine ⟨p.map uliftRatEquiv.{u}.symm.toRingHom, ?_, ?_⟩
  · intro h0
    apply hp0
    have h1 := congr_arg (Polynomial.map uliftRatEquiv.{u}.toRingHom) h0
    simpa [Polynomial.map_map] using h1
  · rw [aeval_def, eval₂_map, hmap]
    exact hp

lemma not_mem_rat_adjoin_z0 (Qbar : Type u) [Field Qbar] [CharZero Qbar]
    [Algebra.IsAlgebraic ℚ Qbar] {z : ℕ → Qbar}
    (hz0 : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n) :
    z 1 ∉ IntermediateField.adjoin ℚ {z 0} := by
  have hcyc : cyclotomic 9 ℚ = X ^ 6 + X ^ 3 + 1 := by
    have h := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 3) (n := 1) (by norm_num)
    norm_num at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hirr : Irreducible (cyclotomic 9 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have haeval1 : aeval (z 1) (cyclotomic 9 ℚ) = 0 := by
    rw [hcyc]
    simp only [map_add, map_pow, aeval_X, map_one]
    have hz1 : z 1 ^ 3 = z 0 := hzstep 0
    rw [show z 1 ^ 6 = z 0 ^ 2 by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hz1], hz1]
    linear_combination hz0
  have hmin1 : minpoly ℚ (z 1) = cyclotomic 9 ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval1 (cyclotomic.monic 9 ℚ)).symm
  have hfin1 : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {z 1} : IntermediateField ℚ Qbar) = 6 := by
    rw [IntermediateField.adjoin.finrank (K := ℚ) (Algebra.IsIntegral.isIntegral (R := ℚ) (z 1)),
      hmin1, natDegree_cyclotomic]
    decide
  have hfin0 : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {z 0} : IntermediateField ℚ Qbar) ≤ 2 := by
    rw [IntermediateField.adjoin.finrank (K := ℚ) (Algebra.IsIntegral.isIntegral (R := ℚ) (z 0))]
    have hdvd : minpoly ℚ (z 0) ∣ (X ^ 2 + X + 1 : ℚ[X]) := by
      refine minpoly.dvd _ _ ?_
      simp [hz0]
    have hne : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : ℚ[X] => p.coeff 2) h0
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_zero] at hc
      norm_num at hc
    calc
      (minpoly ℚ (z 0)).natDegree ≤ (X ^ 2 + X + 1 : ℚ[X]).natDegree :=
        natDegree_le_of_dvd hdvd hne
      _ ≤ 2 := by
        refine le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _) ?_) ?_)
        · simp
        · simp
  intro hz1mem
  have hle : (IntermediateField.adjoin ℚ {z 1} : IntermediateField ℚ Qbar) ≤
      IntermediateField.adjoin ℚ {z 0} :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using hz1mem)
  have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ {z 0} : IntermediateField ℚ Qbar) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (z 0))
  have hfinle : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {z 1} : IntermediateField ℚ Qbar) ≤
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {z 0} : IntermediateField ℚ Qbar) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle).toLinearMap) (IntermediateField.inclusion hle).injective
  omega

lemma exists_maximal_rat_field (Qbar : Type u) [Field Qbar] [IsAlgClosed Qbar] [CharZero Qbar]
    [Algebra.IsAlgebraic ℚ Qbar] {z : ℕ → Qbar}
    (hz0 : z 0 ^ 2 + z 0 + 1 = 0) (hzstep : ∀ n, z (n + 1) ^ 3 = z n) :
    ∃ K₀ : IntermediateField ℚ Qbar,
      z 0 ∈ K₀ ∧ z 1 ∉ K₀ ∧
      ∀ F : IntermediateField ℚ Qbar, z 0 ∈ F → z 1 ∉ F → K₀ ≤ F → F = K₀ := by
  let S : Set (IntermediateField ℚ Qbar) := {F | z 0 ∈ F ∧ z 1 ∉ F}
  have hbase : IntermediateField.adjoin ℚ {z 0} ∈ S :=
    ⟨IntermediateField.mem_adjoin_simple_self _ _, not_mem_rat_adjoin_z0 Qbar hz0 hzstep⟩
  obtain ⟨K₀, hK₀S, hK₀max⟩ := zorn_le₀ S fun c hcS hchain => by
    rcases Set.eq_empty_or_nonempty c with rfl | ⟨F₀, hF₀⟩
    · exact ⟨IntermediateField.adjoin ℚ {z 0}, hbase, fun _ h => False.elim h⟩
    · have : Nonempty c := ⟨⟨F₀, hF₀⟩⟩
      let ub : IntermediateField ℚ Qbar := ⨆ F : c, F.1
      have hdir : Directed (· ≤ ·) (fun F : c => F.1) := fun ⟨A, hA⟩ ⟨B, hB⟩ => by
        rcases hchain.total hA hB with hAB | hBA
        · exact ⟨⟨B, hB⟩, hAB, le_rfl⟩
        · exact ⟨⟨A, hA⟩, le_rfl, hBA⟩
      have hcoe : (ub : Set Qbar) = ⋃ F : c, (F.1 : Set Qbar) :=
        IntermediateField.coe_iSup_of_directed hdir
      have hz0ub : z 0 ∈ ub := by
        rw [← SetLike.mem_coe, hcoe, Set.mem_iUnion]
        exact ⟨⟨F₀, hF₀⟩, (hcS hF₀).1⟩
      have hz1ub : z 1 ∉ ub := by
        rw [← SetLike.mem_coe, hcoe, Set.mem_iUnion]
        rintro ⟨⟨F, hFc⟩, hz1F⟩
        exact (hcS hFc).2 hz1F
      exact ⟨ub, ⟨hz0ub, hz1ub⟩, fun F hFc => le_iSup (fun G : c => G.1) ⟨F, hFc⟩⟩
  refine ⟨K₀, hK₀S.1, hK₀S.2, fun F hz0F hz1F hKF => ?_⟩
  exact le_antisymm (hK₀max ⟨hz0F, hz1F⟩ hKF) hKF

theorem exists_counterexample :
    ∃ (K : Type u) (_ : Field K),
      ¬ ((OMA.S_mo_511709.DivisibleModuloTorsion K ↔ OMA.S_mo_511709.TorsionModuloDivisible K) ∧
        (OMA.S_mo_511709.DivisibleModuloTorsion K ↔ OMA.S_mo_511709.ListedClass K)) := by
  have : CharZero (ULift.{u, 0} ℚ) := charZero_uliftRat.{u}
  let Qbar := AlgebraicClosure (ULift.{u, 0} ℚ)
  have : CharZero Qbar := inferInstance
  have : Algebra.IsAlgebraic ℚ Qbar := isAlgebraic_rat_algClosure.{u}
  obtain ⟨z, hz0sq, hzstep⟩ := exists_root_tower Qbar
  obtain ⟨K₀, hz0_mem, hz1_not, hmax⟩ := exists_maximal_rat_field Qbar hz0sq hzstep
  have : CharZero (↥K₀) := charZero_of_injective_algebraMap (algebraMap ℚ (↥K₀)).injective
  have : Algebra.IsAlgebraic (↥K₀) Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K₀
  have hz0_bot : z 0 ∈ (⊥ : IntermediateField (↥K₀) Qbar) :=
    IntermediateField.mem_bot.mpr ⟨⟨z 0, hz0_mem⟩, rfl⟩
  have hz1_bot : z 1 ∉ (⊥ : IntermediateField (↥K₀) Qbar) := fun h => by
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp h
    exact hz1_not (hk ▸ k.2)
  have hmem_z1 : ∀ E : IntermediateField (↥K₀) Qbar, E ≠ ⊥ → z 1 ∈ E := fun E hE => by
    by_contra hz1E
    let EQ : IntermediateField ℚ Qbar := E.restrictScalars ℚ
    have hK₀E : K₀ ≤ EQ := fun x hx => by
      change x ∈ E
      have : (algebraMap (↥K₀) Qbar ⟨x, hx⟩ : Qbar) = x := rfl
      rw [← this]
      exact E.algebraMap_mem ⟨x, hx⟩
    have heq : EQ = K₀ := hmax EQ (hK₀E hz0_mem) hz1E hK₀E
    apply hE
    rw [eq_bot_iff]
    intro y hy
    have hyK₀ : y ∈ K₀ := by
      have : y ∈ EQ := hy
      rwa [heq] at this
    exact IntermediateField.mem_bot.mpr ⟨⟨y, hyK₀⟩, rfl⟩
  refine ⟨↥K₀, inferInstance, fun h => ?_⟩
  exact not_listedClass_of_tower (↥K₀) Qbar hz0_bot hz1_bot hz0sq hzstep hmem_z1
    (h.2.mp (divisibleModuloTorsion_of_tower (↥K₀) Qbar hz0_bot hz1_bot hz0sq hzstep hmem_z1))

end CounterexampleConstruction

end OMA.P_mo_511709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) := by
  intro h
  obtain ⟨K, hField, hNot⟩ := OMA.P_mo_511709.exists_counterexample
  exact hNot (@h K hField)
