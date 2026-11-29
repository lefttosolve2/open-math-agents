import OMAStatements.S_oeis_a052870
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Proof of OEIS A052870

Proves existence and uniqueness of the mass function for the INRIA set grammar,
identifies the first differences of the branch counts with the mass-level cardinalities,
establishes coefficient stabilization for both the partial Euler-type product and the
partial logarithmic argument, and verifies the formal power series exponential identity.
-/

namespace OMA.A052870Aux

open OMA.S_oeis_a052870 PowerSeries Finset
open scoped PowerSeries

noncomputable section

private def weight (m : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Nat.unpair b).1 + 1 + m (Nat.unpair b).2

private lemma weight_pos (m : ℕ → ℕ) (b : ℕ) : 0 < weight m b := by
  unfold weight
  omega

private lemma lt_of_mem_equivBitIndices {t b : ℕ} (hb : b ∈ Finset.equivBitIndices t) : b < t := by
  have hsum : ∑ i ∈ Finset.equivBitIndices t, 2 ^ i = t := by
    simp [Finset.equivBitIndices]
  have hle : 2 ^ b ≤ t := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
  exact lt_of_lt_of_le Nat.lt_two_pow_self hle

private lemma unpair_right_lt_of_mem_equivBitIndices {t b : ℕ}
    (hb : b ∈ Finset.equivBitIndices t) : (Nat.unpair b).2 < t :=
  lt_of_le_of_lt (Nat.unpair_right_le b) (lt_of_mem_equivBitIndices hb)

private def m0 : ℕ → ℕ :=
  Nat.strongRec fun t ih =>
    ∑ b ∈ (Finset.equivBitIndices t).attach,
      ((Nat.unpair b.1).1 + 1 + ih (Nat.unpair b.1).2 (unpair_right_lt_of_mem_equivBitIndices b.2))

private lemma grammar_m0 : grammar m0 := by
  intro t
  conv_lhs => rw [m0, Nat.strongRec]
  exact Finset.sum_attach (Finset.equivBitIndices t)
    (fun b => (Nat.unpair b).1 + 1 + m0 (Nat.unpair b).2)

private lemma grammar_unique {m1 m2 : ℕ → ℕ} (h1 : grammar m1) (h2 : grammar m2) : m1 = m2 := by
  funext t
  refine Nat.strongRecOn t fun t ih => ?_
  rw [h1 t, h2 t]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [ih (Nat.unpair b).2 (unpair_right_lt_of_mem_equivBitIndices hb)]

private lemma existsUnique_grammar : ∃! m, grammar m :=
  ⟨m0, grammar_m0, fun _ hm => grammar_unique hm grammar_m0⟩

/-! ### Step 2: Finiteness, branches, and differences -/

private lemma finite_mass_le {m : ℕ → ℕ} (hm : grammar m) :
    ∀ n : ℕ, Set.Finite {t : ℕ | m t ≤ n} := by
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  cases n with
  | zero =>
    have hsub : {t : ℕ | m t ≤ 0} ⊆ {0} := by
      intro t ht
      have hmt : m t = 0 := Nat.le_zero.mp ht
      rw [hm t] at hmt
      have hempty : Finset.equivBitIndices t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        have hle : (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 ≤
            ∑ b' ∈ Finset.equivBitIndices t, ((Nat.unpair b').1 + 1 + m (Nat.unpair b').2) :=
          Finset.single_le_sum (f := fun b' => (Nat.unpair b').1 + 1 + m (Nat.unpair b').2)
            (fun _ _ => Nat.zero_le _) hb
        omega
      have ht0 : t = 0 := by
        have h := congrArg Finset.equivBitIndices.symm hempty
        simpa [Finset.equivBitIndices] using h
      exact ht0
    exact (Set.finite_singleton 0).subset hsub
  | succ n =>
    have hT : Set.Finite {t : ℕ | m t ≤ n} := ih n (Nat.lt_succ_self n)
    have hB : Set.Finite ((fun p : ℕ × ℕ => Nat.pair p.1 p.2) ''
        (Set.Iic n ×ˢ {t : ℕ | m t ≤ n})) :=
      ((Set.finite_Iic n).prod hT).image _
    let B : Finset ℕ := hB.toFinset
    have hsub : {t : ℕ | m t ≤ n + 1} ⊆
        Finset.equivBitIndices.symm '' (B.powerset : Set (Finset ℕ)) := by
      intro t ht
      refine ⟨Finset.equivBitIndices t, ?_, Finset.equivBitIndices.symm_apply_apply t⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro b hb
      rw [Set.Finite.mem_toFinset]
      have hle : (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 ≤ m t := by
        rw [hm t]
        exact Finset.single_le_sum (f := fun b' => (Nat.unpair b').1 + 1 + m (Nat.unpair b').2)
          (fun _ _ => Nat.zero_le _) hb
      have ht' : m t ≤ n + 1 := ht
      refine ⟨((Nat.unpair b).1, (Nat.unpair b).2), ⟨?_, ?_⟩, Nat.pair_unpair b⟩
      · change (Nat.unpair b).1 ≤ n
        omega
      · change m (Nat.unpair b).2 ≤ n
        omega
    exact ((Finset.finite_toSet B.powerset).image _).subset hsub

private lemma finite_mass_eq {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    Finite {t : ℕ // m t = n} := by
  have hsub : {t : ℕ | m t = n} ⊆ {t : ℕ | m t ≤ n} := fun _ ht => le_of_eq ht
  exact ((finite_mass_le hm n).subset hsub).to_subtype

private lemma finite_weight_le {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    Set.Finite {b : ℕ | weight m b ≤ n} := by
  have hT : Set.Finite {t : ℕ | m t ≤ n} := finite_mass_le hm n
  have hB : Set.Finite ((fun p : ℕ × ℕ => Nat.pair p.1 p.2) ''
      (Set.Iic n ×ˢ {t : ℕ | m t ≤ n})) :=
    ((Set.finite_Iic n).prod hT).image _
  refine hB.subset fun b hb => ?_
  have hb' : (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 ≤ n := hb
  refine ⟨((Nat.unpair b).1, (Nat.unpair b).2), ⟨?_, ?_⟩, Nat.pair_unpair b⟩
  · change (Nat.unpair b).1 ≤ n
    omega
  · change m (Nat.unpair b).2 ≤ n
    omega

private lemma branches_zero (m : ℕ → ℕ) : branches m 0 = 0 := by
  unfold branches
  have : IsEmpty {b : ℕ // (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 = 0} :=
    ⟨fun ⟨_, hb⟩ => by omega⟩
  exact Nat.card_of_isEmpty

private lemma branches_eq_sum_card {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = ∑ k ∈ range n, Nat.card {t : ℕ // m t = k} := by
  unfold branches
  let e : {b : ℕ // (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 = n} ≃
      Σ k : Fin n, {t : ℕ // m t = k.1} :=
    { toFun := fun ⟨b, hb⟩ =>
        ⟨⟨m (Nat.unpair b).2, by omega⟩, ⟨(Nat.unpair b).2, rfl⟩⟩
      invFun := fun ⟨⟨k, hk⟩, ⟨t, ht⟩⟩ =>
        ⟨Nat.pair (n - 1 - k) t, by simp [Nat.unpair_pair, ht]; omega⟩
      left_inv := fun ⟨b, hb⟩ => by
        dsimp only
        ext
        dsimp only
        have h1 : n - 1 - m (Nat.unpair b).2 = (Nat.unpair b).1 := by omega
        rw [h1, Nat.pair_unpair]
      right_inv := fun ⟨⟨k, hk⟩, ⟨t, ht⟩⟩ => by
        ext
        · simp [Nat.unpair_pair, ht]
        · simp [Nat.unpair_pair] }
  have : ∀ k : Fin n, Finite {t : ℕ // m t = k.1} := fun k => finite_mass_eq hm k.1
  rw [Nat.card_congr e, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k => Nat.card {t : ℕ // m t = k}) n]

private lemma differences_eq_card {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    differences m n = Nat.card {t : ℕ // m t = n} := by
  unfold differences
  rw [branches_eq_sum_card hm (n + 1), branches_eq_sum_card hm n, Finset.sum_range_succ]
  omega

private lemma branches_eq_sum_differences {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n = ∑ k ∈ range n, differences m k := by
  rw [branches_eq_sum_card hm n]
  exact Finset.sum_congr rfl fun k _ => (differences_eq_card hm k).symm

private lemma branches_le_succ {m : ℕ → ℕ} (hm : grammar m) (n : ℕ) :
    branches m n ≤ branches m (n + 1) := by
  rw [branches_eq_sum_card hm n, branches_eq_sum_card hm (n + 1), Finset.sum_range_succ]
  omega

/-! ### Step 3: Product stabilization -/

private lemma partialProduct_eq_prod_branches {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    partialProduct m N = ∏ d ∈ range N, (1 + (X : ℚ⟦X⟧) ^ (d + 1)) ^ branches m (d + 1) := by
  unfold partialProduct
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, branches_eq_sum_differences hm (d + 1)]

private lemma partialProduct_eq_prod_finset {m : ℕ → ℕ} (hm : grammar m) (N : ℕ) :
    partialProduct m N =
      ∏ b ∈ (finite_weight_le hm N).toFinset, (1 + (X : ℚ⟦X⟧) ^ weight m b) := by
  rw [partialProduct_eq_prod_branches hm N]
  set B : Finset ℕ := (finite_weight_le hm N).toFinset
  have hmaps : ∀ b ∈ B, weight m b - 1 ∈ range N := by
    intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    have hle : weight m b ≤ N := hb
    have hpos := weight_pos m b
    rw [Finset.mem_range]
    omega
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun d hd => ?_
  have hdN : d < N := Finset.mem_range.mp hd
  have hcongr : ∀ b ∈ B.filter (fun b => weight m b - 1 = d),
      (1 + (X : ℚ⟦X⟧) ^ weight m b) = (1 + (X : ℚ⟦X⟧) ^ (d + 1)) := by
    intro b hb
    have hwb : weight m b - 1 = d := (Finset.mem_filter.mp hb).2
    have hpos := weight_pos m b
    have hEq : weight m b = d + 1 := by omega
    rw [hEq]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  congr 1
  unfold branches
  let e : {b : ℕ // b ∈ B.filter (fun b => weight m b - 1 = d)} ≃
      {b : ℕ // (Nat.unpair b).1 + 1 + m (Nat.unpair b).2 = d + 1} :=
    { toFun := fun ⟨b, hb⟩ =>
        ⟨b, by
          have hwb : weight m b - 1 = d := (Finset.mem_filter.mp hb).2
          have hpos := weight_pos m b
          unfold weight at hwb hpos
          omega⟩
      invFun := fun ⟨b, hb⟩ =>
        ⟨b, by
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          have hwb : weight m b = d + 1 := hb
          exact ⟨show weight m b ≤ N by omega, by omega⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma coeff_partialProduct_eq_coeff_series {m : ℕ → ℕ} (hm : grammar m)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialProduct m N) = coeff n (series m) := by
  rw [partialProduct_eq_prod_finset hm N]
  set B : Finset ℕ := (finite_weight_le hm N).toFinset
  rw [Finset.prod_one_add]
  have hprod : ∀ S ∈ B.powerset, (∏ b ∈ S, (X : ℚ⟦X⟧) ^ weight m b) =
      (X : ℚ⟦X⟧) ^ (∑ b ∈ S, weight m b) := fun S _ =>
    Finset.prod_pow_eq_pow_sum S (fun b => weight m b) (X : ℚ⟦X⟧)
  rw [Finset.sum_congr rfl hprod, map_sum]
  have hcoeff : ∀ S ∈ B.powerset,
      coeff n ((X : ℚ⟦X⟧) ^ (∑ b ∈ S, weight m b)) =
        if ∑ b ∈ S, weight m b = n then (1 : ℚ) else 0 := by
    intro S _
    rw [PowerSeries.coeff_X_pow]
    by_cases h : ∑ b ∈ S, weight m b = n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_boole]
  rw [series, PowerSeries.coeff_mk, differences_eq_card hm n]
  congr 1
  let e : {S : Finset ℕ // S ∈ B.powerset.filter (fun S => ∑ b ∈ S, weight m b = n)} ≃
      {t : ℕ // m t = n} :=
    { toFun := fun ⟨S, hS⟩ =>
        ⟨Finset.equivBitIndices.symm S, by
          rw [hm, Finset.equivBitIndices.apply_symm_apply]
          exact (Finset.mem_filter.mp hS).2⟩
      invFun := fun ⟨t, ht⟩ =>
        ⟨Finset.equivBitIndices t, by
          rw [Finset.mem_filter, Finset.mem_powerset]
          have hmt : ∑ b' ∈ Finset.equivBitIndices t, weight m b' = n := by
            unfold weight
            rw [← hm t]
            exact ht
          refine ⟨fun b hb => ?_, hmt⟩
          rw [Set.Finite.mem_toFinset]
          have hle : weight m b ≤ ∑ b' ∈ Finset.equivBitIndices t, weight m b' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb
          show weight m b ≤ N
          omega⟩
      left_inv := fun ⟨S, _⟩ => by ext; simp
      right_inv := fun ⟨t, _⟩ => by ext; simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Step 4: Log stabilization -/

private lemma coeff_X_pow_mul_of_lt {k n : ℕ} (h : n < k) (f : ℚ⟦X⟧) :
    coeff n ((X : ℚ⟦X⟧) ^ k * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private lemma coeff_partialLog_eq_coeff_logArgument (m : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    coeff n (partialLog m N) = coeff n (logArgument m) := by
  rw [logArgument, PowerSeries.coeff_mk]
  unfold partialLog
  rw [map_sum, map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) fun j hjN hjn => ?_
  have hnj : n < j + 1 := by
    rw [Finset.mem_range] at hjn
    omega
  have hre : C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) * subst (X ^ (j + 1)) (series m) *
      X ^ (j + 1) * (1 - X ^ (j + 1))⁻¹ =
      X ^ (j + 1) * (C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
        subst (X ^ (j + 1)) (series m) * (1 - X ^ (j + 1))⁻¹) := by ring
  rw [hre]
  exact coeff_X_pow_mul_of_lt hnj _

/-! ### Step 5: Exponential identity via formal derivatives and telescoping -/

private lemma constantCoeff_X_pow_succ (k : ℕ) :
    constantCoeff ((X : ℚ⟦X⟧) ^ (k + 1)) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero k)]

private lemma subst_C' (a : ℚ⟦X⟧) (r : ℚ) : subst a (C r) = C r :=
  PowerSeries.subst_C r

private lemma subst_one' {a : ℚ⟦X⟧} : subst a (1 : ℚ⟦X⟧) = 1 := by
  rw [← map_one C, subst_C', map_one]

private lemma subst_zero' {a : ℚ⟦X⟧} : subst a (0 : ℚ⟦X⟧) = 0 := by
  rw [← map_zero C, subst_C', map_zero]

private lemma subst_sum' {ι : Type*} {a : ℚ⟦X⟧} (ha : HasSubst a) (s : Finset ι)
    (f : ι → ℚ⟦X⟧) : subst a (∑ i ∈ s, f i) = ∑ i ∈ s, subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subst_zero']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PowerSeries.subst_add ha, ih]

private lemma coeff_mul_congr {n : ℕ} {f₁ f₂ g₁ g₂ : ℚ⟦X⟧}
    (hf : ∀ k ≤ n, coeff k f₁ = coeff k f₂)
    (hg : ∀ k ≤ n, coeff k g₁ = coeff k g₂) :
    ∀ k ≤ n, coeff k (f₁ * g₁) = coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_pow_congr {n : ℕ} {f g : ℚ⟦X⟧}
    (h : ∀ k ≤ n, coeff k f = coeff k g) (d : ℕ) :
    ∀ k ≤ n, coeff k (f ^ d) = coeff k (g ^ d) := by
  induction d with
  | zero => intro k _; simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih h

private lemma coeff_prod_congr {ι : Type*} {n : ℕ} (s : Finset ι) {f g : ι → ℚ⟦X⟧}
    (h : ∀ i ∈ s, ∀ k ≤ n, coeff k (f i) = coeff k (g i)) :
    ∀ k ≤ n, coeff k (∏ i ∈ s, f i) = coeff k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_congr
      (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) :
    ∀ d k, k < d → coeff k (a ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases h2 : p.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_subst_congr_right {n : ℕ} {a : ℚ⟦X⟧} (ha : constantCoeff a = 0)
    {f g : ℚ⟦X⟧} (hfg : ∀ k ≤ n, coeff k f = coeff k g) :
    ∀ k ≤ n, coeff k (subst a f) = coeff k (subst a g) := by
  have hsub : HasSubst a := HasSubst.of_constantCoeff_zero ha
  intro k hk
  rw [PowerSeries.coeff_subst' hsub, PowerSeries.coeff_subst' hsub]
  congr 1
  funext d
  by_cases hd : d ≤ k
  · rw [hfg d (le_trans hd hk)]
  · rw [coeff_pow_eq_zero_of_constantCoeff_zero ha d k (by omega), smul_zero, smul_zero]

private lemma coeff_subst_congr_left {n : ℕ} {a b : ℚ⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hab : ∀ k ≤ n, coeff k a = coeff k b) (f : ℚ⟦X⟧) :
    ∀ k ≤ n, coeff k (subst a f) = coeff k (subst b f) := by
  have hsa : HasSubst a := HasSubst.of_constantCoeff_zero ha
  have hsb : HasSubst b := HasSubst.of_constantCoeff_zero hb
  intro k hk
  rw [PowerSeries.coeff_subst' hsa, PowerSeries.coeff_subst' hsb]
  congr 1
  funext d
  rw [coeff_pow_congr hab d k hk]

private lemma coeff_zero_subst {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) :
    coeff 0 (subst a f) = coeff 0 f := by
  have hsub : HasSubst a := HasSubst.of_constantCoeff_zero ha
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_pow_eq_zero_of_constantCoeff_zero ha d 0 (Nat.pos_of_ne_zero hd), smul_zero]

private lemma ode_unique {u v d : ℚ⟦X⟧}
    (h0 : coeff 0 u = coeff 0 v)
    (hu : derivative ℚ u = u * d)
    (hv : derivative ℚ v = v * d) : u = v := by
  ext k
  refine Nat.strongRecOn k fun k ih => ?_
  cases k with
  | zero => exact h0
  | succ k =>
    have hcu : coeff k (derivative ℚ u) = (k + 1 : ℚ) * coeff (k + 1) u := by
      rw [PowerSeries.coeff_derivative]; ring
    have hcv : coeff k (derivative ℚ v) = (k + 1 : ℚ) * coeff (k + 1) v := by
      rw [PowerSeries.coeff_derivative]; ring
    have hmul : coeff k (u * d) = coeff k (v * d) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega)]
    have heq : (k + 1 : ℚ) * coeff (k + 1) u = (k + 1 : ℚ) * coeff (k + 1) v := by
      rw [← hcu, ← hcv, hu, hv, hmul]
    have hne : (k + 1 : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne heq

private lemma subst_exp_add {f g : ℚ⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    subst (f + g) (exp ℚ) = subst f (exp ℚ) * subst g (exp ℚ) := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have hsg : HasSubst g := HasSubst.of_constantCoeff_zero hg
  have hsfg : HasSubst (f + g) := HasSubst.of_constantCoeff_zero hfg
  refine ode_unique (d := derivative ℚ f + derivative ℚ g) ?_ ?_ ?_
  · rw [coeff_zero_subst hfg, PowerSeries.coeff_mul]
    simp [coeff_zero_subst hf, coeff_zero_subst hg, PowerSeries.coeff_exp]
  · rw [PowerSeries.derivative_subst hsfg, PowerSeries.derivative_exp, map_add]
  · rw [Derivation.leibniz, PowerSeries.derivative_subst hsf, PowerSeries.derivative_subst hsg,
      PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul]
    ring

private lemma subst_exp_nsmul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    subst (c • f) (exp ℚ) = subst f (exp ℚ) ^ c := by
  induction c with
  | zero =>
    simp only [zero_smul, pow_zero]
    ext k
    have hs0 : HasSubst (0 : ℚ⟦X⟧) := HasSubst.of_constantCoeff_zero (map_zero _)
    rw [PowerSeries.coeff_subst' hs0]
    cases k with
    | zero =>
      rw [finsum_eq_single _ 0]
      · simp [PowerSeries.coeff_exp]
      · intro d hd
        simp [zero_pow hd]
    | succ k =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
      refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
      cases d with
      | zero => simp [PowerSeries.coeff_one]
      | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
  | succ c ih =>
    rw [succ_nsmul, subst_exp_add (by simp [hf]) hf, ih, pow_succ]

private lemma subst_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    subst (∑ i ∈ s, f i) (exp ℚ) = ∏ i ∈ s, subst (f i) (exp ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using subst_exp_nsmul (f := (0 : ℚ⟦X⟧)) (map_zero _) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hsum : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [subst_exp_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private def logTrunc (n : ℕ) : ℚ⟦X⟧ :=
  ∑ j ∈ range n, C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) * (X : ℚ⟦X⟧) ^ (j + 1)

private lemma constantCoeff_logTrunc (n : ℕ) : constantCoeff (logTrunc n) = 0 := by
  unfold logTrunc
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, constantCoeff_X_pow_succ, mul_zero]

private lemma derivative_logTrunc (n : ℕ) :
    derivative ℚ (logTrunc n) = ∑ j ∈ range n, (-(X : ℚ⟦X⟧)) ^ j := by
  unfold logTrunc
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    Derivation.leibniz_pow, PowerSeries.derivative_X, smul_eq_mul, mul_one,
    Nat.add_sub_cancel, nsmul_eq_mul, ← map_natCast C]
  have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsign : (-1 : ℚ) ^ ((j + 1) + 1) = (-1 : ℚ) ^ j := by
    rw [pow_succ, pow_succ]
    ring
  calc
    C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) * (C ((j + 1 : ℕ) : ℚ) * (X : ℚ⟦X⟧) ^ j)
        = C (((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) * ((j + 1 : ℕ) : ℚ)) *
            (X : ℚ⟦X⟧) ^ j := by
          rw [← mul_assoc, ← map_mul]
    _ = C ((-1 : ℚ) ^ j) * (X : ℚ⟦X⟧) ^ j := by
          rw [div_mul_cancel₀ _ hne, hsign]
    _ = (-(X : ℚ⟦X⟧)) ^ j := by
          rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]

private lemma one_add_X_mul_derivative_logTrunc (n : ℕ) :
    (1 + (X : ℚ⟦X⟧)) * derivative ℚ (logTrunc n) = 1 - (-(X : ℚ⟦X⟧)) ^ n := by
  rw [derivative_logTrunc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma coeff_subst_logTrunc_exp (n : ℕ) :
    ∀ k ≤ n, coeff k (subst (logTrunc n) (exp ℚ)) = coeff k (1 + (X : ℚ⟦X⟧)) := by
  set u : ℚ⟦X⟧ := subst (logTrunc n) (exp ℚ)
  have hL0 : constantCoeff (logTrunc n) = 0 := constantCoeff_logTrunc n
  have hsL : HasSubst (logTrunc n) := HasSubst.of_constantCoeff_zero hL0
  have hu0 : coeff 0 u = 1 := by
    rw [coeff_zero_subst hL0, PowerSeries.coeff_exp]
    simp
  have hode : (1 + (X : ℚ⟦X⟧)) * derivative ℚ u = u * (1 - (-(X : ℚ⟦X⟧)) ^ n) := by
    rw [PowerSeries.derivative_subst hsL, PowerSeries.derivative_exp]
    calc
      (1 + (X : ℚ⟦X⟧)) * (u * derivative ℚ (logTrunc n))
          = u * ((1 + (X : ℚ⟦X⟧)) * derivative ℚ (logTrunc n)) := by ring
      _ = u * (1 - (-(X : ℚ⟦X⟧)) ^ n) := by rw [one_add_X_mul_derivative_logTrunc]
  intro k
  induction k with
  | zero =>
    intro _
    rw [hu0]
    simp
  | succ k ih =>
    intro hkn
    have hkn' : k < n := hkn
    have hLHS : coeff k ((1 + (X : ℚ⟦X⟧)) * derivative ℚ u) =
        (k + 1 : ℚ) * coeff (k + 1) u + (if k = 0 then 0 else (k : ℚ) * coeff k u) := by
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
      congr 1
      · ring
      · cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_derivative]
          push_cast; ring
    have hRHS : coeff k (u * (1 - (-(X : ℚ⟦X⟧)) ^ n)) = coeff k u := by
      rw [mul_sub, mul_one, map_sub]
      have hpow : u * (-(X : ℚ⟦X⟧)) ^ n = (X : ℚ⟦X⟧) ^ n * (u * (-1 : ℚ⟦X⟧) ^ n) := by
        rw [neg_eq_neg_one_mul, mul_pow]
        ring
      rw [hpow, coeff_X_pow_mul_of_lt hkn', sub_zero]
    have hstep : (k + 1 : ℚ) * coeff (k + 1) u +
        (if k = 0 then 0 else (k : ℚ) * coeff k u) = coeff k u := by
      rw [← hLHS, hode, hRHS]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero, hu0] at hstep
      rw [hstep]
      simp
    | succ k' =>
      have hk_eq : coeff (k' + 1) u = coeff (k' + 1) (1 + (X : ℚ⟦X⟧)) := ih (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hstep
      cases k' with
      | zero =>
        simp only [Nat.cast_one, one_mul, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_X, ↓reduceIte, zero_add] at hk_eq hstep
        have hc2 : coeff 2 u = 0 := by linarith
        rw [hc2]
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
      | succ k'' =>
        have hzero : coeff (k'' + 2) (1 + (X : ℚ⟦X⟧)) = 0 := by
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
        rw [hzero] at hk_eq
        rw [hk_eq, mul_zero, add_zero] at hstep
        have hne : ((k'' + 1 + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hc : coeff (k'' + 3) u = 0 := by
          have : (((k'' + 1 + 1 + 1 : ℕ) : ℚ)) * coeff (k'' + 3) u = 0 := by
            push_cast at hstep ⊢; exact hstep
          exact (mul_eq_zero.mp this).resolve_left hne
        rw [hc]
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

private lemma coeff_subst_X_pow_logTrunc_exp (n r : ℕ) (hr : 1 ≤ r) :
    ∀ k ≤ n, coeff k (subst (subst ((X : ℚ⟦X⟧) ^ r) (logTrunc n)) (exp ℚ)) =
      coeff k (1 + (X : ℚ⟦X⟧) ^ r) := by
  have hXr0 : constantCoeff ((X : ℚ⟦X⟧) ^ r) = 0 := by
    cases r with
    | zero => omega
    | succ r => exact constantCoeff_X_pow_succ r
  have hsXr : HasSubst ((X : ℚ⟦X⟧) ^ r) := HasSubst.of_constantCoeff_zero hXr0
  have hsL : HasSubst (logTrunc n) := HasSubst.of_constantCoeff_zero (constantCoeff_logTrunc n)
  have hcomp : subst (subst ((X : ℚ⟦X⟧) ^ r) (logTrunc n)) (exp ℚ) =
      subst ((X : ℚ⟦X⟧) ^ r) (subst (logTrunc n) (exp ℚ)) := by
    exact (congrFun (PowerSeries.subst_comp_subst hsL hsXr) (exp ℚ)).symm
  rw [hcomp]
  intro k hk
  rw [coeff_subst_congr_right hXr0 (coeff_subst_logTrunc_exp n) k hk]
  rw [PowerSeries.subst_add hsXr, subst_one', PowerSeries.subst_X hsXr]

private lemma coeff_telescoping_branch_sum {m : ℕ → ℕ} (hm : grammar m)
    {n q : ℕ} (hq : 1 ≤ q) :
    ∀ i ≤ n,
      coeff i (∑ d ∈ range n, C (branches m (d + 1) : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) =
      coeff i (subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q *
        (1 - (X : ℚ⟦X⟧) ^ q)⁻¹) := by
  have hXq0 : constantCoeff ((X : ℚ⟦X⟧) ^ q) = 0 := by
    cases q with
    | zero => omega
    | succ q => exact constantCoeff_X_pow_succ q
  have hsXq : HasSubst ((X : ℚ⟦X⟧) ^ q) := HasSubst.of_constantCoeff_zero hXq0
  have hinv_c : constantCoeff (1 - (X : ℚ⟦X⟧) ^ q) = 1 := by simp [hXq0]
  have hmul_inv : (1 - (X : ℚ⟦X⟧) ^ q) * (1 - (X : ℚ⟦X⟧) ^ q)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hinv_c]; exact one_ne_zero)
  set A : ℚ⟦X⟧ := ∑ d ∈ range n, C (branches m (d + 1) : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))
  set B : ℚ⟦X⟧ := subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q * (1 - (X : ℚ⟦X⟧) ^ q)⁻¹
  have hA_mul : (1 - (X : ℚ⟦X⟧) ^ q) * A =
      (∑ d ∈ range n, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) -
        C (branches m n : ℚ) * (X : ℚ⟦X⟧) ^ (q * (n + 1)) := by
    have htele : ∀ N : ℕ,
        (1 - (X : ℚ⟦X⟧) ^ q) *
          (∑ d ∈ range N, C (branches m (d + 1) : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) =
        (∑ d ∈ range N, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) -
          C (branches m N : ℚ) * (X : ℚ⟦X⟧) ^ (q * (N + 1)) := by
      intro N
      induction N with
      | zero =>
        simp [branches_zero]
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
        have hdiff : (differences m N : ℚ) = (branches m (N + 1) : ℚ) - (branches m N : ℚ) := by
          unfold differences
          rw [Nat.cast_sub (branches_le_succ hm N)]
        have hpow : (X : ℚ⟦X⟧) ^ q * (X : ℚ⟦X⟧) ^ (q * (N + 1)) =
            (X : ℚ⟦X⟧) ^ (q * (N + 1 + 1)) := by
          rw [← pow_add]
          congr 1
          ring
        rw [hdiff, map_sub]
        calc
          (∑ d ∈ range N, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) -
              C (branches m N : ℚ) * (X : ℚ⟦X⟧) ^ (q * (N + 1)) +
              (1 - (X : ℚ⟦X⟧) ^ q) * (C (branches m (N + 1) : ℚ) * (X : ℚ⟦X⟧) ^ (q * (N + 1)))
              = (∑ d ∈ range N, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) +
                (C (branches m (N + 1) : ℚ) - C (branches m N : ℚ)) *
                  (X : ℚ⟦X⟧) ^ (q * (N + 1)) -
                C (branches m (N + 1) : ℚ) * ((X : ℚ⟦X⟧) ^ q * (X : ℚ⟦X⟧) ^ (q * (N + 1))) := by
                ring
          _ = (∑ d ∈ range N, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1))) +
                (C (branches m (N + 1) : ℚ) - C (branches m N : ℚ)) *
                  (X : ℚ⟦X⟧) ^ (q * (N + 1)) -
                C (branches m (N + 1) : ℚ) * (X : ℚ⟦X⟧) ^ (q * (N + 1 + 1)) := by
                rw [hpow]
    exact htele n
  have hB_mul : (1 - (X : ℚ⟦X⟧) ^ q) * B = subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q := by
    calc
      (1 - (X : ℚ⟦X⟧) ^ q) * B
          = subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q *
              ((1 - (X : ℚ⟦X⟧) ^ q) * (1 - (X : ℚ⟦X⟧) ^ q)⁻¹) := by ring
      _ = subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q := by rw [hmul_inv, mul_one]
  have hAB_mul : ∀ i ≤ n, coeff i ((1 - (X : ℚ⟦X⟧) ^ q) * A) = coeff i ((1 - (X : ℚ⟦X⟧) ^ q) * B) := by
    intro i hi
    rw [hA_mul, hB_mul, map_sub]
    have htail : coeff i (C (branches m n : ℚ) * (X : ℚ⟦X⟧) ^ (q * (n + 1))) = 0 := by
      rw [mul_comm]
      have hlt : i < q * (n + 1) := by nlinarith
      exact coeff_X_pow_mul_of_lt hlt _
    rw [htail, sub_zero]
    let S_trunc : ℚ⟦X⟧ := ∑ d ∈ range n, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ d
    have hS_trunc : subst ((X : ℚ⟦X⟧) ^ q) S_trunc * (X : ℚ⟦X⟧) ^ q =
        ∑ d ∈ range n, C (differences m d : ℚ) * (X : ℚ⟦X⟧) ^ (q * (d + 1)) := by
      dsimp only [S_trunc]
      rw [subst_sum' hsXq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [PowerSeries.subst_mul hsXq, subst_C', PowerSeries.subst_pow hsXq,
        PowerSeries.subst_X hsXq, mul_assoc, ← pow_mul, ← pow_add]
      congr 2
    rw [← hS_trunc]
    cases n with
    | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      have h1 : coeff 0 (subst ((X : ℚ⟦X⟧) ^ q) S_trunc * (X : ℚ⟦X⟧) ^ q) = 0 := by
        rw [mul_comm]; exact coeff_X_pow_mul_of_lt (by omega) _
      have h2 : coeff 0 (subst ((X : ℚ⟦X⟧) ^ q) (series m) * (X : ℚ⟦X⟧) ^ q) = 0 := by
        rw [mul_comm]; exact coeff_X_pow_mul_of_lt (by omega) _
      rw [h1, h2]
    | succ n' =>
      have hcongr_S' : ∀ k ≤ n', coeff k (subst ((X : ℚ⟦X⟧) ^ q) S_trunc) =
          coeff k (subst ((X : ℚ⟦X⟧) ^ q) (series m)) := by
        refine coeff_subst_congr_right hXq0 fun k hk => ?_
        rw [series, PowerSeries.coeff_mk]
        simp only [S_trunc, map_sum, PowerSeries.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single k]
        · simp
        · intro d _ hdk; rw [if_neg (Ne.symm hdk)]
        · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
      rw [mul_comm _ ((X : ℚ⟦X⟧) ^ q), mul_comm _ ((X : ℚ⟦X⟧) ^ q)]
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hqi
      · exact hcongr_S' (i - q) (by omega)
      · rfl
  intro i hi
  have h1 : A = (1 - (X : ℚ⟦X⟧) ^ q)⁻¹ * ((1 - (X : ℚ⟦X⟧) ^ q) * A) := by
    rw [← mul_assoc, mul_comm _ (1 - (X : ℚ⟦X⟧) ^ q), hmul_inv, one_mul]
  have h2 : B = (1 - (X : ℚ⟦X⟧) ^ q)⁻¹ * ((1 - (X : ℚ⟦X⟧) ^ q) * B) := by
    rw [← mul_assoc, mul_comm _ (1 - (X : ℚ⟦X⟧) ^ q), hmul_inv, one_mul]
  rw [h1, h2]
  exact coeff_mul_congr (fun _ _ => rfl) hAB_mul i hi

private lemma series_eq_subst_logArgument_exp {m : ℕ → ℕ} (hm : grammar m) :
    series m = subst (logArgument m) (exp ℚ) := by
  ext n
  have hlogArg0 : constantCoeff (logArgument m) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, logArgument, PowerSeries.coeff_mk]
    simp [partialLog]
  have hpartLog0 : constantCoeff (partialLog m n) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_partialLog_eq_coeff_logArgument m (Nat.zero_le n),
      PowerSeries.coeff_zero_eq_constantCoeff, hlogArg0]
  have hlog_congr : ∀ k ≤ n, coeff k (logArgument m) = coeff k (partialLog m n) := by
    intro k hk
    exact (coeff_partialLog_eq_coeff_logArgument m hk).symm
  rw [coeff_subst_congr_left hlogArg0 hpartLog0 hlog_congr (exp ℚ) n (le_refl n)]
  let sumLog : ℚ⟦X⟧ := ∑ d ∈ range n, branches m (d + 1) • subst ((X : ℚ⟦X⟧) ^ (d + 1)) (logTrunc n)
  have hterm0 : ∀ d ∈ range n,
      constantCoeff (branches m (d + 1) • subst ((X : ℚ⟦X⟧) ^ (d + 1)) (logTrunc n)) = 0 := by
    intro d _
    have hX0 : constantCoeff ((X : ℚ⟦X⟧) ^ (d + 1)) = 0 := constantCoeff_X_pow_succ d
    rw [map_nsmul, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_subst hX0,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logTrunc, smul_zero]
  have hsumLog0 : constantCoeff sumLog = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero hterm0
  have hsumLog_eq_partLog : ∀ k ≤ n, coeff k sumLog = coeff k (partialLog m n) := by
    have hswap : sumLog = ∑ j ∈ range n,
        C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
          (∑ d ∈ range n, C (branches m (d + 1) : ℚ) * (X : ℚ⟦X⟧) ^ ((j + 1) * (d + 1))) := by
      simp only [sumLog, logTrunc]
      have h1 : ∀ d ∈ range n,
          branches m (d + 1) •
            subst ((X : ℚ⟦X⟧) ^ (d + 1))
              (∑ j ∈ range n, C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
                (X : ℚ⟦X⟧) ^ (j + 1)) =
          ∑ j ∈ range n,
            C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
              (C (branches m (d + 1) : ℚ) * (X : ℚ⟦X⟧) ^ ((j + 1) * (d + 1))) := by
        intro d _
        have hsX : HasSubst ((X : ℚ⟦X⟧) ^ (d + 1)) :=
          HasSubst.of_constantCoeff_zero (constantCoeff_X_pow_succ d)
        rw [subst_sum' hsX, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PowerSeries.subst_mul hsX, subst_C', PowerSeries.subst_pow hsX,
          PowerSeries.subst_X hsX, ← pow_mul, mul_comm (d + 1) (j + 1), nsmul_eq_mul,
          ← map_natCast C]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    intro k hk
    rw [hswap, partialLog, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre : C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
        subst ((X : ℚ⟦X⟧) ^ (j + 1)) (series m) * (X : ℚ⟦X⟧) ^ (j + 1) *
        (1 - (X : ℚ⟦X⟧) ^ (j + 1))⁻¹ =
        C ((-1 : ℚ) ^ ((j + 1) + 1) / ((j + 1 : ℕ) : ℚ)) *
          (subst ((X : ℚ⟦X⟧) ^ (j + 1)) (series m) * (X : ℚ⟦X⟧) ^ (j + 1) *
            (1 - (X : ℚ⟦X⟧) ^ (j + 1))⁻¹) := by ring
    rw [hre]
    exact coeff_mul_congr (fun _ _ => rfl)
      (coeff_telescoping_branch_sum hm (Nat.succ_pos j)) k hk
  rw [← coeff_subst_congr_left hsumLog0 hpartLog0 hsumLog_eq_partLog (exp ℚ) n (le_refl n)]
  have hexp_sum : subst sumLog (exp ℚ) =
      ∏ d ∈ range n, (subst (subst ((X : ℚ⟦X⟧) ^ (d + 1)) (logTrunc n)) (exp ℚ)) ^
        branches m (d + 1) := by
    rw [subst_exp_sum (range n) _ hterm0]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hX0 : constantCoeff ((X : ℚ⟦X⟧) ^ (d + 1)) = 0 := constantCoeff_X_pow_succ d
    have hsub0 : constantCoeff (subst ((X : ℚ⟦X⟧) ^ (d + 1)) (logTrunc n)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_subst hX0,
        PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logTrunc]
    exact subst_exp_nsmul hsub0 (branches m (d + 1))
  rw [hexp_sum]
  have hprod_eq : coeff n (∏ d ∈ range n,
      (subst (subst ((X : ℚ⟦X⟧) ^ (d + 1)) (logTrunc n)) (exp ℚ)) ^ branches m (d + 1)) =
      coeff n (partialProduct m n) := by
    rw [partialProduct_eq_prod_branches hm n]
    refine coeff_prod_congr (range n) (fun d _ => ?_) n (le_refl n)
    exact coeff_pow_congr (coeff_subst_X_pow_logTrunc_exp n (d + 1) (Nat.succ_pos d))
      (branches m (d + 1))
  rw [hprod_eq, coeff_partialProduct_eq_coeff_series hm (le_refl n)]

end

end OMA.A052870Aux

open OMA.A052870Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a052870.main := by
  refine ⟨existsUnique_grammar, fun m hm => ?_⟩
  refine ⟨series_eq_subst_logArgument_exp hm, fun n N hn => ?_⟩
  exact ⟨coeff_partialProduct_eq_coeff_series hm hn,
    coeff_partialLog_eq_coeff_logArgument m hn⟩
