import OMAStatements.S_oeis_a364281

/-!
# Proof of OEIS A364281 asymptotic

We prove that `a n / (Real.exp 1 * (n - 1)!) → 1` as `n → ∞`, where `a n` counts permutations of
`Fin n` with pairwise distinct cycle lengths such that each cycle contains exactly one element
whose `1`-based value is a cycle length of the permutation.

## Proof outline

1. **Exact formula**: For `n ≥ 1`, grouping valid permutations by their set `S` of cycle lengths
   (`S ∈ strictParts n k`), we establish a bijection between valid permutations with cycle-length
   set `S` and `(S ≃ spec S) × ((Σ c : S, Fin (c.1 - 1)) ≃ (spec S)ᶜ)`, giving cardinality
   `k! * (n - k)!`. Hence
   `a n = ∑ k ∈ Finset.Icc 1 n, k! * (n - k)! * (strictParts n k).card`.
2. **Bounds via compositions**: Bijecting injective compositions of `n` into `k` positive parts
   with pairs `(S, e)` shows `k! * (strictParts n k).card = (injComps n k).card ≤ (comps n k).card
   = (n - 1).choose (k - 1)`, and the non-injective compositions number at most `k ^ 2 * n ^ (k - 2)`
   for `k ≥ 2`.
3. **Dominated convergence**: Dividing by `(n - 1)!` gives terms bounded uniformly by `1 / (k - 1)!`
   and converging pointwise to `1 / (k - 1)!` for each fixed `k ≥ 1`. Applying
   `tendsto_tsum_of_dominated_convergence` yields `a n / (n - 1)! → Real.exp 1`.
-/

namespace OMA.P_oeis_a364281

open Equiv.Perm Finset Filter Topology
open OMA.S_oeis_a364281

/-! ### Part 1: Exact counting formula for `a n` -/

/-- The cycle of `x` under `σ`, as a finset. -/
def cyc {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => σ.SameCycle x y)

/-- The elements of `Fin n` whose cycle length under `σ` equals `c`. -/
def fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun y => (cyc σ y).card = c)

/-- Elements of `Fin n` whose `1`-based value belongs to `S`. -/
def spec {n : ℕ} (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun y => y.val + 1 ∈ S)

/-- Strict partitions of `n` into `k` distinct positive parts. -/
def strictParts (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter (fun S => S.sum id = n)

open Classical in
/-- Valid permutations of `Fin n` whose set of cycle lengths is `S`. -/
noncomputable def validWith (n : ℕ) (S : Finset ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => valid σ ∧ cycLens σ = S)

lemma cyc_eq_of_sameCycle {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : σ.SameCycle x y) : cyc σ x = cyc σ y := by
  ext z
  simp only [cyc, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma mem_cyc_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : x ∈ cyc σ x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩

lemma cyc_card_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : 1 ≤ (cyc σ x).card :=
  Finset.card_pos.mpr ⟨x, mem_cyc_self σ x⟩

lemma cyc_card_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : (cyc σ x).card ≤ n := by
  calc (cyc σ x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

lemma fiber_eq_cyc {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : valid σ) {x : Fin n} {c : ℕ}
    (hx : (cyc σ x).card = c) : fiber σ c = cyc σ x := by
  ext y
  rw [fiber, cyc, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hy
    exact hσ.1 x y (hx.trans hy.symm)
  · intro hxy
    rw [← hx]
    exact congrArg Finset.card (cyc_eq_of_sameCycle hxy.symm)

lemma cycLens_mem_strictParts {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : valid σ) :
    cycLens σ ∈ strictParts n (cycLens σ).card := by
  simp only [strictParts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_Icc]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · intro c hc
    simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨x, rfl⟩ := hc
    exact ⟨cyc_card_pos σ x, cyc_card_le σ x⟩
  · have hpart : (Finset.univ : Finset (Fin n)) = (cycLens σ).biUnion (fiber σ) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and, true_iff]
      refine ⟨(cyc σ y).card, ?_, rfl⟩
      simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨y, rfl⟩
    have hdisj : ((cycLens σ : Set ℕ).PairwiseDisjoint (fiber σ)) := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard
    calc (cycLens σ).sum id
        = ∑ c ∈ cycLens σ, (fiber σ c).card := by
            refine Finset.sum_congr rfl ?_
            intro c hc
            simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and] at hc
            obtain ⟨x, rfl⟩ := hc
            change (cyc σ x).card = (fiber σ (cyc σ x).card).card
            rw [fiber_eq_cyc hσ rfl]
      _ = n := hcard.symm

lemma cycLens_card_pos {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    1 ≤ (cycLens σ).card := by
  have hne : (cycLens σ).Nonempty := by
    refine ⟨(cyc σ ⟨0, hn⟩).card, ?_⟩
    simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨0, hn⟩, rfl⟩
  exact Finset.card_pos.mpr hne

lemma cycLens_card_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cycLens σ).card ≤ n := by
  calc (cycLens σ).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

lemma spec_card {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    (spec (n := n) S).card = S.card := by
  refine Finset.card_bij (fun y _ => y.val + 1) ?_ ?_ ?_
  · intro y hy
    simpa [spec] using hy
  · intro y₁ _ y₂ _ h
    exact Fin.ext (by omega)
  · intro c hc
    have hc' := Finset.mem_Icc.mp (hS hc)
    refine ⟨⟨c - 1, by omega⟩, ?_, ?_⟩
    · simp only [spec, Finset.mem_filter, Finset.mem_univ, true_and]
      have : c - 1 + 1 = c := by omega
      rwa [this]
    · dsimp
      omega

lemma cyc_card_eq_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (cyc σ x).card = Function.minimalPeriod σ x := by
  have hpos : 0 < Function.minimalPeriod σ x := by
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have heq : cyc σ x = (Finset.range (Function.minimalPeriod σ x)).image (fun k => (σ ^ k) x) := by
    ext y
    simp only [cyc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hxy
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
      refine ⟨k % Function.minimalPeriod σ x, Nat.mod_lt k hpos, ?_⟩
      rw [← hk]
      simp only [Equiv.Perm.coe_pow]
      exact Function.iterate_mod_minimalPeriod_eq
    · rintro ⟨k, _, rfl⟩
      exact ⟨(k : ℤ), by simp⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [Equiv.Perm.coe_pow] at hij
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij

lemma pow_cyc_card_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (σ ^ (cyc σ x).card) x = x := by
  rw [cyc_card_eq_minimalPeriod, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

lemma pow_apply_inj_of_lt_cyc_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {i j : ℕ} (hi : i < (cyc σ x).card) (hj : j < (cyc σ x).card)
    (hij : (σ ^ i) x = (σ ^ j) x) : i = j := by
  rw [cyc_card_eq_minimalPeriod] at hi hj
  simp only [Equiv.Perm.coe_pow] at hij
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij

/-- `e.permCongr` as a multiplicative equivalence. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := e.permCongr
  map_mul' τ₁ τ₂ := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [Equiv.permCongr_apply]

lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (τ : Equiv.Perm α) (m : ℕ) (x : α) :
    ((e.permCongr τ) ^ m) (e x) = e ((τ ^ m) x) := by
  have h : (e.permCongr τ) ^ m = e.permCongr (τ ^ m) :=
    (map_pow (permCongrMulEquiv e) τ m).symm
  rw [h, Equiv.permCongr_apply, e.symm_apply_apply]

lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (τ : Equiv.Perm α) (x y : α) :
    (e.permCongr τ).SameCycle (e x) (e y) ↔ τ.SameCycle x y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, e.injective ?_⟩
    have hpow : (e.permCongr τ) ^ z = e.permCongr (τ ^ z) :=
      (map_zpow (permCongrMulEquiv e) τ z).symm
    rw [hpow, Equiv.permCongr_apply, e.symm_apply_apply] at hz
    exact hz
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    have hpow : (e.permCongr τ) ^ z = e.permCongr (τ ^ z) :=
      (map_zpow (permCongrMulEquiv e) τ z).symm
    rw [hpow, Equiv.permCongr_apply, e.symm_apply_apply]

/-- Cyclic shift on `Σ c : S, Fin c.1`, advancing each coordinate by `1 mod c.1`. -/
def shiftPerm {S : Finset ℕ} (hpos : ∀ c : S, 0 < c.1) : Equiv.Perm (Σ c : S, Fin c.1) where
  toFun p := ⟨p.1, ⟨(p.2.1 + 1) % p.1.1, Nat.mod_lt _ (hpos p.1)⟩⟩
  invFun p := ⟨p.1, ⟨(p.2.1 + p.1.1 - 1) % p.1.1, Nat.mod_lt _ (hpos p.1)⟩⟩
  left_inv := by
    rintro ⟨c, ⟨i, hi⟩⟩
    have hc := hpos c
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp only
    by_cases h : i + 1 < c.1
    · rw [Nat.mod_eq_of_lt h]
      have h1 : i + 1 + c.1 - 1 = i + c.1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hi' : i + 1 = c.1 := by omega
      rw [hi', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show c.1 - 1 < c.1 by omega)]
      omega
  right_inv := by
    rintro ⟨c, ⟨i, hi⟩⟩
    have hc := hpos c
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp only
    by_cases h : i = 0
    · subst h
      rw [zero_add, Nat.mod_eq_of_lt (show c.1 - 1 < c.1 by omega)]
      have h1 : c.1 - 1 + 1 = c.1 := by omega
      rw [h1, Nat.mod_self]
    · have h1 : i + c.1 - 1 = (i - 1) + c.1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < c.1 by omega)]
      have h2 : i - 1 + 1 = i := by omega
      rw [h2, Nat.mod_eq_of_lt hi]

lemma shiftPerm_pow_apply {S : Finset ℕ} (hpos : ∀ c : S, 0 < c.1) (m : ℕ)
    (p : Σ c : S, Fin c.1) :
    ((shiftPerm hpos) ^ m) p = ⟨p.1, ⟨(p.2.1 + m) % p.1.1, Nat.mod_lt _ (hpos p.1)⟩⟩ := by
  induction m with
  | zero =>
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp only [add_zero]
    exact (Nat.mod_eq_of_lt p.2.2).symm
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp only [shiftPerm, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod, add_assoc]

lemma shiftPerm_sameCycle_iff {S : Finset ℕ} (hpos : ∀ c : S, 0 < c.1)
    (p q : Σ c : S, Fin c.1) :
    (shiftPerm hpos).SameCycle p q ↔ p.1 = q.1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    rw [shiftPerm_pow_apply] at hm
    have hfst := congrArg Sigma.fst hm
    exact hfst
  · intro h
    cases p with | mk c₁ i₁ =>
    cases q with | mk c₂ i₂ =>
    simp only at h
    subst h
    refine ⟨((i₂.1 + c₁.1 - i₁.1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, shiftPerm_pow_apply]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp only
    have h1 : i₁.1 + (i₂.1 + c₁.1 - i₁.1) = i₂.1 + c₁.1 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i₂.2]

/-- Assemble `(Σ c : S, Fin c.1) ≃ Fin n` from a pair of bijections `(f, g)`. -/
noncomputable def buildEquiv {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (fg : (S ≃ spec (n := n) S) ×
      ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n)))) :
    (Σ c : S, Fin c.1) ≃ Fin n := by
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
  have hpos : ∀ c : S, 0 < c.1 := fun c => (Finset.mem_Icc.mp (hS_sub c.2)).1
  let toFun : (Σ c : S, Fin c.1) → Fin n := fun ⟨c, i⟩ =>
    if h0 : i.1 = 0 then (fg.1 c).1 else (fg.2 ⟨c, ⟨i.1 - 1, by have := hpos c; omega⟩⟩).1
  have hcard_dom : Fintype.card (Σ c : S, Fin c.1) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_coe_sort S id).trans hS_sum
  have hinj : Function.Injective toFun := by
    rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
    dsimp only [toFun] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hc : c₁ = c₂ := fg.1.injective (Subtype.ext heq)
      subst hc
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (h₁.trans h₂.symm)))
    · exfalso
      have hmem1 : (fg.1 c₁).1 ∈ spec (n := n) S := (fg.1 c₁).2
      have hmem2 := (fg.2 ⟨c₂, ⟨i₂.1 - 1, by have := hpos c₂; omega⟩⟩).2
      rw [heq] at hmem1
      exact (Finset.mem_compl.mp hmem2) hmem1
    · exfalso
      have hmem2 : (fg.1 c₂).1 ∈ spec (n := n) S := (fg.1 c₂).2
      have hmem1 := (fg.2 ⟨c₁, ⟨i₁.1 - 1, by have := hpos c₁; omega⟩⟩).2
      rw [← heq] at hmem2
      exact (Finset.mem_compl.mp hmem1) hmem2
    · have hpair := fg.2.injective (Subtype.ext heq)
      have hc : c₁ = c₂ := congrArg Sigma.fst hpair
      subst hc
      have hj : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hpair).2)
      have hi_eq : i₁.1 = i₂.1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq))
  exact Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by rw [hcard_dom, Fintype.card_fin]⟩)

lemma buildEquiv_zero {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (fg : (S ≃ spec (n := n) S) ×
      ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))))
    (c : S) (h0 : 0 < c.1) :
    buildEquiv hS fg ⟨c, ⟨0, h0⟩⟩ = (fg.1 c).1 := by
  simp [buildEquiv]

lemma buildEquiv_of_ne {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (fg : (S ≃ spec (n := n) S) ×
      ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))))
    (c : S) (i : Fin c.1) (hne : i.1 ≠ 0) (hi1 : i.1 - 1 < c.1 - 1) :
    buildEquiv hS fg ⟨c, i⟩ = (fg.2 ⟨c, ⟨i.1 - 1, hi1⟩⟩).1 := by
  simp [buildEquiv, hne]

lemma buildEquiv_succ {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (fg : (S ≃ spec (n := n) S) ×
      ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))))
    (c : S) (j : Fin (c.1 - 1)) (h1 : j.1 + 1 < c.1) :
    buildEquiv hS fg ⟨c, ⟨j.1 + 1, h1⟩⟩ = (fg.2 ⟨c, j⟩).1 := by
  simp [buildEquiv]

/-- Unique element of `fiber σ c.1 ∩ spec S` for `σ ∈ validWith n S`. -/
lemma existsUnique_spec_in_fiber {n : ℕ} {S : Finset ℕ} {σ : Equiv.Perm (Fin n)}
    (hσv : valid σ) (hσS : cycLens σ = S) (c : S) :
    ∃! y : Fin n, y ∈ fiber σ c.1 ∧ y ∈ spec (n := n) S := by
  have hc : c.1 ∈ cycLens σ := hσS.symm ▸ c.2
  simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and] at hc
  obtain ⟨x, hx⟩ := hc
  have hcard1 : (Finset.univ.filter (fun y => σ.SameCycle x y ∧ y.val + 1 ∈ cycLens σ)).card = 1 :=
    hσv.2 x
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard1
  refine ⟨y₀, ?_, ?_⟩
  · have hmem : y₀ ∈ Finset.univ.filter (fun y => σ.SameCycle x y ∧ y.val + 1 ∈ cycLens σ) := by
      rw [hy₀]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨?_, ?_⟩
    · rw [fiber_eq_cyc hσv hx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1⟩
    · simpa [spec, hσS] using hmem.2
  · intro y ⟨hyf, hys⟩
    rw [fiber_eq_cyc hσv hx] at hyf
    have hmem : y ∈ Finset.univ.filter (fun y => σ.SameCycle x y ∧ y.val + 1 ∈ cycLens σ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp hyf).2, by simpa [spec, hσS] using hys⟩
    rw [hy₀, Finset.mem_singleton] at hmem
    exact hmem

/-- Extract the bijection `S ≃ spec S` from `σ ∈ validWith n S`. -/
noncomputable def extractF {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) : S ≃ spec (n := n) S := by
  classical
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hspec_card : (spec (n := n) S).card = k := (spec_card hS_sub).trans hS_card
  have hσv : valid σw.1 := (Finset.mem_filter.mp σw.2).2.1
  have hσS : cycLens σw.1 = S := (Finset.mem_filter.mp σw.2).2.2
  let fFun : S → spec (n := n) S := fun c =>
    ⟨Classical.choose (existsUnique_spec_in_fiber hσv hσS c),
     (Classical.choose_spec (existsUnique_spec_in_fiber hσv hσS c)).1.2⟩
  have hf_inj : Function.Injective fFun := by
    intro c₁ c₂ h
    have hy : (fFun c₁).1 = (fFun c₂).1 := congrArg Subtype.val h
    have h1 : (fFun c₁).1 ∈ fiber σw.1 c₁.1 :=
      (Classical.choose_spec (existsUnique_spec_in_fiber hσv hσS c₁)).1.1
    have h2 : (fFun c₂).1 ∈ fiber σw.1 c₂.1 :=
      (Classical.choose_spec (existsUnique_spec_in_fiber hσv hσS c₂)).1.1
    rw [← hy] at h2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Subtype.ext (h1.symm.trans h2)
  exact Equiv.ofBijective fFun
    ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hf_inj, by simp [hS_card, hspec_card]⟩)

lemma extractF_mem_fiber {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) (c : S) :
    (extractF hS σw c).1 ∈ fiber σw.1 c.1 := by
  classical
  have hσv : valid σw.1 := (Finset.mem_filter.mp σw.2).2.1
  have hσS : cycLens σw.1 = S := (Finset.mem_filter.mp σw.2).2.2
  exact (Classical.choose_spec (existsUnique_spec_in_fiber hσv hσS c)).1.1

lemma extractF_cyc_card {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) (c : S) :
    (cyc σw.1 (extractF hS σw c).1).card = c.1 :=
  (Finset.mem_filter.mp (extractF_mem_fiber hS σw c)).2

lemma extractF_eq_of_mem {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) (c : S) {y : Fin n} (hyf : y ∈ fiber σw.1 c.1)
    (hys : y ∈ spec (n := n) S) : (extractF hS σw c).1 = y := by
  classical
  have hσv : valid σw.1 := (Finset.mem_filter.mp σw.2).2.1
  have hσS : cycLens σw.1 = S := (Finset.mem_filter.mp σw.2).2.2
  have huniq := existsUnique_spec_in_fiber hσv hσS c
  have h1 := (Classical.choose_spec huniq).2 y ⟨hyf, hys⟩
  exact h1.symm

lemma card_sigma_pred {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k) :
    Fintype.card (Σ c : S, Fin (c.1 - 1)) = n - k := by
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
  have hpos : ∀ c : S, 0 < c.1 := fun c => (Finset.mem_Icc.mp (hS_sub c.2)).1
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum_add : (∑ c : S, (c.1 - 1)) + S.card = ∑ c : S, c.1 := by
    have hcard_sum : (∑ _c : S, 1) = S.card := by simp
    rw [← hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    have := hpos c
    omega
  have hsum_eq : (∑ c : S, c.1) = n := (Finset.sum_coe_sort S id).trans hS_sum
  omega

/-- Extract the bijection `(Σ c : S, Fin (c.1 - 1)) ≃ (spec S)ᶜ` from `σ ∈ validWith n S`. -/
noncomputable def extractG {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) :
    (Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n)) := by
  classical
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hpos : ∀ c : S, 0 < c.1 := fun c => (Finset.mem_Icc.mp (hS_sub c.2)).1
  have hspec_card : (spec (n := n) S).card = k := (spec_card hS_sub).trans hS_card
  have hcompl_card : ((spec (n := n) S)ᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hspec_card]
  let σ := σw.1
  have hσv : valid σ := (Finset.mem_filter.mp σw.2).2.1
  have hσS : cycLens σ = S := (Finset.mem_filter.mp σw.2).2.2
  let f := extractF hS σw
  have hf_cyc : ∀ c : S, (cyc σ (f c).1).card = c.1 := extractF_cyc_card hS σw
  have hg_mem : ∀ p : Σ c : S, Fin (c.1 - 1),
      (σ ^ (p.2.1 + 1)) (f p.1).1 ∈ (spec (n := n) S)ᶜ := by
    rintro ⟨c, j⟩
    rw [Finset.mem_compl]
    intro hmem
    have hsame : σ.SameCycle (f c).1 ((σ ^ (j.1 + 1)) (f c).1) :=
      ⟨((j.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hj_lt : j.1 + 1 < c.1 := by have := j.2; have := hpos c; omega
    have hne : (σ ^ (j.1 + 1)) (f c).1 ≠ (f c).1 := by
      intro heq
      have h0 : (σ ^ 0) (f c).1 = (f c).1 := rfl
      have := pow_apply_inj_of_lt_cyc_card σ (f c).1
        (by rw [hf_cyc c]; exact hj_lt) (by rw [hf_cyc c]; exact hpos c) (heq.trans h0.symm)
      omega
    have hcard1 := hσv.2 (f c).1
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hcard1
    have h1 : (f c).1 ∈ Finset.univ.filter (fun y => σ.SameCycle (f c).1 y ∧ y.val + 1 ∈ cycLens σ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Equiv.Perm.SameCycle.rfl, by rw [hσS]; exact (Finset.mem_filter.mp (f c).2).2⟩
    have h2 : (σ ^ (j.1 + 1)) (f c).1 ∈
        Finset.univ.filter (fun y => σ.SameCycle (f c).1 y ∧ y.val + 1 ∈ cycLens σ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsame, by rw [hσS]; exact (Finset.mem_filter.mp hmem).2⟩
    rw [hy₀, Finset.mem_singleton] at h1 h2
    exact hne (h2.trans h1.symm)
  let gFun : (Σ c : S, Fin (c.1 - 1)) → ((spec (n := n) S)ᶜ : Finset (Fin n)) :=
    fun p => ⟨(σ ^ (p.2.1 + 1)) (f p.1).1, hg_mem p⟩
  have hg_inj : Function.Injective gFun := by
    rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ heq
    have hval : (σ ^ (j₁.1 + 1)) (f c₁).1 = (σ ^ (j₂.1 + 1)) (f c₂).1 := congrArg Subtype.val heq
    have hsame1 : σ.SameCycle (f c₁).1 ((σ ^ (j₁.1 + 1)) (f c₁).1) :=
      ⟨((j₁.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hsame2 : σ.SameCycle (f c₂).1 ((σ ^ (j₂.1 + 1)) (f c₂).1) :=
      ⟨((j₂.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hc1 : (cyc σ ((σ ^ (j₁.1 + 1)) (f c₁).1)).card = c₁.1 := by
      rw [← cyc_eq_of_sameCycle hsame1, hf_cyc c₁]
    have hc2 : (cyc σ ((σ ^ (j₂.1 + 1)) (f c₂).1)).card = c₂.1 := by
      rw [← cyc_eq_of_sameCycle hsame2, hf_cyc c₂]
    have hc : c₁ = c₂ := Subtype.ext (by rw [← hc1, hval, hc2])
    subst hc
    have hj1 : j₁.1 + 1 < c₁.1 := by have := j₁.2; have := hpos c₁; omega
    have hj2 : j₂.1 + 1 < c₁.1 := by have := j₂.2; have := hpos c₁; omega
    have hj := pow_apply_inj_of_lt_cyc_card σ (f c₁).1
      (by rw [hf_cyc c₁]; exact hj1) (by rw [hf_cyc c₁]; exact hj2) hval
    have hj_eq : j₁.1 = j₂.1 := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))
  exact Equiv.ofBijective gFun
    ((Fintype.bijective_iff_injective_and_card gFun).mpr
      ⟨hg_inj, by rw [card_sigma_pred hS, Fintype.card_coe, hcompl_card]⟩)

lemma extractG_apply {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k)
    (σw : validWith n S) (p : Σ c : S, Fin (c.1 - 1)) :
    (extractG hS σw p).1 = (σw.1 ^ (p.2.1 + 1)) (extractF hS σw p.1).1 := rfl

/-- The bijection `validWith n S ≃ (S ≃ spec S) × ((Σ c : S, Fin (c.1 - 1)) ≃ (spec S)ᶜ)`. -/
noncomputable def validWithEquiv {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k) :
    (validWith n S) ≃
      (S ≃ spec (n := n) S) × ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))) := by
  classical
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hpos : ∀ c : S, 0 < c.1 := fun c => (Finset.mem_Icc.mp (hS_sub c.2)).1
  let invFun : (S ≃ spec (n := n) S) ×
      ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))) → validWith n S := fun fg =>
    let e := buildEquiv hS fg
    let σ := e.permCongr (shiftPerm hpos)
    have hsame_e : ∀ p q : Σ c : S, Fin c.1, σ.SameCycle (e p) (e q) ↔ p.1 = q.1 := by
      intro p q
      rw [← shiftPerm_sameCycle_iff hpos p q]
      exact sameCycle_permCongr_iff e (shiftPerm hpos) p q
    have hcyc_e : ∀ p : Σ c : S, Fin c.1, (cyc σ (e p)).card = p.1.1 := by
      intro p
      have hset : cyc σ (e p) = Finset.univ.image (fun j : Fin p.1.1 => e ⟨p.1, j⟩) := by
        ext y
        obtain ⟨q, rfl⟩ := e.surjective y
        simp only [cyc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hsame_e]
        constructor
        · intro h
          cases q with | mk c₂ i₂ =>
          simp only at h
          subst h
          exact ⟨i₂, rfl⟩
        · rintro ⟨j, hj⟩
          have hfst := congrArg Sigma.fst (e.injective hj)
          exact hfst
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ hj
        exact eq_of_heq (Sigma.mk.inj (e.injective hj)).2
    have hcycLens : cycLens σ = S := by
      ext c
      simp only [cycLens, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨p, rfl⟩ := e.surjective x
        change (cyc σ (e p)).card ∈ S
        rw [hcyc_e p]
        exact p.1.2
      · intro hc
        refine ⟨e ⟨⟨c, hc⟩, ⟨0, hpos ⟨c, hc⟩⟩⟩, ?_⟩
        exact hcyc_e ⟨⟨c, hc⟩, ⟨0, hpos ⟨c, hc⟩⟩⟩
    have hval1 : ∀ x y : Fin n,
        (Finset.univ.filter (fun z => σ.SameCycle x z)).card =
        (Finset.univ.filter (fun z => σ.SameCycle y z)).card → σ.SameCycle x y := by
      intro x y h
      obtain ⟨p, rfl⟩ := e.surjective x
      obtain ⟨q, rfl⟩ := e.surjective y
      change (cyc σ (e p)).card = (cyc σ (e q)).card at h
      rw [hcyc_e p, hcyc_e q] at h
      exact (hsame_e p q).mpr (Subtype.ext h)
    have hval2 : ∀ x : Fin n,
        (Finset.univ.filter (fun y => σ.SameCycle x y ∧ y.val + 1 ∈ cycLens σ)).card = 1 := by
      intro x
      obtain ⟨p, rfl⟩ := e.surjective x
      rw [Finset.card_eq_one]
      refine ⟨e ⟨p.1, ⟨0, hpos p.1⟩⟩, ?_⟩
      ext y
      obtain ⟨q, rfl⟩ := e.surjective y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsame_e,
        hcycLens]
      constructor
      · rintro ⟨hpq, hmem⟩
        cases q with | mk c₂ i₂ =>
        have hq0 : i₂.1 = 0 := by
          by_contra hne
          have hq1 : i₂.1 - 1 < c₂.1 - 1 := by have := i₂.2; have := hpos c₂; omega
          have hq_eq : e ⟨c₂, i₂⟩ = (fg.2 ⟨c₂, ⟨i₂.1 - 1, hq1⟩⟩).1 :=
            buildEquiv_of_ne hS fg c₂ i₂ hne hq1
          have hcomp := (fg.2 ⟨c₂, ⟨i₂.1 - 1, hq1⟩⟩).2
          rw [← hq_eq] at hcomp
          exact (Finset.mem_compl.mp hcomp) (by simpa [spec] using hmem)
        congr 1
        cases p with | mk c₁ i₁ =>
        simp only at hpq
        subst hpq
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hq0))
      · intro hy
        have hq := e.injective hy
        subst hq
        refine ⟨rfl, ?_⟩
        rw [buildEquiv_zero]
        exact (Finset.mem_filter.mp (fg.1 p.1).2).2
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hval1, hval2⟩, hcycLens⟩⟩
  refine
    { toFun := fun σw => (extractF hS σw, extractG hS σw)
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro σw
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let σ := σw.1
    let f := extractF hS σw
    let g := extractG hS σw
    let e := buildEquiv hS (f, g)
    have hf_cyc : ∀ c : S, (cyc σ (f c).1).card = c.1 := extractF_cyc_card hS σw
    have he_pow : ∀ p : Σ c : S, Fin c.1, e p = (σ ^ p.2.1) (f p.1).1 := by
      rintro ⟨c, i⟩
      by_cases h0 : i.1 = 0
      · have hi0 : i = ⟨0, hpos c⟩ := Fin.ext h0
        subst hi0
        rw [buildEquiv_zero]; simp
      · have hi1 : i.1 - 1 < c.1 - 1 := by have := i.2; have := hpos c; omega
        rw [buildEquiv_of_ne hS (f, g) c i h0 hi1]
        dsimp only [g]
        rw [extractG_apply]
        have : i.1 - 1 + 1 = i.1 := by omega
        rw [this]
    obtain ⟨p, rfl⟩ := e.surjective x
    change (e.permCongr (shiftPerm hpos)) (e p) = σ (e p)
    rw [Equiv.permCongr_apply, e.symm_apply_apply, he_pow, he_pow]
    change (σ ^ ((p.2.1 + 1) % p.1.1)) (f p.1).1 = σ ((σ ^ p.2.1) (f p.1).1)
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlt : p.2.1 + 1 < p.1.1
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : p.2.1 + 1 = p.1.1 := by omega
      rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, ← hf_cyc p.1,
        pow_cyc_card_apply]
  · rintro ⟨f, g⟩
    let σw := invFun (f, g)
    let e := buildEquiv hS (f, g)
    have hσ_def : σw.1 = e.permCongr (shiftPerm hpos) := rfl
    have hf_eq : extractF hS σw = f := by
      apply Equiv.ext
      intro c
      apply Subtype.ext
      have hsame_e : ∀ p q : Σ c : S, Fin c.1, σw.1.SameCycle (e p) (e q) ↔ p.1 = q.1 := by
        intro p q
        rw [hσ_def, ← shiftPerm_sameCycle_iff hpos p q]
        exact sameCycle_permCongr_iff e (shiftPerm hpos) p q
      have hcyc_e : (cyc σw.1 (f c).1).card = c.1 := by
        rw [← buildEquiv_zero hS (f, g) c (hpos c)]
        have hset : cyc σw.1 (e ⟨c, ⟨0, hpos c⟩⟩) =
            Finset.univ.image (fun j : Fin c.1 => e ⟨c, j⟩) := by
          ext y
          obtain ⟨q, rfl⟩ := e.surjective y
          simp only [cyc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hsame_e]
          constructor
          · intro h
            cases q with | mk c₂ i₂ =>
            simp only at h
            subst h
            exact ⟨i₂, rfl⟩
          · rintro ⟨j, hj⟩
            have hfst := congrArg Sigma.fst (e.injective hj)
            exact hfst
        rw [hset, Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ hj
          exact eq_of_heq (Sigma.mk.inj (e.injective hj)).2
      exact extractF_eq_of_mem hS σw c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc_e⟩) (f c).2
    have hg_eq : extractG hS σw = g := by
      apply Equiv.ext
      rintro ⟨c, j⟩
      apply Subtype.ext
      rw [extractG_apply, hf_eq]
      have hpow : ∀ m : ℕ, (σw.1 ^ m) (f c).1 =
          e ⟨c, ⟨m % c.1, Nat.mod_lt _ (hpos c)⟩⟩ := by
        intro m
        rw [← buildEquiv_zero hS (f, g) c (hpos c), hσ_def, permCongr_pow_apply, shiftPerm_pow_apply]
        simp
      rw [hpow (j.1 + 1)]
      have hj : j.1 + 1 < c.1 := by have := j.2; have := hpos c; omega
      have hmod : (⟨c, ⟨(j.1 + 1) % c.1, Nat.mod_lt _ (hpos c)⟩⟩ : Σ c : S, Fin c.1) =
          ⟨c, ⟨j.1 + 1, hj⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt hj)))
      rw [hmod, buildEquiv_succ]
    exact Prod.ext hf_eq hg_eq

lemma validWith_card {n k : ℕ} {S : Finset ℕ} (hS : S ∈ strictParts n k) :
    (validWith n S).card = k.factorial * (n - k).factorial := by
  classical
  have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hspec_card : (spec (n := n) S).card = k := (spec_card hS_sub).trans hS_card
  have hcompl_card : ((spec (n := n) S)ᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hspec_card]
  rw [← Fintype.card_coe, Fintype.card_congr (validWithEquiv hS), Fintype.card_prod]
  have h1 : Fintype.card (S ≃ spec (n := n) S) = k.factorial := by
    have e1 : S ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hS_card])
    have e2 : spec (n := n) S ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hspec_card])
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card ((Σ c : S, Fin (c.1 - 1)) ≃ ((spec (n := n) S)ᶜ : Finset (Fin n))) =
      (n - k).factorial := by
    have e1 : (Σ c : S, Fin (c.1 - 1)) ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (card_sigma_pred hS)
    have e2 : ((spec (n := n) S)ᶜ : Finset (Fin n)) ≃ Fin (n - k) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]

lemma a_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.Icc 1 n, k.factorial * (n - k).factorial * (strictParts n k).card := by
  classical
  have hpart : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => valid σ)) =
      (Finset.Icc 1 n).biUnion (fun k => (strictParts n k).biUnion (validWith n)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, validWith,
      Finset.mem_Icc]
    constructor
    · intro hσ
      refine ⟨(cycLens σ).card, ⟨cycLens_card_pos hn σ, cycLens_card_le σ⟩,
        cycLens σ, cycLens_mem_strictParts hσ, hσ, rfl⟩
    · rintro ⟨_, _, _, _, hσ, _⟩
      exact hσ
  have hdisj_k : ((Finset.Icc 1 n : Set ℕ).PairwiseDisjoint
      (fun k => (strictParts n k).biUnion (validWith n))) := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [Finset.mem_biUnion, validWith, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨S₁, hS₁, _, hσ₁⟩ := h₁
    obtain ⟨S₂, hS₂, _, hσ₂⟩ := h₂
    have hk₁ : S₁.card = k₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
    have hk₂ : S₂.card = k₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
    exact hne (by rw [← hk₁, ← hσ₁, hσ₂, hk₂])
  unfold a
  rw [hpart, Finset.card_biUnion hdisj_k]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hdisj_S : ((strictParts n k : Set (Finset ℕ)).PairwiseDisjoint (validWith n)) := by
    intro S₁ _ S₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [validWith, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [Finset.card_biUnion hdisj_S]
  have hsum : ∑ S ∈ strictParts n k, (validWith n S).card =
      ∑ _S ∈ strictParts n k, k.factorial * (n - k).factorial :=
    Finset.sum_congr rfl (fun S hS => validWith_card hS)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Part 2: Upper and lower bounds via compositions -/

/-- Compositions of `n` into `k` positive parts. -/
def comps (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter (fun x => ∑ i, x i = n)

/-- Compositions of `n` into `k` pairwise distinct positive parts. -/
def injComps (n k : ℕ) : Finset (Fin k → ℕ) :=
  (comps n k).filter Function.Injective

/-- Compositions of `n` into `k` positive parts with at least one repeated part. -/
def nonInjComps (n k : ℕ) : Finset (Fin k → ℕ) :=
  (comps n k).filter (fun x => ¬ Function.Injective x)

lemma comps_card_add_nonInjComps (n k : ℕ) :
    (injComps n k).card + (nonInjComps n k).card = (comps n k).card :=
  Finset.card_filter_add_card_filter_not Function.Injective

lemma injComps_card (n k : ℕ) :
    (injComps n k).card = k.factorial * (strictParts n k).card := by
  classical
  have hpart : injComps n k =
      (strictParts n k).biUnion (fun S => (injComps n k).filter (fun x => Finset.univ.image x = S)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hx_pi : ∀ i, x i ∈ Finset.Icc 1 n :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hx_sum : ∑ i, x i = n :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.univ.image x, ?_, hx, rfl⟩
      simp only [strictParts, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c hc
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
        obtain ⟨i, rfl⟩ := hc
        exact hx_pi i
      · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.sum_image (fun i _ j _ h => hx_inj h)]
        simpa using hx_sum
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hdisj : ((strictParts n k : Set (Finset ℕ)).PairwiseDisjoint
      (fun S => (injComps n k).filter (fun x => Finset.univ.image x = S))) := by
    intro S₁ _ S₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ S ∈ strictParts n k,
      ((injComps n k).filter (fun x => Finset.univ.image x = S)).card = k.factorial := by
    intro S hS
    have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
    let e : (Fin k ≃ S) ≃ ((injComps n k).filter (fun x => Finset.univ.image x = S)) :=
      { toFun := fun f =>
          ⟨fun i => (f i).1, by
            simp only [Finset.mem_filter, injComps, comps, Fintype.mem_piFinset]
            refine ⟨⟨⟨fun i => hS_sub (f i).2, ?_⟩, fun i j hij => f.injective (Subtype.ext hij)⟩, ?_⟩
            · rw [Fintype.sum_equiv f (fun i => (f i).1) (fun c => c.1) (fun _ => rfl)]
              exact (Finset.sum_coe_sort S id).trans hS_sum
            · ext c
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi⟩ => hi ▸ (f i).2, fun hc => ⟨f.symm ⟨c, hc⟩, by simp⟩⟩⟩
        invFun := fun ⟨x, hx⟩ =>
          have hx_inj : Function.Injective x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hx_img : Finset.univ.image x = S := (Finset.mem_filter.mp hx).2
          let fFun : Fin k → S := fun i =>
            ⟨x i, hx_img ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
          have hf_inj : Function.Injective fFun := fun i j h => hx_inj (congrArg Subtype.val h)
          Equiv.ofBijective fFun
            ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hf_inj, by simp [hS_card]⟩)
        left_inv := fun f => by ext i; rfl
        right_inv := fun ⟨x, hx⟩ => by ext i; rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr e]
    have eS : S ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hS_card])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eS), Fintype.card_perm,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

lemma comps_card : ∀ n, 1 ≤ n → ∀ k, 1 ≤ k → (comps n k).card = (n - 1).choose (k - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have h1 : comps 1 1 = {fun _ => 1} := by
            ext x
            simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
              Finset.mem_singleton, Fin.sum_univ_one]
            constructor
            · rintro ⟨_, hx⟩
              ext i
              rw [Fin.eq_zero i]
              exact hx
            · rintro rfl
              simp
          rw [h1, Finset.card_singleton]
          simp
        | succ r =>
          have h0 : comps 1 (r + 2) = ∅ := by
            ext x
            simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
              Finset.notMem_empty, iff_false]
            rintro ⟨hpi, hsum⟩
            have hge : r + 2 ≤ ∑ i : Fin (r + 2), x i := by
              calc r + 2 = ∑ _i : Fin (r + 2), 1 := by simp
                _ ≤ ∑ i : Fin (r + 2), x i := Finset.sum_le_sum (fun i _ => (hpi i).1)
            omega
          rw [h0, Finset.card_empty]
          simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      intro k hk
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          have h1 : comps (m + 2) 1 = {fun _ => m + 2} := by
            ext x
            simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
              Finset.mem_singleton, Fin.sum_univ_one]
            constructor
            · rintro ⟨_, hx⟩
              ext i
              rw [Fin.eq_zero i]
              exact hx
            · rintro rfl
              simp
          rw [h1, Finset.card_singleton]
          simp
        | succ r =>
          have hsplit : (comps (m + 2) (r + 2)).card =
              ((comps (m + 2) (r + 2)).filter (fun x => x (Fin.last (r + 1)) = 1)).card +
              ((comps (m + 2) (r + 2)).filter (fun x => ¬ x (Fin.last (r + 1)) = 1)).card :=
            (Finset.card_filter_add_card_filter_not _).symm
          have hcard1 : ((comps (m + 2) (r + 2)).filter (fun x => x (Fin.last (r + 1)) = 1)).card =
              (comps (m + 1) (r + 1)).card := by
            refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
            · intro x hx
              simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
              obtain ⟨⟨hpi, hsum⟩, hlast⟩ := hx
              rw [Fin.sum_univ_castSucc, hlast] at hsum
              have hsum' : ∑ i : Fin (r + 1), Fin.init x i = m + 1 := by
                simpa [Fin.init] using (by omega : ∑ i : Fin (r + 1), x i.castSucc = m + 1)
              refine ⟨fun i => ⟨(hpi i.castSucc).1, ?_⟩, hsum'⟩
              have hle : Fin.init x i ≤ ∑ j : Fin (r + 1), Fin.init x j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            · intro x₁ hx₁ x₂ hx₂ hinit
              have hl1 : x₁ (Fin.last (r + 1)) = 1 := (Finset.mem_filter.mp hx₁).2
              have hl2 : x₂ (Fin.last (r + 1)) = 1 := (Finset.mem_filter.mp hx₂).2
              ext i
              refine Fin.lastCases ?_ ?_ i
              · rw [hl1, hl2]
              · intro j
                exact congrFun hinit j
            · intro y hy
              simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hy
              refine ⟨Fin.snoc y 1, ?_, by simp [Fin.init_snoc]⟩
              simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
                Fin.snoc_last, and_true]
              refine ⟨?_, ?_⟩
              · intro i
                refine Fin.lastCases ?_ ?_ i
                · simp
                · intro j
                  simp only [Fin.snoc_castSucc]
                  exact ⟨(hy.1 j).1, by have := (hy.1 j).2; omega⟩
              · rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                omega
          have hcard2 : ((comps (m + 2) (r + 2)).filter (fun x => ¬ x (Fin.last (r + 1)) = 1)).card =
              (comps (m + 1) (r + 2)).card := by
            refine Finset.card_bij
              (fun x _ => Function.update x (Fin.last (r + 1)) (x (Fin.last (r + 1)) - 1)) ?_ ?_ ?_
            · intro x hx
              simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
              obtain ⟨⟨hpi, hsum⟩, hlast⟩ := hx
              have hge2 : 2 ≤ x (Fin.last (r + 1)) := by have := (hpi (Fin.last (r + 1))).1; omega
              have hsum' : ∑ i : Fin (r + 2),
                  Function.update x (Fin.last (r + 1)) (x (Fin.last (r + 1)) - 1) i = m + 1 := by
                rw [Fin.sum_univ_castSucc] at hsum ⊢
                have hcast : ∀ i : Fin (r + 1),
                    Function.update x (Fin.last (r + 1)) (x (Fin.last (r + 1)) - 1) i.castSucc =
                      x i.castSucc := fun i =>
                  Function.update_of_ne (Fin.castSucc_ne_last i) _ _
                simp only [hcast, Function.update_self]
                omega
              refine ⟨fun i => ⟨?_, ?_⟩, hsum'⟩
              · by_cases hi : i = Fin.last (r + 1)
                · subst hi; simp; omega
                · rw [Function.update_of_ne hi]; exact (hpi i).1
              · have hle : Function.update x (Fin.last (r + 1)) (x (Fin.last (r + 1)) - 1) i ≤
                    ∑ j : Fin (r + 2),
                      Function.update x (Fin.last (r + 1)) (x (Fin.last (r + 1)) - 1) j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega
            · intro x₁ hx₁ x₂ hx₂ hupd
              have h1 : 2 ≤ x₁ (Fin.last (r + 1)) := by
                have ha := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
                  (Fin.last (r + 1)))
                have hb := (Finset.mem_filter.mp hx₁).2
                rw [Finset.mem_Icc] at ha; omega
              have h2 : 2 ≤ x₂ (Fin.last (r + 1)) := by
                have ha := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1
                  (Fin.last (r + 1)))
                have hb := (Finset.mem_filter.mp hx₂).2
                rw [Finset.mem_Icc] at ha; omega
              ext i
              by_cases hi : i = Fin.last (r + 1)
              · subst hi
                have := congrFun hupd (Fin.last (r + 1))
                simp only [Function.update_self] at this
                omega
              · have := congrFun hupd i
                simpa [Function.update_of_ne hi] using this
            · intro y hy
              simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hy
              refine ⟨Function.update y (Fin.last (r + 1)) (y (Fin.last (r + 1)) + 1), ?_, ?_⟩
              · simp only [comps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
                  Function.update_self]
                refine ⟨⟨fun i => ?_, ?_⟩, by have := (hy.1 (Fin.last (r + 1))).1; omega⟩
                · by_cases hi : i = Fin.last (r + 1)
                  · subst hi; simp; have := hy.1 (Fin.last (r + 1)); omega
                  · rw [Function.update_of_ne hi]; have := hy.1 i; omega
                · rw [Fin.sum_univ_castSucc]
                  have hcast : ∀ i : Fin (r + 1),
                      Function.update y (Fin.last (r + 1)) (y (Fin.last (r + 1)) + 1) i.castSucc =
                        y i.castSucc := fun i =>
                    Function.update_of_ne (Fin.castSucc_ne_last i) _ _
                  simp only [hcast, Function.update_self]
                  have hy' := hy.2
                  rw [Fin.sum_univ_castSucc] at hy'
                  omega
              · ext i
                by_cases hi : i = Fin.last (r + 1)
                · subst hi; simp
                · simp [Function.update_of_ne hi]
          rw [hsplit, hcard1, hcard2, ih hm (r + 1) (by omega), ih hm (r + 2) (by omega)]
          simp only [Nat.add_sub_cancel]
          exact (Nat.choose_succ_succ m r).symm

lemma nonInjComps_card_le (n k : ℕ) :
    (nonInjComps n k).card ≤ k ^ 2 * n ^ (k - 2) := by
  classical
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hsub : nonInjComps n k ⊆ pairs.biUnion (fun p => (comps n k).filter (fun x => x p.1 = x p.2)) := by
    intro x hx
    simp only [nonInjComps, Finset.mem_filter] at hx
    obtain ⟨hx_c, hnot⟩ := hx
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    simp only [Finset.mem_biUnion, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(i, j), hne, hx_c, heq⟩
  have hle1 : (nonInjComps n k).card ≤
      ∑ p ∈ pairs, ((comps n k).filter (fun x => x p.1 = x p.2)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpair_le : ∀ p ∈ pairs, ((comps n k).filter (fun x => x p.1 = x p.2)).card ≤ n ^ (k - 2) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let rest := {r : Fin k // r ≠ p.1 ∧ r ≠ p.2}
    let proj : (Fin k → ℕ) → (rest → ℕ) := fun x r => x r.1
    let target : Finset (rest → ℕ) := Fintype.piFinset (fun _ : rest => Finset.Icc 1 n)
    have hcard_rest : Fintype.card rest = k - 2 := by
      have hset : (Finset.univ.filter (fun r : Fin k => r ≠ p.1 ∧ r ≠ p.2)) =
          (Finset.univ : Finset (Fin k)) \ {p.1, p.2} := by
        ext r; simp [not_or]
      rw [Fintype.card_subtype, hset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
    have htarget_card : target.card = n ^ (k - 2) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_rest]
      simp
    rw [← htarget_card]
    refine Finset.card_le_card_of_injOn proj ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hx_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx'.1).1
      exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr (fun r => hx_pi r.1))
    · intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hx_sum : ∑ r, x r = n := (Finset.mem_filter.mp hx'.1).2
      have hy_sum : ∑ r, y r = n := (Finset.mem_filter.mp hy'.1).2
      have hrest_eq : ∀ r : Fin k, r ≠ p.1 → r ≠ p.2 → x r = y r := fun r h1 h2 =>
        congrFun hxy ⟨r, h1, h2⟩
      have hsum_split : ∀ z : Fin k → ℕ, z p.1 = z p.2 →
          ∑ r : Fin k, z r = 2 * z p.1 + ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {p.1, p.2}, z r := by
        intro z hz
        have hpair_sub : ({p.1, p.2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hne, ← hz]
        ring
      have hsx := hsum_split x hx'.2
      have hsy := hsum_split y hy'.2
      rw [hx_sum] at hsx
      rw [hy_sum] at hsy
      have hsum_rest : ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {p.1, p.2}, x r =
          ∑ r ∈ (Finset.univ : Finset (Fin k)) \ {p.1, p.2}, y r := by
        refine Finset.sum_congr rfl ?_
        intro r hr
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hr
        exact hrest_eq r hr.1 hr.2
      have hxp1 : x p.1 = y p.1 := by omega
      ext r
      by_cases h1 : r = p.1
      · subst h1; exact hxp1
      · by_cases h2 : r = p.2
        · subst h2; rw [← hx'.2, ← hy'.2, hxp1]
        · exact hrest_eq r h1 h2
  calc (nonInjComps n k).card
      ≤ ∑ p ∈ pairs, ((comps n k).filter (fun x => x p.1 = x p.2)).card := hle1
    _ ≤ ∑ _p ∈ pairs, n ^ (k - 2) := Finset.sum_le_sum hpair_le
    _ = pairs.card * n ^ (k - 2) := by simp
    _ ≤ k ^ 2 * n ^ (k - 2) := by
        refine Nat.mul_le_mul_right _ ?_
        calc pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_le_univ _
          _ = k ^ 2 := by simp [sq]

/-! ### Part 3: Dominated convergence -/

/-- The `m`-th term (corresponding to `k = m + 1` cycles) in `a n / (n - 1)!`. -/
noncomputable def term (n m : ℕ) : ℝ :=
  if m + 1 ≤ n then
    (((m + 1).factorial * (n - (m + 1)).factorial * (strictParts n (m + 1)).card : ℕ) : ℝ) /
      ((n - 1).factorial : ℝ)
  else 0

lemma a_div_factorial_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℝ) / ((n - 1).factorial : ℝ) = ∑' m : ℕ, term n m := by
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [a_eq_sum hn, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      simp only [term, hk1, hk.2, ↓reduceIte]
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    simp [term, show ¬ m + 1 ≤ n by omega]

lemma term_nonneg (n m : ℕ) : 0 ≤ term n m := by
  unfold term
  split_ifs <;> positivity

lemma term_le_inv_factorial (n m : ℕ) : term n m ≤ 1 / (m.factorial : ℝ) := by
  unfold term
  split_ifs with h
  · have hcc : (comps n (m + 1)).card = (n - 1).choose m := by
      simpa using comps_card n (by omega) (m + 1) (by omega)
    have h1 : (m + 1).factorial * (strictParts n (m + 1)).card ≤ (n - 1).choose m := by
      rw [← injComps_card, ← hcc]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (n - 1).choose m * (n - (m + 1)).factorial * m.factorial = (n - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n - 1 by omega)
      have hsub : n - 1 - m = n - (m + 1) := by omega
      rw [hsub] at this
      linarith
    have h3 : (m + 1).factorial * (n - (m + 1)).factorial * (strictParts n (m + 1)).card * m.factorial ≤
        (n - 1).factorial := by
      calc (m + 1).factorial * (n - (m + 1)).factorial * (strictParts n (m + 1)).card * m.factorial
          = ((m + 1).factorial * (strictParts n (m + 1)).card) * (n - (m + 1)).factorial * m.factorial := by ring
        _ ≤ (n - 1).choose m * (n - (m + 1)).factorial * m.factorial := by
            gcongr
        _ = (n - 1).factorial := h2
    have h3r : (((m + 1).factorial * (n - (m + 1)).factorial * (strictParts n (m + 1)).card : ℕ) : ℝ) *
        (m.factorial : ℝ) ≤ ((n - 1).factorial : ℝ) := by
      exact_mod_cast h3
    have hfac1 : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
    have hfac2 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ hfac1 hfac2, one_mul]
    exact h3r
  · positivity

lemma pow_mul_factorial_le_factorial (a j : ℕ) :
    a ^ j * a.factorial ≤ (a + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc a ^ (j + 1) * a.factorial
        = a * (a ^ j * a.factorial) := by ring
      _ ≤ (a + j + 1) * (a + j).factorial := by
          exact Nat.mul_le_mul (by omega) ih
      _ = (a + (j + 1)).factorial := by
          rw [← add_assoc, Nat.factorial_succ]

lemma tendsto_term (m : ℕ) :
    Tendsto (fun n => term n m) atTop (nhds (1 / (m.factorial : ℝ))) := by
  cases m with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [term, zero_add, hn, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one]
    have hinj : (injComps n 1).card = (comps n 1).card := by
      refine congrArg Finset.card (Finset.filter_true_of_mem ?_)
      intro x _ i j _
      exact Subsingleton.elim i j
    have hsp : 1 * (strictParts n 1).card = 1 := by
      have := injComps_card n 1
      rw [Nat.factorial_one] at this
      rw [← this, hinj, comps_card n hn 1 le_rfl]
      simp
    have hsp' : (strictParts n 1).card = 1 := by omega
    rw [hsp', Nat.factorial_one, one_mul, mul_one]
    have hpos : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    exact (div_self hpos).symm
  | succ r =>
    let k := r + 2
    let lb : ℕ → ℝ := fun n =>
      1 / ((r + 1).factorial : ℝ) -
        (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ r * (1 / ((n : ℝ) - (k : ℝ)))
    have hlb_tendsto : Tendsto lb atTop (nhds (1 / ((r + 1).factorial : ℝ))) := by
      have hdiv_zero : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hratio_one : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 / (1 - (k : ℝ) / (n : ℝ))) atTop (nhds (1 / (1 - 0))) := by
          refine tendsto_const_nhds.div (tendsto_const_nhds.sub hdiv_zero) (by norm_num)
        rw [sub_zero, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := by
          have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hn
          linarith
        field_simp [hn0, hnk]
      have herr_zero : Tendsto (fun n : ℕ =>
          (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ r * (1 / ((n : ℝ) - (k : ℝ))))
          atTop (nhds 0) := by
        have h := ((tendsto_const_nhds (x := (k : ℝ) ^ 2)).mul (hratio_one.pow r)).mul hinv_zero
        simpa using h
      simpa [lb] using (tendsto_const_nhds (x := 1 / ((r + 1).factorial : ℝ))).sub herr_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop k] with n hn
      have hkn : k ≤ n := by omega
      have hnk_pos : 0 < n - k := by omega
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
      have hchoose_eq : (((n - 1).choose (r + 1) * (n - k).factorial : ℕ) : ℝ) / ((n - 1).factorial : ℝ) =
          1 / ((r + 1).factorial : ℝ) := by
        have hmul := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ n - 1 by omega)
        have hsub : n - 1 - (r + 1) = n - k := by omega
        rw [hsub] at hmul
        have hmul_r : (((n - 1).choose (r + 1) * (n - k).factorial : ℕ) : ℝ) * ((r + 1).factorial : ℝ) =
            ((n - 1).factorial : ℝ) := by
          exact_mod_cast (by linarith : (n - 1).choose (r + 1) * (n - k).factorial * (r + 1).factorial =
            (n - 1).factorial)
        have hr_pos : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
        rw [div_eq_div_iff (ne_of_gt hfac_pos) hr_pos, one_mul, hmul_r]
      have hcard_eq : (k.factorial * (strictParts n k).card) + (nonInjComps n k).card =
          (n - 1).choose (r + 1) := by
        rw [← injComps_card, comps_card_add_nonInjComps, comps_card n (by omega) k (by omega)]
        simp [k]
      have hnoninj : (nonInjComps n k).card ≤ k ^ 2 * n ^ r := by
        simpa [k] using nonInjComps_card_le n k
      have hterm_ge : 1 / ((r + 1).factorial : ℝ) -
          (((k ^ 2 * n ^ r * (n - k).factorial : ℕ) : ℝ) / ((n - 1).factorial : ℝ)) ≤ term n (r + 1) := by
        simp only [term, show r + 1 + 1 = k from rfl, hkn, ↓reduceIte]
        rw [← hchoose_eq, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hfac_pos)
        rw [sub_le_iff_le_add]
        have hnat : (n - 1).choose (r + 1) * (n - k).factorial ≤
            k.factorial * (n - k).factorial * (strictParts n k).card +
            k ^ 2 * n ^ r * (n - k).factorial := by
          calc (n - 1).choose (r + 1) * (n - k).factorial
              = (k.factorial * (strictParts n k).card + (nonInjComps n k).card) * (n - k).factorial := by
                  rw [hcard_eq]
            _ = k.factorial * (n - k).factorial * (strictParts n k).card +
                  (nonInjComps n k).card * (n - k).factorial := by ring
            _ ≤ k.factorial * (n - k).factorial * (strictParts n k).card +
                  k ^ 2 * n ^ r * (n - k).factorial := by gcongr
        exact_mod_cast hnat
      have hfac_bound : (n - k) ^ (r + 1) * (n - k).factorial ≤ (n - 1).factorial := by
        have := pow_mul_factorial_le_factorial (n - k) (r + 1)
        have heq : n - k + (r + 1) = n - 1 := by omega
        rwa [heq] at this
      have herr_le : (((k ^ 2 * n ^ r * (n - k).factorial : ℕ) : ℝ) / ((n - 1).factorial : ℝ)) ≤
          (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ r * (1 / ((n : ℝ) - (k : ℝ))) := by
        have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
        have hnk_rpos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
          rw [← hnk_cast]; exact_mod_cast hnk_pos
        have hfb : ((n : ℝ) - (k : ℝ)) ^ (r + 1) * ((n - k).factorial : ℝ) ≤ ((n - 1).factorial : ℝ) := by
          rw [← hnk_cast]; exact_mod_cast hfac_bound
        have hrhs : (k : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) ^ r * (1 / ((n : ℝ) - (k : ℝ))) =
            (k : ℝ) ^ 2 * ((n : ℝ) ^ r / ((n : ℝ) - (k : ℝ)) ^ (r + 1)) := by
          rw [div_pow, mul_assoc, mul_one_div, div_div, ← pow_succ]
        rw [hrhs, div_le_iff₀ hfac_pos]
        have hstep : (((k ^ 2 * n ^ r * (n - k).factorial : ℕ) : ℝ)) =
            (k : ℝ) ^ 2 * (n : ℝ) ^ r * ((n - k).factorial : ℝ) := by push_cast; ring
        rw [hstep]
        calc (k : ℝ) ^ 2 * (n : ℝ) ^ r * ((n - k).factorial : ℝ)
            = (k : ℝ) ^ 2 * ((n : ℝ) ^ r / ((n : ℝ) - (k : ℝ)) ^ (r + 1)) *
                (((n : ℝ) - (k : ℝ)) ^ (r + 1) * ((n - k).factorial : ℝ)) := by
              field_simp [ne_of_gt hnk_rpos]
          _ ≤ (k : ℝ) ^ 2 * ((n : ℝ) ^ r / ((n : ℝ) - (k : ℝ)) ^ (r + 1)) *
                ((n - 1).factorial : ℝ) := by
              gcongr
      linarith
    · filter_upwards with n
      exact term_le_inv_factorial n (r + 1)

lemma hasSum_inv_factorial_exp_one :
    HasSum (fun m : ℕ => (1 : ℝ) / (m.factorial : ℝ)) (Real.exp 1) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)

lemma tendsto_a_div_factorial :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n - 1).factorial : ℝ)) atTop (nhds (Real.exp 1)) := by
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / (m.factorial : ℝ)) :=
    hasSum_inv_factorial_exp_one.summable
  have htsum : Tendsto (fun n : ℕ => ∑' m : ℕ, term n m) atTop
      (nhds (∑' m : ℕ, (1 : ℝ) / (m.factorial : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum tendsto_term ?_
    filter_upwards with n m
    rw [Real.norm_of_nonneg (term_nonneg n m)]
    exact term_le_inv_factorial n m
  rw [hasSum_inv_factorial_exp_one.tsum_eq] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (a_div_factorial_eq_tsum hn).symm

end OMA.P_oeis_a364281

theorem OMA.solution : type_of% @OMA.S_oeis_a364281.main := by
  have h := OMA.P_oeis_a364281.tendsto_a_div_factorial.div_const (Real.exp 1)
  rw [div_self (Real.exp_ne_zero 1)] at h
  refine h.congr (fun n => ?_)
  rw [div_div, mul_comm]
