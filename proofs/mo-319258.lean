import OMAStatements.S_mo_319258

/-!
# Solution to MathOverflow 319258

For every DGBV algebra `(V, ·, ∂, Δ)` over `ℂ`, we construct a canonical `L_∞` structure
`(V_{S¹}, ℓ¹_{S¹}, ℓ²_{S¹}, ℓ³_{S¹}, …)` on `V_{S¹} = V ⊗ ℂ[u⁻¹]` (`|u| = 2`) with `j`-ary
operation of degree `4 - 3j`, defined explicitly by `ℓ¹_{S¹} := ∂_{S¹} = ∂ + u Δ` and
`ℓʲ_{S¹}(x₁, …, xⱼ) := (-1)ʲ u^{2 - j} (Δ x_{1,0}) ⋯ (Δ x_{j,0})` for all `j ≥ 2`.
In particular `ℓ²_{S¹}(x, y) = (Δ x₀) · (Δ y₀) = [x, y]_{S¹}` on the nose, all quadratic
`L_∞` coderivation relations follow from `∂_{S¹}² = 0`, `Δ ∂ + ∂ Δ = 0`, `Δ² = 0`, the graded
Leibniz rule, and the all-arity Batalin-Vilkovisky identity, and the assignment is strictly
functorial with respect to all morphisms of DGBV algebras.
-/

namespace MO319258Proof

open OMA.S_mo_319258

universe u

noncomputable section

/-! ### 1. Sign arithmetic (`(-1)^a` for `a : ℤ`) and Koszul signs -/

private def sgn (a : ℤ) : ℤ :=
  if a % 2 = 0 then 1 else -1

private lemma zpow_eq_sgn (a : ℤ) : ((-1 : ℤˣ) ^ a).val = sgn a := by
  unfold sgn
  have h : a = 2 * (a / 2) + a % 2 := (Int.mul_ediv_add_emod a 2).symm
  have hsq : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by ext; norm_num
  rcases Int.emod_two_eq_zero_or_one a with hm | hm
  · rw [if_pos hm]
    have hu : (-1 : ℤˣ) ^ a = 1 := by
      rw [h, hm, add_zero, zpow_mul, hsq, one_zpow]
    rw [hu]; rfl
  · rw [if_neg (by omega)]
    have hu : (-1 : ℤˣ) ^ a = -1 := by
      rw [h, hm, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    rw [hu]; rfl

private lemma sgn_zero : sgn 0 = 1 := rfl

private lemma sgn_one : sgn 1 = -1 := rfl

private lemma sgn_two : sgn 2 = 1 := rfl

private lemma sgn_even {a : ℤ} (h : a % 2 = 0) : sgn a = 1 := if_pos h

private lemma sgn_congr {a b : ℤ} (h : (a - b) % 2 = 0) : sgn a = sgn b := by
  unfold sgn
  have : a % 2 = b % 2 := by omega
  rw [this]

private lemma sgn_add (a b : ℤ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · rw [if_pos (by omega), if_pos ha, if_pos hb]; norm_num
  · rw [if_neg (by omega), if_pos ha, if_neg (by omega)]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos hb]; norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; norm_num

private lemma sgn_self (a : ℤ) : sgn a * sgn a = 1 := by
  rw [← sgn_add]; exact sgn_even (by omega)

private lemma sgn_neg (a : ℤ) : sgn (-a) = sgn a :=
  sgn_congr (by omega)

private lemma sgn_sub (a b : ℤ) : sgn (a - b) = sgn a * sgn b := by
  rw [sub_eq_add_neg, sgn_add, sgn_neg]

private lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, sgn_add, ih, Finset.prod_insert ha]

private lemma sgn_mul_congr {a₁ a₂ b₁ b₂ : ℤ} (ha : (a₁ - a₂) % 2 = 0)
    (hb : (b₁ - b₂) % 2 = 0) : sgn (a₁ * b₁) = sgn (a₂ * b₂) := by
  apply sgn_congr
  have : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [this, Int.add_emod, Int.mul_emod (a₁ - a₂), ha, zero_mul, Int.zero_emod, zero_add,
    Int.mul_emod a₂, hb, mul_zero, Int.zero_emod, Int.zero_emod]

private lemma sgn_smul_mul {R : Type u} [Ring R] (a : ℤ) (x y : R) :
    (sgn a • x) * y = sgn a • (x * y) :=
  Algebra.smul_mul_assoc (sgn a) x y

private lemma mul_sgn_smul {R : Type u} [Ring R] (a : ℤ) (x y : R) :
    x * (sgn a • y) = sgn a • (x * y) :=
  Algebra.mul_smul_comm (sgn a) x y

private lemma koszulSign_eq_sgn {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszulSign d σ =
      sgn (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1),
        d (σ p.1) * d (σ p.2)) := by
  rw [koszulSign, sgn_sum]
  exact Finset.prod_congr rfl fun _ _ => zpow_eq_sgn _

private lemma koszulSign_congr_parity {n : ℕ} {d₁ d₂ : Fin n → ℤ}
    (hd : ∀ i, (d₁ i - d₂ i) % 2 = 0) (σ : Equiv.Perm (Fin n)) :
    koszulSign d₁ σ = koszulSign d₂ σ := by
  simp only [koszulSign, zpow_eq_sgn]
  exact Finset.prod_congr rfl fun p _ => sgn_mul_congr (hd _) (hd _)

private lemma koszulSign_refl {n : ℕ} (d : Fin n → ℤ) :
    koszulSign d (Equiv.refl (Fin n)) = 1 := by
  rw [koszulSign]
  refine Finset.prod_eq_one fun p hp => ?_
  have h := (Finset.mem_filter.mp hp).2
  exact absurd (lt_trans h.1 h.2) (lt_irrefl _)

/-- Cocycle identity for `koszulSign`: `ε(d, σ * τ) = ε(d, σ) * ε(d ∘ σ, τ)`. -/
private lemma koszulSign_mul {n : ℕ} (d : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    koszulSign d (σ * τ) = koszulSign d σ * koszulSign (d ∘ σ) τ := by
  have hpair : ∀ u v : Fin n, u < v →
      (if τ u < τ v then (1 : ℤ) else sgn (d (σ (τ v)) * d (σ (τ u)))) *
      (if σ (τ u) < σ (τ v) then 1 else sgn (d (σ (τ u)) * d (σ (τ v)))) =
      (if τ u < τ v then
        (if σ (τ u) < σ (τ v) then 1 else sgn (d (σ (τ u)) * d (σ (τ v))))
       else
        (if σ (τ v) < σ (τ u) then 1 else sgn (d (σ (τ v)) * d (σ (τ u))))) := by
    intro u v huv
    have hne_τ : τ u ≠ τ v := fun h => (ne_of_lt huv) (τ.injective h)
    have hne_στ : σ (τ u) ≠ σ (τ v) := fun h => hne_τ (σ.injective h)
    by_cases h1 : τ u < τ v
    · simp [h1]
    · have h1' : τ v < τ u := lt_of_le_of_ne (not_lt.mp h1) hne_τ.symm
      rw [if_neg h1, if_neg h1]
      by_cases h2 : σ (τ u) < σ (τ v)
      · have h2' : ¬ σ (τ v) < σ (τ u) := not_lt_of_gt h2
        rw [if_pos h2, if_neg h2', mul_one]
      · have h2' : σ (τ v) < σ (τ u) := lt_of_le_of_ne (not_lt.mp h2) hne_στ.symm
        rw [if_neg h2, if_pos h2', mul_comm (d (σ (τ u))), sgn_self]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hform : ∀ (e : Fin n → ℤ) (π : Equiv.Perm (Fin n)),
      koszulSign e π = ∏ p ∈ S, if π p.2 < π p.1 then sgn (e (π p.1) * e (π p.2)) else 1 := by
    intro e π
    rw [koszulSign, ← Finset.prod_filter]
    simp only [S, Finset.filter_filter, zpow_eq_sgn]
  have hστ : koszulSign d (σ * τ) =
      ∏ p ∈ S, if σ (τ p.1) < σ (τ p.2) then 1 else sgn (d (σ (τ p.1)) * d (σ (τ p.2))) := by
    rw [hform]; refine Finset.prod_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ (τ p.1) ≠ σ (τ p.2) := fun h => (ne_of_lt hlt) (τ.injective (σ.injective h))
    by_cases h : σ (τ p.1) < σ (τ p.2)
    · have h' : ¬ (σ * τ) p.2 < (σ * τ) p.1 := not_lt_of_gt h
      rw [if_neg h', if_pos h]
    · have h' : (σ * τ) p.2 < (σ * τ) p.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
      rw [if_pos h', if_neg h]; rfl
  have hτ : koszulSign (d ∘ σ) τ =
      ∏ p ∈ S, if τ p.1 < τ p.2 then 1 else sgn (d (σ (τ p.2)) * d (σ (τ p.1))) := by
    rw [hform]; refine Finset.prod_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : τ p.1 ≠ τ p.2 := fun h => (ne_of_lt hlt) (τ.injective h)
    simp only [Function.comp_apply]
    by_cases h : τ p.1 < τ p.2
    · rw [if_pos h, if_neg (not_lt_of_gt h)]
    · rw [if_neg h, if_pos (lt_of_le_of_ne (not_lt.mp h) hne.symm), mul_comm (d (σ (τ p.1)))]
  have hσ : koszulSign d σ =
      ∏ p ∈ S,
        if τ p.1 < τ p.2 then
          (if σ (τ p.1) < σ (τ p.2) then 1 else sgn (d (σ (τ p.1)) * d (σ (τ p.2))))
        else
          (if σ (τ p.2) < σ (τ p.1) then 1 else sgn (d (σ (τ p.2)) * d (σ (τ p.1)))) := by
    rw [hform]; symm
    let emb : Fin n × Fin n → Fin n × Fin n := fun p =>
      if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
    refine Finset.prod_bij (fun p _ => emb p) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : τ p.1 ≠ τ p.2 := fun h => (ne_of_lt hlt) (τ.injective h)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      dsimp only [emb] at heq
      by_cases c1 : τ p₁.1 < τ p₁.2 <;> by_cases c2 : τ p₂.1 < τ p₂.2 <;>
        simp only [c1, c2, if_true, if_false, Prod.mk.injEq] at heq
      · exact Prod.ext (τ.injective heq.1) (τ.injective heq.2)
      · have := lt_trans (τ.injective heq.1 ▸ h1) (τ.injective heq.2.symm ▸ h2)
        exact absurd this (lt_irrefl _)
      · have := lt_trans (τ.injective heq.2 ▸ h1) (τ.injective heq.1.symm ▸ h2)
        exact absurd this (lt_irrefl _)
      · exact Prod.ext (τ.injective heq.2) (τ.injective heq.1)
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hne : τ.symm q.1 ≠ τ.symm q.2 := fun h => (ne_of_lt hlt) (τ.symm.injective h)
      by_cases h : τ.symm q.1 < τ.symm q.2
      · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
        simp [emb, hlt]
      · have h' : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
        refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, ?_⟩
        simp [emb, not_lt_of_gt hlt]
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : τ p.1 ≠ τ p.2 := fun h => (ne_of_lt hlt) (τ.injective h)
      by_cases h : τ p.1 < τ p.2
      · have hemb : emb p = (τ p.1, τ p.2) := if_pos h
        rw [hemb, if_pos h]
        have hne' : σ (τ p.1) ≠ σ (τ p.2) := fun hs => hne (σ.injective hs)
        by_cases hs : σ (τ p.1) < σ (τ p.2)
        · rw [if_pos hs, if_neg (not_lt_of_gt hs)]
        · rw [if_neg hs, if_pos (lt_of_le_of_ne (not_lt.mp hs) hne'.symm)]
      · have hemb : emb p = (τ p.2, τ p.1) := if_neg h
        rw [hemb, if_neg h]
        have hne' : σ (τ p.2) ≠ σ (τ p.1) := fun hs => hne.symm (σ.injective hs)
        by_cases hs : σ (τ p.2) < σ (τ p.1)
        · rw [if_pos hs, if_neg (not_lt_of_gt hs)]
        · rw [if_neg hs, if_pos (lt_of_le_of_ne (not_lt.mp hs) hne'.symm)]
  have hprod : koszulSign (d ∘ σ) τ * koszulSign d (σ * τ) = koszulSign d σ := by
    rw [hτ, hστ, hσ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
  have hself : koszulSign (d ∘ σ) τ * koszulSign (d ∘ σ) τ = 1 := by
    rw [koszulSign_eq_sgn]; exact sgn_self _
  calc koszulSign d (σ * τ)
      = 1 * koszulSign d (σ * τ) := (one_mul _).symm
    _ = (koszulSign (d ∘ σ) τ * koszulSign (d ∘ σ) τ) * koszulSign d (σ * τ) := by rw [hself]
    _ = koszulSign (d ∘ σ) τ * (koszulSign (d ∘ σ) τ * koszulSign d (σ * τ)) := mul_assoc _ _ _
    _ = koszulSign d σ * koszulSign (d ∘ σ) τ := by rw [hprod, mul_comm]

private lemma koszulSign_swap_adj {m : ℕ} (d : Fin (m + 1) → ℤ) (i : Fin m) :
    koszulSign d (Equiv.swap i.castSucc i.succ) = sgn (d i.castSucc * d i.succ) := by
  let σ := Equiv.swap i.castSucc i.succ
  have hset : Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 ∧ σ p.2 < σ p.1) =
      {(i.castSucc, i.succ)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hσ⟩
      by_cases ha1 : a = i.castSucc
      · subst ha1
        have hσa : σ i.castSucc = i.succ := Equiv.swap_apply_left _ _
        rw [hσa] at hσ
        by_cases hb1 : b = i.succ
        · exact ⟨rfl, hb1⟩
        · have hb_ne : b ≠ i.castSucc := ne_of_gt hab
          rw [Equiv.swap_apply_of_ne_of_ne hb_ne hb1] at hσ
          exact False.elim (hb1 (Fin.ext (by have : i.1 < b.1 := hab; have : b.1 < i.1 + 1 := hσ; omega)))
      · by_cases ha2 : a = i.succ
        · subst ha2
          have hσa : σ i.succ = i.castSucc := Equiv.swap_apply_right _ _
          rw [hσa] at hσ
          have hb1 : b ≠ i.castSucc := by intro h; subst h; exact absurd hab (by simp [Fin.lt_def])
          have hb2 : b ≠ i.succ := ne_of_gt hab
          rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2] at hσ
          exact absurd (lt_trans hab hσ) (not_lt_of_gt i.castSucc_lt_succ)
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2] at hσ
          by_cases hb1 : b = i.castSucc
          · subst hb1; rw [Equiv.swap_apply_left] at hσ
            exact absurd (lt_trans (Fin.castSucc_lt_succ) hσ) (not_lt_of_gt hab)
          · by_cases hb2 : b = i.succ
            · subst hb2; rw [Equiv.swap_apply_right] at hσ
              have : a.1 < i.1 + 1 := hab
              have : i.1 < a.1 := hσ
              exact False.elim (ha1 (Fin.ext (by omega)))
            · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2] at hσ
              exact absurd (lt_trans hab hσ) (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩
      simp [σ]
  rw [koszulSign, hset, Finset.prod_singleton, zpow_eq_sgn]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm (d i.succ)]

/-! ### 2. Ordered products, graded commutativity, Leibniz rule, and higher BV identity -/

private def finProd {V : DGBVAlgebra.{u}} : ∀ {j : ℕ}, (Fin j → V.carrier) → V.carrier
  | 0, _ => 1
  | _ + 1, a => a 0 * finProd (Fin.tail a)

private lemma finProd_zero {V : DGBVAlgebra.{u}} (a : Fin 0 → V.carrier) :
    finProd a = 1 := rfl

private lemma finProd_succ {V : DGBVAlgebra.{u}} {j : ℕ} (a : Fin (j + 1) → V.carrier) :
    finProd a = a 0 * finProd (Fin.tail a) := rfl

private lemma finProd_one {V : DGBVAlgebra.{u}} (a : Fin 1 → V.carrier) :
    finProd a = a 0 := mul_one (a 0)

private lemma finProd_two {V : DGBVAlgebra.{u}} (a : Fin 2 → V.carrier) :
    finProd a = a 0 * a 1 := by
  rw [finProd_succ, finProd_one]; rfl

private lemma finProd_snoc {V : DGBVAlgebra.{u}} :
    ∀ {j : ℕ} (a : Fin (j + 1) → V.carrier),
      finProd a = finProd (Fin.init a) * a (Fin.last j)
  | 0, a => (mul_one (a 0)).trans (one_mul (a 0)).symm
  | j + 1, a => by
      rw [finProd_succ, finProd_snoc (Fin.tail a), finProd_succ (Fin.init a), mul_assoc]
      rfl

private lemma finProd_mem {V : DGBVAlgebra.{u}} :
    ∀ {j : ℕ} {q : Fin j → ℤ} {a : Fin j → V.carrier},
      (∀ i, a i ∈ V.deg (q i)) → finProd a ∈ V.deg (∑ i, q i)
  | 0, _, _, _ => by rw [finProd_zero, Finset.univ_eq_empty, Finset.sum_empty]; exact V.one_mem
  | j + 1, q, a, ha => by
      rw [finProd_succ, Fin.sum_univ_succ]
      exact V.mul_mem (ha 0) (finProd_mem fun i => ha i.succ)

private lemma finProd_update_add {V : DGBVAlgebra.{u}} :
    ∀ {j : ℕ} (a : Fin j → V.carrier) (i : Fin j) (u v : V.carrier),
      finProd (Function.update a i (u + v)) =
        finProd (Function.update a i u) + finProd (Function.update a i v)
  | j + 1, a, i, u, v => by
      refine Fin.cases ?_ ?_ i
      · simp only [finProd_succ, Function.update_self, Fin.tail_update_zero, add_mul]
      · intro k
        simp only [finProd_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
          Fin.tail_update_succ, finProd_update_add (Fin.tail a) k u v, mul_add]

private lemma finProd_update_smul {V : DGBVAlgebra.{u}} :
    ∀ {j : ℕ} (a : Fin j → V.carrier) (i : Fin j) (c : ℂ) (u : V.carrier),
      finProd (Function.update a i (c • u)) = c • finProd (Function.update a i u)
  | j + 1, a, i, c, u => by
      refine Fin.cases ?_ ?_ i
      · simp only [finProd_succ, Function.update_self, Fin.tail_update_zero,
          Algebra.smul_mul_assoc]
      · intro k
        simp only [finProd_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
          Fin.tail_update_succ, finProd_update_smul (Fin.tail a) k c u, Algebra.mul_smul_comm]


private lemma finProd_swap_adj {V : DGBVAlgebra.{u}} :
    ∀ {m : ℕ} {q : Fin (m + 1) → ℤ} {a : Fin (m + 1) → V.carrier},
      (∀ t, a t ∈ V.deg (q t)) → ∀ i : Fin m,
        finProd (a ∘ Equiv.swap i.castSucc i.succ) =
          sgn (q i.castSucc * q i.succ) • finProd a
  | m + 1, q, a, ha, i => by
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [finProd_succ, finProd_succ, finProd_succ, finProd_succ]
        have htail : Fin.tail (Fin.tail (a ∘ Equiv.swap (0 : Fin (m + 2)) 1)) =
            Fin.tail (Fin.tail a) := by
          funext t
          change a (Equiv.swap (0 : Fin (m + 2)) 1 t.succ.succ) = a t.succ.succ
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        have h0 : (a ∘ Equiv.swap (0 : Fin (m + 2)) 1) 0 = a 1 := by simp
        have h1 : Fin.tail (a ∘ Equiv.swap (0 : Fin (m + 2)) 1) 0 = a 0 := by
          change a (Equiv.swap (0 : Fin (m + 2)) 1 1) = a 0; simp
        have h1' : Fin.tail a 0 = a 1 := rfl
        rw [h0, h1, htail, h1', ← mul_assoc, ← mul_assoc]
        have hmc := V.mul_comm_graded (ha 1) (ha 0)
        rw [zpow_eq_sgn, mul_comm (q 1) (q 0)] at hmc
        rw [hmc, sgn_smul_mul]
      · intro k
        rw [finProd_succ (a ∘ _), finProd_succ a]
        have h0 : (a ∘ Equiv.swap k.succ.castSucc k.succ.succ) 0 = a 0 := by
          change a (Equiv.swap k.succ.castSucc k.succ.succ 0) = a 0
          rw [Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        have htail : Fin.tail (a ∘ Equiv.swap k.succ.castSucc k.succ.succ) =
            Fin.tail a ∘ Equiv.swap k.castSucc k.succ := by
          funext t
          change a (Equiv.swap k.succ.castSucc k.succ.succ t.succ) =
            a (Equiv.swap k.castSucc k.succ t).succ
          by_cases h1 : t = k.castSucc
          · subst h1; rw [← Fin.succ_castSucc, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : t = k.succ
            · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Fin.succ_castSucc]
            · have h1' : t.succ ≠ k.succ.castSucc := by
                intro h; apply h1; ext; simpa [Fin.ext_iff] using h
              have h2' : t.succ ≠ k.succ.succ := fun h => h2 (Fin.succ_injective _ h)
              rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [h0, htail, finProd_swap_adj (q := q ∘ Fin.succ) (a := Fin.tail a) (fun t => ha t.succ) k, mul_sgn_smul]; rfl

/-- Every permutation in `Equiv.Perm (Fin j)` is generated by adjacent swaps. -/
private lemma finProd_perm {V : DGBVAlgebra.{u}} {j : ℕ} :
    ∀ (σ : Equiv.Perm (Fin j)) {q : Fin j → ℤ} {a : Fin j → V.carrier},
      (∀ t, a t ∈ V.deg (q t)) → finProd (a ∘ σ) = koszulSign q σ • finProd a := by
  cases j with
  | zero =>
      intro σ q a _
      have : σ = Equiv.refl (Fin 0) := Subsingleton.elim _ _
      rw [this, koszulSign_refl, one_smul]; rfl
  | succ m =>
      -- Count inversions of `σ` and induct downward using an adjacent inversion.
      suffices hind : ∀ (c : ℕ) (σ : Equiv.Perm (Fin (m + 1))),
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
            p.1 < p.2 ∧ σ p.2 < σ p.1).card = c →
          ∀ {q : Fin (m + 1) → ℤ} {a : Fin (m + 1) → V.carrier},
            (∀ t, a t ∈ V.deg (q t)) → finProd (a ∘ σ) = koszulSign q σ • finProd a by
        intro σ q a ha; exact hind _ σ rfl ha
      intro c
      induction c with
      | zero =>
          intro σ hcard q a _
          have hmono : StrictMono σ := by
            intro u v huv
            by_contra hnot
            have hne : σ u ≠ σ v := fun h => (ne_of_lt huv) (σ.injective h)
            have hlt : σ v < σ u := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
            have hmem : (u, v) ∈ Finset.univ.filter
                (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 ∧ σ p.2 < σ p.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩
            exact absurd (Finset.card_eq_zero.mp hcard ▸ hmem) (Finset.notMem_empty _)
          have hσ : σ = Equiv.refl (Fin (m + 1)) :=
            Equiv.ext (congrFun ((StrictMono.range_inj hmono strictMono_id).mp (by rw [σ.surjective.range_eq, Set.range_id])))
          rw [hσ, koszulSign_refl, one_smul]; rfl
      | succ c ih =>
          intro σ hcard q a ha
          have hex : ∃ i : Fin m, σ i.succ < σ i.castSucc := by
            by_contra hall
            push Not at hall
            have hmono : StrictMono σ := Fin.strictMono_iff_lt_succ.mpr fun i =>
              lt_of_le_of_ne (hall i) fun h =>
                (ne_of_lt i.castSucc_lt_succ) (σ.injective h)
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos c)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact absurd (lt_trans (hmono hp.1) hp.2) (lt_irrefl _)
          obtain ⟨i, hi⟩ := hex
          let τ := Equiv.swap i.castSucc i.succ
          let σ' := σ * τ
          have hcard' : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
              p.1 < p.2 ∧ σ' p.2 < σ' p.1).card = c := by
            let invSet : Equiv.Perm (Fin (m + 1)) → Finset (Fin (m + 1) × Fin (m + 1)) :=
              fun π => Finset.univ.filter fun p => p.1 < p.2 ∧ π p.2 < π p.1
            let emb : Fin (m + 1) × Fin (m + 1) → Fin (m + 1) × Fin (m + 1) :=
              fun p => (τ p.1, τ p.2)
            have hbij : (invSet σ').card = (invSet σ \ {(i.castSucc, i.succ)}).card := by
              refine Finset.card_bij (fun p _ => emb p) ?_ ?_ ?_
              · intro ⟨u, v⟩ hp
                replace hp : u < v ∧ σ (τ v) < σ (τ u) := (Finset.mem_filter.mp hp).2
                have hne : (u, v) ≠ (i.castSucc, i.succ) := by
                  rintro ⟨rfl, rfl⟩
                  have h2 : σ (τ i.succ) < σ (τ i.castSucc) := hp.2
                  simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
                  exact absurd (lt_trans h2 hi) (lt_irrefl _)
                have huv' : τ u < τ v := by
                  by_cases hu : u = i.castSucc
                  · subst hu
                    have hv : v ≠ i.succ := fun h => hne (Prod.ext rfl h)
                    have hv2 : v ≠ i.castSucc := ne_of_gt hp.1
                    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv2 hv]
                    exact Fin.lt_def.mpr (by rw [Fin.val_succ]; have : i.1 < v.1 := hp.1; have : v.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hv; omega)
                  · by_cases hu2 : u = i.succ
                    · subst hu2
                      have hv1 : v ≠ i.castSucc := fun h => by
                        subst h; exact absurd hp.1 (not_lt_of_gt i.castSucc_lt_succ)
                      have hv2 : v ≠ i.succ := ne_of_gt hp.1
                      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
                      exact lt_trans i.castSucc_lt_succ hp.1
                    · rw [Equiv.swap_apply_of_ne_of_ne hu hu2]
                      by_cases hv1 : v = i.castSucc
                      · subst hv1; rw [Equiv.swap_apply_left]
                        exact lt_trans hp.1 i.castSucc_lt_succ
                      · by_cases hv2 : v = i.succ
                        · subst hv2; rw [Equiv.swap_apply_right]
                          exact Fin.lt_def.mpr (by
                            rw [Fin.val_castSucc]; have : u.1 < i.1 + 1 := hp.1; have : u.1 ≠ i.1 := Fin.val_ne_of_ne hu; omega)
                        · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact hp.1
                have hne2 : (τ u, τ v) ≠ (i.castSucc, i.succ) := by
                  intro h; simp only [Prod.mk.injEq] at h
                  have : u = i.succ := by simpa [τ] using congrArg τ h.1
                  have : v = i.castSucc := by simpa [τ] using congrArg τ h.2
                  subst_vars; exact absurd hp.1 (not_lt_of_gt i.castSucc_lt_succ)
                simp only [Finset.mem_sdiff, invSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, emb]
                exact ⟨⟨huv', hp.2⟩, hne2⟩
              · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
                simp only [emb, Prod.mk.injEq] at heq
                exact Prod.ext (τ.injective heq.1) (τ.injective heq.2)
              · intro ⟨u, v⟩ hp
                simp only [Finset.mem_sdiff, invSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton] at hp
                refine ⟨(τ u, τ v), ?_, by simp [emb, τ]⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                swap
                · simpa [σ', τ] using hp.1.2
                by_cases hu : u = i.castSucc
                · subst hu
                  have hv : v ≠ i.succ := fun h => hp.2 (Prod.ext rfl h)
                  have hv2 : v ≠ i.castSucc := ne_of_gt hp.1.1
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv2 hv]
                  exact Fin.lt_def.mpr (by change i.1 + 1 < v.1; have : i.1 < v.1 := hp.1.1; have : v.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hv; omega)
                · by_cases hu2 : u = i.succ
                  · subst hu2
                    have hv1 : v ≠ i.castSucc := fun h => by
                      subst h; exact absurd hp.1.1 (not_lt_of_gt i.castSucc_lt_succ)
                    have hv2 : v ≠ i.succ := ne_of_gt hp.1.1
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
                    exact lt_trans i.castSucc_lt_succ hp.1.1
                  · rw [Equiv.swap_apply_of_ne_of_ne hu hu2]
                    by_cases hv1 : v = i.castSucc
                    · subst hv1; rw [Equiv.swap_apply_left]
                      exact lt_trans hp.1.1 i.castSucc_lt_succ
                    · by_cases hv2 : v = i.succ
                      · subst hv2; rw [Equiv.swap_apply_right]
                        exact Fin.lt_def.mpr (by
                          change u.1 < i.1; have : u.1 < i.1 + 1 := hp.1.1; have : u.1 ≠ i.1 := Fin.val_ne_of_ne hu; omega)
                      · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact hp.1.1
            have hmem : (i.castSucc, i.succ) ∈ invSet σ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.castSucc_lt_succ, hi⟩
            rw [hbij, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem),
              hcard, Finset.card_singleton, Nat.add_sub_cancel]
          have hσ_eq : σ = σ' * τ := by ext t; simp [σ', τ]
          rw [hσ_eq, show a ∘ (σ' * τ) = (a ∘ σ') ∘ τ from rfl,
            finProd_swap_adj (q := q ∘ σ') (a := a ∘ σ') (fun t => ha (σ' t)) i,
            ih σ' hcard' ha, smul_smul, mul_comm _ (koszulSign q σ'), ← koszulSign_swap_adj (q ∘ σ') i,
            ← koszulSign_mul]

/-- Graded Leibniz rule for `V.d` on `finProd`. -/
private lemma d_finProd {V : DGBVAlgebra.{u}} :
    ∀ {j : ℕ} {q : Fin j → ℤ} {a : Fin j → V.carrier},
      (∀ t, a t ∈ V.deg (q t)) →
        V.d (finProd a) =
          ∑ r : Fin j,
            sgn (∑ t ∈ Finset.univ.filter (· < r), q t) •
              finProd (Function.update a r (V.d (a r)))
  | 0, _, a, _ => by
      simp only [finProd_zero, Finset.univ_eq_empty, Finset.sum_empty]
      have h1 := V.d_mul V.one_mem V.one_mem
      simp only [mul_one, one_mul, zpow_zero, Units.val_one, one_smul] at h1
      exact (add_left_cancel (h1.symm.trans (add_zero _).symm))
  | j + 1, q, a, ha => by
      rw [finProd_succ, V.d_mul (ha 0) (finProd_mem (q := q ∘ Fin.succ) (a := Fin.tail a) fun t => ha t.succ), zpow_eq_sgn,
        d_finProd (q := q ∘ Fin.succ) (a := Fin.tail a) (fun t => ha t.succ), Fin.sum_univ_succ]
      have h0 : Finset.univ.filter (· < (0 : Fin (j + 1))) = ∅ := by ext t; simp
      rw [h0, Finset.sum_empty, sgn_zero, one_smul]
      simp only [finProd_succ, Function.update_self, Fin.tail_update_zero]
      congr 1
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_sgn_smul, smul_smul, ← sgn_add,
        Function.update_of_ne (Fin.succ_ne_zero r).symm, Fin.tail_update_succ]
      congr 2
      have hsum : (∑ t ∈ Finset.univ.filter (· < r.succ), q t) =
          q 0 + ∑ t ∈ Finset.univ.filter (· < r), q t.succ := by
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
        simp [Fin.succ_lt_succ_iff]
      exact hsum.symm

/-- Seven-term Batalin-Vilkovisky identity deduced from `V.bvBracket_mul`. -/
private lemma bv_mul_three {V : DGBVAlgebra.{u}} {p q r : ℤ} {x y z : V.carrier}
    (hx : x ∈ V.deg p) (hy : y ∈ V.deg q) (hz : z ∈ V.deg r) :
    V.bv (x * y * z) =
      V.bv (x * y) * z + sgn p • (x * V.bv (y * z)) +
        sgn ((p + 1) * q) • (y * V.bv (x * z)) -
        V.bv x * y * z - sgn p • (x * V.bv y * z) - sgn (p + q) • (x * y * V.bv z) := by
  have hbr := congrArg (fun w => sgn p • w) (V.bvBracket_mul hx hy hz)
  simp only [bvBracket, zpow_eq_sgn, smul_add, smul_smul, sgn_self, one_smul,
    sgn_smul_mul, sub_mul, mul_assoc, mul_sub, mul_sgn_smul, smul_sub] at hbr
  have hy_bvx : y * (V.bv x * z) = sgn ((p - 1) * q) • (V.bv x * (y * z)) := by
    rw [← mul_assoc, V.mul_comm_graded hy (V.bv_mem hx), zpow_eq_sgn, sgn_smul_mul,
      mul_assoc, mul_comm q (p - 1)]
  have hy_x : y * (x * V.bv z) = sgn (p * q) • (x * (y * V.bv z)) := by
    rw [← mul_assoc, V.mul_comm_graded hy hx, zpow_eq_sgn, sgn_smul_mul,
      mul_assoc, mul_comm q p]
  rw [hy_bvx, hy_x] at hbr
  simp only [smul_smul, ← sgn_add] at hbr
  have hs1 : sgn (p + (p * q - 1 * q + p)) = sgn ((p + 1) * q) :=
    sgn_congr (by
      have : p + (p * q - 1 * q + p) - (p + 1) * q = 2 * (p - q) := by ring
      omega)
  have hs2 : sgn (p + (p * q - 1 * q + p) + (p - 1) * q) = 1 :=
    sgn_even (by
      have : p + (p * q - 1 * q + p) + (p - 1) * q = 2 * (p + (p - 1) * q) := by ring
      omega)
  have hs3 : sgn (p + (p * q - 1 * q) + p * q) = sgn (p + q) :=
    sgn_congr (by
      have : p + (p * q - 1 * q) + p * q - (p + q) = 2 * (p * q - q) := by ring
      omega)
  rw [hs1, hs2, hs3, one_smul] at hbr
  -- `hbr : bv(x(yz)) - (bv x)(yz) - sgn p • x(bv(yz)) = ...`
  have hgoal : V.bv (x * (y * z)) =
      V.bv (x * y) * z + sgn p • (x * V.bv (y * z)) +
        sgn ((p + 1) * q) • (y * V.bv (x * z)) -
        V.bv x * (y * z) - sgn p • (x * (V.bv y * z)) - sgn (p + q) • (x * (y * V.bv z)) := by
    have := eq_add_of_sub_eq (eq_add_of_sub_eq hbr)
    rw [this]; abel
  simpa only [mul_assoc] using hgoal

private def sgn1 {m : ℕ} (q : Fin m → ℤ) (r : Fin m) : ℤ :=
  sgn (q r * ∑ i ∈ Finset.univ.filter (· < r), q i)

private def sgn2 {m : ℕ} (q : Fin m → ℤ) (r s : Fin m) : ℤ :=
  sgn (q r * (∑ i ∈ Finset.univ.filter (· < r), q i) +
    q s * (∑ i ∈ Finset.univ.filter (fun i => i < s ∧ i ≠ r), q i))

private lemma list_map_prod_mem {V : DGBVAlgebra.{u}} {m : ℕ} {q : Fin m → ℤ}
    {y : Fin m → V.carrier} (hy : ∀ i, y i ∈ V.deg (q i)) :
    ∀ l : List (Fin m), (l.map y).prod ∈ V.deg ((l.map q).sum)
  | [] => by simpa using V.one_mem
  | i :: l => by
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact V.mul_mem (hy i) (list_map_prod_mem hy l)

private lemma finProd_eq_finRange {V : DGBVAlgebra.{u}} :
    ∀ {m : ℕ} (y : Fin m → V.carrier), finProd y = ((List.finRange m).map y).prod
  | 0, _ => rfl
  | m + 1, y => by
      rw [finProd_succ, List.finRange_succ, List.map_cons, List.prod_cons,
        finProd_eq_finRange (Fin.tail y), List.map_map]; rfl

private def listOmit2 {m : ℕ} (r s : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun i => if i = r then false else if i = s then false else true

private def prodSkip2 {V : DGBVAlgebra.{u}} {m : ℕ} (y : Fin m → V.carrier) (r s : Fin m) :
    V.carrier :=
  ((listOmit2 r s).map y).prod

private def prodSkip1 {V : DGBVAlgebra.{u}} {m : ℕ} (y : Fin m → V.carrier) (r : Fin m) :
    V.carrier :=
  (((List.finRange m).filter fun i => if i = r then false else true).map y).prod

private lemma fin_list_eq {m : ℕ} :
    ∀ {l₁ l₂ : List (Fin m)}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x : Fin m, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, hm => False.elim (List.not_mem_nil ((hm a).mp List.mem_cons_self))
  | [], b :: _, _, _, hm => False.elim (List.not_mem_nil ((hm b).mpr List.mem_cons_self))
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
      obtain ⟨ha, h₁'⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, h₂'⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with rfl | hmem
        · rfl
        · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with rfl | hmem'
          · rfl
          · exact absurd (lt_trans (hb a hmem) (ha b hmem')) (lt_irrefl _)
      subst hab
      refine congrArg (a :: ·) (fin_list_eq h₁' h₂' fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx))).resolve_left
          (ne_of_gt (ha x hx))
      · exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx))).resolve_left
          (ne_of_gt (hb x hx))

private lemma filter_finRange_eq {m : ℕ} {p : Fin m → Bool} {l : List (Fin m)}
    (hl : l.Pairwise (· < ·)) (hm : ∀ x : Fin m, p x = true ↔ x ∈ l) :
    (List.finRange m).filter p = l :=
  fin_list_eq ((List.pairwise_lt_finRange m).filter p) hl fun x => by
    simp only [List.mem_filter, List.mem_finRange, true_and, hm]


private lemma prodSkip1_mem {V : DGBVAlgebra.{u}} {m : ℕ} {q : Fin m → ℤ}
    {y : Fin m → V.carrier} (hy : ∀ i, y i ∈ V.deg (q i)) (r : Fin m) :
    prodSkip1 y r ∈ V.deg (∑ i ∈ Finset.univ.filter (· ≠ r), q i) := by
  have hmem := list_map_prod_mem hy
    ((List.finRange m).filter fun i => if i = r then false else true)
  have hsum : (((List.finRange m).filter fun i => if i = r then false else true).map q).sum =
      ∑ i ∈ Finset.univ.filter (· ≠ r), q i := by
    have hnd : ((List.finRange m).filter fun i => if i = r then false else true).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.sum_toFinset q hnd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    by_cases h : i = r <;> simp [h]
  rwa [hsum] at hmem

private lemma prodSkip2_mem {V : DGBVAlgebra.{u}} {m : ℕ} {q : Fin m → ℤ}
    {y : Fin m → V.carrier} (hy : ∀ i, y i ∈ V.deg (q i)) (r s : Fin m) :
    prodSkip2 y r s ∈ V.deg (∑ i ∈ Finset.univ.filter (fun i => i ≠ r ∧ i ≠ s), q i) := by
  have hmem := list_map_prod_mem hy (listOmit2 r s)
  have hsum : ((listOmit2 r s).map q).sum =
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ r ∧ i ≠ s), q i := by
    have hnd : (listOmit2 r s).Nodup := (List.nodup_finRange m).filter _
    rw [← List.sum_toFinset q hnd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [listOmit2, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    by_cases h1 : i = r <;> by_cases h2 : i = s <;> simp [h1, h2]
  rwa [hsum] at hmem

/-- General `m`-fold Batalin-Vilkovisky expansion for `m ≥ 2` homogeneous elements. -/
private lemma bv_finProd_general {V : DGBVAlgebra.{u}} :
    ∀ (k : ℕ) {q : Fin (k + 2) → ℤ} {y : Fin (k + 2) → V.carrier},
      (∀ i, y i ∈ V.deg (q i)) →
        V.bv (finProd y) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
            sgn2 q p.1 p.2 • (V.bv (y p.1 * y p.2) * prodSkip2 y p.1 p.2)) -
          (k : ℤ) • ∑ r : Fin (k + 2), sgn1 q r • (V.bv (y r) * prodSkip1 y r)
  | 0, q, y, _ => by
      have hp : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
      have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
      have h1 : Finset.univ.filter (fun i : Fin 2 => i < 1 ∧ i ≠ 0) = ∅ := by
        ext i; fin_cases i <;> simp
      have hlo : listOmit2 (0 : Fin 2) 1 = [] := rfl
      rw [finProd_two, hp, Finset.sum_singleton, Nat.cast_zero, zero_smul, sub_zero]
      simp only [sgn2, h0, h1, Finset.sum_empty, mul_zero, add_zero, sgn_zero, one_smul,
        prodSkip2, hlo, List.map_nil, List.prod_nil, mul_one]
  | k + 1, q, y, hy => by
      -- Compress the last two entries `a = k + 1` and `b = k + 2` into `y a * y b`.
      let a : Fin (k + 3) := ⟨k + 1, by omega⟩
      let b : Fin (k + 3) := ⟨k + 2, by omega⟩
      let emb : Fin (k + 2) → Fin (k + 3) := Fin.castSucc
      let q' : Fin (k + 2) → ℤ := fun i =>
        if i = Fin.last (k + 1) then q a + q b else q (emb i)
      let y' : Fin (k + 2) → V.carrier := fun i =>
        if i = Fin.last (k + 1) then y a * y b else y (emb i)
      have hy' : ∀ i, y' i ∈ V.deg (q' i) := fun i => by
        dsimp only [y', q']
        split_ifs
        · exact V.mul_mem (hy a) (hy b)
        · exact hy (emb i)
      have hprod_eq : finProd y = finProd y' := by
        rw [finProd_snoc y, finProd_snoc (Fin.init y), finProd_snoc y', mul_assoc]
        have hinit : Fin.init (Fin.init y) = Fin.init y' := by
          funext i
          dsimp only [Fin.init, y', emb, Fin.castSucc, Fin.castAdd, Fin.castLE]
          rw [if_neg (by simp [Fin.ext_iff]; omega)]
        have ha_eq : (Fin.init y) (Fin.last (k + 1)) = y a := rfl
        have hb_eq : y (Fin.last (k + 2)) = y b := rfl
        have hy'_last : y' (Fin.last (k + 1)) = y a * y b := if_pos rfl
        rw [hinit, ha_eq, hb_eq, hy'_last]
      rw [hprod_eq, bv_finProd_general k hy']
      -- Helper: identify `prodSkip1 y'`, `prodSkip2 y'`, `sgn1 q'`, `sgn2 q'`.
      let last' : Fin (k + 2) := Fin.last (k + 1)
      have hskip1_lt : ∀ i : Fin (k + 1),
          prodSkip1 y' i.castSucc = prodSkip2 y i.castSucc.castSucc b * y b ∧
          prodSkip1 y' i.castSucc = prodSkip1 y i.castSucc.castSucc := by
        intro i
        let L0 := (List.finRange (k + 1)).filter fun t => if t = i then false else true
        have hL0p : L0.Pairwise (· < ·) := (List.pairwise_lt_finRange (k + 1)).filter _
        have hl1 : (List.finRange (k + 2)).filter
            (fun t => if t = i.castSucc then false else true) =
            L0.map Fin.castSucc ++ [last'] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨List.pairwise_map.mpr (hL0p.imp Fin.castSucc_lt_castSucc_iff.mpr),
             List.pairwise_singleton _ _,
             fun u hu v hv => by
               obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
               rw [List.mem_singleton.mp hv]; exact Fin.castSucc_lt_last t⟩) fun x => ?_
          refine Fin.lastCases ?_ (fun t => ?_) x
          · simp [last', ne_of_gt (Fin.castSucc_lt_last i)]
          · simp [L0, last', Fin.castSucc_inj, ne_of_lt (Fin.castSucc_lt_last t)]
        have hpair_cc : (L0.map (Fin.castSucc ∘ Fin.castSucc : Fin (k + 1) → Fin (k + 3))).Pairwise
            (· < ·) :=
          List.pairwise_map.mpr (hL0p.imp fun h =>
            Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h))
        have hl2 : (List.finRange (k + 3)).filter
            (fun t => if t = i.castSucc.castSucc then false else true) =
            L0.map (Fin.castSucc ∘ Fin.castSucc) ++ [a, b] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨hpair_cc, List.pairwise_pair.mpr (Fin.lt_def.mpr (by dsimp [a, b]; omega)), fun u hu v hv => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact Fin.lt_def.mpr (by dsimp [a]; omega)
              · rw [List.mem_singleton.mp hv']; exact Fin.lt_def.mpr (by dsimp [b]; omega)⟩)
            fun x => ?_
          by_cases hxa : x = a
          · rw [hxa]; have h1 : a ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            simp [h1]
          · by_cases hxb : x = b
            · rw [hxb]; have h1 : b ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              simp [h1]
            · have hxk : x.1 < k + 1 := by
                have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
                have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
                omega
              let t : Fin (k + 1) := ⟨x.1, hxk⟩
              have hxt : x = t.castSucc.castSucc := rfl
              have h1 : x ≠ i.castSucc.castSucc ↔ t ≠ i := by
                rw [hxt]; exact not_congr (Fin.castSucc_inj.trans Fin.castSucc_inj)
              have h2 : x ∈ L0.map (Fin.castSucc ∘ Fin.castSucc) ↔ t ≠ i := by
                rw [hxt]; simp [L0, Fin.castSucc_inj]
              simp [hxa, hxb, h1, h2]
        have hl3 : listOmit2 i.castSucc.castSucc b =
            L0.map (Fin.castSucc ∘ Fin.castSucc) ++ [a] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨hpair_cc, List.pairwise_singleton _ _, fun u hu v hv => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
              rw [List.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [a]; omega)⟩)
            fun x => ?_
          by_cases hxa : x = a
          · rw [hxa]
            have h1 : a ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            have h2 : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
            simp [h1, h2]
          · by_cases hxb : x = b
            · rw [hxb]
              have hnb : b ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              have hba : b ≠ a := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
              have hnot : b ∉ L0.map (Fin.castSucc ∘ Fin.castSucc) := by
                intro hm; obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; have := Fin.val_eq_of_eq ht; dsimp [b] at this; omega
              simp [hnb, hba, hnot]
            · have hxk : x.1 < k + 1 := by
                have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
                have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
                omega
              let t : Fin (k + 1) := ⟨x.1, hxk⟩
              have hxt : x = t.castSucc.castSucc := rfl
              have h1 : x ≠ i.castSucc.castSucc ↔ t ≠ i := by
                rw [hxt]; exact not_congr (Fin.castSucc_inj.trans Fin.castSucc_inj)
              have h2 : x ∈ L0.map (Fin.castSucc ∘ Fin.castSucc) ↔ t ≠ i := by
                rw [hxt]; simp [L0, Fin.castSucc_inj]
              simp [hxa, hxb, h1, h2]
        have hmap_eq : (L0.map Fin.castSucc).map y' =
            (L0.map (Fin.castSucc ∘ Fin.castSucc)).map y := by
          rw [List.map_map, List.map_map]; refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_apply, y', if_neg (ne_of_lt (Fin.castSucc_lt_last t)), emb]
        have heq1 : prodSkip1 y' i.castSucc =
            ((L0.map (Fin.castSucc ∘ Fin.castSucc)).map y).prod * (y a * y b) := by
          simp only [prodSkip1, hl1, List.map_append, List.prod_append, hmap_eq,
            List.map_singleton, List.prod_singleton]
          rw [show y' last' = y a * y b from if_pos rfl]
        refine ⟨?_, ?_⟩
        · simp only [heq1, prodSkip2, hl3, List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton, mul_assoc]
        · rw [heq1, prodSkip1, hl2, List.map_append, List.prod_append]; simp
      have hl_ab : listOmit2 a b =
          (List.finRange (k + 1)).map (Fin.castSucc ∘ Fin.castSucc) := by
        refine filter_finRange_eq (List.pairwise_map.mpr
          ((List.pairwise_lt_finRange (k + 1)).imp fun h =>
            Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h))) fun x => ?_
        by_cases hxa : x = a
        · rw [hxa]
          have : a ∉ (List.finRange (k + 1)).map (Fin.castSucc ∘ Fin.castSucc) := by
            intro hm; obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; have := Fin.val_eq_of_eq ht; dsimp [a] at this; omega
          simp [this]
        · by_cases hxb : x = b
          · rw [hxb]
            have hba : b ≠ a := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
            have : b ∉ (List.finRange (k + 1)).map (Fin.castSucc ∘ Fin.castSucc) := by
              intro hm; obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; have := Fin.val_eq_of_eq ht; dsimp [b] at this; omega
            simp [hba, this]
          · have hxk : x.1 < k + 1 := by
              have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
              have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
              omega
            let t : Fin (k + 1) := ⟨x.1, hxk⟩
            exact ⟨fun _ => List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩,
              fun _ => by simp [hxa, hxb]⟩
      have hl_last' : (List.finRange (k + 2)).filter
          (fun t => if t = last' then false else true) =
          (List.finRange (k + 1)).map Fin.castSucc := by
        refine filter_finRange_eq (List.pairwise_map.mpr
          ((List.pairwise_lt_finRange (k + 1)).imp Fin.castSucc_lt_castSucc_iff.mpr)) fun x => ?_
        refine Fin.lastCases ?_ (fun t => ?_) x
        · simp [last', ne_of_lt (Fin.castSucc_lt_last _)]
        · simp [last', ne_of_lt (Fin.castSucc_lt_last t)]
      have hskip1_last : prodSkip1 y' last' = prodSkip2 y a b := by
        simp only [prodSkip1, prodSkip2, hl_last', hl_ab, List.map_map]
        congr 1; refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, y', if_neg (ne_of_lt (Fin.castSucc_lt_last t)), emb]
      have hskip2_lt : ∀ i j : Fin (k + 1),
          prodSkip2 y' i.castSucc j.castSucc =
            prodSkip2 y i.castSucc.castSucc j.castSucc.castSucc := by
        intro i j
        have hLij : (listOmit2 i j).Pairwise (· < ·) :=
          (List.pairwise_lt_finRange (k + 1)).filter _
        have hl1 : listOmit2 i.castSucc j.castSucc =
            (listOmit2 i j).map Fin.castSucc ++ [last'] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨List.pairwise_map.mpr (hLij.imp Fin.castSucc_lt_castSucc_iff.mpr),
             List.pairwise_singleton _ _,
             fun u hu v hv => by
               obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
               rw [List.mem_singleton.mp hv]; exact Fin.castSucc_lt_last t⟩) fun x => ?_
          refine Fin.lastCases ?_ (fun t => ?_) x
          · simp [last', ne_of_gt (Fin.castSucc_lt_last i), ne_of_gt (Fin.castSucc_lt_last j)]
          · simp [listOmit2, last', Fin.castSucc_inj, ne_of_lt (Fin.castSucc_lt_last t)]
        have hl2 : listOmit2 i.castSucc.castSucc j.castSucc.castSucc =
            (listOmit2 i j).map (Fin.castSucc ∘ Fin.castSucc) ++ [a, b] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨List.pairwise_map.mpr (hLij.imp fun h =>
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h)),
             List.pairwise_pair.mpr (Fin.lt_def.mpr (by dsimp [a, b]; omega)),
             fun u hu v hv => by
               obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
               rcases List.mem_cons.mp hv with rfl | hv'
               · exact Fin.lt_def.mpr (by dsimp [a]; omega)
               · rw [List.mem_singleton.mp hv']; exact Fin.lt_def.mpr (by dsimp [b]; omega)⟩)
            fun x => ?_
          by_cases hxa : x = a
          · rw [hxa]
            have h1 : a ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            have h2 : a ≠ j.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            simp [h1, h2]
          · by_cases hxb : x = b
            · rw [hxb]
              have h1 : b ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              have h2 : b ≠ j.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              simp [h1, h2]
            · have hxk : x.1 < k + 1 := by
                have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
                have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
                omega
              let t : Fin (k + 1) := ⟨x.1, hxk⟩
              have hxt : x = t.castSucc.castSucc := rfl
              have h1 : x = i.castSucc.castSucc ↔ t = i := by
                rw [hxt]; exact Fin.castSucc_inj.trans Fin.castSucc_inj
              have h2 : x = j.castSucc.castSucc ↔ t = j := by
                rw [hxt]; exact Fin.castSucc_inj.trans Fin.castSucc_inj
              have h3 : x ∈ (listOmit2 i j).map (Fin.castSucc ∘ Fin.castSucc) ↔ t ∈ listOmit2 i j := by
                rw [hxt]; simp [Fin.castSucc_inj]
              rw [List.mem_append, h3]
              have hnot_ab : x ∉ [a, b] := by simp [hxa, hxb]
              simp only [hnot_ab, or_false]
              simp [listOmit2, h1, h2]
        simp only [prodSkip2, hl1, hl2, List.map_append, List.prod_append, List.map_map,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        congr 1
        · congr 1; refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp_apply, y', if_neg (ne_of_lt (Fin.castSucc_lt_last t)), emb]
        · simp [y', last']
      have hskip2_last : ∀ i : Fin (k + 1),
          prodSkip2 y' i.castSucc last' =
            (((List.finRange (k + 1)).filter (fun t => if t = i then false else true)).map
              (fun t => y t.castSucc.castSucc)).prod := by
        intro i
        let L0 := (List.finRange (k + 1)).filter fun t => if t = i then false else true
        have hL0p : L0.Pairwise (· < ·) := (List.pairwise_lt_finRange (k + 1)).filter _
        have hl1 : listOmit2 i.castSucc last' = L0.map Fin.castSucc := by
          refine filter_finRange_eq
            (List.pairwise_map.mpr (hL0p.imp Fin.castSucc_lt_castSucc_iff.mpr)) fun x => ?_
          refine Fin.lastCases ?_ (fun t => ?_) x
          · simp [last', ne_of_gt (Fin.castSucc_lt_last i), ne_of_lt (Fin.castSucc_lt_last _)]
          · simp [L0, last', Fin.castSucc_inj, ne_of_lt (Fin.castSucc_lt_last t)]
        simp only [prodSkip2, hl1, List.map_map]
        congr 1; refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, y', if_neg (ne_of_lt (Fin.castSucc_lt_last t)), emb]
      -- Identify `prodSkip2 y i.. a`, `prodSkip2 y i.. b`, `prodSkip1 y a`, `prodSkip1 y b`.
      let Pi : Fin (k + 1) → V.carrier := fun i => prodSkip2 y' i.castSucc last'
      let Qi : Fin (k + 1) → ℤ := fun i => ∑ t ∈ Finset.univ.filter (· ≠ i), q t.castSucc.castSucc
      have hPi_mem : ∀ i, Pi i ∈ V.deg (Qi i) := fun i => by
        dsimp only [Pi]; rw [hskip2_last]
        let y0 : Fin (k + 1) → V.carrier := fun t => y t.castSucc.castSucc
        let q0 : Fin (k + 1) → ℤ := fun t => q t.castSucc.castSucc
        exact prodSkip1_mem (q := q0) (y := y0) (fun t => hy t.castSucc.castSucc) i
      have hskip2_ia : ∀ i : Fin (k + 1), prodSkip2 y i.castSucc.castSucc a = Pi i * y b := by
        intro i
        let L0 := (List.finRange (k + 1)).filter fun t => if t = i then false else true
        have hL0p : L0.Pairwise (· < ·) := (List.pairwise_lt_finRange (k + 1)).filter _
        have hl : listOmit2 i.castSucc.castSucc a =
            L0.map (Fin.castSucc ∘ Fin.castSucc) ++ [b] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨List.pairwise_map.mpr (hL0p.imp fun h =>
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h)),
             List.pairwise_singleton _ _,
             fun u hu v hv => by
               obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
               rw [List.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [b]; omega)⟩)
            fun x => ?_
          by_cases hxa : x = a
          · rw [hxa]
            have h1 : a ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            have h2 : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
            have hnot : a ∉ L0.map (Fin.castSucc ∘ Fin.castSucc) := by
              intro hm; obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; have := Fin.val_eq_of_eq ht; dsimp [a] at this; omega
            simp [h1, h2, hnot]
          · by_cases hxb : x = b
            · rw [hxb]
              have h1 : b ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              have hba : b ≠ a := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
              simp [h1, hba]
            · have hxk : x.1 < k + 1 := by
                have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
                have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
                omega
              let t : Fin (k + 1) := ⟨x.1, hxk⟩
              have hxt : x = t.castSucc.castSucc := rfl
              have h1 : x ≠ i.castSucc.castSucc ↔ t ≠ i := by
                rw [hxt]; exact not_congr (Fin.castSucc_inj.trans Fin.castSucc_inj)
              have h2 : x ∈ L0.map (Fin.castSucc ∘ Fin.castSucc) ↔ t ≠ i := by
                rw [hxt]; simp [L0, Fin.castSucc_inj]
              simp [hxa, hxb, h1, h2]
        rw [prodSkip2, hl, List.map_append, List.prod_append, List.map_map,
          List.map_singleton, List.prod_singleton]
        dsimp only [Pi]; rw [hskip2_last]; rfl
      have hskip2_ib : ∀ i : Fin (k + 1), prodSkip2 y i.castSucc.castSucc b = Pi i * y a := by
        intro i
        let L0 := (List.finRange (k + 1)).filter fun t => if t = i then false else true
        have hL0p : L0.Pairwise (· < ·) := (List.pairwise_lt_finRange (k + 1)).filter _
        have hl : listOmit2 i.castSucc.castSucc b =
            L0.map (Fin.castSucc ∘ Fin.castSucc) ++ [a] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨List.pairwise_map.mpr (hL0p.imp fun h =>
              Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h)),
             List.pairwise_singleton _ _,
             fun u hu v hv => by
               obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
               rw [List.mem_singleton.mp hv]; exact Fin.lt_def.mpr (by dsimp [a]; omega)⟩)
            fun x => ?_
          by_cases hxa : x = a
          · rw [hxa]
            have h1 : a ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [a]; omega)
            have h2 : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
            simp [h1, h2]
          · by_cases hxb : x = b
            · rw [hxb]
              have h1 : b ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by dsimp [b]; omega)
              have hba : b ≠ a := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
              have hnot : b ∉ L0.map (Fin.castSucc ∘ Fin.castSucc) := by
                intro hm; obtain ⟨t, _, ht⟩ := List.mem_map.mp hm; have := Fin.val_eq_of_eq ht; dsimp [b] at this; omega
              simp [h1, hba, hnot]
            · have hxk : x.1 < k + 1 := by
                have : x.1 ≠ k + 1 := fun h => hxa (Fin.ext h)
                have : x.1 ≠ k + 2 := fun h => hxb (Fin.ext h)
                omega
              let t : Fin (k + 1) := ⟨x.1, hxk⟩
              have hxt : x = t.castSucc.castSucc := rfl
              have h1 : x ≠ i.castSucc.castSucc ↔ t ≠ i := by
                rw [hxt]; exact not_congr (Fin.castSucc_inj.trans Fin.castSucc_inj)
              have h2 : x ∈ L0.map (Fin.castSucc ∘ Fin.castSucc) ↔ t ≠ i := by
                rw [hxt]; simp [L0, Fin.castSucc_inj]
              simp [hxa, hxb, h1, h2]
        rw [prodSkip2, hl, List.map_append, List.prod_append, List.map_map,
          List.map_singleton, List.prod_singleton]
        dsimp only [Pi]; rw [hskip2_last]; rfl
      have hPab_pair : (listOmit2 a b).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange (k + 3)).filter _
      have hskip1_a : prodSkip1 y a = prodSkip2 y a b * y b := by
        have hl1 : (List.finRange (k + 3)).filter (fun t => if t = a then false else true) =
            listOmit2 a b ++ [b] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨hPab_pair, List.pairwise_singleton _ _, fun u hu v hv => by
              rw [List.mem_singleton.mp hv]; rw [hl_ab] at hu
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
              exact Fin.lt_def.mpr (by dsimp [b]; omega)⟩) fun x => ?_
          have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
          by_cases hxa : x = a
          · rw [hxa]; simp [listOmit2, hab]
          · by_cases hxb : x = b
            · rw [hxb]; simp [hab.symm]
            · simp [listOmit2, hxa, hxb]
        rw [prodSkip1, hl1, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, prodSkip2]
      have hskip1_b : prodSkip1 y b = prodSkip2 y a b * y a := by
        have hl1 : (List.finRange (k + 3)).filter (fun t => if t = b then false else true) =
            listOmit2 a b ++ [a] := by
          refine filter_finRange_eq (List.pairwise_append.mpr
            ⟨hPab_pair, List.pairwise_singleton _ _, fun u hu v hv => by
              rw [List.mem_singleton.mp hv]; rw [hl_ab] at hu
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
              exact Fin.lt_def.mpr (by dsimp [a]; omega)⟩) fun x => ?_
          have hba : b ≠ a := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
          by_cases hxb : x = b
          · rw [hxb]; simp [listOmit2, hba]
          · by_cases hxa : x = a
            · rw [hxa]; simp [hba.symm]
            · simp [listOmit2, hxa, hxb]
        rw [prodSkip1, hl1, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, prodSkip2]
      -- Total degree of the first `k + 1` elements:
      let Q : ℤ := ∑ t : Fin (k + 1), q t.castSucc.castSucc
      have hQi_add : ∀ i : Fin (k + 1), q i.castSucc.castSucc + Qi i = Q := fun i => by
        dsimp only [Qi, Q]
        rw [Finset.filter_ne']
        exact Finset.add_sum_erase Finset.univ (fun t : Fin (k + 1) => q t.castSucc.castSucc)
          (Finset.mem_univ i)
      have hPab_mem : prodSkip2 y a b ∈ V.deg Q := by
        have hmem := prodSkip2_mem hy a b
        have hsum : (∑ t ∈ Finset.univ.filter (fun t : Fin (k + 3) => t ≠ a ∧ t ≠ b), q t) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]; simp only [ne_eq, not_true_eq_false, false_and, and_false, if_false,
            add_zero]; dsimp only [Q]
          refine Finset.sum_congr rfl fun t _ => if_pos ⟨by simp [a, Fin.ext_iff]; omega,
            by simp [b, Fin.ext_iff]; omega⟩
        rwa [hsum] at hmem
      -- Expand each `i < last'` term using `bv_mul_three (y i) (y a) (y b)`.
      have hexpand_i : ∀ i : Fin (k + 1),
          sgn2 q' i.castSucc last' • (V.bv (y' i.castSucc * y' last') * prodSkip2 y' i.castSucc last') =
            sgn2 q i.castSucc.castSucc a • (V.bv (y i.castSucc.castSucc * y a) * prodSkip2 y i.castSucc.castSucc a) +
            sgn2 q a b • (V.bv (y a * y b) * prodSkip2 y a b) +
            sgn2 q i.castSucc.castSucc b • (V.bv (y i.castSucc.castSucc * y b) * prodSkip2 y i.castSucc.castSucc b) -
            sgn1 q i.castSucc.castSucc • (V.bv (y i.castSucc.castSucc) * prodSkip1 y i.castSucc.castSucc) -
            sgn1 q a • (V.bv (y a) * prodSkip1 y a) -
            sgn1 q b • (V.bv (y b) * prodSkip1 y b) := by
        intro i
        let xi := y i.castSucc.castSucc
        let qi := q i.castSucc.castSucc
        have hyi' : y' i.castSucc = xi := if_neg (ne_of_lt (Fin.castSucc_lt_last i))
        have hyl' : y' last' = y a * y b := if_pos rfl
        have hqi' : q' i.castSucc = qi := if_neg (ne_of_lt (Fin.castSucc_lt_last i))
        have hql' : q' last' = q a + q b := if_pos rfl
        let Si : ℤ := ∑ t ∈ Finset.univ.filter (· < i), q t.castSucc.castSucc
        have hsum_lt_i' : (∑ t ∈ Finset.univ.filter (· < i.castSucc), q' t) = Si := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc,
            if_neg (not_lt_of_gt (Fin.castSucc_lt_last i)), add_zero]
          dsimp only [Si]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Fin.castSucc_lt_castSucc_iff, q', if_neg (ne_of_lt (Fin.castSucc_lt_last t)), emb]
        have hsum_lt_i : (∑ t ∈ Finset.univ.filter (· < i.castSucc.castSucc), q t) = Si := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [if_neg (show ¬ Fin.last (k + 2) < i.castSucc.castSucc by
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc]; omega),
            if_neg (show ¬ (Fin.last (k + 1)).castSucc < i.castSucc.castSucc by
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc]; omega),
            add_zero]
          dsimp only [Si]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun t _ => by simp only [Fin.castSucc_lt_castSucc_iff]
        have hsum_last' : (∑ t ∈ Finset.univ.filter (fun t => t < last' ∧ t ≠ i.castSucc), q' t) =
            Qi i := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, if_neg (by simp [last']), add_zero]
          dsimp only [Qi]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hlt_t : t.castSucc < last' := Fin.castSucc_lt_last t
          have hne_t : t.castSucc ≠ last' := ne_of_lt hlt_t
          by_cases hti : t = i
          · subst hti; simp only [ne_eq, not_true_eq_false, and_false, if_false]
          · have hti' : t.castSucc ≠ i.castSucc := fun h => hti (Fin.castSucc_inj.mp h)
            rw [if_pos ⟨hlt_t, hti'⟩, if_pos hti]; exact if_neg hne_t
        have hsum_a_i : (∑ t ∈ Finset.univ.filter
            (fun t => t < a ∧ t ≠ i.castSucc.castSucc), q t) = Qi i := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]
          simp only [lt_irrefl, false_and, if_false, add_zero,
            if_neg (show ¬ (b < a ∧ b ≠ i.castSucc.castSucc) from fun h => by have : b.1 < a.1 := h.1; dsimp [a, b] at this; omega)]
          dsimp only [Qi]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hta : t.castSucc.castSucc < a := by simp [a, Fin.lt_def]; omega
          simp [hta, Fin.castSucc_inj]
        have hsum_b_i : (∑ t ∈ Finset.univ.filter
            (fun t => t < b ∧ t ≠ i.castSucc.castSucc), q t) = Qi i + q a := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]
          have hab : a < b := Fin.lt_def.mpr (by change k + 1 < k + 2; omega)
          have hna : a ≠ i.castSucc.castSucc := by simp [a, Fin.ext_iff]; omega
          simp only [lt_irrefl, false_and, if_false, add_zero, if_pos (And.intro hab hna)]
          congr 1; dsimp only [Qi]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have htb : t.castSucc.castSucc < b := by simp [b, Fin.lt_def]; omega
          simp [htb, Fin.castSucc_inj]
        have hsum_a : (∑ t ∈ Finset.univ.filter (· < a), q t) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]
          simp only [lt_irrefl, if_false, add_zero,
            if_neg (show ¬ b < a from fun h => by have : b.1 < a.1 := h; dsimp [a, b] at this; omega)]
          refine Finset.sum_congr rfl fun t _ => if_pos (Fin.lt_def.mpr (by change t.1 < k + 1; exact t.2))
        have hsum_b : (∑ t ∈ Finset.univ.filter (· < b), q t) = Q + q a := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]
          simp only [lt_irrefl, if_false, add_zero,
            if_pos (show a < b from Fin.lt_def.mpr (by change k + 1 < k + 2; omega))]
          congr 1
          refine Finset.sum_congr rfl fun t _ => if_pos (by simp [b, Fin.lt_def]; omega)
        have hsum_b_a : (∑ t ∈ Finset.univ.filter (fun t => t < b ∧ t ≠ a), q t) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]; simp only [lt_irrefl, ne_eq, not_true_eq_false, and_false, false_and,
            if_false, add_zero]
          refine Finset.sum_congr rfl fun t _ => if_pos ⟨Fin.lt_def.mpr (by change t.1 < k + 2; omega),
            Fin.ne_of_val_ne (by change t.1 ≠ k + 1; omega)⟩
        -- Identity `xi * Pi i = sgn (qi * Si) • prodSkip2 y a b`.
        have hxi_Pi : xi * Pi i = sgn (qi * Si) • prodSkip2 y a b := by
          -- Both come from `y0 : Fin (k + 1) → V`: moving index `i` to the front.
          let y0 : Fin (k + 1) → V.carrier := fun t => y t.castSucc.castSucc
          let q0 : Fin (k + 1) → ℤ := fun t => q t.castSucc.castSucc
          have hPab : prodSkip2 y a b = finProd y0 := by
            rw [prodSkip2, hl_ab, finProd_eq_finRange, List.map_map]; rfl
          -- Induction on `k + 1` to move `i` to the front:
          have hmove : ∀ {n : ℕ} {qn : Fin n → ℤ} {yn : Fin n → V.carrier},
              (∀ t, yn t ∈ V.deg (qn t)) → ∀ r : Fin n,
                yn r * prodSkip1 yn r =
                  sgn (qn r * ∑ t ∈ Finset.univ.filter (· < r), qn t) • finProd yn := by
            intro n; induction n with
            | zero => intro _ _ _ r; exact Fin.elim0 r
            | succ n ihn =>
                intro qn yn hyn r
                refine Fin.cases ?_ ?_ r
                · have h0 : Finset.univ.filter (· < (0 : Fin (n + 1))) = ∅ := by ext t; simp
                  have hl : ((List.finRange (n + 1)).filter
                      fun t => if t = (0 : Fin (n + 1)) then false else true) =
                      (List.finRange n).map Fin.succ := by
                    refine filter_finRange_eq (List.pairwise_map.mpr
                      ((List.pairwise_lt_finRange n).imp Fin.succ_lt_succ_iff.mpr)) fun x => ?_
                    refine Fin.cases (by simp) (fun t => by simp [Fin.succ_ne_zero t]) x
                  rw [h0, Finset.sum_empty, mul_zero, sgn_zero, one_smul, finProd_succ,
                    finProd_eq_finRange (Fin.tail yn)]
                  rw [prodSkip1, hl, List.map_map]; rfl
                · intro r'
                  have hl : ((List.finRange (n + 1)).filter
                      fun t => if t = r'.succ then false else true) =
                      0 :: ((List.finRange n).filter
                        fun t => if t = r' then false else true).map Fin.succ := by
                    refine filter_finRange_eq (List.pairwise_cons.mpr
                      ⟨fun u hu => by
                         obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu; exact Fin.succ_pos t,
                       List.pairwise_map.mpr
                         (((List.pairwise_lt_finRange n).filter _).imp Fin.succ_lt_succ_iff.mpr)⟩)
                      fun x => ?_
                    refine Fin.cases (by simp [(Fin.succ_ne_zero r').symm])
                      (fun t => by simp [Fin.succ_inj, Fin.succ_ne_zero t]) x
                  have hps : prodSkip1 yn r'.succ = yn 0 * prodSkip1 (Fin.tail yn) r' := by
                    rw [prodSkip1, hl, List.map_cons, List.prod_cons, List.map_map]; rfl
                  rw [hps, ← mul_assoc, V.mul_comm_graded (hyn r'.succ) (hyn 0), zpow_eq_sgn,
                    sgn_smul_mul, mul_assoc, show yn r'.succ = Fin.tail yn r' from rfl, ihn (qn := qn ∘ Fin.succ) (yn := Fin.tail yn) (fun t => hyn t.succ) r', mul_sgn_smul,
                    smul_smul, ← sgn_add, ← finProd_succ]
                  congr 2
                  have hfs : (∑ t ∈ Finset.univ.filter (· < r'.succ), qn t) =
                      qn 0 + ∑ t ∈ Finset.univ.filter (· < r'), qn t.succ := by
                    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
                    simp [Fin.succ_lt_succ_iff]
                  rw [hfs, mul_add]; rfl
          rw [hPab]; dsimp only [Pi]; rw [hskip2_last]
          exact hmove (qn := q0) (yn := y0) (fun t => hy t.castSucc.castSucc) i
        -- Rewrite LHS using `bv_mul_three`.
        have hbv3 := bv_mul_three (hy i.castSucc.castSucc) (hy a) (hy b)
        change V.bv (xi * y a * y b) = _ at hbv3
        rw [mul_assoc xi (y a) (y b)] at hbv3
        have hsgn_lhs : sgn2 q' i.castSucc last' = sgn (qi * Si + (q a + q b) * Qi i) := by
          simp only [sgn2, hqi', hql', hsum_lt_i', hsum_last']
        rw [hyi', hyl', show prodSkip2 y' i.castSucc last' = Pi i from rfl, hbv3, hsgn_lhs]
        simp only [sub_mul, add_mul, sgn_smul_mul, smul_sub, smul_add, smul_smul, ← sgn_add]
        -- Match all 6 terms in order!
        have ht1 : sgn (qi * Si + (q a + q b) * Qi i) • (V.bv (xi * y a) * y b * Pi i) =
            sgn2 q i.castSucc.castSucc a • (V.bv (xi * y a) * prodSkip2 y i.castSucc.castSucc a) := by
          rw [hskip2_ia, mul_assoc (V.bv (xi * y a)) (y b) (Pi i),
            V.mul_comm_graded (hy b) (hPi_mem i), zpow_eq_sgn, mul_sgn_smul, smul_smul,
            ← sgn_add, ← mul_assoc]
          congr 1; simp only [sgn2, hsum_lt_i, hsum_a_i]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + q b * Qi i - (qi * Si + q a * Qi i) =
            2 * (q b * Qi i) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        have ht2 : sgn (qi * Si + (q a + q b) * Qi i + qi) • (xi * V.bv (y a * y b) * Pi i) =
            sgn2 q a b • (V.bv (y a * y b) * prodSkip2 y a b) := by
          rw [V.mul_comm_graded (hy i.castSucc.castSucc) (V.bv_mem (V.mul_mem (hy a) (hy b))),
            zpow_eq_sgn, sgn_smul_mul, mul_assoc, hxi_Pi, mul_sgn_smul, smul_smul, smul_smul,
            ← sgn_add, ← sgn_add]
          congr 1; simp only [sgn2, hsum_a, hsum_b_a]
          have hQ : Q = qi + Qi i := (hQi_add i).symm
          rw [hQ]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + qi + (qi * (q a + q b - 1) + qi * Si) -
              (q a * (qi + Qi i) + q b * (qi + Qi i)) = 2 * (qi * Si) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        have ht3 : sgn (qi * Si + (q a + q b) * Qi i + (qi + 1) * q a) •
              (y a * V.bv (xi * y b) * Pi i) =
            sgn2 q i.castSucc.castSucc b • (V.bv (xi * y b) * prodSkip2 y i.castSucc.castSucc b) := by
          rw [hskip2_ib, V.mul_comm_graded (hy a) (V.bv_mem (V.mul_mem (hy i.castSucc.castSucc) (hy b))),
            zpow_eq_sgn, sgn_smul_mul, mul_assoc, V.mul_comm_graded (hy a) (hPi_mem i),
            zpow_eq_sgn, mul_sgn_smul, smul_smul, smul_smul, ← sgn_add, ← sgn_add]
          congr 1; simp only [sgn2, hsum_lt_i, hsum_b_i]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + (qi + 1) * q a +
              (q a * (qi + q b - 1) + q a * Qi i) - (qi * Si + q b * (Qi i + q a)) =
              2 * (q a * (qi + Qi i)) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        have ht4 : sgn (qi * Si + (q a + q b) * Qi i) • (V.bv xi * y a * y b * Pi i) =
            sgn1 q i.castSucc.castSucc • (V.bv xi * prodSkip1 y i.castSucc.castSucc) := by
          rw [← (hskip1_lt i).2, (hskip1_lt i).1, hskip2_ib,
            mul_assoc (V.bv xi) (y a) (y b), mul_assoc (V.bv xi) (y a * y b) (Pi i),
            V.mul_comm_graded (V.mul_mem (hy a) (hy b)) (hPi_mem i), zpow_eq_sgn,
            mul_sgn_smul, smul_smul, ← sgn_add, mul_assoc (Pi i) (y a) (y b)]
          congr 1; simp only [sgn1, hsum_lt_i]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + (q a + q b) * Qi i - qi * Si =
            2 * ((q a + q b) * Qi i) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        have ht5 : sgn (qi * Si + (q a + q b) * Qi i + qi) • (xi * V.bv (y a) * y b * Pi i) =
            sgn1 q a • (V.bv (y a) * prodSkip1 y a) := by
          rw [hskip1_a, V.mul_comm_graded (hy i.castSucc.castSucc) (V.bv_mem (hy a)),
            zpow_eq_sgn, sgn_smul_mul, sgn_smul_mul, mul_assoc (V.bv (y a) * xi) (y b) (Pi i),
            mul_assoc (V.bv (y a)) xi (y b * Pi i),
            V.mul_comm_graded (hy b) (hPi_mem i), zpow_eq_sgn, mul_sgn_smul,
            ← mul_assoc xi (Pi i) (y b), hxi_Pi, sgn_smul_mul, mul_sgn_smul, mul_sgn_smul,
            smul_smul, smul_smul, smul_smul, ← sgn_add, ← sgn_add, ← sgn_add]
          congr 1; simp only [sgn1, hsum_a, ← (hQi_add i)]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + qi +
              (qi * (q a - 1) + (q b * Qi i + qi * Si)) - q a * (qi + Qi i) =
              2 * (qi * Si + q b * Qi i) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        have ht6 : sgn (qi * Si + (q a + q b) * Qi i + (qi + q a)) •
              (xi * y a * V.bv (y b) * Pi i) =
            sgn1 q b • (V.bv (y b) * prodSkip1 y b) := by
          rw [hskip1_b, mul_assoc xi (y a) (V.bv (y b)),
            V.mul_comm_graded (hy a) (V.bv_mem (hy b)), zpow_eq_sgn, mul_sgn_smul,
            ← mul_assoc xi, V.mul_comm_graded (hy i.castSucc.castSucc) (V.bv_mem (hy b)),
            zpow_eq_sgn, sgn_smul_mul, sgn_smul_mul, sgn_smul_mul, smul_smul,
            mul_assoc (V.bv (y b) * xi) (y a) (Pi i), mul_assoc (V.bv (y b)) xi (y a * Pi i),
            V.mul_comm_graded (hy a) (hPi_mem i), zpow_eq_sgn, mul_sgn_smul,
            ← mul_assoc xi (Pi i) (y a), hxi_Pi, sgn_smul_mul, mul_sgn_smul, mul_sgn_smul,
            smul_smul, smul_smul, smul_smul, ← sgn_add, ← sgn_add, ← sgn_add, ← sgn_add]
          congr 1; simp only [sgn1, hsum_b, ← (hQi_add i)]; apply sgn_congr
          have : qi * Si + (q a + q b) * Qi i + (qi + q a) +
              (q a * (q b - 1) + (qi * (q b - 1) + (q a * Qi i + qi * Si))) -
              q b * (qi + Qi i + q a) = 2 * (qi * Si + q a * Qi i) := by ring
          dsimp only [qi] at this ⊢; simp only [add_assoc] at this ⊢
          rw [this, Int.mul_emod_right]
        dsimp only [xi, qi] at ht1 ht2 ht3 ht4 ht5 ht6 ⊢
        simp only [← add_mul]
        rw [ht1, ht2, ht3, ht4, ht5, ht6]
      -- Also match the `i < j < last'` pair terms and the `sgn1 q'` terms.
      have hpair_lt : ∀ i j : Fin (k + 1), i < j →
          sgn2 q' i.castSucc j.castSucc •
            (V.bv (y' i.castSucc * y' j.castSucc) * prodSkip2 y' i.castSucc j.castSucc) =
          sgn2 q i.castSucc.castSucc j.castSucc.castSucc •
            (V.bv (y i.castSucc.castSucc * y j.castSucc.castSucc) *
              prodSkip2 y i.castSucc.castSucc j.castSucc.castSucc) := by
        intro i j _
        rw [hskip2_lt i j, show y' i.castSucc = y i.castSucc.castSucc from
            if_neg (ne_of_lt (Fin.castSucc_lt_last i)),
          show y' j.castSucc = y j.castSucc.castSucc from
            if_neg (ne_of_lt (Fin.castSucc_lt_last j))]
        congr 1; simp only [sgn2, q', if_neg (ne_of_lt (Fin.castSucc_lt_last i)),
          if_neg (ne_of_lt (Fin.castSucc_lt_last j)), emb]
        congr 2
        · rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
            Fin.sum_univ_castSucc (n := k + 2), Fin.sum_univ_castSucc (n := k + 1)]
          simp only [if_neg (not_lt_of_gt (Fin.castSucc_lt_last i)),
            if_neg (show ¬ Fin.last (k + 2) < i.castSucc.castSucc from not_lt_of_gt (Fin.castSucc_lt_last _)),
            if_neg (show ¬ (Fin.last (k + 1)).castSucc < i.castSucc.castSucc from not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i))), add_zero]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hlt : t < i
          · rw [if_pos (Fin.castSucc_lt_castSucc_iff.mpr hlt),
              if_pos (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hlt))]
            exact if_neg (ne_of_lt (Fin.castSucc_lt_last t))
          · simp [Fin.castSucc_lt_castSucc_iff, hlt]
        · rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
            Fin.sum_univ_castSucc (n := k + 2), Fin.sum_univ_castSucc (n := k + 1)]
          simp only [if_neg (show ¬ (Fin.last (k + 1) < j.castSucc ∧
              Fin.last (k + 1) ≠ i.castSucc) from fun h =>
              not_lt_of_gt (Fin.castSucc_lt_last j) h.1),
            if_neg (show ¬ (Fin.last (k + 2) < j.castSucc.castSucc ∧
              Fin.last (k + 2) ≠ i.castSucc.castSucc) from fun h => not_lt_of_gt (Fin.castSucc_lt_last _) h.1),
            if_neg (show ¬ ((Fin.last (k + 1)).castSucc < j.castSucc.castSucc ∧
              (Fin.last (k + 1)).castSucc ≠ i.castSucc.castSucc) from fun h => not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last j)) h.1),
            add_zero]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hc : t < j ∧ t ≠ i
          · have hc1 : t.castSucc < j.castSucc ∧ t.castSucc ≠ i.castSucc :=
              ⟨Fin.castSucc_lt_castSucc_iff.mpr hc.1, fun h => hc.2 (Fin.castSucc_inj.mp h)⟩
            have hc2 : t.castSucc.castSucc < j.castSucc.castSucc ∧
                t.castSucc.castSucc ≠ i.castSucc.castSucc :=
              ⟨Fin.castSucc_lt_castSucc_iff.mpr hc1.1, fun h => hc1.2 (Fin.castSucc_inj.mp h)⟩
            rw [if_pos hc1, if_pos hc2]
            exact if_neg (ne_of_lt (Fin.castSucc_lt_last t))
          · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, hc]
      have hsgn1_lt : ∀ i : Fin (k + 1),
          sgn1 q' i.castSucc • (V.bv (y' i.castSucc) * prodSkip1 y' i.castSucc) =
            sgn1 q i.castSucc.castSucc •
              (V.bv (y i.castSucc.castSucc) * prodSkip1 y i.castSucc.castSucc) := by
        intro i
        rw [(hskip1_lt i).2, show y' i.castSucc = y i.castSucc.castSucc from
          if_neg (ne_of_lt (Fin.castSucc_lt_last i))]
        congr 1; simp only [sgn1, q', if_neg (ne_of_lt (Fin.castSucc_lt_last i)), emb]
        congr 2
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
          Fin.sum_univ_castSucc (n := k + 2), Fin.sum_univ_castSucc (n := k + 1)]
        simp only [if_neg (not_lt_of_gt (Fin.castSucc_lt_last i)),
          if_neg (show ¬ Fin.last (k + 2) < i.castSucc.castSucc from not_lt_of_gt (Fin.castSucc_lt_last _)),
          if_neg (show ¬ (Fin.last (k + 1)).castSucc < i.castSucc.castSucc from not_lt_of_gt (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i))), add_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hlt : t < i
        · rw [if_pos (Fin.castSucc_lt_castSucc_iff.mpr hlt),
            if_pos (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hlt))]
          exact if_neg (ne_of_lt (Fin.castSucc_lt_last t))
        · simp [Fin.castSucc_lt_castSucc_iff, hlt]
      have hsgn1_last : sgn1 q' last' • (V.bv (y' last') * prodSkip1 y' last') =
          sgn2 q a b • (V.bv (y a * y b) * prodSkip2 y a b) := by
        rw [hskip1_last, show y' last' = y a * y b from if_pos rfl]
        congr 1; simp only [sgn1, sgn2, q', last', if_pos rfl]
        have h1 : (∑ t ∈ Finset.univ.filter (· < Fin.last (k + 1)),
            if t = Fin.last (k + 1) then q a + q b else q (emb t)) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, if_neg (lt_irrefl _), add_zero]
          exact Finset.sum_congr rfl fun t _ => by
            simp [Fin.castSucc_lt_last t, ne_of_lt (Fin.castSucc_lt_last t), emb]
        have h2 : (∑ t ∈ Finset.univ.filter (· < a), q t) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]; simp only [lt_irrefl, if_false, add_zero,
            if_neg (show ¬ b < a from fun h => by have : b.1 < a.1 := h; dsimp [a, b] at this; omega)]
          exact Finset.sum_congr rfl fun t _ => if_pos (Fin.lt_def.mpr (by change t.1 < k + 1; exact t.2))
        have h3 : (∑ t ∈ Finset.univ.filter (fun t => t < b ∧ t ≠ a), q t) = Q := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
          have hb0 : Fin.last (k + 2) = b := rfl
          rw [ha0, hb0]; simp only [lt_irrefl, ne_eq, not_true_eq_false, and_false, false_and,
            if_false, add_zero]
          exact Finset.sum_congr rfl fun t _ => if_pos ⟨Fin.lt_def.mpr (by change t.1 < k + 2; omega),
            Fin.ne_of_val_ne (by change t.1 ≠ k + 1; omega)⟩
        rw [h1, h2, h3, add_mul]
      -- Decompose the pair sums over `Fin (k + 2)` and `Fin (k + 3)` and combine!
      have hsplit_pair : ∀ {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → V.carrier),
          (∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2),
            f p.1 p.2) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
            f p.1.castSucc p.2.castSucc) +
          ∑ i : Fin m, f i.castSucc (Fin.last m) := by
        intro m f
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        simp only [Fin.sum_univ_castSucc (n := m),
          if_neg (fun h : Fin.last m < _ => not_le_of_gt h (Fin.le_last _)),
          Finset.sum_const_zero, add_zero, Fin.castSucc_lt_last, if_true,
          Fin.castSucc_lt_castSucc_iff, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [hsplit_pair (fun u v => sgn2 q' u v • (V.bv (y' u * y' v) * prodSkip2 y' u v)),
        hsplit_pair (fun u v => sgn2 q u v • (V.bv (y u * y v) * prodSkip2 y u v)),
        hsplit_pair (fun u v => sgn2 q u.castSucc v.castSucc •
          (V.bv (y u.castSucc * y v.castSucc) * prodSkip2 y u.castSucc v.castSucc))]
      have hS0 : (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
          sgn2 q' p.1.castSucc p.2.castSucc •
            (V.bv (y' p.1.castSucc * y' p.2.castSucc) * prodSkip2 y' p.1.castSucc p.2.castSucc)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
            sgn2 q p.1.castSucc.castSucc p.2.castSucc.castSucc •
              (V.bv (y p.1.castSucc.castSucc * y p.2.castSucc.castSucc) *
                prodSkip2 y p.1.castSucc.castSucc p.2.castSucc.castSucc) :=
        Finset.sum_congr rfl fun p hp => hpair_lt p.1 p.2 (Finset.mem_filter.mp hp).2
      rw [hS0, Finset.sum_congr rfl (fun i _ => hexpand_i i)]
      rw [Fin.sum_univ_castSucc (n := k + 1) (f := fun r => sgn1 q' r • (V.bv (y' r) * prodSkip1 y' r)),
        Finset.sum_congr rfl (fun i _ => hsgn1_lt i), hsgn1_last]
      rw [Fin.sum_univ_castSucc (n := k + 2) (f := fun r => sgn1 q r • (V.bv (y r) * prodSkip1 y r)),
        Fin.sum_univ_castSucc (n := k + 1) (f := fun r =>
          sgn1 q r.castSucc • (V.bv (y r.castSucc) * prodSkip1 y r.castSucc))]
      rw [Fin.sum_univ_castSucc (n := k + 1) (f := fun i =>
        sgn2 q i.castSucc (Fin.last (k + 2)) •
          (V.bv (y i.castSucc * y (Fin.last (k + 2))) * prodSkip2 y i.castSucc (Fin.last (k + 2))))]
      have ha0 : (Fin.last (k + 1)).castSucc = a := rfl
      have hb0 : Fin.last (k + 2) = b := rfl
      rw [ha0, hb0]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]
      generalize (∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
        sgn2 q p.1.castSucc.castSucc p.2.castSucc.castSucc •
          (V.bv (y p.1.castSucc.castSucc * y p.2.castSucc.castSucc) *
            prodSkip2 y p.1.castSucc.castSucc p.2.castSucc.castSucc)) = P0
      generalize (∑ x : Fin (k + 1), sgn2 q x.castSucc.castSucc a •
        (V.bv (y x.castSucc.castSucc * y a) * prodSkip2 y x.castSucc.castSucc a)) = Pa
      generalize (∑ x : Fin (k + 1), sgn2 q x.castSucc.castSucc b •
        (V.bv (y x.castSucc.castSucc * y b) * prodSkip2 y x.castSucc.castSucc b)) = Pb
      generalize sgn2 q a b • (V.bv (y a * y b) * prodSkip2 y a b) = Pab
      generalize (∑ x : Fin (k + 1), sgn1 q x.castSucc.castSucc •
        (V.bv (y x.castSucc.castSucc) * prodSkip1 y x.castSucc.castSucc)) = R0
      generalize sgn1 q a • (V.bv (y a) * prodSkip1 y a) = Ra
      generalize sgn1 q b • (V.bv (y b) * prodSkip1 y b) = Rb
      simp only [smul_add, add_smul, one_smul]
      abel

/-! ### 3. Unshuffles in arities `1`, `2`, and `n` -/

open scoped Classical in
private lemma unshuffle_self {n : ℕ} :
    Finset.univ.filter (IsUnshuffle (n := n) n) = {Equiv.refl (Fin n)} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have hmono : StrictMono σ := fun a b hab => h a b hab (Or.inl b.2)
    exact Equiv.ext (congrFun ((StrictMono.range_inj hmono strictMono_id).mp (by rw [σ.surjective.range_eq, Set.range_id])))
  · rintro rfl a b hab _; exact hab

/-- For `j = 1` and `n = m + 1`, the `(1, m)`-unshuffles are parameterized by `r = σ 0 : Fin (m + 1)`. -/
private def unshuffle1 {m : ℕ} (r : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases r (fun i => r.succAbove i)) <|
    Finite.injective_iff_bijective.mp fun u v => by
      refine Fin.cases ?_ ?_ u
      · refine Fin.cases (fun _ => rfl) (fun j h => absurd h.symm (Fin.succAbove_ne r j)) v
      · intro i
        refine Fin.cases (fun h => absurd h (Fin.succAbove_ne r i)) (fun j h => ?_) v
        exact congrArg Fin.succ (Fin.succAbove_right_injective h)

private lemma unshuffle1_zero {m : ℕ} (r : Fin (m + 1)) : unshuffle1 r 0 = r := rfl

private lemma unshuffle1_succ {m : ℕ} (r : Fin (m + 1)) (i : Fin m) :
    unshuffle1 r i.succ = r.succAbove i := rfl

private lemma isUnshuffle_unshuffle1 {m : ℕ} (r : Fin (m + 1)) :
    IsUnshuffle 1 (unshuffle1 r) := by
  intro a b hab hside
  rcases hside with hb | ha
  · omega
  · obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero (by intro h; subst h; simp at ha : a ≠ 0)
    obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero (by intro h; subst h; simp at hab : b ≠ 0)
    rw [unshuffle1_succ, unshuffle1_succ]
    exact Fin.strictMono_succAbove r (Fin.succ_lt_succ_iff.mp hab)

private lemma eq_unshuffle1_of_isUnshuffle {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : IsUnshuffle 1 σ) : σ = unshuffle1 (σ 0) := by
  let r := σ 0
  have hmono1 : StrictMono (fun i : Fin m => σ i.succ) := fun i j hij =>
    hσ i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (Or.inr (by simp))
  have hmono2 : StrictMono (fun i : Fin m => r.succAbove i) := Fin.strictMono_succAbove r
  have hrange :
      Set.range (fun i : Fin m => σ i.succ) = Set.range (fun i : Fin m => r.succAbove i) := by
    ext y
    rw [Fin.range_succAbove]
    simp only [Set.mem_range, Set.mem_compl_singleton_iff, r]
    constructor
    · rintro ⟨i, rfl⟩ h; exact Fin.succ_ne_zero i (σ.injective h)
    · intro hne
      obtain ⟨t, rfl⟩ := σ.surjective y
      have ht : t ≠ 0 := fun h => hne (congrArg σ h)
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero ht
      exact ⟨i, rfl⟩
  have hfun : (fun i : Fin m => σ i.succ) = (fun i : Fin m => r.succAbove i) :=
    (StrictMono.range_inj hmono1 hmono2).mp hrange
  refine Equiv.ext fun t => Fin.cases rfl (fun i => ?_) t
  exact congrFun hfun i

private lemma koszulSign_unshuffle1 {m : ℕ} (q : Fin (m + 1) → ℤ) (r : Fin (m + 1)) :
    koszulSign q (unshuffle1 r) = sgn1 q r := by
  rw [koszulSign_eq_sgn, sgn1]
  let σ := unshuffle1 r
  have hset :
      Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2 ∧ σ p.2 < σ p.1) =
        (Finset.univ.filter (· < r)).map
          ⟨fun t => (0, σ.symm t), fun _ _ h => σ.symm.injective (Prod.mk.inj h).2⟩ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨huv, hσ⟩
      by_cases hu : u = 0
      · subst hu
        have hσ0 : σ 0 = r := rfl
        exact ⟨σ v, hσ0 ▸ hσ, Prod.ext rfl (σ.symm_apply_apply v)⟩
      · exact absurd (lt_trans (isUnshuffle_unshuffle1 r u v huv
          (Or.inr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hu)))) hσ) (lt_irrefl _)
    · rintro ⟨t, htr, rfl, rfl⟩
      have hσ0 : σ 0 = r := rfl
      have hne : σ.symm t ≠ 0 := fun h => (ne_of_lt htr) (by rw [← σ.apply_symm_apply t, h, hσ0])
      exact ⟨Fin.pos_iff_ne_zero.mpr hne, by simpa [hσ0] using htr⟩
  rw [hset, Finset.sum_map, Finset.mul_sum]
  refine congrArg sgn (Finset.sum_congr rfl fun t _ => ?_)
  change q (σ 0) * q (σ (σ.symm t)) = q r * q t
  rw [σ.apply_symm_apply]; rfl

open scoped Classical in
/-- Bijection between `(2, k)`-unshuffles in `S_{k + 2}` and pairs `(r, s)` with `r < s`. -/
private lemma sum_unshuffle2 {M : Type u} [AddCommGroup M] (k : ℕ) (q : Fin (k + 2) → ℤ)
    (F : Fin (k + 2) → Fin (k + 2) → (Fin k → Fin (k + 2)) → M)
    (G : Fin (k + 2) → Fin (k + 2) → M)
    (hG : ∀ (σ : Equiv.Perm (Fin (k + 2))), IsUnshuffle 2 σ →
      F (σ 0) (σ 1) (fun i => σ ⟨2 + i.1, by omega⟩) = G (σ 0) (σ 1)) :
    (∑ σ ∈ Finset.univ.filter (IsUnshuffle (n := k + 2) 2),
      koszulSign q σ • F (σ 0) (σ 1) (fun i => σ ⟨2 + i.1, by omega⟩)) =
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      sgn2 q p.1 p.2 • G p.1 p.2 := by
  refine Finset.sum_bij (fun σ _ => (σ 0, σ 1)) ?_ ?_ ?_ ?_
  · intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h 0 1 (Fin.lt_def.mpr (by norm_num)) (Or.inl (by norm_num))⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 := (Finset.mem_filter.mp hσ₁).2
    have h2 := (Finset.mem_filter.mp hσ₂).2
    simp only [Prod.mk.injEq] at heq
    let g1 : Fin k → Fin (k + 2) := fun i => σ₁ ⟨2 + i.1, by omega⟩
    let g2 : Fin k → Fin (k + 2) := fun i => σ₂ ⟨2 + i.1, by omega⟩
    have hm1 : StrictMono g1 := fun i j hij =>
      h1 ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (Or.inr (by simp))
    have hm2 : StrictMono g2 := fun i j hij =>
      h2 ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (Or.inr (by simp))
    have hrg : Set.range g1 = Set.range g2 := by
      have hr : ∀ (π : Equiv.Perm (Fin (k + 2))),
          Set.range (fun i : Fin k => π ⟨2 + i.1, by omega⟩) = {x | x ≠ π 0 ∧ x ≠ π 1} := by
        intro π; ext x; constructor
        · rintro ⟨i, rfl⟩
          exact ⟨fun h => by have := Fin.val_eq_of_eq (π.injective h); simp at this,
                 fun h => by have := Fin.val_eq_of_eq (π.injective h); simp at this; omega⟩
        · rintro ⟨hn0, hn1⟩
          obtain ⟨t, rfl⟩ := π.surjective x
          have ht0 : t.1 ≠ 0 := fun h => hn0 (congrArg π (Fin.ext h))
          have ht1 : t.1 ≠ 1 := fun h => hn1 (congrArg π (Fin.ext h))
          exact ⟨⟨t.1 - 2, by omega⟩, congrArg π (Fin.ext (by dsimp; omega))⟩
      rw [hr σ₁, hr σ₂, heq.1, heq.2]
    have hg : g1 = g2 := (StrictMono.range_inj hm1 hm2).mp hrg
    refine Equiv.ext fun t => ?_
    by_cases ht0 : t.1 = 0
    · rw [show t = 0 from Fin.ext ht0]; exact heq.1
    · by_cases ht1 : t.1 = 1
      · rw [show t = 1 from Fin.ext ht1]; exact heq.2
      · have hteq : t = ⟨2 + (t.1 - 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hteq]; exact congrFun hg ⟨t.1 - 2, by omega⟩
  · intro ⟨r, s⟩ hp
    have hrs : r < s := (Finset.mem_filter.mp hp).2
    let S : Finset (Fin (k + 2)) := (Finset.univ.erase r).erase s
    have hScard : S.card = k := by
      have hsr : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨ne_of_gt hrs, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hsr, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]; omega
    let eS : Fin k ≃o S := S.orderIsoOfFin hScard
    let f : Fin (k + 2) → Fin (k + 2) := fun t =>
      if h0 : t.1 = 0 then r
      else if h1 : t.1 = 1 then s
      else (eS ⟨t.1 - 2, by omega⟩).1
    have hfinj : Function.Injective f := by
      intro u v huv
      have hmemS : ∀ i : Fin k, (eS i).1 ≠ r ∧ (eS i).1 ≠ s := fun i => by
        have hm := (eS i).2
        simp only [S, Finset.mem_erase] at hm
        exact ⟨hm.2.1, hm.1⟩
      dsimp only [f] at huv
      split_ifs at huv with u0 v0 v1 u1 v0 v1 v0 v1
      · exact Fin.ext (by omega)
      · exact absurd huv (ne_of_lt hrs)
      · exact absurd huv.symm (hmemS _).1
      · exact absurd huv.symm (ne_of_lt hrs)
      · exact Fin.ext (by omega)
      · exact absurd huv.symm (hmemS _).2
      · exact absurd huv (hmemS _).1
      · exact absurd huv (hmemS _).2
      · have := Fin.val_eq_of_eq (eS.injective (Subtype.ext huv)); exact Fin.ext (by dsimp at this; omega)
    let σ : Equiv.Perm (Fin (k + 2)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσu : IsUnshuffle 2 σ := by
      intro u v huv hside
      change f u < f v
      rcases hside with hbv | hau
      · have hu0 : u.1 = 0 := by omega
        have hv1 : v.1 = 1 := by omega
        dsimp only [f]; rw [dif_pos hu0, dif_neg (by omega), dif_pos hv1]; exact hrs
      · have hu2 : 2 ≤ u.1 := hau
        have hv2 : 2 ≤ v.1 := le_trans hu2 (le_of_lt huv)
        dsimp only [f]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        exact eS.strictMono (by simp [Fin.lt_def]; have : u.1 < v.1 := huv; omega)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσu⟩, ?_⟩
    change (f 0, f 1) = (r, s); simp [f]
  · intro σ hσ
    have hu := (Finset.mem_filter.mp hσ).2
    rw [hG σ hu]
    congr 1
    -- Show `koszulSign q σ = sgn2 q (σ 0) (σ 1)`.
    rw [koszulSign_eq_sgn, sgn2]
    let I := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2 ∧ σ p.2 < σ p.1)
    let I0 := I.filter (fun p => p.1 = 0)
    let I1 := I.filter (fun p => p.1 = 1)
    have hI_union : I = I0 ∪ I1 := by
      ext ⟨u, v⟩
      simp only [I, I0, I1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huv, hlt⟩
        by_cases h0 : u = 0
        · exact Or.inl ⟨⟨huv, hlt⟩, h0⟩
        · by_cases h1 : u = 1
          · exact Or.inr ⟨⟨huv, hlt⟩, h1⟩
          · have hu2 : 2 ≤ u.1 := by
              have : u.1 ≠ 0 := Fin.val_ne_of_ne h0
              have : u.1 ≠ 1 := Fin.val_ne_of_ne h1
              omega
            exact absurd (lt_trans (hu u v huv (Or.inr hu2)) hlt) (lt_irrefl _)
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint I0 I1 := Finset.disjoint_left.mpr fun p h0 h1 => by
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      exact (show (0 : Fin (k + 2)) ≠ 1 from Fin.ne_of_val_ne (by norm_num)) (e0.symm.trans e1)
    have hI0 : (∑ p ∈ I0, q (σ p.1) * q (σ p.2)) =
        q (σ 0) * ∑ t ∈ Finset.univ.filter (· < σ 0), q t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => σ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (Finset.mem_filter.mp hp).2
        have hpI := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ hpI.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have e1 := (Finset.mem_filter.mp hp₁).2
        have e2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (e1.trans e2.symm) (σ.injective heq)
      · intro t ht
        have hlt : t < σ 0 := (Finset.mem_filter.mp ht).2
        have hn0 : σ.symm t ≠ 0 := fun h => (ne_of_lt hlt) (by rw [← σ.apply_symm_apply t, h])
        refine ⟨(0, σ.symm t), ?_, σ.apply_symm_apply t⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.pos_iff_ne_zero.mpr hn0, by simpa using hlt⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]
    have hI1 : (∑ p ∈ I1, q (σ p.1) * q (σ p.2)) =
        q (σ 1) * ∑ t ∈ Finset.univ.filter (fun t => t < σ 1 ∧ t ≠ σ 0), q t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => σ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (Finset.mem_filter.mp hp).2
        have hpI := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ hpI.2, fun h => ?_⟩
        have : p.2 = 0 := σ.injective h
        have : (1 : ℕ) < 0 := by simpa [hp1, this, Fin.lt_def] using hpI.1
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have e1 := (Finset.mem_filter.mp hp₁).2
        have e2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (e1.trans e2.symm) (σ.injective heq)
      · intro t ht
        obtain ⟨hlt, hne0⟩ := (Finset.mem_filter.mp ht).2
        have hn0 : (σ.symm t).1 ≠ 0 := fun h =>
          hne0 (by rw [← σ.apply_symm_apply t, show σ.symm t = 0 from Fin.ext h])
        have hn1 : (σ.symm t).1 ≠ 1 := fun h =>
          (ne_of_lt hlt) (by rw [← σ.apply_symm_apply t, show σ.symm t = 1 from Fin.ext h])
        refine ⟨(1, σ.symm t), ?_, σ.apply_symm_apply t⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by change 1 < (σ.symm t).1; omega), by simpa using hlt⟩, rfl⟩
      · intro p hp; rw [(Finset.mem_filter.mp hp).2]
    change sgn (∑ p ∈ I, q (σ p.1) * q (σ p.2)) = _
    rw [hI_union, Finset.sum_union hdisj, hI0, hI1]

/-! ### 4. Explicit equivariant `L_∞` operations and verification of all identities -/

private lemma single_zsmul_eq {V : DGBVAlgebra.{u}} (k : ℕ) (n : ℤ) (v : V.carrier) :
    Finsupp.single k (n • v) = n • Finsupp.single k v :=
  map_zsmul (Finsupp.singleAddHom k) n v

private lemma equivDiff_single_zero (V : DGBVAlgebra.{u}) (v : V.carrier) :
    equivDiff V (Finsupp.single 0 v) = Finsupp.single 0 (V.d v) := by
  simp [equivDiff]

private lemma equivDiff_single_succ (V : DGBVAlgebra.{u}) (m : ℕ) (v : V.carrier) :
    equivDiff V (Finsupp.single (m + 1) v) =
      Finsupp.single (m + 1) (V.d v) + Finsupp.single m (V.bv v) := by
  simp [equivDiff]

private lemma equivDiff_apply (V : DGBVAlgebra.{u}) (x : EquivSpace V) (k : ℕ) :
    equivDiff V x k = V.d (x k) + V.bv (x (k + 1)) := by
  refine Finsupp.induction x (by simp) fun m v s _ _ ih => ?_
  simp only [map_add, Finsupp.add_apply, ih]
  cases m with
  | zero =>
      rw [equivDiff_single_zero]
      have h01 : (0 : ℕ) ≠ k + 1 := by omega
      rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg h01, map_zero]
      by_cases h0 : 0 = k
      · rw [if_pos h0, if_pos h0]; abel
      · rw [if_neg h0, if_neg h0, map_zero]; abel
  | succ m =>
      rw [equivDiff_single_succ, Finsupp.add_apply]
      simp only [Finsupp.single_apply]
      split_ifs <;> try omega
      · rw [map_zero]; abel
      · rw [map_zero]; abel
      · rw [map_zero, map_zero]; abel

private lemma equivDiff_mem (V : DGBVAlgebra.{u}) {n : ℤ} {x : EquivSpace V}
    (hx : x ∈ equivDeg V n) : equivDiff V x ∈ equivDeg V (n + 1) := by
  intro k
  rw [equivDiff_apply]
  have h1 : V.d (x k) ∈ V.deg (n + 1 + 2 * (k : ℤ)) := by
    have := V.d_mem (hx k)
    rwa [show n + 2 * (k : ℤ) + 1 = n + 1 + 2 * (k : ℤ) by ring] at this
  have h2 : V.bv (x (k + 1)) ∈ V.deg (n + 1 + 2 * (k : ℤ)) := by
    have := V.bv_mem (hx (k + 1))
    rwa [show n + 2 * ((k + 1 : ℕ) : ℤ) - 1 = n + 1 + 2 * (k : ℤ) by push_cast; ring] at this
  exact Submodule.add_mem _ h1 h2

private lemma equivDiff_sq (V : DGBVAlgebra.{u}) (x : EquivSpace V) :
    equivDiff V (equivDiff V x) = 0 := by
  ext k
  rw [equivDiff_apply, equivDiff_apply, equivDiff_apply, map_add V.d, map_add V.bv, V.d_sq, V.bv_sq,
    zero_add, add_zero, V.d_bv_add_bv_d]
  rfl

private lemma bv_equivDiff_zero (V : DGBVAlgebra.{u}) (x : EquivSpace V) :
    V.bv (equivDiff V x 0) = -V.d (V.bv (x 0)) := by
  rw [equivDiff_apply, map_add, V.bv_sq, add_zero]
  exact eq_neg_of_add_eq_zero_right (V.d_bv_add_bv_d (x 0))

/-- Higher `j`-ary operation for `j ≥ 2`:
`ℓʲ_{S¹}(x₁, …, xⱼ) := (-1)ʲ u^{2 - j} (Δ x_{1,0}) ⋯ (Δ x_{j,0})`. -/
private def higherOp (V : DGBVAlgebra.{u}) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => EquivSpace V) (EquivSpace V) where
  toFun x := sgn (j : ℤ) • Finsupp.single (j - 2) (finProd (fun i : Fin j => V.bv (x i 0)))
  map_update_add' := by
    intro dec x i u v
    have hfun : ∀ w : EquivSpace V,
        (fun t : Fin j => V.bv ((@Function.update _ _ dec x i w) t 0)) =
          @Function.update _ _ dec (fun t : Fin j => V.bv (x t 0)) i (V.bv (w 0)) := by
      intro w; funext t
      by_cases h : t = i
      · subst h; simp [Function.update]
      · simp [Function.update, h]
    have hdec : dec = instDecidableEqFin j := Subsingleton.elim _ _
    subst hdec
    rw [hfun (u + v), hfun u, hfun v, Finsupp.add_apply, map_add, finProd_update_add,
      Finsupp.single_add, smul_add]
  map_update_smul' := by
    intro dec x i c u
    have hdec : dec = instDecidableEqFin j := Subsingleton.elim _ _
    subst hdec
    have hfun : ∀ w : EquivSpace V,
        (fun t : Fin j => V.bv (Function.update x i w t 0)) =
          Function.update (fun t : Fin j => V.bv (x t 0)) i (V.bv (w 0)) := by
      intro w; funext t
      by_cases h : t = i
      · subst h; simp
      · simp [h]
    rw [hfun (c • u), hfun u, Finsupp.smul_apply, map_smul, finProd_update_smul,
      ← Finsupp.smul_single, smul_comm (sgn (j : ℤ)) c]

/-- The full sequence of operations `ℓʲ_{S¹}` (`j ≥ 1`): `ℓ¹_{S¹} = ∂_{S¹}` and `ℓʲ_{S¹} = higherOp V j`
for `j ≥ 2`. -/
private def equivOp (V : DGBVAlgebra.{u}) (j : ℕ) (_ : 1 ≤ j) :
    MultilinearMap ℂ (fun _ : Fin j => EquivSpace V) (EquivSpace V) :=
  if h1 : j = 1 then
    { toFun := fun x => equivDiff V (x ⟨0, by omega⟩)
      map_update_add' := fun x i u v => by
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; simp
      map_update_smul' := fun x i c u => by
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; simp }
  else
    higherOp V j

private lemma equivOp_one (V : DGBVAlgebra.{u}) (hj : 1 ≤ 1) (x : Fin 1 → EquivSpace V) :
    equivOp V 1 hj x = equivDiff V (x 0) := by
  simp [equivOp]

private lemma equivOp_of_two_le (V : DGBVAlgebra.{u}) {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 ≤ j)
    (x : Fin j → EquivSpace V) :
    equivOp V j hj x =
      sgn (j : ℤ) • Finsupp.single (j - 2) (finProd (fun i : Fin j => V.bv (x i 0))) := by
  unfold equivOp; rw [dif_neg (by omega)]; rfl

private lemma equivOp_deg (V : DGBVAlgebra.{u}) {j : ℕ} (hj : 1 ≤ j) (p : Fin j → ℤ)
    (x : Fin j → EquivSpace V) (hx : ∀ i, x i ∈ equivDeg V (p i)) :
    equivOp V j hj x ∈ equivDeg V ((∑ i, p i) + 4 - 3 * (j : ℤ)) := by
  by_cases h1 : j = 1
  · subst h1
    rw [equivOp_one, Fin.sum_univ_one, Nat.cast_one, show p 0 + 4 - 3 * (1 : ℤ) = p 0 + 1 by ring]
    exact equivDiff_mem V (hx 0)
  · have hj2 : 2 ≤ j := by omega
    rw [equivOp_of_two_le V hj hj2]
    refine zsmul_mem ?_ _
    intro k
    by_cases hk : k = j - 2
    · subst hk
      rw [Finsupp.single_eq_same]
      have hmem : finProd (fun i : Fin j => V.bv (x i 0)) ∈ V.deg (∑ i : Fin j, (p i - 1)) :=
        finProd_mem fun i => V.bv_mem (by simpa using hx i 0)
      have hdeg : (∑ i : Fin j, (p i - 1)) =
          (∑ i : Fin j, p i) + 4 - 3 * (j : ℤ) + 2 * ((j - 2 : ℕ) : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
        rw [this]; simp only [nsmul_eq_mul, mul_one]; ring
      rwa [hdeg] at hmem
    · rw [Finsupp.single_apply, if_neg (Ne.symm hk)]
      exact Submodule.zero_mem _

private lemma equivOp_symm (V : DGBVAlgebra.{u}) {j : ℕ} (hj : 1 ≤ j) (p : Fin j → ℤ)
    (x : Fin j → EquivSpace V) (hx : ∀ i, x i ∈ equivDeg V (p i))
    (σ : Equiv.Perm (Fin j)) :
    equivOp V j hj (x ∘ σ) = koszulSign (fun i => p i - 3) σ • equivOp V j hj x := by
  by_cases h1 : j = 1
  · subst h1
    have hσ : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    rw [hσ, koszulSign_refl, one_smul]; rfl
  · have hj2 : 2 ≤ j := by omega
    rw [equivOp_of_two_le V hj hj2, equivOp_of_two_le V hj hj2]
    have ha : ∀ i : Fin j, V.bv (x i 0) ∈ V.deg (p i - 1) :=
      fun i => V.bv_mem (by simpa using hx i 0)
    have hperm := finProd_perm σ ha
    have hfun : (fun i : Fin j => V.bv ((x ∘ σ) i 0)) = (fun i : Fin j => V.bv (x i 0)) ∘ σ := rfl
    have hks : koszulSign (fun i => p i - 1) σ = koszulSign (fun i => p i - 3) σ :=
      koszulSign_congr_parity (fun i => by omega) σ
    rw [hfun, hperm, hks, single_zsmul_eq, smul_comm]

open scoped Classical in
private lemma equivOp_linfty_rel (V : DGBVAlgebra.{u}) {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℤ)
    (x : Fin n → EquivSpace V) (hx : ∀ i, x i ∈ equivDeg V (p i)) :
    (∑ j : Fin n,
      ∑ σ ∈ Finset.univ.filter (IsUnshuffle (j.1 + 1)),
        koszulSign (fun i => p i - 3) σ •
          equivOp V (n - (j.1 + 1) + 1) (Nat.le_add_left 1 _)
            (outerTuple (j.1 + 1)
              (equivOp V (j.1 + 1) (Nat.le_add_left 1 _)
                (fun i : Fin (j.1 + 1) =>
                  x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt j.2)⟩)))
              x σ)) = 0 := by
  let q : Fin n → ℤ := fun i => p i - 1
  let a : Fin n → V.carrier := fun i => V.bv (x i 0)
  have ha : ∀ i, a i ∈ V.deg (q i) := fun i => V.bv_mem (by simpa using hx i 0)
  have hks_eq : ∀ σ : Equiv.Perm (Fin n), koszulSign (fun i => p i - 3) σ = koszulSign q σ :=
    fun σ => koszulSign_congr_parity (fun i => by dsimp [q]; omega) σ
  let term : Fin n → EquivSpace V := fun j =>
    ∑ σ ∈ Finset.univ.filter (IsUnshuffle (j.1 + 1)),
      koszulSign q σ •
        equivOp V (n - (j.1 + 1) + 1) (Nat.le_add_left 1 _)
          (outerTuple (j.1 + 1)
            (equivOp V (j.1 + 1) (Nat.le_add_left 1 _)
              (fun i : Fin (j.1 + 1) =>
                x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt j.2)⟩)))
            x σ)
  change (∑ j : Fin n, _) = 0
  have hrew : (∑ j : Fin n,
      ∑ σ ∈ Finset.univ.filter (IsUnshuffle (j.1 + 1)),
        koszulSign (fun i => p i - 3) σ •
          equivOp V (n - (j.1 + 1) + 1) (Nat.le_add_left 1 _)
            (outerTuple (j.1 + 1)
              (equivOp V (j.1 + 1) (Nat.le_add_left 1 _)
                (fun i : Fin (j.1 + 1) =>
                  x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt j.2)⟩)))
              x σ)) = ∑ j : Fin n, term j :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by rw [hks_eq]
  rw [hrew]
  -- Case 1: `n = 1`.
  by_cases hn1 : n = 1
  · subst hn1
    rw [Fin.sum_univ_one]
    dsimp only [term, Fin.val_zero, zero_add]
    rw [unshuffle_self, Finset.sum_singleton, koszulSign_refl, one_smul, equivOp_one,
      equivOp_one]
    exact equivDiff_sq V (x 0)
  -- Helper: evaluate `term 0` (`j.1 + 1 = 1`) for every `n ≥ 2`.
  have hn2 : 2 ≤ n := by omega
  have hterm_zero : term ⟨0, by omega⟩ =
      -(sgn (n : ℤ) • Finsupp.single (n - 2) (V.d (finProd a))) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    dsimp only [term]
    have hfilt : Finset.univ.filter (IsUnshuffle (n := m + 1) 1) =
        Finset.univ.image unshuffle1 := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨σ 0, (eq_unshuffle1_of_isUnshuffle h).symm⟩,
             fun ⟨r, hr⟩ => hr ▸ isUnshuffle_unshuffle1 r⟩
    have hinj : Function.Injective (unshuffle1 (m := m)) := fun r₁ r₂ h => by
      simpa [unshuffle1] using congrArg (fun π : Equiv.Perm (Fin (m + 1)) => π 0) h
    rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h => hinj h), d_finProd ha, Finsupp.single_finsetSum,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [equivOp_of_two_le V _ (by omega : 2 ≤ m + 1 - (0 + 1) + 1), equivOp_one,
      smul_comm (koszulSign q _)]
    have hprod_r : finProd (fun i : Fin (m + 1) =>
        V.bv (outerTuple 1 (equivDiff V (x (unshuffle1 r 0))) x (unshuffle1 r) i 0)) =
        -finProd (fun i : Fin (m + 1) =>
          (Function.update a r (V.d (a r))) (unshuffle1 r i)) := by
      rw [finProd_succ, finProd_succ]
      have h0 : V.bv (outerTuple 1 (equivDiff V (x (unshuffle1 r 0))) x (unshuffle1 r) 0 0) =
          -V.d (a r) := by
        change V.bv (equivDiff V (x r) 0) = -V.d (V.bv (x r 0))
        exact bv_equivDiff_zero V (x r)
      have h0' : Function.update a r (V.d (a r)) (unshuffle1 r 0) = V.d (a r) := by
        change Function.update a r (V.d (a r)) r = V.d (a r); exact Function.update_self r _ a
      have htail : Fin.tail (fun i : Fin (m + 1) =>
          V.bv (outerTuple 1 (equivDiff V (x (unshuffle1 r 0))) x (unshuffle1 r) i 0)) =
          Fin.tail (fun i : Fin (m + 1) =>
            Function.update a r (V.d (a r)) (unshuffle1 r i)) := by
        funext t
        have hidx : (⟨1 + t.1, Nat.add_lt_of_lt_sub' t.2⟩ : Fin (m + 1)) = t.succ :=
          Fin.ext (Nat.add_comm 1 t.1)
        change a (unshuffle1 r ⟨1 + t.1, _⟩) = Function.update a r (V.d (a r)) (unshuffle1 r t.succ)
        rw [hidx]
        have hne : unshuffle1 r t.succ ≠ r := Fin.succAbove_ne r t
        rw [Function.update_of_ne hne]
      rw [h0, h0', htail, neg_mul]
    have hqr : ∀ t : Fin (m + 1),
        Function.update a r (V.d (a r)) t ∈ V.deg (Function.update q r (q r + 1) t) := fun t => by
      by_cases h : t = r
      · subst h; simp only [Function.update_self]; exact V.d_mem (ha t)
      · simp only [Function.update_of_ne h]; exact ha t
    have hperm := finProd_perm (unshuffle1 r) hqr
    have hsgn_comb :
        koszulSign q (unshuffle1 r) * koszulSign (Function.update q r (q r + 1)) (unshuffle1 r) =
          sgn (∑ t ∈ Finset.univ.filter (· < r), q t) := by
      rw [koszulSign_unshuffle1, koszulSign_unshuffle1]
      simp only [sgn1, Function.update_self]
      have hsub : (∑ i ∈ Finset.univ.filter (· < r), Function.update q r (q r + 1) i) =
          ∑ i ∈ Finset.univ.filter (· < r), q i :=
        Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (ne_of_lt (Finset.mem_filter.mp hi).2) _ _
      rw [hsub, ← sgn_add]
      set Sr : ℤ := ∑ i ∈ Finset.univ.filter (· < r), q i
      apply sgn_congr
      have : q r * Sr + (q r + 1) * Sr - Sr = 2 * (q r * Sr) := by ring
      omega
    change (sgn ((m + 1 : ℕ) : ℤ) • koszulSign q (unshuffle1 r) •
      Finsupp.single (m + 1 - 2) (finProd fun i : Fin (m + 1) =>
        V.bv (outerTuple 1 (equivDiff V (x (unshuffle1 r 0))) x (unshuffle1 r) i 0))) = _
    rw [hprod_r, show (fun i => Function.update a r (V.d (a r)) (unshuffle1 r i)) =
      Function.update a r (V.d (a r)) ∘ unshuffle1 r from rfl,
      hperm, Finsupp.single_neg, single_zsmul_eq, single_zsmul_eq, smul_neg, smul_neg, neg_inj,
      smul_smul (koszulSign q (unshuffle1 r)), hsgn_comb]
  -- Case 2: `n = 2`.
  by_cases hn_eq2 : n = 2
  · subst hn_eq2
    rw [Fin.sum_univ_two, show (0 : Fin 2) = ⟨0, by omega⟩ from rfl, hterm_zero]
    have ht1 : term 1 = sgn ((2 : ℕ) : ℤ) • Finsupp.single 0 (V.d (finProd a)) := by
      dsimp only [term, Fin.val_one]
      rw [unshuffle_self, Finset.sum_singleton, koszulSign_refl, one_smul,
        equivOp_one, equivOp_of_two_le V _ le_rfl]
      change equivDiff V (sgn ((2 : ℕ) : ℤ) • Finsupp.single 0 (finProd a)) = _
      rw [map_zsmul, equivDiff_single_zero]
    rw [ht1]; exact neg_add_cancel _
  -- Case 3: `n = k + 3` (`n ≥ 3`).
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  -- Evaluate `term 1` (`j.1 + 1 = 2`).
  have hterm_one : term ⟨1, by omega⟩ =
      sgn ((k + 2 : ℕ) : ℤ) • Finsupp.single k (V.bv (finProd a)) := by
    dsimp only [term]
    have hlen : k + 3 - 2 + 1 = k + 2 := by omega
    -- Show every `(2, k + 1)`-unshuffle maps the tail product to `prodSkip2 a (σ 0) (σ 1)`.
    have htail_skip : ∀ (σ : Equiv.Perm (Fin (k + 3))), IsUnshuffle 2 σ →
        finProd (fun i : Fin (k + 1) => a (σ ⟨2 + i.1, by omega⟩)) =
          prodSkip2 a (σ 0) (σ 1) := by
      intro σ hσ
      rw [finProd_eq_finRange, prodSkip2]
      have hcomp : (List.finRange (k + 1)).map (fun i : Fin (k + 1) => a (σ ⟨2 + i.1, by omega⟩)) =
          ((List.finRange (k + 1)).map (fun i : Fin (k + 1) => σ ⟨2 + i.1, by omega⟩)).map a := by
        rw [List.map_map]; rfl
      rw [hcomp]; apply congrArg List.prod; apply congrArg (List.map a)
      let l1 : List (Fin (k + 3)) :=
        (List.finRange (k + 1)).map (fun i : Fin (k + 1) => σ ⟨2 + i.1, by omega⟩)
      have hp1 : l1.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange (k + 1)).imp fun {i j} hij => ?_
        exact hσ ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Or.inr (by simp))
      have hp2 : (listOmit2 (σ 0) (σ 1)).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange (k + 3)).filter _
      have hmem : ∀ t : Fin (k + 3), t ∈ l1 ↔ t ∈ listOmit2 (σ 0) (σ 1) := by
        intro t
        simp only [l1, listOmit2, List.mem_map, List.mem_finRange, true_and, List.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          have hn0 : σ ⟨2 + i.1, by omega⟩ ≠ σ 0 := fun h => by
            have := Fin.val_eq_of_eq (σ.injective h); simp at this
          have hn1 : σ ⟨2 + i.1, by omega⟩ ≠ σ 1 := fun h => by
            have := Fin.val_eq_of_eq (σ.injective h); simp at this; omega
          simp [hn0, hn1]
        · intro ht
          have hn0 : t ≠ σ 0 := fun h => by subst h; simp at ht
          have hn1 : t ≠ σ 1 := fun h => by subst h; simp [hn0] at ht
          obtain ⟨u, rfl⟩ := σ.surjective t
          have hu0 : u.1 ≠ 0 := fun h => hn0 (congrArg σ (Fin.ext h))
          have hu1 : u.1 ≠ 1 := fun h => hn1 (congrArg σ (Fin.ext h))
          exact ⟨⟨u.1 - 2, by omega⟩, congrArg σ (Fin.ext (by dsimp; omega))⟩
      exact fin_list_eq hp1 hp2 hmem
    let F : Fin (k + 3) → Fin (k + 3) → (Fin (k + 1) → Fin (k + 3)) → EquivSpace V :=
      fun r s g =>
        sgn ((k + 2 : ℕ) : ℤ) •
          Finsupp.single k (V.bv (a r * a s) * finProd (fun i => a (g i)))
    let G : Fin (k + 3) → Fin (k + 3) → EquivSpace V :=
      fun r s =>
        sgn ((k + 2 : ℕ) : ℤ) • Finsupp.single k (V.bv (a r * a s) * prodSkip2 a r s)
    have hterm_eq :
        (∑ σ ∈ Finset.univ.filter (IsUnshuffle (n := k + 3) 2),
          koszulSign q σ •
            equivOp V (k + 3 - 2 + 1) (Nat.le_add_left 1 _)
              (outerTuple 2
                (equivOp V 2 (Nat.le_add_left 1 _)
                  (fun i : Fin 2 => x (σ ⟨i.1, by omega⟩)))
                x σ)) =
        ∑ σ ∈ Finset.univ.filter (IsUnshuffle (n := k + 3) 2),
          koszulSign q σ • F (σ 0) (σ 1) (fun i => σ ⟨2 + i.1, by omega⟩) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      have hinner : equivOp V 2 (Nat.le_add_left 1 _)
          (fun i : Fin 2 => x (σ ⟨i.1, by omega⟩)) = Finsupp.single 0 (a (σ 0) * a (σ 1)) := by
        rw [equivOp_of_two_le V _ le_rfl, Nat.cast_ofNat, sgn_two, one_smul, finProd_two]; rfl
      rw [hinner, equivOp_of_two_le V _ (by omega : 2 ≤ k + 3 - 2 + 1)]
      have hsub : k + 3 - 2 + 1 - 2 = k := by omega
      have hcast : ((k + 3 - 2 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by omega
      have hfp : finProd (fun i : Fin (k + 3 - 2 + 1) =>
          V.bv (outerTuple 2 (Finsupp.single 0 (a (σ 0) * a (σ 1))) x σ i 0)) =
          V.bv (a (σ 0) * a (σ 1)) *
            finProd (fun i : Fin (k + 1) => a (σ ⟨2 + i.1, by omega⟩)) := by
        rw [finProd_succ]
        simp only [outerTuple, Fin.cons_zero, Finsupp.single_eq_same]
        rfl
      rw [hfp, hsub, hcast]
    rw [hterm_eq, sum_unshuffle2 (k + 1) q F G (fun σ hσ => by
      dsimp only [F, G]; rw [htail_skip σ hσ])]
    have hbv_gen := bv_finProd_general (k + 1) ha
    have hzero_single : (∑ r : Fin (k + 3), sgn1 q r • (V.bv (a r) * prodSkip1 a r)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        dsimp only [a]; rw [V.bv_sq, zero_mul, smul_zero]
    rw [hzero_single, smul_zero, sub_zero] at hbv_gen
    rw [hbv_gen, Finsupp.single_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [G]
    rw [single_zsmul_eq, smul_comm]
  -- Evaluate `term j` for `2 ≤ j.1 < k + 2`: vanishes!
  have hterm_mid : ∀ j : Fin (k + 3), 2 ≤ j.1 → j.1 < k + 2 → term j = 0 := by
    intro j hj2 hjk
    dsimp only [term]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [equivOp_of_two_le V (j := j.1 + 1) _ (by omega),
      equivOp_of_two_le V (j := k + 3 - (j.1 + 1) + 1) _ (by omega)]
    have h0 : (sgn ((j.1 + 1 : ℕ) : ℤ) •
        Finsupp.single (j.1 + 1 - 2)
          (finProd fun i : Fin (j.1 + 1) =>
            V.bv (x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt j.2)⟩) 0))) 0 = 0 := by
      have hne : j.1 + 1 - 2 ≠ 0 := by omega
      rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg hne, smul_zero]
    rw [finProd_succ]
    simp only [outerTuple, Fin.cons_zero, h0, map_zero, zero_mul, Finsupp.single_zero, smul_zero]
  -- Evaluate `term (Fin.last (k + 2))` (`j.1 + 1 = k + 3`).
  have hterm_last : term (Fin.last (k + 2)) =
      sgn ((k + 3 : ℕ) : ℤ) •
        (Finsupp.single (k + 1) (V.d (finProd a)) + Finsupp.single k (V.bv (finProd a))) := by
    dsimp only [term, Fin.last]
    have h1 : k + 3 - (k + 2 + 1) + 1 = 1 := by omega
    rw [unshuffle_self, Finset.sum_singleton, koszulSign_refl, one_smul]
    have hinner : equivOp V (k + 2 + 1) (Nat.le_add_left 1 _)
        (fun i : Fin (k + 2 + 1) => x ((Equiv.refl (Fin (k + 3))) ⟨i.1, i.2⟩)) =
        sgn ((k + 3 : ℕ) : ℤ) • Finsupp.single (k + 1) (finProd a) := by
      rw [equivOp_of_two_le V _ (by omega : 2 ≤ k + 2 + 1)]; rfl
    rw [hinner]
    have hlen1 : k + 3 - (k + 2 + 1) + 1 = 1 := by omega
    set w : EquivSpace V := sgn ((k + 3 : ℕ) : ℤ) • Finsupp.single (k + 1) (finProd a)
    have heval : ∀ (m : ℕ) (hm : m = 1) (t : Fin m → EquivSpace V),
        t ⟨0, by omega⟩ = w → equivOp V m (by omega) t = equivDiff V w := by
      rintro _ rfl t ht; rw [equivOp_one]; exact congrArg (equivDiff V) ht
    rw [heval _ hlen1 _ rfl]; dsimp only [w]; rw [map_zsmul, equivDiff_single_succ]

  -- Sum over `j : Fin (k + 3)`: only `j = 0`, `j = 1`, and `j = k + 2` survive!
  rw [Fin.sum_univ_castSucc, hterm_last, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ i : Fin k, term i.succ.succ.castSucc) = 0 :=
    Finset.sum_eq_zero fun i _ => hterm_mid _ (by simp) (by simp)
  have h0eq : (0 : Fin (k + 2)).castSucc = (⟨0, by omega⟩ : Fin (k + 3)) := rfl
  have h1eq : (0 : Fin (k + 1)).succ.castSucc = (⟨1, by omega⟩ : Fin (k + 3)) := rfl
  rw [hrest, add_zero, h0eq, h1eq, hterm_zero, hterm_one]
  have hsub3 : k + 3 - 2 = k + 1 := by omega
  have hsgn_succ : sgn ((k + 3 : ℕ) : ℤ) = -sgn ((k + 2 : ℕ) : ℤ) := by
    rw [show ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by omega, sgn_add, sgn_one, mul_neg_one]
  rw [hsub3, smul_add, hsgn_succ]
  simp only [neg_smul, neg_neg]
  abel

/-- The canonical equivariant `L_∞` structure on `V_{S¹}` for any DGBV algebra `V`. -/
private def equivLInfty (V : DGBVAlgebra.{u}) : EquivLInftyStructure V where
  op := equivOp V
  op_deg := equivOp_deg V
  op_symm := equivOp_symm V
  linfty_rel := equivOp_linfty_rel V

private lemma map_finProd {V W : DGBVAlgebra.{u}} (f : DGBVHom V W) :
    ∀ {j : ℕ} (a : Fin j → V.carrier),
      f.toAlgHom (finProd a) = finProd (fun i => f.toAlgHom (a i))
  | 0, _ => map_one f.toAlgHom
  | _ + 1, a => by
      rw [finProd_succ, finProd_succ, map_mul, map_finProd f (Fin.tail a)]; rfl

private lemma equivMap_equivDiff {V W : DGBVAlgebra.{u}} (f : DGBVHom V W) (x : EquivSpace V) :
    equivMap f (equivDiff V x) = equivDiff W (equivMap f x) := by
  ext k
  change f.toAlgHom (equivDiff V x k) = equivDiff W (equivMap f x) k
  rw [equivDiff_apply, equivDiff_apply, map_add, f.map_d, f.map_bv]
  rfl

private lemma equivMap_equivOp {V W : DGBVAlgebra.{u}} (f : DGBVHom V W)
    (j : ℕ) (hj : 1 ≤ j) (x : Fin j → EquivSpace V) :
    equivMap f (equivOp V j hj x) = equivOp W j hj (equivMap f ∘ x) := by
  by_cases h1 : j = 1
  · subst h1
    rw [equivOp_one, equivOp_one]
    exact equivMap_equivDiff f (x 0)
  · have hj2 : 2 ≤ j := by omega
    rw [equivOp_of_two_le V hj hj2, equivOp_of_two_le W hj hj2, map_zsmul]
    congr 1
    change Finsupp.mapRange f.toAlgHom (map_zero f.toAlgHom) (Finsupp.single (j - 2) _) = _
    rw [Finsupp.mapRange_single, map_finProd f]
    congr 2; funext i
    exact f.map_bv (x i 0)

theorem prove_main :
    ∃ L : ∀ V : DGBVAlgebra.{u}, EquivLInftyStructure V,
      (∀ (V : DGBVAlgebra.{u}) (x : EquivSpace V),
        (L V).op 1 le_rfl (fun _ => x) = equivDiff V x) ∧
      (∀ (V : DGBVAlgebra.{u}) (p q : ℤ) (x y : EquivSpace V),
        x ∈ equivDeg V p → y ∈ equivDeg V q →
        equivDiff V x = 0 → equivDiff V y = 0 →
        ∃ z ∈ equivDeg V (p + q - 3),
          (L V).op 2 (Nat.le_add_left 1 1) ![x, y] - stringBracketExpr V x y = equivDiff V z) ∧
      (∀ {V W : DGBVAlgebra.{u}} (f : DGBVHom V W) (j : ℕ) (hj : 1 ≤ j)
        (x : Fin j → EquivSpace V),
        equivMap f ((L V).op j hj x) = (L W).op j hj (equivMap f ∘ x)) := by
  refine ⟨equivLInfty, ?_, ?_, ?_⟩
  · intro V x; rfl
  · intro V p q x y _ _ _ _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    change equivOp V 2 (Nat.le_add_left 1 1) ![x, y] - stringBracketExpr V x y = equivDiff V 0
    rw [equivOp_of_two_le V _ le_rfl, Nat.cast_ofNat, sgn_two, one_smul, finProd_two,
      map_zero (equivDiff V)]
    exact sub_self _
  · intro V W f j hj x
    exact equivMap_equivOp f j hj x

end

end MO319258Proof

theorem OMA.solution : type_of% @OMA.S_mo_319258.main :=
  MO319258Proof.prove_main
