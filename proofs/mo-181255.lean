import OMAStatements.S_mo_181255
import Mathlib

/-!
# MO 181255: rank weights of pattern matrices over a finite field

AI-assisted (Claude). Credit @timlantin. Statement by @Air-crypto.
Source: MathOverflow question 181255.

Proof: `q ^ (-rank [A|B])` is `q ^ (-n)` times the number of row vectors `v`
with `v A = 0` and `v B = 0`. Swapping sums gives `∑_v #{A : v A = 0} ^ 2`,
and `#{A : v A = 0} = q ^ (|E| - |N(supp v)|)` because each column in the
neighbourhood of the support imposes one nontrivial linear condition.
Grouping `v` by support gives the pattern sum. For a missing rectangle the
pattern sum is explicit and the difference of the two orders is a positive
multiple of `(q^c - q^r)(q^r - 1)(q^c - 1)`.
-/

namespace OMA.P181255

open OMA.S_mo_181255 Matrix Finset

variable {K : Type} [Field K] [Fintype K]

theorem card_ker_mul {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) :
    Nat.card (LinearMap.ker f) * Fintype.card K ^ Module.finrank K (LinearMap.range f)
      = Nat.card V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Nat.card V = Nat.card K ^ Module.finrank K V := Module.natCard_eq_pow_finrank
  have h3 : Nat.card (LinearMap.ker f) = Nat.card K ^ Module.finrank K (LinearMap.ker f) :=
    Module.natCard_eq_pow_finrank
  rw [h2, h3, ← h1, Nat.card_eq_fintype_card, ← pow_add, add_comm]

theorem vecMul_fromCols_zero {n : ℕ} (v : Fin n → K) (A B : Matrix (Fin n) (Fin n) K) :
    v ᵥ* fromCols A B = 0 ↔ v ᵥ* A = 0 ∧ v ᵥ* B = 0 := by
  have key : v ᵥ* fromCols A B = Sum.elim (v ᵥ* A) (v ᵥ* B) := by
    funext j; cases j <;> rfl
  rw [key]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    cases j <;> simp [h1, h2]

theorem inv_rank [DecidableEq K] {n : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix (Fin n) m K) :
    (1 : ℚ) / (Fintype.card K : ℚ) ^ M.rank
      = ((univ.filter (fun v : Fin n → K => v ᵥ* M = 0)).card : ℚ)
        / (Fintype.card K : ℚ) ^ n := by
  have h := card_ker_mul (K := K) (Mᵀ.mulVecLin)
  have hr : Module.finrank K (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [← Matrix.rank_transpose M]; rfl
  have hk : Nat.card (LinearMap.ker Mᵀ.mulVecLin)
      = (univ.filter (fun v : Fin n → K => v ᵥ* M = 0)).card := by
    apply Nat.subtype_card
    intro v
    simp [LinearMap.mem_ker]
  rw [hr, hk, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at h
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    have := Fintype.card_pos (α := K); positivity
  have h' : ((univ.filter (fun v : Fin n → K => v ᵥ* M = 0)).card : ℚ)
      * (Fintype.card K : ℚ) ^ M.rank = (Fintype.card K : ℚ) ^ n := by exact_mod_cast h
  rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)]
  linarith [h']

theorem score_sum [DecidableEq K] {n : ℕ} (E : Finset (Fin n × Fin n)) :
    score K E = (∑ v : Fin n → K,
      (∑ A : PatternMatrices K E, if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0) ^ 2)
        / (Fintype.card K : ℚ) ^ n := by
  unfold score
  have hAB : ∀ A B : PatternMatrices K E,
      (1 : ℚ) / (Fintype.card K : ℚ) ^ (Matrix.fromCols (toMatrix A) (toMatrix B)).rank
      = (∑ v : Fin n → K, (if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0)
          * (if v ᵥ* toMatrix B = 0 then (1 : ℚ) else 0)) / (Fintype.card K : ℚ) ^ n := by
    intro A B
    rw [inv_rank, Finset.card_filter]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    have hiff := vecMul_fromCols_zero v (toMatrix A) (toMatrix B)
    simp only [hiff]
    by_cases h1 : v ᵥ* toMatrix A = 0 <;> by_cases h2 : v ᵥ* toMatrix B = 0 <;>
      simp [h1, h2]
  simp_rw [hAB, ← Finset.sum_div]
  congr 1
  calc ∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E, ∑ v : Fin n → K,
          (if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0)
            * (if v ᵥ* toMatrix B = 0 then (1 : ℚ) else 0)
      = ∑ A : PatternMatrices K E, ∑ v : Fin n → K, ∑ B : PatternMatrices K E,
          (if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0)
            * (if v ᵥ* toMatrix B = 0 then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl; intro A _; exact Finset.sum_comm
    _ = ∑ v : Fin n → K, ∑ A : PatternMatrices K E, ∑ B : PatternMatrices K E,
          (if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0)
            * (if v ᵥ* toMatrix B = 0 then (1 : ℚ) else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro v _
        rw [sq, Finset.sum_mul_sum]

/-- The linear condition imposed by column `j`. -/
def colFun {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) (j : Fin n) :
    ({i : Fin n // (i, j) ∈ E} → K) →ₗ[K] K where
  toFun a := ∑ i, v i.1 * a i
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum, mul_left_comm]

theorem colFun_apply {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) (j : Fin n)
    (a : {i : Fin n // (i, j) ∈ E} → K) : colFun E v j a = ∑ i, v i.1 * a i := rfl

theorem vecMul_toMatrix {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K)
    (A : PatternMatrices K E) (j : Fin n) :
    (v ᵥ* toMatrix A) j = colFun E v j (A j) := by
  classical
  rw [colFun_apply]
  show ∑ i, v i * toMatrix A i j = _
  rw [← Finset.sum_subset (Finset.subset_univ (univ.filter (fun i : Fin n => (i, j) ∈ E)))]
  · rw [Finset.sum_subtype (univ.filter (fun i : Fin n => (i, j) ∈ E))
      (p := fun i => (i, j) ∈ E) (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    simp [toMatrix, i.2]
  · intro i _ hi
    have : (i, j) ∉ E := by simpa using hi
    simp [toMatrix, this]

theorem mem_neighbors {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) (j : Fin n) :
    j ∈ neighbors E v ↔ ∃ i, (i, j) ∈ E ∧ v i ≠ 0 := by
  unfold neighbors
  simp

theorem col_count [DecidableEq K] {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K)
    (j : Fin n) :
    (univ.filter (fun a : {i : Fin n // (i, j) ∈ E} → K => colFun E v j a = 0)).card
      * (if j ∈ neighbors E v then Fintype.card K else 1)
      = Fintype.card K ^ Fintype.card {i : Fin n // (i, j) ∈ E} := by
  by_cases hj : j ∈ neighbors E v
  · rw [if_pos hj]
    obtain ⟨i, hiE, hvi⟩ := (mem_neighbors E v j).1 hj
    have hsurj : LinearMap.range (colFun E v j) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨Pi.single ⟨i, hiE⟩ (c / v i), ?_⟩
      rw [colFun_apply, Finset.sum_eq_single ⟨i, hiE⟩]
      · simp only [Pi.single_eq_same]
        field_simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h := card_ker_mul (K := K) (colFun E v j)
    have hk : Nat.card (LinearMap.ker (colFun E v j))
        = (univ.filter (fun a : {i : Fin n // (i, j) ∈ E} → K => colFun E v j a = 0)).card := by
      apply Nat.subtype_card
      intro a
      simp [LinearMap.mem_ker]
    rw [hsurj, hk, finrank_top, Module.finrank_self, pow_one, Nat.card_eq_fintype_card,
      Fintype.card_fun] at h
    exact h
  · rw [if_neg hj, mul_one]
    have hall : ∀ a : {i : Fin n // (i, j) ∈ E} → K, colFun E v j a = 0 := by
      intro a
      rw [colFun_apply]
      apply Finset.sum_eq_zero
      intro x _
      have : v x.1 = 0 := by
        by_contra h
        exact hj ((mem_neighbors E v j).2 ⟨x.1, x.2, h⟩)
      simp [this]
    rw [Finset.filter_true_of_mem (fun a _ => hall a), Finset.card_univ, Fintype.card_fun]

theorem sum_card_cols {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ∑ j : Fin n, Fintype.card {i : Fin n // (i, j) ∈ E} = E.card := by
  rw [← Fintype.card_sigma, ← Fintype.card_coe E]
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨(x.2.1, x.1), x.2.2⟩
      invFun := fun x => ⟨x.1.2, x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem count_mul [DecidableEq K] {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) :
    (univ.filter (fun A : PatternMatrices K E => v ᵥ* toMatrix A = 0)).card
      * Fintype.card K ^ (neighbors E v).card = Fintype.card K ^ E.card := by
  have hfilter : univ.filter (fun A : PatternMatrices K E => v ᵥ* toMatrix A = 0)
      = Fintype.piFinset (fun j : Fin n =>
          univ.filter (fun a : {i : Fin n // (i, j) ∈ E} → K => colFun E v j a = 0)) := by
    ext A
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, h⟩ j
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← vecMul_toMatrix, h]; rfl⟩
    · intro h
      refine ⟨Finset.mem_univ _, funext fun j => ?_⟩
      rw [vecMul_toMatrix]
      exact (Finset.mem_filter.1 (h j)).2
  have hN : (∏ j : Fin n, if j ∈ neighbors E v then Fintype.card K else 1)
      = Fintype.card K ^ (neighbors E v).card := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  rw [hfilter, Fintype.card_piFinset, ← hN, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun j _ => col_count E v j), Finset.prod_pow_eq_pow_sum,
    sum_card_cols]

theorem neighbors_eq [DecidableEq K] {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → K) :
    neighbors E v = rowNeighbors E (univ.filter (fun i => v i ≠ 0)) := by
  ext j
  rw [mem_neighbors]
  simp only [rowNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun i => and_comm

theorem sum_support [DecidableEq K] {n : ℕ} (F : Finset (Fin n) → ℚ) :
    ∑ v : Fin n → K, F (univ.filter (fun i => v i ≠ 0))
      = ∑ S : Finset (Fin n), ((Fintype.card K : ℚ) - 1) ^ S.card * F S := by
  rw [← Finset.sum_fiberwise (s := (univ : Finset (Fin n → K)))
    (g := fun v : Fin n → K => univ.filter (fun i => v i ≠ 0))]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.1 hv).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilter : univ.filter (fun v : Fin n → K => univ.filter (fun i => v i ≠ 0) = S)
      = Fintype.piFinset (fun i : Fin n => if i ∈ S then univ.erase (0 : K) else {0}) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases h : v i = 0 <;> simp [h]
    · intro h
      ext i
      have := h i
      by_cases hi : i ∈ S <;> simp_all
  have hc : ∀ i : Fin n, (if i ∈ S then univ.erase (0 : K) else {0}).card
      = if i ∈ S then Fintype.card K - 1 else 1 := by
    intro i
    split_ifs <;> simp [Finset.card_erase_of_mem, Finset.card_univ]
  rw [hfilter, Fintype.card_piFinset]
  simp_rw [hc]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  have := Fintype.card_pos (α := K)
  push_cast [Nat.cast_sub this]
  rfl

theorem score_eq [DecidableEq K] {n : ℕ} (E : Finset (Fin n × Fin n)) :
    score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
        patternSum (Fintype.card K) E := by
  have hq : (Fintype.card K : ℚ) ≠ 0 := by
    have := Fintype.card_pos (α := K); positivity
  rw [score_sum]
  have hc : ∀ v : Fin n → K,
      (∑ A : PatternMatrices K E, if v ᵥ* toMatrix A = 0 then (1 : ℚ) else 0)
        = (Fintype.card K : ℚ) ^ E.card
          / (Fintype.card K : ℚ) ^ (rowNeighbors E (univ.filter (fun i => v i ≠ 0))).card := by
    intro v
    rw [Finset.sum_boole, eq_div_iff (pow_ne_zero _ hq), ← neighbors_eq]
    exact_mod_cast count_mul E v
  simp_rw [hc]
  rw [sum_support (K := K) (F := fun S => ((Fintype.card K : ℚ) ^ E.card
          / (Fintype.card K : ℚ) ^ (rowNeighbors E S).card) ^ 2)]
  unfold patternSum
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  have e1 : (Fintype.card K : ℚ) ^ (2 * (rowNeighbors E S).card)
      = ((Fintype.card K : ℚ) ^ (rowNeighbors E S).card) ^ 2 := by ring
  have e2 : (Fintype.card K : ℚ) ^ (2 * E.card) = ((Fintype.card K : ℚ) ^ E.card) ^ 2 := by ring
  rw [e1, e2]
  field_simp

theorem transpose_missingRect {n : ℕ} (R C : Finset (Fin n)) :
    transposePattern (missingRect R C) = missingRect C R := by
  ext ⟨i, j⟩
  simp [transposePattern, missingRect, or_comm]

theorem patternSum_missingRect {n : ℕ} (q : ℕ) (hq : (q : ℚ) ≠ 0) (R C : Finset (Fin n)) :
    patternSum q (missingRect R C)
      = 1 + ((q : ℚ) ^ n + (q : ℚ) ^ R.card * ((q : ℚ) ^ C.card) ^ 2 - (q : ℚ) ^ R.card
          - ((q : ℚ) ^ C.card) ^ 2) / ((q : ℚ) ^ n) ^ 2 := by
  classical
  unfold patternSum
  have hCn : C.card ≤ n := by simpa using Finset.card_le_univ C
  have hz : ((q : ℚ) ^ n) ^ 2 = (q : ℚ) ^ (2 * (n - C.card)) * ((q : ℚ) ^ C.card) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have hy : ((q : ℚ) ^ C.card) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  have hzz : (q : ℚ) ^ (2 * (n - C.card)) ≠ 0 := pow_ne_zero _ hq
  have hterm : ∀ S : Finset (Fin n),
      ((q : ℚ) - 1) ^ S.card / (q : ℚ) ^ (2 * (rowNeighbors (missingRect R C) S).card)
      = ((q : ℚ) - 1) ^ S.card / ((q : ℚ) ^ n) ^ 2
        + (if S ⊆ R then ((q : ℚ) - 1) ^ S.card
            * ((((q : ℚ) ^ C.card) ^ 2 - 1) / ((q : ℚ) ^ n) ^ 2) else 0)
        + (if S = ∅ then 1 - ((q : ℚ) ^ C.card) ^ 2 / ((q : ℚ) ^ n) ^ 2 else 0) := by
    intro S
    by_cases h0 : S = ∅
    · subst h0
      have : rowNeighbors (missingRect R C) (∅ : Finset (Fin n)) = ∅ := by
        simp [rowNeighbors]
      rw [this]
      simp only [Finset.card_empty, pow_zero, mul_zero, Finset.empty_subset, if_true]
      rw [hz]
      field_simp
      ring
    · by_cases hR : S ⊆ R
      · have hN : rowNeighbors (missingRect R C) S = Cᶜ := by
          ext j
          simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl]
          constructor
          · rintro ⟨i, hi, h | h⟩
            · exact absurd (hR hi) h
            · exact h
          · intro h
            obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty h0
            exact ⟨i, hi, Or.inr h⟩
        rw [hN, Finset.card_compl, Fintype.card_fin, if_pos hR, if_neg h0, hz]
        field_simp
        ring
      · have hN : rowNeighbors (missingRect R C) S = univ := by
          obtain ⟨i, hi, hiR⟩ := Finset.not_subset.1 hR
          ext j
          simp only [rowNeighbors, missingRect, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact ⟨i, hi, Or.inl hiR⟩
        have e : (q : ℚ) ^ (2 * n) = ((q : ℚ) ^ n) ^ 2 := by ring
        rw [hN, Finset.card_univ, Fintype.card_fin, if_neg hR, if_neg h0, e]
        simp
  have hall : ∑ S : Finset (Fin n), ((q : ℚ) - 1) ^ S.card = (q : ℚ) ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow ((q : ℚ) - 1) 1 (univ : Finset (Fin n))
    simpa using this
  have hsub : ∑ S ∈ R.powerset, ((q : ℚ) - 1) ^ S.card = (q : ℚ) ^ R.card := by
    have := Finset.sum_pow_mul_eq_add_pow ((q : ℚ) - 1) 1 R
    simpa using this
  have hfil : (univ.filter (fun S : Finset (Fin n) => S ⊆ R)) = R.powerset := by
    ext S; simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hall,
    ← Finset.sum_filter, hfil, ← Finset.sum_mul, hsub, Finset.sum_ite_eq' univ ∅]
  simp only [Finset.mem_univ, if_true]
  rw [hz]
  field_simp
  ring

theorem main_proof : ∀ (K : Type) [Field K] [Fintype K] (n : ℕ),
    (∀ E : Finset (Fin n × Fin n),
      score K E = (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n *
        patternSum (Fintype.card K) E ∧
      (score K (transposePattern E) ≤ score K E ↔
        patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E)) ∧
    (∀ R C : Finset (Fin n), R.Nonempty → C.Nonempty →
      (score K (transposePattern (missingRect R C)) ≤ score K (missingRect R C) ↔
        R.card ≤ C.card)) := by
  intro K _ _ n
  classical
  have hq1n : 1 < Fintype.card K := Fintype.one_lt_card
  have hq1 : (1 : ℚ) < (Fintype.card K : ℚ) := by exact_mod_cast hq1n
  have hq0 : (0 : ℚ) < (Fintype.card K : ℚ) := by linarith
  have hiff : ∀ E : Finset (Fin n × Fin n),
      (score K (transposePattern E) ≤ score K E ↔
        patternSum (Fintype.card K) (transposePattern E) ≤ patternSum (Fintype.card K) E) := by
    intro E
    have hcard : (transposePattern E).card = E.card := by
      unfold transposePattern; exact Finset.card_map _
    rw [score_eq, score_eq, hcard]
    have hc : (0 : ℚ) < (Fintype.card K : ℚ) ^ (2 * E.card) / (Fintype.card K : ℚ) ^ n := by
      positivity
    constructor
    · intro h; exact le_of_mul_le_mul_left h hc
    · intro h; exact mul_le_mul_of_nonneg_left h hc.le
  refine ⟨fun E => ⟨score_eq E, hiff E⟩, ?_⟩
  intro R C hR hC
  rw [hiff, transpose_missingRect, patternSum_missingRect _ hq0.ne' R C,
    patternSum_missingRect _ hq0.ne' C R]
  have hx : (1 : ℚ) < (Fintype.card K : ℚ) ^ R.card :=
    one_lt_pow₀ hq1 (Finset.card_ne_zero.2 hR)
  have hy : (1 : ℚ) < (Fintype.card K : ℚ) ^ C.card :=
    one_lt_pow₀ hq1 (Finset.card_ne_zero.2 hC)
  have hxy : (Fintype.card K : ℚ) ^ R.card ≤ (Fintype.card K : ℚ) ^ C.card
      ↔ R.card ≤ C.card := pow_le_pow_iff_right₀ hq1
  have hQ : (0 : ℚ) < ((Fintype.card K : ℚ) ^ n) ^ 2 := by positivity
  rw [← hxy, add_le_add_iff_left, div_le_div_iff_of_pos_right hQ]
  generalize (Fintype.card K : ℚ) ^ R.card = x at *
  generalize (Fintype.card K : ℚ) ^ C.card = y at *
  generalize (Fintype.card K : ℚ) ^ n = m at *
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (mul_pos (sub_pos.2 hc) (sub_pos.2 hx)) (sub_pos.2 hy)]
  · intro h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hx).le) (sub_pos.2 hy).le]

end OMA.P181255

theorem OMA.solution : type_of% @OMA.S_mo_181255.main := OMA.P181255.main_proof
