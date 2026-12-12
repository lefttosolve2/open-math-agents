import OMAStatements.S_mo_234486
import Mathlib

open OMA.S_mo_234486
theorem OMA.lie_shift {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (X Y : A) (a b : K) :
    lieBr (X + a • (1:A)) (Y + b • (1:A)) = lieBr X Y := by
  simp only [lieBr, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm a b]
  abel

theorem OMA.part1 {A : Type*} [Ring A] (U V : A) (hUV : U * V = 1) (hVU : V * U = 1) :
    (∀ X Y : A, lieBr (U * X * V) (U * Y * V) = U * lieBr X Y * V) ∧
        Function.Bijective (fun X : A => U * X * V) := by
  refine ⟨fun X Y => ?_, ?_⟩
  · simp only [lieBr]
    have h1 : U * X * V * (U * Y * V) = U * (X * Y) * V := by
      calc U * X * V * (U * Y * V) = U * X * (V * U) * Y * V := by simp only [mul_assoc]
        _ = U * (X * Y) * V := by rw [hVU]; simp only [mul_one, mul_assoc]
    have h2 : U * Y * V * (U * X * V) = U * (Y * X) * V := by
      calc U * Y * V * (U * X * V) = U * Y * (V * U) * X * V := by simp only [mul_assoc]
        _ = U * (Y * X) * V := by rw [hVU]; simp only [mul_one, mul_assoc]
    rw [h1, h2, mul_sub, sub_mul]
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun X => V * X * U, fun X => ?_, fun X => ?_⟩
    · show V * (U * X * V) * U = X
      calc V * (U * X * V) * U = (V * U) * X * (V * U) := by simp only [mul_assoc]
        _ = X := by rw [hVU]; simp
    · show U * (V * X * U) * V = X
      calc U * (V * X * U) * V = (U * V) * X * (U * V) := by simp only [mul_assoc]
        _ = X := by rw [hUV]; simp

theorem OMA.part2 {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] (τ : A →+ A)
    (hτ : ∀ X Y : A, τ (X * Y) = τ Y * τ X) (h1 : τ 1 = 1) (hb : Function.Bijective τ) :
        (∀ X Y : A, lieBr (-τ X) (-τ Y) = -τ (lieBr X Y)) ∧
        Function.Bijective (fun X : A => -τ X) ∧
        (Nontrivial A → -τ 1 ≠ (1 : A)) := by
  refine ⟨fun X Y => ?_, ?_, fun hN => ?_⟩
  · simp only [lieBr, map_sub, hτ, neg_mul_neg, neg_sub]
  · exact (Equiv.neg A).bijective.comp hb
  · rw [h1]
    intro h
    have h2 : (2 : K) • (1 : A) = 0 := by
      rw [two_smul]
      calc (1:A) + 1 = -1 + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    have : (1 : A) = 0 := by
      calc (1 : A) = ((2:K)⁻¹ * 2) • (1:A) := by rw [inv_mul_cancel₀ (two_ne_zero)]; simp
        _ = 0 := by rw [mul_smul, h2, smul_zero]
    exact one_ne_zero this

theorem OMA.part3 {K A : Type*} [Field K] [Ring A] [Algebra K A] (lam : A →ₗ[K] K)
    (hl : ∀ X Y : A, lam (lieBr X Y) = 0) (hne : 1 + lam 1 ≠ 0) :
        (∀ X Y : A,
          lieBr (centralTwist lam X) (centralTwist lam Y) =
            centralTwist lam (lieBr X Y)) ∧
        (∀ X : A,
          centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X) ∧
        Function.Bijective (centralTwist lam) := by
  have inv : ∀ X : A,
          centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X := by
    intro X
    have hz : ∀ t : K, t = 0 → X + t • (1:A) = X := fun t ht => by rw [ht, zero_smul, add_zero]
    constructor
    · simp only [centralTwist, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [add_assoc, ← add_smul]
      apply hz
      field_simp; ring
    · simp only [centralTwist, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [add_assoc, ← add_smul]
      apply hz
      field_simp; ring
  refine ⟨fun X Y => ?_, inv, ?_⟩
  · rw [centralTwist, centralTwist, OMA.lie_shift, centralTwist, hl, zero_smul, add_zero]
  · rw [Function.bijective_iff_has_inverse]
    exact ⟨_, fun X => (inv X).1, fun X => (inv X).2⟩

theorem OMA.part4 {K A : Type*} [Field K] [Ring A] [Algebra K A] (lam₁ lam₂ : A →ₗ[K] K) (X : A) :
        centralTwist lam₁ (centralTwist lam₂ X) =
          centralTwist (lam₁ + lam₂ + lam₁ 1 • lam₂) X := by
  simp only [centralTwist, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, add_smul, mul_smul]
  rw [smul_comm (lam₂ X) (lam₁ 1)]
  abel

theorem OMA.part5 {K A : Type*} [Field K] [Ring A] [Algebra K A] :
      ((∀ a : A, ∃ l : List (A × A), a = (l.map fun p => lieBr p.1 p.2).sum) →
        ∀ (lam : A →ₗ[K] K),
          (∀ X Y : A, lam (lieBr X Y) = 0) →
          lam = 0 ∧ ∀ X : A, centralTwist lam X = X) := by
  intro hall lam hlam
  have h0 : ∀ a, lam a = 0 := by
    intro a
    obtain ⟨l, rfl⟩ := hall a
    induction l with
    | nil => simp
    | cons p l ih => simp [List.map_cons, List.sum_cons, map_add, hlam, ih]
  exact ⟨LinearMap.ext fun x => by simp [h0], fun X => by simp [centralTwist, h0]⟩

theorem OMA.part6 {A : Type*} [Ring A] (σ : A →+ A)
        (hσ : ∀ X Y : A, σ (X * Y) = σ Y * σ X) :
        (∀ X Y : A, σ X = -X → σ Y = -Y → σ (lieBr X Y) = -lieBr X Y) ∧
        (∀ U V X : A, σ U = V → σ V = U → σ X = -X → σ (U * X * V) = -(U * X * V)) := by
  refine ⟨fun X Y hX hY => ?_, fun U V X hU hV hX => ?_⟩
  · simp only [lieBr, map_sub, hσ, hX, hY, neg_mul_neg, neg_sub]
  · rw [hσ, hσ, hU, hV, hX]; simp [mul_assoc]

theorem OMA.tt_comp {K : Type*} [Field K] {n : ℕ} (c d : K) (X : Matrix (Fin n) (Fin n) K) :
    traceTwist d (traceTwist c X) = traceTwist (c + d + d * c * n) X := by
  simp only [traceTwist, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem OMA.tt_zero {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    traceTwist (0:K) X = X := by
  simp [traceTwist]

theorem OMA.partM1 {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) (c : K) (hc : 1 + (n : K) * c ≠ 0) :
        (∀ X Y : Matrix (Fin n) (Fin n) K,
          lieBr (traceTwist c X) (traceTwist c Y) = traceTwist c (lieBr X Y)) ∧
        Function.Bijective (traceTwist c (n := n)) ∧
        ((∀ X : Matrix (Fin n) (Fin n) K, traceTwist c X = X) ↔ c = 0) := by
  refine ⟨fun X Y => ?_, ?_, ?_⟩
  · rw [traceTwist, traceTwist, OMA.lie_shift, traceTwist, lieBr, Matrix.trace_sub,
      Matrix.trace_mul_comm X Y, sub_self, mul_zero, zero_smul, add_zero]
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨traceTwist (-c / (1 + n * c)), fun X => ?_, fun X => ?_⟩
    · show traceTwist _ (traceTwist c X) = X
      rw [OMA.tt_comp]
      have : c + -c / (1 + n * c) + -c / (1 + n * c) * c * n = 0 := by
        have key := div_mul_cancel₀ (-c) hc
        linear_combination key
      rw [this, OMA.tt_zero]
    · show traceTwist c (traceTwist _ X) = X
      rw [OMA.tt_comp]
      have : -c / (1 + n * c) + c + c * (-c / (1 + n * c)) * n = 0 := by
        have key := div_mul_cancel₀ (-c) hc
        linear_combination key
      rw [this, OMA.tt_zero]
  · constructor
    · intro h
      have h1 := congrFun (congrFun (h 1) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [traceTwist] at h1
      have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rcases h1 with h1 | h1
      · exact h1
      · omega
    · rintro rfl X
      exact OMA.tt_zero X

theorem OMA.partM2 {K : Type*} [Field K] :
      (∃ U V : Matrix (Fin 2) (Fin 2) K,
        U * V = 1 ∧ V * U = 1 ∧
        ∀ X : Matrix (Fin 2) (Fin 2) K,
          -X.transpose = traceTwist (-1 : K) (U * X * V)) := by
  refine ⟨!![0,1;-1,0], !![0,-1;1,0], ?_, ?_, fun X => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.eta_fin_two X]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceTwist, Matrix.trace_fin_two]

theorem OMA.partM3 {K : Type*} [Field K] (n : ℕ) (h3 : 3 ≤ n) :
        ∀ (U V : Matrix (Fin n) (Fin n) K) (c : K),
          U * V = 1 → V * U = 1 →
          ¬ (∀ X : Matrix (Fin n) (Fin n) K, -X.transpose = traceTwist c (U * X * V)) := by
  intro U V c hUV hVU H
  have key : ∀ i j : Fin n, i ≠ j → U * Matrix.single i j (1:K) * V = -Matrix.single j i 1 := by
    intro i j hij
    have h := H (Matrix.single i j 1)
    have htr : (U * Matrix.single i j (1:K) * V).trace = 0 := by
      rw [Matrix.trace_mul_cycle, hVU, Matrix.one_mul, Matrix.trace_single_eq_of_ne _ _ _ hij]
    rw [traceTwist, htr, mul_zero, zero_smul, add_zero, Matrix.transpose_single] at h
    exact h.symm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have e : Matrix.single i0 i2 (1:K) = Matrix.single i0 i1 1 * Matrix.single i1 i2 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have hprod : U * Matrix.single i0 i2 (1:K) * V
      = (U * Matrix.single i0 i1 1 * V) * (U * Matrix.single i1 i2 1 * V) := by
    rw [e]
    calc U * (Matrix.single i0 i1 (1:K) * Matrix.single i1 i2 1) * V
        = U * Matrix.single i0 i1 (1:K) * (V * U) * Matrix.single i1 i2 1 * V := by
          rw [hVU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hz : Matrix.single i1 i0 (1:K) * Matrix.single i2 i1 1 = 0 := by
    first
    | exact Matrix.single_mul_single_of_ne _ _ _ h02 _
    | simp [h02]
  rw [key _ _ h02, key _ _ h01, key _ _ h12, neg_mul_neg, hz] at hprod
  have := congrFun (congrFun hprod i2) i0
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  refine ⟨fun {K A} _ _ _ _ => ⟨fun U V hUV hVU => OMA.part1 U V hUV hVU,
      fun τ hτ h1 hb => OMA.part2 (K := K) τ hτ h1 hb,
      fun lam hl hne => OMA.part3 lam hl hne,
      fun lam₁ lam₂ X => OMA.part4 lam₁ lam₂ X,
      OMA.part5,
      fun σ hσ => OMA.part6 σ hσ⟩, ?_⟩
  intro K _ _ n hn
  exact ⟨fun c hc => OMA.partM1 n hn c hc, OMA.partM2, fun h3 => OMA.partM3 n h3⟩
