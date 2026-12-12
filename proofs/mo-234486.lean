import OMAStatements.S_mo_234486
import Mathlib

/-!
All claims are direct algebra. Conjugation and negative anti-automorphisms are
handled by associativity. Central twists compose by the explicit group law, and
the stated inverse makes the composite twist by the zero functional. For
matrices the trace twist changes the trace by the factor `1 + n c`, which gives
its inverse; for `n = 2` the negative transpose is conjugation by
`!![0,1;-1,0]` minus the trace. For `n ≥ 3`, if `-Xᵀ = U X V + (c tr X) 1`, then
on traceless matrices `X ↦ -Xᵀ` would be multiplicative, but
`E₀₁ E₁₂ = E₀₂` while `E₁₀ E₂₁ = 0`.
-/

open OMA.S_mo_234486 in
theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _
    have hcomp : ∀ (l₁ l₂ : A →ₗ[K] K) (X : A),
        centralTwist l₁ (centralTwist l₂ X) = centralTwist (l₁ + l₂ + l₁ 1 • l₂) X := by
      intro l₁ l₂ X
      simp only [centralTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul]
      module
    have h0 : ∀ X : A, centralTwist (0 : A →ₗ[K] K) X = X := by
      intro X
      simp only [centralTwist, LinearMap.zero_apply, zero_smul, add_zero]
    refine ⟨?_, ?_, ?_, hcomp, ?_, ?_⟩
    · intro U V hUV hVU
      have e : ∀ X Y : A, U * X * V * (U * Y * V) = U * (X * Y) * V := by
        intro X Y
        calc U * X * V * (U * Y * V) = U * X * (V * U) * Y * V := by simp only [mul_assoc]
          _ = U * (X * Y) * V := by rw [hVU, mul_one]; simp only [mul_assoc]
      refine ⟨fun X Y => ?_, ?_⟩
      · simp only [lieBr]
        rw [e, e, mul_sub, sub_mul]
      · refine Function.bijective_iff_has_inverse.mpr ⟨fun X => V * X * U, fun X => ?_, fun X => ?_⟩
        · show V * (U * X * V) * U = X
          rw [show V * (U * X * V) * U = (V * U) * X * (V * U) by simp only [mul_assoc], hVU,
            one_mul, mul_one]
        · show U * (V * X * U) * V = X
          rw [show U * (V * X * U) * V = (U * V) * X * (U * V) by simp only [mul_assoc], hUV,
            one_mul, mul_one]
    · intro τ hτmul hτ1 hτbij
      refine ⟨fun X Y => ?_, (Equiv.neg A).bijective.comp hτbij, ?_⟩
      · simp only [lieBr, map_sub, hτmul, neg_mul_neg]
        abel
      · intro _ h
        rw [hτ1] at h
        have h2 : (2 : A) = 0 := by
          calc (2 : A) = 1 + 1 := one_add_one_eq_two.symm
            _ = 1 + -1 := by rw [h]
            _ = 0 := add_neg_cancel 1
        have h3 : algebraMap K A 2 = algebraMap K A 0 := by rw [map_ofNat, map_zero, h2]
        exact two_ne_zero ((algebraMap K A).injective h3)
    · intro lam hlam hne
      have hinv1 : -(1 + lam 1)⁻¹ • lam + lam + (-(1 + lam 1)⁻¹ • lam) 1 • lam = 0 := by
        refine LinearMap.ext fun Y => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        linear_combination (-lam Y) * inv_mul_cancel₀ hne
      have hinv2 : lam + -(1 + lam 1)⁻¹ • lam + lam 1 • (-(1 + lam 1)⁻¹ • lam) = 0 := by
        refine LinearMap.ext fun Y => ?_
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        linear_combination (-lam Y) * inv_mul_cancel₀ hne
      have hl : ∀ X : A, centralTwist (-(1 + lam 1)⁻¹ • lam) (centralTwist lam X) = X := by
        intro X
        rw [hcomp, hinv1, h0]
      have hr : ∀ X : A, centralTwist lam (centralTwist (-(1 + lam 1)⁻¹ • lam) X) = X := by
        intro X
        rw [hcomp, hinv2, h0]
      refine ⟨fun X Y => ?_, fun X => ⟨hl X, hr X⟩,
        Function.bijective_iff_has_inverse.mpr ⟨_, hl, hr⟩⟩
      have hz : lam (lieBr X Y) = 0 := hlam X Y
      simp only [centralTwist]
      rw [hz, zero_smul, add_zero]
      simp only [lieBr, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    · intro hfull lam hlam
      have hz : ∀ a : A, lam a = 0 := by
        intro a
        obtain ⟨l, rfl⟩ := hfull a
        induction l with
        | nil => simp
        | cons p l ih => rw [List.map_cons, List.sum_cons, map_add, hlam, ih, add_zero]
      refine ⟨LinearMap.ext hz, fun X => ?_⟩
      simp only [centralTwist, hz, zero_smul, add_zero]
    · intro σ hσ
      refine ⟨fun X Y hX hY => ?_, fun U V X hU hV hX => ?_⟩
      · simp only [lieBr, map_sub, hσ, hX, hY, neg_mul_neg]
        abel
      · rw [hσ, hσ, hU, hV, hX]
        noncomm_ring
  · intro K _ _ n hn
    refine ⟨fun c hc => ?_, ?_, fun h3 U V c hUV hVU h => ?_⟩
    · have hcompT : ∀ (d e : K) (X : Matrix (Fin n) (Fin n) K),
          traceTwist d (traceTwist e X) = traceTwist (e + d * (1 + (n : K) * e)) X := by
        intro d e X
        simp only [traceTwist, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul]
        module
      have h0T : ∀ X : Matrix (Fin n) (Fin n) K, traceTwist 0 X = X := by
        intro X
        simp only [traceTwist, zero_mul, zero_smul, add_zero]
      have hd1 : c + -c * (1 + (n : K) * c)⁻¹ * (1 + (n : K) * c) = 0 := by
        linear_combination (-c) * inv_mul_cancel₀ hc
      have hd2 : -c * (1 + (n : K) * c)⁻¹ + c * (1 + (n : K) * (-c * (1 + (n : K) * c)⁻¹)) = 0 := by
        linear_combination (-c) * inv_mul_cancel₀ hc
      refine ⟨fun X Y => ?_, ?_, ?_⟩
      · have ht : (lieBr X Y).trace = 0 := by
          rw [lieBr, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
        simp only [traceTwist]
        rw [ht, mul_zero, zero_smul, add_zero]
        simp only [lieBr, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      · refine Function.bijective_iff_has_inverse.mpr
          ⟨traceTwist (-c * (1 + (n : K) * c)⁻¹), fun X => ?_, fun X => ?_⟩
        · rw [hcompT, hd1, h0T]
        · rw [hcompT, hd2, h0T]
      · constructor
        · intro hh
          have h1 := hh 1
          have h2 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
          simp only [traceTwist, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one, Matrix.trace_one, Fintype.card_fin] at h2
          have h4 : c * (n : K) = 0 := by linear_combination h2
          rcases mul_eq_zero.1 h4 with h5 | h5
          · exact h5
          · exact absurd h5 (Nat.cast_ne_zero.2 (by omega))
        · rintro rfl
          exact h0T
    · refine ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_, fun X => ?_⟩
      · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
        norm_num
      · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
        norm_num
      · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, X = !![a, b; c, d] :=
          ⟨X 0 0, X 0 1, X 1 0, X 1 1, Matrix.eta_fin_two X⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [traceTwist, Matrix.trace_fin_two_of]
    · have htr : ∀ X : Matrix (Fin n) (Fin n) K, (U * X * V).trace = X.trace := by
        intro X
        rw [Matrix.trace_mul_comm, ← mul_assoc, hVU, one_mul]
      have key : ∀ X : Matrix (Fin n) (Fin n) K, X.trace = 0 → U * X * V = -X.transpose := by
        intro X hX
        have hh := h X
        rw [traceTwist, htr, hX, mul_zero, zero_smul, add_zero] at hh
        exact hh.symm
      have hmul : ∀ X Y : Matrix (Fin n) (Fin n) K,
          U * (X * Y) * V = (U * X * V) * (U * Y * V) := by
        intro X Y
        calc U * (X * Y) * V = U * X * (V * U) * Y * V := by
              rw [hVU, mul_one]; simp only [mul_assoc]
          _ = (U * X * V) * (U * Y * V) := by simp only [mul_assoc]
      obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : Fin n, d.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
      have hab : a ≠ b := fun e => by rw [e] at ha; omega
      have hbd : b ≠ d := fun e => by rw [e] at hb; omega
      have had : a ≠ d := fun e => by rw [e] at ha; omega
      have e := hmul (Matrix.single a b (1 : K)) (Matrix.single b d 1)
      rw [Matrix.single_mul_single_same, mul_one, key _ (Matrix.trace_single_eq_of_ne _ _ _ had),
        key _ (Matrix.trace_single_eq_of_ne _ _ _ hab), key _ (Matrix.trace_single_eq_of_ne _ _ _ hbd),
        Matrix.transpose_single, Matrix.transpose_single, Matrix.transpose_single, neg_mul_neg,
        Matrix.single_mul_single_of_ne (h := had)] at e
      have e2 := congrFun (congrFun e d) a
      simp at e2
