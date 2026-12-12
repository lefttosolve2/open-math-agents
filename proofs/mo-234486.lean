import OMAStatements.S_mo_234486
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_234486

private lemma centralTwist_comp {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (lam₁ lam₂ : A →ₗ[K] K) (X : A) :
    centralTwist lam₁ (centralTwist lam₂ X) =
      centralTwist (lam₁ + lam₂ + lam₁ 1 • lam₂) X := by
  simp only [centralTwist, map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply, add_smul]
  rw [mul_comm (lam₂ X) (lam₁ 1)]
  simp only [add_assoc, add_left_comm]

private lemma map_sum_lieBr_zero {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (lam : A →ₗ[K] K) (hlam : ∀ X Y : A, lam (lieBr X Y) = 0) :
    ∀ l : List (A × A), lam (l.map fun p => lieBr p.1 p.2).sum = 0
  | [] => by simp
  | p :: ps => by
      simp [map_add, hlam p.1 p.2, map_sum_lieBr_zero lam hlam ps]

private lemma neg_transpose_two_eq {K : Type*} [CommRing K] :
    ∃ U V : Matrix (Fin 2) (Fin 2) K,
      U * V = 1 ∧ V * U = 1 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) K,
        -X.transpose = traceTwist (-1 : K) (U * X * V) := by
  let U : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
  let V : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  · intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [traceTwist, U, V, Matrix.neg_apply, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
       ring)

theorem OMA.solution : type_of% @OMA.S_mo_234486.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: General operator algebra Lie automorphisms
    intro K A _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (a) Inner conjugations
      intro U V hUV hVU
      refine ⟨?_, ?_⟩
      · intro X Y
        simp only [lieBr, mul_sub, sub_mul]
        have h1 : U * X * V * (U * Y * V) = U * (X * Y) * V := by
          calc U * X * V * (U * Y * V)
              = U * X * (V * U) * Y * V := by simp only [mul_assoc]
            _ = U * (X * Y) * V := by rw [hVU, mul_one]; simp only [mul_assoc]
        have h2 : U * Y * V * (U * X * V) = U * (Y * X) * V := by
          calc U * Y * V * (U * X * V)
              = U * Y * (V * U) * X * V := by simp only [mul_assoc]
            _ = U * (Y * X) * V := by rw [hVU, mul_one]; simp only [mul_assoc]
        rw [h1, h2]
      · refine ⟨?_, ?_⟩
        · intro X Y h
          have h' := congr_arg (fun Z => V * Z * U) h
          dsimp only at h'
          calc X = (V * U) * X * (V * U) := by rw [hVU, one_mul, mul_one]
            _ = V * (U * X * V) * U := by simp only [mul_assoc]
            _ = V * (U * Y * V) * U := h'
            _ = (V * U) * Y * (V * U) := by simp only [mul_assoc]
            _ = Y := by rw [hVU, one_mul, mul_one]
        · intro Y
          refine ⟨V * Y * U, ?_⟩
          calc U * (V * Y * U) * V = (U * V) * Y * (U * V) := by simp only [mul_assoc]
            _ = Y := by rw [hUV, one_mul, mul_one]
    · -- (b) Negative anti-automorphisms
      intro τ hτmul hτ1 hτbij
      refine ⟨?_, ?_, ?_⟩
      · intro X Y
        simp only [lieBr, map_sub, hτmul, neg_mul_neg, neg_sub]
      · refine ⟨?_, ?_⟩
        · intro X Y h
          exact hτbij.1 (neg_inj.mp h)
        · intro Y
          obtain ⟨X, hX⟩ := hτbij.2 (-Y)
          exact ⟨X, by dsimp only; rw [hX, neg_neg]⟩
      · intro hnt h1
        rw [hτ1] at h1
        have h2 : (2 : K) • (1 : A) = 0 := by
          rw [two_smul]
          have : (1 : A) + 1 = 0 := by
            have := congr_arg (fun z : A => z + 1) h1.symm
            simpa [neg_add_cancel] using this
          exact this
        have h10 : (1 : A) = 0 := by
          have := congr_arg (fun z : A => (2 : K)⁻¹ • z) h2
          simp [smul_smul] at this
        exact zero_ne_one h10.symm
    · -- (c) Central commutator-vanishing twists
      intro lam hlam hne
      let mu : A →ₗ[K] K := -(1 + lam 1)⁻¹ • lam
      have hcomm : ∀ X Y : A,
          lieBr (centralTwist lam X) (centralTwist lam Y) = centralTwist lam (lieBr X Y) := by
        intro X Y
        simp only [centralTwist, hlam X Y, zero_smul, add_zero]
        simp only [lieBr, mul_add, add_mul, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_add, one_mul, mul_one, smul_smul]
        rw [mul_comm (lam Y) (lam X)]
        have hswap : Y * X + lam Y • X + (lam X • Y + (lam X * lam Y) • (1 : A)) =
            Y * X + (lam X • Y + (lam Y • X + (lam X * lam Y) • (1 : A))) := by
          simp only [add_assoc, add_left_comm (lam Y • X) (lam X • Y)]
        rw [hswap, add_assoc (X * Y), add_sub_add_right_eq_sub]
      have hinv : ∀ X : A, centralTwist mu (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist mu X) = X := by
        intro X
        constructor
        · rw [centralTwist_comp]
          have hcoef : mu + lam + mu 1 • lam = 0 := by
            ext a
            simp only [mu, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
            field_simp [hne]
            ring
          simp [centralTwist, hcoef]
        · rw [centralTwist_comp]
          have hcoef : lam + mu + lam 1 • mu = 0 := by
            ext a
            simp only [mu, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
            field_simp [hne]
            ring
          simp [centralTwist, hcoef]
      refine ⟨hcomm, hinv, ?_⟩
      refine ⟨?_, ?_⟩
      · intro X Y h
        have h1 := congr_arg (centralTwist mu) h
        rw [(hinv X).1, (hinv Y).1] at h1
        exact h1
      · intro Y
        exact ⟨centralTwist mu Y, (hinv Y).2⟩
    · -- (d) Group composition law
      exact centralTwist_comp
    · -- (e) Collapse of central twists when every element is a finite sum of commutators
      intro hfull lam hlam
      have hlam0 : lam = 0 := by
        ext a
        obtain ⟨l, rfl⟩ := hfull a
        exact map_sum_lieBr_zero lam hlam l
      refine ⟨hlam0, ?_⟩
      intro X
      simp [centralTwist, hlam0]
    · -- (f) Antihermitian subalgebra invariance
      intro σ hσmul
      refine ⟨?_, ?_⟩
      · intro X Y hX hY
        simp only [lieBr, map_sub, hσmul, hX, hY, neg_mul_neg, neg_sub]
      · intro U V X hU hV hX
        simp only [hσmul, hU, hV, hX, mul_assoc, mul_neg, neg_mul]
  · -- Part 2: Finite-dimensional M_n(K) for every n ≥ 2
    intro K _ _ n hn
    refine ⟨?_, ?_, ?_⟩
    · -- (a) Trace twists on M_n(K)
      intro c hc
      let lam : Matrix (Fin n) (Fin n) K →ₗ[K] K := c • Matrix.traceLinearMap (Fin n) K K
      have hlam_eq : ∀ X, traceTwist c X = centralTwist lam X := by
        intro X
        simp [traceTwist, centralTwist, lam]
      have hlam_br : ∀ X Y, lam (lieBr X Y) = 0 := by
        intro X Y
        simp [lam, lieBr, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
      have hlam1 : 1 + lam 1 ≠ 0 := by
        have h1 : lam 1 = c * (n : K) := by
          simp [lam, Matrix.trace_one, Fintype.card_fin]
        rw [h1, mul_comm]
        exact hc
      have hcomm : ∀ X Y : Matrix (Fin n) (Fin n) K, lieBr (traceTwist c X) (traceTwist c Y) = traceTwist c (lieBr X Y) := by
        intro X Y
        simp only [hlam_eq]
        simp only [centralTwist, hlam_br X Y, zero_smul, add_zero]
        simp only [lieBr, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, mul_one, smul_smul]
        rw [mul_comm (lam Y) (lam X)]
        have hswap : Y * X + lam Y • X + (lam X • Y + (lam X * lam Y) • (1 : Matrix (Fin n) (Fin n) K)) =
            Y * X + (lam X • Y + (lam Y • X + (lam X * lam Y) • (1 : Matrix (Fin n) (Fin n) K))) := by
          simp only [add_assoc, add_left_comm (lam Y • X) (lam X • Y)]
        rw [hswap, add_assoc (X * Y), add_sub_add_right_eq_sub]
      let mu : Matrix (Fin n) (Fin n) K →ₗ[K] K := -(1 + lam 1)⁻¹ • lam
      have hinv : ∀ X, centralTwist mu (centralTwist lam X) = X ∧
          centralTwist lam (centralTwist mu X) = X := by
        intro X
        constructor
        · rw [centralTwist_comp]
          have hcoef : mu + lam + mu 1 • lam = 0 := by
            ext a
            simp only [mu, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
            field_simp [hlam1]
            ring
          simp [centralTwist, hcoef]
        · rw [centralTwist_comp]
          have hcoef : lam + mu + lam 1 • mu = 0 := by
            ext a
            simp only [mu, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
            field_simp [hlam1]
            ring
          simp [centralTwist, hcoef]
      refine ⟨hcomm, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro X Y h
          simp only [hlam_eq] at h
          have h1 := congr_arg (centralTwist mu) h
          rw [(hinv X).1, (hinv Y).1] at h1
          exact h1
        · intro Y
          refine ⟨centralTwist mu Y, ?_⟩
          rw [hlam_eq, (hinv Y).2]
      · constructor
        · intro hid
          have h1 := hid (1 : Matrix (Fin n) (Fin n) K)
          have h00 := congr_fun (congr_fun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
          simp only [traceTwist, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.trace_one, Fintype.card_fin, ↓reduceIte, smul_eq_mul, mul_one,
            add_eq_left] at h00
          exact (mul_eq_zero.mp h00).resolve_right (Nat.cast_ne_zero.mpr (by omega))
        · intro hc0 X
          simp [traceTwist, hc0]
    · -- (b) n = 2: negative transpose is inner conjugation times trace twist
      exact neg_transpose_two_eq
    · -- (c) n ≥ 3: negative transpose is genuinely outer
      intro hn3 U V c hUV hVU hall
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      -- Step 1: Evaluate at X = 1 to obtain 2 + c * n = 0
      have h1 := hall 1
      have h1_00 := congr_fun (congr_fun h1 i0) i0
      simp only [traceTwist, Matrix.transpose_one, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, mul_one, hUV, Matrix.trace_one, Fintype.card_fin,
        ↓reduceIte, smul_eq_mul] at h1_00
      -- Step 2: Evaluate at H = E_{00} - E_{11} and H^2 = E_{00} + E_{11}
      let H : Matrix (Fin n) (Fin n) K := Matrix.single i0 i0 1 - Matrix.single i1 i1 1
      have hHt : H.transpose = H := by
        simp [H, Matrix.transpose_sub, Matrix.transpose_single]
      have hHtr : H.trace = 0 := by
        simp [H, Matrix.trace, Matrix.single_apply]
      have hUHV : U * H * V = -H := by
        have hH := hall H
        have htrUHV : (U * H * V).trace = 0 := by
          rw [Matrix.trace_mul_comm (U * H) V, ← Matrix.mul_assoc, hVU, one_mul, hHtr]
        rw [hHt, traceTwist, htrUHV, mul_zero, zero_smul, add_zero] at hH
        exact hH.symm
      have hHH : H * H = Matrix.single i0 i0 1 + Matrix.single i1 i1 1 := by
        have hm1 : Matrix.single i0 i0 (1 : K) * Matrix.single i1 i1 1 = 0 :=
          Matrix.single_mul_single_of_ne _ _ _ _ h01 _
        have hm2 : Matrix.single i1 i1 (1 : K) * Matrix.single i0 i0 1 = 0 :=
          Matrix.single_mul_single_of_ne _ _ _ _ h01.symm _
        simp only [H, sub_mul, mul_sub, Matrix.single_mul_single_same, hm1, hm2,
          mul_one, sub_zero, zero_sub, sub_neg_eq_add]
      have hHHt : (H * H).transpose = H * H := by
        rw [hHH]
        simp [Matrix.transpose_add, Matrix.transpose_single]
      have hHHtr : (H * H).trace = 2 := by
        rw [hHH, Matrix.trace_add]
        simp [Matrix.trace, one_add_one_eq_two]
      have hUHHV : U * (H * H) * V = H * H := by
        calc U * (H * H) * V = U * H * (V * U) * H * V := by rw [hVU, mul_one]; simp only [mul_assoc]
          _ = (U * H * V) * (U * H * V) := by simp only [mul_assoc]
          _ = (-H) * (-H) := by rw [hUHV]
          _ = H * H := by rw [neg_mul_neg]
      have h2 := hall (H * H)
      rw [hHHt, traceTwist, hUHHV, hHHtr] at h2
      have h2_22 := congr_fun (congr_fun h2 i2) i2
      rw [hHH] at h2_22
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.single_apply, smul_eq_mul, ↓reduceIte, h02, h12, and_self, add_zero, zero_add,
        neg_zero, mul_one] at h2_22
      have hc0 : c = 0 := (mul_eq_zero.mp h2_22.symm).resolve_right two_ne_zero
      rw [hc0, zero_mul, add_zero] at h1_00
      have h2zero : (2 : K) = 0 := by
        rw [← one_add_one_eq_two]
        exact eq_neg_iff_add_eq_zero.mp h1_00.symm
      exact two_ne_zero h2zero
