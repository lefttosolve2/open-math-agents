import OMAStatements.S_mo_108732
import Mathlib

open OMA.S_mo_108732

theorem OMA.part1 : ∀ {K A L : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
      [AddCommGroup L] [Module K L]
      (τ : A →ₗ[K] A) (ρ : L → A),
      (∀ a : A, τ (τ a) = a) →
      (∀ a b : A, τ (a * b) = τ b * τ a) →
      (∀ x : L, τ (ρ x) = -ρ x) →
      (∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x) ∧
      IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) ∧
      (∀ φ : L →ₗ[K] A,
        ∃! p : (L →ₗ[K] A) × (L →ₗ[K] A),
          (∀ x, τ (p.1 x) = p.1 x) ∧
          (∀ x, τ (p.2 x) = -p.2 x) ∧
          ∀ x, φ x = p.1 x + p.2 x) := by
  intro K A L _ _ _ _ _ _ τ ρ hinv hanti hskew
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    rw [map_sub, hanti, hanti, hskew]
    noncomm_ring
  · constructor
    · rw [Submodule.disjoint_def]
      intro a h1 h2
      rw [LinearMap.mem_ker] at h1 h2
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, sub_eq_zero] at h1 h2
      have : (2:K) • a = 0 := by rw [two_smul]; rw [h1] at h2; exact h2
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    · rw [codisjoint_iff, eq_top_iff]
      intro a _
      have ha : a = (2:K)⁻¹ • (a + τ a) + (2:K)⁻¹ • (a - τ a) := by module
      rw [ha]
      apply Submodule.add_mem_sup
      · rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, map_smul, map_add, hinv, Module.End.one_apply]
        module
      · rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, map_smul, map_sub, hinv, Module.End.one_apply]
        module
  · intro φ
    refine ⟨((2:K)⁻¹ • (φ + τ ∘ₗ φ), (2:K)⁻¹ • (φ - τ ∘ₗ φ)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul, map_add, hinv]
      module
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub, hinv]
      module
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      module
    · rintro ⟨q1, q2⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have e1 : ∀ x, q1 x = (2:K)⁻¹ • (φ x + τ (φ x)) := by
        intro x; rw [h3 x, map_add, h1, h2]; module
      have e2 : ∀ x, q2 x = (2:K)⁻¹ • (φ x - τ (φ x)) := by
        intro x; rw [h3 x, map_add, h1, h2]; module
      refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
      · simp only [e1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply]
      · simp only [e2, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply]

theorem OMA.part2 : ∀ {K S : Type*} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
      (σ : S → S),
      (∀ i : S, σ (σ i) = i) →
      let M := signedPermMat K σ
      let Palt := (2 : K)⁻¹ • ((1 : Matrix S S K) - M)
      let Psym := (2 : K)⁻¹ • ((1 : Matrix S S K) + M)
      let nFix := (Finset.univ.filter fun i : S => σ i = i).card
      let nMov := (Finset.univ.filter fun i : S => σ i ≠ i).card
      M * M = 1 ∧
      Palt * Palt = Palt ∧ Psym * Psym = Psym ∧
      Palt * Psym = 0 ∧ Psym * Palt = 0 ∧ Palt + Psym = 1 ∧
      Even nMov ∧
      Palt.trace = ((nFix + nMov / 2 : ℕ) : K) ∧
      Psym.trace = ((nMov / 2 : ℕ) : K) ∧
      (nFix + nMov / 2) + nMov / 2 = Fintype.card S ∧
      ((Psym = 0 ↔ ∀ i : S, σ i = i) ∧ (nMov / 2 = 0 ↔ ∀ i : S, σ i = i)) := by
  intro K S _ _ _ _ σ hσ M Palt Psym nFix nMov
  have hMM : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp [M, signedPermMat, hσ]
      · have h' : ¬ j = i := fun e => h e.symm
        simp [M, signedPermMat, hσ, h, h', Matrix.one_apply]
    · intro k _ hk; simp [M, signedPermMat, hk]
    · simp
  have hcard : nFix + nMov = Fintype.card S := by
    simp only [nFix, nMov]
    rw [Finset.card_filter_add_card_filter_not]; rfl
  have hEven : Even nMov := by
    let f : Equiv.Perm S := Function.Involutive.toPerm σ hσ
    have hf : f ^ 2 = 1 := by
      ext x; simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; exact hσ x
    have h2 := Equiv.Perm.two_dvd_card_support hf
    have : f.support.card = nMov := by
      simp only [nMov]; congr 1
    rw [this] at h2
    exact even_iff_two_dvd.mpr h2
  obtain ⟨m, hm⟩ := hEven
  have hm2 : nMov / 2 = m := by omega
  have htrM : M.trace = -(nFix : K) := by
    simp [M, nFix, Matrix.trace, signedPermMat, Finset.sum_ite, eq_comm]
  have hcardK : (Fintype.card S : K) = nFix + 2 * m := by
    rw [← hcard, hm]; push_cast; ring
  refine ⟨hMM, ?_, ?_, ?_, ?_, ?_, ⟨m, hm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Palt, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hMM, smul_smul]
    module
  · simp only [Psym, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hMM, smul_smul]
    module
  · simp only [Palt, Psym, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hMM, smul_smul]
    module
  · simp only [Palt, Psym, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hMM, smul_smul]
    module
  · simp only [Palt, Psym]
    module
  · simp only [Palt, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrM, hcardK, hm2, smul_eq_mul]
    push_cast; ring
  · simp only [Psym, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrM, hcardK, hm2, smul_eq_mul]
    push_cast; ring
  · omega
  · constructor
    · intro h i
      by_contra hne
      have := congrFun (congrFun h i) i
      have hne' : ¬ i = σ i := fun e => hne e.symm
      simp [Psym, M, signedPermMat, Matrix.one_apply, hne'] at this
    · intro h
      have hM : M = -1 := by
        ext i j
        simp [M, signedPermMat, Matrix.one_apply, h, eq_comm]
        split_ifs <;> simp
      simp [Psym, hM]
  · rw [hm2]
    constructor
    · intro h0 i
      have h1 : nMov = 0 := by omega
      simp only [nMov, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
      simpa using h1 (Finset.mem_univ i)
    · intro h
      have h1 : nMov = 0 := by
        simp only [nMov, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        simp [h]
      omega

theorem OMA.part3 : ∀ {K : Type*} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∀ X Y Z : Matrix (Fin n) (Fin n) K,
        isTraceless (slBracket X Y) ∧
        isTraceless (slJordan X Y) ∧
        slBracket Y X = -slBracket X Y ∧
        slJordan Y X = slJordan X Y ∧
        slBracket Z (slBracket X Y) = slBracket (slBracket Z X) Y + slBracket X (slBracket Z Y) ∧
        slBracket Z (slJordan X Y) = slJordan (slBracket Z X) Y + slJordan X (slBracket Z Y) ∧
        (slBracket X Y * Z).trace = -(Y * slBracket X Z).trace ∧
        (isTraceless Y → isTraceless Z → (slJordan X Y * Z).trace = (Y * slJordan X Z).trace)) ∧
      (∃ X Y : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ isTraceless Y ∧ slBracket X Y ≠ 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) K,
        isTraceless X → isTraceless Y → slJordan X Y = 0) ∧
      (3 ≤ n → ∃ X : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ slJordan X X ≠ 0) := by
  intro K _ _ n hn
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcyc : ∀ A B C : Matrix (Fin n) (Fin n) K, (A * (B * C)).trace = (C * (A * B)).trace := by
    intro A B C; rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isTraceless, slBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
    · simp only [isTraceless, slJordan, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_mul_comm Y X]
      field_simp
      ring
    · simp only [slBracket, neg_sub]
    · simp only [slJordan, Matrix.trace_mul_comm Y X, add_comm (Y * X)]
    · simp only [slBracket]
      noncomm_ring
    · have h : ((Z * X - X * Z) * Y).trace + (X * (Z * Y - Y * Z)).trace = 0 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
        rw [hcyc Z X Y, hcyc Y Z X, hcyc X Y Z, hcyc Z X Y]
        ring
      simp only [slBracket, slJordan, smul_smul]
      set c1 := 2 / (n:K) * ((Z * X - X * Z) * Y).trace
      set c2 := 2 / (n:K) * (X * (Z * Y - Y * Z)).trace
      set c0 := 2 / (n:K) * (X * Y).trace
      have hc : c2 = -c1 := by
        have : c1 + c2 = 0 := by simp only [c1, c2]; rw [← mul_add, h, mul_zero]
        linear_combination this
      have e0 : Z * (c0 • (1 : Matrix (Fin n) (Fin n) K)) = (c0 • (1 : Matrix (Fin n) (Fin n) K)) * Z := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hc, neg_smul, Matrix.mul_sub, Matrix.sub_mul, e0]
      noncomm_ring
    · simp only [slBracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
      simp only [hcyc Y Z X, hcyc Z X Y, hcyc Z Y X, hcyc X Z Y]
      ring
    · intro hY hZ
      simp only [isTraceless] at hY hZ
      simp only [slJordan, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.trace_smul, hY, hZ, smul_zero, Matrix.mul_assoc]
      simp only [hcyc Y Z X, hcyc Z X Y, hcyc Z Y X, hcyc X Z Y]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 1 then (1:K) else 0,
      Matrix.of fun i j => if i = 1 ∧ j = 0 then (1:K) else 0, ?_, ?_, ?_⟩
    · simp [isTraceless, Matrix.trace]
    · simp [isTraceless, Matrix.trace]
    · intro h
      have := congrFun (congrFun h 0) 0
      simp [slBracket, Matrix.mul_apply] at this
  · intro X Y hX hY
    simp only [isTraceless, Matrix.trace_fin_two] at hX hY
    have h2 : (2 / ((2:ℕ):K)) = 1 := by norm_num
    have hX' : X 1 1 = -X 0 0 := by linear_combination hX
    have hY' : Y 1 1 = -Y 0 0 := by linear_combination hY
    simp only [slJordan, h2, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.one_apply, hX', hY'] <;> ring
  · intro h3
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    let d : Fin (m + 3) → K := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    refine ⟨Matrix.diagonal d, ?_, ?_⟩
    · simp [isTraceless, Matrix.trace_diagonal, Fin.sum_univ_succ, d]
    · intro h
      have := congrFun (congrFun h ⟨2, by omega⟩) ⟨2, by omega⟩
      have htr : (Matrix.diagonal d * Matrix.diagonal d).trace = 2 := by
        simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_succ, d]
        norm_num
      simp only [slJordan, htr] at this
      simp [Matrix.diagonal_mul_diagonal, d, Matrix.one_apply] at this
      exact absurd this (by exact_mod_cast (show m + 3 ≠ 0 by omega))

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  exact ⟨@OMA.part1, @OMA.part2, @OMA.part3⟩
