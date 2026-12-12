import OMAStatements.S_mo_108732
import Mathlib

open OMA.S_mo_108732 in
theorem OMA.W2659.p1.{u1,u2,u3} {K : Type u1} {A : Type u2} {L : Type u3} [Field K] [CharZero K] [Ring A] [Algebra K A]
      [AddCommGroup L] [Module K L]
      (τ : A →ₗ[K] A) (ρ : L → A)
      (h1 : ∀ a : A, τ (τ a) = a)
      (h2 : ∀ a b : A, τ (a * b) = τ b * τ a)
      (h3 : ∀ x : L, τ (ρ x) = -ρ x) :
      (∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x) ∧
      IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) ∧
      (∀ φ : L →ₗ[K] A,
        ∃! p : (L →ₗ[K] A) × (L →ₗ[K] A),
          (∀ x, τ (p.1 x) = p.1 x) ∧
          (∀ x, τ (p.2 x) = -p.2 x) ∧
          ∀ x, φ x = p.1 x + p.2 x) := by
  have two : (2:K) ≠ 0 := two_ne_zero
  have key : ∀ a b : A, a + a = b + b → a = b := by
    intro a b h
    have h' : (2:K) • a = (2:K) • b := by rw [two_smul, two_smul, h]
    exact smul_right_injective A two h'
  have half : ∀ a : A, (2:K)⁻¹ • a + (2:K)⁻¹ • a = a := by
    intro a
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ two, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    rw [map_sub, h2, h2, h3]
    noncomm_ring
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      rw [LinearMap.mem_ker] at hx hx'
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply] at hx hx'
      apply key
      rw [add_zero]
      have e1 : τ x = x := sub_eq_zero.mp hx
      rw [e1] at hx'
      exact hx'
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro a
      rw [Submodule.mem_sup]
      refine ⟨(2:K)⁻¹ • (a + τ a), ?_, (2:K)⁻¹ • (a - τ a), ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_smul, map_add, h1]
        refine smul_eq_zero_of_right _ ?_
        abel
      · rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, Module.End.one_apply, map_smul, map_sub, h1]
        refine smul_eq_zero_of_right _ ?_
        abel
      · rw [← smul_add]
        have : a + τ a + (a - τ a) = a + a := by abel
        rw [this, smul_add, half]
  · intro φ
    refine ⟨((2:K)⁻¹ • (φ + τ ∘ₗ φ), (2:K)⁻¹ • (φ - τ ∘ₗ φ)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul, map_add, h1]
      rw [add_comm]
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub, h1]
      rw [← smul_neg, neg_sub]
    · intro x
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [← smul_add]
      have : φ x + τ (φ x) + (φ x - τ (φ x)) = φ x + φ x := by abel
      rw [this, smul_add, half]
    · rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
      simp only at hp hq hpq
      have e : ∀ x, τ (φ x) = p x - q x := by
        intro x
        rw [hpq, map_add, hp, hq]; abel
      apply Prod.ext
      · apply LinearMap.ext
        intro x
        simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply]
        rw [e, hpq]
        have : p x + q x + (p x - q x) = p x + p x := by abel
        rw [this, smul_add, half]
      · apply LinearMap.ext
        intro x
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply]
        rw [e, hpq]
        have : p x + q x - (p x - q x) = q x + q x := by abel
        rw [this, smul_add, half]

open OMA.S_mo_108732 in
theorem OMA.W2659.p2.{u1,u2} {K : Type u1} {S : Type u2} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
      (σ : S → S)
      (hσ : ∀ i : S, σ (σ i) = i) :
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
  intro M Palt Psym nFix nMov
  have two : (2:K) ≠ 0 := two_ne_zero
  have hM : M * M = 1 := by
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [M, signedPermMat, hσ, Matrix.one_apply, eq_comm]
    · intro j _ hj
      simp [M, signedPermMat, hj]
    · simp
  have q : (2:K)⁻¹ * (2:K)⁻¹ * 2 = (2:K)⁻¹ := by field_simp
  have a1 : (1 - M) * (1 - M) = (2:K) • (1 - M) := by
    rw [two_smul]; simp only [mul_sub, sub_mul, hM, mul_one, one_mul]; abel
  have a2 : (1 + M) * (1 + M) = (2:K) • (1 + M) := by
    rw [two_smul]; simp only [mul_add, add_mul, hM, mul_one, one_mul]; abel
  have a3 : (1 - M) * (1 + M) = 0 := by
    simp only [mul_add, sub_mul, hM, mul_one, one_mul]; abel
  have a4 : (1 + M) * (1 - M) = 0 := by
    simp only [mul_sub, add_mul, hM, mul_one, one_mul]; abel
  have hEven : Even nMov := by
    have hinv : Function.Involutive σ := hσ
    have h2 : (hinv.toPerm σ) ^ 2 = 1 := by
      ext x; simp [pow_two, hσ]
    have := Equiv.Perm.two_dvd_card_support h2
    have e : (hinv.toPerm σ).support = Finset.univ.filter fun i : S => σ i ≠ i := by
      ext x; simp
    rw [e] at this
    exact even_iff_two_dvd.mpr this
  have hcard : nFix + nMov = Fintype.card S := by
    simp only [nFix, nMov]
    rw [Finset.card_filter_add_card_filter_not]; rfl
  have hMov : nMov = 2 * (nMov / 2) := by
    obtain ⟨r, hr⟩ := hEven; omega
  have htr : M.trace = -(nFix : K) := by
    simp [M, Matrix.trace, signedPermMat, Finset.sum_ite, nFix, eq_comm]
  have hall : (nMov / 2 = 0 ↔ ∀ i : S, σ i = i) := by
    constructor
    · intro h
      have h0 : nMov = 0 := by omega
      intro i
      by_contra hi
      have : i ∈ (Finset.univ.filter fun i : S => σ i ≠ i) := by simp [hi]
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    · intro h
      have : nMov = 0 := by
        simp only [nMov]; rw [Finset.card_eq_zero]; simp [h]
      omega
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_, hEven, ?_, ?_, ?_, ?_, hall⟩
  · simp only [Palt]
    rw [smul_mul_smul_comm, a1, smul_smul, q]
  · simp only [Psym]
    rw [smul_mul_smul_comm, a2, smul_smul, q]
  · simp only [Palt, Psym]
    rw [smul_mul_smul_comm, a3, smul_zero]
  · simp only [Palt, Psym]
    rw [smul_mul_smul_comm, a4, smul_zero]
  · simp only [Palt, Psym]
    rw [← smul_add]
    have : (1 - M + (1 + M)) = (2:K) • (1 : Matrix S S K) := by rw [two_smul]; abel
    rw [this, smul_smul, inv_mul_cancel₀ two, one_smul]
  · simp only [Palt]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr, ← hcard, smul_eq_mul]
    have : ((nMov : ℕ) : K) = 2 * ((nMov / 2 : ℕ) : K) := by
      conv_lhs => rw [hMov]
      push_cast; ring
    push_cast
    rw [this]
    field_simp
    ring
  · simp only [Psym]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htr, ← hcard, smul_eq_mul]
    have : ((nMov : ℕ) : K) = 2 * ((nMov / 2 : ℕ) : K) := by
      conv_lhs => rw [hMov]
      push_cast; ring
    push_cast
    rw [this]
    field_simp
    ring
  · omega
  · constructor
    · intro h i
      have h' := congr_fun (congr_fun h i) (σ i)
      simp only [Psym, Matrix.smul_apply, Matrix.add_apply, M, signedPermMat, Matrix.one_apply,
        Matrix.zero_apply, if_true, smul_eq_mul] at h'
      by_contra hi
      rw [if_neg (fun e => hi e.symm)] at h'
      simp at h'
    · intro h
      have : M = -1 := by
        ext i j
        simp only [M, signedPermMat, Matrix.one_apply, h, Matrix.neg_apply]
        by_cases hij : i = j
        · simp [hij]
        · have hji : ¬ j = i := fun e => hij e.symm
          simp [hij, hji]
      simp only [Psym]
      rw [this]; simp

open OMA.S_mo_108732 in
theorem OMA.W2659.p3.{u1} {K : Type u1} [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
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
  have hnK : (n : K) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    have c3 : (X * Y * Z).trace = (Y * Z * X).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have c3' : (X * Z * Y).trace = (Z * Y * X).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isTraceless, slBracket]
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · simp only [isTraceless, slJordan]
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Matrix.trace_mul_comm Y X]
      simp only [Fintype.card_fin, smul_eq_mul]
      field_simp
      ring
    · simp only [slBracket]; abel
    · simp only [slJordan]
      rw [Matrix.trace_mul_comm Y X, add_comm]
    · simp only [slBracket]; noncomm_ring
    · simp only [slBracket, slJordan]
      have e : ((Z * X - X * Z) * Y).trace = -(X * (Z * Y - Y * Z)).trace := by
        simp only [sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (Z * X) Y, ← Matrix.mul_assoc, c3]
        ring
      rw [e]
      generalize (X * (Z * Y - Y * Z)).trace = s
      generalize (X * Y).trace = t
      simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, neg_smul, smul_neg, ← Matrix.mul_assoc]
      abel
    · simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
      rw [c3]
      ring
    · intro hY hZ
      simp only [isTraceless] at hY hZ
      simp only [slJordan, sub_mul, mul_sub, add_mul, mul_add, Matrix.trace_sub, Matrix.trace_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, mul_one, one_mul, hY, hZ,
        ← Matrix.mul_assoc, smul_zero, sub_zero]
      rw [c3, add_comm]
  · have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    refine ⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1, Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1, ?_, ?_, ?_⟩
    · exact Matrix.trace_single_eq_of_ne _ _ _ h01
    · exact Matrix.trace_single_eq_of_ne _ _ _ h01.symm
    · intro h
      have h' := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [slBracket, Matrix.single_mul_single_same, Matrix.single_apply, Fin.ext_iff] at h'
  · intro X Y hX hY
    simp only [isTraceless, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hX hY
    have hX' : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right hX
    have hY' : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right hY
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slJordan, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, hX', hY', Matrix.one_apply] <;> ring
  · intro h3
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    refine ⟨Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 - Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1, ?_, ?_⟩
    · simp [isTraceless, Matrix.trace_sub, Matrix.trace_single_eq_same]
    · intro h
      have h' := congr_fun (congr_fun h ⟨2, by omega⟩) ⟨2, by omega⟩
      simp [slJordan, mul_sub, sub_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ h01, Matrix.single_mul_single_of_ne _ _ _ _ h01.symm,
        Matrix.single_apply, Fin.ext_iff, Matrix.trace_sub, Matrix.trace_single_eq_same,
        Matrix.trace_add, hnK] at h'

theorem OMA.W2659.aux.{u1,u2,u3,u4,u5,u6} :
    (∀ {K : Type u1} {A : Type u2} {L : Type u3} [Field K] [CharZero K] [Ring A] [Algebra K A]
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
          ∀ x, φ x = p.1 x + p.2 x)) ∧
    (∀ {K : Type u4} {S : Type u5} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
      (σ : S → S),
      (∀ i : S, σ (σ i) = i) →
      let M := OMA.S_mo_108732.signedPermMat K σ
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
      ((Psym = 0 ↔ ∀ i : S, σ i = i) ∧ (nMov / 2 = 0 ↔ ∀ i : S, σ i = i))) ∧
    (∀ {K : Type u6} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∀ X Y Z : Matrix (Fin n) (Fin n) K,
        OMA.S_mo_108732.isTraceless (OMA.S_mo_108732.slBracket X Y) ∧
        OMA.S_mo_108732.isTraceless (OMA.S_mo_108732.slJordan X Y) ∧
        OMA.S_mo_108732.slBracket Y X = -OMA.S_mo_108732.slBracket X Y ∧
        OMA.S_mo_108732.slJordan Y X = OMA.S_mo_108732.slJordan X Y ∧
        OMA.S_mo_108732.slBracket Z (OMA.S_mo_108732.slBracket X Y) = OMA.S_mo_108732.slBracket (OMA.S_mo_108732.slBracket Z X) Y + OMA.S_mo_108732.slBracket X (OMA.S_mo_108732.slBracket Z Y) ∧
        OMA.S_mo_108732.slBracket Z (OMA.S_mo_108732.slJordan X Y) = OMA.S_mo_108732.slJordan (OMA.S_mo_108732.slBracket Z X) Y + OMA.S_mo_108732.slJordan X (OMA.S_mo_108732.slBracket Z Y) ∧
        (OMA.S_mo_108732.slBracket X Y * Z).trace = -(Y * OMA.S_mo_108732.slBracket X Z).trace ∧
        (OMA.S_mo_108732.isTraceless Y → OMA.S_mo_108732.isTraceless Z → (OMA.S_mo_108732.slJordan X Y * Z).trace = (Y * OMA.S_mo_108732.slJordan X Z).trace)) ∧
      (∃ X Y : Matrix (Fin n) (Fin n) K,
        OMA.S_mo_108732.isTraceless X ∧ OMA.S_mo_108732.isTraceless Y ∧ OMA.S_mo_108732.slBracket X Y ≠ 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) K,
        OMA.S_mo_108732.isTraceless X → OMA.S_mo_108732.isTraceless Y → OMA.S_mo_108732.slJordan X Y = 0) ∧
      (3 ≤ n → ∃ X : Matrix (Fin n) (Fin n) K,
        OMA.S_mo_108732.isTraceless X ∧ OMA.S_mo_108732.slJordan X X ≠ 0))  := ⟨fun τ ρ h1 h2 h3 => OMA.W2659.p1 τ ρ h1 h2 h3, fun σ hσ => OMA.W2659.p2 σ hσ,
    fun n hn => OMA.W2659.p3 n hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := OMA.W2659.aux
