import OMAStatements.S_mo_427654

/-!
# Proof of MathOverflow 427654 (Diagonalizing a Block Tridiagonal Matrix)

Zero extra imports beyond `OMAStatements.S_mo_427654`.
-/

namespace OMA.P_mo_427654

open OMA.S_mo_427654

/-! ### Part (1): Hermitianity and exact bandwidth $\le L$ -/

private lemma hermitian_blockTridiag_and_periodic (K L : ℕ) (R : Type 0) [CommRing R] [StarRing R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R)
    (hA : ∀ i, adjoint (A i) = A i) (hB : adjoint B = B) :
    adjoint (blockTridiag A B) = blockTridiag A B ∧
    adjoint (periodicBlockTridiag A B) = periodicBlockTridiag A B := by
  have hA_ent : ∀ i p q, star (A i q p) = A i p q := fun i p q =>
    congrFun (congrFun (hA i) p) q
  have hB_ent : ∀ p q, star (B q p) = B p q := fun p q =>
    congrFun (congrFun hB p) q
  refine ⟨?_, ?_⟩
  · ext ⟨i, p⟩ ⟨j, q⟩
    simp only [adjoint, blockTridiag, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hA_ent]
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hji, if_neg hij]
      by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · have hadj' : j.val + 1 = i.val ∨ i.val + 1 = j.val := hadj.symm
        rw [if_pos hadj', if_pos hadj, hB_ent]
      · have hadj' : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h => hadj h.symm
        rw [if_neg hadj', if_neg hadj, star_zero]
  · ext ⟨i, p⟩ ⟨j, q⟩
    simp only [adjoint, periodicBlockTridiag, Matrix.of_apply, star_add]
    have h1 : star (if j = i then A j q p else 0) = (if i = j then A i p q else 0) := by
      by_cases hij : i = j
      · subst hij; simp [hA_ent]
      · have hji : j ≠ i := fun h => hij h.symm
        rw [if_neg hji, if_neg hij, star_zero]
    have h2 : star (if (j.val + 1) % K = i.val then B q p else 0) =
        (if (j.val + 1) % K = i.val then B p q else 0) := by
      split_ifs <;> simp [hB_ent]
    have h3 : star (if (i.val + 1) % K = j.val then B q p else 0) =
        (if (i.val + 1) % K = j.val then B p q else 0) := by
      split_ifs <;> simp [hB_ent]
    rw [h1, h2, h3, add_assoc, add_comm (if (j.val + 1) % K = i.val then B p q else 0),
        ← add_assoc]

private lemma bandwidth_pentadiag (K L : ℕ) (R : Type 0) [CommRing R]
    (A : Fin K → Matrix (Fin L) (Fin L) R)
    (hL : 2 ≤ L) (hpenta : ∀ i, IsPentadiagonal (A i))
    (i j : Fin K) (p q : Fin L)
    (hfar : (i.val * L + p.val) + L < j.val * L + q.val ∨
      (j.val * L + q.val) + L < i.val * L + p.val) :
    blockTridiag A (1 : Matrix (Fin L) (Fin L) R) (i, p) (j, q) = 0 := by
  simp only [blockTridiag, Matrix.of_apply]
  split_ifs with hij hadj
  · subst hij
    apply hpenta i p q
    rcases hfar with h | h
    · left; omega
    · right; omega
  · have hpq : p ≠ q := by
      intro hpeq
      subst hpeq
      rcases hadj with h1 | h1
      · have hmul : j.val * L = i.val * L + L := by rw [← h1, Nat.add_mul, Nat.one_mul]
        rcases hfar with h | h <;> omega
      · have hmul : i.val * L = j.val * L + L := by rw [← h1, Nat.add_mul, Nat.one_mul]
        rcases hfar with h | h <;> omega
    exact Matrix.one_apply_ne hpq
  · rfl

/-! ### Part (2): Kronecker decomposition & universal block/full diagonalization -/

private lemma kron_decomp (K L : ℕ) (R : Type 0) [CommRing R]
    (A B : Matrix (Fin L) (Fin L) R) :
    blockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (pathAdj K R) B ∧
    periodicBlockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (cycleAdj K R) B := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, p⟩ ⟨j, q⟩
    simp only [blockTridiag, kron, pathAdj, Matrix.add_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hno : ¬ (i.val + 1 = i.val ∨ i.val + 1 = i.val) := by omega
      rw [if_pos rfl, Matrix.one_apply_eq, one_mul, if_neg hno, zero_mul, add_zero]
    · rw [if_neg hij, Matrix.one_apply_ne hij, zero_mul, zero_add]
      split_ifs <;> simp
  · ext ⟨i, p⟩ ⟨j, q⟩
    simp only [periodicBlockTridiag, kron, cycleAdj, Matrix.add_apply, Matrix.of_apply, add_mul]
    rw [add_assoc]
    congr 1
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Matrix.one_apply_eq, one_mul]
      · rw [if_neg hij, Matrix.one_apply_ne hij, zero_mul]
    · congr 1 <;> (split_ifs <;> simp)

private lemma kron_mul {K L : ℕ} {R : Type 0} [CommRing R]
    (C₁ C₂ : Matrix (Fin K) (Fin K) R) (D₁ D₂ : Matrix (Fin L) (Fin L) R) :
    kron C₁ D₁ * kron C₂ D₂ = kron (C₁ * C₂) (D₁ * D₂) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.mul_apply, kron, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_assoc (C₁ i k), ← mul_assoc (D₁ p r) (C₂ k j), mul_comm (D₁ p r) (C₂ k j),
      mul_assoc (C₂ k j), ← mul_assoc (C₁ i k)]

private lemma kron_one_one {K L : ℕ} {R : Type 0} [CommRing R] :
    kron (1 : Matrix (Fin K) (Fin K) R) (1 : Matrix (Fin L) (Fin L) R) = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [kron, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (i, p) ≠ (i, q) := fun h => hpq (Prod.mk.inj h).2
      rw [Matrix.one_apply_eq, Matrix.one_apply_ne hpq, Matrix.one_apply_ne hne, mul_zero]
  · have hne : (i, p) ≠ (j, q) := fun h => hij (Prod.mk.inj h).1
    rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne, zero_mul]

private lemma kron_diag_left {K L : ℕ} {R : Type 0} [CommRing R]
    (d : Fin K → R) (B : Matrix (Fin L) (Fin L) R) :
    kron (Matrix.diagonal d) B = blockDiag (fun k => d k • B) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [kron, blockDiag, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, if_pos rfl]
  · rw [Matrix.diagonal_apply_ne _ hij, if_neg hij, zero_mul]

private lemma kron_one_left {K L : ℕ} {R : Type 0} [CommRing R]
    (A : Matrix (Fin L) (Fin L) R) :
    kron (1 : Matrix (Fin K) (Fin K) R) A = blockDiag (fun _ => A) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [kron, blockDiag, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, if_pos rfl, one_mul]
  · rw [Matrix.one_apply_ne hij, if_neg hij, zero_mul]

private lemma blockDiag_add {K L : ℕ} {R : Type 0} [CommRing R]
    (D₁ D₂ : Fin K → Matrix (Fin L) (Fin L) R) :
    blockDiag D₁ + blockDiag D₂ = blockDiag (fun k => D₁ k + D₂ k) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [blockDiag, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma blockDiag_mul {K L : ℕ} {R : Type 0} [CommRing R]
    (D₁ D₂ : Fin K → Matrix (Fin L) (Fin L) R) :
    blockDiag D₁ * blockDiag D₂ = blockDiag (fun k => D₁ k * D₂ k) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.mul_apply, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki
    have hne : i ≠ k := fun h => hki h.symm
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma blockDiag_one {K L : ℕ} {R : Type 0} [CommRing R] :
    blockDiag (fun _ : Fin K => (1 : Matrix (Fin L) (Fin L) R)) = 1 := by
  rw [← kron_one_left, kron_one_one]

private lemma blockDiag_diagonal {K L : ℕ} {R : Type 0} [CommRing R]
    (lam : Fin K → Fin L → R) :
    blockDiag (fun k => Matrix.diagonal (lam k)) =
      Matrix.diagonal (fun idx : Fin K × Fin L => lam idx.1 idx.2) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [blockDiag, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (i, p) ≠ (i, q) := fun h => hpq (Prod.mk.inj h).2
      rw [Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ hne]
  · have hne : (i, p) ≠ (j, q) := fun h => hij (Prod.mk.inj h).1
    rw [if_neg hij, Matrix.diagonal_apply_ne _ hne]

private lemma universal_kronecker_diag (K L : ℕ) (R : Type 0) [CommRing R]
    (A B : Matrix (Fin L) (Fin L) R)
    (C U Uinv : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
    (V Vinv : Fin K → Matrix (Fin L) (Fin L) R) (lam : Fin K → Fin L → R)
    (hU : Uinv * U = 1) (hC : Uinv * C * U = Matrix.diagonal μ)
    (hV : ∀ k, Vinv k * V k = 1)
    (hAV : ∀ k, Vinv k * (A + μ k • B) * V k = Matrix.diagonal (lam k)) :
    let T := kron 1 A + kron C B
    let P := kron U (1 : Matrix (Fin L) (Fin L) R) * blockDiag V
    let Pinv := blockDiag Vinv * kron Uinv (1 : Matrix (Fin L) (Fin L) R)
    Pinv * P = 1 ∧
    kron Uinv (1 : Matrix (Fin L) (Fin L) R) * T * kron U (1 : Matrix (Fin L) (Fin L) R) =
      blockDiag (fun k => A + μ k • B) ∧
    Pinv * T * P = Matrix.diagonal (fun idx : Fin K × Fin L => lam idx.1 idx.2) := by
  intro T P Pinv
  have hU1 : kron Uinv (1 : Matrix (Fin L) (Fin L) R) * kron U 1 = 1 := by
    rw [kron_mul, hU, mul_one, kron_one_one]
  have hblock : kron Uinv (1 : Matrix (Fin L) (Fin L) R) * T * kron U 1 =
      blockDiag (fun k => A + μ k • B) := by
    dsimp only [T]
    rw [Matrix.mul_add, Matrix.add_mul,
        kron_mul, kron_mul, kron_mul, kron_mul]
    simp only [mul_one, one_mul]
    rw [hU, hC, kron_one_left, kron_diag_left, blockDiag_add]
  refine ⟨?_, hblock, ?_⟩
  · dsimp only [Pinv, P]
    rw [Matrix.mul_assoc (blockDiag Vinv), ← Matrix.mul_assoc (kron Uinv 1),
        hU1, one_mul, blockDiag_mul]
    have h1 : (fun k => Vinv k * V k) = fun _ => 1 := funext hV
    rw [h1, blockDiag_one]
  · dsimp only [Pinv, P]
    have hassoc : blockDiag Vinv * kron Uinv 1 * T * (kron U 1 * blockDiag V) =
        blockDiag Vinv * (kron Uinv 1 * T * kron U 1) * blockDiag V := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hblock, blockDiag_mul, blockDiag_mul]
    have h2 : (fun k => Vinv k * (A + μ k • B) * V k) = fun k => Matrix.diagonal (lam k) :=
      funext hAV
    rw [h2, blockDiag_diagonal]

/-! ### Part (3): Explicit DFT block-diagonalization of periodic block-tridiagonal matrices -/

private lemma pow_mod_of_pow_eq_one {R : Type 0} [CommRing R] {ω : R} {K : ℕ}
    (hω : ω ^ K = 1) (n : ℕ) : ω ^ (n % K) = ω ^ n := by
  have hdiv : K * (n / K) + n % K = n := Nat.div_add_mod n K
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hω, one_pow, one_mul]

private lemma dft_periodic_block_diag (K L : ℕ) (R : Type 0) [CommRing R]
    (ω Kinv : R) (A B : Matrix (Fin L) (Fin L) R)
    (hK : 0 < K) (hω : ω ^ K = 1) (hKinv : Kinv * (K : R) = 1)
    (hsum : ∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) :
    let F := dftMatrix K ω
    let Finv := Kinv • dftMatrix K (ω ^ (K - 1))
    Finv * F = 1 ∧
    Finv * cycleAdj K R * F =
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) ∧
    kron Finv (1 : Matrix (Fin L) (Fin L) R) *
        periodicBlockTridiag (fun _ : Fin K => A) B *
        kron F (1 : Matrix (Fin L) (Fin L) R) =
      blockDiag (fun k : Fin K => A + (ω ^ k.val + ω ^ ((K - 1) * k.val)) • B) := by
  intro F Finv
  have hFinvF : Finv * F = 1 := by
    ext i j
    simp only [Finv, F, Matrix.mul_apply, Matrix.smul_apply, dftMatrix, Matrix.of_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      have hterm : ∀ r : Fin K, (ω ^ (K - 1)) ^ (i.val * r.val) * ω ^ (r.val * i.val) = 1 := by
        intro r
        rw [← pow_mul, ← pow_add]
        have hexp : (K - 1) * (i.val * r.val) + r.val * i.val = K * (i.val * r.val) := by
          rw [Nat.mul_comm r.val i.val]
          have : (K - 1) * (i.val * r.val) + 1 * (i.val * r.val) =
              ((K - 1) + 1) * (i.val * r.val) := (Nat.add_mul (K - 1) 1 _).symm
          rw [Nat.one_mul, Nat.sub_add_cancel hK] at this
          exact this
        rw [hexp, pow_mul, hω, one_pow]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hKinv]
    · rw [Matrix.one_apply_ne hij]
      set d : ℕ := ((K - 1) * i.val + j.val) % K
      have hd_lt : d < K := Nat.mod_lt _ hK
      have hd_pos : 0 < d := by
        have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt
        have hj := j.isLt
        have hnotdvd : ((K - 1) * i.val + j.val) % K ≠ 0 := by
          intro h0
          have h1 : (K - 1) * i.val + j.val + i.val = K * i.val + j.val := by
            have : (K - 1) * i.val + 1 * i.val = ((K - 1) + 1) * i.val :=
              (Nat.add_mul (K - 1) 1 i.val).symm
            rw [Nat.one_mul, Nat.sub_add_cancel hK] at this
            omega
          have h2 : ((K - 1) * i.val + j.val + i.val) % K = i.val % K := by
            rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
          have h3 : (K * i.val + j.val) % K = j.val % K := by
            rw [Nat.mul_add_mod]
          rw [h1, h3, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h2
          exact hne_val h2.symm
        omega
      have hterm : ∀ r : Fin K,
          (ω ^ (K - 1)) ^ (i.val * r.val) * ω ^ (r.val * j.val) = ω ^ (d * r.val) := by
        intro r
        rw [← pow_mul, ← pow_add]
        have hexp : (K - 1) * (i.val * r.val) + r.val * j.val =
            ((K - 1) * i.val + j.val) * r.val := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm r.val j.val]
        rw [hexp, ← pow_mod_of_pow_eq_one hω, ← pow_mod_of_pow_eq_one hω (d * r.val)]
        congr 1
        rw [Nat.mul_mod ((K - 1) * i.val + j.val) r.val K, Nat.mul_mod d r.val K]
        dsimp only [d]
        rw [Nat.mod_mod]
      simp only [hterm, hsum d hd_pos hd_lt, mul_zero]
  have hCF : cycleAdj K R * F =
      F * Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
    ext i k
    simp only [Matrix.mul_apply, cycleAdj, F, dftMatrix, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    set j₁ : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩
    set j₂ : Fin K := ⟨(i.val + (K - 1)) % K, Nat.mod_lt _ hK⟩
    have hsum1 : ∑ x : Fin K, (if (i.val + 1) % K = x.val then (1 : R) else 0) * ω ^ (x.val * k.val) =
        ω ^ (i.val * k.val) * ω ^ k.val := by
      rw [Finset.sum_eq_single j₁]
      · simp only [j₁, ↓reduceIte, one_mul]
        rw [← pow_add, ← Nat.add_one_mul, ← pow_mod_of_pow_eq_one hω,
            ← pow_mod_of_pow_eq_one hω ((i.val + 1) * k.val)]
        congr 1
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · intro x _ hx
        have hne : (i.val + 1) % K ≠ x.val := fun h => hx (Fin.ext h.symm)
        rw [if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have hsum2 : ∑ x : Fin K, (if (x.val + 1) % K = i.val then (1 : R) else 0) * ω ^ (x.val * k.val) =
        ω ^ (i.val * k.val) * ω ^ ((K - 1) * k.val) := by
      have hj2_eq : (j₂.val + 1) % K = i.val := by
        dsimp only [j₂]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hK, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
      rw [Finset.sum_eq_single j₂]
      · simp only [hj2_eq, ↓reduceIte, one_mul]
        dsimp only [j₂]
        rw [← pow_add, ← Nat.add_mul, ← pow_mod_of_pow_eq_one hω,
            ← pow_mod_of_pow_eq_one hω ((i.val + (K - 1)) * k.val)]
        congr 1
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · intro x _ hx
        have hne : (x.val + 1) % K ≠ i.val := by
          intro h
          apply hx
          ext
          dsimp only [j₂]
          rw [← h, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (K - 1),
              Nat.sub_add_cancel hK, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₂) h
    rw [hsum1, hsum2, ← mul_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; rw [Matrix.diagonal_apply_ne _ hxk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hdiag : Finv * cycleAdj K R * F =
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
    rw [Matrix.mul_assoc, hCF, ← Matrix.mul_assoc, hFinvF, one_mul]
  refine ⟨hFinvF, hdiag, ?_⟩
  rw [(kron_decomp K L R A B).2, Matrix.mul_add, Matrix.add_mul,
      kron_mul, kron_mul, kron_mul, kron_mul]
  simp only [mul_one, one_mul]
  rw [hFinvF, hdiag, kron_one_left, kron_diag_left, blockDiag_add]

/-! ### Part (4): Divide-and-conquer rank-$\le 2L$ splitting & periodic-to-open reduction -/

private lemma divide_and_conquer_split (K L : ℕ) (R : Type 0) [CommRing R] (m : ℕ)
    (hm0 : 0 < m) (hmK : m < K)
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    let a : Fin K := ⟨m - 1, by omega⟩
    let b : Fin K := ⟨m, hmK⟩
    blockTridiag A B = splitBlockTridiag m A B + interfaceCoupling a b B := by
  intro a b
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [splitBlockTridiag, interfaceCoupling, blockTridiag, Matrix.add_apply, Matrix.of_apply]
  by_cases hsame : (i.val < m ∧ j.val < m) ∨ (m ≤ i.val ∧ m ≤ j.val)
  · have hno : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> dsimp only [a, b] at hsame <;> omega
    rw [if_pos hsame, if_neg hno, add_zero]
  · rw [if_neg hsame, zero_add]
    have hne : i ≠ j := by
      intro h; subst h; apply hsame; omega
    rw [if_neg hne]
    by_cases hab : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · have hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; dsimp only [a, b]; omega
        · right; dsimp only [a, b]; omega
      rw [if_pos hadj, if_pos hab]
    · have hnotadj : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
        rintro (h | h)
        · apply hab; left; constructor <;> ext <;> dsimp only [a, b] <;> omega
        · apply hab; right; constructor <;> ext <;> dsimp only [a, b] <;> omega
      rw [if_neg hnotadj, if_neg hab]

private lemma periodic_to_open_split (K L : ℕ) (R : Type 0) [CommRing R] (hK : 3 ≤ K)
    (A : Fin K → Matrix (Fin L) (Fin L) R) (B : Matrix (Fin L) (Fin L) R) :
    let a : Fin K := ⟨0, by omega⟩
    let b : Fin K := ⟨K - 1, by omega⟩
    periodicBlockTridiag A B = blockTridiag A B + interfaceCoupling a b B := by
  intro a b
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [periodicBlockTridiag, blockTridiag, interfaceCoupling, Matrix.add_apply, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  have h1 : ((i.val + 1) % K = j.val) ↔ (i.val + 1 = j.val ∨ (i = b ∧ j = a)) := by
    constructor
    · intro h
      by_cases hlt : i.val + 1 < K
      · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
      · right
        have hib : i.val = K - 1 := by omega
        have hja : j.val = 0 := by
          have : i.val + 1 = K := by omega
          rw [this, Nat.mod_self] at h; exact h.symm
        exact ⟨Fin.ext hib, Fin.ext hja⟩
    · rintro (h | ⟨rfl, rfl⟩)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact h
      · dsimp only [a, b]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have h2 : ((j.val + 1) % K = i.val) ↔ (j.val + 1 = i.val ∨ (i = a ∧ j = b)) := by
    constructor
    · intro h
      by_cases hlt : j.val + 1 < K
      · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
      · right
        have hjb : j.val = K - 1 := by omega
        have hia : i.val = 0 := by
          have : j.val + 1 = K := by omega
          rw [this, Nat.mod_self] at h; exact h.symm
        exact ⟨Fin.ext hia, Fin.ext hjb⟩
    · rintro (h | ⟨rfl, rfl⟩)
      · rw [Nat.mod_eq_of_lt (by omega)]; exact h
      · dsimp only [a, b]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  by_cases hij : i = j
  · subst hij
    have hno1 : (i.val + 1) % K ≠ i.val := by
      intro h; rcases h1.mp h with h' | ⟨h', h''⟩
      · omega
      · have := congrArg Fin.val (h'.symm.trans h''); dsimp only [a, b] at this; omega
    have hno2 : ¬ ((i = a ∧ i = b) ∨ (i = b ∧ i = a)) := by
      rintro (⟨h', h''⟩ | ⟨h', h''⟩) <;>
        (have := congrArg Fin.val (h'.symm.trans h''); dsimp only [a, b] at this; omega)
    simp only [if_neg hno1, if_neg hno2, add_zero, ↓reduceIte]
  · simp only [if_neg hij, zero_add]
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have hnoab : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> dsimp only [a, b] at hadj <;> omega
      rw [if_pos hadj, if_neg hnoab, add_zero]
      rcases hadj with hlt | hgt
      · have h2f : ¬ (j.val + 1) % K = i.val := by
          intro h; rcases h2.mp h with h' | ⟨rfl, rfl⟩
          · omega
          · dsimp only [a, b] at hlt; omega
        rw [if_pos (h1.mpr (Or.inl hlt)), if_neg h2f, add_zero]
      · have h1f : ¬ (i.val + 1) % K = j.val := by
          intro h; rcases h1.mp h with h' | ⟨rfl, rfl⟩
          · omega
          · dsimp only [a, b] at hgt; omega
        rw [if_neg h1f, if_pos (h2.mpr (Or.inl hgt)), zero_add]
    · simp only [if_neg hadj, zero_add]
      by_cases hab : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
      · rw [if_pos hab]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1f : ¬ (a.val + 1) % K = b.val := by
            intro h; rcases h1.mp h with h' | ⟨h', _⟩ <;> dsimp only [a, b] at h' <;> omega
          rw [if_neg h1f, if_pos (h2.mpr (Or.inr ⟨rfl, rfl⟩)), zero_add]
        · have h2f : ¬ (a.val + 1) % K = b.val := by
            intro h; rcases h2.mp h with h' | ⟨h', _⟩ <;> dsimp only [a, b] at h' <;> omega
          rw [if_pos (h1.mpr (Or.inr ⟨rfl, rfl⟩)), if_neg h2f, add_zero]
      · have h1f : ¬ (i.val + 1) % K = j.val := by
          intro h; rcases h1.mp h with h' | h'
          · exact hadj (Or.inl h')
          · exact hab (Or.inr h')
        have h2f : ¬ (j.val + 1) % K = i.val := by
          intro h; rcases h2.mp h with h' | h'
          · exact hadj (Or.inr h')
          · exact hab (Or.inl h')
        rw [if_neg h1f, if_neg h2f, if_neg hab, add_zero]

/-! ### Part (5): Exact $2L \times 2L$ reduced secular equation & eigenvector reconstruction -/

private lemma secular_reduction (N r : ℕ) (R : Type 0) [CommRing R]
    (Q Qinv : Matrix (Fin N) (Fin N) R) (d : Fin N → R)
    (Z : Matrix (Fin N) (Fin r) R) (Zstar : Matrix (Fin r) (Fin N) R)
    (S : Matrix (Fin r) (Fin r) R) (lam : R) (dInv : Fin N → R) (x : Fin N → R)
    (hQQ : Qinv * Q = 1) (hQQ' : Q * Qinv = 1)
    (hdInv : ∀ α, (d α - lam) * dInv α = 1)
    (heig : (Q * Matrix.diagonal d * Qinv + Z * S * Zstar).mulVec x = lam • x) :
    let y := Qinv.mulVec x
    let U := Qinv * Z
    let V := Zstar * Q
    let w := S.mulVec (V.mulVec y)
    x = Q.mulVec y ∧
    (∀ α, y α = -(dInv α * (U.mulVec w) α)) ∧
    (1 + S * V * Matrix.diagonal dInv * U).mulVec w = 0 := by
  intro y U V w
  have hxQy : x = Q.mulVec y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hQQ', Matrix.one_mulVec]
  have hQinv_eq : (Matrix.diagonal d).mulVec y + U.mulVec w = lam • y := by
    have h := congrArg Qinv.mulVec heig
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at h
    have h1 : Qinv.mulVec ((Q * Matrix.diagonal d * Qinv).mulVec x) =
        (Matrix.diagonal d).mulVec y := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc Qinv (Q * Matrix.diagonal d) Qinv,
          ← Matrix.mul_assoc Qinv Q (Matrix.diagonal d), hQQ, one_mul,
          ← Matrix.mulVec_mulVec]
    have h2 : Qinv.mulVec ((Z * S * Zstar).mulVec x) = U.mulVec w := by
      calc Qinv.mulVec ((Z * S * Zstar).mulVec x)
          = (Qinv * (Z * S * Zstar)).mulVec x := by rw [Matrix.mulVec_mulVec]
        _ = (U * S * Zstar).mulVec (Q.mulVec y) := by
            rw [hxQy]; dsimp only [U]; simp only [Matrix.mul_assoc]
        _ = (U * S * V).mulVec y := by
            rw [Matrix.mulVec_mulVec]; dsimp only [V]; simp only [Matrix.mul_assoc]
        _ = U.mulVec w := by
            dsimp only [w]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, h2] at h
    exact h
  have hy_formula : ∀ α, y α = -(dInv α * (U.mulVec w) α) := by
    intro α
    have hα := congrFun hQinv_eq α
    simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hα
    have hsub : (d α - lam) * y α = -((U.mulVec w) α) := by
      rw [sub_mul, sub_eq_iff_eq_add]
      have h' := eq_sub_of_add_eq hα
      rw [h', sub_eq_add_neg, add_comm]
    have hmul := congrArg (fun t => dInv α * t) hsub
    rw [← mul_assoc, mul_comm (dInv α) (d α - lam), hdInv α, one_mul, mul_neg] at hmul
    exact hmul
  have hy_vec : y = -((Matrix.diagonal dInv).mulVec (U.mulVec w)) := by
    funext α
    rw [hy_formula α, Pi.neg_apply, Matrix.mulVec_diagonal]
  have hsec : (1 + S * V * Matrix.diagonal dInv * U).mulVec w = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    have hterm : (S * V * Matrix.diagonal dInv * U).mulVec w = -w := by
      have h1 : (S * V * Matrix.diagonal dInv * U).mulVec w =
          S.mulVec (V.mulVec ((Matrix.diagonal dInv).mulVec (U.mulVec w))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h2 : (Matrix.diagonal dInv).mulVec (U.mulVec w) = -y := by
        rw [hy_vec, neg_neg]
      rw [h1, h2, Matrix.mulVec_neg, Matrix.mulVec_neg]
    rw [hterm, add_neg_cancel]
  exact ⟨hxQy, hy_formula, hsec⟩

/-! ### Part (6): Three-term block recurrence & boundary uniqueness for $B = I_L$ -/

private lemma blockTridiag_one_mulVec_apply {K L : ℕ} {R : Type 0} [CommRing R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (u : Fin K × Fin L → R) (i : Fin K) (p : Fin L) :
    (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec u (i, p) =
      (∑ q : Fin L, A i p q * u (i, q)) +
      (if h : i.val + 1 < K then u (⟨i.val + 1, h⟩, p) else 0) +
      (if h : 0 < i.val then u (⟨i.val - 1, by omega⟩, p) else 0) := by
  simp only [Matrix.mulVec, dotProduct, blockTridiag, Matrix.of_apply, Fintype.sum_prod_type]
  have hsplit : ∀ j : Fin K,
      ∑ q : Fin L,
        (if i = j then A i p q
         else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : Matrix (Fin L) (Fin L) R) p q
         else 0) * u (j, q) =
      (if i = j then ∑ q : Fin L, A i p q * u (i, q) else 0) +
      (if i.val + 1 = j.val then u (j, p) else 0) +
      (if j.val + 1 = i.val then u (j, p) else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, zero_add]
      by_cases hnext : i.val + 1 = j.val
      · have hprev : ¬ j.val + 1 = i.val := by omega
        have hor : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inl hnext
        simp only [if_neg hij, if_pos hor, if_pos hnext, if_neg hprev, add_zero]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; rw [Matrix.one_apply_ne (fun h => hqp h.symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ p) h
      · by_cases hprev : j.val + 1 = i.val
        · have hor : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inr hprev
          simp only [if_neg hij, if_pos hor, if_neg hnext, if_pos hprev, zero_add]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; rw [Matrix.one_apply_ne (fun h => hqp h.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ p) h
        · simp [hij, hnext, hprev]
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [if_neg (fun h => hji h.symm)]
      · intro h; exact absurd (Finset.mem_univ i) h
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
        · simp
        · intro j _ hj; rw [if_neg (fun heq => hj (Fin.ext heq.symm))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.val + 1 ≠ j.val := by have := j.isLt; omega
        rw [if_neg hne]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · have : i.val - 1 + 1 = i.val := by omega
        simp [this]
      · intro j _ hj
        have hne : j.val + 1 ≠ i.val := fun heq => hj (Fin.ext (by dsimp; omega))
        rw [if_neg hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.val + 1 ≠ i.val := by omega
      rw [if_neg hne]

private lemma boundary_uniqueness (K L : ℕ) (R : Type 0) [CommRing R]
    (A : Fin K → Matrix (Fin L) (Fin L) R) (lam : R) (v w : Fin K × Fin L → R)
    (hv : (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec v = lam • v)
    (hw : (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec w = lam • w)
    (hK : 0 < K) (h0 : ∀ p : Fin L, v (⟨0, hK⟩, p) = w (⟨0, hK⟩, p)) :
    v = w := by
  let u : Fin K × Fin L → R := v - w
  have hu_eig : (blockTridiag A (1 : Matrix (Fin L) (Fin L) R)).mulVec u = lam • u := by
    dsimp only [u]
    rw [Matrix.mulVec_sub, hv, hw, smul_sub]
  have hu_zero : ∀ k : ℕ, ∀ (hk : k < K) (p : Fin L), u (⟨k, hk⟩, p) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk p
      cases k with
      | zero =>
        dsimp only [u]
        rw [Pi.sub_apply, h0 p, sub_self]
      | succ k' =>
        have hk' : k' < K := by omega
        have heq := congrFun hu_eig (⟨k', hk'⟩, p)
        rw [blockTridiag_one_mulVec_apply] at heq
        have hdiag0 : ∑ q : Fin L, A ⟨k', hk'⟩ p q * u (⟨k', hk'⟩, q) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [ih k' (Nat.lt_succ_self k') hk' q, mul_zero]
        have hrhs0 : (lam • u) (⟨k', hk'⟩, p) = 0 := by
          rw [Pi.smul_apply, ih k' (Nat.lt_succ_self k') hk' p, smul_zero]
        have hprev0 : (if h : 0 < k' then u (⟨k' - 1, by omega⟩, p) else 0) = 0 := by
          split_ifs with hpos
          · exact ih (k' - 1) (by omega) (by omega) p
          · rfl
        rw [hdiag0, zero_add, hprev0, add_zero, dif_pos hk, hrhs0] at heq
        exact heq
  funext ⟨⟨k, hk⟩, p⟩
  have h := hu_zero k hk p
  dsimp only [u] at h
  rw [Pi.sub_apply] at h
  exact sub_eq_zero.mp h

/-! ### Part (7): Explicit $K = 2$ Hadamard decoupling -/

private lemma sum_fin2 {R : Type 0} [AddCommMonoid R] (f : Fin 2 → R) :
    ∑ x : Fin 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext x; rcases x with ⟨x, hx⟩; match x, hx with | 0, _ => simp | 1, _ => simp
  rw [huniv, Finset.sum_pair (by decide)]

private lemma hadamard_K2_decoupling (L : ℕ) (R : Type 0) [CommRing R] (h : R)
    (A : Matrix (Fin L) (Fin L) R) (hh : 2 * h = 1) :
    let H2 : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1
    let P := kron H2 (1 : Matrix (Fin L) (Fin L) R)
    let Pinv := kron (h • H2) (1 : Matrix (Fin L) (Fin L) R)
    Pinv * P = 1 ∧
    Pinv * blockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
      blockDiag (fun k : Fin 2 => if k.val = 0 then A + 1 else A - 1) ∧
    Pinv * periodicBlockTridiag (fun _ : Fin 2 => A) (1 : Matrix (Fin L) (Fin L) R) * P =
      blockDiag (fun k : Fin 2 => if k.val = 0 then A + (2 : R) • 1 else A - (2 : R) • 1) := by
  intro H2 P Pinv
  have hhh : h + h = 1 := by rw [← two_mul, hh]
  have hH2_inv : (h • H2) * H2 = 1 := by
    ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => simp [Matrix.mul_apply, H2, hh]
    | 0, _, 1, _ => simp [Matrix.mul_apply, sum_fin2, H2]
    | 1, _, 0, _ => simp [Matrix.mul_apply, sum_fin2, H2]
    | 1, _, 1, _ => simp [Matrix.mul_apply, sum_fin2, H2, hhh]
  have hP_open : (h • H2) * pathAdj 2 R * H2 =
      Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (1 : R) else -1) := by
    ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => simp [Matrix.mul_apply, sum_fin2, H2, pathAdj, hhh]
    | 0, _, 1, _ => simp [Matrix.mul_apply, sum_fin2, H2, pathAdj]
    | 1, _, 0, _ => simp [Matrix.mul_apply, sum_fin2, H2, pathAdj]
    | 1, _, 1, _ =>
      simp [Matrix.mul_apply, sum_fin2, H2, pathAdj]
      rw [← neg_add, hhh]
  have hP_per : (h • H2) * cycleAdj 2 R * H2 =
      Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (2 : R) else -2) := by
    ext i j; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ =>
      simp [Matrix.mul_apply, sum_fin2, H2, cycleAdj]
      rw [mul_add, mul_one, hhh, one_add_one_eq_two]
    | 0, _, 1, _ => simp [Matrix.mul_apply, sum_fin2, H2, cycleAdj]
    | 1, _, 0, _ => simp [Matrix.mul_apply, sum_fin2, H2, cycleAdj]
    | 1, _, 1, _ =>
      simp [Matrix.mul_apply, sum_fin2, H2, cycleAdj]
      rw [mul_add, mul_one, ← neg_add, hhh, one_add_one_eq_two]
  have hPP : Pinv * P = 1 := by
    dsimp only [Pinv, P]
    rw [kron_mul, hH2_inv, mul_one, kron_one_one]
  refine ⟨hPP, ?_, ?_⟩
  · dsimp only [Pinv, P]
    rw [(kron_decomp 2 L R A 1).1, Matrix.mul_add, Matrix.add_mul,
        kron_mul, kron_mul, kron_mul, kron_mul,
        mul_one, one_mul, one_mul, mul_one,
        hH2_inv, hP_open, kron_one_left, kron_diag_left, blockDiag_add]
    congr 1; funext k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp [sub_eq_add_neg]
  · dsimp only [Pinv, P]
    rw [(kron_decomp 2 L R A 1).2, Matrix.mul_add, Matrix.add_mul,
        kron_mul, kron_mul, kron_mul, kron_mul,
        mul_one, one_mul, one_mul, mul_one,
        hH2_inv, hP_per, kron_one_left, kron_diag_left, blockDiag_add]
    congr 1; funext k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp [neg_smul, sub_eq_add_neg]

/-! ### Final Assembly -/

private lemma main_proof : type_of% @OMA.S_mo_427654.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hermitian_blockTridiag_and_periodic
  · exact bandwidth_pentadiag
  · exact kron_decomp
  · exact universal_kronecker_diag
  · exact dft_periodic_block_diag
  · exact divide_and_conquer_split
  · exact periodic_to_open_split
  · exact secular_reduction
  · exact boundary_uniqueness
  · exact hadamard_K2_decoupling

end OMA.P_mo_427654

theorem OMA.solution : type_of% @OMA.S_mo_427654.main :=
  OMA.P_mo_427654.main_proof
