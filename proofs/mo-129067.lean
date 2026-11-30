import OMAStatements.S_mo_129067

namespace OMA_mo_129067_Proof

open OMA.S_mo_129067 Filter Topology

universe u

section MatrixRank

variable {K : Type u}

/-- Cast a matrix along an equality of sizes. -/
def castMat {n m : ℕ+} (h : n = m) (A : Mat K n) : Mat K m :=
  h ▸ A

@[simp] lemma castMat_rfl {n : ℕ+} (A : Mat K n) : castMat rfl A = A := rfl

lemma castMat_castMat {n m p : ℕ+} (h₁ : n = m) (h₂ : m = p) (A : Mat K n) :
    castMat h₂ (castMat h₁ A) = castMat (h₁.trans h₂) A := by
  subst h₁; subst h₂; rfl

lemma castMat_apply {n m : ℕ+} (h : n = m) (A : Mat K n) (i j : Fin (m : ℕ)) :
    castMat h A i j = A (i.cast (congrArg PNat.val h.symm)) (j.cast (congrArg PNat.val h.symm)) := by
  subst h; rfl

variable [Field K]

lemma castMat_zero {n m : ℕ+} (h : n = m) : castMat h (0 : Mat K n) = 0 := by subst h; rfl

lemma castMat_one {n m : ℕ+} (h : n = m) : castMat h (1 : Mat K n) = 1 := by subst h; rfl

lemma castMat_neg {n m : ℕ+} (h : n = m) (A : Mat K n) :
    castMat h (-A) = -castMat h A := by subst h; rfl

lemma castMat_add {n m : ℕ+} (h : n = m) (A B : Mat K n) :
    castMat h (A + B) = castMat h A + castMat h B := by subst h; rfl

lemma castMat_sub {n m : ℕ+} (h : n = m) (A B : Mat K n) :
    castMat h (A - B) = castMat h A - castMat h B := by subst h; rfl

lemma castMat_mul {n m : ℕ+} (h : n = m) (A B : Mat K n) :
    castMat h (A * B) = castMat h A * castMat h B := by subst h; rfl

lemma castMat_rank {n m : ℕ+} (h : n = m) (A : Mat K n) :
    (castMat h A).rank = A.rank := by subst h; rfl

lemma rankDist_castMat {n m : ℕ+} (h : n = m) (A B : Mat K n) :
    rankDist (castMat h A) (castMat h B) = rankDist A B := by subst h; rfl

lemma amplify_apply {n : ℕ+} (k : ℕ+) (A : Mat K n) (i j : Fin ((n * k : ℕ+) : ℕ)) :
    amplify k A i j =
      if i.val % (k : ℕ) = j.val % (k : ℕ) then
        A ⟨i.val / (k : ℕ), Nat.div_lt_of_lt_mul (by simpa [mul_comm] using i.isLt)⟩
          ⟨j.val / (k : ℕ), Nat.div_lt_of_lt_mul (by simpa [mul_comm] using j.isLt)⟩
      else 0 := by
  let i' : Fin ((n : ℕ) * (k : ℕ)) := ⟨i.val, i.isLt⟩
  let j' : Fin ((n : ℕ) * (k : ℕ)) := ⟨j.val, j.isLt⟩
  change A (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm j').1 *
    (1 : Mat K k) (finProdFinEquiv.symm i').2 (finProdFinEquiv.symm j').2 = _
  simp only [finProdFinEquiv_symm_apply, Matrix.one_apply, Fin.ext_iff, Fin.modNat, Fin.divNat, i', j']
  split_ifs <;> simp

lemma amplify_zero {n : ℕ+} (k : ℕ+) : amplify k (0 : Mat K n) = 0 := by
  ext i j; simp [amplify_apply]

lemma amplify_one {n : ℕ+} (k : ℕ+) : amplify k (1 : Mat K n) = 1 := by
  ext i j
  simp only [amplify_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases hij : i.val = j.val
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hij
      rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, h1, h2]
    · rfl
    · rfl

lemma amplify_neg {n : ℕ+} (k : ℕ+) (A : Mat K n) : amplify k (-A) = -amplify k A := by
  ext i j; simp only [amplify_apply, Matrix.neg_apply]; split_ifs <;> simp

lemma amplify_add {n : ℕ+} (k : ℕ+) (A B : Mat K n) :
    amplify k (A + B) = amplify k A + amplify k B := by
  ext i j; simp only [amplify_apply, Matrix.add_apply]; split_ifs <;> simp

lemma amplify_sub {n : ℕ+} (k : ℕ+) (A B : Mat K n) :
    amplify k (A - B) = amplify k A - amplify k B := by
  ext i j; simp only [amplify_apply, Matrix.sub_apply]; split_ifs <;> simp

def amplifyEquiv (n k : ℕ+) : Fin (n : ℕ) × Fin (k : ℕ) ≃ Fin ((n * k : ℕ+) : ℕ) :=
  finProdFinEquiv.trans (finCongr (PNat.mul_coe n k).symm)

lemma amplify_eq_reindex {n : ℕ+} (k : ℕ+) (A : Mat K n) :
    amplify k A = Matrix.reindex (amplifyEquiv n k) (amplifyEquiv n k)
      (Matrix.kronecker A (1 : Mat K k)) := by
  ext i j; rfl

lemma amplify_mul {n : ℕ+} (k : ℕ+) (A B : Mat K n) :
    amplify k (A * B) = amplify k A * amplify k B := by
  have hkr : Matrix.kronecker (A * B) (1 : Mat K k) =
      Matrix.kronecker A (1 : Mat K k) * Matrix.kronecker B (1 : Mat K k) := by
    simpa [mul_one] using Matrix.mul_kronecker_mul A B (1 : Mat K k) (1 : Mat K k)
  rw [amplify_eq_reindex, amplify_eq_reindex, amplify_eq_reindex, hkr,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (amplifyEquiv n k).symm]

lemma amplify_castMat {n m : ℕ+} (h : n = m) (k : ℕ+) (A : Mat K n) :
    amplify k (castMat h A) = castMat (by rw [h]) (amplify k A) := by
  subst h; rfl

lemma castMat_amplify_eq {n k m : ℕ+} (h : k = m) (A : Mat K n) :
    castMat (by rw [h]) (amplify k A) = amplify m A := by
  subst h; rfl

lemma nat_mod_mul_iff {a b k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    a % (k * m) = b % (k * m) ↔ a % m = b % m ∧ (a / m) % k = (b / m) % k := by
  have hde (x : ℕ) : x % (k * m) = m * ((x / m) % k) + x % m := by
    have h1 := Nat.mod_add_div x (k * m)
    have h2 : x / m = k * (x / (k * m)) + (x % (k * m)) / m := by
      conv_lhs => rw [← h1]
      rw [Nat.add_comm, show k * m * (x / (k * m)) = m * (k * (x / (k * m))) by ring,
        Nat.mul_add_div hm]
    have h3 : (x % (k * m)) / m < k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt x (Nat.mul_pos hm hk))
    have h4 : (x / m) % k = (x % (k * m)) / m := by
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
    have h5 : (x % (k * m)) % m = x % m := Nat.mod_mul_left_mod x k m
    rw [h4, ← h5, Nat.div_add_mod]
  constructor
  · intro h
    rw [hde a, hde b] at h
    have hmod : a % m = b % m := by
      have := congrArg (· % m) h
      simp only [Nat.mul_add_mod, Nat.mod_mod] at this
      exact this
    refine ⟨hmod, ?_⟩
    have hdiv : m * ((a / m) % k) = m * ((b / m) % k) := by omega
    exact Nat.eq_of_mul_eq_mul_left hm hdiv
  · rintro ⟨h1, h2⟩
    rw [hde a, hde b, h1, h2]

lemma amplify_amplify {n : ℕ+} (k m : ℕ+) (A : Mat K n) :
    amplify m (amplify k A) = castMat (mul_assoc n k m).symm (amplify (k * m) A) := by
  ext i j
  rw [castMat_apply, amplify_apply, amplify_apply, amplify_apply]
  dsimp only [Fin.cast]
  simp only [PNat.mul_coe, nat_mod_mul_iff k.pos m.pos]
  by_cases h1 : i.val % (m : ℕ) = j.val % (m : ℕ)
  · simp only [h1, true_and, ↓reduceIte]
    by_cases h2 : (i.val / (m : ℕ)) % (k : ℕ) = (j.val / (m : ℕ)) % (k : ℕ)
    · simp only [h2, ↓reduceIte]
      congr 1 <;> exact Fin.ext ((Nat.div_div_eq_div_mul _ _ _).trans (congrArg _ (mul_comm _ _)))
    · simp [h2]
  · simp [h1]

lemma amplify_injective {n : ℕ+} (k : ℕ+) : Function.Injective (amplify (K := K) (n := n) k) := by
  intro A B h
  ext i j
  have hij := congrFun (congrFun h (amplifyEquiv n k (i, ⟨0, k.pos⟩)))
    (amplifyEquiv n k (j, ⟨0, k.pos⟩))
  rw [amplify_eq_reindex, amplify_eq_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
  simpa [Matrix.kronecker, Matrix.kroneckerMap_apply] using hij

lemma kronecker_one_mulVec {n : ℕ+} (k : ℕ+) (A : Mat K n) (v : Fin (n : ℕ) × Fin (k : ℕ) → K)
    (p : Fin (n : ℕ) × Fin (k : ℕ)) :
    (Matrix.kronecker A (1 : Mat K k)).mulVec v p = A.mulVec (fun i => v (i, p.2)) p.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ p.2) h

lemma amplify_rank {n : ℕ+} (k : ℕ+) (A : Mat K n) :
    (amplify k A).rank = (k : ℕ) * A.rank := by
  rw [amplify_eq_reindex, Matrix.rank_reindex]
  let e : LinearMap.range (Matrix.kronecker A (1 : Mat K k)).mulVecLin ≃ₗ[K]
      (Fin (k : ℕ) → LinearMap.range A.mulVecLin) :=
    { toFun := fun y j =>
        ⟨fun i => y.1 (i, j), by
          rcases y.2 with ⟨v, hv⟩
          refine ⟨fun i => v (i, j), ?_⟩
          ext i
          rw [← hv]
          exact (kronecker_one_mulVec k A v (i, j)).symm⟩
      invFun := fun f =>
        ⟨fun p => (f p.2).1 p.1, by
          refine ⟨fun p => Classical.choose (f p.2).2 p.1, ?_⟩
          ext ⟨i, j⟩
          change (Matrix.kronecker A (1 : Mat K k)).mulVec _ (i, j) = (f j).1 i
          rw [kronecker_one_mulVec]
          exact congrFun (Classical.choose_spec (f j).2) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Module.finrank K (LinearMap.range (Matrix.kronecker A (1 : Mat K k)).mulVecLin) =
    (k : ℕ) * Module.finrank K (LinearMap.range A.mulVecLin)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

lemma rankDist_amplify {n : ℕ+} (k : ℕ+) (A B : Mat K n) :
    rankDist (amplify k A) (amplify k B) = rankDist A B := by
  rw [rankDist, rankDist, ← amplify_sub, amplify_rank, PNat.mul_coe, Nat.cast_mul, Nat.cast_mul]
  have hk : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  field_simp

lemma rank_neg {n : ℕ+} (A : Mat K n) : (-A).rank = A.rank := by
  have h : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨-v, by simp [Matrix.mulVec_neg]⟩
    · rintro ⟨v, rfl⟩; exact ⟨-v, by simp [Matrix.mulVec_neg]⟩
  exact congrArg (fun S : Submodule K (Fin (n : ℕ) → K) => Module.finrank K S) h

lemma rank_add_le {n : ℕ+} (A B : Mat K n) : (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  calc (A + B).rank
      ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono hsub
    _ ≤ A.rank + B.rank := by
        have := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
        unfold Matrix.rank
        omega

lemma rank_eq_zero_iff {n : ℕ+} (A : Mat K n) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    ext i j
    have hmem : A.mulVec (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single] using congrFun hmem i
  · rintro rfl; exact Matrix.rank_zero

lemma rankDist_self {n : ℕ+} (A : Mat K n) : rankDist A A = 0 := by
  simp [rankDist]

lemma rankDist_comm {n : ℕ+} (A B : Mat K n) : rankDist A B = rankDist B A := by
  simp only [rankDist]
  rw [← neg_sub A B, rank_neg]

lemma rankDist_triangle {n : ℕ+} (A B C : Mat K n) :
    rankDist A C ≤ rankDist A B + rankDist B C := by
  simp only [rankDist, ← add_div]
  gcongr
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact_mod_cast rank_add_le (A - B) (B - C)

lemma eq_of_rankDist_eq_zero {n : ℕ+} {A B : Mat K n} (h : rankDist A B = 0) : A = B := by
  simp only [rankDist, div_eq_zero_iff, Nat.cast_eq_zero] at h
  rcases h with h | h
  · exact sub_eq_zero.mp ((rank_eq_zero_iff _).mp h)
  · exact absurd h n.ne_zero

lemma rankDist_mul_left_le {n : ℕ+} (M A B : Mat K n) :
    rankDist (M * A) (M * B) ≤ rankDist A B := by
  simp only [rankDist, ← mul_sub]
  gcongr
  exact_mod_cast Matrix.rank_mul_le_right M (A - B)

lemma rankDist_mul_right_le {n : ℕ+} (M A B : Mat K n) :
    rankDist (A * M) (B * M) ≤ rankDist A B := by
  simp only [rankDist, ← sub_mul]
  gcongr
  exact_mod_cast Matrix.rank_mul_le_left (A - B) M

lemma rankDist_add_le {n : ℕ+} (A A' B B' : Mat K n) :
    rankDist (A + B) (A' + B') ≤ rankDist A A' + rankDist B B' := by
  simp only [rankDist, ← add_div]
  gcongr
  have h : (A + B) - (A' + B') = (A - A') + (B - B') := by abel
  rw [h]
  exact_mod_cast rank_add_le (A - A') (B - B')

lemma rankDist_sub_le {n : ℕ+} (A A' B B' : Mat K n) :
    rankDist (A - B) (A' - B') ≤ rankDist A A' + rankDist B B' := by
  simp only [rankDist, ← add_div]
  gcongr
  have h : (A - B) - (A' - B') = (A - A') + -(B - B') := by abel
  rw [h]
  have := rank_add_le (A - A') (-(B - B'))
  rw [rank_neg] at this
  exact_mod_cast this

lemma rankDist_neg {n : ℕ+} (A B : Mat K n) : rankDist (-A) (-B) = rankDist A B := by
  simp only [rankDist]
  have h : -A - -B = -(A - B) := by abel
  rw [h, rank_neg]

lemma unit_twoSidedIsometry {n : ℕ+} (u : (Mat K n)ˣ) : TwoSidedIsometry u.val := by
  intro A B
  constructor
  · apply le_antisymm (rankDist_mul_left_le u.val A B)
    calc rankDist A B = rankDist (u.inv * (u.val * A)) (u.inv * (u.val * B)) := by
            simp [← mul_assoc]
      _ ≤ rankDist (u.val * A) (u.val * B) := rankDist_mul_left_le u.inv _ _
  · apply le_antisymm (rankDist_mul_right_le u.val A B)
    calc rankDist A B = rankDist ((A * u.val) * u.inv) ((B * u.val) * u.inv) := by
            simp [mul_assoc]
      _ ≤ rankDist (A * u.val) (B * u.val) := rankDist_mul_right_le u.inv _ _

lemma exists_unit_mul_diagonal_mul_unit {n : ℕ+} (A : Mat K n) :
    ∃ (V U : (Mat K n)ˣ) (d : Fin (n : ℕ) → K),
      A = V.val * Matrix.diagonal d * U.val ∧
      TwoSidedIsometry V.val ∧ TwoSidedIsometry U.val := by
  obtain ⟨V₀, U₀, e, hV, hU, hEq⟩ := Matrix.exists_rank_normal_form A
  obtain ⟨Vu, rfl⟩ := hV
  obtain ⟨Uu, rfl⟩ := hU
  let d : Fin (n : ℕ) → K := fun i => match e i with | Sum.inl _ => 1 | Sum.inr _ => 0
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K) 0 0 0).submatrix e e =
      Matrix.diagonal d := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, d]
    cases hi : e i <;> cases hj : e j <;> simp [Matrix.fromBlocks, Matrix.one_apply,
      show i = j ↔ e i = e j from e.injective.eq_iff.symm, hi, hj]
  refine ⟨Vu⁻¹, Uu⁻¹, d, ?_, unit_twoSidedIsometry Vu⁻¹, unit_twoSidedIsometry Uu⁻¹⟩
  rw [← hdiag, ← hEq]
  simp [mul_assoc]

end MatrixRank

section DirectLimit

variable (K : Type u) [Field K]

abbrev Raw := Σ n : ℕ+, Mat K n

def rawRel (x y : Raw K) : Prop :=
  amplify y.1 x.2 = castMat (mul_comm y.1 x.1) (amplify x.1 y.2)

lemma rawRel_refl (x : Raw K) : rawRel K x x := by
  simp [rawRel]

lemma rawRel_symm {x y : Raw K} (h : rawRel K x y) : rawRel K y x := by
  unfold rawRel at h ⊢
  have h' := congrArg (castMat (mul_comm x.1 y.1)) h
  rw [castMat_castMat, castMat_rfl] at h'
  exact h'.symm

lemma rawRel_trans {x y z : Raw K} (hxy : rawRel K x y) (hyz : rawRel K y z) : rawRel K x z := by
  rcases x with ⟨n, A⟩
  rcases y with ⟨m, B⟩
  rcases z with ⟨p, C⟩
  unfold rawRel at hxy hyz ⊢
  dsimp at hxy hyz ⊢
  have h1 := congrArg (amplify p) hxy
  rw [amplify_amplify, amplify_castMat, amplify_amplify, castMat_castMat] at h1
  have h2 := congrArg (amplify n) hyz
  rw [amplify_amplify, amplify_castMat, amplify_amplify, castMat_castMat] at h2
  have hA : castMat (by ac_rfl : n * (m * p) = n * p * m) (amplify (m * p) A) =
      amplify m (amplify p A) := by
    rw [amplify_amplify, ← castMat_amplify_eq (mul_comm m p) A, castMat_castMat]
  have hB : castMat (by ac_rfl : m * (n * p) = n * p * m) (amplify (n * p) B) =
      castMat (by ac_rfl : m * (p * n) = n * p * m) (amplify (p * n) B) := by
    rw [← castMat_amplify_eq (mul_comm n p) B, castMat_castMat]
  have hC : castMat (by ac_rfl : p * (m * n) = n * p * m) (amplify (m * n) C) =
      amplify m (castMat (mul_comm p n) (amplify n C)) := by
    rw [amplify_castMat, amplify_amplify, ← castMat_amplify_eq (mul_comm m n) C,
      castMat_castMat, castMat_castMat]
  apply amplify_injective m
  rw [← hA]
  have h1' := congrArg (castMat (by ac_rfl : n * m * p = n * p * m)) h1
  rw [castMat_castMat, castMat_castMat] at h1'
  rw [h1', hB]
  have h2' := congrArg (castMat (by ac_rfl : m * p * n = n * p * m)) h2
  rw [castMat_castMat, castMat_castMat] at h2'
  rw [h2', hC]

def rawSetoid : Setoid (Raw K) where
  r := rawRel K
  iseqv := ⟨rawRel_refl K, rawRel_symm K, rawRel_trans K⟩

abbrev D := Quotient (rawSetoid K)

variable {K}

def mkD {n : ℕ+} (A : Mat K n) : D K := Quotient.mk (rawSetoid K) ⟨n, A⟩

lemma mkD_eq_iff {n m : ℕ+} (A : Mat K n) (B : Mat K m) :
    mkD A = mkD B ↔ amplify m A = castMat (mul_comm m n) (amplify n B) :=
  Quotient.eq (r := rawSetoid K)

lemma mkD_castMat {n m : ℕ+} (h : n = m) (A : Mat K n) :
    mkD (castMat h A) = mkD A := by
  subst h; rfl

lemma mkD_amplify {n : ℕ+} (k : ℕ+) (A : Mat K n) :
    mkD (amplify k A) = mkD A := by
  rw [mkD_eq_iff, amplify_amplify, ← castMat_amplify_eq (mul_comm k n) A, castMat_castMat]

lemma exists_common2 (x y : D K) :
    ∃ (N : ℕ+) (A B : Mat K N), x = mkD A ∧ y = mkD B := by
  refine Quotient.inductionOn₂ x y fun ⟨n, A⟩ ⟨m, B⟩ => ?_
  refine ⟨n * m, amplify m A, castMat (mul_comm m n) (amplify n B), ?_, ?_⟩
  · exact (mkD_amplify m A).symm
  · rw [mkD_castMat, mkD_amplify]; rfl

lemma exists_common3 (x y z : D K) :
    ∃ (N : ℕ+) (A B C : Mat K N), x = mkD A ∧ y = mkD B ∧ z = mkD C := by
  obtain ⟨n, A, B, hx, hy⟩ := exists_common2 x y
  refine Quotient.inductionOn z fun ⟨m, C⟩ => ?_
  refine ⟨n * m, amplify m A, amplify m B, castMat (mul_comm m n) (amplify n C), ?_, ?_, ?_⟩
  · rw [hx, mkD_amplify]
  · rw [hy, mkD_amplify]
  · rw [mkD_castMat, mkD_amplify]; rfl

lemma exists_common4 (w x y z : D K) :
    ∃ (N : ℕ+) (A B C E : Mat K N), w = mkD A ∧ x = mkD B ∧ y = mkD C ∧ z = mkD E := by
  obtain ⟨n, A, B, C, hw, hx, hy⟩ := exists_common3 w x y
  refine Quotient.inductionOn z fun ⟨m, E⟩ => ?_
  refine ⟨n * m, amplify m A, amplify m B, amplify m C,
    castMat (mul_comm m n) (amplify n E), ?_, ?_, ?_, ?_⟩
  · rw [hw, mkD_amplify]
  · rw [hx, mkD_amplify]
  · rw [hy, mkD_amplify]
  · rw [mkD_castMat, mkD_amplify]; rfl

lemma raw_op_wd {n₁ n₂ m₁ m₂ : ℕ+} {A₁ : Mat K n₁} {A₂ : Mat K n₂}
    {B₁ : Mat K m₁} {B₂ : Mat K m₂}
    (hA : rawRel K ⟨n₁, A₁⟩ ⟨n₂, A₂⟩) (hB : rawRel K ⟨m₁, B₁⟩ ⟨m₂, B₂⟩) :
    amplify (n₂ * m₂) (amplify m₁ A₁) =
      castMat (mul_comm (n₂ * m₂) (n₁ * m₁)) (amplify (n₁ * m₁) (amplify m₂ A₂)) ∧
    amplify (n₂ * m₂) (castMat (mul_comm m₁ n₁) (amplify n₁ B₁)) =
      castMat (mul_comm (n₂ * m₂) (n₁ * m₁))
        (amplify (n₁ * m₁) (castMat (mul_comm m₂ n₂) (amplify n₂ B₂))) := by
  unfold rawRel at hA hB
  dsimp at hA hB
  constructor
  · have h1 := congrArg (amplify (m₁ * m₂)) hA
    rw [amplify_amplify, amplify_castMat, amplify_amplify, castMat_castMat] at h1
    have hL : amplify (n₂ * m₂) (amplify m₁ A₁) =
        castMat (by ac_rfl : n₁ * (n₂ * (m₁ * m₂)) = n₁ * m₁ * (n₂ * m₂))
          (amplify (n₂ * (m₁ * m₂)) A₁) := by
      rw [amplify_amplify, ← castMat_amplify_eq (by ac_rfl : m₁ * (n₂ * m₂) = n₂ * (m₁ * m₂)) A₁,
        castMat_castMat]
    have hR : castMat (mul_comm (n₂ * m₂) (n₁ * m₁)) (amplify (n₁ * m₁) (amplify m₂ A₂)) =
        castMat (by ac_rfl : n₂ * (n₁ * (m₁ * m₂)) = n₁ * m₁ * (n₂ * m₂))
          (amplify (n₁ * (m₁ * m₂)) A₂) := by
      rw [amplify_amplify, ← castMat_amplify_eq (by ac_rfl : m₂ * (n₁ * m₁) = n₁ * (m₁ * m₂)) A₂,
        castMat_castMat, castMat_castMat]
    rw [hL, hR]
    have h1' := congrArg (castMat (by ac_rfl : n₁ * n₂ * (m₁ * m₂) = n₁ * m₁ * (n₂ * m₂))) h1
    rw [castMat_castMat, castMat_castMat] at h1'
    exact h1'
  · have h2 := congrArg (amplify (n₁ * n₂)) hB
    rw [amplify_amplify, amplify_castMat, amplify_amplify, castMat_castMat] at h2
    have hL : amplify (n₂ * m₂) (castMat (mul_comm m₁ n₁) (amplify n₁ B₁)) =
        castMat (by ac_rfl : m₁ * (m₂ * (n₁ * n₂)) = n₁ * m₁ * (n₂ * m₂))
          (amplify (m₂ * (n₁ * n₂)) B₁) := by
      rw [amplify_castMat, amplify_amplify,
        ← castMat_amplify_eq (by ac_rfl : n₁ * (n₂ * m₂) = m₂ * (n₁ * n₂)) B₁,
        castMat_castMat, castMat_castMat]
    have hR : castMat (mul_comm (n₂ * m₂) (n₁ * m₁))
        (amplify (n₁ * m₁) (castMat (mul_comm m₂ n₂) (amplify n₂ B₂))) =
        castMat (by ac_rfl : m₂ * (m₁ * (n₁ * n₂)) = n₁ * m₁ * (n₂ * m₂))
          (amplify (m₁ * (n₁ * n₂)) B₂) := by
      rw [amplify_castMat, amplify_amplify,
        ← castMat_amplify_eq (by ac_rfl : n₂ * (n₁ * m₁) = m₁ * (n₁ * n₂)) B₂,
        castMat_castMat, castMat_castMat, castMat_castMat]
    rw [hL, hR]
    have h2' := congrArg (castMat (by ac_rfl : m₁ * m₂ * (n₁ * n₂) = n₁ * m₁ * (n₂ * m₂))) h2
    rw [castMat_castMat, castMat_castMat] at h2'
    exact h2'

instance : Zero (D K) := ⟨mkD (0 : Mat K 1)⟩
instance : One (D K) := ⟨mkD (1 : Mat K 1)⟩

instance : Neg (D K) :=
  ⟨Quotient.map (fun x => ⟨x.1, -x.2⟩) fun x y h => by
    change rawRel K x y at h
    show rawRel K ⟨x.1, -x.2⟩ ⟨y.1, -y.2⟩
    unfold rawRel at h ⊢
    dsimp at h ⊢
    rw [amplify_neg, amplify_neg, castMat_neg, h]⟩

instance : Add (D K) :=
  ⟨Quotient.map₂
    (fun x y => ⟨x.1 * y.1, amplify y.1 x.2 + castMat (mul_comm y.1 x.1) (amplify x.1 y.2)⟩)
    fun x₁ x₂ hx y₁ y₂ hy => by
      obtain ⟨hA, hB⟩ := raw_op_wd hx hy
      show amplify (x₂.1 * y₂.1) (amplify y₁.1 x₁.2 + castMat _ (amplify x₁.1 y₁.2)) =
        castMat _ (amplify (x₁.1 * y₁.1) (amplify y₂.1 x₂.2 + castMat _ (amplify x₂.1 y₂.2)))
      rw [amplify_add, amplify_add, castMat_add, hA, hB]⟩

instance : Mul (D K) :=
  ⟨Quotient.map₂
    (fun x y => ⟨x.1 * y.1, amplify y.1 x.2 * castMat (mul_comm y.1 x.1) (amplify x.1 y.2)⟩)
    fun x₁ x₂ hx y₁ y₂ hy => by
      obtain ⟨hA, hB⟩ := raw_op_wd hx hy
      show amplify (x₂.1 * y₂.1) (amplify y₁.1 x₁.2 * castMat _ (amplify x₁.1 y₁.2)) =
        castMat _ (amplify (x₁.1 * y₁.1) (amplify y₂.1 x₂.2 * castMat _ (amplify x₂.1 y₂.2)))
      rw [amplify_mul, amplify_mul, castMat_mul, hA, hB]⟩

lemma mkD_zero (n : ℕ+) : (0 : D K) = mkD (0 : Mat K n) := by
  change mkD (0 : Mat K 1) = mkD (0 : Mat K n)
  rw [mkD_eq_iff, amplify_zero, amplify_zero, castMat_zero]

lemma mkD_one (n : ℕ+) : (1 : D K) = mkD (1 : Mat K n) := by
  change mkD (1 : Mat K 1) = mkD (1 : Mat K n)
  rw [mkD_eq_iff, amplify_one, amplify_one, castMat_one]

lemma mkD_neg {n : ℕ+} (A : Mat K n) : -mkD A = mkD (-A) := rfl

lemma mkD_add {n : ℕ+} (A B : Mat K n) : mkD A + mkD B = mkD (A + B) := by
  change mkD (amplify n A + castMat rfl (amplify n B)) = mkD (A + B)
  rw [castMat_rfl, ← amplify_add, mkD_amplify]

lemma mkD_mul {n : ℕ+} (A B : Mat K n) : mkD A * mkD B = mkD (A * B) := by
  change mkD (amplify n A * castMat rfl (amplify n B)) = mkD (A * B)
  rw [castMat_rfl, ← amplify_mul, mkD_amplify]

instance : Ring (D K) :=
  Ring.ofMinimalAxioms
    (add_assoc := fun x y z => by
      obtain ⟨N, A, B, C, rfl, rfl, rfl⟩ := exists_common3 x y z
      simp only [mkD_add, add_assoc])
    (zero_add := fun x => by
      refine Quotient.inductionOn x fun ⟨N, A⟩ => ?_
      change (0 : D K) + mkD A = mkD A
      rw [mkD_zero N, mkD_add, zero_add])
    (neg_add_cancel := fun x => by
      refine Quotient.inductionOn x fun ⟨N, A⟩ => ?_
      change -mkD A + mkD A = 0
      rw [mkD_neg, mkD_add, neg_add_cancel, ← mkD_zero N])
    (mul_assoc := fun x y z => by
      obtain ⟨N, A, B, C, rfl, rfl, rfl⟩ := exists_common3 x y z
      simp only [mkD_mul, mul_assoc])
    (one_mul := fun x => by
      refine Quotient.inductionOn x fun ⟨N, A⟩ => ?_
      change (1 : D K) * mkD A = mkD A
      rw [mkD_one N, mkD_mul, one_mul])
    (mul_one := fun x => by
      refine Quotient.inductionOn x fun ⟨N, A⟩ => ?_
      change mkD A * (1 : D K) = mkD A
      rw [mkD_one N, mkD_mul, mul_one])
    (left_distrib := fun x y z => by
      obtain ⟨N, A, B, C, rfl, rfl, rfl⟩ := exists_common3 x y z
      simp only [mkD_add, mkD_mul, left_distrib])
    (right_distrib := fun x y z => by
      obtain ⟨N, A, B, C, rfl, rfl, rfl⟩ := exists_common3 x y z
      simp only [mkD_add, mkD_mul, right_distrib])

lemma mkD_sub {n : ℕ+} (A B : Mat K n) : mkD A - mkD B = mkD (A - B) := by
  rw [sub_eq_add_neg, mkD_neg, mkD_add, ← sub_eq_add_neg]

def toD (n : ℕ+) : Mat K n →+* D K where
  toFun := mkD
  map_one' := (mkD_one n).symm
  map_mul' := fun A B => (mkD_mul A B).symm
  map_zero' := (mkD_zero n).symm
  map_add' := fun A B => (mkD_add A B).symm

noncomputable instance : Dist (D K) :=
  ⟨Quotient.lift₂
    (fun x y => rankDist (amplify y.1 x.2) (castMat (mul_comm y.1 x.1) (amplify x.1 y.2)))
    fun x₁ y₁ x₂ y₂ hx hy => by
      obtain ⟨hA, hB⟩ := raw_op_wd hx hy
      calc rankDist (amplify y₁.1 x₁.2) (castMat _ (amplify x₁.1 y₁.2))
          = rankDist (amplify (x₂.1 * y₂.1) (amplify y₁.1 x₁.2))
              (amplify (x₂.1 * y₂.1) (castMat _ (amplify x₁.1 y₁.2))) :=
            (rankDist_amplify _ _ _).symm
        _ = rankDist (castMat _ (amplify (x₁.1 * y₁.1) (amplify y₂.1 x₂.2)))
              (castMat _ (amplify (x₁.1 * y₁.1) (castMat _ (amplify x₂.1 y₂.2)))) := by
            rw [hA, hB]
        _ = rankDist (amplify (x₁.1 * y₁.1) (amplify y₂.1 x₂.2))
              (amplify (x₁.1 * y₁.1) (castMat _ (amplify x₂.1 y₂.2))) :=
            rankDist_castMat _ _ _
        _ = rankDist (amplify y₂.1 x₂.2) (castMat _ (amplify x₂.1 y₂.2)) :=
            rankDist_amplify _ _ _⟩

lemma dist_mkD {n : ℕ+} (A B : Mat K n) : dist (mkD A) (mkD B) = rankDist A B := by
  change rankDist (amplify n A) (castMat rfl (amplify n B)) = rankDist A B
  rw [castMat_rfl, rankDist_amplify]

noncomputable instance : MetricSpace (D K) where
  dist_self x := by
    refine Quotient.inductionOn x fun ⟨N, A⟩ => ?_
    change dist (mkD A) (mkD A) = 0
    rw [dist_mkD, rankDist_self]
  dist_comm x y := by
    obtain ⟨N, A, B, rfl, rfl⟩ := exists_common2 x y
    rw [dist_mkD, dist_mkD, rankDist_comm]
  dist_triangle x y z := by
    obtain ⟨N, A, B, C, rfl, rfl, rfl⟩ := exists_common3 x y z
    rw [dist_mkD, dist_mkD, dist_mkD]
    exact rankDist_triangle A B C
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨N, A, B, rfl, rfl⟩ := exists_common2 x y
    rw [dist_mkD] at h
    rw [eq_of_rankDist_eq_zero h]

lemma dist_D_sub_le (a a' b b' : D K) : dist (a - b) (a' - b') ≤ dist a a' + dist b b' := by
  obtain ⟨N, A, A', B, B', rfl, rfl, rfl, rfl⟩ := exists_common4 a a' b b'
  simp only [mkD_sub, dist_mkD]
  exact rankDist_sub_le A A' B B'

lemma dist_D_add_le (a a' b b' : D K) : dist (a + b) (a' + b') ≤ dist a a' + dist b b' := by
  obtain ⟨N, A, A', B, B', rfl, rfl, rfl, rfl⟩ := exists_common4 a a' b b'
  simp only [mkD_add, dist_mkD]
  exact rankDist_add_le A A' B B'

lemma dist_D_neg (a b : D K) : dist (-a) (-b) = dist a b := by
  obtain ⟨N, A, B, rfl, rfl⟩ := exists_common2 a b
  simp only [mkD_neg, dist_mkD]
  exact rankDist_neg A B

lemma dist_D_mul_left_le (c a b : D K) : dist (c * a) (c * b) ≤ dist a b := by
  obtain ⟨N, C, A, B, rfl, rfl, rfl⟩ := exists_common3 c a b
  simp only [mkD_mul, dist_mkD]
  exact rankDist_mul_left_le C A B

lemma dist_D_mul_right_le (c a b : D K) : dist (a * c) (b * c) ≤ dist a b := by
  obtain ⟨N, C, A, B, rfl, rfl, rfl⟩ := exists_common3 c a b
  simp only [mkD_mul, dist_mkD]
  exact rankDist_mul_right_le C A B

lemma dist_D_mul_le (a a' b b' : D K) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' :=
  calc dist (a * b) (a' * b')
      ≤ dist (a * b) (a' * b) + dist (a' * b) (a' * b') := dist_triangle _ _ _
    _ ≤ dist a a' + dist b b' :=
        add_le_add (dist_D_mul_right_le b a a') (dist_D_mul_left_le a' b b')

instance : IsUniformAddGroup (D K) where
  uniformContinuous_sub := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun p q hpq => ?_⟩
    rw [Prod.dist_eq] at hpq
    have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
    have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
    calc dist (p.1 - p.2) (q.1 - q.2)
        ≤ dist p.1 q.1 + dist p.2 q.2 := dist_D_sub_le p.1 q.1 p.2 q.2
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

instance : IsTopologicalRing (D K) where
  continuous_add := by
    refine UniformContinuous.continuous ?_
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun p q hpq => ?_⟩
    rw [Prod.dist_eq] at hpq
    have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
    have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
    calc dist (p.1 + p.2) (q.1 + q.2)
        ≤ dist p.1 q.1 + dist p.2 q.2 := dist_D_add_le p.1 q.1 p.2 q.2
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  continuous_neg := by
    refine UniformContinuous.continuous ?_
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    exact ⟨ε, hε, fun a b hab => by rwa [dist_D_neg]⟩
  continuous_mul := by
    refine UniformContinuous.continuous ?_
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun p q hpq => ?_⟩
    rw [Prod.dist_eq] at hpq
    have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
    have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
    calc dist (p.1 * p.2) (q.1 * q.2)
        ≤ dist p.1 q.1 + dist p.2 q.2 := dist_D_mul_le p.1 q.1 p.2 q.2
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

end DirectLimit

section CompletionProps

variable {K : Type u} [Field K]

abbrev C (K : Type u) [Field K] := UniformSpace.Completion (D K)

noncomputable def ι (n : ℕ+) : Mat K n →+* C K :=
  UniformSpace.Completion.coeRingHom.comp (toD n)

lemma ι_amplify (n k : ℕ+) (A : Mat K n) : ι (n * k) (amplify k A) = ι n A := by
  change ((mkD (amplify k A) : D K) : C K) = ((mkD A : D K) : C K)
  rw [mkD_amplify]

lemma dist_ι (n : ℕ+) (A B : Mat K n) : dist (ι n A) (ι n B) = rankDist A B := by
  change dist ((mkD A : D K) : C K) ((mkD B : D K) : C K) = rankDist A B
  rw [UniformSpace.Completion.dist_eq, dist_mkD]

lemma dense_union_ι : Dense (⋃ n : ℕ+, Set.range (ι (K := K) n)) := by
  refine (UniformSpace.Completion.denseRange_coe (α := D K)).mono ?_
  rintro _ ⟨x, rfl⟩
  refine Quotient.inductionOn x fun ⟨n, A⟩ => ?_
  exact Set.mem_iUnion.mpr ⟨n, A, rfl⟩

lemma dist_C_mul_left_le (a x y : C K) : dist (a * x) (a * y) ≤ dist x y := by
  refine UniformSpace.Completion.induction_on₃ a x y
    (isClosed_le (by fun_prop) (by fun_prop)) fun a x y => ?_
  rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_mul,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact dist_D_mul_left_le a x y

lemma dist_C_mul_right_le (a x y : C K) : dist (x * a) (y * a) ≤ dist x y := by
  refine UniformSpace.Completion.induction_on₃ a x y
    (isClosed_le (by fun_prop) (by fun_prop)) fun a x y => ?_
  rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_mul,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact dist_D_mul_right_le a x y

lemma unit_dist_C (u : (C K)ˣ) (x y : C K) :
    dist (u.val * x) (u.val * y) = dist x y ∧ dist (x * u.val) (y * u.val) = dist x y := by
  constructor
  · apply le_antisymm (dist_C_mul_left_le u.val x y)
    calc dist x y = dist (u.inv * (u.val * x)) (u.inv * (u.val * y)) := by
            simp [← mul_assoc]
      _ ≤ dist (u.val * x) (u.val * y) := dist_C_mul_left_le u.inv _ _
  · apply le_antisymm (dist_C_mul_right_le u.val x y)
    calc dist x y = dist ((x * u.val) * u.inv) ((y * u.val) * u.inv) := by
            simp [mul_assoc]
      _ ≤ dist (x * u.val) (y * u.val) := dist_C_mul_right_le u.inv _ _

lemma rank_diag_lt {n : ℕ+} (m : ℕ) (hm : m ≤ (n : ℕ)) :
    (Matrix.diagonal (fun i : Fin (n : ℕ) => if i.val < m then (1 : K) else 0)).rank = m := by
  classical
  rw [Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin (n : ℕ) // (if i.val < m then (1 : K) else 0) ≠ 0} =
      (Finset.univ.filter fun i : Fin (n : ℕ) => i.val < m).card := by
    rw [Fintype.card_subtype]
    congr 1; ext i; simp
  rw [hcard]
  have heq : (Finset.univ.filter fun i : Fin (n : ℕ) => i.val < m).card = m := by
    have hbij : (Finset.univ.filter fun i : Fin (n : ℕ) => i.val < m) =
        (Finset.univ : Finset (Fin m)).map
          ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩, fun a b h => by
            ext; simpa using congrArg Fin.val h⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact heq

lemma exists_small_pos (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ+) (A : Mat K n), 0 < dist (ι n A) 0 ∧ dist (ι n A) 0 < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  let A : Mat K n := Matrix.diagonal (fun i : Fin (n : ℕ) => if i.val < 1 then (1 : K) else 0)
  refine ⟨n, A, ?_, ?_⟩
  · rw [← (ι n).map_zero, dist_ι, rankDist, sub_zero, rank_diag_lt 1 n.pos]
    positivity
  · rw [← (ι n).map_zero, dist_ι, rankDist, sub_zero, rank_diag_lt 1 n.pos]
    simpa [n] using hk

def pow2PNat : ℕ → ℕ+
  | 0 => 1
  | k + 1 => pow2PNat k * 2

@[simp] lemma pow2PNat_val (k : ℕ) : ((pow2PNat k : ℕ+) : ℕ) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow2PNat, ih, pow_succ]

lemma amplify_two_diag_lt (n : ℕ+) (m : ℕ) :
    amplify (K := K) 2 (Matrix.diagonal (fun i : Fin (n : ℕ) => if i.val < m then (1 : K) else 0)) =
      Matrix.diagonal (fun i : Fin ((n * 2 : ℕ+) : ℕ) => if i.val < 2 * m then (1 : K) else 0) := by
  ext i j
  simp only [amplify_apply, Matrix.diagonal_apply, PNat.val_ofNat]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), mul_comm m 2]
  · simp only [hij, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hij
      apply Fin.ext
      have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val h2
      omega
    all_goals rfl

lemma exists_idempotent_rank (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ e : C K, e * e = e ∧ dist e 0 = t := by
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · refine ⟨1, mul_one 1, ?_⟩
    rw [← (ι (K := K) 1).map_one, ← (ι (K := K) 1).map_zero, dist_ι, rankDist, sub_zero,
      Matrix.rank_one, Fintype.card_fin]
    simp
  · let m : ℕ → ℕ := fun k => ⌊t * (2 : ℝ) ^ k⌋₊
    let P : ∀ k : ℕ, Mat K (pow2PNat k) :=
      fun k => Matrix.diagonal (fun i => if i.val < m k then (1 : K) else 0)
    let eSeq : ℕ → C K := fun k => ι (pow2PNat k) (P k)
    have hm_le : ∀ k : ℕ, m k ≤ 2 ^ k := fun k => by
      have h1 : t * (2 : ℝ) ^ k < (2 : ℝ) ^ k := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have h2 : (m k : ℝ) ≤ t * (2 : ℝ) ^ k :=
        Nat.floor_le (mul_nonneg ht.1 (by positivity))
      exact_mod_cast (h2.trans h1.le)
    have hP_idem : ∀ k : ℕ, P k * P k = P k := fun k => by
      ext i j
      simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp
    have he_idem : ∀ k : ℕ, eSeq k * eSeq k = eSeq k := fun k => by
      simp only [eSeq, ← (ι (pow2PNat k)).map_mul, hP_idem]
    have hstep : ∀ k : ℕ, dist (eSeq k) (eSeq (k + 1)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k
      let Q : Mat K (pow2PNat k * 2) :=
        Matrix.diagonal (fun i => if i.val < m (k + 1) then (1 : K) else 0)
      change dist (ι (pow2PNat k) (P k)) (ι (pow2PNat k * 2) Q) ≤ _
      rw [← ι_amplify (pow2PNat k) 2 (P k), dist_ι, rankDist]
      have hm_step : 2 * m k ≤ m (k + 1) ∧ m (k + 1) ≤ 2 * m k + 1 := by
        have hfl := Nat.floor_le (mul_nonneg ht.1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k))
        have hlt := Nat.lt_floor_add_one (t * (2 : ℝ) ^ k)
        constructor
        · apply Nat.le_floor
          push_cast
          rw [pow_succ]
          linarith
        · have : t * (2 : ℝ) ^ (k + 1) < ((2 * m k + 1).succ : ℝ) := by
            push_cast
            rw [pow_succ]
            linarith
          exact Nat.lt_succ_iff.mp (Nat.floor_lt (mul_nonneg ht.1 (by positivity)) |>.mpr this)
      have hsub : amplify 2 (P k) - Q =
          Matrix.diagonal (fun i : Fin ((pow2PNat k * 2 : ℕ+) : ℕ) =>
            (if i.val < 2 * m k then (1 : K) else 0) -
            (if i.val < m (k + 1) then (1 : K) else 0)) := by
        rw [show P k = Matrix.diagonal (fun i => if i.val < m k then (1 : K) else 0) from rfl,
          amplify_two_diag_lt]
        ext i j
        simp only [Q, Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      have hrank : (amplify 2 (P k) - Q).rank ≤ 1 := by
        classical
        rw [hsub, Matrix.rank_diagonal]
        have hsub_fin : Fintype.card {i : Fin ((pow2PNat k * 2 : ℕ+) : ℕ) //
            ((if i.val < 2 * m k then (1 : K) else 0) -
             (if i.val < m (k + 1) then (1 : K) else 0)) ≠ 0} ≤
            Fintype.card {i : Fin ((pow2PNat k * 2 : ℕ+) : ℕ) // i.val = 2 * m k} := by
          apply Fintype.card_le_of_injective
            (fun x => ⟨x.1, by
              have hx := x.2
              by_cases hlt1 : x.1.val < 2 * m k
              · have hlt2 : x.1.val < m (k + 1) := lt_of_lt_of_le hlt1 hm_step.1
                simp [hlt1, hlt2] at hx
              · by_cases hlt2 : x.1.val < m (k + 1)
                · omega
                · simp [hlt1, hlt2] at hx⟩)
          intro a b hab
          ext
          exact congrArg (fun z => z.1.val) hab
        have hle1 : Fintype.card {i : Fin ((pow2PNat k * 2 : ℕ+) : ℕ) // i.val = 2 * m k} ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b => by ext; omega
        exact hsub_fin.trans hle1
      have hden : (((pow2PNat k * 2 : ℕ+) : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        rw [PNat.mul_coe, pow2PNat_val, PNat.val_ofNat, ← pow_succ]
      rw [hden]
      have hcast : ((amplify 2 (P k) - Q).rank : ℝ) ≤ 1 := by exact_mod_cast hrank
      calc ((amplify 2 (P k) - Q).rank : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)
          ≤ 1 / ((2 ^ (k + 1) : ℕ) : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
            push_cast
            rw [pow_succ', one_div_pow]
            ring
    have hcauchy : CauchySeq eSeq :=
      cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) hstep
    obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨e, ?_, ?_⟩
    · have hmul : Tendsto (fun k => eSeq k * eSeq k) atTop (nhds (e * e)) := he.mul he
      have hmul' : Tendsto (fun k => eSeq k * eSeq k) atTop (nhds e) := by
        simpa [he_idem] using he
      exact tendsto_nhds_unique hmul hmul'
    · have hdist : Tendsto (fun k => dist (eSeq k) 0) atTop (nhds (dist e 0)) :=
        he.dist tendsto_const_nhds
      have hdist_val : ∀ k, dist (eSeq k) 0 = (m k : ℝ) / (2 : ℝ) ^ k := fun k => by
        rw [← (ι (pow2PNat k)).map_zero, dist_ι, rankDist, sub_zero,
          rank_diag_lt (m k) (by simpa using hm_le k), pow2PNat_val]
        push_cast; rfl
      have hdist_t : Tendsto (fun k => dist (eSeq k) 0) atTop (nhds t) := by
        simp_rw [hdist_val]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun k => t - (1 / 2 : ℝ) ^ k) (h := fun _ => t) ?_ tendsto_const_nhds ?_ ?_
        · have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using tendsto_const_nhds.sub h0
        · intro k
          dsimp only
          have hlt := Nat.lt_floor_add_one (t * (2 : ℝ) ^ k)
          have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [one_div_pow, le_div_iff₀ hpos, sub_mul, one_div_mul_cancel hpos.ne']
          linarith
        · intro k
          dsimp only
          have hle := Nat.floor_le (mul_nonneg ht.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))
          have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          exact (div_le_iff₀ hpos).mpr hle
      exact tendsto_nhds_unique hdist hdist_t

end CompletionProps

end OMA_mo_129067_Proof

theorem OMA.solution : type_of% @OMA.S_mo_129067.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro n k A B
    exact OMA_mo_129067_Proof.rankDist_amplify k A B
  · intro n A
    exact OMA_mo_129067_Proof.exists_unit_mul_diagonal_mul_unit A
  · refine ⟨OMA_mo_129067_Proof.C K, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA_mo_129067_Proof.ι, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA_mo_129067_Proof.ι_amplify
    · exact OMA_mo_129067_Proof.dist_ι
    · exact OMA_mo_129067_Proof.dense_union_ι
    · exact OMA_mo_129067_Proof.unit_dist_C
    · exact OMA_mo_129067_Proof.exists_small_pos
    · exact OMA_mo_129067_Proof.exists_idempotent_rank
