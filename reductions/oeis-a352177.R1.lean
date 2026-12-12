import OMAStatements.S_oeis_a352177

-- Credit: @dywsy21
-- Encode the first row by a natural number, with the diagonal in bit zero.
-- The proposed separating level is (5/2)^n / 8. All three tests use integers.
namespace OMA.R_oeis_a352177_R1

open Matrix OMA.S_oeis_a352177

-- Construct a nonsingular word with a vector that it contracts sufficiently.
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∃ k : ℕ, k < 2^n ∧
    let A : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => if k.testBit (Nat.dist i.val j.val) then 1 else 0
    A.det ≠ 0 ∧ ∃ x : Fin n → ℤ,
      5^n * (∑ i, (A.mulVec x i)^2) < 8 * 2^n * (∑ i, (x i)^2)

-- Rigidity of the first two coefficients of the Gram characteristic polynomial.
-- Below the level even whole orbits of punctured circulants can coincide.
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let p := fun k : ℕ =>
      let A : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of fun i j => if k.testBit (Nat.dist i.val j.val) then 1 else 0
      (Aᵀ * A).charpoly
    ∀ k l : ℕ, k < 2^n → l < 2^n →
      (p k).coeff 0 ≠ 0 → (p l).coeff 0 ≠ 0 →
      (p k).coeff 1 * (p l).coeff 0 = (p l).coeff 1 * (p k).coeff 0 →
      5^n * |(p k).coeff 0| < 8 * 2^n * |(p k).coeff 1| → k = l

-- Finite coefficient tests, one word at a time. The tables start at index zero.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 9 → ∀ k : ℕ, k < 2^n →
    let A : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => if k.testBit (Nat.dist i.val j.val) then 1 else 0
    let p := (Aᵀ * A).charpoly
    let b := ([0, 1, 2, 7, 10, 37, 34, 107, 262, 661] : List ℤ).getD n 0
    let W := ([∅, {1}, {1, 2}, {3}, {3, 13}, {29}, {26, 38, 60}, {27},
      {86}, {343, 477}] : List (Finset ℕ)).getD n ∅
    (p.coeff 0 ≠ 0 → |p.coeff 1| ≤ b * |p.coeff 0|) ∧
      (k ∈ W ↔ p.coeff 0 ≠ 0 ∧ |p.coeff 1| = b * |p.coeff 0|)

variable {n : ℕ}

lemma contraction (M : Matrix (Fin n) (Fin n) ℚ) (hm : M.det ≠ 0) (x : Fin n → ℚ) :
    (∑ i, (x i)^2) ≤ score M * ∑ i, (M.mulVec x i)^2 := by
  have hi : M⁻¹.mulVec (M.mulVec x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), one_mulVec]
  unfold score
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  conv_lhs => rw [← hi]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M⁻¹ i j) (M.mulVec x)

lemma score_large (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0) (x : Fin n → ℤ)
    (hx : 5^n * (∑ i, (A.mulVec x i)^2) < 8 * 2^n * (∑ i, (x i)^2)) :
    (5 : ℚ)^n < 8 * 2^n * score (A.map (Int.castRingHom ℚ)) := by
  let f := Int.castRingHom ℚ
  let M := A.map f
  have hm : M.det ≠ 0 := by
    change (f.mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast ha
  have h : (5 : ℚ)^n * (∑ i, (M.mulVec (f ∘ x) i)^2) <
      8 * 2^n * (∑ i, (f (x i))^2) := by
    simp only [M, ← RingHom.map_mulVec]
    have hxq := (Int.cast_lt (R := ℚ)).mpr hx
    push_cast at hxq
    exact hxq
  have hc := contraction M hm (f ∘ x)
  by_contra! hle
  apply h.not_ge
  calc
    _ ≤ 8 * 2^n * (score M * ∑ i, (M.mulVec (f ∘ x) i)^2) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 8 * 2^n * score M * (∑ i, (M.mulVec (f ∘ x) i)^2) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

lemma gram_coeff (M : Matrix (Fin n) (Fin n) ℚ) (hm : M.det ≠ 0) :
    (Mᵀ * M).charpoly.coeff 1 = -score M * (Mᵀ * M).charpoly.coeff 0 := by
  let G := Mᵀ * M
  have hg : IsUnit G.det := by
    simp [G, det_mul, det_transpose, isUnit_iff_ne_zero, hm]
  have ht : G⁻¹.trace = score M := by
    simp only [G, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, score, sq]
  let c := (-1 : ℚ)^Fintype.card (Fin n) * G.det
  have hp : G.charpoly = Polynomial.C c * G⁻¹.charpolyRev := by
    have hu : IsUnit G⁻¹ := G.isUnit_nonsing_inv_iff.mpr (G.isUnit_iff_isUnit_det.mpr hg)
    have hi := Matrix.charpoly_inv G⁻¹ hu
    rw [G.nonsing_inv_nonsing_inv hg, ← Matrix.det_nonsing_inv,
      G.nonsing_inv_nonsing_inv hg] at hi
    simpa [c] using hi
  have hz : G.charpoly.coeff 0 = c := by
    rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
      eval_charpolyRev, mul_one]
  change G.charpoly.coeff 1 = -score M * G.charpoly.coeff 0
  rw [hz, hp, Polynomial.coeff_C_mul, coeff_charpolyRev_eq_neg_trace, ht, mul_comm]

lemma cast_gram (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0) :
    (((Aᵀ * A).charpoly.coeff 1 : ℤ) : ℚ) =
      -score (A.map (Int.castRingHom ℚ)) * ((Aᵀ * A).charpoly.coeff 0 : ℤ) := by
  let f := Int.castRingHom ℚ
  have hm : (f.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast ha
  have h := gram_coeff (A.map f) hm
  rw [← Matrix.transpose_map, ← Matrix.map_mul, Matrix.charpoly_map,
    Polynomial.coeff_map, Polynomial.coeff_map] at h
  exact h

lemma gram_zero (A : Matrix (Fin n) (Fin n) ℤ) :
    (Aᵀ * A).charpoly.coeff 0 ≠ 0 ↔ A.det ≠ 0 := by
  have hd : (Aᵀ * A).det ≠ 0 ↔ A.det ≠ 0 := by
    simp [det_mul, det_transpose]
  rw [← hd, det_eq_sign_charpoly_coeff (Aᵀ * A)]
  simp

lemma abs_gram (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0) :
    (↑|(Aᵀ * A).charpoly.coeff 1| : ℚ) =
      score (A.map (Int.castRingHom ℚ)) * ↑|(Aᵀ * A).charpoly.coeff 0| := by
  have hn : 0 ≤ score (A.map (Int.castRingHom ℚ)) := by unfold score; positivity
  rw [Int.cast_abs, Int.cast_abs, cast_gram A ha, abs_mul, abs_neg, abs_of_nonneg hn]

-- The first n bits give every Boolean word, by injectivity and equal cardinalities.
lemma bits_bijective (n : ℕ) :
    Function.Bijective (fun k : Fin (2^n) => fun i : Fin n => k.val.testBit i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro k l he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · exact congrFun he ⟨i, h⟩
  · have hp : (2 : ℕ)^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (k.isLt.trans_le hp),
      Nat.testBit_eq_false_of_lt (l.isLt.trans_le hp)]

lemma encode (hn : 0 < n) (M : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hm : ∀ k i j, M k i j = if k.testBit (Nat.dist i.val j.val) then 1 else 0) :
    Set.InjOn M (Set.Iio (2^n)) ∧
    (∀ B, Admissible B → ∃ k, k < 2^n ∧ M k = B) ∧
    (∀ k, Admissible (M k) ↔ (M k).det ≠ 0) := by
  let z : Fin n := ⟨0, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk l hl he
    have h : (⟨k, hk⟩ : Fin (2^n)) = ⟨l, hl⟩ := by
      apply (bits_bijective n).1
      funext i
      have hij := congrArg (fun B : Matrix (Fin n) (Fin n) ℚ => B z i) he
      simp only [hm, z, Nat.dist_zero_left] at hij
      change k.testBit i.val = l.testBit i.val
      cases ha : k.testBit i.val <;> cases hb : l.testBit i.val <;> simp_all only
        [Bool.false_eq_true, if_false, if_true, zero_ne_one, one_ne_zero]
    exact congrArg Fin.val h
  · intro B hB
    obtain ⟨k, hk⟩ := (bits_bijective n).2 (fun i => decide (B z i = 1))
    refine ⟨k.val, k.isLt, ?_⟩
    ext i j
    let d : Fin n := ⟨Nat.dist i.val j.val, by unfold Nat.dist; omega⟩
    have hd : Nat.dist (z.val) d.val = Nat.dist i.val j.val := Nat.dist_zero_left _
    rw [hm, ← hB.2.2 z d i j hd]
    have hw : k.val.testBit (Nat.dist i.val j.val) = decide (B z d = 1) := congrFun hk d
    rw [hw]
    rcases hB.2.1 z d with h | h <;> simp [h]
  · intro k
    refine ⟨fun h => h.1, fun hd => ⟨hd, ?_, ?_⟩⟩
    · intro i j
      rw [hm]
      split <;> simp
    · intro i j a b h
      rw [hm, hm, h]

lemma det_cast (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.castRingHom ℚ)).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change (A.det : ℚ) ≠ 0 ↔ A.det ≠ 0
  simp

lemma proportional (A B : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (he : score (A.map (Int.castRingHom ℚ)) = score (B.map (Int.castRingHom ℚ))) :
    (Aᵀ * A).charpoly.coeff 1 * (Bᵀ * B).charpoly.coeff 0 =
      (Bᵀ * B).charpoly.coeff 1 * (Aᵀ * A).charpoly.coeff 0 := by
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_mul, Int.cast_mul, cast_gram A ha, cast_gram B hb, he, mul_right_comm]

lemma high_coeff (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0)
    (hh : (5 : ℚ)^n < 8 * 2^n * score (A.map (Int.castRingHom ℚ))) :
    5^n * |(Aᵀ * A).charpoly.coeff 0| < 8 * 2^n * |(Aᵀ * A).charpoly.coeff 1| := by
  have hz : 0 < (↑|(Aᵀ * A).charpoly.coeff 0| : ℚ) := by
    exact_mod_cast abs_pos.mpr ((gram_zero A).2 ha)
  have h := mul_lt_mul_of_pos_right hh hz
  rw [mul_assoc (8 * 2^n : ℚ), ← abs_gram A ha] at h
  exact_mod_cast h

lemma level_coeff (A : Matrix (Fin n) (Fin n) ℤ) (ha : A.det ≠ 0) (b : ℤ) :
    (|(Aᵀ * A).charpoly.coeff 1| ≤ b * |(Aᵀ * A).charpoly.coeff 0| ↔
      score (A.map (Int.castRingHom ℚ)) ≤ b) ∧
    (|(Aᵀ * A).charpoly.coeff 1| = b * |(Aᵀ * A).charpoly.coeff 0| ↔
      score (A.map (Int.castRingHom ℚ)) = b) := by
  have hz : 0 < (↑|(Aᵀ * A).charpoly.coeff 0| : ℚ) := by
    exact_mod_cast abs_pos.mpr ((gram_zero A).2 ha)
  constructor
  · rw [← mul_le_mul_iff_left₀ hz, ← abs_gram A ha]
    norm_cast
  · rw [← mul_left_inj' hz.ne', ← abs_gram A ha]
    norm_cast

-- A sharp level together with its attaining masks determines the optimizer set.
lemma count_at_level (M : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hi : Set.InjOn M (Set.Iio (2^n)))
    (hs : ∀ B, Admissible B → ∃ k, k < 2^n ∧ M k = B)
    (W : Finset ℕ) (b : ℚ) (hw : W.Nonempty) (hw' : ∀ k ∈ W, k < 2^n)
    (hu : ∀ k, k < 2^n → Admissible (M k) → score (M k) ≤ b)
    (he : ∀ k, k < 2^n → (k ∈ W ↔ Admissible (M k) ∧ score (M k) = b)) :
    {B : Matrix (Fin n) (Fin n) ℚ | IsOptimal B}.ncard = W.card := by
  have hs' : {B : Matrix (Fin n) (Fin n) ℚ | IsOptimal B} = M '' (W : Set ℕ) := by
    ext B
    constructor
    · intro hB
      obtain ⟨k, hk, rfl⟩ := hs B hB.1
      obtain ⟨l, hl⟩ := hw
      obtain ⟨hal, hel⟩ := (he l (hw' l hl)).mp hl
      refine ⟨k, (he k hk).mpr ⟨hB.1, le_antisymm (hu k hk hB.1) ?_⟩, rfl⟩
      exact hel ▸ hB.2 (M l) hal
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hak, hek⟩ := (he k (hw' k hk)).mp hk
      refine ⟨hak, ?_⟩
      intro N hN
      obtain ⟨l, hl, rfl⟩ := hs N hN
      rw [hek]
      exact hu l hl hN
  rw [hs', (hi.mono (show (W : Set ℕ) ⊆ Set.Iio (2^n) from fun k h => hw' k h)).ncard_image,
    Set.ncard_coe_finset]

lemma unique_above (M : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hs : ∀ B, Admissible B → ∃ k, k < 2^n ∧ M k = B)
    (hw : ∃ k, k < 2^n ∧ Admissible (M k) ∧ (5 : ℚ)^n < 8 * 2^n * score (M k))
    (hu : ∀ k l, k < 2^n → l < 2^n → Admissible (M k) → Admissible (M l) →
      score (M k) = score (M l) → (5 : ℚ)^n < 8 * 2^n * score (M k) → k = l) :
    {B : Matrix (Fin n) (Fin n) ℚ | IsOptimal B}.ncard = 1 := by
  obtain ⟨w, _, haw, hlarge⟩ := hw
  have hf : {B : Matrix (Fin n) (Fin n) ℚ | Admissible B}.Finite := by
    exact ((Set.finite_Iio (2^n : ℕ)).image M).subset (fun B hB => hs B hB)
  obtain ⟨B, hB, hb⟩ := Set.exists_max_image _ score hf ⟨M w, haw⟩
  obtain ⟨k, hk, rfl⟩ := hs B hB
  have hhigh := hlarge.trans_le
    (mul_le_mul_of_nonneg_left (hb (M w) haw) (by positivity))
  apply Set.ncard_eq_one.mpr
  refine ⟨M k, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hB, hb⟩, ?_⟩⟩
  intro N hN
  obtain ⟨l, hl, rfl⟩ := hs N hN.1
  have he := le_antisymm (hN.2 (M k) hB) (hb (M l) hN.1)
  exact congrArg M (hu k l hk hl hB hN.1 he hhigh).symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352177.main := by
  intro h1 h2 h3 n hn
  let A := fun k : ℕ => (Matrix.of fun i j =>
    if k.testBit (Nat.dist i.val j.val) then 1 else 0 : Matrix (Fin n) (Fin n) ℤ)
  let M := fun k => (A k).map (Int.castRingHom ℚ)
  have hm : ∀ k i j, M k i j = if k.testBit (Nat.dist i.val j.val) then 1 else 0 := by
    intro k i j
    simp [M, A, apply_ite]
  obtain ⟨hi, hs, had⟩ := encode hn M hm
  have ha : ∀ k, Admissible (M k) ↔ (A k).det ≠ 0 :=
    fun k => (had k).trans (det_cast (A k))
  by_cases hn' : 10 ≤ n
  · rw [if_neg (by omega : ¬(n = 2 ∨ n = 4 ∨ n = 9)), if_neg (by omega : n ≠ 6), add_zero]
    apply unique_above M hs
    · obtain ⟨w, hw, hd, x, hx⟩ := h1 n hn'
      exact ⟨w, hw, (ha w).2 hd, score_large (A w) hd x hx⟩
    · intro k l hk hl hK hL he hh
      have dk := (ha k).1 hK
      have dl := (ha l).1 hL
      exact h2 n hn' k l hk hl ((gram_zero (A k)).2 dk) ((gram_zero (A l)).2 dl)
        (proportional (A k) (A l) dk dl he) (high_coeff (A k) dk hh)
  · have h9 : n ≤ 9 := by omega
    let W := ([∅, {1}, {1, 2}, {3}, {3, 13}, {29}, {26, 38, 60}, {27},
      {86}, {343, 477}] : List (Finset ℕ)).getD n ∅
    let b := ([0, 1, 2, 7, 10, 37, 34, 107, 262, 661] : List ℤ).getD n 0
    have htable : W.Nonempty ∧ (∀ k ∈ W, k < 2^n) ∧ W.card =
        1 + (if n = 2 ∨ n = 4 ∨ n = 9 then 1 else if n = 6 then 2 else 0) := by
      unfold W
      interval_cases n <;> decide
    rw [← htable.2.2]
    apply count_at_level M hi hs W b htable.1 htable.2.1
    · intro k hk hK
      have dk := (ha k).1 hK
      exact (level_coeff (A k) dk b).1.mp
        ((h3 n hn h9 k hk).1 ((gram_zero (A k)).2 dk))
    · intro k hk
      refine (h3 n hn h9 k hk).2.trans ?_
      rw [gram_zero (A k), ha k]
      exact and_congr_right (fun dk => (level_coeff (A k) dk b).2)

end OMA.R_oeis_a352177_R1
