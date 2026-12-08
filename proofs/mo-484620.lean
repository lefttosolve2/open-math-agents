import OMAStatements.S_mo_484620

open OMA.S_mo_484620 WeierstrassCurve.Affine

lemma OMA.rootThree {K : Type*} [Field K] [IsAlgClosed K] (h3 : (3 : K) = 0) :
    ∃ l : K, l ^ 2 - l - 1 = 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by norm_num)
  refine ⟨t - 1, ?_⟩
  linear_combination ht - t * h3

lemma OMA.legendreThree {K : Type*} [Field K] [DecidableEq K] (h3 : (3 : K) = 0)
    (l : K) (hl : l ^ 2 - l - 1 = 0) :
    ∃ P : (legendre l).toAffine.Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 ∧
      P.xRep = ![l ^ 4, 1] := by
  have hl0 : l ≠ 0 := by
    intro h
    rw [h] at hl
    norm_num at hl
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply one_ne_zero (α := K)
    linear_combination h3 - h
  have hd : l - (-l) ≠ 0 := by
    have he : l - (-l) = 2 * l := by ring
    rw [he]
    exact mul_ne_zero h2 hl0
  have hn : l ≠ (legendre l).toAffine.negY (-1) l := by
    have hy := sub_ne_zero.mp hd
    simpa [negY, legendre] using hy
  have hp : (legendre l).toAffine.Nonsingular (-1) l := by
    rw [nonsingular_iff]
    refine ⟨?_, Or.inr hn⟩
    rw [equation_iff]
    simp only [legendre]
    linear_combination hl + (1 + l) * h3
  let P : (legendre l).toAffine.Point := Point.some (-1) l hp
  have hs : (legendre l).toAffine.slope (-1) (-1) l l = l - 1 := by
    rw [slope_of_Y_ne rfl hn]
    simp only [negY, legendre, zero_mul, sub_zero]
    apply (div_eq_iff hd).2
    linear_combination -2 * hl + (1 + l) * h3
  have hx : (legendre l).toAffine.addX (-1) (-1) (l - 1) = -1 := by
    simp only [addX, legendre]
    linear_combination hl + 2 * h3
  have hP : P ≠ 0 := by
    change Point.some (-1) l hp ≠ Point.zero
    intro he
    cases he
  have hadd : P + P = -P := by
    dsimp only [P]
    rw [Point.add_self_of_Y_ne hn, Point.neg_some]
    simp only [Point.some.injEq, hs, addY, negAddY, hx, sub_self, mul_zero, zero_add, and_self]
  have hpow : l ^ 4 = -1 := by
    linear_combination (l ^ 2 + l + 2) * hl + (l + 1) * h3
  refine ⟨P, hP, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul, hadd, neg_add_cancel]
  · rw [hpow]
    rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
  obtain ⟨l, hl⟩ := OMA.rootThree h3
  have hl0 : l ≠ 0 := by
    intro he
    rw [he] at hl
    norm_num at hl
  have hl1 : l ≠ 1 := by
    intro he
    rw [he] at hl
    norm_num at hl
  obtain ⟨P, hP, hkill, hx⟩ := OMA.legendreThree h3 l hl
  have hc := h 3 (by norm_num) l hl0 hl1 ⟨P, hP, hkill⟩ 4 P (Or.inl hx)
  have hd : addOrderOf P ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero hkill
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with he | he
  · exact hP (by simpa using he)
  · rw [he] at hc
    norm_num at hc
