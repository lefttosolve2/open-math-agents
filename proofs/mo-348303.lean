import OMAStatements.S_mo_348303
import Mathlib
namespace OMA.S_mo_348303

theorem fsi : ∀ {n : ℕ} (f : Fin n → ℤ), finSumInt f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n + 1, f => by rw [finSumInt, fsi, Fin.sum_univ_castSucc]

theorem fdi : ∀ {n : ℕ} (u v : Fin n → ℤ), finDotInt u v = ∑ i, u i * v i
  | 0, u, v => by simp [finDotInt]
  | n + 1, u, v => by rw [finDotInt, fdi, Fin.sum_univ_castSucc]

theorem coeff_nonneg (k : ℕ) (t : ℤ) : 0 ≤ sl2ResCoeff k t := by
  unfold sl2ResCoeff; split_ifs <;> omega

end OMA.S_mo_348303

open OMA.S_mo_348303 in
/-- Finite group and character-table facts by decide; no surjective hom D4 → Q8 since three distinct elements of D4 square to 1 while only two of Q8 do; Frobenius-type identities are sum swaps; positivity by a dominant term; the antisymmetric induction vanishes by the reflection t ↦ -t. -/
theorem OMA.solution : type_of% @OMA.S_mo_348303.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ hsurj
    have hinj : Function.Injective φ := Finite.injective_iff_surjective.2 hsurj
    have hq0 : ∀ y : Fin 8, q8Mul y y = y → y = 0 := by decide
    have h0 : φ 0 = 0 := hq0 _ (by rw [← hφ]; rfl)
    have hq : ∀ y : Fin 8, q8Mul y y = 0 → y = 0 ∨ y = 2 := by decide
    have sq : ∀ x : Fin 8, d4Mul x x = 0 → φ x = 0 ∨ φ x = 2 := by
      intro x hx; apply hq; rw [← hφ, hx, h0]
    rcases sq 0 (by decide) with ha | ha <;> rcases sq 2 (by decide) with hb | hb <;>
      rcases sq 4 (by decide) with hc | hc
    all_goals first
      | exact absurd (hinj (ha.trans hb.symm)) (by decide)
      | exact absurd (hinj (ha.trans hc.symm)) (by decide)
      | exact absurd (hinj (hb.trans hc.symm)) (by decide)
  · intro r m A v w
    simp only [fdi, matInd, matRes, fsi, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  · intro r m A
    constructor
    · intro H j
      by_contra hcon
      have h0 : ∀ i, A j i = 0 := fun i => by
        by_contra h'; exact hcon ⟨i, Nat.pos_of_ne_zero h'⟩
      apply H (fun j' => if j' = j then 1 else 0) ⟨j, by simp⟩
      funext i
      rw [matInd, fsi]
      simp [h0]
    · rintro H w ⟨j, hj⟩ h
      obtain ⟨i, hi⟩ := H j
      have := congrFun h i
      rw [matInd, fsi] at this
      have hle : (A j i : ℤ) * (w j : ℤ) ≤ ∑ j' : Fin m, (A j' i : ℤ) * (w j' : ℤ) :=
        Finset.single_le_sum (f := fun j' => (A j' i : ℤ) * (w j' : ℤ))
          (fun j' _ => by positivity) (Finset.mem_univ j)
      have hpos : 0 < (A j i : ℤ) * (w j : ℤ) := by
        have : (0 : ℤ) < A j i := by exact_mod_cast hi
        have : (0 : ℤ) < w j := by exact_mod_cast hj
        positivity
      try simp only at this
      linarith
  · intro N M f g _ _
    simp only [sl2Dot, torusDot, sl2Ind, sl2Res, fsi, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun k _ => by ring))
  · rintro M g ⟨t, ht, hg⟩ h
    have := congrFun h t.natAbs
    rw [sl2Ind, fsi] at this
    have hnn : 0 ≤ t + M := by omega
    let idx : Fin (2 * M + 1) := ⟨(t + M).toNat, by omega⟩
    have hidx : ((idx.val : ℕ) : ℤ) - (M : ℤ) = t := by
      show (((t + M).toNat : ℕ) : ℤ) - M = t
      rw [Int.toNat_of_nonneg hnn]; ring
    have hle := Finset.single_le_sum
      (f := fun s : Fin (2 * M + 1) => ((g ((s.val : ℤ) - M) : ℕ) : ℤ) *
        sl2ResCoeff t.natAbs ((s.val : ℤ) - M))
      (fun s _ => mul_nonneg (by positivity) (coeff_nonneg _ _)) (Finset.mem_univ idx)
    have hc : sl2ResCoeff t.natAbs t = 1 := by
      unfold sl2ResCoeff; rw [if_pos]; constructor <;> omega
    simp only [hidx, hc, mul_one] at hle
    have : (0 : ℤ) < g t := by exact_mod_cast hg
    try simp only at this
    linarith
  · intro M m hm hmM
    funext k
    rw [sl2Ind, fsi]
    set F : Fin (2 * M + 1) → ℤ := fun t =>
      (fun s : ℤ => if s = m then 1 else if s = -m then -1 else 0) ((t.val : ℤ) - M) *
        sl2ResCoeff k ((t.val : ℤ) - M) with hF
    have hrev : ∀ t, F (Fin.rev t) = - F t := by
      intro t
      have e : (((Fin.rev t).val : ℕ) : ℤ) - M = -((t.val : ℤ) - M) := by
        rw [Fin.val_rev]; have := t.isLt; omega
      have hc : ∀ s, sl2ResCoeff k (-s) = sl2ResCoeff k s := by
        intro s; simp [sl2ResCoeff, Int.natAbs_neg]
      have hg : ∀ s : ℤ, (if -s = m then (1 : ℤ) else if -s = -m then -1 else 0) =
          -(if s = m then 1 else if s = -m then -1 else 0) := by
        intro s; split_ifs <;> omega
      simp only [hF, e]
      rw [hc, hg]; ring
    have hs : ∑ t, F t = ∑ t, F (Fin.revPerm t) := (Equiv.sum_comp Fin.revPerm F).symm
    simp only [Fin.revPerm_apply, hrev, Finset.sum_neg_distrib] at hs
    show ∑ t, F t = 0
    linarith
  · rintro φ h
    have := h 1
    simp [pgl2Dim, sl2Dim] at this
    omega
  · intro M
    funext m'
    rw [pgl2IndViaSL2Torus, fsi]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : (t.val : ℤ) - M = 1
    · rw [h, if_pos rfl, one_mul, sl2ResCoeff, if_neg]
      simp only [Int.natAbs_one]; omega
    · rw [if_neg h, zero_mul]
  · rintro M g ⟨t, ht, hg⟩ h
    have := congrFun h t.natAbs
    rw [pgl2IndViaPGL2Torus, fsi] at this
    have hnn : 0 ≤ t + M := by omega
    let idx : Fin (2 * M + 1) := ⟨(t + M).toNat, by omega⟩
    have hidx : ((idx.val : ℕ) : ℤ) - (M : ℤ) = t := by
      show (((t + M).toNat : ℕ) : ℤ) - M = t
      rw [Int.toNat_of_nonneg hnn]; ring
    have hle := Finset.single_le_sum
      (f := fun s : Fin (2 * M + 1) => ((g ((s.val : ℤ) - M) : ℕ) : ℤ) *
        sl2ResCoeff (2 * t.natAbs) (2 * ((s.val : ℤ) - M)))
      (fun s _ => mul_nonneg (by positivity) (coeff_nonneg _ _)) (Finset.mem_univ idx)
    have hc : sl2ResCoeff (2 * t.natAbs) (2 * t) = 1 := by
      unfold sl2ResCoeff; rw [if_pos]; constructor <;> omega
    simp only [hidx, hc, mul_one] at hle
    have : (0 : ℤ) < g t := by exact_mod_cast hg
    try simp only at this
    linarith
