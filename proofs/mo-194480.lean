import OMAStatements.S_mo_194480
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

open OMA.S_mo_194480 Finset

namespace OMA.P_mo_194480

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev mu (r : K) := plancherelMellin r
abbrev C (r : K) := macdonaldCoeff r

lemma castAbs (k : ℤ) : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k

lemma memJ {k : ℤ} {m : ℕ} : k ∈ Icc (-(m : ℤ)) (m : ℤ) ↔ k.natAbs ≤ m := by
  change (k ∈ Icc _ _) ↔ _
  rw [mem_Icc, ← Int.ofNat_le, castAbs, abs_le]

lemma muNeg (r : K) (k : ℤ) : mu r (-k) = mu r k := by simp [plancherelMellin]

lemma muNat (r : K) (n : ℕ) : mu r ((n + 1 : ℕ) : ℤ) = -(1 - r) / 2 * r ^ n := by
  unfold mu plancherelMellin
  rw [if_neg (by omega), Int.natAbs_natCast, show n + 1 - 1 = n by omega]

lemma conv (r : K) (k : ℤ) :
    (1 + r ^ 2) * mu r k - r * (mu r (k - 1) + mu r (k + 1)) =
      if k = 0 then 1 + r else if k.natAbs = 1 then -(1 + r) / 2 else 0 := by
  have pos (n : ℕ) :
      (1 + r ^ 2) * mu r (n : ℤ) - r * (mu r ((n : ℤ) - 1) + mu r ((n : ℤ) + 1)) =
        if (n : ℤ) = 0 then 1 + r else if n = 1 then -(1 + r) / 2 else 0 := by
    rcases n with _ | _ | n
    · norm_num [plancherelMellin] <;> ring
    · norm_num [plancherelMellin, show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by decide] <;> ring
    · rw [show ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega,
          show ((n + 1 + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 + 1 : ℕ) : ℤ) by omega]
      have h0 : ((n + 1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h1 : n + 1 + 1 ≠ 1 := by omega
      simp only [muNat, if_neg h0, if_neg h1, pow_succ] <;> ring
  cases k with
  | ofNat n => exact pos n
  | negSucc n =>
    have h := pos (n + 1)
    have hk : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hk, show -((n + 1 : ℕ) : ℤ) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) by omega,
      show -((n + 1 : ℕ) : ℤ) + 1 = -(((n + 1 : ℕ) : ℤ) - 1) by omega]
    simpa only [muNeg, Int.natAbs_neg, Int.natAbs_natCast, neg_eq_zero,
      add_comm (mu r (((n + 1 : ℕ) : ℤ) - 1))] using h

def edge (r : K) (k : ℤ) : K :=
  if k ≤ 0 then -r ^ (-k).toNat else r ^ (k - 1).toNat

lemma edgePos (r : K) (k : ℤ) (h : 0 ≤ k) : edge r (k + 1) = r ^ k.toNat := by
  simp [edge, show ¬ k + 1 ≤ 0 by omega]

lemma edgeNeg (r : K) (k : ℤ) (h : 0 ≤ k) : edge r (-k) = -r ^ k.toNat := by
  simp [edge, show -k ≤ 0 by omega]

lemma diff (r : K) (k : ℤ) : mu r k = (edge r (k + 1) - edge r k) / 2 := by
  by_cases h : k = 0
  · subst k
    norm_num [plancherelMellin, edge]
  have ak := castAbs k
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [abs_of_neg hn] at ak
    have he₁ : edge r (k + 1) = -r ^ (-(k + 1)).toNat := by
      simpa only [neg_neg] using edgeNeg r (-(k + 1)) (by omega)
    have he₂ : edge r k = -r ^ (-k).toNat := by
      simpa only [neg_neg] using edgeNeg r (-k) (by omega)
    have e : (-k).toNat = k.natAbs - 1 + 1 := by omega
    have e' : (-(k + 1)).toNat = k.natAbs - 1 := by omega
    rw [he₁, he₂, e, e']
    simp only [plancherelMellin, if_neg h, pow_succ] <;> ring
  · rw [abs_of_pos hp] at ak
    rw [edgePos r k hp.le, show edge r k = r ^ (k - 1).toNat by simp [edge, not_le.mpr hp]]
    have e : k.toNat = k.natAbs - 1 + 1 := by omega
    have e' : (k - 1).toNat = k.natAbs - 1 := by omega
    simp [plancherelMellin, h, e, e', pow_succ] <;> ring

lemma strip (r : K) (m : ℕ) (j : ℤ) :
    (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), mu r (j + k)) =
      (edge r (j + m + 1) - edge r (j - m)) / 2 := by
  rw [Int.Icc_eq_finset_map, sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply, diff]
  rw [← sum_div]
  let f : ℕ → K := fun k => edge r (j + (-(m : ℤ) + k))
  have hs (d : ℕ) : (∑ k ∈ range d, (f (k + 1) - f k)) = f d - f 0 := by
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, ih]; ring
  convert congrArg (fun x : K => x / 2) (hs (((m : ℤ) + 1 - -(m : ℤ)).toNat)) using 2
  · apply sum_congr rfl
    intro k hk
    simp [f, Nat.cast_add, add_assoc]
  · simp only [f, Nat.cast_zero, add_zero]
    congr 2 <;> omega

lemma cap (r : K) (b : ℤ) (hb : 0 ≤ b) :
    (1 - r) * edge r (b + 1) / 2 + r * mu r b =
      if b = 0 then (1 + r) / 2 else 0 := by
  rw [edgePos r b hb]
  by_cases h : b = 0
  · subst b
    simp [plancherelMellin]
    ring
  have ha := castAbs b
  rw [abs_of_nonneg hb] at ha
  have e : b.toNat = b.natAbs - 1 + 1 := by omega
  simp [plancherelMellin, h, e, pow_succ] <;> ring

lemma face (r : K) (m : ℕ) (hm : m ≠ 0) (j : ℤ) (hj : j ∈ Icc (-(m : ℤ)) (m : ℤ)) :
    (∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), C r m k * mu r (j + k)) =
      (if j = -(m : ℤ) then (1 + r) / 2 else 0) +
      (if j = (m : ℤ) then (1 + r) / 2 else 0) := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hj
  have hw (k : ℤ) (hk : k ∈ Icc (-(m : ℤ)) (m : ℤ)) :
      C r m k * mu r (j + k) = (1 - r) * mu r (j + k) +
        (if k = (m : ℤ) then r * mu r (j + m) else 0) +
        (if k = -(m : ℤ) then r * mu r (j - m) else 0) := by
    have ha := castAbs k
    have hk' := memJ.mp hk
    unfold C macdonaldCoeff
    by_cases hp : k = (m : ℤ)
    · subst k
      have hn : (m : ℤ) ≠ -(m : ℤ) := by omega
      simp [hm, hn] <;> ring
    by_cases hn : k = -(m : ℤ)
    · subst k
      simp [hm, hp, sub_eq_add_neg] <;> ring
    have ht : k.natAbs < m := by
      rw [abs_eq_max_neg] at ha
      omega
    simp [hm, hp, hn, ht, ht.ne]
  rw [sum_congr rfl hw, sum_add_distrib, sum_add_distrib, ← mul_sum, strip]
  have hpos : (m : ℤ) ∈ Icc (-(m : ℤ)) (m : ℤ) := by apply memJ.mpr; simp
  have hneg : -(m : ℤ) ∈ Icc (-(m : ℤ)) (m : ℤ) := by apply memJ.mpr; simp
  simp only [sum_ite_eq', hpos, hneg, if_true]
  have c₁ := cap r (j + m) (by omega)
  have c₂ := cap r ((m : ℤ) - j) (by omega)
  rw [edgePos r _ (by omega)] at c₂
  rw [show j - (m : ℤ) = -((m : ℤ) - j) by omega, edgeNeg r _ (by omega), muNeg]
  simp only [show j + (m : ℤ) = 0 ↔ j = -(m : ℤ) by omega] at c₁
  simp only [show (m : ℤ) - j = 0 ↔ j = (m : ℤ) by omega] at c₂
  linear_combination c₁ + c₂

lemma mean (r : K) (m : ℕ) :
    plancherelPair r m (C r m) = if m = 0 then 1 + r else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [plancherelPair, macdonaldCoeff, plancherelMellin]
  have hn : (0 : ℤ) ∈ Icc (-(m : ℤ)) (m : ℤ) := by simp [memJ]
  have hp : (0 : ℤ) ≠ (m : ℤ) := by omega
  have hq : (0 : ℤ) ≠ -(m : ℤ) := by omega
  simpa [plancherelPair, hm, hp, hq] using face r m hm 0 hn

lemma doubleSum (r : K) (m n : ℕ) :
    plancherelPair r (m + n) (laurentMul (C r m) (C r n) m) =
      ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), C r m j * (C r n k * mu r (j + k)) := by
  simp only [plancherelPair, laurentMul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_Icc] at hj
  let s := (Icc (-((m + n : ℕ) : ℤ)) ((m + n : ℕ) : ℤ)).filter (fun k => k - j ∈ Icc (-(n : ℤ)) (n : ℤ))
  calc
    _ = ∑ k ∈ s, C r m j * C r n (k - j) * mu r k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hn
      have h : ¬ (k - j).natAbs ≤ n :=
        fun hh => hn (mem_filter.mpr ⟨hk, memJ.mpr hh⟩)
      have hz : C r n (k - j) = 0 := by
        by_cases hn : n = 0
        · have hh : k - j ≠ 0 := by intro hh; simp [hh, hn] at h
          simp [macdonaldCoeff, hn, hh]
        · simp [macdonaldCoeff, hn, show (k - j).natAbs ≠ n by omega,
            show ¬ (k - j).natAbs < n by omega]
      simp [hz]
    _ = _ := by
      refine sum_nbij' (fun k => k - j) (fun k => j + k) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        exact (mem_filter.mp hk).2
      · intro k hk
        rw [mem_Icc] at hk
        simp only [s, mem_filter, mem_Icc, Nat.cast_add]
        omega
      · intros; omega
      · intros; omega
      · intro k hk
        rw [show j + (k - j) = k by omega]
        ring

lemma orth (r : K) (m n : ℕ) :
    (∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), C r m j * (C r n k * mu r (j + k))) =
      if m = n then (if m = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
  have aux (a b : ℕ) (hab : a ≤ b) :
      (∑ j ∈ Icc (-(a : ℤ)) (a : ℤ), ∑ k ∈ Icc (-(b : ℤ)) (b : ℤ), C r a j * (C r b k * mu r (j + k))) =
        if a = b then (if a = 0 then (1 + r) ^ 2 else 1 + r) else 0 := by
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      subst a; subst b
      simp [macdonaldCoeff, plancherelMellin, pow_two]
    simp_rw [← mul_sum]
    have sub (j : ℤ) (hj : j ∈ Icc (-(a : ℤ)) (a : ℤ)) : j ∈ Icc (-(b : ℤ)) (b : ℤ) :=
      memJ.mpr ((memJ.mp hj).trans hab)
    by_cases h : a = b
    · subst a
      have hm : (b : ℤ) ∈ Icc (-(b : ℤ)) (b : ℤ) := by simp [memJ]
      have hn : -(b : ℤ) ∈ Icc (-(b : ℤ)) (b : ℤ) := by simp [memJ]
      rw [sum_congr rfl (fun j hj => congrArg (C r b j * ·) (face r b hb j hj))]
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', hm, hn, if_true,
        macdonaldCoeff, hb, if_false, Int.natAbs_natCast, Int.natAbs_neg, mul_one, one_mul]
      field_simp
      <;> ring
    · rw [if_neg h]
      apply sum_eq_zero
      intro j hj
      have hlt := (memJ.mp hj).trans_lt (lt_of_le_of_ne hab h)
      have hp : j ≠ (b : ℤ) := by intro hp; simp [hp] at hlt
      have hn : j ≠ -(b : ℤ) := by intro hn; simp [hn] at hlt
      rw [face r b hb j (sub j hj), if_neg hp, if_neg hn, add_zero, mul_zero]
  rcases le_total m n with h | h
  · exact aux m n h
  · have he :
        (∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), C r m j * (C r n k * mu r (j + k))) =
        ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), C r n k * (C r m j * mu r (k + j)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro j hj
      rw [add_comm j k]
      ring
    rw [he, aux n m h]
    by_cases e : m = n <;> simp [e, eq_comm]

variable [Archimedean K]

lemma uniqueMu (r : K) (hr : |r| < 1) (M : ℤ → K)
    (rec : ∀ k : ℤ, (1 + r ^ 2) * M k - r * (M (k - 1) + M (k + 1)) =
      if k = 0 then 1 + r else if k.natAbs = 1 then -(1 + r) / 2 else 0)
    (lim : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → |M k| < ε)
    (j : ℤ) : M j = mu r j := by
  by_contra hj
  let D (k : ℤ) := M k - mu r k
  let ε := |D j| / 2
  have hp : 0 < |D j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA⟩ := lim ε he
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (|-(1 - r) / 2| + 1) by positivity) hr
  let N := max A (B + 1) + j.natAbs
  have hjN : j ∈ Icc (-(N : ℤ)) (N : ℤ) := memJ.mpr (by dsimp [N]; omega)
  obtain ⟨k, hk, hmax⟩ := (Icc (-(N : ℤ)) (N : ℤ)).exists_max_image (fun k => |D k|) ⟨j, hjN⟩
  have hkpos : 0 < |D k| := hp.trans_le (hmax j hjN)
  have bound (t : ℤ) : |D t| ≤ |D k| := by
    by_cases ht : t ∈ Icc (-(N : ℤ)) (N : ℤ)
    · exact hmax t ht
    have ht' : N < t.natAbs := Nat.lt_of_not_ge (fun hh => ht (memJ.mpr hh))
    have h0 : t ≠ 0 := by intro h; simp [h] at ht'
    have hb : B ≤ t.natAbs - 1 := by dsimp [N] at ht'; omega
    have hμ : |mu r t| < ε := by
      simp only [plancherelMellin, if_neg h0, abs_mul, abs_pow]
      have hpow := (pow_le_pow_of_le_one (abs_nonneg r) hr.le hb).trans_lt hB
      have hh := (lt_div_iff₀ (by positivity)).mp hpow
      nlinarith [pow_nonneg (abs_nonneg r) (t.natAbs - 1)]
    have hm := hA t (by dsimp [N] at ht'; omega)
    calc
      |D t| ≤ |M t| + |mu r t| := abs_sub _ _
      _ ≤ |D j| := by dsimp [ε] at *; linarith
      _ ≤ |D k| := hmax j hjN
  have hom : (1 + r ^ 2) * D k = r * (D (k - 1) + D (k + 1)) := by
    dsimp [D]
    linear_combination rec k - conv r k
  have hab := congrArg abs hom
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (1 : K) + r ^ 2)] at hab
  have ht := (abs_add_le (D (k - 1)) (D (k + 1))).trans
    (add_le_add (bound (k - 1)) (bound (k + 1)))
  have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg r)
  rw [← hab] at hm
  have hs := sq_pos_of_pos (sub_pos.mpr hr)
  have hprod := mul_pos hs hkpos
  have hsq := sq_abs r
  nlinarith only [hprod, hm, congrArg (· * |D k|) hsq]

end OMA.P_mo_194480

open OMA.P_mo_194480

theorem OMA.solution : type_of% @OMA.S_mo_194480.main := by
  refine ⟨fun {K} _ _ _ r n => conv r n, fun {K} _ _ _ _ r hr M hM hL n =>
    uniqueMu r hr M hM hL n, ?_, ?_⟩
  · intro K _ _ _ r N
    simpa [edgePos r (N : ℤ) (by omega), edgeNeg r (N : ℤ) (by omega), add_div] using strip r N 0
  · intro K _ _ _ r m n
    exact ⟨mean r m, (doubleSum r m n).trans (orth r m n)⟩
