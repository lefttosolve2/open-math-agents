import OMAStatements.S_mo_88214
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.S_mo_88214

private lemma partition_sum {n r : ℕ} (f : Fin n → ℝ) :
    (∑ i ∈ Finset.univ \ retained n r, f i) + (∑ i ∈ retained n r, f i) = ∑ i, f i :=
  Finset.sum_sdiff (Finset.subset_univ _)

private lemma retained_card {n r : ℕ} (hrn : r ≤ n) : (retained n r).card = r := by
  simp [retained, Fin.card_filter_val_lt, min_eq_right hrn]

private lemma discarded_card {n r : ℕ} (hrn : r ≤ n) :
    (Finset.univ \ retained n r).card = n-r := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), retained_card hrn]
  simp

private lemma mem_retained {n r : ℕ} {i : Fin n} : i ∈ retained n r ↔ i.val < r := by
  simp [retained]

private lemma mem_discarded {n r : ℕ} {i : Fin n} :
    i ∈ Finset.univ \ retained n r ↔ r ≤ i.val := by
  simp [mem_retained, not_lt]

private lemma distance_lower {n r : ℕ} {p q : Fin n → ℝ}
    (hp : IsProfile p) (hq : IsRankProfile r q) :
    discardedMass r p ≤ halfDistance p q := by
  let f := fun i => p i - q i
  have hsum : (∑ i, f i) = 0 := by
    simp [f, Finset.sum_sub_distrib, hp.2.2, hq.1.2.2]
  have haway (i : Fin n) (hi : i ∈ Finset.univ \ retained n r) :
      f i = p i := by simp [f, hq.2 i (mem_discarded.mp hi)]
  have htail : (∑ i ∈ Finset.univ \ retained n r, f i) = discardedMass r p :=
    Finset.sum_congr rfl haway
  have htailabs : (∑ i ∈ Finset.univ \ retained n r, |f i|) = discardedMass r p :=
    Finset.sum_congr rfl (by intro i hi; rw [haway i hi, abs_of_nonneg (hp.2.1 i)])
  have hhead : -(∑ i ∈ retained n r, f i) = discardedMass r p := by
    have h := partition_sum (r := r) f
    rw [hsum, htail] at h
    linarith
  have hbound : discardedMass r p ≤ ∑ i ∈ retained n r, |f i| := by
    rw [← hhead, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => neg_le_abs (f i))
  have hparts := partition_sum (r := r) (fun i => |f i|)
  rw [htailabs] at hparts
  change discardedMass r p ≤ (∑ i, |f i|) / 2
  linarith

private lemma distance_attained {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {p : Fin n → ℝ} (hp : IsProfile p) :
    ∃ q, IsRankProfile r q ∧ discardedMass r p = halfDistance p q := by
  let T := retained n r
  let M := discardedMass r p
  let z : Fin n := ⟨0, hr.trans_le hrn⟩
  have hz : z ∈ T := mem_retained.mpr hr
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => hp.2.1 i)
  let bump := fun i : Fin n => if i = z then M else 0
  let clip := fun i : Fin n => if i ∈ T then p i else 0
  let q := fun i : Fin n => clip i + bump i
  have hbump : Antitone bump := by
    intro i j hij
    by_cases hj : j = z
    · have hi : i = z := by
        apply Fin.ext
        have hval : i.val ≤ j.val := hij
        simp [hj, z] at hval
        exact hval
      simp [bump, hi, hj]
    · by_cases hi : i = z <;> simp [bump, hi, hj, hM]
  have hclip : Antitone clip := by
    intro i j hij
    by_cases hj : j ∈ T
    · have hval : i.val ≤ j.val := hij
      have hi : i ∈ T := mem_retained.mpr (hval.trans_lt (mem_retained.mp hj))
      simpa [clip, hi, hj] using hp.1 hij
    · by_cases hi : i ∈ T <;> simp [clip, hi, hj, hp.2.1]
  have hbump_nonneg (i : Fin n) : 0 ≤ bump i := by
    by_cases hi : i=z <;> simp [bump, hi, hM]
  have hclip_nonneg (i : Fin n) : 0 ≤ clip i := by
    by_cases hi : i ∈ T <;> simp [clip, hi, hp.2.1]
  have hbsum : (∑ i, bump i) = M := by simp [bump]
  have hcsum : (∑ i, clip i) = ∑ i ∈ T, p i := by
    simp only [clip]
    rw [← Finset.sum_filter]
    simp
  have hqsum : ∑ i, q i = 1 := by
    simp only [q, Finset.sum_add_distrib, hbsum, hcsum]
    have hh := partition_sum (r := r) p
    rw [hp.2.2] at hh
    change M + (∑ i ∈ T, p i) = 1 at hh
    linarith
  have hout (i : Fin n) (hi : i ∉ T) : q i = 0 := by
    have hiz : i ≠ z := by rintro rfl; exact hi hz
    simp [q, clip, bump, hi, hiz]
  refine ⟨q, ⟨⟨fun i j hij => add_le_add (hclip hij) (hbump hij),
    fun i => add_nonneg (hclip_nonneg i) (hbump_nonneg i), hqsum⟩,
    fun i hi => hout i (fun hm => (not_lt_of_ge hi) (mem_retained.mp hm))⟩, ?_⟩
  have hhd : (∑ i ∈ T, |p i - q i|) = M := by
    calc
      _ = ∑ i ∈ T, bump i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hneg : p i - q i = -bump i := by
          simp [q, clip, hi]
        rw [hneg, abs_neg, abs_of_nonneg (hbump_nonneg i)]
      _ = M := by simp [bump, hz]
  have htd : (∑ i ∈ Finset.univ \ T, |p i - q i|) = M := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hout i (Finset.mem_sdiff.mp hi).2, sub_zero, abs_of_nonneg (hp.2.1 i)]
  have hparts := partition_sum (r := r) (fun i => |p i - q i|)
  change (∑ i ∈ Finset.univ \ T, |p i - q i|) + (∑ i ∈ T, |p i - q i|) = _ at hparts
  rw [htd, hhd] at hparts
  change M = (∑ i, |p i - q i|) / 2
  linarith

private lemma max_tail {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {p : Fin n → ℝ} (hp : IsProfile p) :
    discardedMass r p ≤ (((n-r : ℕ) : ℝ) / n) := by
  let T := retained n r
  let U : Finset (Fin n) := Finset.univ \ T
  let S := ∑ i ∈ T, p i
  let M := discardedMass r p
  let k : ℝ := ((n-r : ℕ) : ℝ)
  have htotal : M+S=1 := by
    change (∑ i ∈ Finset.univ \ retained n r, p i) + (∑ i ∈ retained n r, p i) = 1
    rw [partition_sum, hp.2.2]
  have hge (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ U) : p j ≤ p i := by
    apply hp.1
    change i.val ≤ j.val
    exact ((mem_retained.mp hi).trans_le (mem_discarded.mp hj)).le
  have hcross : (r : ℝ)*M ≤ k*S := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ U, p j := by
        simp only [M, U, T, discardedMass, retained_card hrn, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, ∑ j ∈ U, p i :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hge i hi j hj))
      _ = _ := by
        simp [S, k, U, T, discarded_card hrn, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hn : (0 : ℝ) < n := by exact_mod_cast hr.trans_le hrn
  have hnk : (n : ℝ) = r+k := by simp [k, Nat.cast_sub hrn]
  apply (le_div_iff₀ hn).mpr
  change M * (n : ℝ) ≤ k
  calc
    M * (n : ℝ) = (r : ℝ)*M + k*M := by rw [hnk]; ring
    _ ≤ k*S+k*M := add_le_add_left hcross _
    _ = k := by rw [← mul_add, add_comm S M, htotal, mul_one]

private lemma uniform_attained {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    ∃ p : Fin n → ℝ, IsProfile p ∧ (((n-r : ℕ) : ℝ) / n) = discardedMass r p := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (hr.trans_le hrn).ne'
  refine ⟨fun _ => 1 / (n : ℝ), ⟨fun _ _ _ => le_rfl, fun _ => by positivity, ?_⟩, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, hn]
  · simp [discardedMass, discarded_card hrn, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end OMA.S_mo_88214

open OMA.S_mo_88214 in
theorem OMA.solution : type_of% @OMA.S_mo_88214.main := by
  intro n r hr hrn
  refine ⟨?_, ?_⟩
  · intro p hp
    exact ⟨distance_attained hr hrn hp, fun _ ⟨q, hq, hd⟩ => hd ▸ distance_lower hp hq⟩
  · exact ⟨uniform_attained hr hrn, fun _ ⟨p, hp, hd⟩ => hd ▸ max_tail hr hrn hp⟩
