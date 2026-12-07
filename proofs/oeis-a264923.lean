import OMAStatements.S_oeis_a264923
import Mathlib

/-! Expanding the product of geometric series assigns a multiple of each part's
weight to that part. Dividing by the weight recovers its multiset multiplicity. -/

namespace A264923

open PowerSeries Finset OMA.S_oeis_a264923

abbrev Part := ℕ × ℕ × ℕ
abbrev Weights := Part →₀ ℕ

/-- The geometric series for a part of weight w. -/
noncomputable def geom (w : ℕ) : ℚ⟦X⟧ := mk fun k => if w ∣ k then 1 else 0

lemma inv_eq (w : ℕ) (hw : 0 < w) : ((1 - X ^ w : ℚ⟦X⟧)⁻¹) = geom w := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · ext k
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', geom, coeff_mk, coeff_one]
    by_cases h : w ≤ k
    · simp [h, Nat.dvd_sub_iff_left h (dvd_refl w), show k ≠ 0 by omega]
    · rcases k with _ | k
      · simp [hw.ne']
      · simp [h]
        exact fun e => h (Nat.le_of_dvd (Nat.succ_pos _) e)
  · simp [map_sub, hw.ne']

/-- Parts of size j + 3, obtained by distributing the remaining j objects. -/
def fiber (j : ℕ) : Finset Part :=
  ((antidiagonal j).sigma (fun p => antidiagonal p.2)).image
    (fun x => (x.1.1 + 1, x.2.1 + 1, x.2.2 + 1))

lemma card_fiber (j : ℕ) : (fiber j).card = (j + 1) * (j + 2) / 2 := by
  rw [fiber, card_image_of_injOn]
  · rw [card_sigma]
    simp only [Finset.Nat.card_antidiagonal]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => p.2 + 1)]
    simp only [Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => a + 1)]
    have h := sum_range_id (j + 2)
    rw [sum_range_succ' (fun i => i) (j + 1)] at h
    simpa [Nat.mul_comm] using h
  · rintro ⟨⟨a, b⟩, c, d⟩ h ⟨⟨e, f⟩, g, i⟩ h' eq
    simp_all

lemma mem_fiber (j : ℕ) (t : Part) : t ∈ fiber j ↔ IsPart t ∧ size t = j + 3 := by
  obtain ⟨x, y, z⟩ := t
  simp only [fiber, mem_image, mem_sigma, HasAntidiagonal.mem_antidiagonal,
    IsPart, size, Sigma.exists, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, _, ⟨_, _⟩, rfl, rfl, rfl⟩
    omega
  · intro h
    exact ⟨x - 1, y - 1 + (z - 1), y - 1, z - 1, by omega⟩

/-- The factors needed for the coefficient at degree n. -/
def allowed (n : ℕ) := (range n).biUnion fiber

lemma mem_allowed (n : ℕ) (t : Part) : t ∈ allowed n ↔ IsPart t ∧ size t < n + 3 := by
  simp only [allowed, mem_biUnion, mem_range, mem_fiber]
  constructor
  · rintro ⟨j, hj, hp, hs⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hs⟩
    have h : 3 ≤ size t := by unfold size; unfold IsPart at hp; omega
    exact ⟨size t - 3, by omega, hp, by omega⟩

lemma pos {n t} (h : t ∈ allowed n) : 0 < size t := by
  have := ((mem_allowed n t).mp h).1
  unfold size IsPart at *
  omega

/-- Weight assignments from the coefficient expansion. -/
def weights (n : ℕ) := (finsuppAntidiag (allowed n) n).filter (fun l => ∀ t ∈ allowed n, size t ∣ l t)

lemma coeff_eq (n : ℕ) : a n = ((weights n).card : ℚ) := by
  have prod_eq : ∏ j ∈ range n, ((1 - X ^ (j + 3) : ℚ⟦X⟧)⁻¹) ^ ((j + 1) * (j + 2) / 2)
      = ∏ t ∈ allowed n, geom (size t) := by
    rw [allowed, prod_biUnion]
    · refine prod_congr rfl fun j _ => ?_
      rw [inv_eq _ (by omega), ← card_fiber, ← prod_const]
      exact prod_congr rfl fun t ht => by rw [((mem_fiber j t).mp ht).2]
    · intro i _ j _ h
      exact disjoint_left.mpr fun t hi hj => h (by
        have := ((mem_fiber i t).mp hi).2
        have := ((mem_fiber j t).mp hj).2
        omega)
  simp only [a, prod_eq, coeff_prod, geom, coeff_mk, prod_boole, sum_boole, weights]

/-- Recover the multiset from its total weight at each part. -/
noncomputable def parts (n : ℕ) (l : Weights) :=
  ∑ t ∈ allowed n, (l t / size t) • ({t} : Multiset Part)

lemma count_parts (n : ℕ) (l : Weights) (t : Part) :
    (parts n l).count t = if t ∈ allowed n then l t / size t else 0 := by
  simp [parts, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton, mul_ite, sum_ite_eq]

lemma weight_parts (n : ℕ) (l : Weights) :
    ((parts n l).map size).sum = ∑ t ∈ allowed n, (l t / size t) * size t := by
  let f := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom size)
  change f _ = _
  simp only [parts, map_sum, map_nsmul]
  simp [f]

lemma count_eq (n : ℕ) : count n = (weights n).card := by
  have sets : {s : Multiset Part | (∀ t ∈ s, IsPart t) ∧ (s.map size).sum = n}
      = ((weights n).image (parts n) : Set _) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, weights, mem_filter,
      mem_finsuppAntidiag]
    constructor
    · rintro ⟨hp, hs⟩
      have mem : ∀ t ∈ s, t ∈ allowed n := fun t ht => (mem_allowed n t).mpr
        ⟨hp t ht, by have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem size ht); omega⟩
      let l : Weights := Finsupp.onFinset (allowed n) (fun t => s.count t * size t)
        (fun t h => mem t (by contrapose! h; simp [Multiset.count_eq_zero.mpr h]))
      have val (t) : l t = s.count t * size t := rfl
      refine ⟨l, ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun t _ => dvd_mul_left _ _⟩, ?_⟩
      · refine Eq.trans ?_ hs
        rw [sum_multiset_map_count]
        simp only [val, smul_eq_mul]
        symm
        apply sum_subset (fun t ht => mem t (Multiset.mem_toFinset.mp ht))
        intro t _ ht
        simp [Multiset.count_eq_zero.mpr (fun h => ht (Multiset.mem_toFinset.mpr h))]
      · ext t
        rw [count_parts, val]
        split_ifs with ht
        · exact Nat.mul_div_cancel _ (pos ht)
        · exact (Multiset.count_eq_zero.mpr (fun h => ht (mem t h))).symm
    · rintro ⟨l, ⟨⟨hs, _⟩, hd⟩, rfl⟩
      constructor
      · intro t ht
        rw [← Multiset.count_pos, count_parts] at ht
        split_ifs at ht with h
        · exact ((mem_allowed n t).mp h).1
        · omega
      · rw [weight_parts]
        exact (sum_congr rfl fun t ht => Nat.div_mul_cancel (hd t ht)).trans hs
  rw [count, sets, Set.ncard_coe_finset, card_image_of_injOn]
  intro l hl k hk e
  simp only [weights, coe_filter, mem_finsuppAntidiag, Set.mem_ofPred_eq] at hl hk
  ext t
  by_cases ht : t ∈ allowed n
  · have h := congrArg (Multiset.count t) e
    simp only [count_parts, if_pos ht] at h
    rw [← Nat.div_mul_cancel (hl.2 t ht), ← Nat.div_mul_cancel (hk.2 t ht), h]
  · exact (Finsupp.notMem_support_iff.mp (fun h => ht (hl.1.2 h))).trans
      (Finsupp.notMem_support_iff.mp (fun h => ht (hk.1.2 h))).symm

end A264923

open A264923 in
theorem OMA.solution : type_of% @OMA.S_oeis_a264923.main := fun n => by rw [count_eq, coeff_eq]
