import OMAStatements.S_mo_434929

open Matrix Finset Set Function

namespace OMA.X_mo_434929

private lemma sum_columns {r n : ℕ} (e : Fin r ↪ Fin n) (z v : Fin n → ℝ)
    (hz : support z ⊆ range e) :
    (∑ j, v j * z j) = ∑ i, v (e i) * z (e i) := by
  calc
    _ = ∑ j ∈ (Finset.univ : Finset (Fin r)).map e, v j * z j := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      have he : z j = 0 := by
        by_contra h
        obtain ⟨i, rfl⟩ := hz h
        exact hj (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
      simp [he]
    _ = _ := sum_map _ _ _

private lemma sparse_kernel {n m k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : InjOn A.mulVec {x : Fin n → ℝ | (support x).ncard ≤ k})
    (z : Fin n → ℝ) (hz : (support z).ncard ≤ 2 * k) (hAz : A *ᵥ z = 0) : z = 0 := by
  classical
  let s := (support z).toFinset
  have hs : s.card ≤ 2 * k := by simpa [s, ncard_eq_toFinset_card'] using hz
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (min_le_right k s.card)
  have hts : (s \ t).card ≤ k := by
    rw [card_sdiff_of_subset ht, htc]
    omega
  let x : Fin n → ℝ := fun i => if i ∈ t then z i else 0
  let y : Fin n → ℝ := fun i => if i ∈ s \ t then -z i else 0
  have hx : (support x).ncard ≤ k := by
    have hsub : support x ⊆ (t : Set (Fin n)) := by
      intro i hi
      by_contra hn
      exact hi (if_neg hn)
    have h := ncard_mono hsub
    simp only [ncard_coe_finset, htc] at h
    exact h.trans (min_le_left _ _)
  have hy : (support y).ncard ≤ k := by
    have hsub : support y ⊆ (↑(s \ t) : Set (Fin n)) := by
      intro i hi
      by_contra hn
      exact hi (if_neg hn)
    exact (ncard_mono hsub).trans ((ncard_coe_finset (s \ t)).le.trans hts)
  have he : x - y = z := by
    funext i
    change (if i ∈ t then z i else 0) - (if i ∈ s \ t then -z i else 0) = z i
    by_cases hi : i ∈ t
    · simp [hi]
    · by_cases his : i ∈ s
      · simp [hi, his]
      · have hz' : z i = 0 := by simpa [s, mem_support] using his
        simp [hi, his, hz']
  rw [← he, Matrix.mulVec_sub, sub_eq_zero] at hAz
  rw [← he, hA hx hy hAz, sub_self]

private lemma rows_lower_bound {n m k : ℕ} (hm : m < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : InjOn A.mulVec {x : Fin n → ℝ | (support x).ncard ≤ k}) : 2 * k ≤ m := by
  classical
  by_contra! h
  let e : Fin (m + 1) ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let B : Matrix (Fin m) (Fin (m + 1)) ℝ := fun i j => A i (e j)
  have hB : Injective B.mulVec := by
    intro x y hxy
    have hz : B *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    let z : Fin n → ℝ := extend e (x - y) 0
    have hs : support z ⊆ range e := by
      intro j hj
      by_contra hn
      exact hj (extend_apply' _ _ _ hn)
    have hzcard : (support z).ncard ≤ 2 * k := by
      have hc := ncard_mono hs
      rw [ncard_range_of_injective e.injective, Nat.card_fin] at hc
      omega
    have hM : A *ᵥ z = 0 := by
      funext i
      change (∑ j, A i j * z j) = 0
      rw [sum_columns e _ _ hs]
      simp_rw [show ∀ j, z (e j) = (x - y) j from fun j =>
        e.injective.extend_apply _ _ j]
      exact congrFun hz i
    have he := sparse_kernel A hA z hzcard hM
    apply sub_eq_zero.mp
    funext i
    simpa only [z, e.injective.extend_apply, Pi.zero_apply] using congrFun he (e i)
  have hb := LinearMap.finrank_le_finrank_of_injective (f := B.mulVecLin) hB
  simp at hb

private noncomputable def powerMatrix (n k : ℕ) : Matrix (Fin (2 * k)) (Fin n) ℝ :=
  fun i j => (j.val : ℝ) ^ i.val

set_option maxHeartbeats 1000000 in
private lemma vandermonde_injOn (n k : ℕ) :
    InjOn (powerMatrix n k).mulVec
      {x : Fin n → ℝ | (support x).ncard ≤ k} := by
  classical
  let M := powerMatrix n k
  intro x hx y hy h
  change M *ᵥ x = M *ᵥ y at h
  let z := x - y
  have hMz : M *ᵥ z = 0 := by simp [z, mulVec_sub, h]
  have hz : (support z).ncard ≤ 2 * k := by
    have hs : support z ⊆ support x ∪ support y := by
      intro j hj
      by_contra hn
      have hxy : x j = 0 ∧ y j = 0 := by simpa [mem_support] using hn
      exact hj (by change x j - y j = 0; simp [hxy])
    have h₁ := ncard_mono hs
    have h₂ := ncard_union_le (support x) (support y)
    change (support x).ncard ≤ k at hx
    change (support y).ncard ≤ k at hy
    omega
  let s := (support z).toFinset
  have hsc : s.card ≤ 2 * k := by simpa [s, ncard_eq_toFinset_card'] using hz
  let q : s ≃ Fin s.card := s.equivFin
  let e : Fin s.card ↪ Fin n := q.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hr : support z ⊆ range e := by
    intro j hj
    let u : s := ⟨j, by simpa [s] using hj⟩
    refine ⟨q u, ?_⟩
    change (q.symm (q u)).val = j
    simp [u]
  have he : Injective (fun i : Fin s.card => ((e i).val : ℝ)) := by
    intro i j h
    change ((e i).val : ℝ) = ((e j).val : ℝ) at h
    exact e.injective (Fin.ext (by exact_mod_cast h))
  have hv : (fun i => z (e i)) = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero he
    intro i
    let j := Fin.castLE hsc i
    have hi : (∑ l, ((l.val : ℝ) ^ j.val) * z l) = 0 := congrFun hMz j
    rw [sum_columns e _ _ hr] at hi
    calc
      _ = ∑ l, ((e l).val : ℝ) ^ j.val * z (e l) :=
        sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = 0 := hi
  apply sub_eq_zero.mp
  change z = 0
  funext j
  by_cases hj : j ∈ support z
  · obtain ⟨i, rfl⟩ := hr hj
    exact congrFun hv i
  · simpa [mem_support] using hj

end OMA.X_mo_434929

open OMA.X_mo_434929

theorem OMA.solution : type_of% @OMA.S_mo_434929.main := by
  intro n k
  dsimp only
  by_cases h : 2 * k < n
  · rw [if_pos h]
    refine ⟨⟨h, powerMatrix n k, vandermonde_injOn n k⟩, ?_⟩
    rintro m ⟨hm, M, hM⟩
    exact rows_lower_bound hm M hM
  · rw [if_neg h]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro m ⟨hm, M, hM⟩
    have he := rows_lower_bound hm M hM
    omega
