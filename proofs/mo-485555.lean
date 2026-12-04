import OMAStatements.S_mo_485555

open scoped BigOperators
open OMA.S_mo_485555

private theorem single_edge_bound {ι : Type*} [Fintype ι]
    {rate : ι → ι → ℝ} {π : ι → ℝ} {t : ι → ι → ℝ}
    (hrate : ∀ i j, i ≠ j → 0 ≤ rate i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j)
    (hπ : ∀ i, 0 < π i) (hπsum : (∑ i, π i) = 1)
    (hstat : ∀ f : ι → ℝ, (∑ i, π i * generator rate f i) = 0)
    (ht : HittingTimes rate t) (m n : ι) (hmn : m ≠ n) :
    π m * rate m n * (t n m + t m n) ≤ 1 := by
  classical
  let f : ι → ℝ := fun i => t n i - t m i
  have hlinear (i : ι) : generator rate f i =
      generator rate (t n) i - generator rate (t m) i := by
    unfold generator
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  have hboundary : f n ≤ f m := by
    dsimp [f]
    rw [(ht n).1, (ht m).1]
    linarith [(ht n).2.1 m, (ht m).2.1 n]
  have hneutral (i : ι) (him : i ≠ m) (hin : i ≠ n) : generator rate f i = 0 := by
    simp [hlinear, (ht n).2.2 i hin, (ht m).2.2 i him]
  have hπsub : (∑ i ∈ Finset.univ.erase m, π i) = 1 - π m := by
    have e := Finset.sum_erase_add (s := Finset.univ) (f := π) (Finset.mem_univ m)
    linarith
  have hflux : π m * generator rate f m = -1 := by
    have e := Finset.sum_erase_add (s := Finset.univ)
      (f := fun i => π i * generator rate (t m) i) (Finset.mem_univ m)
    have hsum : (∑ i ∈ Finset.univ.erase m, π i * generator rate (t m) i) =
        -(∑ i ∈ Finset.univ.erase m, π i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp [(ht m).2.2 i (Finset.ne_of_mem_erase hi)]
    rw [hsum, hπsub, hstat] at e
    rw [hlinear, (ht n).2.2 m hmn, mul_sub]
    linarith
  have maxPrinciple : ∀ j, f j ≤ f m := by
    obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ f
      ⟨m, Finset.mem_univ m⟩
    have maxq (i : ι) : f i ≤ f q := hq i (Finset.mem_univ i)
    suffices f q ≤ f m from fun i => (maxq i).trans this
    by_contra! hgt
    have propagate (i j : ι) (hi : f i = f q) (hij : i ≠ j ∧ 0 < rate i j) :
        f j = f q := by
      have him : i ≠ m := fun e => hgt.ne (by simpa [e] using hi)
      have hin : i ≠ n := fun e => (hboundary.trans_lt hgt).ne (by simpa [e] using hi)
      have nonpos (k : ι) : rate i k * (f k - f i) ≤ 0 := by
        by_cases hk : i = k
        · simp [hk]
        · exact mul_nonpos_of_nonneg_of_nonpos (hrate i k hk) (sub_nonpos.mpr (hi ▸ maxq k))
      have lower : 0 ≤ rate i j * (f j - f i) := by
        unfold generator at *
        have e := hneutral i him hin
        have h := Finset.sum_erase_add (s := Finset.univ)
          (f := fun k => rate i k * (f k - f i)) (Finset.mem_univ j)
        have rest : (∑ k ∈ Finset.univ.erase j, rate i k * (f k - f i)) ≤ 0 :=
          Finset.sum_nonpos (fun k _ => nonpos k)
        rw [e] at h
        linarith
      have e := sub_nonneg.mp (nonneg_of_mul_nonneg_right lower hij.2)
      rw [hi] at e
      exact le_antisymm (maxq j) e
    have reachable (i : ι)
        (h : Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) q i) :
        f i = f q := by
      induction h with
      | refl => rfl
      | tail _ hj ih => exact propagate _ _ ih hj
    exact hgt.ne (reachable m (hirr q m))
  have weight_nonneg (j : ι) : 0 ≤ rate m j * (f m - f j) := by
    by_cases hj : m = j
    · simp [hj]
    · exact mul_nonneg (hrate m j hj) (sub_nonneg.mpr (maxPrinciple j))
  have hsum : rate m n * (f m - f n) ≤ -(generator rate f m) := by
    unfold generator
    rw [← Finset.sum_neg_distrib]
    have hneg (j : ι) : -(rate m j * (f j - f m)) = rate m j * (f m - f j) := by ring
    simp_rw [hneg]
    exact Finset.single_le_sum (fun j _ => weight_nonneg j) (Finset.mem_univ n)
  have hv := mul_le_mul_of_nonneg_left hsum (hπ m).le
  rw [mul_neg, hflux, neg_neg] at hv
  have hf : f m - f n = t n m + t m n := by
    simp [f, (ht m).1, (ht n).1, sub_eq_add_neg]
  rwa [hf, ← mul_assoc] at hv

theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  intro ι _ rate π t hr hi hp hs hstat ht m n hmn
  exact ⟨single_edge_bound hr hi hp hs hstat ht m n hmn,
    by simpa [add_comm] using single_edge_bound hr hi hp hs hstat ht n m hmn.symm⟩
