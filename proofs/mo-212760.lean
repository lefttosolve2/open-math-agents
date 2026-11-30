import OMAStatements.S_mo_212760

open OMA.S_mo_212760 Finset

private def cubeSum {n : ℕ} (a : Cube n → ZMod 2) (I : Cube n) : ZMod 2 :=
  ∑ J ∈ I.powerset, a J

private theorem cubeSum_involutive {n : ℕ} (a : Cube n → ZMod 2) :
    cubeSum (cubeSum a) = a := by
  classical
  funext I
  unfold cubeSum
  calc
    _ = ∑ J ∈ I.powerset, ∑ K ∈ I.powerset, if K ⊆ J then a K else 0 := by
      apply sum_congr rfl
      intro J hJ
      rw [← sum_filter]
      congr 1
      ext K
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h.trans (mem_powerset.mp hJ), h⟩, And.right⟩
    _ = ∑ K ∈ I.powerset, ∑ J ∈ Icc K I, a K := by
      rw [sum_comm]
      apply sum_congr rfl
      intro K _
      rw [Icc_eq_filter_powerset, sum_filter]
    _ = ∑ K ∈ I.powerset, if K = I then a I else 0 := by
      apply sum_congr rfl
      intro K hK
      by_cases he : K = I
      · subst K
        simp
      · have hsub := mem_powerset.mp hK
        have hlt := card_lt_card (ssubset_of_subset_of_ne hsub he)
        rw [if_neg he, sum_const, nsmul_eq_mul, card_Icc_finset hsub, Nat.cast_pow]
        have htwo : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [htwo, zero_pow (show I.card - K.card ≠ 0 by omega), zero_mul]
    _ = a I := by simp

private theorem fiber_sum {n m : ℕ} (p : Cube n → Cube m) (s : Cube m → ZMod 2)
    (I : Cube n) : (∑ y : Cube m, fiberParity p I y * s y) = cubeSum (s ∘ p) I := by
  change _ = ∑ J ∈ I.powerset, s (p J)
  rw [← sum_fiberwise' I.powerset p s]
  apply sum_congr rfl
  intro y _
  simp only [sum_const, nsmul_eq_mul, fiberParity]

theorem OMA.solution : type_of% @OMA.S_mo_212760.main := by
  intro n m d p s
  simp only [fiber_sum]
  constructor
  · rintro ⟨a, ha, he⟩ I hI
    have hfun : s ∘ p = cubeSum a := funext he
    rw [hfun, cubeSum_involutive]
    exact ha I hI
  · intro h
    refine ⟨cubeSum (s ∘ p), h, fun x => ?_⟩
    exact (congrFun (cubeSum_involutive (s ∘ p)) x).symm
