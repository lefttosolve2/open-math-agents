import OMAStatements.S_mo_419675

open OMA.S_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hr _ hf hout hinner
  classical
  by_contra! h
  choose miss hmiss using h
  have hcolor (d : D) : c d ≠ miss (vertex d) :=
    fun he => hmiss (vertex d) d rfl he
  have hp (m a b : Fin 3) (ha : a ≠ m) (hb : b ≠ m) :
      inc a b = inc (m+1) b-inc (m+1) a := by
    have he : ∀ m a b : Fin 3, a ≠ m → b ≠ m →
        inc a b = inc (m+1) b - inc (m+1) a := by decide +kernel
    exact he m a b ha hb
  let φ := fun d => inc (miss (vertex d)+1) (c d)
  have hpot (d : D) : inc (c d) (c (rot d)) = φ (rot d)-φ d := by
    have hne : c (rot d) ≠ miss (vertex d) := by simpa [hr d] using hcolor (rot d)
    simpa [φ,hr d] using hp (miss (vertex d)) (c d) (c (rot d)) (hcolor d) hne
  have hsum : (∑ d, inc (c d) (c (rot (flip d)))) = 0 := by
    have he (d : D) : inc (c d) (c (rot (flip d))) = φ (rot (flip d))-φ (flip d) := by
      rw [← hf d]
      exact hpot (flip d)
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    change (∑ d, φ ((flip.trans rot) d)) - (∑ d, φ (flip d)) = 0
    rw [(flip.trans rot).sum_comp φ,Equiv.sum_comp flip φ,sub_self]
  have hpartition : (∑ d, inc (c d) (c (rot (flip d)))) =
      ∑ f : F, ∑ d, if face d = f then inc (c d) (c (rot (flip d))) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp [Finset.sum_ite_eq]
  apply hout
  rw [hpartition,Finset.sum_eq_single outer] at hsum
  · exact hsum
  · intro f _ hfo
    exact hinner f hfo
  · simp
