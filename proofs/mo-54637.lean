import OMAStatements.S_mo_54637

open OMA.S_mo_54637

theorem OMA.solution : type_of% @OMA.S_mo_54637.main := by
  intro V _ G _ p hp hp' I f g h
  classical
  have general {A : Type} [Fintype A] (D : Finset A → Graph)
      (hfin : ∀ s, Finite (D s).1) : conditioning p D I f g := by
    let w := acceptedMass p D
    let z := ∑ s, w s
    have pos (s : Finset A) : 0 ≤ w s := by
      dsimp [w, acceptedMass]
      split_ifs
      · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp') _) (pow_nonneg hp _)
      · exact le_rfl
    constructor
    · intro hz s hc
      have hs : w s ≤ z := Finset.single_le_sum (fun t _ => pos t) (Finset.mem_univ s)
      have he : w s = 0 := le_antisymm (hs.trans_eq hz) (pos s)
      simpa [w, acceptedMass, hc] using he
    · intro hz
      change 0 < z at hz
      refine ⟨?_, ?_, ?_⟩
      · change (∑ s, w s / z) = 1
        rw [← Finset.sum_div]
        exact div_self hz.ne'
      · intro s hs
        by_contra hn
        change 0 < w s / z at hs
        simp [w, acceptedMass, hn] at hs
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        change w s / z * _ + w s / z * _ ≤ w s / z * _
        by_cases hc : (D s).2.Connected
        · rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (h (D s) (hfin s) hc) (div_nonneg (pos s) hz.le)
        · simp [w, acceptedMass, hc]
  exact ⟨general _ (fun _ => inferInstanceAs (Finite ↥(_ : Finset V))),
    general _ (fun _ => inferInstanceAs (Finite V))⟩
