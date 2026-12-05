import OMAStatements.S_mo_96275

open OMA.S_mo_96275
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hAB r hr hmin
  let K := i.range
  have hcomm (v : F) : A (i v) = i (B v) := LinearMap.congr_fun hAB v
  have hK {u : E} (hu : u ∈ K) : A u ∈ K := by
    obtain ⟨v, rfl⟩ := hu
    exact ⟨B v, (hcomm v).symm⟩
  have hKperp {v : E} (hv : v ∈ Kᗮ) : A v ∈ Kᗮ := by
    refine (K.mem_orthogonal _).2 fun u hu => ?_
    rw [← hA]
    exact K.inner_right_of_mem_orthogonal (hK hu) hv
  have hLift (s : ℝ) : isEigenvalue B s → isEigenvalue A s := by
    rintro ⟨v, hv, hb⟩
    refine ⟨i v, ?_, ?_⟩
    · exact fun hz => hv (hi (hz.trans (map_zero i).symm))
    · rw [hcomm, hb, map_smul]
  constructor
  · rintro ⟨_, h⟩ s x _ hx hAx
    exact h s ⟨x, hx, hAx⟩
  · intro h
    refine ⟨hLift r hr, ?_⟩
    rintro s ⟨x, hx, hAx⟩
    obtain ⟨u, hu, v, hv, huv⟩ := K.exists_add_mem_mem_orthogonal x
    have hbalance : A u - s • u = -(A v - s • v) := by
      rw [huv, map_add, smul_add] at hAx
      calc
        A u - s • u = (A u + A v - (s • u + s • v)) - (A v - s • v) := by abel
        _ = -(A v - s • v) := by rw [hAx, sub_self, zero_sub]
    have hdiff : A u - s • u = 0 := by
      have hin : A u - s • u ∈ K ⊓ Kᗮ := by
        exact ⟨K.sub_mem (hK hu) (K.smul_mem s hu),
          hbalance ▸ Kᗮ.neg_mem (Kᗮ.sub_mem (hKperp hv) (Kᗮ.smul_mem s hv))⟩
      simpa [K.inf_orthogonal_eq_bot] using hin
    by_cases h0 : u = 0
    · apply h s v hv
      · intro hv0
        exact hx (by simpa [h0, hv0] using huv)
      · exact sub_eq_zero.mp (neg_eq_zero.mp (hbalance.symm.trans hdiff))
    · obtain ⟨w, rfl⟩ := hu
      apply hmin s
      refine ⟨w, fun hw => h0 (by simp [hw]), hi ?_⟩
      rw [← hcomm, map_smul]
      exact sub_eq_zero.mp hdiff
