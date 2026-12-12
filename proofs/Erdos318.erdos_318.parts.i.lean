import FormalConjectures.ErdosProblems.«318»

/-! The single-even construction from the problem. An induction on the
odd terms tracks an odd denominator without computing a common multiple. -/

open Set Filter in
theorem OMA.solution : type_of% @Erdos318.erdos_318.parts.i := by
  let A := insert 2 {n : ℕ | Odd n}
  refine ⟨A, ⟨1 + 0 - 1 / 2, by norm_num, ?_⟩, ?_⟩
  · have t := (tendsto_const_nhds (x := (1:ℝ))).add
      tendsto_one_div_atTop_nhds_zero_nat |>.sub Nat.hasDensity_even
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with n hn
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (Iio n) {x | Even x} (finite_Iio n)
    have e : A ∩ Iio n = insert 2 (Iio n \ {x | Even x}) := by
      ext
      simp [A, ← Nat.not_even_iff_odd]
      grind
    simp only [partialDensity, inter_univ, e, ncard_Iio_nat,
      inter_comm _ (Iio n), ncard_insert_of_notMem
        (show 2 ∉ Iio n \ {x | Even x} by simp) (finite_Iio n).sdiff]
    rw [ncard_Iio_nat] at h
    field_simp
    have := congrArg ((↑) : ℕ → ℝ) h
    push_cast at *
    linarith
  intro hp
  obtain ⟨S,hS,hs,eq⟩ := hp (fun n => if n = 2 then -1 else 1)
    (fun h => by have := congr_fun h ⟨2, by simp [A]⟩; norm_num at this)
    (fun h => by have := congr_fun h ⟨1, by simp [A]⟩; norm_num at this)
    (by rintro _ ⟨x,rfl⟩; by_cases x = 2 <;> simp [*])
  have odd {i} (hi : i ∈ S.erase 2) : Odd i := by
    have h := (hs (Finset.mem_erase.mp hi).2).1
    exact (mem_insert_iff.mp h).resolve_left (Finset.mem_erase.mp hi).1
  by_cases h : 2 ∈ S
  · rw [← Finset.add_sum_erase _ _ h] at eq
    have aux (s : Finset ℕ) (H : s ⊆ S.erase 2) :
        ∃ a b : ℕ, Odd b ∧ (∑ i ∈ s, (if i = 2 then -1 else 1)/(i:ℝ)) * b = a := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0,1,odd_one,by simp⟩
      | @insert x s hx ih =>
        simp only [Finset.insert_subset_iff] at H
        obtain ⟨a,b,hb,e⟩ := ih H.2
        have ho := odd H.1
        have := ho.pos
        refine ⟨b+a*x,b*x,hb.mul ho,?_⟩
        rw [Finset.sum_insert hx, if_neg (Finset.mem_erase.mp H.1).1]
        push_cast
        field_simp
        linear_combination x * e
    obtain ⟨a,b,hb,e⟩ := aux (S.erase 2) Finset.Subset.rfl
    norm_num only [if_true, Nat.cast_ofNat] at eq
    have : (b:ℝ) = 2*a := by linear_combination 2*e - 2*b*eq
    have : b = 2*a := by exact_mod_cast this
    exact (Nat.not_even_iff_odd.mpr hb) ⟨a, by omega⟩
  · exact (Finset.sum_pos (fun i hi => by
      have := (odd (Finset.mem_erase.mpr ⟨by grind,hi⟩)).pos
      rw [if_neg (show i ≠ 2 by grind)]
      positivity) hS).ne' eq
