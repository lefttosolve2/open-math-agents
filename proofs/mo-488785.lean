import OMAStatements.S_mo_488785

open Filter OMA.S_mo_488785
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_488785.main := by
  constructor
  · intro s hs β hβ w hw
    let scale (n : ℕ) : ℝ := Real.exp (β * ((n : ℝ) + 1) ^ 2)
    let v (n : ℕ) (i : Fin (s n)) : ℝ := scale n * w n i
    have hscale (n : ℕ) : 0 < scale n := Real.exp_pos _
    refine ⟨v, fun n i => mul_pos (hscale n) (hw n i), ?_, ?_⟩
    · intro n i
      unfold normalized
      change (scale n * w n i) / (∑ j, scale n * w n j) = _
      rw [← Finset.mul_sum]
      exact mul_div_mul_left _ _ (hscale n).ne'
    · intro E
      rintro ⟨a, b, ha, hb⟩
      have hshift (n : ℕ) :
          freePerSite β ((n : ℝ) + 1) (E n) (w n) -
            freePerSite β ((n : ℝ) + 1) (E n) (v n) = (n : ℝ) + 1 := by
        haveI : Nonempty (Fin (s n)) := ⟨⟨0, hs n⟩⟩
        have hp : 0 < partition β (E n) (w n) := by
          unfold partition
          exact Finset.sum_pos
            (fun i _ => mul_pos (hw n i) (Real.exp_pos _)) Finset.univ_nonempty
        have hv : partition β (E n) (v n) = scale n * partition β (E n) (w n) := by
          unfold partition
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
        have hn : 0 < (n : ℝ) + 1 := by positivity
        unfold freePerSite
        rw [hv, Real.log_mul (hscale n).ne' hp.ne']
        change -Real.log (partition β (E n) (w n)) / _ -
          -(Real.log (Real.exp (β * ((n : ℝ) + 1)^2)) +
            Real.log (partition β (E n) (w n))) / _ = _
        rw [Real.log_exp]
        field_simp [hβ.ne', hn.ne'] <;> ring
      have hbounded := (ha.sub hb).eventually (Iio_mem_nhds (show a - b < a - b + 1 by linarith))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hbounded
      obtain ⟨m, hm⟩ := exists_nat_gt (a - b + 1)
      have hk := hN (max N m) (le_max_left _ _)
      change freePerSite β (((max N m : ℕ) : ℝ) + 1) (E (max N m)) (w (max N m)) -
        freePerSite β (((max N m : ℕ) : ℝ) + 1) (E (max N m)) (v (max N m)) < a - b + 1 at hk
      rw [hshift] at hk
      have hm' : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
      linarith
  · intro k A c hA hc
    have hk : 0 < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le c.val) c.isLt)
    have hle : A c ≤ ∑ i, A i :=
      Finset.single_le_sum (fun i _ => (hA i).le) (Finset.mem_univ c)
    have hp : 0 < ∑ i, A i := (hA c).trans_le hle
    have hu : ∑ i, A i ≤ (k : ℝ) * A c := by
      simpa using (Finset.sum_le_sum (fun i _ => hc i) :
        (∑ i : Fin k, A i) ≤ ∑ _i : Fin k, A c)
    refine ⟨Real.log_le_log (hA c) hle, ?_⟩
    rw [add_comm, ← Real.log_mul hk.ne' (hA c).ne']
    exact Real.log_le_log hp hu
