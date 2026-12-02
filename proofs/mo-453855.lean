import OMAStatements.S_mo_453855
/- References:
Lucas, Expected number of steps until a queue of n people has passed all n ordered tests consecutively, 2023, https://mathoverflow.net/questions/453855
-/

open scoped BigOperators
open OMA.S_mo_453855

namespace OMA.Mo453855

private theorem moves_card_add_one {n : ℕ} (s : Tasks n) :
    ((moves s).card : ℝ) + 1 = (2 : ℝ) ^ (ready s).card := by
  have h : (moves s).card + 1 = 2 ^ (ready s).card := by
    rw [moves, Finset.card_erase_add_one (Finset.empty_mem_powerset _), Finset.card_powerset]
  exact_mod_cast h

private theorem moves_card_pos {n : ℕ} {s : Tasks n} (hs : s ≠ ∅) :
    0 < (moves s).card := by
  obtain ⟨b, hb⟩ := Finset.exists_minimal (Finset.nonempty_iff_ne_empty.mpr hs)
  have hbReady : b ∈ ready s :=
    Finset.mem_filter.mpr ⟨hb.prop, fun _ ha hab => hb.le_of_le ha hab⟩
  apply Finset.card_pos.mpr
  refine ⟨{b}, Finset.mem_erase.mpr ⟨by simp, Finset.mem_powerset.mpr ?_⟩⟩
  simpa using hbReady

private theorem card_sdiff_lt_of_mem_moves {n : ℕ} {s u : Tasks n} (hu : u ∈ moves s) :
    (s \ u).card < s.card := by
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hu
  exact Finset.card_lt_card (Finset.sdiff_ssubset
    ((Finset.mem_powerset.mp hsub).trans (Finset.filter_subset _ _))
    (Finset.nonempty_iff_ne_empty.mpr hne))

private theorem survival_nonneg {n : ℕ} (t : ℕ) (s : Tasks n) : 0 ≤ survival t s := by
  induction t generalizing s with
  | zero => rw [survival]; split <;> norm_num
  | succ t ih =>
      rw [survival]
      split
      · exact le_rfl
      · exact div_nonneg (add_nonneg (ih s) (Finset.sum_nonneg (fun u _ => ih (s \ u))))
          (by positivity)

private theorem hasSum_survival_empty {n k : ℕ} :
    HasSum (fun t => survival t (∅ : Tasks n)) (meanSteps k (∅ : Tasks n) : ℝ) := by
  have hsurvival : ∀ t, survival t (∅ : Tasks n) = 0 := by
    intro t
    cases t <;> simp [survival]
  have hmean : meanSteps k (∅ : Tasks n) = 0 := by
    cases k <;> simp [meanSteps]
  simp [hsurvival, hmean]

private theorem hasSum_waiting {f g : ℕ → ℝ} {G d : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hzero : f 0 = 1) (hg : HasSum g G)
    (hgn : ∀ t, 0 ≤ g t) (hd : 1 < d)
    (hstep : ∀ t, f (t + 1) = (f t + g t) / d) :
    HasSum f ((d + G) / (d - 1)) := by
  have hdpos : 0 < d := zero_lt_one.trans hd
  have hdsub : 0 < d - 1 := sub_pos.mpr hd
  have hG : 0 ≤ G := hg.tsum_eq ▸ tsum_nonneg hgn
  let E := (d + G) / (d - 1)
  have hE : 0 ≤ E := div_nonneg (add_nonneg hdpos.le hG) hdsub.le
  have hfixed : 1 + (E + G) / d = E := by
    dsimp [E]
    field_simp
    ring
  have hbound : ∀ N, ∑ t ∈ Finset.range N, f t ≤ E := by
    intro N
    induction N with
    | zero => simpa using hE
    | succ N ih =>
        have hg_le : ∑ t ∈ Finset.range N, g t ≤ G := by
          rw [← hg.tsum_eq]
          exact hg.summable.sum_le_tsum (Finset.range N) (fun t _ => hgn t)
        rw [Finset.sum_range_succ', hzero]
        simp_rw [hstep, ← Finset.sum_div, Finset.sum_add_distrib]
        rw [add_comm _ (1 : ℝ), ← hfixed]
        exact add_le_add_right (div_le_div_of_nonneg_right (add_le_add ih hg_le) hdpos.le) 1
  obtain ⟨L, hL⟩ := summable_of_sum_range_le hf hbound
  have htail : HasSum (fun t => f (t + 1)) ((L + G) / d) := by
    simp_rw [hstep]
    exact (hL.add hg).div_const d
  have hLfixed : L = (L + G) / d + 1 := by
    simpa [hzero] using hL.unique ((hasSum_nat_add_iff 1).mp htail)
  have hmul : (L - 1) * d = L + G := by
    apply (eq_div_iff hdpos.ne').mp
    linarith only [hLfixed]
  have hvalue : L = (d + G) / (d - 1) := by
    apply (eq_div_iff hdsub.ne').mpr
    linarith only [hmul]
  exact hvalue ▸ hL

private theorem hasSum_survival {n : ℕ} (k : ℕ) (s : Tasks n) (hk : s.card ≤ k) :
    HasSum (fun t => survival t s) (meanSteps k s : ℝ) := by
  induction k generalizing s with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst s
      exact hasSum_survival_empty
  | succ k ih =>
      by_cases hs : s = ∅
      · subst s
        exact hasSum_survival_empty
      · have hchildren :
            HasSum (fun t => ∑ u ∈ moves s, survival t (s \ u))
              (∑ u ∈ moves s, (meanSteps k (s \ u) : ℝ)) := by
          apply hasSum_sum
          intro u hu
          apply ih
          have hlt := card_sdiff_lt_of_mem_moves hu
          omega
        have hpos : (0 : ℝ) < (moves s).card := by exact_mod_cast moves_card_pos hs
        have hresult := hasSum_waiting (fun t => survival_nonneg t s)
          (show survival 0 s = 1 by simp [survival, hs]) hchildren
          (fun t => Finset.sum_nonneg (fun u _ => survival_nonneg t (s \ u)))
          (show (1 : ℝ) < (moves s).card + 1 by linarith)
          (fun t => by rw [survival, if_neg hs, moves_card_add_one])
        simpa only [meanSteps, if_neg hs, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
          Rat.cast_one, Rat.cast_sum, add_sub_cancel_right] using hresult

end OMA.Mo453855

theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  apply OMA.Mo453855.hasSum_survival
  simp [Fintype.card_prod]

