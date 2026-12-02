import OMAStatements.S_mo_235272
import Mathlib

namespace OMA.P235272w

open OMA.S_mo_235272 Set Filter Topology

theorem inJ_add {f g : NNReal → ℝ} (hf : InJ f) (hg : InJ g) : InJ (f + g) := by
  refine ⟨fun t => (hf.1 t).add (hg.1 t), fun t ht => ?_⟩
  obtain ⟨l, hl⟩ := hf.2 t ht
  obtain ⟨m, hm⟩ := hg.2 t ht
  exact ⟨l + m, hl.add hm⟩

theorem step_inJ (c a : ℝ) : InJ (fun x : NNReal => if c ≤ (x : ℝ) then a else 0) := by
  constructor
  · intro x
    by_cases h : c ≤ (x : ℝ)
    · have he : (fun y : NNReal => if c ≤ (y : ℝ) then a else 0) =ᶠ[𝓝[Set.Ici x] x]
          (fun _ => a) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy' : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.mpr hy
        exact if_pos (h.trans hy')
      have hx : (fun y : NNReal => if c ≤ (y : ℝ) then a else 0) x = a := if_pos h
      exact (continuousWithinAt_const.congr_of_eventuallyEq he hx)
    · have hlt : (x : ℝ) < c := lt_of_not_ge h
      have hmem : {y : NNReal | (y : ℝ) < c} ∈ 𝓝 x :=
        (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hlt
      have he : (fun y : NNReal => if c ≤ (y : ℝ) then a else 0) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hmem] with y hy
        exact if_neg (not_le.mpr hy)
      exact (continuousAt_const.congr he.symm).continuousWithinAt
  · intro x _
    by_cases h : c < (x : ℝ)
    · refine ⟨a, ?_⟩
      have hmem : {y : NNReal | c < (y : ℝ)} ∈ 𝓝 x :=
        (isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds h
      have he : (fun _ : NNReal => a) =ᶠ[𝓝[<] x] (fun y : NNReal => if c ≤ (y : ℝ) then a else 0) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with y hy
        exact (if_pos (le_of_lt hy)).symm
      exact tendsto_const_nhds.congr' he
    · refine ⟨0, ?_⟩
      have hle : (x : ℝ) ≤ c := le_of_not_gt h
      have he : (fun _ : NNReal => (0 : ℝ)) =ᶠ[𝓝[<] x]
          (fun y : NNReal => if c ≤ (y : ℝ) then a else 0) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy' : (y : ℝ) < (x : ℝ) := NNReal.coe_lt_coe.mpr hy
        exact (if_neg (not_le.mpr (lt_of_lt_of_le hy' hle))).symm
      exact tendsto_const_nhds.congr' he

theorem step_not_cont (a : ℝ) (ha : a ≠ 0) :
    ¬ ContinuousAt (fun x : NNReal => if (1 : ℝ) ≤ (x : ℝ) then a else 0) 1 := by
  intro hc
  have h1 : Tendsto (fun x : NNReal => if (1 : ℝ) ≤ (x : ℝ) then a else 0) (𝓝[<] (1 : NNReal))
      (𝓝 a) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : NNReal)))
    simpa using this
  have h0 : Tendsto (fun x : NNReal => if (1 : ℝ) ≤ (x : ℝ) then a else 0) (𝓝[<] (1 : NNReal))
      (𝓝 0) := by
    have he : (fun _ : NNReal => (0 : ℝ)) =ᶠ[𝓝[<] (1 : NNReal)]
        (fun y : NNReal => if (1 : ℝ) ≤ (y : ℝ) then a else 0) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : (y : ℝ) < 1 := by exact_mod_cast (hy : y < 1)
      exact (if_neg (not_le.mpr hy')).symm
    exact tendsto_const_nhds.congr' he
  have : (𝓝[<] (1 : NNReal)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  exact ha (tendsto_nhds_unique h1 h0)

theorem cont_at_f {f : NNReal → ℝ} (hf : InJ f) (t : NNReal)
    (H : ∀ l, Tendsto f (𝓝[<] t) (𝓝 l) → l = f t) : ContinuousAt f t := by
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    have : Ici (0 : NNReal) = univ := Set.eq_univ_of_forall (fun x => Set.mem_Ici.2 (zero_le (a := x)))
    have h := hf.1 0
    rw [this, continuousWithinAt_univ] at h
    exact h
  · obtain ⟨l, hl⟩ := hf.2 t (pos_iff_ne_zero.2 h0)
    have hl' := H l hl
    rw [hl'] at hl
    exact continuousAt_iff_continuous_left_right.2
      ⟨continuousWithinAt_Iio_iff_Iic.1 hl, hf.1 t⟩

theorem char (f g : NNReal → ℝ) (hf : InJ f) (hg : InJ g) : (AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t) := by
  constructor
  · intro h t hc
    have hft : ContinuousAt f t := by
      by_contra hnot
      apply hnot
      apply cont_at_f hf t
      intro l hl
      set c : ℝ := l - f t
      let u : ℕ → NNReal → ℝ := fun n => f + (fun x : NNReal => if (t : ℝ) ≤ (x : ℝ) then c else 0)
        + (fun x : NNReal => if (t : ℝ) + 1 / ((n : ℝ) + 1) ≤ (x : ℝ) then -c else 0)
      have hu : ∀ n, InJ (u n) := fun n => inJ_add (inJ_add hf (step_inJ _ _)) (step_inJ _ _)
      have hconv : Converges u f := by
        intro s hs
        have hst : s ≠ t := fun e => hnot (e ▸ hs)
        have hst' : (s : ℝ) ≠ (t : ℝ) := fun e => hst (NNReal.coe_injective e)
        rcases lt_or_gt_of_ne hst' with h1 | h1
        · have he : (fun n => u n s) = fun _ => f s := by
            funext n
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            simp only [u, Pi.add_apply]
            rw [if_neg (by linarith), if_neg (by linarith)]
            ring
          rw [he]; exact tendsto_const_nhds
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
          have he : (fun _ : ℕ => f s) =ᶠ[atTop] (fun n => u n s) := by
            filter_upwards [eventually_ge_atTop N] with n hn
            have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            simp only [u, Pi.add_apply]
            rw [if_pos (by linarith), if_pos (by linarith)]
            ring
          exact tendsto_const_nhds.congr' he
      have hv : Converges (fun _ => g) g := fun _ _ => tendsto_const_nhds
      have key := h u (fun _ => g) hu (fun _ => hg) hconv hv t hc
      have he : (fun n => (u n + (fun _ => g) n) t) = fun _ => l + g t := by
        funext n
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [u, Pi.add_apply]
        rw [if_pos le_rfl, if_neg (by linarith)]
        simp only [c]; ring
      rw [he] at key
      have := tendsto_nhds_unique tendsto_const_nhds key
      simp only [Pi.add_apply] at this
      linarith
    refine ⟨hft, ?_⟩
    have := hc.sub hft
    simpa using this
  · intro hfg u v _ _ hu hv t ht
    obtain ⟨a, b⟩ := hfg t ht
    exact (hu t a).add (hv t b)

end OMA.P235272w

open OMA.S_mo_235272 OMA.P235272w in
theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  refine ⟨?_, char⟩
  intro hall
  have hF := step_inJ 1 1
  have hG := step_inJ 1 (-1)
  have hzero : ((fun x : NNReal => if (1 : ℝ) ≤ (x : ℝ) then (1 : ℝ) else 0) +
      (fun x : NNReal => if (1 : ℝ) ≤ (x : ℝ) then (-1 : ℝ) else 0)) = fun _ => (0 : ℝ) := by
    funext x
    simp only [Pi.add_apply]
    by_cases h : (1 : ℝ) ≤ (x : ℝ)
    · rw [if_pos h, if_pos h]; norm_num
    · rw [if_neg h, if_neg h]; norm_num
  have := ((char _ _ hF hG).1 (hall _ _ hF hG) 1 (by rw [hzero]; exact continuousAt_const)).1
  exact step_not_cont 1 one_ne_zero this
