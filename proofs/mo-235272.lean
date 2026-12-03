import OMAStatements.S_mo_235272
import Mathlib.Topology.Order.OrderClosed

namespace OMA.P_mo_235272

open Set Filter Topology OMA.S_mo_235272

/-- The indicator function of `[a, b)` on `ℝ≥0` is càdlàg. -/
private lemma inJ_indicator_Ico (a b : NNReal) :
    InJ (fun s : NNReal => if a ≤ s ∧ s < b then (1 : ℝ) else 0) := by
  let h : Path := fun s => if a ≤ s ∧ s < b then 1 else 0
  constructor
  · intro t
    by_cases ht : a ≤ t ∧ t < b
    · have hmem : Ico t b ∈ 𝓝[≥] t := Ico_mem_nhdsGE ht.2
      have hev : ∀ᶠ s in 𝓝[≥] t, h s = h t := by
        filter_upwards [hmem] with s hs
        have hsa : a ≤ s := le_trans ht.1 hs.1
        simp [h, ht, hsa, hs.2]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
    · by_cases hta : t < a
      · have hmem : Ico t a ∈ 𝓝[≥] t := Ico_mem_nhdsGE hta
        have hev : ∀ᶠ s in 𝓝[≥] t, h s = h t := by
          filter_upwards [hmem] with s hs
          have hna : ¬ (a ≤ s) := not_le.mpr hs.2
          simp [h, ht, hna]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
      · have hbt : b ≤ t := by
          push_neg at ht
          exact ht (not_lt.mp hta)
        have hmem : Ici t ∈ 𝓝[≥] t := self_mem_nhdsWithin
        have hev : ∀ᶠ s in 𝓝[≥] t, h s = h t := by
          filter_upwards [hmem] with s hs
          have hnb : ¬ (s < b) := not_lt.mpr (le_trans hbt hs)
          simp [h, ht, hnb]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
  · intro t htpos
    by_cases h1 : a < t ∧ t ≤ b
    · refine ⟨1, ?_⟩
      have hmem : Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT h1.1
      have hev : ∀ᶠ s in 𝓝[<] t, h s = 1 := by
        filter_upwards [hmem] with s hs
        have hsa : a ≤ s := le_of_lt hs.1
        have hsb : s < b := lt_of_lt_of_le hs.2 h1.2
        simp [h, hsa, hsb]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
    · refine ⟨0, ?_⟩
      by_cases hta : t ≤ a
      · have hmem : Iio t ∈ 𝓝[<] t := self_mem_nhdsWithin
        have hev : ∀ᶠ s in 𝓝[<] t, h s = 0 := by
          filter_upwards [hmem] with s hs
          have hna : ¬ (a ≤ s) := not_le.mpr (lt_of_lt_of_le hs hta)
          simp [h, hna]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
      · have hbt : b < t := by
          push_neg at h1
          exact h1 (not_le.mp hta)
        have hmem : Ioo b t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hbt
        have hev : ∀ᶠ s in 𝓝[<] t, h s = 0 := by
          filter_upwards [hmem] with s hs
          have hnb : ¬ (s < b) := not_lt.mpr (le_of_lt hs.1)
          simp [h, hnb]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)

private lemma inJ_add {f g : Path} (hf : InJ f) (hg : InJ g) : InJ (f + g) := by
  constructor
  · intro t
    exact (hf.1 t).add (hg.1 t)
  · intro t ht
    obtain ⟨lf, hlf⟩ := hf.2 t ht
    obtain ⟨lg, hlg⟩ := hg.2 t ht
    exact ⟨lf + lg, hlf.add hlg⟩

private lemma inJ_step_one : InJ (fun s : NNReal => if (1 : NNReal) ≤ s then (1 : ℝ) else 0) := by
  let f : Path := fun s => if (1 : NNReal) ≤ s then 1 else 0
  constructor
  · intro t
    by_cases ht : (1 : NNReal) ≤ t
    · have hev : ∀ᶠ s in 𝓝[≥] t, f s = f t := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [f, ht, le_trans ht hs]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
    · have hmem : Ico t 1 ∈ 𝓝[≥] t := Ico_mem_nhdsGE (not_le.mp ht)
      have hev : ∀ᶠ s in 𝓝[≥] t, f s = f t := by
        filter_upwards [hmem] with s hs
        simp [f, ht, not_le.mpr hs.2]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
  · intro t htpos
    by_cases ht : (1 : NNReal) < t
    · refine ⟨1, ?_⟩
      have hmem : Ioo 1 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
      have hev : ∀ᶠ s in 𝓝[<] t, f s = 1 := by
        filter_upwards [hmem] with s hs
        simp [f, le_of_lt hs.1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)
    · refine ⟨0, ?_⟩
      have hev : ∀ᶠ s in 𝓝[<] t, f s = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [f, not_le.mpr (lt_of_lt_of_le hs (not_lt.mp ht))]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hh => hh.symm)

private lemma inJ_neg {f : Path} (hf : InJ f) : InJ (-f) := by
  constructor
  · intro t; exact (hf.1 t).neg
  · intro t ht
    obtain ⟨l, hl⟩ := hf.2 t ht
    exact ⟨-l, hl.neg⟩

private lemma char_iff (f g : Path) (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro hpres t hfg
    -- Note that ContinuousAt f t ↔ ContinuousAt g t since ContinuousAt (f + g) t!
    suffices hcf : ContinuousAt f t by
      refine ⟨hcf, ?_⟩
      have hg_eq : g = (f + g) - f := by ext s; simp
      rw [hg_eq]
      exact hfg.sub hcf
    by_contra hncf
    let δ : ℕ → NNReal := fun n => ((n + 1 : ℕ) : NNReal)⁻¹
    have hδpos : ∀ n, (0 : NNReal) < δ n := fun n => by
      dsimp only [δ]
      exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    let bump : ℕ → Path := fun n s => if t ≤ s ∧ s < t + δ n then 1 else 0
    let u : ℕ → Path := fun n => f + bump n
    let v : ℕ → Path := fun _ => g
    have huJ : ∀ n, InJ (u n) := fun n => inJ_add hf (inJ_indicator_Ico t (t + δ n))
    have hvJ : ∀ n, InJ (v n) := fun _ => hg
    have huconv : Converges u f := by
      intro s hcs
      have hst : s ≠ t := fun heq => hncf (heq ▸ hcs)
      have hev : ∀ᶠ n in atTop, u n s = f s := by
        rcases lt_or_gt_of_ne hst with hlt | hgt
        · refine Filter.Eventually.of_forall fun n => ?_
          have hns : ¬ (t ≤ s) := not_le.mpr hlt
          simp [u, bump, hns]
        · have hpos : (0 : ℝ) < (s : ℝ) - (t : ℝ) := by
            exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt)
          obtain ⟨N, hN⟩ := exists_nat_gt (((s : ℝ) - (t : ℝ))⁻¹)
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          have hle : t + δ n ≤ s := by
            rw [← NNReal.coe_le_coe]
            push_cast [δ]
            have h1 : ((s : ℝ) - (t : ℝ))⁻¹ < (n : ℝ) + 1 := by
              have hleN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hinv : ((n : ℝ) + 1)⁻¹ < (s : ℝ) - (t : ℝ) := by
              rw [inv_lt_comm₀ hn1pos hpos]
              exact h1
            linarith
          have hns : ¬ (s < t + δ n) := not_lt.mpr hle
          simp [u, bump, hns]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hvconv : Converges v g := fun s _ => tendsto_const_nhds
    have hsum := hpres u v huJ hvJ huconv hvconv t hfg
    have hconst : (fun n => (u n + v n) t) = fun _ => (f + g) t + 1 := by
      ext n
      have hlt : t < t + δ n := lt_add_of_pos_right t (hδpos n)
      simp only [Pi.add_apply, u, v, bump, le_refl, hlt, and_self, ↓reduceIte]
      ring
    rw [hconst] at hsum
    have heq := tendsto_nhds_unique hsum tendsto_const_nhds
    linarith
  · intro h u v _ _ hu hv t hfg
    obtain ⟨hcf, hcg⟩ := h t hfg
    exact (hu t hcf).add (hv t hcg)

theorem solution : (¬ ∀ (f g : Path), InJ f → InJ g → AdditionPreservesAt f g) ∧
    ∀ (f g : Path), InJ f → InJ g → (AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t) := by
  refine ⟨?_, char_iff⟩
  intro hall
  let f : Path := fun s => if (1 : NNReal) ≤ s then 1 else 0
  let g : Path := -f
  have hf : InJ f := inJ_step_one
  have hg : InJ g := inJ_neg hf
  have hpres := hall f g hf hg
  have hcont := (char_iff f g hf hg).mp hpres 1 (by
    have h0 : f + g = 0 := by ext s; simp [g]
    rw [h0]; exact continuousAt_const)
  -- f is NOT continuous at 1: evaluate along u n = 1 - 1/(n+2) → 1!
  have hf1 : f 1 = 1 := by simp [f]
  let seq : ℕ → NNReal := fun n => ⟨1 - 1 / ((n : ℝ) + 2), by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith
    linarith⟩
  have hseq_lt : ∀ n, seq n < (1 : NNReal) := fun n => by
    rw [← NNReal.coe_lt_coe]
    change 1 - 1 / ((n : ℝ) + 2) < 1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hseq_tend : Tendsto seq atTop (𝓝 (1 : NNReal)) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ))
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h1 : ε⁻¹ < (n : ℝ) + 2 := by linarith
      calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ (ne_of_gt hε)).symm
        _ < ε * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left h1 hε
    simpa using tendsto_const_nhds.sub h0
  have hlim1 : Tendsto (fun n => f (seq n)) atTop (𝓝 (f 1)) :=
    hcont.1.tendsto.comp hseq_tend
  have hlim0 : Tendsto (fun n => f (seq n)) atTop (𝓝 0) := by
    have heq : (fun n => f (seq n)) = fun _ => 0 := by
      ext n; simp [f, not_le.mpr (hseq_lt n)]
    rw [heq]
    exact tendsto_const_nhds
  have h01 := tendsto_nhds_unique hlim0 hlim1
  rw [hf1] at h01
  norm_num at h01

end OMA.P_mo_235272

theorem OMA.solution : type_of% @OMA.S_mo_235272.main :=
  OMA.P_mo_235272.solution
