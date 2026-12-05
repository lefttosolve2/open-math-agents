import OMAStatements.S_mo_74020
import Mathlib
open OMA.S_mo_74020 Filter
noncomputable section

private theorem chart (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P)
    (hu : IsOpen U) (hg : Differentiable ℝ g) (hL : ∀ q ∈ U, DifferentiableAt ℝ L (X q))
    (hinv : ∀ q ∈ U, L (X q) = q.1)
    (hX : ∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) :
    ∃ z : P → ℝ, (∀ s : ℝ, (s,0) ∈ U → z (X (s,0)) = g s) ∧
      ∀ q ∈ U, let p := X q; DifferentiableAt ℝ z p ∧ z p = g q.1 ∧
        (c p * z p + d p ≠ 0 → dy z p ≠ 0 → SolvesAt a b c d z p) := by
  let z := g ∘ L
  have val (q : P) (hq : q ∈ U) : z (X q) = g q.1 := congrArg g (hinv q hq)
  refine ⟨z, fun s hs => val _ hs, ?_⟩
  intro q hq
  dsimp only
  have hd : DifferentiableAt ℝ z (X q) := (hg _).comp _ (hL q hq)
  refine ⟨hd, val q hq, fun hc hy => ⟨hd, hc, hy, ?_⟩⟩
  unfold ratio dx dy at *
  rw [val q hq] at hc ⊢
  let A := a (X q) * g q.1 + b (X q)
  let C := c (X q) * g q.1 + d (X q)
  let D := fderiv ℝ z (X q)
  change A / C = D (1,0) / D (0,1)
  have cont : Continuous (fun t : ℝ => (q.1,t)) := continuous_const.prodMk continuous_id
  have ev : ∀ᶠ t in nhds q.2, (q.1,t) ∈ U := cont.continuousAt.eventually_mem (hu.mem_nhds hq)
  have hconst : HasDerivAt (z ∘ fun t => X (q.1,t)) 0 q.2 := (hasDerivAt_const q.2 (g q.1)).congr_of_eventuallyEq (ev.mono fun t ht => val _ ht)
  have hzero : D (C,-A) = 0 := (hd.hasFDerivAt.comp_hasDerivAt q.2 (hX q hq)).unique hconst
  have he : (C,-A) = C • ((1,0) : P) - A • ((0,1) : P) := by ext <;> simp
  rw [he, map_sub, map_smul, map_smul] at hzero
  apply (div_eq_div_iff hc hy).2
  simp only [smul_eq_mul] at hzero
  linarith only [hzero, mul_comm C (D (1,0))]

private def aff (k K : ℝ) (p : P) := k * p.1 + p.2 + K

private theorem aff_smooth (k K : ℝ) : ContDiff ℝ ⊤ (aff k K) :=
  ((contDiff_const.mul contDiff_fst).add contDiff_snd).add contDiff_const

private theorem aff_calc (k K : ℝ) (p : P) :
    DifferentiableAt ℝ (aff k K) p ∧ dy (aff k K) p = 1 ∧ ratio (aff k K) p = k := by
  have h : HasFDerivAt (aff k K) (k • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul k).add hasFDerivAt_snd).add_const K
  exact ⟨h.differentiableAt, by simp [dy, h.fderiv], by simp [ratio, dx, dy, h.fderiv]⟩

theorem OMA.solution : type_of% @OMA.S_mo_74020.main := by
  refine ⟨chart, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const,
      contDiff_const, contDiff_const, fun K => ⟨aff 1 0, aff 1 K, aff_smooth .., aff_smooth .., ?_⟩⟩
    intro p
    obtain ⟨hd, hy, hr⟩ := aff_calc 1 0 p
    obtain ⟨hd', hy', hr'⟩ := aff_calc 1 K p
    refine ⟨⟨hd, by simp, by simp [hy], by simp [hr]⟩,
      ⟨hd', by simp, by simp [hy'], by simp [hr']⟩, hr.trans hr'.symm, ?_⟩
    simp [aff]
  · intro e he
    let k := min (1/2) (e/2)
    have hk : 0 < k := lt_min (by norm_num) (by positivity)
    have hk1 : k ≤ 1/2 := min_le_left ..
    have hk2 : k ≤ e/2 := min_le_right ..
    let b : P → ℝ := fun p => -(k * p.2)
    let d : P → ℝ := fun p => k * p.1 + 2
    have hb : ContDiff ℝ ⊤ b := (contDiff_const.mul contDiff_snd).neg
    have hd : ContDiff ℝ ⊤ d := (contDiff_const.mul contDiff_fst).add contDiff_const
    refine ⟨fun _ => k, b, fun _ => 0, d, aff 0 0, aff k 2,
      contDiff_const, hb, contDiff_const, hd, aff_smooth .., aff_smooth .., ?_⟩
    intro p hp
    have hp1 : -1 ≤ p.1 := hp.1.1
    have hd1 : 1 ≤ d p := by
      dsimp [d]
      linarith [mul_le_mul_of_nonneg_left hp1 hk.le]
    have hn : d p ≠ 0 := by linarith
    obtain ⟨hz, hy, hr⟩ := aff_calc 0 0 p
    obtain ⟨hz', hy', hr'⟩ := aff_calc k 2 p
    refine ⟨by simpa using mul_ne_zero hk.ne' hn,
      ⟨hz, by simpa using hn, by simp [hy], ?_⟩,
      ⟨hz', by simpa using hn, by simp [hy'], ?_⟩, ?_, ?_⟩
    · simp [aff, b, hr]
    · rw [hr']
      simp only [zero_mul, zero_add]
      apply (div_eq_iff hn).2
      dsimp [aff,b,d]
      ring
    · rw [hr, hr', zero_sub, abs_neg, abs_of_pos hk]
      linarith
    · have hgap : aff 0 0 p - aff k 2 p = -d p := by dsimp [aff,d]; ring
      rw [hgap, abs_neg, abs_of_nonneg (by linarith : 0 ≤ d p)]
      exact hd1
  · let f : P → ℝ := fun p => p.1^2 + p.2^2
    have hf : ContDiff ℝ ⊤ f := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
    refine ⟨fun _ => 0, f, fun _ => 0, f, aff 1 0, contDiff_const, hf, contDiff_const, hf,
      aff_smooth .., ?_, ?_⟩
    · intro p hp
      have hn : f p ≠ 0 := by
        intro h
        have h1 : p.1 = 0 := by dsimp [f] at h; nlinarith [sq_nonneg p.2]
        have h2 : p.2 = 0 := by dsimp [f] at h; nlinarith [sq_nonneg p.1]
        exact hp (Prod.ext h1 h2)
      obtain ⟨hd, hy, hr⟩ := aff_calc 1 0 p
      exact ⟨hd, by simpa using hn, by simp [hy], by simp [hr, hn]⟩
    · intro w hw
      exact hw.2.1 (by simp [f])
