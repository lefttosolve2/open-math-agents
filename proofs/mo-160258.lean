import OMAStatements.S_mo_160258
import Mathlib

namespace OMA.S_mo_160258.Proof

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal Classical

private structure Tape where
  toFun : ℕ → Bool

private lemma Tape.ext_iff (x y : Tape) : x = y ↔ ∀ n, x.toFun n = y.toFun n := by
  constructor
  · intro h n
    rw [h]
  · intro h
    cases x
    cases y
    simp only [Tape.mk.injEq]
    exact funext h

private lemma Tape.exists_ne {x y : Tape} (h : x ≠ y) : ∃ n, x.toFun n ≠ y.toFun n := by
  by_contra hall
  push Not at hall
  exact h ((Tape.ext_iff x y).2 hall)

private noncomputable def firstDiff (x y : Tape) (h : x ≠ y) : ℕ :=
  Nat.find (Tape.exists_ne h)

private lemma firstDiff_spec {x y : Tape} (h : x ≠ y) :
    x.toFun (firstDiff x y h) ≠ y.toFun (firstDiff x y h) :=
  Nat.find_spec (Tape.exists_ne h)

private lemma firstDiff_min {x y : Tape} (h : x ≠ y) {k : ℕ} (hk : k < firstDiff x y h) :
    x.toFun k = y.toFun k := by
  by_contra hne
  exact Nat.find_min (Tape.exists_ne h) hk hne

private lemma firstDiff_le {x y : Tape} (h : x ≠ y) {k : ℕ} (hk : x.toFun k ≠ y.toFun k) :
    firstDiff x y h ≤ k :=
  Nat.find_min' (Tape.exists_ne h) hk

private lemma firstDiff_comm {x y : Tape} (h : x ≠ y) :
    firstDiff x y h = firstDiff y x h.symm := by
  apply le_antisymm
  · exact firstDiff_le h (firstDiff_spec h.symm).symm
  · exact firstDiff_le h.symm (firstDiff_spec h).symm

private noncomputable def distTape (x y : Tape) : ℝ :=
  if h : x = y then 0 else (1 / 2 : ℝ) ^ firstDiff x y h

private lemma distTape_self (x : Tape) : distTape x x = 0 := by
  simp [distTape]

private lemma distTape_comm (x y : Tape) : distTape x y = distTape y x := by
  by_cases h : x = y
  · subst h
    rfl
  · simp only [distTape, dif_neg h, dif_neg (Ne.symm h), firstDiff_comm h]

private lemma distTape_nonneg (x y : Tape) : 0 ≤ distTape x y := by
  by_cases h : x = y
  · simp [distTape, h]
  · simp only [distTape, dif_neg h]
    positivity

private lemma distTape_triangle (x y z : Tape) : distTape x z ≤ distTape x y + distTape y z := by
  by_cases hxz : x = z
  · rw [hxz, distTape_self]
    exact add_nonneg (distTape_nonneg z y) (distTape_nonneg y z)
  · by_cases hxy : x = y
    · subst hxy
      rw [distTape_self, zero_add]
    · by_cases hyz : y = z
      · subst hyz
        rw [distTape_self, add_zero]
      · have hle : min (firstDiff x y hxy) (firstDiff y z hyz) ≤ firstDiff x z hxz := by
          by_contra hlt
          push Not at hlt
          have h1 : x.toFun (firstDiff x z hxz) = y.toFun (firstDiff x z hxz) :=
            firstDiff_min hxy (lt_of_lt_of_le hlt (min_le_left _ _))
          have h2 : y.toFun (firstDiff x z hxz) = z.toFun (firstDiff x z hxz) :=
            firstDiff_min hyz (lt_of_lt_of_le hlt (min_le_right _ _))
          exact firstDiff_spec hxz (h1.trans h2)
        have hpow_le : ∀ a b : ℕ, a ≤ b → (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a := by
          intro a b hab
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hab
        have hmax : distTape x z ≤ max (distTape x y) (distTape y z) := by
          simp only [distTape, dif_neg hxz, dif_neg hxy, dif_neg hyz]
          rcases le_total (firstDiff x y hxy) (firstDiff y z hyz) with hle' | hle'
          · rw [min_eq_left hle'] at hle
            exact le_trans (hpow_le _ _ hle) (le_max_left _ _)
          · rw [min_eq_right hle'] at hle
            exact le_trans (hpow_le _ _ hle) (le_max_right _ _)
        exact le_trans hmax (max_le (le_add_of_nonneg_right (distTape_nonneg y z))
          (le_add_of_nonneg_left (distTape_nonneg x y)))

private lemma eq_of_distTape_eq_zero {x y : Tape} (h : distTape x y = 0) : x = y := by
  by_contra hne
  simp only [distTape, dif_neg hne] at h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ firstDiff x y hne := by positivity
  linarith

private noncomputable instance : MetricSpace Tape where
  dist := distTape
  dist_self := distTape_self
  dist_comm := distTape_comm
  dist_triangle := distTape_triangle
  eq_of_dist_eq_zero := eq_of_distTape_eq_zero

private lemma distTape_eq_one_of_zero_ne {x y : Tape} (h : x.toFun 0 ≠ y.toFun 0) :
    dist x y = 1 := by
  have hne : x ≠ y := fun heq => h (by rw [heq])
  have hfd : firstDiff x y hne = 0 := Nat.eq_zero_of_le_zero (firstDiff_le hne h)
  change distTape x y = 1
  simp [distTape, dif_neg hne, hfd]

private lemma eq_of_dist_lt_pow {x y : Tape} {n : ℕ} (h : dist x y < (1 / 2 : ℝ) ^ n) :
    ∀ k ≤ n, x.toFun k = y.toFun k := by
  intro k hk
  by_cases hxy : x = y
  · rw [hxy]
  · have hfd : n < firstDiff x y hxy := by
      by_contra hle
      push Not at hle
      have hge : (1 / 2 : ℝ) ^ n ≤ dist x y := by
        change (1 / 2 : ℝ) ^ n ≤ distTape x y
        simp only [distTape, dif_neg hxy]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      linarith
    exact firstDiff_min hxy (lt_of_le_of_lt hk hfd)

private lemma dist_le_pow_of_eq {x y : Tape} {n : ℕ} (h : ∀ k < n, x.toFun k = y.toFun k) :
    dist x y ≤ (1 / 2 : ℝ) ^ n := by
  change distTape x y ≤ (1 / 2 : ℝ) ^ n
  by_cases hxy : x = y
  · simp only [distTape, dif_pos hxy]
    positivity
  · simp only [distTape, dif_neg hxy]
    have hge : n ≤ firstDiff x y hxy := by
      by_contra hlt
      push Not at hlt
      exact firstDiff_spec hxy (h _ hlt)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hge

private noncomputable def tapeHomeomorph : Tape ≃ₜ (ℕ → Bool) where
  toFun := Tape.toFun
  invFun := Tape.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro n
    rw [continuous_discrete_rng]
    intro b
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, ?_⟩
    intro y hy
    have heq : y.toFun n = x.toFun n := eq_of_dist_lt_pow hy n le_rfl
    show y.toFun n = b
    rw [heq]
    exact hx
  continuous_invFun := by
    rw [Metric.continuous_iff']
    intro w ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    have hopen : IsOpen {v : ℕ → Bool | ∀ k < n, v k = w k} := by
      have hset : {v : ℕ → Bool | ∀ k < n, v k = w k} =
          ⋂ k : Fin n, (fun v : ℕ → Bool => v k.1) ⁻¹' {w k.1} := by
        ext v
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
        exact ⟨fun h k => h k.1 k.2, fun h k hk => h ⟨k, hk⟩⟩
      rw [hset]
      exact isOpen_iInter_of_finite (fun k => isOpen_discrete _ |>.preimage (continuous_apply k.1))
    have hmem : w ∈ {v : ℕ → Bool | ∀ k < n, v k = w k} := fun _ _ => rfl
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro v hv
    show dist (Tape.mk v) (Tape.mk w) < ε
    exact lt_of_le_of_lt (dist_le_pow_of_eq hv) hn

private noncomputable instance : CompactSpace Tape :=
  tapeHomeomorph.symm.compactSpace

private noncomputable instance : MeasurableSpace Tape := borel Tape

private instance : BorelSpace Tape := ⟨rfl⟩

private def step (i : Bool × ℕ) (x : Tape) : Tape :=
  ⟨fun k =>
    match k with
    | 0 => x.toFun (i.2 + 1)
    | 1 => i.1
    | m + 2 => x.toFun (m + 1)⟩

private lemma continuous_step (i : Bool × ℕ) : Continuous (step i) := by
  have hcomp : Continuous (tapeHomeomorph ∘ step i) := by
    rw [continuous_pi_iff]
    intro k
    cases k with
    | zero =>
      exact (continuous_apply (i.2 + 1)).comp tapeHomeomorph.continuous
    | succ k' =>
      cases k' with
      | zero => exact continuous_const
      | succ m => exact (continuous_apply (m + 1)).comp tapeHomeomorph.continuous
  simpa [Function.comp_def] using tapeHomeomorph.symm.continuous.comp hcomp

private lemma measurable_step_uncurry : Measurable (fun p : (Bool × ℕ) × Tape => step p.1 p.2) := by
  intro s hs
  have hpre : (fun p : (Bool × ℕ) × Tape => step p.1 p.2) ⁻¹' s =
      ⋃ i : Bool × ℕ, ({i} : Set (Bool × ℕ)) ×ˢ (step i ⁻¹' s) := by
    ext ⟨i, x⟩
    simp [mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion (fun i =>
    (MeasurableSet.singleton i).prod ((continuous_step i).measurable hs))

private def fixedPt (u : ℕ → Bool × ℕ) : Tape :=
  ⟨fun k =>
    match k with
    | 0 => (u ((u 0).2 + 1)).1
    | m + 1 => (u m).1⟩

private lemma measurable_fixedPt : Measurable fixedPt := by
  have hcomp : Measurable (tapeHomeomorph ∘ fixedPt) := by
    rw [measurable_pi_iff]
    intro k
    cases k with
    | zero =>
      intro s _
      have hpre : (fun u : ℕ → Bool × ℕ => (u ((u 0).2 + 1)).1) ⁻¹' s =
          ⋃ j : ℕ, ({u : ℕ → Bool × ℕ | (u 0).2 = j} ∩
            {u : ℕ → Bool × ℕ | (u (j + 1)).1 ∈ s}) := by
        ext u
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨(u 0).2, rfl, h⟩, fun ⟨j, hj, h⟩ => by simpa [hj] using h⟩
      change MeasurableSet ((fun u : ℕ → Bool × ℕ => (u ((u 0).2 + 1)).1) ⁻¹' s)
      rw [hpre]
      exact MeasurableSet.iUnion (fun j =>
        ((measurable_snd.comp (measurable_pi_apply 0)) (MeasurableSet.singleton j)).inter
          ((measurable_fst.comp (measurable_pi_apply (j + 1))) MeasurableSet.of_discrete))
    | succ m =>
      exact measurable_fst.comp (measurable_pi_apply m)
  have hsymm : Measurable tapeHomeomorph.symm := tapeHomeomorph.symm.continuous.measurable
  simpa [Function.comp_def] using hsymm.comp hcomp

private lemma step_fixedPt (u : ℕ → Bool × ℕ) :
    step (u 0) (fixedPt (fun n => u (n + 1))) = fixedPt u := by
  rw [Tape.ext_iff]
  intro k
  cases k with
  | zero => rfl
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ m => rfl

private lemma forward_tape (u : ℕ → Bool × ℕ) (x : Tape) (n m : ℕ) :
    (OMA.S_mo_160258.forward step u x n).toFun (n + m + 1) = x.toFun (m + 1) := by
  induction n generalizing m with
  | zero => simp [OMA.S_mo_160258.forward]
  | succ n ih =>
    have hidx : n + 1 + m + 1 = (n + m) + 2 := by omega
    rw [hidx]
    change (step (u n) (OMA.S_mo_160258.forward step u x n)).toFun ((n + m) + 2) = x.toFun (m + 1)
    simp only [step]
    exact ih m

private lemma forward_head_of_ge (u : ℕ → Bool × ℕ) (x : Tape) {n : ℕ} (hge : n ≤ (u n).2) :
    (OMA.S_mo_160258.forward step u x (n + 1)).toFun 0 = x.toFun ((u n).2 - n + 1) := by
  change (step (u n) (OMA.S_mo_160258.forward step u x n)).toFun 0 = x.toFun ((u n).2 - n + 1)
  simp only [step]
  have hidx : (u n).2 + 1 = n + ((u n).2 - n) + 1 := by omega
  rw [hidx]
  exact forward_tape u x n ((u n).2 - n)

private lemma hasSum_telescope_real (m : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ) / (((n + m + 1 : ℕ) : ℝ) * ((n + m + 2 : ℕ) : ℝ)))
      (1 / ((m + 1 : ℕ) : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + m + 1 : ℕ) : ℝ) * ((n + m + 2 : ℕ) : ℝ)) =
        1 / ((m + 1 : ℕ) : ℝ) - 1 / ((N + m + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + m + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + m + 2 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 1 + m + 1 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hpart]
  have hzero : Tendsto (fun N : ℕ => 1 / ((N + m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ => ((N + m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (m + 1))
    exact tendsto_const_nhds.div_atTop hnat
  simpa using tendsto_const_nhds.sub hzero

private lemma tsum_telescope_ennreal (m : ℕ) :
    ∑' n : ℕ, ((1 : ℝ≥0∞) / (((n + m + 1 : ℕ) : ℝ≥0∞) * ((n + m + 2 : ℕ) : ℝ≥0∞))) =
      1 / ((m + 1 : ℕ) : ℝ≥0∞) := by
  have hr := (hasSum_telescope_real m).tsum_eq
  have hconv : ∀ n : ℕ,
      ((1 : ℝ≥0∞) / (((n + m + 1 : ℕ) : ℝ≥0∞) * ((n + m + 2 : ℕ) : ℝ≥0∞))) =
        ENNReal.ofReal ((1 : ℝ) / (((n + m + 1 : ℕ) : ℝ) * ((n + m + 2 : ℕ) : ℝ))) := by
    intro n
    have hpos : (0 : ℝ) < ((n + m + 1 : ℕ) : ℝ) * ((n + m + 2 : ℕ) : ℝ) := by positivity
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp_rw [hconv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_telescope_real m).summable,
    hr]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

private noncomputable def muBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure muBool := by
  constructor
  simp [muBool, ENNReal.inv_two_add_inv_two]

private noncomputable def wNat (k : ℕ) : ℝ≥0∞ :=
  (1 : ℝ≥0∞) / (((k + 1 : ℕ) : ℝ≥0∞) * ((k + 2 : ℕ) : ℝ≥0∞))

private noncomputable def muNat : Measure ℕ :=
  Measure.sum (fun k : ℕ => wNat k • Measure.dirac k)

private instance : IsProbabilityMeasure muNat := by
  constructor
  rw [muNat, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one, wNat]
  have h0 := tsum_telescope_ennreal 0
  simpa using h0

private noncomputable def nu : Measure (Bool × ℕ) :=
  muBool.prod muNat

private instance : IsProbabilityMeasure nu :=
  show IsProbabilityMeasure (muBool.prod muNat) from inferInstance

private def flipU (u : ℕ → Bool × ℕ) : ℕ → Bool × ℕ :=
  fun n => (!(u n).1, (u n).2)

private lemma measurable_flipU : Measurable flipU := by
  rw [measurable_pi_iff]
  intro n
  exact (Measurable.of_discrete (f := Prod.map Bool.not id)).comp (measurable_pi_apply n)

private def flipTape (x : Tape) : Tape :=
  ⟨fun k => !(x.toFun k)⟩

private lemma flipTape_fixedPt (u : ℕ → Bool × ℕ) :
    flipTape (fixedPt u) = fixedPt (flipU u) := by
  rw [Tape.ext_iff]
  intro k
  cases k with
  | zero => rfl
  | succ m => rfl

private lemma continuous_flipTape : Continuous flipTape := by
  have hcomp : Continuous (tapeHomeomorph ∘ flipTape) := by
    rw [continuous_pi_iff]
    intro k
    exact (continuous_of_discreteTopology (f := Bool.not)).comp
      ((continuous_apply k).comp tapeHomeomorph.continuous)
  simpa [Function.comp_def] using tapeHomeomorph.symm.continuous.comp hcomp

private lemma measurable_flipTape : Measurable flipTape :=
  continuous_flipTape.measurable

private lemma map_not_muBool : Measure.map Bool.not muBool = muBool := by
  rw [muBool, Measure.map_add _ _ Measurable.of_discrete, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' Measurable.of_discrete false,
    Measure.map_dirac' Measurable.of_discrete true, add_comm]
  rfl

private lemma map_flipI_nu : Measure.map (Prod.map Bool.not id) nu = nu := by
  rw [nu, ← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
    map_not_muBool, Measure.map_id]

private lemma map_flipU_P :
    Measure.map flipU (Measure.infinitePi (fun _ : ℕ => nu)) =
      Measure.infinitePi (fun _ : ℕ => nu) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => nu)
    (f := fun _ : ℕ => Prod.map Bool.not id) (fun _ => Measurable.of_discrete)
  have hfun : (fun x : ℕ → Bool × ℕ => fun i => Prod.map Bool.not id (x i)) = flipU := rfl
  rw [hfun] at h
  simpa only [map_flipI_nu] using h

private lemma map_flipTape_rho :
    let P := Measure.infinitePi (fun _ : ℕ => nu)
    let ρ := Measure.map fixedPt P
    Measure.map flipTape ρ = ρ := by
  intro P ρ
  rw [Measure.map_map measurable_flipTape measurable_fixedPt]
  have hcomp : flipTape ∘ fixedPt = fixedPt ∘ flipU := funext flipTape_fixedPt
  rw [hcomp, ← Measure.map_map measurable_fixedPt measurable_flipU, map_flipU_P]

private noncomputable def diffSum (x y : Tape) : ℝ≥0∞ :=
  ∑' m : ℕ, if x.toFun (m + 1) ≠ y.toFun (m + 1) then (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) else 0

private lemma harmonic_tsum_ennreal :
    ∑' m : ℕ, (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) = ⊤ := by
  by_contra hne
  have hconv : ∀ m : ℕ, ENNReal.ofReal ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
      (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
    intro m
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  have hreal : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    have hlt : ∑' m : ℕ, ENNReal.ofReal ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≠ ⊤ := by
      simp_rw [hconv]
      exact hne
    exact ENNReal.summable_toReal hlt |>.congr (fun m => by
      rw [ENNReal.toReal_ofReal (by positivity)])
  have hnat : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) := by
      simpa [one_div] using hreal
    exact (summable_nat_add_iff 1).1 hshift
  exact Real.not_summable_natCast_inv hnat

private lemma bool_if_add (a b : Bool) (c : ℝ≥0∞) :
    (if a ≠ b then c else 0) + (if a ≠ !b then c else 0) = c := by
  cases a <;> cases b <;> simp

private lemma diffSum_add_flip (x y : Tape) :
    diffSum x y + diffSum x (flipTape y) = ⊤ := by
  rw [diffSum, diffSum, ← ENNReal.tsum_add]
  have hterm : ∀ m : ℕ,
      (if x.toFun (m + 1) ≠ y.toFun (m + 1) then (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) else 0) +
      (if x.toFun (m + 1) ≠ (flipTape y).toFun (m + 1) then (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) else 0) =
        (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) :=
    fun m => bool_if_add (x.toFun (m + 1)) (y.toFun (m + 1)) ((1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞))
  simp_rw [hterm]
  exact harmonic_tsum_ennreal

private lemma tsum_split_nat (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, f (N + k) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup,
    ENNReal.tsum_eq_iSup_nat' (f := f) (N := fun M => N + M) (by
      simpa [add_comm] using tendsto_add_atTop_nat N)]
  congr 1
  ext M
  exact (Finset.sum_range_add f N M).symm

private lemma nu_hit_eq (D : Set ℕ) (n : ℕ) :
    nu {i : Bool × ℕ | n ≤ i.2 ∧ i.2 - n ∈ D} =
      ∑' m : ℕ, if m ∈ D then wNat (n + m) else 0 := by
  have hset : {i : Bool × ℕ | n ≤ i.2 ∧ i.2 - n ∈ D} =
      (Set.univ : Set Bool) ×ˢ {k : ℕ | n ≤ k ∧ k - n ∈ D} := by
    ext ⟨b, k⟩
    simp
  rw [hset, nu, Measure.prod_prod, measure_univ, one_mul]
  rw [muNat, Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  let g : ℕ → ℝ≥0∞ := fun k =>
    wNat k * ({k' : ℕ | n ≤ k' ∧ k' - n ∈ D}.indicator 1 k)
  change ∑' k : ℕ, g k = ∑' m : ℕ, if m ∈ D then wNat (n + m) else 0
  have hzero : ∀ k < n, g k = 0 := by
    intro k hk
    simp only [g, Set.indicator, mem_ofPred_eq]
    rw [if_neg (by omega), mul_zero]
  have hsplit : ∑' k : ℕ, g k = ∑' m : ℕ, g (n + m) := by
    rw [← tsum_split_nat g n]
    have hfin : ∑ k ∈ Finset.range n, g k = 0 :=
      Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_range.1 hk))
    rw [hfin, zero_add]
  rw [hsplit]
  congr 1
  ext m
  simp only [g, Set.indicator, mem_ofPred_eq, Pi.one_apply]
  have hge : n ≤ n + m := Nat.le_add_right n m
  have hsub : n + m - n = m := Nat.add_sub_cancel_left n m
  by_cases hm : m ∈ D
  · rw [if_pos ⟨hge, by rwa [hsub]⟩, if_pos hm, mul_one]
  · rw [if_neg (fun h => hm (by simpa [hsub] using h.2)), if_neg hm, mul_zero]

private lemma tsum_nu_hit_eq (D : Set ℕ) :
    ∑' n : ℕ, nu {i : Bool × ℕ | n ≤ i.2 ∧ i.2 - n ∈ D} =
      ∑' m : ℕ, if m ∈ D then (1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) else 0 := by
  simp_rw [nu_hit_eq]
  rw [ENNReal.tsum_comm]
  congr 1
  ext m
  by_cases hm : m ∈ D
  · simp only [if_pos hm, wNat]
    exact tsum_telescope_ennreal m
  · simp [hm]

private lemma not_ae_tendsto_of_diffSum_eq_top {x y : Tape} (hsum : diffSum x y = ⊤) :
    ¬ (∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => nu)),
      Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
        (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)) := by
  intro hae
  set P := Measure.infinitePi (fun _ : ℕ => nu)
  let D : Set ℕ := {m : ℕ | x.toFun (m + 1) ≠ y.toFun (m + 1)}
  let A : ℕ → Set (Bool × ℕ) := fun n => {i : Bool × ℕ | n ≤ i.2 ∧ i.2 - n ∈ D}
  let E : ℕ → Set (ℕ → Bool × ℕ) := fun n => {u | u n ∈ A n}
  have hsumA : ∑' n : ℕ, nu (A n) = ⊤ := by
    rw [tsum_nu_hit_eq D, ← hsum, diffSum]
    congr 1
    ext m
    by_cases hm : x.toFun (m + 1) ≠ y.toFun (m + 1)
    · have hmD : m ∈ D := hm
      rw [if_pos hmD, if_pos hm]
    · have hmD : m ∉ D := hm
      rw [if_neg hmD, if_neg hm]
  have hnull : ∀ N : ℕ, P (⋂ n ≥ N, (E n)ᶜ) = 0 := by
    intro N
    have htail : ∑' k : ℕ, nu (A (N + k)) = ⊤ := by
      have hdecomp := tsum_split_nat (fun n => nu (A n)) N
      rw [hsumA] at hdecomp
      have hfin : (∑ k ∈ Finset.range N, nu (A k)) ≠ ⊤ := by
        refine ne_of_lt (ENNReal.sum_lt_top.2 (fun k _ => ?_))
        exact lt_of_le_of_lt (measure_mono (subset_univ _)) (by rw [measure_univ]; exact ENNReal.one_lt_top)
      by_contra hne
      have hlt := ENNReal.add_ne_top.2 ⟨hfin, hne⟩
      exact hlt hdecomp
    have hp_le : ∀ n : ℕ, (nu (A n)).toReal ≤ 1 := by
      intro n
      have hle : nu (A n) ≤ 1 := by
        calc nu (A n) ≤ nu Set.univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    have hnot_summable : ¬ Summable (fun k : ℕ => (nu (A (N + k))).toReal) := by
      intro hs
      have hlt : ∑' k : ℕ, ENNReal.ofReal ((nu (A (N + k))).toReal) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs]
        exact ENNReal.ofReal_lt_top
      have heq : ∀ k : ℕ, ENNReal.ofReal ((nu (A (N + k))).toReal) = nu (A (N + k)) := by
        intro k
        exact ENNReal.ofReal_toReal (measure_ne_top nu _)
      simp_rw [heq] at hlt
      rw [htail] at hlt
      exact lt_irrefl ⊤ hlt
    have hbound : ∀ M : ℕ, P (⋂ n ≥ N, (E n)ᶜ) ≤
        ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.range M, (nu (A (N + k))).toReal)) := by
      intro M
      have hsub : (⋂ n ≥ N, (E n)ᶜ) ⊆
          Set.pi (↑(Finset.Ico N (N + M)) : Set ℕ) (fun n => (A n)ᶜ) := by
        intro u hu n hn
        have hn' : N ≤ n := (Finset.mem_Ico.1 hn).1
        have hmem := mem_iInter.1 (mem_iInter.1 hu n) hn'
        exact hmem
      have hmeas_pi : P (Set.pi (↑(Finset.Ico N (N + M)) : Set ℕ) (fun n => (A n)ᶜ)) =
          ∏ n ∈ Finset.Ico N (N + M), nu ((A n)ᶜ) :=
        Measure.infinitePi_pi (fun _ => nu) (fun _ _ => MeasurableSet.of_discrete)
      have hle1 : P (⋂ n ≥ N, (E n)ᶜ) ≤ ∏ n ∈ Finset.Ico N (N + M), nu ((A n)ᶜ) := by
        rw [← hmeas_pi]
        exact measure_mono hsub
      have hcompl : ∀ n : ℕ, nu ((A n)ᶜ) = ENNReal.ofReal (1 - (nu (A n)).toReal) := by
        intro n
        rw [measure_compl MeasurableSet.of_discrete (measure_ne_top nu _), measure_univ]
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (measure_ne_top nu _)]
      simp_rw [hcompl] at hle1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun n _ => sub_nonneg.2 (hp_le n))] at hle1
      refine le_trans hle1 (ENNReal.ofReal_le_ofReal ?_)
      have hprod_le : ∏ n ∈ Finset.Ico N (N + M), (1 - (nu (A n)).toReal) ≤
          ∏ n ∈ Finset.Ico N (N + M), Real.exp (-(nu (A n)).toReal) := by
        apply Finset.prod_le_prod (fun n _ => sub_nonneg.2 (hp_le n))
        intro n _
        linarith [Real.add_one_le_exp (-(nu (A n)).toReal)]
      rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
      have hsum_eq : ∑ n ∈ Finset.Ico N (N + M), (nu (A n)).toReal =
          ∑ k ∈ Finset.range M, (nu (A (N + k))).toReal := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp
      rwa [hsum_eq] at hprod_le
    have htend : Tendsto (fun M : ℕ =>
        ENNReal.ofReal (Real.exp (- ∑ k ∈ Finset.range M, (nu (A (N + k))).toReal)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (nu (A (N + k))).toReal)
          atTop atTop :=
        not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => ENNReal.toReal_nonneg) |>.1
          hnot_summable
      have hexp : Tendsto (fun M : ℕ => Real.exp (- ∑ k ∈ Finset.range M, (nu (A (N + k))).toReal))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hexp
    exact le_antisymm (ge_of_tendsto' htend hbound) bot_le
  have hunion : P (⋃ N : ℕ, ⋂ n ≥ N, (E n)ᶜ) = 0 :=
    measure_iUnion_null hnull
  have hsub_ae : {u | Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
      (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)} ⊆ ⋃ N : ℕ, ⋂ n ≥ N, (E n)ᶜ := by
    intro u hu
    have hev : ∀ᶠ n in atTop, dist (OMA.S_mo_160258.forward step u x n)
        (OMA.S_mo_160258.forward step u y n) < 1 :=
      hu.eventually (gt_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine mem_iUnion.2 ⟨N, mem_iInter.2 (fun n => mem_iInter.2 (fun hn => ?_))⟩
    intro hmem
    have hlt := hN (n + 1) (by omega)
    have hx := forward_head_of_ge u x hmem.1
    have hy := forward_head_of_ge u y hmem.1
    have hne : (OMA.S_mo_160258.forward step u x (n + 1)).toFun 0 ≠
        (OMA.S_mo_160258.forward step u y (n + 1)).toFun 0 := by
      rw [hx, hy]
      exact hmem.2
    have hdist : dist (OMA.S_mo_160258.forward step u x (n + 1))
        (OMA.S_mo_160258.forward step u y (n + 1)) = 1 :=
      distTape_eq_one_of_zero_ne hne
    linarith
  have hmeas_zero : P {u | Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
      (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)} = 0 :=
    measure_mono_null hsub_ae hunion
  have hcompl_zero : P {u | Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
      (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)}ᶜ = 0 :=
    ae_iff.1 hae
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P {u | Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
            (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)} +
          P {u | Tendsto (fun n => dist (OMA.S_mo_160258.forward step u x n)
            (OMA.S_mo_160258.forward step u y n)) atTop (𝓝 0)}ᶜ := by
        rw [← Set.union_compl_self]
        exact measure_union_le _ _
      _ = 0 := by rw [hmeas_zero, hcompl_zero, add_zero]
  exact absurd h1 (by simp)

private lemma main_proof : type_of% @OMA.S_mo_160258.main := by
  intro hall
  have h := hall Tape (Bool × ℕ) nu step continuous_step measurable_step_uncurry
    fixedPt measurable_fixedPt (ae_of_all _ step_fixedPt)
  set P := Measure.infinitePi (fun _ : ℕ => nu)
  set ρ := Measure.map fixedPt P
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_fixedPt.aemeasurable
  have hprod_ae : ∀ᵐ p ∂(ρ.prod ρ), ∀ᵐ u ∂P,
      Tendsto (fun n => dist (OMA.S_mo_160258.forward step u p.1 n)
        (OMA.S_mo_160258.forward step u p.2 n)) atTop (𝓝 0) :=
    Measure.ae_ae_of_ae_prod h
  have hdiff_ae : ∀ᵐ p ∂(ρ.prod ρ), diffSum p.1 p.2 ≠ ⊤ :=
    hprod_ae.mono (fun p hp htop => not_ae_tendsto_of_diffSum_eq_top htop hp)
  have hnull1 : (ρ.prod ρ) {p : Tape × Tape | diffSum p.1 p.2 = ⊤} = 0 := by
    simpa [ae_iff] using hdiff_ae
  have hmp : MeasurePreserving (Prod.map id flipTape) (ρ.prod ρ) (ρ.prod ρ) := by
    refine ⟨measurable_id.prodMap measurable_flipTape, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id measurable_flipTape, Measure.map_id,
      map_flipTape_rho]
  have hnull2 : (ρ.prod ρ) {p : Tape × Tape | diffSum p.1 (flipTape p.2) = ⊤} = 0 := by
    have hpre : {p : Tape × Tape | diffSum p.1 (flipTape p.2) = ⊤} =
        Prod.map id flipTape ⁻¹' {p : Tape × Tape | diffSum p.1 p.2 = ⊤} := by
      ext ⟨x, y⟩
      rfl
    rw [hpre]
    have hmeas_set : MeasurableSet {p : Tape × Tape | diffSum p.1 p.2 = ⊤} := by
      have hmeas_diff : Measurable (fun p : Tape × Tape => diffSum p.1 p.2) := by
        refine Measurable.tsum (fun m => ?_)
        have hm1 : Measurable (fun p : Tape × Tape => p.1.toFun (m + 1)) :=
          (continuous_apply (m + 1)).measurable.comp
            (tapeHomeomorph.continuous.measurable.comp measurable_fst)
        have hm2 : Measurable (fun p : Tape × Tape => p.2.toFun (m + 1)) :=
          (continuous_apply (m + 1)).measurable.comp
            (tapeHomeomorph.continuous.measurable.comp measurable_snd)
        have hneq : MeasurableSet {p : Tape × Tape | p.1.toFun (m + 1) ≠ p.2.toFun (m + 1)} := by
          have heq : {p : Tape × Tape | p.1.toFun (m + 1) = p.2.toFun (m + 1)} =
              (fun p : Tape × Tape => (p.1.toFun (m + 1), p.2.toFun (m + 1))) ⁻¹'
                {q : Bool × Bool | q.1 = q.2} := rfl
          have hmeas_eq : MeasurableSet {p : Tape × Tape | p.1.toFun (m + 1) = p.2.toFun (m + 1)} := by
            rw [heq]
            exact (hm1.prodMk hm2) MeasurableSet.of_discrete
          exact hmeas_eq.compl
        exact measurable_const.ite hneq measurable_const
      exact hmeas_diff (MeasurableSet.singleton ⊤)
    rw [hmp.measure_preimage hmeas_set.nullMeasurableSet, hnull1]
  have huniv : Set.univ ⊆ {p : Tape × Tape | diffSum p.1 p.2 = ⊤} ∪
      {p : Tape × Tape | diffSum p.1 (flipTape p.2) = ⊤} := by
    intro ⟨x, y⟩ _
    by_cases hx : diffSum x y = ⊤
    · exact Or.inl hx
    · right
      by_contra hy
      have hne := ENNReal.add_ne_top.2 ⟨hx, hy⟩
      exact hne (diffSum_add_flip x y)
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = (ρ.prod ρ) Set.univ := measure_univ.symm
      _ ≤ (ρ.prod ρ) ({p : Tape × Tape | diffSum p.1 p.2 = ⊤} ∪
            {p : Tape × Tape | diffSum p.1 (flipTape p.2) = ⊤}) := measure_mono huniv
      _ ≤ (ρ.prod ρ) {p : Tape × Tape | diffSum p.1 p.2 = ⊤} +
            (ρ.prod ρ) {p : Tape × Tape | diffSum p.1 (flipTape p.2) = ⊤} :=
        measure_union_le _ _
      _ = 0 := by rw [hnull1, hnull2, add_zero]
  exact absurd h1 (by simp)

end OMA.S_mo_160258.Proof

theorem OMA.solution : type_of% @OMA.S_mo_160258.main :=
  OMA.S_mo_160258.Proof.main_proof
