import OMAStatements.S_mo_217515
import Mathlib

open MeasureTheory Filter Topology NNReal

namespace OMA.MO217515
open OMA.S_mo_217515 MeasureTheory Filter Topology NNReal

/-- the floor process -/
noncomputable def F : ℝ≥0 → Unit → ℝ := fun t _ => (⌊(t : ℝ)⌋ : ℝ)

lemma F_mono : Monotone (fun s : ℝ≥0 => (⌊(s : ℝ)⌋ : ℝ)) := by
  intro a b hab
  show (⌊(a : ℝ)⌋ : ℝ) ≤ ⌊(b : ℝ)⌋
  exact_mod_cast Int.floor_mono (NNReal.coe_le_coe.2 hab)

lemma F_cadlag : IsCadlag F := by
  intro ω t
  refine ⟨?_, fun _ => ⟨_, F_mono.tendsto_nhdsLT t⟩⟩
  have h1 : ∀ᶠ s in 𝓝 t, ((s : ℝ≥0) : ℝ) < ⌊(t : ℝ)⌋ + 1 :=
    (NNReal.continuous_coe.tendsto t).eventually (eventually_lt_nhds (Int.lt_floor_add_one _))
  have h2 : ∀ᶠ s in 𝓝[Set.Ici t] t, F s ω = F t ω := by
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hst
    simp only [F]
    have hts : (t : ℝ) ≤ s := NNReal.coe_le_coe.2 hst
    rw [Int.floor_eq_iff.2 ⟨(Int.floor_le _).trans hts, hs⟩]
  exact tendsto_const_nhds.congr' (h2.mono fun s hs => hs.symm)

lemma zero_cadlag : IsCadlag (0 : ℝ≥0 → Unit → ℝ) := by
  intro ω t
  exact ⟨continuousWithinAt_const, fun _ => ⟨0, tendsto_const_nhds⟩⟩

def ℱ0 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ => inferInstance, monotone_const, fun _ => le_rfl⟩

lemma F_semi : IsSemimartingale ℱ0 (Measure.dirac ()) F := by
  refine ⟨stronglyMeasurable_const, 0, F, ⟨zero_cadlag, fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0),
    fun n => isStoppingTime_const ℱ0 (n : ℝ≥0), ?_, ?_, ?_⟩, fun _ => rfl,
    fun i => measurable_const, F_cadlag, ?_, ?_, ?_⟩
  · intro ω a b hab
    exact WithTop.coe_le_coe.2 (Nat.cast_le.2 hab)
  · refine Eventually.of_forall fun ω t => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have : t ≤ (n : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact hN.trans (by exact_mod_cast hn)
    exact_mod_cast this
  · intro n
    have : stoppedProcess (0 : ℝ≥0 → Unit → ℝ) (fun _ => ((n : ℝ≥0) : WithTop ℝ≥0)) = 0 := by
      funext i ω; simp [stoppedProcess]
    rw [this]; exact martingale_zero _ _ _
  · intro ω; simp [F]
  · intro ω t
    apply MonotoneOn.boundedVariationOn (C := (t : ℝ)) (F_mono.monotoneOn _)
    intro x hx
    have h0 : (0 : ℝ) ≤ x := x.2
    have hxt : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx.2
    rw [abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.2 h0)]
    exact (Int.floor_le _).trans hxt
  · intro t ω; simp [F]

lemma floor_step (a b : ℝ) (hab : a ≤ b) (hb : b - a < 1) :
    ((⌊b⌋ : ℝ) - ⌊a⌋) ^ 2 = (⌊b⌋ : ℝ) - ⌊a⌋ := by
  have h1 : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  have h2 : (⌊b⌋ : ℝ) < ⌊a⌋ + 2 := by
    have := Int.floor_le b; have := Int.lt_floor_add_one a; linarith
  have h2' : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h2
  rcases (by omega : ⌊b⌋ = ⌊a⌋ ∨ ⌊b⌋ = ⌊a⌋ + 1) with h | h
  · rw [h]; ring
  · rw [h]; push_cast; ring

lemma qvSum_F (p : ℕ → ℝ≥0) (hp : Monotone p) :
    ∀ N : ℕ, (∀ i < N, p (i + 1) - p i < 1) →
      qvSum F p N () = (⌊(p N : ℝ)⌋ : ℝ) - ⌊(p 0 : ℝ)⌋ := by
  intro N
  induction N with
  | zero => intro _; simp [qvSum]
  | succ N ih =>
    intro hmesh
    have hle : p N ≤ p (N + 1) := hp (Nat.le_succ N)
    have hstep : ((p (N + 1) : ℝ)) - p N < 1 := by
      have := hmesh N (Nat.lt_succ_self N)
      rw [← NNReal.coe_sub hle]; exact_mod_cast this
    have ih' := ih (fun i hi => hmesh i (by omega))
    simp only [qvSum] at ih' ⊢
    rw [Finset.sum_range_succ, ih']
    simp only [F]
    rw [floor_step _ _ (NNReal.coe_le_coe.2 hle) hstep]
    ring

lemma F_qv : IsQuadVar (Measure.dirac ()) F F := by
  intro t δ hδ η hη
  refine ⟨1, one_pos, fun N p hp0 hpN hp hmesh => ?_⟩
  have hq := qvSum_F p hp N hmesh
  have hset : {ω : Unit | δ < |qvSum F p N ω - F t ω|} = ∅ := by
    ext ω
    cases ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [hq, hp0, hpN]
    simp [F]; linarith
  rw [hset, measure_empty]
  exact ENNReal.ofReal_pos.2 hη

lemma F_not_tendsto : ¬ Tendsto (fun t => F t () / F t ()) atTop (𝓝 0) := by
  intro h
  have h1 : ∀ᶠ t in atTop, F t () / F t () = 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hf : (1 : ℤ) ≤ ⌊(t : ℝ)⌋ := Int.le_floor.2 (by simpa using this)
    have hf' : (F t ()) ≠ 0 := by
      simp only [F]; have : (1 : ℝ) ≤ ⌊(t : ℝ)⌋ := by exact_mod_cast hf
      linarith
    exact div_self hf'
  have h2 : Tendsto (fun t => F t () / F t ()) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (h1.mono fun t ht => ht.symm)
  exact one_ne_zero (tendsto_nhds_unique h2 h)

end OMA.MO217515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217515.main) := by
  intro h
  have := h Unit (Measure.dirac ()) OMA.MO217515.ℱ0 OMA.MO217515.F OMA.MO217515.F
    OMA.MO217515.F_semi OMA.MO217515.F_qv
  obtain ⟨ω, hω⟩ := this.exists
  cases ω
  exact OMA.MO217515.F_not_tendsto hω
