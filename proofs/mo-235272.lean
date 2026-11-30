import OMAStatements.S_mo_235272
import Mathlib.Tactic

/-! Proof of the sequential addition criterion for MathOverflow 235272. -/
namespace OMA.S_mo_235272
open Set Filter Topology
open scoped NNReal
/-- A tent function on the nonnegative reals which is one at `x` and
vanishes eventually at every other point. -/
theorem bump (x : ℝ≥0) : ∃ p : ℕ → ℝ≥0 → ℝ,
    (∀ n, Continuous (p n)) ∧ (∀ n, p n x = 1) ∧
      ∀ y, y ≠ x → Filter.Tendsto (fun n => p n y) Filter.atTop (𝓝 0) := by
  let p : ℕ → ℝ≥0 → ℝ := fun n y => max 0 (1 - (n : ℝ) * dist y x)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro n
    dsimp [p]
    fun_prop
  · intro n
    simp [p]
  · intro y hy
    have hdist : 0 < dist y x := dist_pos.mpr hy
    have he : ∀ᶠ n : ℕ in Filter.atTop, (1 - (n : ℝ) * dist y x) ≤ 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist y x)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hn' : 1 / dist y x < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      linarith only [(div_lt_iff₀ hdist).mp hn']
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [he] with n hn
    exact (max_eq_left hn).symm

-- Splice after the statement import, inside namespace OMA.S_mo_235272.
open Set Filter Topology

theorem badPath : ∃ f : Path, InJ f ∧ ¬ ContinuousAt f (1 : NNReal) := by
  let f : Path := fun t => if t < 1 then 0 else 1
  have leftZero (t : NNReal) (ht : t ≤ 1) : Tendsto f (𝓝[<] t) (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < t)
    simp [f, lt_of_lt_of_le hy ht]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro t
    change Tendsto f (𝓝[≥] t) (𝓝 (f t))
    apply tendsto_nhds_of_eventually_eq
    by_cases ht : t < 1
    · have he : Iio (1 : NNReal) ∈ 𝓝[≥] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
      filter_upwards [he] with y (hy : y < 1)
      simp [f, ht, hy]
    · filter_upwards [self_mem_nhdsWithin] with y (hy : t ≤ y)
      simp [f, ht, not_lt.mpr ((le_of_not_gt ht).trans hy)]
  · intro t _
    by_cases ht : t ≤ 1
    · exact ⟨0, leftZero t ht⟩
    · refine ⟨1, tendsto_nhds_of_eventually_eq ?_⟩
      have he : Ioi (1 : NNReal) ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))
      filter_upwards [he] with y (hy : 1 < y)
      simp [f, not_lt.mpr hy.le]
  · intro hc
    haveI : NeBot (𝓝[<] (1 : NNReal)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hright : Tendsto f (𝓝[<] (1 : NNReal)) (𝓝 (f 1)) := hc.continuousWithinAt
    have he := tendsto_nhds_unique (leftZero 1 le_rfl) hright
    simpa [f] using he

private theorem injCont {f p : Path} (hf : InJ f) (hp : Continuous p) : InJ (f+p) := by
  constructor
  · intro t
    exact (hf.1 t).add hp.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨l,hl⟩ := hf.2 t ht
    exact ⟨l+p t, hl.add (hp.continuousAt.continuousWithinAt : ContinuousWithinAt p (Iio t) t)⟩

private theorem compatible {f g : Path} (hf : InJ f) (hg : InJ g) :
    AdditionPreservesAt f g ↔ ∀ t, ContinuousAt (f+g) t → ContinuousAt f t ∧ ContinuousAt g t := by
  constructor
  · intro h t hsum
    suffices hfirst : ContinuousAt f t by
      exact ⟨hfirst, by simpa using hsum.sub hfirst⟩
    by_contra hdisc
    obtain ⟨p,hp,hx,hy⟩ := bump t
    have hu : Converges (fun n => f + p n) f := by
      intro y hcy
      have hyt : y ≠ t := fun e => hdisc (e ▸ hcy)
      simpa only [add_zero, Pi.add_apply] using (tendsto_const_nhds (x:=f y) (f:=(atTop : Filter ℕ))).add (hy y hyt)
    have hv : Converges (fun _ => g) g := fun _ _ => tendsto_const_nhds
    have hs := h _ _ (fun n => injCont hf (hp n)) (fun _ => hg) hu hv t hsum
    change Tendsto (fun n => (f t + p n t) + g t) atTop (𝓝 (f t + g t)) at hs
    simp only [hx] at hs
    have hbad := tendsto_nhds_unique (tendsto_const_nhds (x:=(f t + 1) + g t) (f:=(atTop : Filter ℕ))) hs
    linarith
  · intro h u v _ _ hu hv t ht
    exact (hu t (h t ht).1).add (hv t (h t ht).2)

end OMA.S_mo_235272

open OMA.S_mo_235272 in
open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  refine ⟨?_, fun _ _ hf hg => compatible hf hg⟩
  intro h
  obtain ⟨f,hf,hbad⟩ := badPath
  have hn : InJ (-f) := by
    constructor
    · intro t; exact (hf.1 t).neg
    · intro t ht; obtain ⟨l,hl⟩ := hf.2 t ht; exact ⟨-l, hl.neg⟩
  have hsum : ContinuousAt (f + -f) 1 := by
    rw [add_neg_cancel]
    exact continuousAt_const
  exact hbad (((compatible hf hn).mp (h f (-f) hf hn) 1 hsum).1)
