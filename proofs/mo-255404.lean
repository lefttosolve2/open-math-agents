import OMAStatements.S_mo_255404
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace OMA.S_mo_255404

open Filter MeasureTheory Set
open scoped Topology

private theorem weight_limit (t : ℝ) (ht : |t| < 1)
    (a : ℤ) (n : ℕ) (s : Configuration) (u v : Bool) :
    Tendsto (fun r => blockWeight t a n s r u v) atTop (𝓝 (blockProduct t a n s / 2)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht
  have h1 : Tendsto (fun r : ℕ => t ^ (r + 1)) atTop (𝓝 0) :=
    hpow.comp (tendsto_atTop_mono (fun r => Nat.le_add_right r 1) tendsto_id)
  have h2 : Tendsto (fun r : ℕ => t ^ (2 * r + n + 2)) atTop (𝓝 0) :=
    hpow.comp (tendsto_atTop_mono (fun r => by change r ≤ 2 * r + n + 2; omega) tendsto_id)
  have hT (f : ℕ → ℕ) (hf : Tendsto (fun r => t ^ f r) atTop (𝓝 0)) (x y : Bool) :
      Tendsto (fun r => transfer t (f r) x y) atTop (𝓝 (1 / 2)) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hc.add (hf.const_mul (sign x * sign y))).div_const (2 : ℝ)
    simpa [transfer] using h
  have hnum := ((hT _ h1 u (s a)).mul_const (blockProduct t a n s)).mul
    (hT _ h1 (s (a + n)) v)
  have h := hnum.div (hT _ h2 u v) (by norm_num)
  have hv : (1 / 2 : ℝ) * blockProduct t a n s * (1 / 2) / (1 / 2) =
      blockProduct t a n s / 2 := by ring
  rw [hv] at h
  exact h

private theorem block_value (t : ℝ) (ht : |t| < 1)
    (μ : Measure Configuration) (hμ : BoundaryBounds t μ)
    (a : ℤ) (n : ℕ) (s : Configuration) :
    μ.real (block a n s) = blockProduct t a n s / 2 := by
  let c := blockProduct t a n s / 2
  change μ.real (block a n s) = c
  apply eq_of_abs_sub_le_all
  intro ε hε
  have he : ∀ᶠ r : ℕ in atTop, ∀ u v,
      |blockWeight t a n s r u v - c| < ε := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (weight_limit t ht a n s u v) ε hε
  obtain ⟨r, hr⟩ := he.exists
  have h := hμ a n s r (c - ε) (c + ε)
    (fun u v => by linarith [(abs_lt.mp (hr u v)).1])
    (fun u v => by linarith [(abs_lt.mp (hr u v)).2])
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem block_ext (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ a n s, μ.real (block a n s) = ν.real (block a n s)) : μ = ν := by
  classical
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℤ => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun E hE => ?_)
    (by simp)
  obtain ⟨J, S, _, rfl⟩ := (mem_measurableCylinders E).mp hE
  let n := ∑ j ∈ J, j.natAbs
  let I := sites (-(n : ℤ)) (2 * n)
  have hJI : J ⊆ I := by
    intro j hj
    have h : j.natAbs ≤ n := Finset.single_le_sum (fun (i : ℤ) _ => Nat.zero_le i.natAbs) hj
    have h' : (j.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
    change j ∈ Finset.Icc (-(n : ℤ)) (-(n : ℤ) + ((2 * n : ℕ) : ℤ))
    rw [Finset.mem_Icc]
    omega
  let extend (w : ∀ _ : I, Bool) (j : ℤ) : Bool := if h : j ∈ I then w ⟨j, h⟩ else false
  let allowed := {w : ∀ _ : I, Bool // (fun j : J => w ⟨j, hJI j.property⟩) ∈ S}
  let C (w : allowed) : Set Configuration :=
    cylinder (α := fun _ : ℤ => Bool) I ({w.val} : Set (∀ _ : I, Bool))
  have hcover : cylinder J S = ⋃ w, C w := by
    ext x
    simp only [mem_cylinder, mem_iUnion, C, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨⟨I.restrict x, hx⟩, rfl⟩
    · rintro ⟨w, hw⟩
      have ha := w.property
      rw [← hw] at ha
      exact ha
  have hmeas (w : allowed) : MeasurableSet (C w) :=
    MeasurableSet.of_mem_measurableCylinders
      (cylinder_mem_measurableCylinders I _ (measurableSet_singleton _))
  have hdis : Pairwise (fun u v => Disjoint (C u) (C v)) := by
    intro u v huv
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    apply huv
    apply Subtype.ext
    change I.restrict x ∈ ({u.val} : Set _) at hx
    change I.restrict x ∈ ({v.val} : Set _) at hy
    exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
  rw [hcover, measure_iUnion hdis hmeas, measure_iUnion hdis hmeas]
  congr 1
  funext w
  have hw : block (-(n : ℤ)) (2 * n) (extend w.val) = C w := by
    change cylinder (α := fun _ : ℤ => Bool) I {I.restrict (extend w.val)} =
      cylinder (α := fun _ : ℤ => Bool) I {w.val}
    have hh : I.restrict (extend w.val) = w.val := by
      funext i
      simp [extend, Finset.restrict_def, i.property]
    rw [hh]
  have hh := heq (-(n : ℤ)) (2 * n) (extend w.val)
  rw [hw, measureReal_def, measureReal_def] at hh
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _) |>.mp hh

end OMA.S_mo_255404

open OMA.S_mo_255404

theorem OMA.solution : type_of% @OMA.S_mo_255404.main := by
  constructor
  · intro t m n u v
    cases u <;> cases v <;> simp [transfer, sign, pow_add] <;> ring
  · intro t ht
    refine ⟨block_value t ht, ?_⟩
    intro μ ν _ _ hμ hν
    exact block_ext μ ν (fun a n s =>
      (block_value t ht μ hμ a n s).trans (block_value t ht ν hν a n s).symm)
