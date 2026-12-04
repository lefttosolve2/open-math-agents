import OMAStatements.S_arxiv_2607_08401

section
open OMA.S_arxiv_2607_08401 MeasureTheory
lemma weakDerivatives_zero (k : ℕ) :
    WeakDerivatives k (fun _ : ℝ => 0) (fun _ : Fin (k + 1) => fun _ : ℝ => 0) := by
  unfold WeakDerivatives
  refine ⟨rfl, ?_, ?_⟩
  · intro j
    exact MemLp.zero
  · intro j ψ hψ hc
    simp
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
lemma sobolevNorm_zero {k : ℕ} :
    sobolevNorm (fun _ : Fin (k + 1) => fun _ : ℝ => 0) = 0 := by
  simp [sobolevNorm]
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
lemma oma_zero_limit (l : Filter ℝ) : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) l (𝓝 0) := tendsto_const_nhds
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

section
open OMA.S_arxiv_2607_08401 MeasureTheory
open OMA.S_arxiv_2607_08401 MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2607_08401
end

lemma oma_profile_global_bound {w : ℝ → ℝ} {ℓ : ℝ} (hl : 0 < ℓ) (hw : Continuous w) (hp : Function.Periodic w ℓ) : ∃ C, ∀ x, ‖w x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [← hp.sub_int_mul_eq (x := x) ⌊x/ℓ⌋]
  apply hC
  have he : x - (⌊x/ℓ⌋ : ℝ) * ℓ = Int.fract (x/ℓ) * ℓ := by rw [Int.fract, sub_mul, div_mul_cancel₀ x hl.ne']
  rw [he]
  exact ⟨mul_nonneg (Int.fract_nonneg _) hl.le, by simpa using mul_le_mul_of_nonneg_right (Int.fract_lt_one (x/ℓ)).le hl.le⟩

open Set Filter Topology in
lemma oma_test_vanish {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (hc : HasCompactSupport ψ) : ψ = fun _ => 0 := by
  obtain ⟨b,hb⟩ := hc.isCompact.bddAbove
  have h : ψ =ᶠ[𝓝 (b+1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show b < b+1 by linarith)] with x hx
    by_contra hn
    exact (not_le_of_gt hx) (hb (subset_closure (show x ∈ Function.support ψ from hn)))
  exact funext fun x => (hψ.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ _) h) (mem_univ x)

open MeasureTheory OMA.S_arxiv_2607_08401 in
lemma oma_make_weak {k : ℕ} {d : Fin (k+1) → ℝ → ℝ} (hd : ∀ i, MemLp (d i) 2 volume) : WeakDerivatives k (d 0) d := by
  refine ⟨rfl,hd,?_⟩
  intro i ψ hψ hc
  rw [oma_test_vanish hψ hc]
  simp

open OMA.S_arxiv_2607_08401 MeasureTheory Filter

open scoped Topology

lemma oma_memLp_corrector {w v : ℝ → ℝ} {ℓ : ℝ} (hl : 0 < ℓ) (hw : ContDiff ℝ ⊤ w) (hp : Function.Periodic w ℓ) (hv : MemLp v 2 volume) : MemLp (fun x => -(v x * deriv w x)) 2 volume := by
  have hper : Function.Periodic (deriv w) ℓ := by
    intro x
    have he : (fun y => w (y + ℓ)) = w := funext hp
    have hh := (((hw.differentiable (by simp)).differentiableAt (x := x+ℓ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const ℓ))
    change HasDerivAt (fun y => w (y + ℓ)) _ x at hh
    rw [he] at hh
    simpa using hh.deriv.symm
  have hd := hw.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := oma_profile_global_bound hl hd hper
  apply MemLp.neg
  apply (hv.mul_const C).mono ((hv.aestronglyMeasurable).mul hd.aestronglyMeasurable)
  filter_upwards with x
  simp only [norm_mul]
  simp only [Pi.mul_apply, norm_mul]
  calc
    ‖v x‖ * ‖deriv w x‖ ≤ ‖v x‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    _ ≤ ‖v x‖ * ‖C‖ := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)

noncomputable def oma_static_jet (v w : ℝ → ℝ) : Fin 4 → ℝ → ℝ := ![v,0,0,fun x => -(v x * deriv w x)]

lemma oma_static_sol {w v : ℝ → ℝ} (c : ℝ) (hv : MemLp v 2 volume) (hd : MemLp (fun x => -(v x * deriv w x)) 2 volume) : MovingSolution c w (fun _ => oma_static_jet v w) := by
  refine ⟨fun _ _ => oma_make_weak ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [oma_static_jet, hv, hd, MemLp.zero]
  · intro j t ht
    simpa using (oma_zero_limit (𝓝[Set.Ici (0:ℝ)] t))
  · intro t ht
    simp [oma_static_jet, oma_zero_limit]

open OMA.S_arxiv_2607_08401 MeasureTheory Filter

open scoped Topology

lemma oma_translated_jet {k : ℕ} (d : Fin (k+1) → ℝ → ℝ) (hd : ∀ j, MemLp (d j) 2 volume) (b : ℝ) :
  WeakDerivatives k (fun x => d 0 (x - b)) (fun j x => d j (x-b)) ∧
  sobolevNorm (fun j x => d j (x-b)) = sobolevNorm d := by
  constructor
  · refine oma_make_weak (d := fun j x => d j (x-b)) ?_
    intro j
    simpa [Function.comp_def, sub_eq_add_neg] using (hd j).comp_measurePreserving (measurePreserving_add_right volume (-b))
  · unfold sobolevNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simpa [sub_eq_add_neg] using (integral_add_right_eq_self (fun x => d j x ^ 2) (-b))

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08401.main := by
  intro w c ℓ a hl hw hp hn he k
  refine ⟨1,1,one_pos,one_pos,?_⟩
  intro v d hv E hE
  have hvL : MemLp v 2 volume := hv.1 ▸ hv.2.1 0
  refine ⟨fun _ => oma_static_jet v w, fun _ => 0, Filter.EventuallyEq.rfl, oma_static_sol c hvL (oma_memLp_corrector hl hw hp hvL), contDiffOn_const, ?_⟩
  intro t ht
  obtain ⟨hz,hN⟩ := oma_translated_jet (fun j : Fin 3 => d j.castSucc) (fun j => hv.2.1 _) (c*t)
  refine ⟨fun j x => d j.castSucc (x-c*t), fun _ _ => 0, fun _ _ => 0, ?_, ?_⟩
  · simpa [oma_static_jet, hv.1] using hz
  · simp [weakDerivatives_zero, sobolevNorm_zero, hN, MemLp.zero, E]
