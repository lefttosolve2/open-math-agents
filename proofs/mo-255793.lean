import OMAStatements.S_mo_255793
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Set Metric OMA.S_mo_255793

section
variable {X : Type} [MetricSpace X] {S : Set X} {r : ℝ}

private theorem toDiameter (h : gamma S r) : alpha S (2*r) := by
  obtain ⟨C, fin, cov⟩ := h
  refine ⟨(fun c => closedBall c r) '' C, fin.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨c,hc,h⟩ := cov x hx
    exact mem_sUnion.mpr ⟨closedBall c r, ⟨c,hc,rfl⟩, mem_closedBall.mpr h⟩
  · rintro _ ⟨c,_,rfl⟩ x hx y hy
    rw [two_mul]
    exact (dist_triangle_right x y c).trans (add_le_add
      (mem_closedBall.mp hx) (mem_closedBall.mp hy))

private theorem toSequence (h : alpha S r) : beta S r := by
  obtain ⟨D,fin,cov,diam⟩ := h
  intro f hf
  have H (i : ℕ) : ∃ a : D, f i ∈ (a : Set X) := by
    obtain ⟨A,hA,h⟩ := mem_sUnion.mp (cov (hf i))
    exact ⟨⟨A,hA⟩,h⟩
  choose a ha using H
  let _ : Finite D := fin.to_subtype
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite a
  exact ⟨i,j,hij,diam _ (a j).property _ (e ▸ ha i) _ (ha j)⟩

private theorem toNet (h : beta S r) : gamma S r := by
  by_contra hn
  have step (s : Finset X) (_ : ∀ x ∈ s, x ∈ S) :
      ∃ y, y ∈ S ∧ ∀ x ∈ s, r < dist x y := by
    by_contra! H
    apply hn
    refine ⟨s,s.finite_toSet,fun y hy => ?_⟩
    obtain ⟨x,hx,he⟩ := H y hy
    exact ⟨x,hx,(dist_comm y x).le.trans he⟩
  obtain ⟨f,hf,sep⟩ := exists_seq_of_forall_finset_exists
    (fun x => x ∈ S) (fun x y => r < dist x y) step
  obtain ⟨i,j,ne,le⟩ := h f hf
  rcases ne.lt_or_gt with lt|lt
  · exact (sep i j lt).not_ge le
  · rw [dist_comm] at le
    exact (sep j i lt).not_ge le

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
private theorem unitCover {r : ℝ} (hr : 1 ≤ r) : gamma (closedBall (0 : E) 1) r :=
  ⟨{0}, finite_singleton _, fun _ hx =>
    ⟨0, mem_singleton _, (mem_closedBall.mp hx).trans hr⟩⟩

private theorem scaleNet {T : E →L[ℝ] F} {k : ℝ} (h : UnitTest T k) :
    Rate gamma gamma T k := by
  intro S r hr hS t ht
  obtain ⟨C,hC,cov⟩ := hS
  obtain ⟨D,hD,unit⟩ := h (t / r) ((lt_div_iff₀ hr).mpr ht)
  let center := fun p : E × F => T p.1 + r • p.2
  refine ⟨center '' (C ×ˢ D), (hC.prod hD).image _, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,hc,near⟩ := cov x hx
  let z := r⁻¹ • (x-c)
  have hz : z ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    change ‖r⁻¹ • (x-c)‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
    exact dist_eq_norm x c ▸ near
  obtain ⟨d,hd,hdist⟩ := unit (T z) ⟨z,hz,rfl⟩
  refine ⟨center (c,d), ⟨(c,d),⟨hc,hd⟩,rfl⟩, ?_⟩
  have decomp : T c + r • T z = T x := by
    rw [← map_smul, ← map_add]
    simp [z,smul_inv_smul₀ hr.ne']
  change dist (T x) (T c + r • d) ≤ t
  rw [← decomp,dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.le,mul_comm]
  exact (le_div_iff₀ hr).mp hdist

theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  intro E F _ _ _ _ T k _
  have small : alpha (closedBall (0 : E) 1) 2 := by
    simpa using toDiameter (unitCover (E := E) le_rfl)
  refine ⟨?_,⟨?_,scaleNet⟩,?_,?_⟩
  · intro R
    let r := max R 1 + 1
    have hr : 1 ≤ r := by unfold r; linarith [le_max_right R (1 : ℝ)]
    exact ⟨2*r,by unfold r; linarith [le_max_left R (1 : ℝ), le_max_right R (1 : ℝ)],
      toDiameter (unitCover hr),unitCover (by linarith)⟩
  · intro h t ht
    exact h _ 1 zero_lt_one (unitCover le_rfl) t (by simpa using ht)
  · intro h
    have key (S : Set E) (r : ℝ) (hr : 0 < r) (hs : beta S r) (t : ℝ)
        (ht : 2*k*r < t) : alpha (T '' S) t := by
      have g := scaleNet h S r hr (toNet hs) (t/2) (by linarith)
      simpa only [show 2 * (t/2) = t by linarith] using toDiameter g
    exact ⟨fun S r hr hs => key S r hr (toSequence hs),
      fun S r hr hs t ht => toSequence (key S r hr hs t ht)⟩
  · intro h t ht
    have hk : k*2 < t := by linarith
    rcases h with ha|hb
    · exact toNet (toSequence (ha _ 2 zero_lt_two small t hk))
    · exact toNet (hb _ 2 zero_lt_two (toSequence small) t hk)
