import OMAStatements.S_mo_334378
import Mathlib

namespace OMA.P334378

open OMA.S_mo_334378 Set Topology
open scoped InnerProductSpace

lemma orth_smul {n} (c : ℝ) {x : Cols n} (h : orth x) : orth (c • x) := by
  intro i j hij
  simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [h hij]; simp

lemma radius_smul {n} (c : ℝ) (x : Cols n) : radius (c • x) = |c| * radius x := by
  simp [radius, norm_smul, Finset.mul_sum]

lemma radius_nonneg {n} (x : Cols n) : 0 ≤ radius x :=
  Finset.sum_nonneg fun i _ => norm_nonneg _

lemma radius_pos {n} (x : Cols n) (hx : x ≠ 0) : 0 < radius x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  exact lt_of_lt_of_le (norm_pos_iff.2 hi)
    (Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i))

lemma continuous_radius {n} : Continuous (radius : Cols n → ℝ) := by
  unfold radius; fun_prop

lemma part1 (n : ℕ) :
    ∃ h : X n ≃ₜ (Link n × Ioi (0:ℝ)), ∀ x, (h x).2.val = radius x.val := by
  have hpos : ∀ x : X n, 0 < radius x.1 := fun x => radius_pos _ x.2.2
  let f : X n → Link n × Ioi (0:ℝ) := fun x =>
    (⟨(radius x.1)⁻¹ • x.1, orth_smul _ x.2.1, by
      rw [radius_smul, abs_of_pos (inv_pos.2 (hpos x))]
      exact inv_mul_cancel₀ (hpos x).ne'⟩, ⟨radius x.1, hpos x⟩)
  let g : Link n × Ioi (0:ℝ) → X n := fun p =>
    ⟨p.2.1 • p.1.1, orth_smul _ p.1.2.1, by
      intro h
      have := congrArg radius h
      rw [radius_smul, p.1.2.2, abs_of_pos p.2.2] at this
      simp [radius] at this
      exact absurd this p.2.2.ne'⟩
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩, fun x => rfl⟩
  · intro x
    apply Subtype.ext
    simp only [f, g]
    rw [smul_smul, mul_inv_cancel₀ (hpos x).ne', one_smul]
  · rintro ⟨l, t⟩
    have : radius (t.1 • l.1) = t.1 := by
      rw [radius_smul, l.2.2, abs_of_pos t.2]; ring
    apply Prod.ext
    · apply Subtype.ext
      simp only [f, g]
      rw [this, smul_smul, inv_mul_cancel₀ t.2.ne', one_smul]
    · apply Subtype.ext
      simp only [f, g]
      exact this
  · have hr : Continuous (fun x : X n => radius x.1) := continuous_radius.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (hr.inv₀ fun x => (hpos x).ne').smul continuous_subtype_val
    · exact Continuous.subtype_mk hr _
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

lemma compact_frame (n : ℕ) : CompactSpace (Frame n) := by
  have hc : IsClosed {u : Fin n → Metric.sphere (0 : E n) 1 | orth fun i => (u i : E n)} := by
    simp only [orth, Pairwise, Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    exact Continuous.inner (continuous_subtype_val.comp (continuous_apply i))
      (continuous_subtype_val.comp (continuous_apply j))
  exact isCompact_iff_compactSpace.mp hc.isCompact

lemma compact_delta (n : ℕ) : CompactSpace (Delta n) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin n))

lemma weighted_mem {n} (z : Frame n × Delta n) : orth (weighted z) ∧ radius (weighted z) = 1 := by
  obtain ⟨⟨u, hu⟩, ⟨w, hw0, hw1⟩⟩ := z
  constructor
  · intro i j hij
    simp only [weighted, real_inner_smul_left, real_inner_smul_right]
    rw [hu hij]; simp
  · simp only [weighted, radius, norm_smul]
    have : ∀ i, ‖(u i : E n)‖ = 1 := fun i => by simpa using (u i).2
    simp only [this, mul_one, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    exact hw1

lemma part2 (n : ℕ) :
    ∃ q : Frame n × Delta n → Link n, IsQuotientMap q ∧
      (∀ z, (q z).val = weighted z) ∧
      (∀ a b, q a = q b ↔ a.2 = b.2 ∧
        ∀ i, a.2.val i ≠ 0 → a.1.val i = b.1.val i) := by
  haveI := compact_frame n
  haveI := compact_delta n
  let q : Frame n × Delta n → Link n := fun z => ⟨weighted z, weighted_mem z⟩
  have hcont : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    simp only [weighted]
    have h1 : Continuous (fun z : Frame n × Delta n => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous (fun z : Frame n × Delta n => (z.1.val i : E n)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst))
    exact h1.smul h2
  have hsurj : Function.Surjective q := by
    rintro ⟨l, hlo, hlr⟩
    let v : Fin n → E n := fun i => ‖l i‖⁻¹ • l i
    let s : Set (Fin n) := {i | l i ≠ 0}
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have : l i.1 ≠ 0 := i.2
        simp only [Set.domRestrict, v, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 this)
      · simp only [Set.domRestrict, v, real_inner_smul_left, real_inner_smul_right]
        rw [hlo (fun h => hij (Subtype.ext h))]; simp
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp) 
    refine ⟨(⟨fun i => ⟨b i, by simp⟩, fun i j hij => b.orthonormal.2 hij⟩,
      ⟨fun i => ‖l i‖, fun i => norm_nonneg _, hlr⟩), ?_⟩
    apply Subtype.ext
    funext i
    show ‖l i‖ • b i = l i
    by_cases hi : l i = 0
    · simp [hi]
    · rw [hb i hi]
      simp only [v, smul_smul]
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hi), one_smul]
  refine ⟨q, IsQuotientMap.of_surjective_continuous hsurj hcont, fun z => rfl, ?_⟩
  intro a b
  constructor
  · intro h
    have h' : weighted a = weighted b := congrArg Subtype.val h
    have hn : ∀ z : Frame n × Delta n, ∀ i, ‖weighted z i‖ = z.2.val i := by
      intro z i
      have h1 : ‖(z.1.val i : E n)‖ = 1 := by simpa using (z.1.val i).2
      simp only [weighted, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (z.2.2.1 i)]
    have h2 : a.2 = b.2 := by
      apply Subtype.ext
      funext i
      rw [← hn a, ← hn b, h']
    refine ⟨h2, fun i hi => ?_⟩
    have := congrFun h' i
    simp only [weighted] at this
    rw [h2] at this hi
    apply Subtype.ext
    exact smul_right_injective _ hi this
  · rintro ⟨h2, h1⟩
    apply Subtype.ext
    funext i
    show a.2.val i • (a.1.val i : E n) = b.2.val i • (b.1.val i : E n)
    by_cases hi : a.2.val i = 0
    · rw [hi, ← h2, hi]; simp
    · rw [← h2, h1 i hi]

end OMA.P334378

theorem OMA.solution : type_of% @OMA.S_mo_334378.main := by
  intro n
  exact ⟨OMA.P334378.part1 n, OMA.P334378.part2 n⟩
