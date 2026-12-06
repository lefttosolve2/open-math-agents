import OMAStatements.S_mo_47118
import Mathlib

/-!
# Proof for MathOverflow 47118

Proves `OMA.S_mo_47118.main`:
Takes `Ob = ℝ` and `Mor = {(x, y) ∈ ℝ × ℝ | x * y = 0}` with `src = tgt = Prod.fst`,
`ident x = (x, 0)`, `inv (x, y) = (x, -y)`, and fiberwise addition for `comp`, and takes
`N` to be the whole groupoid (`Set.univ`), which is totally disconnected and normal since all
morphisms in `G` are loops. Then `cosetRel G N g h` holds iff `g.src = h.src`, so the
quotient saturation of the open slice `U = {(0, y) | 1 < y}` is the fiber `{0} × ℝ`, which is
not open at `(0, 0)` because `(ε/2, 0) ∈ Mor`.
-/

namespace OMA.P_mo_47118

open OMA.S_mo_47118

private abbrev CrossMor : Type := {p : ℝ × ℝ // p.1 * p.2 = 0}

private noncomputable def crossComp (g f : CrossMor) : CrossMor :=
  ⟨(f.1.1, if g.1.1 = f.1.1 then g.1.2 + f.1.2 else 0), by
    split_ifs with h
    · rw [mul_add, ← h, g.2, h, f.2, add_zero]
    · simp⟩

private noncomputable def crossGroupoid : TopGroupoid ℝ CrossMor where
  src p := p.1.1
  tgt p := p.1.1
  ident x := ⟨(x, 0), by simp⟩
  comp := crossComp
  inv f := ⟨(f.1.1, -f.1.2), by rw [mul_neg, f.2, neg_zero]⟩
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h.symm
  ident_comp f := by
    ext <;> simp [crossComp]
  comp_ident f := by
    ext <;> simp [crossComp]
  assoc h g f hhg hgf := by
    ext
    · simp [crossComp]
    · simp [crossComp, hhg, hgf]
      ring
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp f := by
    ext <;> simp [crossComp]
  comp_inv f := by
    ext <;> simp [crossComp]
  continuous_src := continuous_fst.comp continuous_subtype_val
  continuous_tgt := continuous_fst.comp continuous_subtype_val
  continuous_ident := (continuous_id.prodMk continuous_const).subtype_mk (fun x => by simp)
  continuous_inv :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk
      (fun x => by simpa [mul_neg] using x.2)
  continuousOn_comp := by
    rw [continuousOn_iff_continuous_domRestrict]
    let fn : {p : CrossMor × CrossMor | p.1.1.1 = p.2.1.1} → CrossMor := fun p =>
      ⟨(p.1.2.1.1, p.1.1.1.2 + p.1.2.1.2), by
        have hp : p.1.1.1.1 = p.1.2.1.1 := p.2
        rw [mul_add, ← hp, p.1.1.2, hp, p.1.2.2, add_zero]⟩
    have hcont : Continuous fn := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).add
          (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))))
    have heq : Set.domRestrict {p : CrossMor × CrossMor | p.1.1.1 = p.2.1.1}
        (fun p : CrossMor × CrossMor => crossComp p.1 p.2) = fn := by
      funext p
      have hp : p.1.1.1.1 = p.1.2.1.1 := p.2
      ext
      · rfl
      · change (if p.1.1.1.1 = p.1.2.1.1 then p.1.1.1.2 + p.1.2.1.2 else 0) =
          p.1.1.1.2 + p.1.2.1.2
        rw [if_pos hp]
    rw [heq]
    exact hcont

private def crossTDNormal : TDNormalSubgroupoid crossGroupoid where
  carrier := Set.univ
  ident_mem _ := trivial
  comp_mem _ _ _ _ _ := trivial
  inv_mem _ _ := trivial
  totallyDisconnected _ _ := rfl
  normal _ _ _ _ := trivial

private lemma src_eq_of_cosetRel {g h : CrossMor} (hr : cosetRel crossGroupoid crossTDNormal g h) :
    g.1.1 = h.1.1 := by
  rcases hr with ⟨n, _, htgt, rfl⟩
  change crossGroupoid.src g = crossGroupoid.tgt n
  exact htgt.symm

private theorem proof_main :
    ∃ (Ob Mor : Type) (_ : TopologicalSpace Ob) (_ : TopologicalSpace Mor)
      (G : TopGroupoid Ob Mor) (N : TDNormalSubgroupoid G),
      ¬ IsOpenMap (Quot.mk (cosetRel G N)) := by
  refine ⟨ℝ, CrossMor, inferInstance, inferInstance, crossGroupoid, crossTDNormal, ?_⟩
  intro hopen
  let U : Set CrossMor := {p | 1 < p.1.2}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hq : IsOpen (Quot.mk (cosetRel crossGroupoid crossTDNormal) '' U) := hopen U hU
  let V : Set CrossMor :=
    Quot.mk (cosetRel crossGroupoid crossTDNormal) ⁻¹'
      (Quot.mk (cosetRel crossGroupoid crossTDNormal) '' U)
  have hV : IsOpen V := hq.preimage continuous_quot_mk
  let p₀ : CrossMor := ⟨(0, 0), by simp⟩
  have hp₀ : p₀ ∈ V := by
    let p₁ : CrossMor := ⟨(0, 2), by simp⟩
    let n : CrossMor := ⟨(0, -2), by simp⟩
    refine ⟨p₁, show (1 : ℝ) < 2 by norm_num, ?_⟩
    apply Quot.sound
    refine ⟨n, Set.mem_univ n, rfl, ?_⟩
    ext <;> simp [crossGroupoid, crossComp, p₀, p₁, n]
  rw [isOpen_induced_iff] at hV
  obtain ⟨W, hW_open, hWV⟩ := hV
  have hp₀W : p₀.1 ∈ W := by
    have : p₀ ∈ Subtype.val ⁻¹' W := by rwa [hWV]
    exact this
  rw [Metric.isOpen_iff] at hW_open
  obtain ⟨ε, hε, hball⟩ := hW_open p₀.1 hp₀W
  let q : CrossMor := ⟨(ε / 2, 0), by simp⟩
  have hq_ball : q.1 ∈ Metric.ball p₀.1 ε := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [p₀, q, sub_zero, abs_zero]
    exact max_lt (by rw [abs_of_pos (half_pos hε)]; linarith) hε
  have hqV : q ∈ V := by
    rw [← hWV]
    exact hball hq_ball
  rcases hqV with ⟨r, hrU, hrq⟩
  let liftSrc : Quot (cosetRel crossGroupoid crossTDNormal) → ℝ :=
    Quot.lift (fun p : CrossMor => p.1.1) fun _ _ h => src_eq_of_cosetRel h
  have hsrc_eq : r.1.1 = q.1.1 := congrArg liftSrc hrq
  have hr2 : (1 : ℝ) < r.1.2 := hrU
  have hr1 : r.1.1 = 0 := (mul_eq_zero.mp r.2).resolve_right (by linarith)
  have hq1 : q.1.1 = ε / 2 := rfl
  linarith

end OMA.P_mo_47118

/-- Proves `OMA.S_mo_47118.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_47118.main :=
  OMA.P_mo_47118.proof_main
