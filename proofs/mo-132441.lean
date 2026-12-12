import OMAStatements.S_mo_132441
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma normDescend {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (N : Submodule ℂ G) (L : (G ⧸ N) →L[ℂ] ℂ) : ‖L‖ = ‖L.comp N.mkQL‖ := by
  let F := L.comp N.mkQL
  apply le_antisymm
  · apply L.opNorm_le_bound (norm_nonneg F)
    intro x
    by_contra! h
    let ε := (‖L x‖ - ‖F‖ * ‖x‖) / (‖F‖ + 1)
    have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
    have he : ε * (‖F‖ + 1) = ‖L x‖ - ‖F‖ * ‖x‖ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨v, hv, bound⟩ := Submodule.Quotient.norm_mk_lt x hp
    have eq : F v = L x := congrArg L hv
    have h' := (F.le_opNorm v).trans (mul_le_mul_of_nonneg_left bound.le (norm_nonneg _))
    rw [eq] at h'
    linarith
  · apply F.opNorm_le_bound (norm_nonneg L)
    intro v
    exact (L.le_opNorm (N.mkQL v)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le N v) (norm_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E G _ _ _ _ P J tests hol weyl N
  have iso (L : (G ⧸ N) →L[ℂ] ℂ) (x : P) (h : ∀ v, L (N.mkQ v) = J x v) :
      ‖L‖ = ‖x‖ := by
    have eq : L.comp N.mkQL = J x := ContinuousLinearMap.ext h
    rw [normDescend N L, eq, J.norm_map]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    obtain ⟨F, hF, hn⟩ := exists_extension_norm_eq P L
    refine ⟨F, hF, hn, fun F' h => ?_⟩
    rw [hn]
    apply L.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [← h x]
    exact F'.le_opNorm x
  · intro F F'
    constructor
    · intro h x hx
      exact sub_eq_zero.mpr (h ⟨x, hx⟩)
    · intro h x
      exact sub_eq_zero.mp (h x x.property)
  · intro x
    have incl : N ≤ (J x).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (J x).isClosed_ker
      exact Submodule.span_le.mpr (fun v hv => (hol x).mp x.property v hv)
    let L := N.liftQL (J x) incl
    have eval (v : G) : L (N.mkQ v) = J x v := rfl
    refine ⟨L, ⟨eval, iso L x eval⟩, fun M hm => ?_⟩
    apply ContinuousLinearMap.ext
    intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    exact (hm.1 v).trans (eval v).symm
  · intro L
    have kill (v : G) (hv : v ∈ tests) : L (N.mkQ v) = 0 := by
      have mem : v ∈ N := (Submodule.span ℂ tests).le_topologicalClosure
        (Submodule.subset_span hv)
      rw [show N.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero N).mpr mem, map_zero]
    obtain ⟨x, hx⟩ := weyl (L.comp N.mkQL) kill
    have eval (v : G) : L (N.mkQ v) = J x v := DFunLike.congr_fun hx.symm v
    have hp : x ∈ P := (hol x).mpr fun v hv => (eval v).symm.trans (kill v hv)
    refine ⟨⟨x,hp⟩, ⟨eval, iso L ⟨x,hp⟩ eval⟩, fun y hy => ?_⟩
    apply Subtype.ext
    apply J.injective
    exact ContinuousLinearMap.ext fun v => (hy.1 v).symm.trans (eval v)
