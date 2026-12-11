import OMAStatements.S_mo_500224

open Set Metric OMA.S_mo_500224

theorem OMA.solution : type_of% @OMA.S_mo_500224.main := by
  intro X G _ _ _ P R
  constructor
  · rintro hP ⟨y, hy⟩ hInterior hBoundary ⟨r, hr, hA6⟩
    have hyClosure : y ∈ closure P := frontier_subset_closure hy
    obtain ⟨x, hx, hyx⟩ := Metric.mem_closure_iff.mp hyClosure r hr
    let xc : closure P := ⟨x, subset_closure hx⟩
    let yc : closure P := ⟨y, hyClosure⟩
    have hyBall : y ∈ ball (xc : X) r := hyx
    let b : Piece G P := (1, yc)
    have hbNear : b ∈ piecesNear R xc r :=
      ⟨(1, xc), R.refl _, rfl, hyBall⟩
    obtain ⟨p, hp⟩ := (hA6 xc).2.2 y hyBall
    have hb : b ∈ glueClass R p := by
      rw [← hp]
      exact ⟨hbNear, one_smul G y⟩
    obtain ⟨q, hq, hqSheet⟩ := hBoundary yc hy
    have hpq : q ∈ glueClass R p := R.trans hb hq
    rw [← hp] at hpq
    obtain ⟨c, hc, hcq, _⟩ := hpq.1
    rw [hInterior xc hx, Set.mem_singleton_iff] at hc
    subst c
    exact hqSheet hcq.symm
  · intro ι U hCompact hOpen hCover
    exact lebesgue_number_lemma_of_metric hCompact hOpen hCover
