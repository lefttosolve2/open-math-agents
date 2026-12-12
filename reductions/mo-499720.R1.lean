import OMAStatements.S_mo_499720

-- Credit: @para1lel
-- The original passage formulation is due to @deepqntm.

namespace OMA.R_mo_499720_R1

open Set OMA.S_mo_499720

open scoped BigOperators

/-- A motion only needs to satisfy the strict shadow condition in the closed height slab. -/
def H1 : Prop := ∀ vertices : Finset Space,
  let P := convexHull ℝ (vertices : Set Space)
  (interior P).Nonempty → ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
    A.transpose * A = 1 ∧ A.det = 1 ∧
    let Q := A.mulVec '' P
    ∃ (low high : ℝ) (R : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) (b : C(unitInterval, Space)),
      IsLeast (height '' Q) low ∧ IsGreatest (height '' Q) high ∧
      (∀ t, (R t).transpose * R t = 1 ∧ (R t).det = 1) ∧
      let move := fun t x => (R t).mulVec x + b t
      (∀ x ∈ Q, height (move 0 x) < low ∧ high < height (move 1 x)) ∧
      (∀ t x, x ∈ Q → height (move t x) ∈ Icc low high →
        shadowPoint (move t x) ∈ interior (shadowPoint '' Q))

/-- All the projected slab points of an admissible continuous motion fit one open bore. -/
def H2 : Prop := ∀ (Q : Set Space) (low high : ℝ) (move : unitInterval × Space → Space),
  IsCompact Q → Q.Nonempty → low ≤ high → Continuous move →
    (∀ x ∈ Q, height (move (0, x)) < low ∧ high < height (move (1, x))) →
    (∀ t x, x ∈ Q → height (move (t, x)) ∈ Icc low high →
      shadowPoint (move (t, x)) ∈ interior (shadowPoint '' Q)) →
    ∃ hole : Set Plane, IsOpen hole ∧ hole.Nonempty ∧
      closure hole ⊆ interior (shadowPoint '' Q) ∧
      ∀ t x, x ∈ Q → height (move (t, x)) ∈ Icc low high → shadowPoint (move (t, x)) ∈ hole

theorem compact_shadow_bore : H2 := by
  intro Q low high move hQ hne hle hmove hend hshadow
  have cHeight : Continuous height := continuous_apply _
  have cShadow : Continuous shadowPoint := continuous_pi fun i => continuous_apply (Fin.castSucc i)
  let slab := (Set.univ ×ˢ Q) ∩ (height ∘ move) ⁻¹' Icc low high
  let K := (shadowPoint ∘ move) '' slab
  have hslab : IsCompact slab :=
    (isCompact_univ.prod hQ).inter_right (isClosed_Icc.preimage (cHeight.comp hmove))
  have hK : IsCompact K := hslab.image (cShadow.comp hmove)
  have hsub : K ⊆ interior (shadowPoint '' Q) := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨_, hx⟩, ht⟩, rfl⟩
    exact hshadow t x hx ht
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    let f := fun t : unitInterval => height (move (t, x))
    have hf : Continuous f := cHeight.comp (hmove.comp (continuous_id.prodMk continuous_const))
    have hl : low ∈ Icc (f 0) (f 1) :=
      ⟨(hend x hx).1.le, hle.trans (hend x hx).2.le⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf hl
    have htx : (t, x) ∈ slab := ⟨⟨mem_univ t, hx⟩, by
      change f t ∈ Icc low high
      rw [ht]
      exact ⟨le_rfl, hle⟩⟩
    exact ⟨_, ⟨(t, x), htx, rfl⟩⟩
  obtain ⟨hole, ho, hKhole, hc⟩ :=
    hK.exists_isOpen_closure_subset (isOpen_interior.mem_nhdsSet.mpr hsub)
  refine ⟨hole, ho, hKne.mono hKhole, hc, fun t x hx ht => hKhole ?_⟩
  exact ⟨(t, x), ⟨⟨mem_univ t, hx⟩, ht⟩, rfl⟩

private theorem continuous_matrix_action {α : Type*} [TopologicalSpace α]
    {A : α → Matrix (Fin 3) (Fin 3) ℝ} {x : α → Space}
    (hA : Continuous A) (hx : Continuous x) : Continuous fun t => (A t).mulVec (x t) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => (hA.matrix_elem i j).mul ((continuous_apply j).comp hx)

theorem main : H1 → H2 → type_of% @OMA.S_mo_499720.main := by
  intro hpath hbore vertices P hP
  obtain ⟨A, hA, hdet, low, high, R, b, hlo, hhi, hrot, hend, hshadow⟩ := hpath vertices hP
  let Q := A.mulVec '' P
  have hPcompact : IsCompact P := vertices.finite_toSet.isCompact_convexHull ℝ
  have hAcontinuous : Continuous A.mulVec := continuous_matrix_action continuous_const continuous_id
  have hQ : IsCompact Q := hPcompact.image hAcontinuous
  have hQne : Q.Nonempty := (hP.mono interior_subset).image A.mulVec
  have hle : low ≤ high := hhi.2 hlo.1
  let move (p : unitInterval × Space) := (R p.1).mulVec p.2 + b p.1
  have hmove : Continuous move :=
    (continuous_matrix_action (R.continuous.comp continuous_fst) continuous_snd).add
      (b.continuous.comp continuous_fst)
  obtain ⟨hole, ho, hne, hc, hinto⟩ := hbore Q low high move hQ hQne hle hmove hend hshadow
  refine ⟨A, hA, hdet, hole, low, high, R, b, ho, hne, hc, hlo, hhi, hrot, hend, hshadow, ?_⟩
  intro t x hx hhit
  have hh : height (move (t, x)) ∈ height '' Q := ⟨move (t, x), hhit, rfl⟩
  exact hinto t x hx ⟨hlo.2 hh, hhi.2 hh⟩

theorem passage_criterion : (type_of% @OMA.S_mo_499720.main) ↔ H1 := by
  refine ⟨?_, fun h => main h compact_shadow_bore⟩
  intro h vertices P hP
  obtain ⟨A, hA, hdet, hole, low, high, R, b, ho, hne, hc, hlo, hhi, hrot, hend, hshadow, _⟩ :=
    h vertices hP
  exact ⟨A, hA, hdet, low, high, R, b, hlo, hhi, hrot, hend, hshadow⟩

end OMA.R_mo_499720_R1
