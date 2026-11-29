import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1

/-- A vector of `EuclideanSpace ℝ (Fin 2)` with zero second coordinate lies in the
span of any nonzero such vector. -/
lemma span_of_coord {v w : EuclideanSpace ℝ (Fin 2)} (hv : v 1 = 0) (hw : w 1 = 0)
    (hw0 : w ≠ 0) : v ∈ Submodule.span ℝ {w} := by
  have hwne : w.ofLp ≠ 0 := by
    intro h; apply hw0; rw [WithLp.ext_iff]; exact h
  have hw0' : w.ofLp 0 ≠ 0 := by
    intro h; apply hwne; funext i; fin_cases i <;> simp [h, hw]
  refine Submodule.mem_span_singleton.mpr ⟨v.ofLp 0 / w.ofLp 0, ?_⟩
  rw [WithLp.ext_iff, WithLp.ofLp_smul]
  have c0 : v.ofLp 0 / w.ofLp 0 * w.ofLp 0 = v.ofLp 0 := by field_simp
  have c1 : v.ofLp 0 / w.ofLp 0 * w.ofLp 1 = v.ofLp 1 := by rw [hw, hv]; ring
  funext i
  fin_cases i
  · simpa using c0
  · simpa using c1

/-- Points of a horizontal line share the line's height. -/
lemma height_eq_of_mem {p x y : EuclideanSpace ℝ (Fin 2)} (h : p ∈ line[ℝ, x, y])
    (hxy : x 1 = y 1) : p 1 = x 1 := by
  have hxs : x ∈ (line[ℝ, x, y] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hm := AffineMap.lineMap_mem_affineSpan_pair (r := (0 : ℝ)) (p₁ := x) (p₂ := y)
    rwa [AffineMap.lineMap_apply_zero] at hm
  have hd : p -ᵥ x ∈ (line[ℝ, x, y] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction :=
    AffineSubspace.vsub_mem_direction h hxs
  rw [direction_affineSpan, vectorSpan_pair] at hd
  obtain ⟨t, ht⟩ := (Submodule.mem_span_singleton.mp hd)
  simp only [vsub_eq_sub] at ht
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z.ofLp 1) ht
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hxy, sub_self, mul_zero] at h2
  linarith

/-- Two horizontal lines through points of equal height coincide. -/
lemma line_eq_of_height {p q p' q' : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (h1 : p 1 = q 1) (h1' : p' 1 = q' 1) (h : p 1 = p' 1) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  have hpmem : p ∈ (line[ℝ, p, q] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hm := AffineMap.lineMap_mem_affineSpan_pair (r := (0 : ℝ)) (p₁ := p) (p₂ := q)
    rwa [AffineMap.lineMap_apply_zero] at hm
  have hp'mem : p' ∈ (line[ℝ, p', q'] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hm := AffineMap.lineMap_mem_affineSpan_pair (r := (0 : ℝ)) (p₁ := p') (p₂ := q')
    rwa [AffineMap.lineMap_apply_zero] at hm
  refine AffineSubspace.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have hz1 : z 1 = p' 1 := by
      have hz0 := height_eq_of_mem hz h1
      linarith
    have hzp : z -ᵥ p' ∈ (line[ℝ, p', q'] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact span_of_coord
        (by simp only [vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, hz1, sub_self])
        (by simp only [vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, h1', sub_self])
        (vsub_ne_zero.mpr hpq')
    have hz2 := AffineSubspace.vadd_mem_of_mem_direction hzp hp'mem
    rwa [AddTorsor.vsub_vadd'] at hz2
  · have hz1 : z 1 = p 1 := by
      have hz0 := height_eq_of_mem hz h1'
      linarith
    have hzp : z -ᵥ p ∈ (line[ℝ, p, q] : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact span_of_coord
        (by simp only [vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, hz1, sub_self])
        (by simp only [vsub_eq_sub, WithLp.ofLp_sub, Pi.sub_apply, h1, sub_self])
        (vsub_ne_zero.mpr hpq)
    have hz2 := AffineSubspace.vadd_mem_of_mem_direction hzp hpmem
    rwa [AddTorsor.vsub_vadd'] at hz2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro S0 S1 hdisj A
  classical
  set B := A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1) with hBdef
  have hw : ∀ L ∈ B, ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1 := by
    intro L hL
    rw [hBdef] at hL
    exact (Finset.mem_filter.mp hL).2
  choose pw hpw qw hqw heq hcoord using hw
  have hdis : ∀ p ∈ S0, ∀ q ∈ S1, p ≠ q := by
    intro p hp q hq h
    subst h
    exact (Finset.disjoint_left.mp hdisj hp) hq
  have hinj : ∀ (x y : {L // L ∈ B}), pw x.1 x.2 = pw y.1 y.2 → x = y := by
    intro x y hxy
    have h1 := heq x.1 x.2
    have h2 := heq y.1 y.2
    have hc1 := hcoord x.1 x.2
    have hc2 := hcoord y.1 y.2
    have hpq := hdis (pw x.1 x.2) (hpw x.1 x.2) (qw x.1 x.2) (hqw x.1 x.2)
    have hpq' := hdis (pw y.1 y.2) (hpw y.1 y.2) (qw y.1 y.2) (hqw y.1 y.2)
    have hheight : (pw x.1 x.2) 1 = (pw y.1 y.2) 1 := by rw [hxy]
    exact Subtype.ext (by rw [h1, h2, line_eq_of_height hpq hpq' hc1 hc2 hheight])
  have hsub : (B.attach.image (fun x : {L // L ∈ B} => pw x.1 x.2)) ⊆ S0 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact hpw x.1 x.2
  calc B.card = B.attach.card := Finset.card_attach.symm
    _ = (B.attach.image (fun x : {L // L ∈ B} => pw x.1 x.2)).card :=
          (Finset.card_image_of_injOn (fun x _ y _ hxy => hinj x y hxy)).symm
    _ ≤ S0.card := Finset.card_le_card hsub
