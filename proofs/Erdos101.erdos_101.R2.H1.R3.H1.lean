import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3

-- Problem: Erdos101.erdos_101.R2.H1.R3.H1
-- Credit: @mijuny

namespace Erdos101R2H1R3H1Aux

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_eq_of_mem_of_ne {x y p q : ℝ²} (hxy : x ≠ y) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq),
      finrank_span_singleton (vsub_ne_zero.mpr hxy)]

lemma line_eq_of_mem_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) :
    line[ℝ, p, q] = L := by
  rcases hL.1 with ⟨x, _, y, _, hxy, rfl⟩
  exact line_eq_of_mem_of_ne hxy hpq hp hq

lemma explicitDisjoint_of_injOn_line {S : Finset ℝ²} {U : Finset (S × S × S)}
    (hinj : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hdist : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint U := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c a' h1 h2
    obtain ⟨hab, _, hbc, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨ha'b, _, _, hc2⟩ := hdist (a', b, c) h2
    have hL1 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a' : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr ha'b) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a' : ℝ²) (b : ℝ²)) hc2
    have heq : (a, b, c) = (a', b, c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg Prod.fst heq
  · intro a b c b' h1 h2
    obtain ⟨hab, hac, _, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨hab', _, _, hc2⟩ := hdist (a, b', c) h2
    have hL1 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b' : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab') (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b' : ℝ²)) hc2
    have heq : (a, b, c) = (a, b', c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg (fun p => p.2.1) heq
  · intro a b c c' h1 h2
    have heq : (a, b, c) = (a, b, c') := hinj h1 h2 rfl
    exact congrArg (fun p => p.2.2) heq

lemma exists_affine_ratio {x y z : ℝ²}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ line[ℝ, x, y]) :
    ∃ t : ℝ, z = (1 - t) • x + t • y ∧ t ≠ 0 ∧ 1 - t ≠ 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hzt : z = (1 - t) • x + t • y := by
    rw [← ht, AffineMap.lineMap_apply_module]
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hxz
    simpa using hzt.symm
  have h1t0 : 1 - t ≠ 0 := by
    intro h
    have ht1 : t = 1 := by linarith
    subst ht1
    apply hyz
    simpa using hzt.symm
  exact ⟨t, hzt, ht0, h1t0⟩

end Erdos101R2H1R3H1Aux

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3.H1 := by
  classical
  intro δ hδ
  refine ⟨δ, hδ, 0, ?_⟩
  intro S _ _ hdense
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨∅, ⟨by simp, by simp, by simp⟩, by simp, by simp, by simp,
      fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, by simp⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  have hfin := Erdos101R2H1R3H1Aux.four_lines_finite S
  let Aall := hfin.toFinset
  have hAall : ∀ L ∈ Aall, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  have hAall_card : δ * (S.card : ℝ) ^ 2 ≤ (Aall.card : ℝ) := by
    have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = Aall.card :=
      Set.ncard_eq_toFinset_card _ hfin
    rwa [← hnc]
  let pts : AffineSubspace ℝ ℝ² → Fin 3 → S := fun L =>
    if hL : L ∈ Aall then
      let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
        (Erdos101R2H1R3H1Aux.four_points (hAall L hL))
      fun i => ⟨(e.symm ⟨i.1, by omega⟩).1, (Finset.mem_filter.mp (e.symm ⟨i.1, by omega⟩).2).1⟩
    else fun _ => ⟨s₀, hs₀⟩
  have hpts_inj : ∀ L ∈ Aall, Function.Injective (pts L) := by
    intro L hL i j hij
    simp only [pts, dif_pos hL] at hij
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
      (Erdos101R2H1R3H1Aux.four_points (hAall L hL))
    have hv : (e.symm ⟨i.1, by omega⟩).1 = (e.symm ⟨j.1, by omega⟩).1 :=
      congrArg (fun x : S => x.1) hij
    have hfin4 : (⟨i.1, by omega⟩ : Fin 4) = ⟨j.1, by omega⟩ :=
      e.symm.injective (Subtype.ext hv)
    exact Fin.ext (congrArg (fun x : Fin 4 => x.1) hfin4)
  have hpts_mem : ∀ L ∈ Aall, ∀ i : Fin 3, (pts L i).1 ∈ L := by
    intro L hL i
    simp only [pts, dif_pos hL]
    let e := (S.filter (fun p => p ∈ L)).equivFinOfCardEq
      (Erdos101R2H1R3H1Aux.four_points (hAall L hL))
    exact (Finset.mem_filter.mp (e.symm ⟨i.1, by omega⟩).2).2
  have hpts_line : ∀ L ∈ Aall, line[ℝ, (pts L 0 : ℝ²), (pts L 1 : ℝ²)] = L := by
    intro L hL
    have hne : (pts L 0 : ℝ²) ≠ (pts L 1 : ℝ²) := by
      intro h
      have : (0 : Fin 3) = 1 := hpts_inj L hL (Subtype.ext h)
      exact absurd this (by decide)
    exact Erdos101R2H1R3H1Aux.line_eq_of_mem_four_line (hAall L hL) hne
      (hpts_mem L hL 0) (hpts_mem L hL 1)
  let f : AffineSubspace ℝ ℝ² → S × S × S := fun L => (pts L 0, pts L 1, pts L 2)
  let T : Finset (S × S × S) := Aall.image f
  have hf_inj : Set.InjOn f Aall := by
    intro L1 hL1 L2 hL2 hf
    have h0 : pts L1 0 = pts L2 0 := congrArg Prod.fst hf
    have h1 : pts L1 1 = pts L2 1 := congrArg (fun p => p.2.1) hf
    calc L1 = line[ℝ, (pts L1 0 : ℝ²), (pts L1 1 : ℝ²)] := (hpts_line L1 hL1).symm
      _ = line[ℝ, (pts L2 0 : ℝ²), (pts L2 1 : ℝ²)] := by rw [h0, h1]
      _ = L2 := hpts_line L2 hL2
  have hTcard : T.card = Aall.card := Finset.card_image_of_injOn hf_inj
  have hTinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e1 he1 e2 he2 hline
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he1)
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he2)
    have hL12 : L1 = L2 := by
      calc L1 = line[ℝ, (pts L1 0 : ℝ²), (pts L1 1 : ℝ²)] := (hpts_line L1 hL1).symm
        _ = line[ℝ, (pts L2 0 : ℝ²), (pts L2 1 : ℝ²)] := hline
        _ = L2 := hpts_line L2 hL2
    rw [hL12]
  have hTdist : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (hpts_inj L hL h) (by decide)
    · intro h; exact absurd (hpts_inj L hL h) (by decide)
    · intro h; exact absurd (hpts_inj L hL h) (by decide)
    · change (pts L 2 : ℝ²) ∈ line[ℝ, (pts L 0 : ℝ²), (pts L 1 : ℝ²)]
      rw [hpts_line L hL]
      exact hpts_mem L hL 2
  have hED : ExplicitDisjoint T := Erdos101R2H1R3H1Aux.explicitDisjoint_of_injOn_line hTinj hTdist
  have ht_ex : ∀ e ∈ T, ∃ t : ℝ,
      (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) ∧ t ≠ 0 ∧ 1 - t ≠ 0 := by
    intro e he
    obtain ⟨_, h13, h23, hcol⟩ := hTdist e he
    exact Erdos101R2H1R3H1Aux.exists_affine_ratio
      (Subtype.coe_ne_coe.mpr h13) (Subtype.coe_ne_coe.mpr h23) hcol
  let t_of : S × S × S → ℝ := fun e =>
    if he : e ∈ T then Classical.choose (ht_ex e he) else 2
  have ht_spec : ∀ e (he : e ∈ T),
      (e.2.2 : ℝ²) = (1 - t_of e) • (e.1 : ℝ²) + t_of e • (e.2.1 : ℝ²) ∧
        t_of e ≠ 0 ∧ 1 - t_of e ≠ 0 := by
    intro e he
    simp only [t_of, dif_pos he]
    exact Classical.choose_spec (ht_ex e he)
  let a : S → S → ℝˣ := fun x z =>
    if h : ∃ y, (x, y, z) ∈ T then
      Units.mk0 (1 - t_of (x, Classical.choose h, z)) (ht_spec _ (Classical.choose_spec h)).2.2
    else 1
  let b : S → S → ℝˣ := fun y z =>
    if h : ∃ x, (x, y, z) ∈ T then
      Units.mk0 (t_of (Classical.choose h, y, z)) (ht_spec _ (Classical.choose_spec h)).2.1
    else 1
  let d : S → S → ℝˣ := fun x y =>
    if h : ∃ z, (x, y, z) ∈ T then
      b y (Classical.choose h) / a x (Classical.choose h)
    else 1
  refine ⟨T, hED, ?_, hTinj, ?_, a, b, d, ?_⟩
  · rw [hTcard]
    exact hAall_card
  · intro e he
    obtain ⟨h12, h13, h23, _⟩ := hTdist e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    refine ⟨h12, h13, h23, ?_⟩
    change line[ℝ, (pts L 0 : ℝ²), (pts L 1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)
    rw [hpts_line L hL]
    exact hAall L hL
  · rintro ⟨x, y, z⟩ he
    have hx : ∃ y', (x, y', z) ∈ T := ⟨y, he⟩
    have hy_eq : Classical.choose hx = y := hED.inj₁ (Classical.choose_spec hx) he
    have ha_val : (a x z : ℝ) = 1 - t_of (x, y, z) := by
      simp only [a, dif_pos hx, Units.val_mk0, hy_eq]
    have hy : ∃ x', (x', y, z) ∈ T := ⟨x, he⟩
    have hx_eq : Classical.choose hy = x := hED.inj₀ (Classical.choose_spec hy) he
    have hb_val : (b y z : ℝ) = t_of (x, y, z) := by
      simp only [b, dif_pos hy, Units.val_mk0, hx_eq]
    have hz : ∃ z', (x, y, z') ∈ T := ⟨z, he⟩
    have hz_eq : Classical.choose hz = z := hED.inj₂ (Classical.choose_spec hz) he
    have hd_val : d x y = b y z / a x z := by
      simp only [d, dif_pos hz, hz_eq]
    refine ⟨?_, ?_, hd_val⟩
    · rw [ha_val, hb_val]; ring
    · rw [ha_val, hb_val]; exact (ht_spec (x, y, z) he).1.symm
