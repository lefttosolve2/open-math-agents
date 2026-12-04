import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

namespace OMA_Billiards_H1

private noncomputable def mkPt (a b : ℝ) : Plane :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

private lemma mkPt_zero (a b : ℝ) : (mkPt a b) 0 = a := rfl
private lemma mkPt_one (a b : ℝ) : (mkPt a b) 1 = b := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  ring

private lemma reflectDir_neg (u w : Plane) : reflectDir (-u) w = reflectDir u w := by
  unfold reflectDir
  simp [inner_neg_right, inner_neg_left, smul_neg, neg_div, neg_smul]

private lemma reflectDir_smul_pos {c : ℝ} (hc : c ≠ 0) (u w : Plane) :
    reflectDir (c • u) (c • w) = c • reflectDir u w := by
  unfold reflectDir
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, smul_sub, smul_smul]
  congr 1
  congr 1
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  field_simp [hc, hc2]

private lemma reflectDir_ortho (R : Plane →ₗ[ℝ] Plane)
    (hR : ∀ u v : Plane, inner ℝ (R u) (R v) = inner ℝ u v) (u w : Plane) :
    reflectDir (R u) (R w) = R (reflectDir u w) := by
  unfold reflectDir
  rw [hR w u, hR u u, map_sub, map_smul]

private lemma mem_openSegment_sim (a : Plane) (c : ℝ) (R : Plane →ₗ[ℝ] Plane)
    {p x y : Plane} (hp : p ∈ openSegment ℝ x y) :
    a + c • R p ∈ openSegment ℝ (a + c • R x) (a + c • R y) := by
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [map_add, map_smul, map_smul, smul_add, smul_add, smul_add]
  rw [smul_comm s c, smul_comm t c]
  calc s • a + c • s • R x + (t • a + c • t • R y)
      = (s + t) • a + (c • s • R x + c • t • R y) := by rw [add_smul]; abel
    _ = a + (c • s • R x + c • t • R y) := by rw [hst, one_smul]

private lemma hasPeriodic_of_sim (a : Plane) {c : ℝ} (hc : 0 < c) (R : Plane →ₗ[ℝ] Plane)
    (hR : ∀ u v : Plane, inner ℝ (R u) (R v) = inner ℝ u v)
    {v : Fin 3 → Plane} (hv : HasPeriodicBilliardPath v) :
    HasPeriodicBilliardPath (fun j => a + c • R (v j)) := by
  obtain ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩ := hv
  refine ⟨k, fun i => a + c • R (q i), s, hk,
    fun i => ⟨by dsimp only; rw [(hper i).1], (hper i).2⟩, ?_, hne, ?_⟩
  · intro i
    exact mem_openSegment_sim a c R (hseg i)
  · intro i
    obtain ⟨t, ht, hreq⟩ := hrefl i
    refine ⟨t, ht, ?_⟩
    have hsub1 : (a + c • R (q (i + 2))) - (a + c • R (q (i + 1))) =
        c • R (q (i + 2) - q (i + 1)) := by
      rw [map_sub, smul_sub]; abel
    have hsub2 : (a + c • R (q (i + 1))) - (a + c • R (q i)) =
        c • R (q (i + 1) - q i) := by
      rw [map_sub, smul_sub]; abel
    have hsub3 : (sideEnds (fun j => a + c • R (v j)) (s (i + 1))).2 -
        (sideEnds (fun j => a + c • R (v j)) (s (i + 1))).1 =
        c • R ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1) := by
      simp only [sideEnds, map_sub, smul_sub]; abel
    rw [hsub1, hsub2, hsub3, reflectDir_smul_pos hc.ne', reflectDir_ortho R hR,
      hreq, map_smul, smul_comm t c]

private lemma hasPeriodic_of_perm (σ : Equiv.Perm (Fin 3)) {v : Fin 3 → Plane}
    (hv : HasPeriodicBilliardPath (v ∘ σ)) : HasPeriodicBilliardPath v := by
  obtain ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩ := hv
  have hside : ∀ j : Fin 3,
      (sideEnds (v ∘ σ) j = sideEnds v (σ j)) ∨
      (sideEnds (v ∘ σ) j = ((sideEnds v (σ j)).2, (sideEnds v (σ j)).1)) := by
    intro j
    have h1 : σ (j + 1) ≠ σ j := σ.injective.ne (by fin_cases j <;> decide)
    have h2 : σ (j + 2) ≠ σ j := σ.injective.ne (by fin_cases j <;> decide)
    have h3 : σ (j + 1) ≠ σ (j + 2) := σ.injective.ne (by fin_cases j <;> decide)
    have hpair : (σ (j + 1) = σ j + 1 ∧ σ (j + 2) = σ j + 2) ∨
        (σ (j + 1) = σ j + 2 ∧ σ (j + 2) = σ j + 1) := by
      generalize h0 : σ j = a at h1 h2 h3 ⊢
      generalize ha : σ (j + 1) = b at h1 h3 ⊢
      generalize hb : σ (j + 2) = c at h2 h3 ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; simp only [sideEnds, Function.comp_apply, ha, hb]
    · right; simp only [sideEnds, Function.comp_apply, ha, hb]
  refine ⟨k, q, fun i => σ (s i), hk,
    fun i => ⟨(hper i).1, by dsimp only; rw [(hper i).2]⟩, ?_, fun i => σ.injective.ne (hne i), ?_⟩
  · intro i
    rcases hside (s i) with h | h
    · simpa only [h] using hseg i
    · have h0 := hseg i
      rw [h] at h0
      exact (openSegment_symm ℝ (sideEnds v (σ (s i))).1 (sideEnds v (σ (s i))).2) ▸ h0
  · intro i
    obtain ⟨t, ht, hreq⟩ := hrefl i
    refine ⟨t, ht, ?_⟩
    rcases hside (s (i + 1)) with h | h
    · simpa only [h] using hreq
    · rw [h] at hreq
      have hneg : (sideEnds v (σ (s (i + 1)))).1 - (sideEnds v (σ (s (i + 1)))).2 =
          -((sideEnds v (σ (s (i + 1)))).2 - (sideEnds v (σ (s (i + 1)))).1) := by abel
      rw [hneg, reflectDir_neg] at hreq
      exact hreq

private lemma fagnano_acute (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hacute : x < x ^ 2 + y ^ 2) :
    HasPeriodicBilliardPath ![mkPt 0 0, mkPt 1 0, mkPt x y] := by
  set dCA : ℝ := x ^ 2 + y ^ 2
  set dBC : ℝ := (1 - x) ^ 2 + y ^ 2
  have hdCA_pos : 0 < dCA := by positivity
  have hdBC_pos : 0 < dBC := by positivity
  have h1x_pos : 0 < 1 - x := by linarith
  have hac_pos : 0 < x ^ 2 + y ^ 2 - x := by linarith
  set t0 : ℝ := (1 - x) / dBC
  set t1 : ℝ := x / dCA
  have ht0_pos : 0 < t0 := div_pos h1x_pos hdBC_pos
  have ht0_lt1 : t0 < 1 := by
    rw [div_lt_one hdBC_pos]
    dsimp only [dBC]; nlinarith
  have ht1_pos : 0 < t1 := div_pos hx0 hdCA_pos
  have ht1_lt1 : t1 < 1 := (div_lt_one hdCA_pos).mpr hacute
  let v : Fin 3 → Plane := ![mkPt 0 0, mkPt 1 0, mkPt x y]
  let P2 : Plane := mkPt x 0
  let P0 : Plane := mkPt (1 + t0 * (x - 1)) (t0 * y)
  let P1 : Plane := mkPt (t1 * x) (t1 * y)
  let q : ℕ → Plane := fun i =>
    if i % 3 = 0 then P2 else if i % 3 = 1 then P0 else P1
  let s : ℕ → Fin 3 := fun i =>
    if i % 3 = 0 then 2 else if i % 3 = 1 then 0 else 1
  have hP2_seg : P2 ∈ openSegment ℝ (mkPt 0 0) (mkPt 1 0) := by
    refine ⟨1 - x, x, h1x_pos, hx0, by ring, ?_⟩
    apply plane_ext <;> simp [P2, mkPt]
  have hP0_seg : P0 ∈ openSegment ℝ (mkPt 1 0) (mkPt x y) := by
    refine ⟨1 - t0, t0, by linarith, ht0_pos, by ring, ?_⟩
    apply plane_ext <;> simp [P0, mkPt] <;> ring
  have hP1_seg : P1 ∈ openSegment ℝ (mkPt x y) (mkPt 0 0) := by
    refine ⟨t1, 1 - t1, ht1_pos, by linarith, by ring, ?_⟩
    apply plane_ext <;> simp [P1, mkPt]
  have hrefl0 : P1 - P0 = ((x ^ 2 + y ^ 2 - x) / ((1 - x) * dCA)) •
      reflectDir (mkPt x y - mkPt 1 0) (P0 - P2) := by
    have hinner_u : inner ℝ (mkPt x y - mkPt 1 0) (mkPt x y - mkPt 1 0) = dBC := by
      rw [inner_plane]; simp [mkPt, dBC]; ring
    apply plane_ext
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', h1x_pos.ne']
      ring
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', h1x_pos.ne']
      ring
  have hrefl1 : P2 - P1 = (x * dBC / (x ^ 2 + y ^ 2 - x)) •
      reflectDir (mkPt 0 0 - mkPt x y) (P1 - P0) := by
    have hinner_u : inner ℝ (mkPt 0 0 - mkPt x y) (mkPt 0 0 - mkPt x y) = dCA := by
      rw [inner_plane]; simp [mkPt, dCA]; ring
    apply plane_ext
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', hac_pos.ne']
      ring
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', hac_pos.ne']
      ring
  have hrefl2 : P0 - P2 = ((1 - x) * dCA / (x * dBC)) •
      reflectDir (mkPt 1 0 - mkPt 0 0) (P2 - P1) := by
    have hinner_u : inner ℝ (mkPt 1 0 - mkPt 0 0) (mkPt 1 0 - mkPt 0 0) = 1 := by
      rw [inner_plane]; simp [mkPt]
    apply plane_ext
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', hx0.ne']
      ring
    · simp only [reflectDir, hinner_u, inner_plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        P0, P1, P2, mkPt_zero, mkPt_one, t0, t1, dCA, dBC]
      field_simp [hdCA_pos.ne', hdBC_pos.ne', hx0.ne']
      ring
  refine ⟨3, q, s, by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmod : (i + 3) % 3 = i % 3 := Nat.add_mod_right i 3
    simp [q, s, hmod]
  · intro i
    have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
    interval_cases hm : i % 3
    · simpa [q, s, hm, sideEnds, v] using hP2_seg
    · simpa [q, s, hm, sideEnds, v] using hP0_seg
    · simpa [q, s, hm, sideEnds, v] using hP1_seg
  · intro i
    have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
    interval_cases hm : i % 3
    · have h1 : (i + 1) % 3 = 1 := by omega
      simp [s, hm, h1]
    · have h1 : (i + 1) % 3 = 2 := by omega
      simp [s, hm, h1]
    · have h1 : (i + 1) % 3 = 0 := by omega
      simp [s, hm, h1]
  · intro i
    have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
    interval_cases hm : i % 3
    · have h1 : (i + 1) % 3 = 1 := by omega
      have h2 : (i + 2) % 3 = 2 := by omega
      refine ⟨(x ^ 2 + y ^ 2 - x) / ((1 - x) * dCA), by positivity, ?_⟩
      simpa [q, s, hm, h1, h2, sideEnds, v] using hrefl0
    · have h1 : (i + 1) % 3 = 2 := by omega
      have h2 : (i + 2) % 3 = 0 := by omega
      refine ⟨x * dBC / (x ^ 2 + y ^ 2 - x), by positivity, ?_⟩
      simpa [q, s, hm, h1, h2, sideEnds, v] using hrefl1
    · have h1 : (i + 1) % 3 = 0 := by omega
      have h2 : (i + 2) % 3 = 1 := by omega
      refine ⟨(1 - x) * dCA / (x * dBC), by positivity, ?_⟩
      simpa [q, s, hm, h1, h2, sideEnds, v] using hrefl2

end OMA_Billiards_H1

theorem OMA.solution :
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1.H1 := by
  open OMA_Billiards_H1 in
  intro hcore v hv_indep
  -- Step 1: permute v so side (0, 1) is the longest side
  have hperm_long : ∃ σ : Equiv.Perm (Fin 3),
      ‖(v ∘ σ) 2 - (v ∘ σ) 0‖ ≤ ‖(v ∘ σ) 1 - (v ∘ σ) 0‖ ∧
      ‖(v ∘ σ) 2 - (v ∘ σ) 1‖ ≤ ‖(v ∘ σ) 1 - (v ∘ σ) 0‖ := by
    let d01 := ‖v 1 - v 0‖
    let d12 := ‖v 2 - v 1‖
    let d20 := ‖v 0 - v 2‖
    have hsym : ∀ a b : Plane, ‖a - b‖ = ‖b - a‖ := norm_sub_rev
    by_cases h1 : d12 ≤ d01 ∧ d20 ≤ d01
    · refine ⟨1, ?_, ?_⟩
      · simpa [d20, d01, hsym] using h1.2
      · simpa [d12, d01] using h1.1
    · by_cases h2 : d01 ≤ d12 ∧ d20 ≤ d12
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := fun i => i + 1
            invFun := fun i => i + 2
            left_inv := fun i => by fin_cases i <;> decide
            right_inv := fun i => by fin_cases i <;> decide }
        refine ⟨σ, ?_, ?_⟩
        · simpa [σ, d01, d12, hsym] using h2.1
        · simpa [σ, d20, d12, hsym] using h2.2
      · let σ : Equiv.Perm (Fin 3) :=
          { toFun := fun i => i + 2
            invFun := fun i => i + 1
            left_inv := fun i => by fin_cases i <;> decide
            right_inv := fun i => by fin_cases i <;> decide }
        have h3a : d01 ≤ d20 := by
          rcases le_total d01 d20 with h | h
          · exact h
          · rcases le_total d12 d01 with h' | h'
            · exact absurd ⟨h', h⟩ h1
            · exact absurd ⟨h', le_trans h h'⟩ h2
        have h3b : d12 ≤ d20 := by
          rcases le_total d12 d20 with h | h
          · exact h
          · rcases le_total d01 d12 with h' | h'
            · exact absurd ⟨h', h⟩ h2
            · exact absurd ⟨h', le_trans h h'⟩ h1
        refine ⟨σ, ?_, ?_⟩
        · simpa [σ, d12, d20, hsym] using h3b
        · simpa [σ, d01, d20, hsym] using h3a
  obtain ⟨σ, hlong1, hlong2⟩ := hperm_long
  apply hasPeriodic_of_perm σ
  set w : Fin 3 → Plane := v ∘ σ
  have hw_indep : AffineIndependent ℝ w := hv_indep.comp_embedding σ.toEmbedding
  have hw01_ne : w 1 - w 0 ≠ 0 := by
    intro h0
    have heq : w 1 = w 0 := sub_eq_zero.mp h0
    exact (by decide : (1 : Fin 3) ≠ 0) (hw_indep.injective heq)
  set L : ℝ := ‖w 1 - w 0‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hw01_ne
  set e1 : Plane := L⁻¹ • (w 1 - w 0)
  have he1_norm : e1 0 ^ 2 + e1 1 ^ 2 = 1 := by
    rw [← norm_sq_plane]
    have : ‖e1‖ = 1 := by
      simp only [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
      exact inv_mul_cancel₀ hL_pos.ne'
    rw [this]; norm_num
  set e2_raw : Plane := mkPt (-e1 1) (e1 0)
  have he2_raw_norm : e2_raw 0 ^ 2 + e2_raw 1 ^ 2 = 1 := by
    simp only [e2_raw, mkPt_zero, mkPt_one]; linarith
  have he12_raw : inner ℝ e1 e2_raw = 0 := by
    rw [inner_plane]; simp only [e2_raw, mkPt_zero, mkPt_one]; ring
  set x0 : ℝ := L⁻¹ * inner ℝ (w 2 - w 0) e1
  set y0_raw : ℝ := L⁻¹ * inner ℝ (w 2 - w 0) e2_raw
  have hy0_ne : y0_raw ≠ 0 := by
    intro hy0
    have hcomb : w 2 - w 0 = x0 • (w 1 - w 0) := by
      have hcoord0 : (w 2 - w 0) 0 = (L * x0) * e1 0 + (L * y0_raw) * e2_raw 0 := by
        simp only [x0, y0_raw, e2_raw, mkPt_zero, mkPt_one, inner_plane]
        have hL : L * (L⁻¹ * ((w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1)) =
            (w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1 := by field_simp [hL_pos.ne']
        have hL' : L * (L⁻¹ * ((w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0)) =
            (w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0 := by field_simp [hL_pos.ne']
        rw [hL, hL']
        linear_combination (w 2 - w 0) 0 * he1_norm.symm
      have hcoord1 : (w 2 - w 0) 1 = (L * x0) * e1 1 + (L * y0_raw) * e2_raw 1 := by
        simp only [x0, y0_raw, e2_raw, mkPt_zero, mkPt_one, inner_plane]
        have hL : L * (L⁻¹ * ((w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1)) =
            (w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1 := by field_simp [hL_pos.ne']
        have hL' : L * (L⁻¹ * ((w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0)) =
            (w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0 := by field_simp [hL_pos.ne']
        rw [hL, hL']
        linear_combination (w 2 - w 0) 1 * he1_norm.symm
      rw [hy0, mul_zero, zero_mul, add_zero] at hcoord0 hcoord1
      apply plane_ext
      · simp only [PiLp.smul_apply, smul_eq_mul]
        rw [hcoord0]
        simp only [e1, PiLp.smul_apply, smul_eq_mul]
        field_simp [hL_pos.ne']
      · simp only [PiLp.smul_apply, smul_eq_mul]
        rw [hcoord1]
        simp only [e1, PiLp.smul_apply, smul_eq_mul]
        field_simp [hL_pos.ne']
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ w (0 : Fin 3)).mp hw_indep
    rw [Fintype.linearIndependent_iff] at hli
    let g : {i : Fin 3 // i ≠ 0} → ℝ := fun i => if i.1 = 1 then -x0 else 1
    have hsum : ∑ i : {i : Fin 3 // i ≠ 0}, g i • (w i.1 -ᵥ w 0) = 0 := by
      have hfin : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · simp
        · simp
      rw [hfin, Finset.sum_pair (by decide)]
      simp only [g, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, vsub_eq_sub, one_smul, neg_smul]
      rw [hcomb]; abel
    have h2zero := hli g hsum ⟨2, by decide⟩
    simp [g] at h2zero
  set sgn : ℝ := if 0 < y0_raw then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  set e2 : Plane := sgn • e2_raw
  set y : ℝ := sgn * y0_raw
  have hy_pos : 0 < y := by
    dsimp only [y, sgn]
    split_ifs with h
    · linarith
    · have : y0_raw < 0 := lt_of_le_of_ne (not_lt.mp h) hy0_ne
      linarith
  have he2_norm : e2 0 ^ 2 + e2 1 ^ 2 = 1 := by
    simp only [e2, PiLp.smul_apply, smul_eq_mul]
    calc (sgn * e2_raw 0) ^ 2 + (sgn * e2_raw 1) ^ 2
        = sgn ^ 2 * (e2_raw 0 ^ 2 + e2_raw 1 ^ 2) := by ring
      _ = 1 := by rw [hsgn_sq, he2_raw_norm, mul_one]
  have he12 : inner ℝ e1 e2 = 0 := by
    simp only [e2, inner_smul_right, he12_raw, mul_zero]
  let R : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => p 0 • e1 + p 1 • e2
      map_add' := fun p q => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r p => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hR_ortho : ∀ u₁ u₂ : Plane, inner ℝ (R u₁) (R u₂) = inner ℝ u₁ u₂ := by
    intro u₁ u₂
    change inner ℝ (u₁ 0 • e1 + u₁ 1 • e2) (u₂ 0 • e1 + u₂ 1 • e2) = inner ℝ u₁ u₂
    rw [inner_plane, inner_plane]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h12 : e1 0 * e2 0 + e1 1 * e2 1 = 0 := by rw [← inner_plane]; exact he12
    linear_combination (u₁ 0 * u₂ 0) * he1_norm + (u₁ 1 * u₂ 1) * he2_norm +
      (u₁ 0 * u₂ 1 + u₁ 1 * u₂ 0) * h12
  have hw_eq : w = fun j => w 0 + L • R ((![mkPt 0 0, mkPt 1 0, mkPt x0 y] : Fin 3 → Plane) j) := by
    funext j
    fin_cases j
    · change w 0 = w 0 + L • ((mkPt 0 0) 0 • e1 + (mkPt 0 0) 1 • e2)
      rw [mkPt_zero, mkPt_one, zero_smul, zero_smul, add_zero, smul_zero, add_zero]
    · change w 1 = w 0 + L • ((mkPt 1 0) 0 • e1 + (mkPt 1 0) 1 • e2)
      rw [mkPt_zero, mkPt_one, one_smul, zero_smul, add_zero]
      simp only [e1, smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
      abel
    · change w 2 = w 0 + L • ((mkPt x0 y) 0 • e1 + (mkPt x0 y) 1 • e2)
      rw [mkPt_zero, mkPt_one]
      have hdiff : w 2 - w 0 = L • (x0 • e1 + y • e2) := by
        have hstep : w 2 - w 0 = (L * x0) • e1 + (L * y0_raw) • e2_raw := by
          apply plane_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x0, y0_raw, e2_raw,
              mkPt_zero, mkPt_one, inner_plane]
            have hL1 : L * (L⁻¹ * ((w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1)) =
                (w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1 := by field_simp [hL_pos.ne']
            have hL2 : L * (L⁻¹ * ((w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0)) =
                (w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0 := by field_simp [hL_pos.ne']
            rw [hL1, hL2]
            linear_combination (w 2 - w 0) 0 * he1_norm.symm
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x0, y0_raw, e2_raw,
              mkPt_zero, mkPt_one, inner_plane]
            have hL1 : L * (L⁻¹ * ((w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1)) =
                (w 2 - w 0) 0 * e1 0 + (w 2 - w 0) 1 * e1 1 := by field_simp [hL_pos.ne']
            have hL2 : L * (L⁻¹ * ((w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0)) =
                (w 2 - w 0) 0 * (-e1 1) + (w 2 - w 0) 1 * e1 0 := by field_simp [hL_pos.ne']
            rw [hL1, hL2]
            linear_combination (w 2 - w 0) 1 * he1_norm.symm
        rw [hstep, smul_add]
        congr 1
        · exact (smul_smul L x0 e1).symm
        · change (L * y0_raw) • e2_raw = L • ((sgn * y0_raw) • (sgn • e2_raw))
          rw [smul_smul, smul_smul]
          congr 1
          linear_combination L * y0_raw * hsgn_sq.symm
      rw [← hdiff]; abel
  -- Check bounds on x0 from longest side: x0^2 + y^2 ≤ 1 and (1 - x0)^2 + y^2 ≤ 1
  have hsq1 : x0 ^ 2 + y ^ 2 ≤ 1 := by
    have hnorm_eq : ‖w 2 - w 0‖ ^ 2 = L ^ 2 * (x0 ^ 2 + y ^ 2) := by
      have h20 : w 2 - w 0 = L • R (mkPt x0 y) := by
        have h2 := congrFun hw_eq 2
        change w 2 = w 0 + L • R (mkPt x0 y) at h2
        rw [h2]; abel
      rw [h20, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, hR_ortho,
        inner_plane, mkPt_zero, mkPt_one]
      simp only [conj_trivial]; ring
    have hle2 : ‖w 2 - w 0‖ ^ 2 ≤ L ^ 2 := by nlinarith [hlong1, norm_nonneg (w 2 - w 0)]
    nlinarith [sq_pos_of_pos hL_pos]
  have hsq2 : (1 - x0) ^ 2 + y ^ 2 ≤ 1 := by
    have hnorm_eq : ‖w 2 - w 1‖ ^ 2 = L ^ 2 * ((1 - x0) ^ 2 + y ^ 2) := by
      have h21 : w 2 - w 1 = L • R (mkPt x0 y - mkPt 1 0) := by
        have h2 := congrFun hw_eq 2
        have h1 := congrFun hw_eq 1
        change w 2 = w 0 + L • R (mkPt x0 y) at h2
        change w 1 = w 0 + L • R (mkPt 1 0) at h1
        rw [h2, h1, map_sub, smul_sub]; abel
      rw [h21, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, hR_ortho,
        inner_plane]
      simp only [PiLp.sub_apply, mkPt_zero, mkPt_one, conj_trivial]; ring
    have hle2 : ‖w 2 - w 1‖ ^ 2 ≤ L ^ 2 := by nlinarith [hlong2, norm_nonneg (w 2 - w 1)]
    nlinarith [sq_pos_of_pos hL_pos]
  have hx0_pos : 0 < x0 := by nlinarith
  have hx0_lt1 : x0 < 1 := by nlinarith
  -- Step 2: reduce w to canonical ![mkPt 0 0, mkPt 1 0, mkPt x0 y]
  rw [hw_eq]
  apply hasPeriodic_of_sim (w 0) hL_pos R hR_ortho
  -- Step 3: reflect horizontally if x0 > 1/2 so 0 < x ≤ 1/2
  have hcanon : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      HasPeriodicBilliardPath ![mkPt 0 0, mkPt 1 0, mkPt x y] := by
    intro x hx_pos hx_half
    by_cases hnonac : x ^ 2 + y ^ 2 ≤ x
    · exact hcore x y hx_pos hx_half hy_pos hnonac
    · exact fagnano_acute x y hx_pos (by linarith) hy_pos (not_le.mp hnonac)
  by_cases hx_half : x0 ≤ 1 / 2
  · exact hcanon x0 hx0_pos hx_half
  · let τ01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    apply hasPeriodic_of_perm τ01
    let RefX : Plane →ₗ[ℝ] Plane :=
      { toFun := fun p => mkPt (-p 0) (p 1)
        map_add' := fun p q => by apply plane_ext <;> simp [mkPt] <;> ring
        map_smul' := fun r p => by apply plane_ext <;> simp [mkPt] }
    have hRefX_ortho : ∀ u₁ u₂ : Plane, inner ℝ (RefX u₁) (RefX u₂) = inner ℝ u₁ u₂ := by
      intro u₁ u₂
      rw [inner_plane, inner_plane]
      simp [RefX, mkPt_zero, mkPt_one]
    have hmap_eq : ((![mkPt 0 0, mkPt 1 0, mkPt x0 y] : Fin 3 → Plane) ∘ τ01) =
        fun j => mkPt 1 0 + (1 : ℝ) • RefX ((![mkPt 0 0, mkPt 1 0, mkPt (1 - x0) y] : Fin 3 → Plane) j) := by
      funext j
      fin_cases j
      · change mkPt 1 0 = mkPt 1 0 + (1 : ℝ) • RefX (mkPt 0 0)
        apply plane_ext <;> simp [RefX, mkPt_zero, mkPt_one]
      · change mkPt 0 0 = mkPt 1 0 + (1 : ℝ) • RefX (mkPt 1 0)
        apply plane_ext <;> simp [RefX, mkPt_zero, mkPt_one]
      · change mkPt x0 y = mkPt 1 0 + (1 : ℝ) • RefX (mkPt (1 - x0) y)
        apply plane_ext <;> simp [RefX, mkPt_zero, mkPt_one]
    rw [hmap_eq]
    exact hasPeriodic_of_sim (mkPt 1 0) zero_lt_one RefX hRefX_ortho
      (hcanon (1 - x0) (by linarith) (by linarith))
