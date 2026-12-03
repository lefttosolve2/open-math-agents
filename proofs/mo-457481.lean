import OMAStatements.S_mo_457481

namespace OMA.P_mo_457481

open OMA.S_mo_457481

/-- Euclidean norm squared on `Plane = ℝ × ℝ`. -/
private def sqNorm (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Rotation of a vector in `ℝ × ℝ` by angle `θ`. -/
private noncomputable def rotVec (θ : ℝ) (v : Plane) : Plane :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

private lemma sqNorm_rotVec (θ : ℝ) (v : Plane) : sqNorm (rotVec θ v) = sqNorm v := by
  dsimp only [sqNorm, rotVec]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * hcs

private lemma rotVec_add (θ₁ θ₂ : ℝ) (v : Plane) :
    rotVec θ₁ (rotVec θ₂ v) = rotVec (θ₁ + θ₂) v := by
  ext <;> dsimp only [rotVec] <;> rw [Real.cos_add, Real.sin_add] <;> ring

private lemma rotVec_zero (v : Plane) : rotVec 0 v = v := by
  ext <;> simp [rotVec]

private lemma rotVec_pi (v : Plane) : rotVec Real.pi v = (-v.1, -v.2) := by
  ext <;> simp [rotVec, Real.cos_pi, Real.sin_pi]

/-- Radial angle taper: `π` on `sqNorm ≤ r₁²`, `0` on `sqNorm ≥ r₂²`, continuous everywhere. -/
private noncomputable def angleFun (r₁ r₂ : ℝ) (s : ℝ) : ℝ :=
  Real.pi * max 0 (min 1 ((r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2)))

private lemma continuous_angleFun (r₁ r₂ : ℝ) : Continuous (angleFun r₁ r₂) := by
  unfold angleFun; fun_prop

private lemma angleFun_of_le {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hs : s ≤ r₁ ^ 2) :
    angleFun r₁ r₂ s = Real.pi := by
  dsimp only [angleFun]
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hge1 : 1 ≤ (r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2) := by
    rw [one_le_div hden]; linarith
  rw [min_eq_left hge1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), mul_one]

private lemma angleFun_of_ge {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hs : r₂ ^ 2 ≤ s) :
    angleFun r₁ r₂ s = 0 := by
  dsimp only [angleFun]
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hle0 : (r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
  have hmin : min 1 ((r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2)) = (r₂ ^ 2 - s) / (r₂ ^ 2 - r₁ ^ 2) :=
    min_eq_right (le_trans hle0 (by norm_num))
  rw [hmin, max_eq_left hle0, mul_zero]

/-- Tapered radial rotation homeomorphism of `ℝ × ℝ` centered at `c`,
rotating by `π` on `{x | sqNorm (x - c) ≤ r₁²}` and fixing `{x | sqNorm (x - c) ≥ r₂²}`! -/
private noncomputable def rotBump (c : Plane) (r₁ r₂ : ℝ) : Plane ≃ₜ Plane where
  toFun x := c + rotVec (angleFun r₁ r₂ (sqNorm (x - c))) (x - c)
  invFun x := c + rotVec (-angleFun r₁ r₂ (sqNorm (x - c))) (x - c)
  left_inv x := by
    dsimp only
    have hsub : (c + rotVec (angleFun r₁ r₂ (sqNorm (x - c))) (x - c)) - c =
        rotVec (angleFun r₁ r₂ (sqNorm (x - c))) (x - c) := add_sub_cancel_left c _
    rw [hsub, sqNorm_rotVec, rotVec_add, neg_add_cancel, rotVec_zero, add_sub_cancel]
  right_inv x := by
    dsimp only
    have hsub : (c + rotVec (-angleFun r₁ r₂ (sqNorm (x - c))) (x - c)) - c =
        rotVec (-angleFun r₁ r₂ (sqNorm (x - c))) (x - c) := add_sub_cancel_left c _
    rw [hsub, sqNorm_rotVec, rotVec_add, add_neg_cancel, rotVec_zero, add_sub_cancel]
  continuous_toFun := by
    have hsq : Continuous (fun x : Plane => sqNorm (x - c)) := by
      dsimp only [sqNorm]; fun_prop
    have hang : Continuous (fun x : Plane => angleFun r₁ r₂ (sqNorm (x - c))) :=
      (continuous_angleFun r₁ r₂).comp hsq
    refine continuous_const.add ?_
    dsimp only [rotVec]
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  continuous_invFun := by
    have hsq : Continuous (fun x : Plane => sqNorm (x - c)) := by
      dsimp only [sqNorm]; fun_prop
    have hang : Continuous (fun x : Plane => -angleFun r₁ r₂ (sqNorm (x - c))) :=
      ((continuous_angleFun r₁ r₂).comp hsq).neg
    refine continuous_const.add ?_
    dsimp only [rotVec]
    refine Continuous.prodMk ?_ ?_ <;> fun_prop

private lemma sqNorm_rotBump_sub (c : Plane) (r₁ r₂ : ℝ) (x : Plane) :
    sqNorm (rotBump c r₁ r₂ x - c) = sqNorm (x - c) := by
  change sqNorm (c + rotVec _ (x - c) - c) = sqNorm (x - c)
  rw [add_sub_cancel_left, sqNorm_rotVec]

private lemma rotBump_eq_self_of_ge {c : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {x : Plane} (hx : r₂ ^ 2 ≤ sqNorm (x - c)) :
    rotBump c r₁ r₂ x = x := by
  change c + rotVec (angleFun r₁ r₂ (sqNorm (x - c))) (x - c) = x
  rw [angleFun_of_ge hr₁ h12 hx, rotVec_zero, add_sub_cancel]

private lemma rotBump_ne_of_le_ne {c : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {x : Plane} (hx : sqNorm (x - c) ≤ r₁ ^ 2) (hne : x ≠ c) :
    rotBump c r₁ r₂ x ≠ x := by
  change c + rotVec (angleFun r₁ r₂ (sqNorm (x - c))) (x - c) ≠ x
  rw [angleFun_of_le hr₁ h12 hx, rotVec_pi]
  intro heq
  apply hne
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2
  ext <;> linarith

/-- Equivalence between `sqNorm (x - y)` and the product metric `dist x y` on `Plane = ℝ × ℝ`:
`dist x y ≤ √(sqNorm (x - y))` and `sqNorm (x - y) ≤ 2 * (dist x y)^2`. -/
private lemma sqNorm_le_two_dist_sq (x y : Plane) : sqNorm (x - y) ≤ 2 * dist x y ^ 2 := by
  dsimp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
  have hdef : dist x y = max |x.1 - y.1| |x.2 - y.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |x.1 - y.1| ≤ dist x y := hdef ▸ le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := hdef ▸ le_max_right _ _
  have hs1 : (x.1 - y.1) ^ 2 ≤ dist x y ^ 2 := by
    nlinarith [sq_abs (x.1 - y.1), abs_nonneg (x.1 - y.1), dist_nonneg (x := x) (y := y)]
  have hs2 : (x.2 - y.2) ^ 2 ≤ dist x y ^ 2 := by
    nlinarith [sq_abs (x.2 - y.2), abs_nonneg (x.2 - y.2), dist_nonneg (x := x) (y := y)]
  linarith

private lemma dist_sq_le_sqNorm (x y : Plane) : dist x y ^ 2 ≤ sqNorm (x - y) := by
  dsimp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
  have hdef : dist x y = max |x.1 - y.1| |x.2 - y.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hdef]
  rcases le_total |x.1 - y.1| |x.2 - y.2| with h | h
  · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg (x.1 - y.1)]
  · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg (x.2 - y.2)]

/-- For any closed set `S ⊆ Plane` and `x ∉ S`, there is `ε > 0` such that
`sqNorm (y - x) ≥ ε²` for all `y ∈ S`. -/
private lemma exists_sqNorm_sep {S : Set Plane} (hS : IsClosed S) {x : Plane} (hx : x ∉ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, ε ^ 2 ≤ sqNorm (y - x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hx
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hge : ε ≤ dist y x := by
    by_contra hlt
    push_neg at hlt
    exact hball (Metric.mem_ball.mpr hlt) hy
  calc ε ^ 2 ≤ dist y x ^ 2 := by nlinarith [dist_nonneg (x := y) (y := x)]
    _ ≤ sqNorm (y - x) := dist_sq_le_sqNorm y x

/-- Triangle inequality for `sqNorm`: if `sqNorm (a - b) ≤ ρ₁²` and `sqNorm (b - c) ≥ ρ₂²`
with `0 ≤ ρ₁ ≤ ρ₂`, wait: simpler, use `√sqNorm` or just `(a₁ + b₁)² + (a₂ + b₂)² ≤ 2 (sqNorm a + sqNorm b)`! -/
private lemma sqNorm_add_le (a b : Plane) : sqNorm (a + b) ≤ 2 * (sqNorm a + sqNorm b) := by
  dsimp only [sqNorm]
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]

theorem solution : ∀ U : Subgroup OriginGroup, galoisClosure U = U →
    sInf {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} = ⊥ := by
  intro U hUclosed
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hgne
  -- Let F = fixedPoints U Plane; F is closed and 0 ∈ F!
  let F : Set Plane := MulAction.fixedPoints U Plane
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ u : U, {x : Plane | u.1.1 x = x} := by
      ext x
      simp only [F, MulAction.mem_fixedPoints, Set.mem_iInter, Set.mem_setOf_eq]
      rfl
    rw [heq]
    exact isClosed_iInter fun u => isClosed_eq u.1.1.continuous continuous_id
  have h0F : (0 : Plane) ∈ F := fun u => u.1.2
  -- Since g ≠ 1, there is p : Plane with g.1 p ≠ p!
  have hex_p : ∃ p : Plane, g.1 p ≠ p := by
    by_contra hall
    push_neg at hall
    apply hgne
    apply Subtype.ext
    apply Homeomorph.ext
    exact hall
  obtain ⟨p, hgp⟩ := hex_p
  -- Since g ∈ sInf ... ≤ U, p ∉ F!
  have hgU : g ∈ U := by
    have hUmem : U ∈ {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} := ⟨le_rfl, hUclosed⟩
    exact (Subgroup.mem_sInf.mp hg) U hUmem
  have hp_notF : p ∉ F := by
    intro hpF
    exact hgp (hpF ⟨g, hgU⟩)
  -- Pick r > 0 so that closed disk D₁ = {x | sqNorm (x - p) ≤ r²} is disjoint from F and from {g p},
  -- AND the doubled disk {x | sqNorm (x - p) ≤ (2r)²} is disjoint from F!
  obtain ⟨εF, hεF, hsepF⟩ := exists_sqNorm_sep hF_closed hp_notF
  have hgp_pos : 0 < sqNorm (g.1 p - p) := by
    dsimp only [sqNorm]
    have hne : g.1 p - p ≠ 0 := sub_ne_zero.mpr hgp
    by_contra hle
    push_neg at hle
    have h1 : (g.1 p - p).1 = 0 := by nlinarith [sq_nonneg (g.1 p - p).1, sq_nonneg (g.1 p - p).2]
    have h2 : (g.1 p - p).2 = 0 := by nlinarith [sq_nonneg (g.1 p - p).1, sq_nonneg (g.1 p - p).2]
    exact hne (Prod.ext h1 h2)
  let r : ℝ := min (εF / 4) (Real.sqrt (sqNorm (g.1 p - p)) / 2)
  have hrpos : 0 < r := lt_min (by positivity) (by positivity)
  have h2r_le_F : ∀ y ∈ F, (2 * r) ^ 2 ≤ sqNorm (y - p) := by
    intro y hy
    have h1 : 2 * r ≤ εF := by
      have : r ≤ εF / 4 := min_le_left _ _
      linarith
    calc (2 * r) ^ 2 ≤ εF ^ 2 := by nlinarith
      _ ≤ sqNorm (y - p) := hsepF y hy
  have hr_lt_gp : r ^ 2 < sqNorm (g.1 p - p) := by
    have h1 : r ≤ Real.sqrt (sqNorm (g.1 p - p)) / 2 := min_le_right _ _
    have hsq : Real.sqrt (sqNorm (g.1 p - p)) ^ 2 = sqNorm (g.1 p - p) :=
      Real.sq_sqrt (le_of_lt hgp_pos)
    nlinarith [Real.sqrt_nonneg (sqNorm (g.1 p - p))]
  -- Define D₁ = {x : Plane | sqNorm (x - p) ≤ r²} and V = {h ∈ U | ∀ x, x ∈ D₁ ↔ h.1 x ∈ D₁}!
  let D₁ : Set Plane := {x : Plane | sqNorm (x - p) ≤ r ^ 2}
  have hD₁_closed : IsClosed D₁ :=
    isClosed_le (by dsimp only [sqNorm]; fun_prop) continuous_const
  let V : Subgroup OriginGroup :=
    { carrier := {h : OriginGroup | h ∈ U ∧ ∀ x : Plane, h.1 x ∈ D₁ ↔ x ∈ D₁}
      mul_mem' := by
        rintro a b ⟨haU, haD⟩ ⟨hbU, hbD⟩
        exact ⟨U.mul_mem haU hbU, fun x => (haD (b.1 x)).trans (hbD x)⟩
      one_mem' := ⟨U.one_mem, fun _ => Iff.rfl⟩
      inv_mem' := by
        rintro a ⟨haU, haD⟩
        refine ⟨U.inv_mem haU, fun x => ?_⟩
        have h := haD (a.1.symm x)
        simpa using h.symm }
  have hVU : V ≤ U := fun _ hh => hh.1
  -- Helper: any rotBump c r₁ r₂ whose outer disk is disjoint from F belongs to U!
  have hrot_mem_U : ∀ (c : Plane) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
      (∀ y ∈ F, r₂ ^ 2 ≤ sqNorm (y - c)) →
      ∃ h : OriginGroup, h.1 = rotBump c r₁ r₂ ∧ h ∈ U := by
    intro c r₁ r₂ hr₁ h12 hdisj
    have hfix0 : rotBump c r₁ r₂ 0 = 0 := rotBump_eq_self_of_ge hr₁ h12 (hdisj 0 h0F)
    let h : OriginGroup := ⟨rotBump c r₁ r₂, hfix0⟩
    have hhU : h ∈ U := by
      rw [← hUclosed]
      rintro ⟨y, hy⟩
      exact rotBump_eq_self_of_ge hr₁ h12 (hdisj y hy)
    exact ⟨h, rfl, hhU⟩
  -- Show fixedPoints V Plane = F (so galoisClosure V = galoisClosure U = U)!
  have hfixV : MulAction.fixedPoints V Plane = F := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hxF
      -- Find h ∈ V moving x, contradicting hx!
      by_cases hxD : x ∈ D₁
      · by_cases hxp : x = p
        · -- Case x = p: use rotBump centered at c = p + (r/4, 0) with radii (r/4, r/2)!
          let c : Plane := p + (r / 4, 0)
          have hdisjF : ∀ y ∈ F, (r / 2) ^ 2 ≤ sqNorm (y - c) := by
            intro y hy
            have h1 := h2r_le_F y hy
            have hdiff : y - p = (y - c) + (r / 4, 0) := by dsimp only [c]; abel
            have htri := sqNorm_add_le (y - c) (r / 4, 0)
            rw [← hdiff] at htri
            have hrc : sqNorm (r / 4, (0 : ℝ)) = r ^ 2 / 16 := by dsimp only [sqNorm]; ring
            rw [hrc] at htri
            nlinarith
          obtain ⟨h, hh_eq, hhU⟩ := hrot_mem_U c (r / 4) (r / 2) (by positivity) (by linarith) hdisjF
          have hhV : h ∈ V := by
            refine ⟨hhU, fun z => ?_⟩
            -- Outside sqNorm (z - c) ≥ (r/2)², h fixes z; inside, both z and h z lie in D₁!
            by_cases hz : (r / 2) ^ 2 ≤ sqNorm (z - c)
            · have hfixz : h.1 z = z := by
                rw [hh_eq]; exact rotBump_eq_self_of_ge (by positivity) (by linarith) hz
              rw [hfixz]
            · push_neg at hz
              have hzin : z ∈ D₁ := by
                have hdiff : z - p = (z - c) + (r / 4, 0) := by dsimp only [c]; abel
                have htri := sqNorm_add_le (z - c) (r / 4, 0)
                rw [← hdiff] at htri
                have hrc : sqNorm (r / 4, (0 : ℝ)) = r ^ 2 / 16 := by dsimp only [sqNorm]; ring
                rw [hrc] at htri
                change sqNorm (z - p) ≤ r ^ 2
                nlinarith
              have hhz_in : h.1 z ∈ D₁ := by
                have hsq_hz : sqNorm (h.1 z - c) = sqNorm (z - c) := by
                  rw [hh_eq]; exact sqNorm_rotBump_sub c (r / 4) (r / 2) z
                have hdiff : h.1 z - p = (h.1 z - c) + (r / 4, 0) := by dsimp only [c]; abel
                have htri := sqNorm_add_le (h.1 z - c) (r / 4, 0)
                rw [← hdiff, hsq_hz] at htri
                have hrc : sqNorm (r / 4, (0 : ℝ)) = r ^ 2 / 16 := by dsimp only [sqNorm]; ring
                rw [hrc] at htri
                change sqNorm (h.1 z - p) ≤ r ^ 2
                nlinarith
              exact ⟨fun _ => hzin, fun _ => hhz_in⟩
          have hmove : h.1 p ≠ p := by
            rw [hh_eq]
            apply rotBump_ne_of_le_ne (by positivity) (by linarith)
            · have : p - c = (- (r / 4), 0) := by
                ext <;> simp only [c, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
              rw [this]; dsimp only [sqNorm]; nlinarith
            · intro hpc
              have := congrArg Prod.fst hpc
              simp only [c, Prod.fst_add] at this
              linarith
          exact hmove (hxp ▸ hx ⟨h, hhV⟩)
        · -- Case x ∈ D₁, x ≠ p: use rotBump p r (2*r)!
          obtain ⟨h, hh_eq, hhU⟩ := hrot_mem_U p r (2 * r) hrpos (by linarith) h2r_le_F
          have hhV : h ∈ V := by
            refine ⟨hhU, fun z => ?_⟩
            change sqNorm (h.1 z - p) ≤ r ^ 2 ↔ sqNorm (z - p) ≤ r ^ 2
            rw [hh_eq, sqNorm_rotBump_sub]
          have hmove : h.1 x ≠ x := by
            rw [hh_eq]
            exact rotBump_ne_of_le_ne hrpos (by linarith) hxD hxp
          exact hmove (hx ⟨h, hhV⟩)
      · -- Case x ∉ F ∪ D₁: F ∪ D₁ is closed, so separate x by ε > 0 and rotate around c = x + (ε/4, 0)!
        have hFD_closed : IsClosed (F ∪ D₁) := hF_closed.union hD₁_closed
        have hxFD : x ∉ F ∪ D₁ := fun h => h.elim hxF hxD
        obtain ⟨ε, hε, hsepFD⟩ := exists_sqNorm_sep hFD_closed hxFD
        let c : Plane := x + (ε / 4, 0)
        have hdisjFD : ∀ y ∈ F ∪ D₁, (ε / 2) ^ 2 ≤ sqNorm (y - c) := by
          intro y hy
          have h1 := hsepFD y hy
          have hdiff : y - x = (y - c) + (ε / 4, 0) := by dsimp only [c]; abel
          have htri := sqNorm_add_le (y - c) (ε / 4, 0)
          rw [← hdiff] at htri
          have hrc : sqNorm (ε / 4, (0 : ℝ)) = ε ^ 2 / 16 := by dsimp only [sqNorm]; ring
          rw [hrc] at htri
          nlinarith
        obtain ⟨h, hh_eq, hhU⟩ := hrot_mem_U c (ε / 4) (ε / 2) (by positivity) (by linarith)
          (fun y hy => hdisjFD y (Or.inl hy))
        have hhV : h ∈ V := by
          refine ⟨hhU, fun z => ?_⟩
          constructor
          · intro hhz
            by_contra hz
            -- If z ∉ D₁, could h z ∈ D₁? No, h maps D₁ onto D₁ because h fixes D₁ pointwise,
            -- so h.symm (h z) = h z ∈ D₁, contradiction!
            have hfix_hz : h.1 (h.1 z) = h.1 z := by
              have hhz' : rotBump c (ε / 4) (ε / 2) z ∈ D₁ := hh_eq ▸ hhz
              rw [hh_eq]
              exact rotBump_eq_self_of_ge (by positivity) (by linarith) (hdisjFD _ (Or.inr hhz'))
            have heq : h.1 z = z := h.1.injective hfix_hz
            exact hz (heq ▸ hhz)
          · intro hz
            have hfix_z : h.1 z = z := by
              rw [hh_eq]
              exact rotBump_eq_self_of_ge (by positivity) (by linarith) (hdisjFD z (Or.inr hz))
            rwa [hfix_z]
        have hmove : h.1 x ≠ x := by
          rw [hh_eq]
          apply rotBump_ne_of_le_ne (by positivity) (by linarith)
          · have : x - c = (-(ε / 4), 0) := by
              ext <;> simp only [c, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
            rw [this]; dsimp only [sqNorm]; nlinarith
          · intro hxc
            have := congrArg Prod.fst hxc
            simp only [c, Prod.fst_add] at this
            linarith
        exact hmove (hx ⟨h, hhV⟩)
    · intro x hxF ⟨v, hvV⟩
      exact hxF ⟨v, hVU hvV⟩
  have hVclos : galoisClosure V = U := by
    unfold galoisClosure
    rw [hfixV]
    exact hUclosed
  have hgV : g ∈ V := (Subgroup.mem_sInf.mp hg) V ⟨hVU, hVclos⟩
  have hpD₁ : p ∈ D₁ := by
    change sqNorm (p - p) ≤ r ^ 2
    simp [sqNorm]; positivity
  have hgpD₁ : g.1 p ∈ D₁ := (hgV.2 p).mpr hpD₁
  change sqNorm (g.1 p - p) ≤ r ^ 2 at hgpD₁
  linarith

end OMA.P_mo_457481

theorem OMA.solution : type_of% @OMA.S_mo_457481.main :=
  OMA.P_mo_457481.solution
