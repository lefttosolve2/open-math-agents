import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R1.H4.R1
-- Credit: @joffewilliam
-- A centre z lies on at most |X| listed lines, and at most one centre z attains this: two such
-- centres would give two matchings from X to Y, and comparing the ratios (coordinate along z z')
-- over (coordinate across z z') on one side of that line gives a positive sum equal to a
-- nonpositive one.

open Finset EuclideanGeometry
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1.H1 := by
  intro X Y Z A hXne hXY hXZ hYZ hline hX hY hZ hbtw
  have hXZ' : ∀ x ∈ X, ∀ z ∈ Z, x ≠ z := fun x hx z hz h =>
    Finset.disjoint_left.1 hXZ hx (h ▸ hz)
  have hYZ' : ∀ y ∈ Y, ∀ z ∈ Z, y ≠ z := fun y hy z hz h =>
    Finset.disjoint_left.1 hYZ hy (h ▸ hz)
  have same : ∀ L ∈ A, ∀ M ∈ A, ∀ p q : ℝ², p ≠ q → p ∈ L → q ∈ L → p ∈ M → q ∈ M → L = M := by
    intro L hL M hM p q hpq a b c d
    exact (hline L hL p a q b hpq).symm.trans (hline M hM p c q d hpq)
  have uniq : ∀ (W : Finset ℝ²), (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 1) →
      ∀ L ∈ A, ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p = q := by
    intro W h L hL p hp q hq a b
    have h1 := Finset.card_le_one.1 (h L hL).le
    exact h1 p (Finset.mem_filter.2 ⟨hp, a⟩) q (Finset.mem_filter.2 ⟨hq, b⟩)
  have pick : ∀ (W : Finset ℝ²), (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 1) →
      ∀ L ∈ A, ∃ p ∈ W, p ∈ L := by
    intro W h L hL
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < (W.filter (fun p => p ∈ L)).card by
      rw [h L hL]
      exact Nat.one_pos)
    exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
  -- the lines through a centre meet X, and Y, injectively
  have inj : ∀ (W : Finset ℝ²), (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 1) →
      ∀ z : ℝ², (∀ w ∈ W, w ≠ z) →
      ∃ g : AffineSubspace ℝ ℝ² → ℝ²,
        (∀ L ∈ A.filter (fun L => z ∈ L), g L ∈ W ∧ g L ∈ L) ∧
        Set.InjOn g (A.filter (fun L => z ∈ L) : Set (AffineSubspace ℝ ℝ²)) := by
    intro W h z hz
    have ex : ∀ L : AffineSubspace ℝ ℝ², ∃ p : ℝ²,
        L ∈ A.filter (fun L => z ∈ L) → p ∈ W ∧ p ∈ L := by
      intro L
      by_cases hL : L ∈ A.filter (fun L => z ∈ L)
      · obtain ⟨p, hp, hpL⟩ := pick W h L (Finset.mem_filter.1 hL).1
        exact ⟨p, fun _ => ⟨hp, hpL⟩⟩
      · exact ⟨z, fun h => absurd h hL⟩
    choose g hg using ex
    refine ⟨g, hg, fun L hL M hM e => ?_⟩
    have hL' := Finset.mem_coe.1 hL
    have hM' := Finset.mem_coe.1 hM
    obtain ⟨hLA, hzL⟩ := Finset.mem_filter.1 hL'
    obtain ⟨hMA, hzM⟩ := Finset.mem_filter.1 hM'
    exact same L hLA M hMA (g L) z (hz _ (hg L hL').1) (hg L hL').2 hzL
      (by rw [e]; exact (hg M hM').2) hzM
  have deg : ∀ z ∈ Z, (A.filter (fun L => z ∈ L)).card ≤ X.card := by
    intro z hz
    obtain ⟨g, hg, hinj⟩ := inj X hX z (fun x hx => hXZ' x hx z hz)
    exact Finset.card_le_card_of_injOn g (fun L hL => (hg L hL).1) hinj
  have full : ∀ z ∈ Z, (A.filter (fun L => z ∈ L)).card = X.card →
      (∀ x ∈ X, ∃ L ∈ A, z ∈ L ∧ x ∈ L) ∧ (∀ y ∈ Y, ∃ L ∈ A, z ∈ L ∧ y ∈ L) := by
    intro z hz hfull
    have cover : ∀ (W : Finset ℝ²), (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 1) →
        (∀ w ∈ W, w ≠ z) → W.card = X.card → ∀ w ∈ W, ∃ L ∈ A, z ∈ L ∧ w ∈ L := by
      intro W h hne hW w hw
      obtain ⟨g, hg, hinj⟩ := inj W h z hne
      have hsub : (A.filter (fun L => z ∈ L)).image g ⊆ W := by
        intro p hp
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hp
        exact (hg L hL).1
      have heq : (A.filter (fun L => z ∈ L)).image g = W :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injOn hinj, hfull, hW])
      rw [← heq] at hw
      obtain ⟨L, hL, e⟩ := Finset.mem_image.1 hw
      obtain ⟨hLA, hzL⟩ := Finset.mem_filter.1 hL
      exact ⟨L, hLA, hzL, e ▸ (hg L hL).2⟩
    exact ⟨cover X hX (fun x hx => hXZ' x hx z hz) rfl,
      cover Y hY (fun y hy => hYZ' y hy z hz) hXY.symm⟩
  have two : ∀ z ∈ Z, ∀ z' ∈ Z, (A.filter (fun L => z ∈ L)).card = X.card →
      (A.filter (fun L => z' ∈ L)).card = X.card → z = z' := by
    intro z hz z' hz' f1 f2
    by_contra hzz
    obtain ⟨cx, cy⟩ := full z hz f1
    obtain ⟨cx', _⟩ := full z' hz' f2
    obtain ⟨x0, hx0⟩ := hXne
    obtain ⟨w0, hw0⟩ : ∃ w : ℝ, w = z' 0 - z 0 := ⟨_, rfl⟩
    obtain ⟨w1, hw1⟩ : ∃ w : ℝ, w = z' 1 - z 1 := ⟨_, rfl⟩
    obtain ⟨cr, hcr⟩ : ∃ cr : ℝ² → ℝ, ∀ p, cr p = w0 * (p 1 - z 1) - w1 * (p 0 - z 0) :=
      ⟨fun p => w0 * (p 1 - z 1) - w1 * (p 0 - z 0), fun _ => rfl⟩
    obtain ⟨al, hal⟩ : ∃ al : ℝ² → ℝ, ∀ p, al p = w0 * (p 0 - z 0) + w1 * (p 1 - z 1) :=
      ⟨fun p => w0 * (p 0 - z 0) + w1 * (p 1 - z 1), fun _ => rfl⟩
    -- no point of X or Y lies on the line z z'
    have off : ∀ p : ℝ², p ≠ z → (∃ L ∈ A, z ∈ L ∧ p ∈ L) → cr p ≠ 0 := by
      intro p hpz ⟨L, hL, hzL, hpL⟩ h0
      rw [hcr] at h0
      obtain ⟨k, hk⟩ : ∃ k : Fin 2, p k - z k ≠ 0 := by
        by_contra hc
        apply hpz
        ext i
        have : p i - z i = 0 := by
          by_contra h
          exact hc ⟨i, h⟩
        linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (z' k - z k) / (p k - z k) := ⟨_, rfl⟩
      have htk : t * (p k - z k) = z' k - z k := by
        rw [ht]
        exact div_mul_cancel₀ _ hk
      have all : ∀ i : Fin 2, z' i - z i = t * (p i - z i) := by
        intro i
        have hcross : (z' i - z i) * (p k - z k) = (z' k - z k) * (p i - z i) := by
          have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
          rw [hw0, hw1] at h0
          rcases two i with hi | hi <;> rcases two k with hk' | hk' <;> rw [hi, hk'] <;>
            first
              | ring1
              | linear_combination h0
              | linear_combination (-1 : ℝ) * h0
        apply mul_right_cancel₀ hk
        rw [hcross, ← htk]
        ring
      have hz'L : z' ∈ L := by
        have e : t • (p -ᵥ z) +ᵥ z = z' := by
          ext i
          have := all i
          simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]
          linarith
        rw [← e]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (L.direction.smul_mem _ (L.vsub_mem_direction hpL hzL)) hzL
      exact hzz (uniq Z hZ L hL z hz z' hz' hzL hz'L)
    -- orient so that x0 is on the positive side
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = cr x0 := ⟨_, rfl⟩
    have hκ0 : κ ≠ 0 := hκ ▸ off x0 (hXZ' x0 hx0 z hz) (cx x0 hx0)
    obtain ⟨h, hh⟩ : ∃ h : ℝ² → ℝ, ∀ p, h p = κ * cr p := ⟨fun p => κ * cr p, fun _ => rfl⟩
    have hX0 : ∀ x ∈ X, h x ≠ 0 := fun x hx => by
      rw [hh]
      exact mul_ne_zero hκ0 (off x (hXZ' x hx z hz) (cx x hx))
    have hY0 : ∀ y ∈ Y, h y ≠ 0 := fun y hy => by
      rw [hh]
      exact mul_ne_zero hκ0 (off y (hYZ' y hy z hz) (cy y hy))
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = w0 * w0 + w1 * w1 := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      have : w0 ≠ 0 ∨ w1 ≠ 0 := by
        by_contra hcon
        obtain ⟨a, b⟩ := not_or.1 hcon
        apply hzz
        ext i
        have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        rcases two i with hi | hi <;> rw [hi]
        · have := not_not.1 a
          linarith
        · have := not_not.1 b
          linarith
      rw [hc]
      rcases this with k | k
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 k) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 k)
    -- the matching of a full centre, with its coordinate relation
    have matching : ∀ v ∈ Z, (∀ x ∈ X, ∃ L ∈ A, v ∈ L ∧ x ∈ L) →
        ∃ σ : ℝ² → ℝ², (∀ x ∈ X, σ x ∈ Y) ∧ Set.InjOn σ (X : Set ℝ²) ∧
          ∀ x ∈ X, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
            (1 - t) * h x + t * h (σ x) = h v ∧ (1 - t) * al x + t * al (σ x) = al v := by
      intro v hv cov
      have ex : ∀ x : ℝ², ∃ y : ℝ², x ∈ X → y ∈ Y ∧ ∃ L ∈ A, v ∈ L ∧ x ∈ L ∧ y ∈ L := by
        intro x
        by_cases hx : x ∈ X
        · obtain ⟨L, hL, hvL, hxL⟩ := cov x hx
          obtain ⟨y, hy, hyL⟩ := pick Y hY L hL
          exact ⟨y, fun _ => ⟨hy, L, hL, hvL, hxL, hyL⟩⟩
        · exact ⟨x, fun h => absurd h hx⟩
      choose σ hσ using ex
      refine ⟨σ, fun x hx => (hσ x hx).1, ?_, fun x hx => ?_⟩
      · intro a ha b hb e
        have ha' := Finset.mem_coe.1 ha
        have hb' := Finset.mem_coe.1 hb
        obtain ⟨ya, L, hL, hvL, haL, hyL⟩ := hσ a ha'
        obtain ⟨_, M, hM, hvM, hbM, hyM⟩ := hσ b hb'
        have eq : L = M := same L hL M hM (σ a) v (hYZ' _ ya v hv) hyL hvL
          (by rw [e]; exact hyM) hvM
        exact uniq X hX L hL a ha' b hb' haL (eq ▸ hbM)
      · obtain ⟨hy, L, hL, hvL, hxL, hyL⟩ := hσ x hx
        have hb := hbtw L hL x hx (σ x) hy v hv hxL hyL hvL
        obtain ⟨t, ⟨t0, t1⟩, et⟩ := hb
        have co : ∀ i : Fin 2, (1 - t) * x i + t * (σ x) i = v i := by
          intro i
          have q := congrArg (fun u : ℝ² => u i) et
          simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul] at q
          exact q
        have tne0 : t ≠ 0 := by
          intro h0
          apply hXZ' x hx v hv
          ext i
          have := co i
          rw [h0] at this
          linarith
        have tne1 : t ≠ 1 := by
          intro h1
          apply hYZ' (σ x) hy v hv
          ext i
          have := co i
          rw [h1] at this
          linarith
        refine ⟨t, lt_of_le_of_ne t0 tne0.symm, lt_of_le_of_ne t1 tne1, ?_, ?_⟩
        · rw [hh, hh, hh, hcr, hcr, hcr, ← co 0, ← co 1]
          ring
        · rw [hal, hal, hal, ← co 0, ← co 1]
          ring
    obtain ⟨σ, sY, sinj, srel⟩ := matching z hz cx
    obtain ⟨τ, tY, tinj, trel⟩ := matching z' hz' cx'
    have hz0 : h z = 0 := by
      rw [hh, hcr]
      ring
    have haz : al z = 0 := by
      rw [hal]
      ring
    have hz'0 : h z' = 0 := by
      rw [hh, hcr, ← hw0, ← hw1]
      ring
    have haz' : al z' = c := by
      rw [hal, ← hw0, ← hw1, hc]
    set Xp := X.filter (fun x => 0 < h x) with hXp
    set Yn := Y.filter (fun y => h y < 0) with hYn
    have transfer : ∀ μ : ℝ² → ℝ², (∀ x ∈ X, μ x ∈ Y) → Set.InjOn μ (X : Set ℝ²) →
        (∀ x ∈ X, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * h x + t * h (μ x) = 0) →
        ∀ F : ℝ² → ℝ, ∑ x ∈ Xp, F (μ x) = ∑ y ∈ Yn, F y := by
      intro μ mY minj mrel F
      have sign : ∀ x ∈ X, (0 < h x → h (μ x) < 0) ∧ (h x < 0 → 0 < h (μ x)) := by
        intro x hx
        obtain ⟨t, t0, t1, e⟩ := mrel x hx
        constructor
        · intro p
          have a := mul_pos (sub_pos.2 t1) p
          have b : t * h (μ x) < 0 := by linarith
          by_contra hcon
          exact absurd b (not_lt.2 (mul_nonneg t0.le (not_lt.1 hcon)))
        · intro p
          have a := mul_neg_of_pos_of_neg (sub_pos.2 t1) p
          have b : 0 < t * h (μ x) := by linarith
          exact pos_of_mul_pos_right b t0.le
      have himg : X.image μ = Y := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact mY x hx
        · rw [Finset.card_image_of_injOn minj, hXY]
      have heq : Xp.image μ = Yn := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hxX, hp⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨mY x hxX, (sign x hxX).1 hp⟩
        · intro hy
          obtain ⟨hyY, hn⟩ := Finset.mem_filter.1 hy
          rw [← himg] at hyY
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hyY
          refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, e⟩
          rcases lt_or_gt_of_ne (hX0 x hx) with neg | pos
          · have := (sign x hx).2 neg
            rw [e] at this
            exact absurd this (not_lt.2 hn.le)
          · exact pos
      rw [← heq, Finset.sum_image]
      intro a ha b hb e
      exact minj (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1)
        (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1) e
    have srel0 : ∀ x ∈ X, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * h x + t * h (σ x) = 0 := by
      intro x hx
      obtain ⟨t, a, b, e, _⟩ := srel x hx
      exact ⟨t, a, b, e.trans hz0⟩
    have trel0 : ∀ x ∈ X, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * h x + t * h (τ x) = 0 := by
      intro x hx
      obtain ⟨t, a, b, e, _⟩ := trel x hx
      exact ⟨t, a, b, e.trans hz'0⟩
    -- the two ratio identities
    have ratio : ∀ (x y : ℝ²) (t s : ℝ), 0 < t → t < 1 → h x ≠ 0 → h y ≠ 0 →
        (1 - t) * h x + t * h y = 0 → (1 - t) * al x + t * al y = s →
        (al x - s) / h x = (al y - s) / h y := by
      intro x y t s t0 t1 hx hy e1 e2
      rw [div_eq_div_iff hx hy]
      have a : (1 - t) * (al x - s) = -(t * (al y - s)) := by linear_combination e2
      have b : (1 - t) * h x = -(t * h y) := by linear_combination e1
      have key : t * ((al x - s) * h y - (al y - s) * h x) = 0 := by
        linear_combination (al x - s) * b - h x * a
      have := (mul_eq_zero.1 key).resolve_left t0.ne'
      linarith
    have r1 : ∀ x ∈ Xp, al x / h x = al (σ x) / h (σ x) := by
      intro x hx
      have hxX := (Finset.mem_filter.1 hx).1
      obtain ⟨t, t0, t1, e1, e2⟩ := srel x hxX
      have r := ratio x (σ x) t 0 t0 t1 (hX0 x hxX) (hY0 _ (sY x hxX)) (e1.trans hz0)
        (e2.trans haz)
      simpa only [sub_zero] using r
    have r2 : ∀ x ∈ Xp, al x / h x - c * (1 / h x)
        = al (τ x) / h (τ x) - c * (1 / h (τ x)) := by
      intro x hx
      have hxX := (Finset.mem_filter.1 hx).1
      obtain ⟨t, t0, t1, e1, e2⟩ := trel x hxX
      have r := ratio x (τ x) t c t0 t1 (hX0 x hxX) (hY0 _ (tY x hxX)) (e1.trans hz'0)
        (e2.trans haz')
      rw [sub_div, sub_div] at r
      rw [mul_one_div, mul_one_div]
      exact r
    have s1 : ∑ x ∈ Xp, al x / h x = ∑ y ∈ Yn, al y / h y := by
      rw [Finset.sum_congr rfl r1]
      exact transfer σ sY sinj srel0 (fun y => al y / h y)
    have s2 : ∑ x ∈ Xp, (al x / h x - c * (1 / h x))
        = ∑ y ∈ Yn, (al y / h y - c * (1 / h y)) := by
      rw [Finset.sum_congr rfl r2]
      exact transfer τ tY tinj trel0 (fun y => al y / h y - c * (1 / h y))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      s1] at s2
    have s3 : c * ∑ x ∈ Xp, 1 / h x = c * ∑ y ∈ Yn, 1 / h y := by linarith
    have s4 := mul_left_cancel₀ hc0.ne' s3
    have pos : 0 < ∑ x ∈ Xp, 1 / h x := by
      refine Finset.sum_pos (fun x hx => one_div_pos.2 (Finset.mem_filter.1 hx).2) ⟨x0, ?_⟩
      refine Finset.mem_filter.2 ⟨hx0, ?_⟩
      rw [hh, ← hκ]
      exact mul_self_pos.2 hκ0
    have nonpos : ∑ y ∈ Yn, 1 / h y ≤ 0 :=
      Finset.sum_nonpos fun y hy => (one_div_neg.2 (Finset.mem_filter.1 hy).2).le
    linarith
  -- count the lines by their centre
  have hsum : A.card = ∑ z ∈ Z, (A.filter (fun L => z ∈ L)).card := by
    have e : ∑ z ∈ Z, (A.filter (fun L => z ∈ L)).card
        = ∑ L ∈ A, (Z.filter (fun z => z ∈ L)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl hZ, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  set F := Z.filter (fun z => (A.filter (fun L => z ∈ L)).card = X.card) with hF
  have hF1 : F.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨haZ, fa⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbZ, fb⟩ := Finset.mem_filter.1 hb
    exact two a haZ b hbZ fa fb
  have bound : ∀ z ∈ Z, (A.filter (fun L => z ∈ L)).card + 1
      ≤ X.card + (if z ∈ F then 1 else 0) := by
    intro z hz
    have d := deg z hz
    by_cases f : z ∈ F
    · rw [if_pos f]
      omega
    · rw [if_neg f]
      have : (A.filter (fun L => z ∈ L)).card ≠ X.card := fun e =>
        f (Finset.mem_filter.2 ⟨hz, e⟩)
      omega
  have h := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, Nat.mul_one, ← hsum, Finset.sum_ite_mem] at h
  have hFZ : Z ∩ F = F := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  rw [hFZ, Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.mul_comm] at h
  omega
