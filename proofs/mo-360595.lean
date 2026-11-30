import OMAStatements.S_mo_360595

namespace OMA.Mo360595Disproof

/-- The 3-ray tripod: a center `none` and three open rays `(i, t)` with `i : Fin 3`, `t > 0`. -/
private abbrev Tripod := Option (Fin 3 × {t : ℝ // 0 < t})

private def tdist : Tripod → Tripod → ℝ
  | none, none => 0
  | none, some (_, t) => t.1
  | some (_, s), none => s.1
  | some (i, s), some (j, t) => if i = j then |s.1 - t.1| else s.1 + t.1

private lemma tdist_self (x : Tripod) : tdist x x = 0 := by
  rcases x with _ | ⟨i, s⟩ <;> simp [tdist]

private lemma tdist_comm (x y : Tripod) : tdist x y = tdist y x := by
  rcases x with _ | ⟨i, s⟩ <;> rcases y with _ | ⟨j, t⟩
  · rfl
  · rfl
  · rfl
  · simp only [tdist]
    by_cases hij : i = j
    · subst hij; simp [abs_sub_comm]
    · simp [hij, Ne.symm hij, add_comm]

private lemma tdist_triangle (x y z : Tripod) : tdist x z ≤ tdist x y + tdist y z := by
  rcases x with _ | ⟨i, s⟩ <;> rcases y with _ | ⟨j, t⟩ <;> rcases z with _ | ⟨k, u⟩
  · simp [tdist]
  · simp [tdist]
  · simp [tdist]; linarith [t.2]
  · simp only [tdist]
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true]; linarith [le_abs_self (u.1 - t.1), abs_sub_comm t.1 u.1]
    · simp only [hjk, ite_false]; linarith [t.2]
  · simp [tdist]
  · simp only [tdist]
    by_cases hik : i = k
    · subst hik; simp only [ite_true]
      rw [abs_le]; constructor <;> linarith [s.2, u.2]
    · simp only [hik, ite_false]; rfl
  · simp only [tdist]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; linarith [le_abs_self (s.1 - t.1)]
    · simp only [hij, ite_false]; linarith [t.2]
  · simp only [tdist]
    by_cases hij : i = j <;> by_cases hjk : j = k
    · subst hij; subst hjk; simp only [ite_true]; exact abs_sub_le s.1 t.1 u.1
    · subst hij
      simp only [ite_true, hjk, ite_false]
      linarith [le_abs_self (s.1 - t.1)]
    · subst hjk
      simp only [hij, ite_false, ite_true]
      linarith [neg_le_abs (t.1 - u.1)]
    · by_cases hik : i = k
      · subst hik
        simp only [ite_true, hij, hjk, ite_false]
        rw [abs_le]; constructor <;> linarith [s.2, t.2, u.2]
      · simp only [hij, hjk, hik, ite_false]; linarith [t.2]

private lemma eq_of_tdist_eq_zero {x y : Tripod} (h : tdist x y = 0) : x = y := by
  rcases x with _ | ⟨i, s⟩ <;> rcases y with _ | ⟨j, t⟩
  · rfl
  · simp [tdist] at h; linarith [t.2]
  · simp [tdist] at h; linarith [s.2]
  · simp only [tdist] at h
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, abs_eq_zero, sub_eq_zero] at h
      congr 1; exact Prod.ext rfl (Subtype.ext h)
    · simp only [hij, ite_false] at h
      linarith [s.2, t.2]

private noncomputable instance : MetricSpace Tripod where
  dist := tdist
  dist_self := tdist_self
  dist_comm := tdist_comm
  dist_triangle := tdist_triangle
  eq_of_dist_eq_zero := eq_of_tdist_eq_zero

private lemma tripod_dist (x y : Tripod) : dist x y = tdist x y := rfl

private lemma tripod_uniquelyGeodesic : OMA.S_mo_360595.UniquelyGeodesic Tripod := by
  intro x y
  rcases x with _ | ⟨i, s⟩ <;> rcases y with _ | ⟨j, t⟩
  · -- none to none
    refine ⟨fun _ => none, ⟨rfl, rfl, fun a ha b hb => ?_⟩, fun γ' hγ' a ha => ?_⟩
    · simp only [tripod_dist, tdist] at ha hb ⊢
      have ha0 : a = 0 := le_antisymm ha.2 ha.1
      have hb0 : b = 0 := le_antisymm hb.2 hb.1
      simp [ha0, hb0]
    · simp only [tripod_dist, tdist] at ha
      have ha0 : a = 0 := le_antisymm ha.2 ha.1
      rw [ha0, hγ'.1]
  · -- none to some (j, t)
    let γ : ℝ → Tripod := fun u => if hu : 0 < u then some (j, ⟨u, hu⟩) else none
    refine ⟨γ, ⟨?_, ?_, ?_⟩, fun γ' hγ' u hu => ?_⟩
    · simp [γ]
    · simp [γ, tripod_dist, tdist, t.2]
    · intro a ha b hb
      simp only [tripod_dist, tdist, Set.mem_Icc] at ha hb ⊢
      by_cases ha0 : 0 < a <;> by_cases hb0 : 0 < b
      · simp [γ, ha0, hb0, tdist]
      · have hbe : b = 0 := le_antisymm (not_lt.mp hb0) hb.1
        simp [γ, ha0, hbe, tdist, abs_of_pos ha0]
      · have hae : a = 0 := le_antisymm (not_lt.mp ha0) ha.1
        simp [γ, hae, hb0, tdist, abs_of_pos hb0]
      · have hae : a = 0 := le_antisymm (not_lt.mp ha0) ha.1
        have hbe : b = 0 := le_antisymm (not_lt.mp hb0) hb.1
        simp [γ, hae, hbe, tdist]
    · have hdist_eq : dist (none : Tripod) (some (j, t)) = t.1 := by simp [tripod_dist, tdist]
      rw [hdist_eq] at hu
      have hγ'1 := hγ'.2.1; rw [hdist_eq] at hγ'1
      have hγ'2 := hγ'.2.2; rw [hdist_eq] at hγ'2
      by_cases hu0 : 0 < u
      · have hd1 : dist (γ' 0) (γ' u) = u := by
          have := hγ'2 0 ⟨le_refl _, le_of_lt t.2⟩ u hu
          rw [zero_sub, abs_neg, abs_of_pos hu0] at this
          exact this
        have hd2 : dist (γ' u) (γ' t.1) = t.1 - u := by
          have := hγ'2 u hu t.1 ⟨le_of_lt t.2, le_refl _⟩
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)] at this
          exact this
        rw [hγ'.1] at hd1
        rw [hγ'1] at hd2
        rcases hgu : γ' u with _ | ⟨k, r⟩
        · simp [hgu, tripod_dist, tdist] at hd1; linarith
        · simp [hgu, tripod_dist, tdist] at hd1
          simp only [hgu, tripod_dist, tdist] at hd2
          by_cases hkj : k = j
          · subst hkj
            simp only [γ, hu0, dif_pos]
            congr 1; exact Prod.ext rfl (Subtype.ext hd1)
          · simp only [hkj, ite_false] at hd2
            linarith [r.2]
      · have hue : u = 0 := le_antisymm (not_lt.mp hu0) hu.1
        simp [γ, hue, hγ'.1]
  · -- some (i, s) to none
    let γ : ℝ → Tripod := fun u => if hu : u < s.1 then some (i, ⟨s.1 - u, sub_pos.mpr hu⟩) else none
    refine ⟨γ, ⟨?_, ?_, ?_⟩, fun γ' hγ' u hu => ?_⟩
    · simp [γ, s.2]
    · simp [γ, tripod_dist, tdist]
    · intro a ha b hb
      simp only [tripod_dist, tdist, Set.mem_Icc] at ha hb ⊢
      by_cases has : a < s.1 <;> by_cases hbs : b < s.1
      · simp only [γ, has, hbs, dif_pos, tdist, ite_true]
        rw [show (s.1 - a) - (s.1 - b) = -(a - b) by ring, abs_neg]
      · have hbe : b = s.1 := le_antisymm hb.2 (not_lt.mp hbs)
        simp only [γ, has, hbe, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr has)]
      · have hae : a = s.1 := le_antisymm ha.2 (not_lt.mp has)
        simp only [γ, hae, hbs, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
        rw [abs_of_pos (sub_pos.mpr hbs)]
      · have hae : a = s.1 := le_antisymm ha.2 (not_lt.mp has)
        have hbe : b = s.1 := le_antisymm hb.2 (not_lt.mp hbs)
        simp [γ, hae, hbe, tdist]
    · have hdist_eq : dist (some (i, s) : Tripod) none = s.1 := by simp [tripod_dist, tdist]
      rw [hdist_eq] at hu
      have hγ'1 := hγ'.2.1; rw [hdist_eq] at hγ'1
      have hγ'2 := hγ'.2.2; rw [hdist_eq] at hγ'2
      by_cases hus : u < s.1
      · have hd1 : dist (γ' 0) (γ' u) = u := by
          have := hγ'2 0 ⟨le_refl _, le_of_lt s.2⟩ u hu
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1] at this
          exact this
        have hd2 : dist (γ' u) (γ' s.1) = s.1 - u := by
          have := hγ'2 u hu s.1 ⟨le_of_lt s.2, le_refl _⟩
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hus)] at this
          exact this
        rw [hγ'.1] at hd1
        rw [hγ'1] at hd2
        rcases hgu : γ' u with _ | ⟨k, r⟩
        · simp [hgu, tripod_dist, tdist] at hd2; linarith
        · simp only [hgu, tripod_dist, tdist] at hd2
          simp only [hgu, tripod_dist, tdist] at hd1
          by_cases hik : i = k
          · subst hik
            simp only [γ, hus, dif_pos]
            congr 1; exact Prod.ext rfl (Subtype.ext hd2)
          · simp only [hik, ite_false] at hd1
            linarith [r.2]
      · have hue : u = s.1 := le_antisymm hu.2 (not_lt.mp hus)
        simp only [γ, hue, lt_irrefl, dif_neg, not_false_eq_true]
        exact hγ'1
  · -- some (i, s) to some (j, t)
    by_cases hij : i = j
    · subst hij
      let dir : ℝ := if s.1 ≤ t.1 then 1 else -1
      let γ : ℝ → Tripod := fun u =>
        if hu : 0 < s.1 + dir * u then some (i, ⟨s.1 + dir * u, hu⟩) else none
      have hpos_on : ∀ u ∈ Set.Icc (0 : ℝ) |s.1 - t.1|, 0 < s.1 + dir * u := by
        intro u hu
        simp only [dir]
        split_ifs with hst
        · linarith [s.2, hu.1]
        · have habs : |s.1 - t.1| = s.1 - t.1 := abs_of_pos (by linarith)
          rw [habs] at hu
          linarith [t.2, hu.2]
      refine ⟨γ, ⟨?_, ?_, ?_⟩, fun γ' hγ' u hu => ?_⟩
      · simp [γ, s.2]
      · have hdist_eq : dist (some (i, s) : Tripod) (some (i, t)) = |s.1 - t.1| := by
          simp [tripod_dist, tdist]
        rw [hdist_eq]
        have hval : s.1 + dir * |s.1 - t.1| = t.1 := by
          simp only [dir]
          split_ifs with hst
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        have hp : 0 < s.1 + dir * |s.1 - t.1| := by rw [hval]; exact t.2
        simp only [γ, hp, dif_pos]
        congr 1; exact Prod.ext rfl (Subtype.ext hval)
      · intro a ha b hb
        simp only [tripod_dist, tdist, ite_true] at ha hb ⊢
        have hpa := hpos_on a ha
        have hpb := hpos_on b hb
        simp only [γ, hpa, hpb, dif_pos, tdist, ite_true]
        have hdiff : (s.1 + dir * a) - (s.1 + dir * b) = dir * (a - b) := by ring
        rw [hdiff, abs_mul]
        have hdir_abs : |dir| = 1 := by simp only [dir]; split_ifs <;> norm_num
        rw [hdir_abs, one_mul]
      · have hdist_eq : dist (some (i, s) : Tripod) (some (i, t)) = |s.1 - t.1| := by
          simp [tripod_dist, tdist]
        rw [hdist_eq] at hu
        have hγ'2 := hγ'.2.2
        rw [hdist_eq] at hγ'2
        have hpa := hpos_on u hu
        have hd1 : dist (γ' 0) (γ' u) = u := by
          have := hγ'2 0 ⟨le_refl _, abs_nonneg _⟩ u hu
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1] at this
          exact this
        have hd2 : dist (γ' u) (γ' |s.1 - t.1|) = |s.1 - t.1| - u := by
          have := hγ'2 u hu |s.1 - t.1| ⟨abs_nonneg _, le_refl _⟩
          rw [abs_sub_comm u |s.1 - t.1|, abs_of_nonneg (sub_nonneg.mpr hu.2)] at this
          exact this
        rw [hγ'.1] at hd1
        have hye : γ' |s.1 - t.1| = some (i, t) := by rw [← hdist_eq]; exact hγ'.2.1
        rw [hye] at hd2
        rcases hgu : γ' u with _ | ⟨k, r⟩
        · simp only [hgu, tripod_dist, tdist] at hd1 hd2
          have : s.1 + t.1 = |s.1 - t.1| := by linarith
          rcases le_total s.1 t.1 with hle | hle
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith [s.2]
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith [t.2]
        · simp only [hgu, tripod_dist, tdist] at hd1 hd2
          by_cases hik : i = k
          · subst hik
            simp only [ite_true] at hd1 hd2
            have hr_eq : r.1 = s.1 + dir * u := by
              simp only [dir]
              split_ifs with hst
              · have habs_st : |s.1 - t.1| = t.1 - s.1 := by
                  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
                rw [habs_st] at hd2
                have h1 : r.1 - s.1 ≤ u := by linarith [neg_le_abs (s.1 - r.1)]
                have h2 : t.1 - r.1 ≤ t.1 - s.1 - u := by linarith [neg_le_abs (r.1 - t.1)]
                linarith
              · have habs_st : |s.1 - t.1| = s.1 - t.1 := abs_of_pos (by linarith)
                rw [habs_st] at hd2
                have h1 : s.1 - r.1 ≤ u := by linarith [le_abs_self (s.1 - r.1)]
                have h2 : r.1 - t.1 ≤ s.1 - t.1 - u := by linarith [le_abs_self (r.1 - t.1)]
                linarith
            simp only [γ, hpa, dif_pos]
            congr 1; exact Prod.ext rfl (Subtype.ext hr_eq)
          · simp only [hik, Ne.symm hik, ite_false] at hd1 hd2
            have : s.1 + t.1 + 2 * r.1 = |s.1 - t.1| := by linarith
            rcases le_total s.1 t.1 with hle | hle
            · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith [s.2, r.2]
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this; linarith [t.2, r.2]
    · -- i ≠ j: walk down ray i to none, then out ray j
      let γ : ℝ → Tripod := fun u =>
        if hu1 : u < s.1 then some (i, ⟨s.1 - u, sub_pos.mpr hu1⟩)
        else if hu2 : s.1 < u then some (j, ⟨u - s.1, sub_pos.mpr hu2⟩)
        else none
      have hdist_eq : dist (some (i, s) : Tripod) (some (j, t)) = s.1 + t.1 := by
        simp [tripod_dist, tdist, hij]
      refine ⟨γ, ⟨?_, ?_, ?_⟩, fun γ' hγ' u hu => ?_⟩
      · simp [γ, s.2]
      · rw [hdist_eq]
        have h1 : ¬ s.1 + t.1 < s.1 := by linarith [t.2]
        have h2 : s.1 < s.1 + t.1 := by linarith [t.2]
        simp only [γ, h1, h2, dif_neg, not_false_eq_true, dif_pos]
        congr 1; exact Prod.ext rfl (Subtype.ext (by ring))
      · intro a ha b hb
        rw [hdist_eq] at ha hb
        simp only [tripod_dist]
        by_cases ha1 : a < s.1
        · by_cases hb1 : b < s.1
          · simp only [γ, ha1, hb1, dif_pos, tdist, ite_true]
            rw [show (s.1 - a) - (s.1 - b) = -(a - b) by ring, abs_neg]
          · by_cases hb2 : s.1 < b
            · simp only [γ, ha1, hb1, hb2, dif_pos, dif_neg, not_false_eq_true, tdist, hij, ite_false]
              rw [abs_sub_comm, abs_of_pos (by linarith)]; ring
            · have hbe : b = s.1 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb1)
              simp only [γ, ha1, hbe, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
              rw [abs_sub_comm, abs_of_pos (by linarith)]
        · by_cases ha2 : s.1 < a
          · by_cases hb1 : b < s.1
            · simp only [γ, ha1, ha2, hb1, dif_pos, dif_neg, not_false_eq_true, tdist, Ne.symm hij, ite_false]
              rw [abs_of_pos (by linarith)]; ring
            · by_cases hb2 : s.1 < b
              · simp only [γ, ha1, ha2, hb1, hb2, dif_pos, dif_neg, not_false_eq_true, tdist, ite_true]
                rw [show (a - s.1) - (b - s.1) = a - b by ring]
              · have hbe : b = s.1 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb1)
                simp only [γ, ha1, ha2, hbe, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
                rw [abs_of_pos (by linarith)]
          · have hae : a = s.1 := le_antisymm (not_lt.mp ha2) (not_lt.mp ha1)
            by_cases hb1 : b < s.1
            · simp only [γ, hae, hb1, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
              rw [abs_of_pos (by linarith)]
            · by_cases hb2 : s.1 < b
              · simp only [γ, hae, hb1, hb2, lt_irrefl, dif_pos, dif_neg, not_false_eq_true, tdist]
                rw [abs_sub_comm, abs_of_pos (by linarith)]
              · have hbe : b = s.1 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb1)
                simp [γ, hae, hbe, tdist]
      · rw [hdist_eq] at hu
        have hγ'2 := hγ'.2.2
        rw [hdist_eq] at hγ'2
        have hd1 : dist (γ' 0) (γ' u) = u := by
          have := hγ'2 0 ⟨le_refl _, by linarith [s.2, t.2]⟩ u hu
          rw [zero_sub, abs_neg, abs_of_nonneg hu.1] at this
          exact this
        have hd2 : dist (γ' u) (γ' (s.1 + t.1)) = s.1 + t.1 - u := by
          have := hγ'2 u hu (s.1 + t.1) ⟨by linarith [s.2, t.2], le_refl _⟩
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)] at this
          exact this
        rw [hγ'.1] at hd1
        have hye : γ' (s.1 + t.1) = some (j, t) := by rw [← hdist_eq]; exact hγ'.2.1
        rw [hye] at hd2
        by_cases hu1 : u < s.1
        · rcases hgu : γ' u with _ | ⟨k, r⟩
          · simp [hgu, tripod_dist, tdist] at hd1; linarith
          · simp only [hgu, tripod_dist, tdist] at hd1 hd2
            by_cases hik : i = k
            · subst hik
              simp only [ite_true, hij, ite_false] at hd1 hd2
              have hr : r.1 = s.1 - u := by linarith
              simp only [γ, hu1, dif_pos]
              congr 1; exact Prod.ext rfl (Subtype.ext hr)
            · simp only [hik, ite_false] at hd1
              linarith [r.2]
        · by_cases hu2 : s.1 < u
          · rcases hgu : γ' u with _ | ⟨k, r⟩
            · simp [hgu, tripod_dist, tdist] at hd2; linarith
            · simp only [hgu, tripod_dist, tdist] at hd1 hd2
              by_cases hkj : k = j
              · subst hkj
                simp only [ite_true, hij, ite_false] at hd1 hd2
                have hr : r.1 = u - s.1 := by linarith
                simp only [γ, hu1, hu2, dif_neg, not_false_eq_true, dif_pos]
                congr 1; exact Prod.ext rfl (Subtype.ext hr)
              · simp only [hkj, ite_false] at hd2
                linarith [r.2]
          · have hue : u = s.1 := le_antisymm (not_lt.mp hu2) (not_lt.mp hu1)
            subst hue
            simp only [γ, lt_irrefl, dif_neg, not_false_eq_true]
            rcases hgu : γ' s.1 with _ | ⟨k, r⟩
            · rfl
            · simp only [hgu, tripod_dist, tdist] at hd1 hd2
              by_cases hik : i = k
              · subst hik
                simp only [hij, ite_false] at hd2
                linarith [r.2]
              · simp only [hik, ite_false] at hd1
                linarith [r.2]

/-- Strict convexity of `t ↦ |t|^q` for `q > 1`: `|(a + b)/2|^q ≤ (|a|^q + |b|^q)/2`,
with strict inequality whenever `a ≠ b`. -/
private lemma rpow_midpoint_le {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    |(a + b) / 2| ^ q ≤ (|a| ^ q + |b| ^ q) / 2 := by
  have h1 : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
  have h2 : |(a + b) / 2| ^ q ≤ ((|a| + |b|) / 2) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ q)).2
    (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  calc
    |(a + b) / 2| ^ q ≤ ((|a| + |b|) / 2) ^ q := h2
    _ = ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ q := by ring_nf
    _ ≤ (1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |b| ^ q := hconv
    _ = (|a| ^ q + |b| ^ q) / 2 := by ring

private lemma rpow_midpoint_lt {q : ℝ} (hq : 1 < q) {a b : ℝ} (hab : a ≠ b) :
    |(a + b) / 2| ^ q < (|a| ^ q + |b| ^ q) / 2 := by
  by_cases habs : |a| = |b|
  · have hneg : a = -b := by
      rcases abs_eq_abs.mp habs with h | h
      · exact absurd h hab
      · exact h
    have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hneg; exact hab hneg
    subst hneg
    simp only [neg_add_cancel, zero_div, abs_zero, Real.zero_rpow (by linarith : q ≠ 0), abs_neg]
    have hpos : 0 < |b| ^ q := Real.rpow_pos_of_pos (abs_pos.mpr hb0) q
    linarith
  · have h1 : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
    have h2 : |(a + b) / 2| ^ q ≤ ((|a| + |b|) / 2) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    have hconv := (strictConvexOn_rpow hq).2
      (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) habs
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    calc
      |(a + b) / 2| ^ q ≤ ((|a| + |b|) / 2) ^ q := h2
      _ = ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ q := by ring_nf
      _ < (1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |b| ^ q := hconv
      _ = (|a| ^ q + |b| ^ q) / 2 := by ring

private lemma lp_eq_of_norm_add {p : ENNReal} [Fact (1 ≤ p)] {α : Type}
    (hp1 : 1 < p) (hptop : p < ⊤)
    {x y : lp (fun _ : α => ℝ) p}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖x + y‖ = 2) : x = y := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_trans zero_lt_one hp1)) hptop.ne
  have hq : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hptop.ne hp1
    simpa using this
  let q := p.toReal
  have hsum_x : Summable (fun a => ‖x a‖ ^ q) := Memℓp.summable hp0 (lp.memℓp x)
  have hsum_y : Summable (fun a => ‖y a‖ ^ q) := Memℓp.summable hp0 (lp.memℓp y)
  let m : lp (fun _ : α => ℝ) p := (2 : ℝ)⁻¹ • (x + y)
  have hsum_m : Summable (fun a => ‖m a‖ ^ q) := Memℓp.summable hp0 (lp.memℓp m)
  have htsum_x : ∑' a, ‖x a‖ ^ q = 1 := by
    rw [← lp.norm_rpow_eq_tsum hp0 x, hx, Real.one_rpow]
  have htsum_y : ∑' a, ‖y a‖ ^ q = 1 := by
    rw [← lp.norm_rpow_eq_tsum hp0 y, hy, Real.one_rpow]
  have hnorm_m : ‖m‖ = 1 := by
    simp only [m]
    rw [norm_smul, hxy, Real.norm_eq_abs]
    norm_num
  have htsum_m : ∑' a, ‖m a‖ ^ q = 1 := by
    rw [← lp.norm_rpow_eq_tsum hp0 m, hnorm_m, Real.one_rpow]
  let g : α → ℝ := fun a => (‖x a‖ ^ q + ‖y a‖ ^ q) / 2 - ‖m a‖ ^ q
  have hg_nonneg : ∀ a, 0 ≤ g a := by
    intro a
    simp only [g, m, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Real.norm_eq_abs, ← div_eq_inv_mul]
    linarith [rpow_midpoint_le hq (x a) (y a)]
  have hsum_g : Summable g :=
    ((hsum_x.add hsum_y).div_const 2).sub hsum_m
  have htsum_g : ∑' a, g a = 0 := by
    have h1 : ∑' a, (‖x a‖ ^ q + ‖y a‖ ^ q) / 2 = (∑' a, ‖x a‖ ^ q + ∑' a, ‖y a‖ ^ q) / 2 := by
      rw [tsum_div_const, hsum_x.tsum_add hsum_y]
    have h2 : ∑' a, g a = (∑' a, (‖x a‖ ^ q + ‖y a‖ ^ q) / 2) - ∑' a, ‖m a‖ ^ q :=
      ((hsum_x.add hsum_y).div_const 2).tsum_sub hsum_m
    rw [h2, h1, htsum_x, htsum_y, htsum_m]
    norm_num
  ext a
  by_contra hne
  have hpos : 0 < g a := by
    simp only [g, m, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Real.norm_eq_abs, ← div_eq_inv_mul]
    linarith [rpow_midpoint_lt hq hne]
  have hle : g a ≤ ∑' b, g b := hsum_g.le_tsum a (fun b _ => hg_nonneg b)
  linarith

end OMA.Mo360595Disproof

open OMA.S_mo_360595 OMA.Mo360595Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360595.main) := by
  intro hmain
  obtain ⟨p, hp, α, f, hp1, hptop, hf⟩ := hmain Tripod tripod_uniquelyGeodesic
  letI : Fact (1 ≤ p) := hp
  let p0 : Tripod := some (0, ⟨1, one_pos⟩)
  let p1 : Tripod := some (1, ⟨1, one_pos⟩)
  let p2 : Tripod := some (2, ⟨1, one_pos⟩)
  let u := f p0 - f none
  let v := f p1 - f none
  let w := f p2 - f none
  have hu : ‖u‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq]; simp [p0, tripod_dist, tdist]
  have hv : ‖v‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq]; simp [p1, tripod_dist, tdist]
  have hw : ‖w‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq]; simp [p2, tripod_dist, tdist]
  have huv : ‖u + (-v)‖ = 2 := by
    have hsub : u + (-v) = f p0 - f p1 := by dsimp only [u, v]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [p0, p1, tripod_dist, tdist, h01]; norm_num
  have hvw : ‖v + (-w)‖ = 2 := by
    have hsub : v + (-w) = f p1 - f p2 := by dsimp only [v, w]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [p1, p2, tripod_dist, tdist, h12]; norm_num
  have hwu : ‖w + (-u)‖ = 2 := by
    have hsub : w + (-u) = f p2 - f p0 := by dsimp only [w, u]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp [p2, p0, tripod_dist, tdist, h20]; norm_num
  have h1 : u = -v := lp_eq_of_norm_add hp1 hptop hu (by rw [norm_neg]; exact hv) huv
  have h2 : v = -w := lp_eq_of_norm_add hp1 hptop hv (by rw [norm_neg]; exact hw) hvw
  have h3 : w = -u := lp_eq_of_norm_add hp1 hptop hw (by rw [norm_neg]; exact hu) hwu
  have hu_neg : u = -u := calc
    u = -v := h1
    _ = -(-w) := by rw [h2]
    _ = w := neg_neg w
    _ = -u := h3
  have hu_zero : u = 0 := by
    have hadd : u + u = 0 := calc
      u + u = (-u) + u := congr_arg (· + u) hu_neg
      _ = 0 := neg_add_cancel u
    have h2u : (2 : ℝ) • u = 0 := by rw [two_smul]; exact hadd
    exact (smul_eq_zero.mp h2u).resolve_left (by norm_num)
  rw [hu_zero, norm_zero] at hu
  norm_num at hu
