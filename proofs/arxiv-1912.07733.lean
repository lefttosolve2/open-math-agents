import OMAStatements.S_arxiv_1912_07733

open OMA.S_arxiv_1912_07733

private def splice (p u : ℤ → ℤ) (m n : ℤ) (t : ℤ) : ℤ :=
  if m ≤ t ∧ t ≤ n then u t else p t

private lemma isPath_splice {a b m n : ℤ} {p u : ℤ → ℤ}
    (ham : a ≤ m) (hmn : m ≤ n) (hnb : n ≤ b)
    (hp : IsPath a b (p a) (p b) p)
    (hu : IsPath m n (p m) (p n) u) :
    IsPath a b (p a) (p b) (splice p u m n) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold splice
    split_ifs with h
    · have hEq : a = m := le_antisymm ham h.1
      rw [hEq, hu.1]
    · rfl
  · unfold splice
    split_ifs with h
    · have hEq : b = n := le_antisymm h.2 hnb
      rw [hEq, hu.2.1]
    · rfl
  · intro t ht
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have hleft : splice p u m n t = p t := by
        unfold splice; rw [if_neg (by omega)]
      have hright : splice p u m n (t + 1) = p (t + 1) := by
        unfold splice
        by_cases h1 : m ≤ t + 1 ∧ t + 1 ≤ n
        · rw [if_pos h1]
          have hEq : t + 1 = m := by omega
          rw [hEq, hu.1]
        · rw [if_neg h1]
      rw [hleft, hright]
      exact hp.2.2 t ht
    · by_cases hmn_lt : t < n
      · have hleft : splice p u t n t = u t := by unfold splice; rw [if_pos ⟨le_rfl, hmn⟩]
        have hright : splice p u t n (t + 1) = u (t + 1) := by
          unfold splice; rw [if_pos ⟨by omega, by omega⟩]
        rw [hleft, hright]
        exact hu.2.2 t ⟨le_rfl, hmn_lt⟩
      · have hEq : t = n := by omega
        subst hEq
        have hleft : splice p u t t t = p t := by
          unfold splice; rw [if_pos ⟨le_rfl, le_rfl⟩, hu.1]
        have hright : splice p u t t (t + 1) = p (t + 1) := by
          unfold splice; rw [if_neg (by omega)]
        rw [hleft, hright]
        exact hp.2.2 t ht
    · rcases lt_trichotomy t n with htn | rfl | hnt
      · have hleft : splice p u m n t = u t := by unfold splice; rw [if_pos ⟨by omega, by omega⟩]
        have hright : splice p u m n (t + 1) = u (t + 1) := by
          unfold splice; rw [if_pos ⟨by omega, by omega⟩]
        rw [hleft, hright]
        exact hu.2.2 t ⟨by omega, htn⟩
      · have hleft : splice p u m t t = p t := by
          unfold splice; rw [if_pos ⟨hmn, le_rfl⟩, hu.2.1]
        have hright : splice p u m t (t + 1) = p (t + 1) := by
          unfold splice; rw [if_neg (by omega)]
        rw [hleft, hright]
        exact hp.2.2 t ht
      · have hleft : splice p u m n t = p t := by unfold splice; rw [if_neg (by omega)]
        have hright : splice p u m n (t + 1) = p (t + 1) := by unfold splice; rw [if_neg (by omega)]
        rw [hleft, hright]
        exact hp.2.2 t ht

private lemma score_splice_sub (w : ℤ × ℤ → ℝ) {a b m n : ℤ} {p u : ℤ → ℤ}
    (ham : a ≤ m) (hmn : m ≤ n) (hnb : n ≤ b)
    (hu : IsPath m n (p m) (p n) u) :
    score w a b (splice p u m n) - score w a b p = score w m n u - score w m n p := by
  have hsplit : ∀ f : ℤ → ℝ,
      ∑ t ∈ Finset.Ico a b, f t =
        (∑ t ∈ Finset.Ico a m, f t) + (∑ t ∈ Finset.Ico m n, f t) + (∑ t ∈ Finset.Ico n b, f t) := by
    intro f
    have h1 : Finset.Ico a b = Finset.Ico a n ∪ Finset.Ico n b := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have h1d : Disjoint (Finset.Ico a n) (Finset.Ico n b) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    have h2 : Finset.Ico a n = Finset.Ico a m ∪ Finset.Ico m n := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have h2d : Disjoint (Finset.Ico a m) (Finset.Ico m n) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    rw [h1, Finset.sum_union h1d, h2, Finset.sum_union h2d]
  unfold score
  rw [hsplit (fun t => w (vertex (splice p u m n) t)), hsplit (fun t => w (vertex p t))]
  have hL : ∑ t ∈ Finset.Ico a m, w (vertex (splice p u m n) t) =
      ∑ t ∈ Finset.Ico a m, w (vertex p t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    have hs : splice p u m n t = p t := by unfold splice; rw [if_neg (by omega)]
    simp [vertex, hs]
  have hM : ∑ t ∈ Finset.Ico m n, w (vertex (splice p u m n) t) =
      ∑ t ∈ Finset.Ico m n, w (vertex u t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    have hs : splice p u m n t = u t := by unfold splice; rw [if_pos ⟨ht.1, le_of_lt ht.2⟩]
    simp [vertex, hs]
  have hR : ∑ t ∈ Finset.Ico n b, w (vertex (splice p u m n) t) =
      ∑ t ∈ Finset.Ico n b, w (vertex p t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    have hs : splice p u m n t = p t := by
      unfold splice
      by_cases h1 : m ≤ t ∧ t ≤ n
      · rw [if_pos h1]
        have hEq : t = n := le_antisymm h1.2 ht.1
        rw [hEq, hu.2.1]
      · rw [if_neg h1]
    simp [vertex, hs]
  rw [hL, hM, hR]
  ring

private lemma isGeodesic_subinterval {w : ℤ × ℤ → ℝ} {a b m n : ℤ} {p : ℤ → ℤ}
    (ham : a ≤ m) (hmn : m ≤ n) (hnb : n ≤ b)
    (hp : IsGeodesic w a b (p a) (p b) p) :
    IsGeodesic w m n (p m) (p n) p := by
  refine ⟨⟨rfl, rfl, fun t ht => hp.1.2.2 t ⟨le_trans ham ht.1, lt_of_lt_of_le ht.2 hnb⟩⟩, ?_⟩
  intro u hu
  have hsp_path := isPath_splice ham hmn hnb hp.1 hu
  have hsp_geo := hp.2 (splice p u m n) hsp_path
  have hdiff := score_splice_sub w ham hmn hnb hu
  refine ⟨by linarith [hsp_geo.1], fun heq => ?_⟩
  have hsp_eq : score w a b (splice p u m n) = score w a b p := by linarith
  have heq_on := hsp_geo.2 hsp_eq
  intro t ht
  have ht_ab : t ∈ Set.Icc a b := ⟨le_trans ham ht.1, le_trans ht.2 hnb⟩
  have hval := heq_on ht_ab
  unfold splice at hval
  rwa [if_pos ⟨ht.1, ht.2⟩] at hval

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733.main := by
  intro w a b c d p q _ _ hp hq
  by_cases hempty : trace a b p ∩ trace c d q = ∅
  · exact Or.inl hempty
  · right
    let T : Finset ℤ := (Finset.Icc a b ∩ Finset.Icc c d).filter (fun t => p t = q t)
    have hTne : T.Nonempty := by
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      rcases hz with ⟨⟨hzab, hzp⟩, ⟨hzcd, hzq⟩⟩
      refine ⟨z.1 + z.2, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_Icc.mpr hzab, Finset.mem_Icc.mpr hzcd⟩, by rw [hzp, hzq]⟩⟩
    let m : ℤ := T.min' hTne
    let n : ℤ := T.max' hTne
    have hm_mem : m ∈ T := Finset.min'_mem T hTne
    have hn_mem : n ∈ T := Finset.max'_mem T hTne
    have hmn : m ≤ n := Finset.min'_le T n hn_mem
    have hm_info := Finset.mem_filter.mp hm_mem
    have hn_info := Finset.mem_filter.mp hn_mem
    have hm_ab : a ≤ m ∧ m ≤ b := Finset.mem_Icc.mp (Finset.mem_inter.mp hm_info.1).1
    have hm_cd : c ≤ m ∧ m ≤ d := Finset.mem_Icc.mp (Finset.mem_inter.mp hm_info.1).2
    have hn_ab : a ≤ n ∧ n ≤ b := Finset.mem_Icc.mp (Finset.mem_inter.mp hn_info.1).1
    have hn_cd : c ≤ n ∧ n ≤ d := Finset.mem_Icc.mp (Finset.mem_inter.mp hn_info.1).2
    have hpm : p m = q m := hm_info.2
    have hpn : p n = q n := hn_info.2
    have hp_sub : IsGeodesic w m n (p m) (p n) p := isGeodesic_subinterval hm_ab.1 hmn hn_ab.2 hp
    have hq_sub : IsGeodesic w m n (q m) (q n) q := isGeodesic_subinterval hm_cd.1 hmn hn_cd.2 hq
    have hq_sub' : IsGeodesic w m n (p m) (p n) q := by rwa [← hpm, ← hpn] at hq_sub
    have hsc_le1 : score w m n q ≤ score w m n p := (hp_sub.2 q hq_sub'.1).1
    have hsc_le2 : score w m n p ≤ score w m n q := (hq_sub'.2 p hp_sub.1).1
    have hqp_eq : Set.EqOn q p (Set.Icc m n) := (hp_sub.2 q hq_sub'.1).2 (le_antisymm hsc_le1 hsc_le2)
    refine ⟨m, n, p, hmn, hp_sub, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, trace, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hzab, hzp⟩, ⟨hzcd, hzq⟩⟩
      have ht_mem : z.1 + z.2 ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr hzab, Finset.mem_Icc.mpr hzcd⟩, by rw [hzp, hzq]⟩
      exact ⟨⟨Finset.min'_le T _ ht_mem, Finset.le_max' T _ ht_mem⟩, hzp⟩
    · rintro ⟨hzmn, hzp⟩
      have hzab : z.1 + z.2 ∈ Set.Icc a b := ⟨le_trans hm_ab.1 hzmn.1, le_trans hzmn.2 hn_ab.2⟩
      have hzcd : z.1 + z.2 ∈ Set.Icc c d := ⟨le_trans hm_cd.1 hzmn.1, le_trans hzmn.2 hn_cd.2⟩
      have hzq : q (z.1 + z.2) = z.1 := by rw [hqp_eq hzmn, hzp]
      exact ⟨⟨hzab, hzp⟩, ⟨hzcd, hzq⟩⟩
