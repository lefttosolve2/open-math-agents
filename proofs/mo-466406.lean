import OMAStatements.S_mo_466406

open OMA.S_mo_466406

namespace OMA.P_mo_466406

noncomputable def gd {X : Type} (G : SimpleGraph X) (x y : X) : ℝ :=
  by classical exact if x = y then 0 else if G.Adj x y then 1 else 2

lemma gd_self {X : Type} (G : SimpleGraph X) (x : X) : gd G x x = 0 := by
  simp [gd]

lemma gd_comm {X : Type} (G : SimpleGraph X) (x y : X) : gd G x y = gd G y x := by
  unfold gd
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := fun e => h e.symm
    simp only [h, h', if_false]
    by_cases ha : G.Adj x y
    · simp [ha, G.adj_symm ha]
    · have hb : ¬ G.Adj y x := fun e => ha (G.adj_symm e)
      simp [ha, hb]

lemma gd_le {X : Type} (G : SimpleGraph X) (x y : X) : gd G x y ≤ 2 := by
  unfold gd; split_ifs <;> norm_num

lemma gd_ge {X : Type} (G : SimpleGraph X) (x y : X) (h : x ≠ y) : 1 ≤ gd G x y := by
  unfold gd
  split_ifs with h1 h2
  · exact absurd h1 h
  · norm_num
  · norm_num

lemma gd_nonneg {X : Type} (G : SimpleGraph X) (x y : X) : 0 ≤ gd G x y := by
  unfold gd; split_ifs <;> norm_num

lemma gd_tri {X : Type} (G : SimpleGraph X) (x y z : X) :
    gd G x z ≤ gd G x y + gd G y z := by
  by_cases hxy : x = y
  · subst hxy; rw [gd_self]; simp
  by_cases hyz : y = z
  · subst hyz; rw [gd_self]; simp
  have := gd_ge G x y hxy
  have := gd_ge G y z hyz
  have := gd_le G x z
  linarith

lemma gd_eq_zero {X : Type} (G : SimpleGraph X) (x y : X) (h : gd G x y = 0) : x = y := by
  by_contra hne
  have := gd_ge G x y hne
  linarith

lemma adj_iff {X : Type} (G : SimpleGraph X) (x y : X) : G.Adj x y ↔ gd G x y = 1 := by
  unfold gd
  constructor
  · intro ha
    have : x ≠ y := G.ne_of_adj ha
    simp [this, ha]
  · intro h
    split_ifs at h with h1 h2
    · norm_num at h
    · exact h2
    · norm_num at h

noncomputable def gm {X : Type} (G : SimpleGraph X) : MetricSpace X where
  dist := gd G
  dist_self := gd_self G
  dist_comm := gd_comm G
  dist_triangle := gd_tri G
  eq_of_dist_eq_zero := fun h => gd_eq_zero G _ _ h

end OMA.P_mo_466406

open OMA.P_mo_466406 in
theorem OMA.solution : type_of% @OMA.S_mo_466406.main := by
  intro X A _ _ G rigid u hu hnc hP
  refine ⟨gm G, ?_, u, hu, hnc, ?_⟩
  · intro f x
    letI := gm G
    let g : G ≃g G :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          have hd : gd G (f a) (f b) = gd G a b := f.dist_eq a b
          show G.Adj (f a) (f b) ↔ G.Adj a b
          rw [adj_iff, adj_iff, hd] }
    exact rigid g x
  · intro i j k l h
    change gd G i k ≠ gd G j l at h
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl; exact absurd (by rw [gd_self, gd_self]) h
      · exact hu.rowOrth i j l hjl
    · by_cases hjl : j = l
      · subst hjl; exact hu.colOrth i k j hik
      · apply hP
        intro heq
        apply h
        classical
        unfold gd
        simp only [hik, hjl, if_false]
        rw [heq]
