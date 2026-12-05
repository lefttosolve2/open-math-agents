import OMAReductions.R_mo_428499_R1

namespace OMA.P_mo_428499_R1_H1

open OMA.S_mo_428499

private lemma neighbors_iff (p q : Point) :
    neighbors p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
      (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
  unfold neighbors
  rcases abs_cases (p.1 - q.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (p.2 - q.2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    omega

private lemma mem_square_iff (p q : Point) :
    q ∈ square p ↔ (q.1 = p.1 ∨ q.1 = p.1 + 1) ∧ (q.2 = p.2 ∨ q.2 = p.2 + 1) :=
  Iff.rfl

/-- Three corners forming an L-shape (`neighbors a b`, `neighbors a c`, `b ≠ c`)
uniquely determine the unit square containing them. -/
private lemma square_eq_of_three_corners {p q a b c : Point}
    (hap : a ∈ square p) (hbp : b ∈ square p) (hcp : c ∈ square p)
    (haq : a ∈ square q) (hbq : b ∈ square q) (hcq : c ∈ square q)
    (hab : neighbors a b) (hac : neighbors a c) (hbc : b ≠ c) :
    p = q := by
  rw [neighbors_iff] at hab hac
  simp only [mem_square_iff] at hap hbp hcp haq hbq hcq
  have hbc' : b.1 ≠ c.1 ∨ b.2 ≠ c.2 := by
    by_contra h; push Not at h; exact hbc (Prod.ext h.1 h.2)
  ext <;> omega

private lemma square_eq_iff (p q : Point) : square p = square q → p = q := by
  intro h
  have hp1 : p ∈ square q := h ▸ (by simp [square])
  have hp2 : (p.1 + 1, p.2 + 1) ∈ square q := h ▸ (by simp [square])
  rcases hp1 with ⟨h1, h2⟩
  rcases hp2 with ⟨h3, h4⟩
  ext <;> omega

/-- If two unit squares `square q₁` and `square q₂` are both grid-adjacent to `square p`
and both contain the same two grid-adjacent corners `c₁, c₂` of `square p`, then `q₁ = q₂`. -/
private lemma adj_square_unique {p q₁ q₂ c₁ c₂ : Point}
    (hq₁ : neighbors p q₁) (hq₂ : neighbors p q₂)
    (hc₁₂ : neighbors c₁ c₂)
    (hc₁p : c₁ ∈ square p) (hc₂p : c₂ ∈ square p)
    (hc₁q₁ : c₁ ∈ square q₁) (hc₂q₁ : c₂ ∈ square q₁)
    (hc₁q₂ : c₁ ∈ square q₂) (hc₂q₂ : c₂ ∈ square q₂) :
    q₁ = q₂ := by
  rw [neighbors_iff] at hq₁ hq₂ hc₁₂
  simp only [mem_square_iff] at hc₁p hc₂p hc₁q₁ hc₂q₁ hc₁q₂ hc₂q₂
  ext <;> omega

/-- In a unit square `square p`, given two adjacent corners `c₁, c₂`, there is at most one
other corner `c ≠ c₂` adjacent to `c₁`. -/
private lemma square_other_neighbor_unique {p c₁ c₂ a b : Point}
    (hc₁ : c₁ ∈ square p) (hc₂ : c₂ ∈ square p)
    (ha : a ∈ square p) (hb : b ∈ square p)
    (h12 : neighbors c₁ c₂) (h1a : neighbors c₁ a) (h1b : neighbors c₁ b)
    (ha2 : a ≠ c₂) (hb2 : b ≠ c₂) :
    a = b := by
  rw [neighbors_iff] at h12 h1a h1b
  simp only [mem_square_iff] at hc₁ hc₂ ha hb
  have ha2' : a.1 ≠ c₂.1 ∨ a.2 ≠ c₂.2 := by
    by_contra h
    push Not at h
    exact ha2 (Prod.ext h.1 h.2)
  have hb2' : b.1 ≠ c₂.1 ∨ b.2 ≠ c₂.2 := by
    by_contra h
    push Not at h
    exact hb2 (Prod.ext h.1 h.2)
  ext <;> omega

/-- Every unit square corner configuration with adjacency relations is a parallelogram. -/
private lemma square_fourth_corner {p c₀₀ c₁₀ c₀₁ c₁₁ : Point}
    (h00 : c₀₀ ∈ square p) (h10 : c₁₀ ∈ square p)
    (h01 : c₀₁ ∈ square p) (h11 : c₁₁ ∈ square p)
    (h1 : neighbors c₀₀ c₁₀) (h2 : neighbors c₀₀ c₀₁)
    (h3 : neighbors c₁₀ c₁₁) (h4 : neighbors c₀₁ c₁₁)
    (hne : c₁₀ ≠ c₀₁) (hne0 : c₁₁ ≠ c₀₀) :
    c₁₁.1 = c₁₀.1 + c₀₁.1 - c₀₀.1 ∧ c₁₁.2 = c₁₀.2 + c₀₁.2 - c₀₀.2 ∧
    ((c₁₀.1 - c₀₀.1 ≠ 0 ∧ c₁₀.2 - c₀₀.2 = 0 ∧ c₀₁.1 - c₀₀.1 = 0 ∧ c₀₁.2 - c₀₀.2 ≠ 0) ∨
     (c₁₀.1 - c₀₀.1 = 0 ∧ c₁₀.2 - c₀₀.2 ≠ 0 ∧ c₀₁.1 - c₀₀.1 ≠ 0 ∧ c₀₁.2 - c₀₀.2 = 0)) := by
  rw [neighbors_iff] at h1 h2 h3 h4
  simp only [mem_square_iff] at h00 h10 h01 h11
  have hne' : c₁₀.1 ≠ c₀₁.1 ∨ c₁₀.2 ≠ c₀₁.2 := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  have hne0' : c₁₁.1 ≠ c₀₀.1 ∨ c₁₁.2 ≠ c₀₀.2 := by
    by_contra h; push Not at h; exact hne0 (Prod.ext h.1 h.2)
  have h10_0 : (c₁₀.1 = p.1 ∨ c₁₀.1 = p.1 + 1) ∧ (c₁₀.2 = p.2 ∨ c₁₀.2 = p.2 + 1) := h10
  have h01_0 : (c₀₁.1 = p.1 ∨ c₀₁.1 = p.1 + 1) ∧ (c₀₁.2 = p.2 ∨ c₀₁.2 = p.2 + 1) := h01
  have h11_0 : (c₁₁.1 = p.1 ∨ c₁₁.1 = p.1 + 1) ∧ (c₁₁.2 = p.2 ∨ c₁₁.2 = p.2 + 1) := h11
  have hdiag : c₁₀.1 + c₀₁.1 = 2 * p.1 + 1 ∧ c₁₀.2 + c₀₁.2 = 2 * p.2 + 1 := by
    rcases h00 with ⟨hx0 | hx0, hy0 | hy0⟩ <;> omega
  have h11_eq : c₁₁.1 = c₁₀.1 + c₀₁.1 - c₀₀.1 ∧ c₁₁.2 = c₁₀.2 + c₀₁.2 - c₀₀.2 := by
    rcases h00 with ⟨hx0 | hx0, hy0 | hy0⟩ <;> omega
  refine ⟨h11_eq.1, h11_eq.2, ?_⟩
  rcases h00 with ⟨hx0 | hx0, hy0 | hy0⟩ <;> omega

/-- Cube-adjacent vertices differ at a unique coordinate. -/
private lemma cubeAdjacent_exists_unique {v w : Vertex} (h : cubeAdjacent v w) :
    ∃ i₀ : Fin 4, v i₀ ≠ w i₀ ∧ ∀ j : Fin 4, j ≠ i₀ → v j = w j := by
  unfold cubeAdjacent at h
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h
  refine ⟨i₀, ?_, ?_⟩
  · have hm : i₀ ∈ Finset.univ.filter (fun i => v i ≠ w i) := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp hm).2
  · intro j hj
    by_contra hne
    have hm : j ∈ Finset.univ.filter (fun i => v i ≠ w i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hi₀, Finset.mem_singleton] at hm
    exact hj hm

private lemma cubeAdjacent_ne {v w : Vertex} (h : cubeAdjacent v w) : v ≠ w := by
  obtain ⟨i₀, hi₀, _⟩ := cubeAdjacent_exists_unique h
  intro heq
  exact hi₀ (congrFun heq i₀)

private lemma cubeAdjacent_symm {v w : Vertex} (h : cubeAdjacent v w) : cubeAdjacent w v := by
  unfold cubeAdjacent at h ⊢
  convert h using 2
  ext i
  simp [ne_comm]

private lemma face_eq_of_val {f h : Face} (heq : ∀ i, f.val i = h.val i) : f = h :=
  Subtype.ext (funext heq)

/-- If `v, w` are cube-adjacent differing at `i₀` and both lie on face `f`, then `f.val i₀ = none`,
and there exists a unique `i₁ ≠ i₀` with `f.val i₁ = none`, and all other coordinates are `some (v j)`. -/
private lemma face_of_edge {v w : Vertex} {i₀ : Fin 4}
    (hdiff : v i₀ ≠ w i₀)
    {f : Face} (hv : onFace v f) (hw : onFace w f) :
    f.val i₀ = none ∧
    ∃ i₁ : Fin 4, i₁ ≠ i₀ ∧ f.val i₁ = none ∧
      ∀ j : Fin 4, j ≠ i₀ → j ≠ i₁ → f.val j = some (v j) := by
  have hi₀ : f.val i₀ = none := by
    cases hfi : f.val i₀ with
    | none => rfl
    | some b => exact (hdiff ((hv i₀ b hfi).trans (hw i₀ b hfi).symm)).elim
  have hmem0 : i₀ ∈ Finset.univ.filter (fun i => f.val i = none) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hcard : ((Finset.univ.filter (fun i => f.val i = none)).erase i₀).card = 1 := by
    rw [Finset.card_erase_of_mem hmem0, f.property]
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hcard
  have hmem1 : i₁ ∈ (Finset.univ.filter (fun i => f.val i = none)).erase i₀ := by
    rw [hi₁]; simp
  obtain ⟨hne10, hfil1⟩ := Finset.mem_erase.mp hmem1
  have hval1 : f.val i₁ = none := (Finset.mem_filter.mp hfil1).2
  refine ⟨hi₀, i₁, hne10, hval1, ?_⟩
  intro j hj0 hj1
  cases hfj : f.val j with
  | none =>
    have hmj : j ∈ (Finset.univ.filter (fun i => f.val i = none)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩⟩
    rw [hi₁, Finset.mem_singleton] at hmj
    exact (hj1 hmj).elim
  | some b =>
    rw [hv j b hfj]

/-- At most 3 faces contain a given cube edge `{v, w}`: among any 4 faces containing `{v, w}`,
two must coincide. -/
private lemma four_faces_on_edge_collision {v w : Vertex} (hvw : cubeAdjacent v w)
    {f₁ f₂ f₃ f₄ : Face}
    (hf₁ : onFace v f₁ ∧ onFace w f₁)
    (hf₂ : onFace v f₂ ∧ onFace w f₂)
    (hf₃ : onFace v f₃ ∧ onFace w f₃)
    (hf₄ : onFace v f₄ ∧ onFace w f₄)
    (h12 : f₁ ≠ f₂) (h34 : f₃ ≠ f₄) :
    f₁ = f₃ ∨ f₁ = f₄ ∨ f₂ = f₃ ∨ f₂ = f₄ := by
  obtain ⟨i₀, hdiff, _⟩ := cubeAdjacent_exists_unique hvw
  obtain ⟨h10, j₁, hj10, hj1n, hj1o⟩ := face_of_edge hdiff hf₁.1 hf₁.2
  obtain ⟨h20, j₂, hj20, hj2n, hj2o⟩ := face_of_edge hdiff hf₂.1 hf₂.2
  obtain ⟨h30, j₃, hj30, hj3n, hj3o⟩ := face_of_edge hdiff hf₃.1 hf₃.2
  obtain ⟨h40, j₄, hj40, hj4n, hj4o⟩ := face_of_edge hdiff hf₄.1 hf₄.2
  have eq_of_idx : ∀ {fa fb : Face} {ja jb : Fin 4},
      fa.val i₀ = none → fb.val i₀ = none →
      fa.val ja = none → fb.val jb = none →
      (∀ k, k ≠ i₀ → k ≠ ja → fa.val k = some (v k)) →
      (∀ k, k ≠ i₀ → k ≠ jb → fb.val k = some (v k)) →
      ja = jb → fa = fb := by
    intro fa fb ja jb ha0 hb0 haj hbj hao hbo hjeq
    subst hjeq
    apply face_eq_of_val
    intro k
    by_cases hk0 : k = i₀
    · subst hk0; rw [ha0, hb0]
    · by_cases hkj : k = ja
      · subst hkj; rw [haj, hbj]
      · rw [hao k hk0 hkj, hbo k hk0 hkj]
  have hne12 : j₁ ≠ j₂ := fun h => h12 (eq_of_idx h10 h20 hj1n hj2n hj1o hj2o h)
  have hne34 : j₃ ≠ j₄ := fun h => h34 (eq_of_idx h30 h40 hj3n hj4n hj3o hj4o h)
  have hcol : j₁ = j₃ ∨ j₁ = j₄ ∨ j₂ = j₃ ∨ j₂ = j₄ := by
    have h0 : i₀.val < 4 := i₀.isLt
    have h1 : j₁.val < 4 := j₁.isLt
    have h2 : j₂.val < 4 := j₂.isLt
    have h3 : j₃.val < 4 := j₃.isLt
    have h4 : j₄.val < 4 := j₄.isLt
    have h10' : j₁.val ≠ i₀.val := fun h => hj10 (Fin.ext h)
    have h20' : j₂.val ≠ i₀.val := fun h => hj20 (Fin.ext h)
    have h30' : j₃.val ≠ i₀.val := fun h => hj30 (Fin.ext h)
    have h40' : j₄.val ≠ i₀.val := fun h => hj40 (Fin.ext h)
    have h12' : j₁.val ≠ j₂.val := fun h => hne12 (Fin.ext h)
    have h34' : j₃.val ≠ j₄.val := fun h => hne34 (Fin.ext h)
    have hv : j₁.val = j₃.val ∨ j₁.val = j₄.val ∨ j₂.val = j₃.val ∨ j₂.val = j₄.val := by omega
    rcases hv with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hcol with h | h | h | h
  · exact Or.inl (eq_of_idx h10 h30 hj1n hj3n hj1o hj3o h)
  · exact Or.inr (Or.inl (eq_of_idx h10 h40 hj1n hj4n hj1o hj4o h))
  · exact Or.inr (Or.inr (Or.inl (eq_of_idx h20 h30 hj2n hj3n hj2o hj3o h)))
  · exact Or.inr (Or.inr (Or.inr (eq_of_idx h20 h40 hj2n hj4n hj2o hj4o h)))

/-- Two distinct faces sharing a cube edge `{v, w}` share no vertex other than `v` and `w`. -/
private lemma shared_vertices_unique {f h : Face} (hfh : f ≠ h)
    {v w u : Vertex} (hvw : cubeAdjacent v w)
    (hvf : onFace v f) (hwf : onFace w f)
    (hvh : onFace v h) (hwh : onFace w h)
    (huf : onFace u f) (huh : onFace u h) :
    u = v ∨ u = w := by
  obtain ⟨i₀, hdiff, hsame⟩ := cubeAdjacent_exists_unique hvw
  obtain ⟨hf0, jf, hjf0, hjfn, hjfo⟩ := face_of_edge hdiff hvf hwf
  obtain ⟨hh0, jh, hjh0, hjhn, hjho⟩ := face_of_edge hdiff hvh hwh
  have hjne : jf ≠ jh := by
    intro hjeq
    apply hfh
    apply face_eq_of_val
    intro k
    by_cases hk0 : k = i₀
    · subst hk0; rw [hf0, hh0]
    · by_cases hkj : k = jf
      · subst hkj; rw [hjfn, hjeq, hjhn]
      · rw [hjfo k hk0 hkj, hjho k hk0 (hjeq ▸ hkj)]
  have hu_other : ∀ k : Fin 4, k ≠ i₀ → u k = v k := by
    intro k hk0
    by_cases hkf : k = jf
    · have hkh : k ≠ jh := hkf ▸ hjne
      exact huh k (v k) (hjho k hk0 hkh)
    · exact huf k (v k) (hjfo k hk0 hkf)
  by_cases hui : u i₀ = v i₀
  · left
    funext k
    by_cases hk0 : k = i₀
    · subst hk0; exact hui
    · exact hu_other k hk0
  · right
    have huw : u i₀ = w i₀ := by
      cases hu0 : u i₀ <;> cases hv0 : v i₀ <;> cases hw0 : w i₀ <;> simp_all
    funext k
    by_cases hk0 : k = i₀
    · subst hk0; exact huw
    · rw [hu_other k hk0, hsame k hk0]

/-- If `realizesWith g b` and `g.Adj f h` and `shared f h v w`, then `corner f` and `corner h`
agree at `v` and at `w`. -/
private lemma corner_eq_on_shared {g : SimpleGraph Face}
    {pos : Face → Point} {corner : Face → Vertex → Point}
    (hglue : ∀ f h, g.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ v w, cubeAdjacent v w ∧ onFace v f ∧ onFace v h ∧ onFace w f ∧ onFace w h ∧
        corner f v = corner h v ∧ corner f w = corner h w)
    {f h : Face} (hadj : g.Adj f h) {v w : Vertex} (hsh : shared f h v w) :
    corner f v = corner h v ∧ corner f w = corner h w := by
  obtain ⟨_, v', w', hvw', hv'f, hv'h, hw'f, hw'h, hcv', hcw'⟩ := hglue f h hadj
  have hfh : f ≠ h := g.ne_of_adj hadj
  have hv_mem := shared_vertices_unique hfh hvw' hv'f hw'f hv'h hw'h hsh.2.1 hsh.2.2.2.1
  have hw_mem := shared_vertices_unique hfh hvw' hv'f hw'f hv'h hw'h hsh.2.2.1 hsh.2.2.2.2
  constructor
  · rcases hv_mem with rfl | rfl <;> assumption
  · rcases hw_mem with rfl | rfl <;> assumption

/-- Part 1 core: every graph realizing a mesh is `allowed`. -/
private lemma allowed_of_realizesWith {g : SimpleGraph Face} {b : Bonds}
    (hr : realizesWith g b) : allowed g := by
  obtain ⟨pos, corner, htree, hpos_inj, hbij, hadj_c, hglue, _⟩ := hr
  refine ⟨htree, ?_, ?_⟩
  · intro f h hadj
    obtain ⟨_, v, w, hvw, hvf, hvh, hwf, hwh, _, _⟩ := hglue f h hadj
    exact ⟨v, w, hvw, hvf, hwf, hvh, hwh⟩
  · intro f h a b' v w hfh hab hsh1 hsh2
    have same_second : ∀ {x y z : Face}, g.Adj x y → g.Adj x z →
        shared x y v w → shared x z v w → y = z := by
      intro x y z hxy hxz hsy hsz
      have hpy := (hglue x y hxy).1
      have hpz := (hglue x z hxz).1
      obtain ⟨hvy, hwy⟩ := corner_eq_on_shared hglue hxy hsy
      obtain ⟨hvz, hwz⟩ := corner_eq_on_shared hglue hxz hsz
      have hcv_x : corner x v ∈ square (pos x) := (hbij x).mapsTo hsy.2.1
      have hcw_x : corner x w ∈ square (pos x) := (hbij x).mapsTo hsy.2.2.1
      have hcv_y : corner x v ∈ square (pos y) := hvy ▸ (hbij y).mapsTo hsy.2.2.2.1
      have hcw_y : corner x w ∈ square (pos y) := hwy ▸ (hbij y).mapsTo hsy.2.2.2.2
      have hcv_z : corner x v ∈ square (pos z) := hvz ▸ (hbij z).mapsTo hsz.2.2.2.1
      have hcw_z : corner x w ∈ square (pos z) := hwz ▸ (hbij z).mapsTo hsz.2.2.2.2
      have hcn : neighbors (corner x v) (corner x w) :=
        (hadj_c x v w hsy.2.1 hsy.2.2.1).mp hsy.1
      exact hpos_inj (adj_square_unique hpy hpz hcn hcv_x hcw_x hcv_y hcw_y hcv_z hcw_z)
    have hsh_symm : ∀ {x y : Face}, shared x y v w → shared y x v w := by
      intro x y ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h4, h5, h2, h3⟩
    have hcol := four_faces_on_edge_collision hsh1.1
      ⟨hsh1.2.1, hsh1.2.2.1⟩ ⟨hsh1.2.2.2.1, hsh1.2.2.2.2⟩
      ⟨hsh2.2.1, hsh2.2.2.1⟩ ⟨hsh2.2.2.2.1, hsh2.2.2.2.2⟩
      (g.ne_of_adj hfh) (g.ne_of_adj hab)
    rcases hcol with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, same_second hfh hab hsh1 hsh2⟩
    · exact Or.inr ⟨rfl, same_second hfh hab.symm hsh1 (hsh_symm hsh2)⟩
    · exact Or.inr ⟨(same_second hfh.symm hab (hsh_symm hsh1) hsh2), rfl⟩
    · exact Or.inl ⟨(same_second hfh.symm hab.symm (hsh_symm hsh1) (hsh_symm hsh2)), rfl⟩

/-- `relabel` is an equivalence relation. -/
private lemma relabel_equivalence : Equivalence relabel := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨vf, ff, h1, h2, h3⟩
    refine ⟨vf.symm, ff.symm, ?_, ?_, ?_⟩
    · intro v w
      simpa using (h1 (vf.symm v) (vf.symm w)).symm
    · intro v f
      simpa using (h2 (vf.symm v) (ff.symm f)).symm
    · intro f h
      simpa using (h3 (ff.symm f) (ff.symm h)).symm
  · rintro a b c ⟨vf₁, ff₁, h11, h12, h13⟩ ⟨vf₂, ff₂, h21, h22, h23⟩
    refine ⟨vf₁.trans vf₂, ff₁.trans ff₂, ?_, ?_, ?_⟩
    · intro v w; exact (h11 v w).trans (h21 (vf₁ v) (vf₁ w))
    · intro v f; exact (h12 v f).trans (h22 (vf₁ v) (ff₁ f))
    · intro f h; exact (h13 f h).trans (h23 (ff₁ f) (ff₁ h))

private lemma relabel_of_quot_eq {a b : TreeCode}
    (h : Quot.mk relabel a = Quot.mk relabel b) : relabel a b := by
  let P : TreeOrbit → Prop :=
    Quot.lift (fun x => relabel a x) (fun x y hxy => propext
      ⟨fun hax => relabel_equivalence.trans hax hxy,
       fun hay => relabel_equivalence.trans hay (relabel_equivalence.symm hxy)⟩)
  have ha : P (Quot.mk relabel a) := relabel_equivalence.refl a
  rw [h] at ha
  exact ha

/-- Affine grid isometries: `swap` swaps coordinates, `sx, sy ∈ {-1, 1}` flip signs, `(tx, ty)` translates. -/
private structure GridIso where
  swap : Bool
  sx : ℤ
  sy : ℤ
  hsx : sx = 1 ∨ sx = -1
  hsy : sy = 1 ∨ sy = -1
  tx : ℤ
  ty : ℤ

private def GridIso.lin (T : GridIso) (p : Point) : Point :=
  if T.swap then (T.sx * p.2, T.sy * p.1) else (T.sx * p.1, T.sy * p.2)

private def GridIso.applyPt (T : GridIso) (p : Point) : Point :=
  let q := T.lin p
  (q.1 + T.tx, q.2 + T.ty)

private def GridIso.applySq (T : GridIso) (p : Point) : Point :=
  let q := T.lin p
  (q.1 + T.tx + (if T.sx = -1 then -1 else 0),
   q.2 + T.ty + (if T.sy = -1 then -1 else 0))

private lemma GridIso.applyPt_injective (T : GridIso) : Function.Injective T.applyPt := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
    simp [GridIso.applyPt, GridIso.lin, hs, hx, hy] at h1 h2 <;> ext <;> omega

private lemma GridIso.applySq_bijective (T : GridIso) : Function.Bijective T.applySq := by
  constructor
  · intro p q h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
      simp [GridIso.applySq, GridIso.lin, hs, hx, hy] at h1 h2 <;> ext <;> omega
  · intro q
    let dx : ℤ := if T.sx = -1 then -1 else 0
    let dy : ℤ := if T.sy = -1 then -1 else 0
    let rx : ℤ := q.1 - T.tx - dx
    let ry : ℤ := q.2 - T.ty - dy
    refine ⟨if T.swap then (T.sy * ry, T.sx * rx) else (T.sx * rx, T.sy * ry), ?_⟩
    cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
      simp [GridIso.applySq, GridIso.lin, hs, hx, hy, dx, dy, rx, ry] <;> ext <;> omega

private noncomputable def GridIso.sqEquiv (T : GridIso) : Point ≃ Point :=
  Equiv.ofBijective T.applySq T.applySq_bijective

private lemma GridIso.applyPt_neighbors (T : GridIso) (p q : Point) :
    neighbors p q ↔ neighbors (T.applyPt p) (T.applyPt q) := by
  rw [neighbors_iff, neighbors_iff]
  cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
    simp [GridIso.applyPt, GridIso.lin, hs, hx, hy] <;> omega

private lemma GridIso.applySq_neighbors (T : GridIso) (p q : Point) :
    neighbors p q ↔ neighbors (T.applySq p) (T.applySq q) := by
  rw [neighbors_iff, neighbors_iff]
  cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
    simp [GridIso.applySq, GridIso.lin, hs, hx, hy] <;> omega

private lemma GridIso.applyPt_mem_square (T : GridIso) (p c : Point) :
    c ∈ square p → T.applyPt c ∈ square (T.applySq p) := by
  intro hc
  simp only [mem_square_iff] at hc ⊢
  cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
    simp [GridIso.applyPt, GridIso.applySq, GridIso.lin, hs, hx, hy] <;> omega

private lemma GridIso.applyPt_add_sub (T : GridIso) (a b c : Point) :
    T.applyPt (b.1 + c.1 - a.1, b.2 + c.2 - a.2) =
      ((T.applyPt b).1 + (T.applyPt c).1 - (T.applyPt a).1,
       (T.applyPt b).2 + (T.applyPt c).2 - (T.applyPt a).2) := by
  cases hs : T.swap <;> rcases T.hsx with hx | hx <;> rcases T.hsy with hy | hy <;>
    simp [GridIso.applyPt, GridIso.lin, hs, hx, hy] <;> constructor <;> ring

private lemma sign_mul_spec {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    (v * u = 1 ∨ v * u = -1) ∧ (v * u) * u = v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Given two pairs of orthogonal unit displacements `(u₁, u₂)` and `(v₁, v₂)` from `c₀` and `d₀`,
construct a `GridIso` mapping `c₀ ↦ d₀`, `c₀ + u₁ ↦ d₀ + v₁`, and `c₀ + u₂ ↦ d₀ + v₂`. -/
private lemma exists_gridIso_of_frame (c₀ c₁ c₂ d₀ d₁ d₂ : Point)
    (hc1 : neighbors c₀ c₁) (hc2 : neighbors c₀ c₂)
    (hd1 : neighbors d₀ d₁) (hd2 : neighbors d₀ d₂)
    (hco : (c₁.1 - c₀.1 ≠ 0 ∧ c₁.2 - c₀.2 = 0 ∧ c₂.1 - c₀.1 = 0 ∧ c₂.2 - c₀.2 ≠ 0) ∨
           (c₁.1 - c₀.1 = 0 ∧ c₁.2 - c₀.2 ≠ 0 ∧ c₂.1 - c₀.1 ≠ 0 ∧ c₂.2 - c₀.2 = 0))
    (hdo : (d₁.1 - d₀.1 ≠ 0 ∧ d₁.2 - d₀.2 = 0 ∧ d₂.1 - d₀.1 = 0 ∧ d₂.2 - d₀.2 ≠ 0) ∨
           (d₁.1 - d₀.1 = 0 ∧ d₁.2 - d₀.2 ≠ 0 ∧ d₂.1 - d₀.1 ≠ 0 ∧ d₂.2 - d₀.2 = 0)) :
    ∃ T : GridIso, T.applyPt c₀ = d₀ ∧ T.applyPt c₁ = d₁ ∧ T.applyPt c₂ = d₂ := by
  rw [neighbors_iff] at hc1 hc2 hd1 hd2
  rcases hco with ⟨hc1x, hc1y, hc2x, hc2y⟩ | ⟨hc1x, hc1y, hc2x, hc2y⟩ <;>
  rcases hdo with ⟨hd1x, hd1y, hd2x, hd2y⟩ | ⟨hd1x, hd1y, hd2x, hd2y⟩
  · have hu1 : c₁.1 - c₀.1 = 1 ∨ c₁.1 - c₀.1 = -1 := by omega
    have hu2 : c₂.2 - c₀.2 = 1 ∨ c₂.2 - c₀.2 = -1 := by omega
    have hv1 : d₁.1 - d₀.1 = 1 ∨ d₁.1 - d₀.1 = -1 := by omega
    have hv2 : d₂.2 - d₀.2 = 1 ∨ d₂.2 - d₀.2 = -1 := by omega
    obtain ⟨hsx, hsx_mul⟩ := sign_mul_spec hu1 hv1
    obtain ⟨hsy, hsy_mul⟩ := sign_mul_spec hu2 hv2
    let sx : ℤ := (d₁.1 - d₀.1) * (c₁.1 - c₀.1)
    let sy : ℤ := (d₂.2 - d₀.2) * (c₂.2 - c₀.2)
    refine ⟨⟨false, sx, sy, hsx, hsy, d₀.1 - sx * c₀.1, d₀.2 - sy * c₀.2⟩, ?_, ?_, ?_⟩
    · ext <;> simp [GridIso.applyPt, GridIso.lin]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, Bool.false_eq_true, ↓reduceIte]
      · change sx * c₁.1 + (d₀.1 - sx * c₀.1) = d₁.1
        have : sx * c₁.1 - sx * c₀.1 = sx * (c₁.1 - c₀.1) := by ring
        linarith [hsx_mul]
      · change sy * c₁.2 + (d₀.2 - sy * c₀.2) = d₁.2
        have : c₁.2 = c₀.2 := by omega
        rw [this]; omega
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, Bool.false_eq_true, ↓reduceIte]
      · change sx * c₂.1 + (d₀.1 - sx * c₀.1) = d₂.1
        have : c₂.1 = c₀.1 := by omega
        rw [this]; omega
      · change sy * c₂.2 + (d₀.2 - sy * c₀.2) = d₂.2
        have : sy * c₂.2 - sy * c₀.2 = sy * (c₂.2 - c₀.2) := by ring
        linarith [hsy_mul]
  · have hu1 : c₁.1 - c₀.1 = 1 ∨ c₁.1 - c₀.1 = -1 := by omega
    have hu2 : c₂.2 - c₀.2 = 1 ∨ c₂.2 - c₀.2 = -1 := by omega
    have hv1 : d₁.2 - d₀.2 = 1 ∨ d₁.2 - d₀.2 = -1 := by omega
    have hv2 : d₂.1 - d₀.1 = 1 ∨ d₂.1 - d₀.1 = -1 := by omega
    obtain ⟨hsx, hsx_mul⟩ := sign_mul_spec hu2 hv2
    obtain ⟨hsy, hsy_mul⟩ := sign_mul_spec hu1 hv1
    let sx : ℤ := (d₂.1 - d₀.1) * (c₂.2 - c₀.2)
    let sy : ℤ := (d₁.2 - d₀.2) * (c₁.1 - c₀.1)
    refine ⟨⟨true, sx, sy, hsx, hsy, d₀.1 - sx * c₀.2, d₀.2 - sy * c₀.1⟩, ?_, ?_, ?_⟩
    · ext <;> simp [GridIso.applyPt, GridIso.lin]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, ↓reduceIte]
      · change sx * c₁.2 + (d₀.1 - sx * c₀.2) = d₁.1
        have : c₁.2 = c₀.2 := by omega
        rw [this]; omega
      · change sy * c₁.1 + (d₀.2 - sy * c₀.1) = d₁.2
        have : sy * c₁.1 - sy * c₀.1 = sy * (c₁.1 - c₀.1) := by ring
        linarith [hsy_mul]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, ↓reduceIte]
      · change sx * c₂.2 + (d₀.1 - sx * c₀.2) = d₂.1
        have : sx * c₂.2 - sx * c₀.2 = sx * (c₂.2 - c₀.2) := by ring
        linarith [hsx_mul]
      · change sy * c₂.1 + (d₀.2 - sy * c₀.1) = d₂.2
        have : c₂.1 = c₀.1 := by omega
        rw [this]; omega
  · have hu1 : c₁.2 - c₀.2 = 1 ∨ c₁.2 - c₀.2 = -1 := by omega
    have hu2 : c₂.1 - c₀.1 = 1 ∨ c₂.1 - c₀.1 = -1 := by omega
    have hv1 : d₁.1 - d₀.1 = 1 ∨ d₁.1 - d₀.1 = -1 := by omega
    have hv2 : d₂.2 - d₀.2 = 1 ∨ d₂.2 - d₀.2 = -1 := by omega
    obtain ⟨hsx, hsx_mul⟩ := sign_mul_spec hu1 hv1
    obtain ⟨hsy, hsy_mul⟩ := sign_mul_spec hu2 hv2
    let sx : ℤ := (d₁.1 - d₀.1) * (c₁.2 - c₀.2)
    let sy : ℤ := (d₂.2 - d₀.2) * (c₂.1 - c₀.1)
    refine ⟨⟨true, sx, sy, hsx, hsy, d₀.1 - sx * c₀.2, d₀.2 - sy * c₀.1⟩, ?_, ?_, ?_⟩
    · ext <;> simp [GridIso.applyPt, GridIso.lin]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, ↓reduceIte]
      · change sx * c₁.2 + (d₀.1 - sx * c₀.2) = d₁.1
        have : sx * c₁.2 - sx * c₀.2 = sx * (c₁.2 - c₀.2) := by ring
        linarith [hsx_mul]
      · change sy * c₁.1 + (d₀.2 - sy * c₀.1) = d₁.2
        have : c₁.1 = c₀.1 := by omega
        rw [this]; omega
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, ↓reduceIte]
      · change sx * c₂.2 + (d₀.1 - sx * c₀.2) = d₂.1
        have : c₂.2 = c₀.2 := by omega
        rw [this]; omega
      · change sy * c₂.1 + (d₀.2 - sy * c₀.1) = d₂.2
        have : sy * c₂.1 - sy * c₀.1 = sy * (c₂.1 - c₀.1) := by ring
        linarith [hsy_mul]
  · have hu1 : c₁.2 - c₀.2 = 1 ∨ c₁.2 - c₀.2 = -1 := by omega
    have hu2 : c₂.1 - c₀.1 = 1 ∨ c₂.1 - c₀.1 = -1 := by omega
    have hv1 : d₁.2 - d₀.2 = 1 ∨ d₁.2 - d₀.2 = -1 := by omega
    have hv2 : d₂.1 - d₀.1 = 1 ∨ d₂.1 - d₀.1 = -1 := by omega
    obtain ⟨hsx, hsx_mul⟩ := sign_mul_spec hu2 hv2
    obtain ⟨hsy, hsy_mul⟩ := sign_mul_spec hu1 hv1
    let sx : ℤ := (d₂.1 - d₀.1) * (c₂.1 - c₀.1)
    let sy : ℤ := (d₁.2 - d₀.2) * (c₁.2 - c₀.2)
    refine ⟨⟨false, sx, sy, hsx, hsy, d₀.1 - sx * c₀.1, d₀.2 - sy * c₀.2⟩, ?_, ?_, ?_⟩
    · ext <;> simp [GridIso.applyPt, GridIso.lin]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, Bool.false_eq_true, ↓reduceIte]
      · change sx * c₁.1 + (d₀.1 - sx * c₀.1) = d₁.1
        have : c₁.1 = c₀.1 := by omega
        rw [this]; omega
      · change sy * c₁.2 + (d₀.2 - sy * c₀.2) = d₁.2
        have : sy * c₁.2 - sy * c₀.2 = sy * (c₁.2 - c₀.2) := by ring
        linarith [hsy_mul]
    · ext <;> simp only [GridIso.applyPt, GridIso.lin, Bool.false_eq_true, ↓reduceIte]
      · change sx * c₂.1 + (d₀.1 - sx * c₀.1) = d₂.1
        have : sx * c₂.1 - sx * c₀.1 = sx * (c₂.1 - c₀.1) := by ring
        linarith [hsx_mul]
      · change sy * c₂.2 + (d₀.2 - sy * c₀.2) = d₂.2
        have : c₂.2 = c₀.2 := by omega
        rw [this]; omega

/-- Concrete root face: first two coordinates free, last two fixed to `false`. -/
private def rootFace : Face :=
  ⟨fun i => if i.val < 2 then none else some false, by decide⟩

private def rv00 : Vertex := fun _ => false
private def rv10 : Vertex := fun i => decide (i = 0)
private def rv01 : Vertex := fun i => decide (i = 1)
private def rv11 : Vertex := fun i => decide (i = 0 ∨ i = 1)

private lemma onFace_rootFace_iff (v : Vertex) :
    onFace v rootFace ↔ v = rv00 ∨ v = rv10 ∨ v = rv01 ∨ v = rv11 := by
  constructor
  · intro hv
    have h2 : v 2 = false := hv 2 false (by decide)
    have h3 : v 3 = false := hv 3 false (by decide)
    cases h0 : v 0 <;> cases h1 : v 1
    · left; funext i; fin_cases i <;> simp [rv00, h0, h1, h2, h3]
    · right; right; left; funext i; fin_cases i <;> simp [rv01, h0, h1, h2, h3]
    · right; left; funext i; fin_cases i <;> simp [rv10, h0, h1, h2, h3]
    · right; right; right; funext i; fin_cases i <;> simp [rv11, h0, h1, h2, h3]
  · rintro (rfl | rfl | rfl | rfl) <;>
      (intro i b hb; fin_cases i <;> simp [rootFace] at hb <;> subst hb <;> decide)

/-- Every vertex on a face `h` that also contains cube-adjacent `v, w` is either `v`, `w`,
adjacent to `v` (and `≠ w`), or adjacent to `w` (and `≠ v`). -/
private lemma face_vertex_cases {h : Face} {v w u : Vertex}
    (hvw : cubeAdjacent v w)
    (hvh : onFace v h) (hwh : onFace w h) (huh : onFace u h) :
    u = v ∨ u = w ∨ (u ≠ w ∧ cubeAdjacent v u) ∨ (u ≠ v ∧ cubeAdjacent w u) := by
  obtain ⟨i₀, hdiff, hsame⟩ := cubeAdjacent_exists_unique hvw
  obtain ⟨hh0, i₁, hi10, hi1n, hi1o⟩ := face_of_edge hdiff hvh hwh
  have hu_other : ∀ k : Fin 4, k ≠ i₀ → k ≠ i₁ → u k = v k := fun k hk0 hk1 =>
    huh k (v k) (hi1o k hk0 hk1)
  have hv_w_i1 : w i₁ = v i₁ := (hsame i₁ hi10).symm
  by_cases hui1 : u i₁ = v i₁
  · by_cases hui0 : u i₀ = v i₀
    · left
      funext k
      by_cases hk0 : k = i₀
      · subst hk0; exact hui0
      · by_cases hk1 : k = i₁
        · subst hk1; exact hui1
        · exact hu_other k hk0 hk1
    · right; left
      have huw0 : u i₀ = w i₀ := by
        cases a : u i₀ <;> cases b : v i₀ <;> cases c : w i₀ <;> simp_all
      funext k
      by_cases hk0 : k = i₀
      · subst hk0; exact huw0
      · by_cases hk1 : k = i₁
        · subst hk1; rw [hui1, hv_w_i1]
        · rw [hu_other k hk0 hk1, hsame k hk0]
  · by_cases hui0 : u i₀ = v i₀
    · right; right; left
      refine ⟨?_, ?_⟩
      · intro huw
        exact hui1 (by rw [huw, hv_w_i1])
      · unfold cubeAdjacent
        have hfil : Finset.univ.filter (fun k => v k ≠ u k) = {i₁} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hne
            by_contra hk1
            by_cases hk0 : k = i₀
            · subst hk0; exact hne hui0.symm
            · exact hne (hu_other k hk0 hk1).symm
          · rintro rfl; exact Ne.symm hui1
        rw [hfil]; simp
    · right; right; right
      have huw0 : u i₀ = w i₀ := by
        cases a : u i₀ <;> cases b : v i₀ <;> cases c : w i₀ <;> simp_all
      refine ⟨?_, ?_⟩
      · intro huv
        exact hui1 (by rw [huv])
      · unfold cubeAdjacent
        have hfil : Finset.univ.filter (fun k => w k ≠ u k) = {i₁} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hne
            by_contra hk1
            by_cases hk0 : k = i₀
            · subst hk0; exact hne huw0.symm
            · exact hne ((hsame k hk0).symm.trans (hu_other k hk0 hk1).symm)
          · rintro rfl; rw [hv_w_i1]; exact Ne.symm hui1
        rw [hfil]; simp

/-- Part 2 core: relabeled realizations yield congruent bond sets. -/
private lemma congruent_of_relabel {g₁ g₂ : TreeCode} {b₁ b₂ : Bonds}
    (hrel : relabel g₁ g₂)
    (hr₁ : realizesWith g₁.val b₁) (hr₂ : realizesWith g₂.val b₂) :
    congruent b₁ b₂ := by
  obtain ⟨vf, ff, hvf_adj, hvf_on, hff_adj⟩ := hrel
  obtain ⟨pos₁, corner₁, htree₁, _, hbij₁, hadj₁, hglue₁, hbonds₁⟩ := hr₁
  obtain ⟨pos₂, corner₂, _, _, hbij₂, hadj₂, hglue₂, hbonds₂⟩ := hr₂
  -- Step 1: build GridIso matching rootFace to ff rootFace
  have hon00 : onFace rv00 rootFace := (onFace_rootFace_iff rv00).mpr (Or.inl rfl)
  have hon10 : onFace rv10 rootFace := (onFace_rootFace_iff rv10).mpr (Or.inr (Or.inl rfl))
  have hon01 : onFace rv01 rootFace := (onFace_rootFace_iff rv01).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hon11 : onFace rv11 rootFace := (onFace_rootFace_iff rv11).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hadj_00_10 : cubeAdjacent rv00 rv10 := by unfold cubeAdjacent; decide
  have hadj_00_01 : cubeAdjacent rv00 rv01 := by unfold cubeAdjacent; decide
  have hadj_10_11 : cubeAdjacent rv10 rv11 := by unfold cubeAdjacent; decide
  have hadj_01_11 : cubeAdjacent rv01 rv11 := by unfold cubeAdjacent; decide
  have hne_10_01 : rv10 ≠ rv01 := by decide
  have hne_11_00 : rv11 ≠ rv00 := by decide
  let c00 := corner₁ rootFace rv00
  let c10 := corner₁ rootFace rv10
  let c01 := corner₁ rootFace rv01
  let c11 := corner₁ rootFace rv11
  let d00 := corner₂ (ff rootFace) (vf rv00)
  let d10 := corner₂ (ff rootFace) (vf rv10)
  let d01 := corner₂ (ff rootFace) (vf rv01)
  let d11 := corner₂ (ff rootFace) (vf rv11)
  have hc_frame := square_fourth_corner
    ((hbij₁ rootFace).mapsTo hon00) ((hbij₁ rootFace).mapsTo hon10)
    ((hbij₁ rootFace).mapsTo hon01) ((hbij₁ rootFace).mapsTo hon11)
    ((hadj₁ rootFace _ _ hon00 hon10).mp hadj_00_10)
    ((hadj₁ rootFace _ _ hon00 hon01).mp hadj_00_01)
    ((hadj₁ rootFace _ _ hon10 hon11).mp hadj_10_11)
    ((hadj₁ rootFace _ _ hon01 hon11).mp hadj_01_11)
    (fun h => hne_10_01 ((hbij₁ rootFace).injOn hon10 hon01 h))
    (fun h => hne_11_00 ((hbij₁ rootFace).injOn hon11 hon00 h))
  have hd_frame := square_fourth_corner
    ((hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon00))
    ((hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon10))
    ((hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon01))
    ((hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon11))
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon10)).mp
      ((hvf_adj _ _).mp hadj_00_10))
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon01)).mp
      ((hvf_adj _ _).mp hadj_00_01))
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon10) ((hvf_on _ _).mp hon11)).mp
      ((hvf_adj _ _).mp hadj_10_11))
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon01) ((hvf_on _ _).mp hon11)).mp
      ((hvf_adj _ _).mp hadj_01_11))
    (fun h => hne_10_01 (vf.injective ((hbij₂ (ff rootFace)).injOn
      ((hvf_on _ _).mp hon10) ((hvf_on _ _).mp hon01) h)))
    (fun h => hne_11_00 (vf.injective ((hbij₂ (ff rootFace)).injOn
      ((hvf_on _ _).mp hon11) ((hvf_on _ _).mp hon00) h)))
  obtain ⟨T, hT00, hT10, hT01⟩ := exists_gridIso_of_frame c00 c10 c01 d00 d10 d01
    ((hadj₁ rootFace _ _ hon00 hon10).mp hadj_00_10)
    ((hadj₁ rootFace _ _ hon00 hon01).mp hadj_00_01)
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon10)).mp
      ((hvf_adj _ _).mp hadj_00_10))
    ((hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon01)).mp
      ((hvf_adj _ _).mp hadj_00_01))
    hc_frame.2.2 hd_frame.2.2
  have hT11 : T.applyPt c11 = d11 := by
    have hc11_eq : c11 = (c10.1 + c01.1 - c00.1, c10.2 + c01.2 - c00.2) :=
      Prod.ext hc_frame.1 hc_frame.2.1
    have hd11_eq : d11 = (d10.1 + d01.1 - d00.1, d10.2 + d01.2 - d00.2) :=
      Prod.ext hd_frame.1 hd_frame.2.1
    rw [hc11_eq, T.applyPt_add_sub, hT00, hT10, hT01, ← hd11_eq]
  -- Base property on rootFace
  have hroot_corner : ∀ v, onFace v rootFace → T.applyPt (corner₁ rootFace v) = corner₂ (ff rootFace) (vf v) := by
    intro v hv
    rcases (onFace_rootFace_iff v).mp hv with rfl | rfl | rfl | rfl
    · exact hT00
    · exact hT10
    · exact hT01
    · exact hT11
  have hroot_pos : T.applySq (pos₁ rootFace) = pos₂ (ff rootFace) := by
    apply square_eq_of_three_corners (a := d00) (b := d10) (c := d01)
    · rw [← hT00]; exact T.applyPt_mem_square _ _ ((hbij₁ rootFace).mapsTo hon00)
    · rw [← hT10]; exact T.applyPt_mem_square _ _ ((hbij₁ rootFace).mapsTo hon10)
    · rw [← hT01]; exact T.applyPt_mem_square _ _ ((hbij₁ rootFace).mapsTo hon01)
    · exact (hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon00)
    · exact (hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon10)
    · exact (hbij₂ (ff rootFace)).mapsTo ((hvf_on _ _).mp hon01)
    · exact (hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon10)).mp
        ((hvf_adj _ _).mp hadj_00_10)
    · exact (hadj₂ (ff rootFace) _ _ ((hvf_on _ _).mp hon00) ((hvf_on _ _).mp hon01)).mp
        ((hvf_adj _ _).mp hadj_00_01)
    · intro h
      exact hne_10_01 (vf.injective ((hbij₂ (ff rootFace)).injOn
        ((hvf_on _ _).mp hon10) ((hvf_on _ _).mp hon01) h))
  -- Step 2: propagation along any edge of g₁
  have hstep : ∀ {f h : Face}, g₁.val.Adj f h →
      (T.applySq (pos₁ f) = pos₂ (ff f) ∧
        ∀ v, onFace v f → T.applyPt (corner₁ f v) = corner₂ (ff f) (vf v)) →
      (T.applySq (pos₁ h) = pos₂ (ff h) ∧
        ∀ v, onFace v h → T.applyPt (corner₁ h v) = corner₂ (ff h) (vf v)) := by
    intro f h hadj ⟨hfpos, hfc⟩
    obtain ⟨hnp1, v, w, hvw, hvf, hvh, hwf, hwh, hcv1, hcw1⟩ := hglue₁ f h hadj
    have hadj2 : g₂.val.Adj (ff f) (ff h) := (hff_adj f h).mp hadj
    have hnp2 : neighbors (pos₂ (ff f)) (pos₂ (ff h)) := (hglue₂ (ff f) (ff h) hadj2).1
    have hsh2 : shared (ff f) (ff h) (vf v) (vf w) :=
      ⟨(hvf_adj v w).mp hvw, (hvf_on v f).mp hvf, (hvf_on w f).mp hwf,
       (hvf_on v h).mp hvh, (hvf_on w h).mp hwh⟩
    obtain ⟨hcv2, hcw2⟩ := corner_eq_on_shared hglue₂ hadj2 hsh2
    have hTv : T.applyPt (corner₁ h v) = corner₂ (ff h) (vf v) := by
      rw [← hcv1, hfc v hvf, hcv2]
    have hTw : T.applyPt (corner₁ h w) = corner₂ (ff h) (vf w) := by
      rw [← hcw1, hfc w hwf, hcw2]
    have hpos_h : T.applySq (pos₁ h) = pos₂ (ff h) := by
      apply adj_square_unique (p := pos₂ (ff f))
        (c₁ := corner₂ (ff h) (vf v)) (c₂ := corner₂ (ff h) (vf w))
      · rw [← hfpos]; exact (T.applySq_neighbors _ _).mp hnp1
      · exact hnp2
      · exact (hadj₂ (ff h) _ _ ((hvf_on v h).mp hvh) ((hvf_on w h).mp hwh)).mp ((hvf_adj v w).mp hvw)
      · rw [← hcv2]; exact (hbij₂ (ff f)).mapsTo ((hvf_on v f).mp hvf)
      · rw [← hcw2]; exact (hbij₂ (ff f)).mapsTo ((hvf_on w f).mp hwf)
      · rw [← hTv]; exact T.applyPt_mem_square _ _ ((hbij₁ h).mapsTo hvh)
      · rw [← hTw]; exact T.applyPt_mem_square _ _ ((hbij₁ h).mapsTo hwh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on v h).mp hvh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on w h).mp hwh)
    refine ⟨hpos_h, ?_⟩
    intro u huh
    rcases face_vertex_cases hvw hvh hwh huh with rfl | rfl | ⟨huw, hvu⟩ | ⟨huv, hwu⟩
    · exact hTv
    · exact hTw
    · apply square_other_neighbor_unique (p := pos₂ (ff h))
        (c₁ := corner₂ (ff h) (vf v)) (c₂ := corner₂ (ff h) (vf w))
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on v h).mp hvh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on w h).mp hwh)
      · rw [← hpos_h]; exact T.applyPt_mem_square _ _ ((hbij₁ h).mapsTo huh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on u h).mp huh)
      · exact (hadj₂ (ff h) _ _ ((hvf_on v h).mp hvh) ((hvf_on w h).mp hwh)).mp ((hvf_adj v w).mp hvw)
      · rw [← hTv]; exact (T.applyPt_neighbors _ _).mp ((hadj₁ h _ _ hvh huh).mp hvu)
      · exact (hadj₂ (ff h) _ _ ((hvf_on v h).mp hvh) ((hvf_on u h).mp huh)).mp ((hvf_adj v u).mp hvu)
      · rw [← hTw]; intro heq; exact huw ((hbij₁ h).injOn huh hwh (T.applyPt_injective heq))
      · intro heq; exact huw (vf.injective ((hbij₂ (ff h)).injOn
          ((hvf_on u h).mp huh) ((hvf_on w h).mp hwh) heq))
    · apply square_other_neighbor_unique (p := pos₂ (ff h))
        (c₁ := corner₂ (ff h) (vf w)) (c₂ := corner₂ (ff h) (vf v))
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on w h).mp hwh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on v h).mp hvh)
      · rw [← hpos_h]; exact T.applyPt_mem_square _ _ ((hbij₁ h).mapsTo huh)
      · exact (hbij₂ (ff h)).mapsTo ((hvf_on u h).mp huh)
      · exact (hadj₂ (ff h) _ _ ((hvf_on w h).mp hwh) ((hvf_on v h).mp hvh)).mp
          ((hvf_adj w v).mp (cubeAdjacent_symm hvw))
      · rw [← hTw]; exact (T.applyPt_neighbors _ _).mp ((hadj₁ h _ _ hwh huh).mp hwu)
      · exact (hadj₂ (ff h) _ _ ((hvf_on w h).mp hwh) ((hvf_on u h).mp huh)).mp ((hvf_adj w u).mp hwu)
      · rw [← hTv]; intro heq; exact huv ((hbij₁ h).injOn huh hvh (T.applyPt_injective heq))
      · intro heq; exact huv (vf.injective ((hbij₂ (ff h)).injOn
          ((hvf_on u h).mp huh) ((hvf_on v h).mp hvh) heq))
  -- Step 3: walk induction from rootFace to every face
  have hall : ∀ f : Face,
      T.applySq (pos₁ f) = pos₂ (ff f) ∧
        ∀ v, onFace v f → T.applyPt (corner₁ f v) = corner₂ (ff f) (vf v) := by
    intro f
    obtain ⟨w⟩ := htree₁.connected rootFace f
    have hwalk : ∀ {a b : Face}, g₁.val.Walk a b →
        (T.applySq (pos₁ a) = pos₂ (ff a) ∧
          ∀ v, onFace v a → T.applyPt (corner₁ a v) = corner₂ (ff a) (vf v)) →
        (T.applySq (pos₁ b) = pos₂ (ff b) ∧
          ∀ v, onFace v b → T.applyPt (corner₁ b v) = corner₂ (ff b) (vf v)) := by
      intro a b wk ha
      induction wk with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hstep hadj ha)
    exact hwalk w ⟨hroot_pos, hroot_corner⟩
  -- Step 4: conclude congruent b₁ b₂ using T.sqEquiv
  refine ⟨T.sqEquiv, fun p q => T.applySq_neighbors p q, ?_⟩
  intro p q
  rw [hbonds₁, hbonds₂]
  constructor
  · rintro ⟨f, h, hadj, rfl, rfl⟩
    exact ⟨ff f, ff h, (hff_adj f h).mp hadj, (hall f).1.symm, (hall h).1.symm⟩
  · rintro ⟨f', h', hadj', hf', hh'⟩
    refine ⟨ff.symm f', ff.symm h', ?_, ?_, ?_⟩
    · exact (hff_adj _ _).mpr (by simpa using hadj')
    · apply T.sqEquiv.injective
      change T.applySq (pos₁ (ff.symm f')) = T.applySq p
      rw [(hall (ff.symm f')).1, Equiv.apply_symm_apply]
      exact hf'
    · apply T.sqEquiv.injective
      change T.applySq (pos₁ (ff.symm h')) = T.applySq q
      rw [(hall (ff.symm h')).1, Equiv.apply_symm_apply]
      exact hh'

end OMA.P_mo_428499_R1_H1

theorem OMA.solution : OMA.R_mo_428499_R1.H1 := by
  open OMA.S_mo_428499 OMA.P_mo_428499_R1_H1 in
  constructor
  · intro m
    obtain ⟨b, ⟨g, hr⟩, hmb⟩ := m.property
    let tc : TreeCode := ⟨g, allowed_of_realizesWith hr⟩
    exact ⟨Quot.mk relabel tc, tc, b, rfl, hr, hmb⟩
  · intro t m n hm hn
    obtain ⟨g₁, b₁, ht₁, hr₁, hmb₁⟩ := hm
    obtain ⟨g₂, b₂, ht₂, hr₂, hnb₂⟩ := hn
    have hrel : relabel g₁ g₂ := relabel_of_quot_eq (ht₁.trans ht₂.symm)
    have hcong : congruent b₁ b₂ := congruent_of_relabel hrel hr₁ hr₂
    exact Subtype.ext (hmb₁.symm.trans ((Quot.sound hcong).trans hnb₂))
