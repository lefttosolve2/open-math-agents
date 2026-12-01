import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

private abbrev Dir := Fin 3 × Fin 3 × Fin 3

private def coord (u : Fin 3) : ℤ := u.val-1

private def dotZ (a b : Dir) : ℤ :=
  coord a.1*coord b.1 + coord a.2.1*coord b.2.1 + coord a.2.2*coord b.2.2

private def normZ (a : Dir) : ℤ := dotZ a a

private def dirs : Finset Dir :=
  Finset.univ.filter fun a => normZ a=1 ∨ normZ a=2

private theorem dirCount : dirs.card=18 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem dotCert :
    ∀ a b : Dir, a ∈ dirs → b ∈ dirs → a ≠ b →
      dotZ a b ≤ 1 ∧ (normZ a=1 → normZ b=1 → dotZ a b ≤ 0) := by
  decide +kernel

private noncomputable def scale (a : Dir) : ℝ :=
  if normZ a=1 then 1 else 1/Real.sqrt 2

private noncomputable def point (a : Dir) : Point :=
  (scale a * (coord a.1 : ℝ), scale a * (coord a.2.1 : ℝ), scale a * (coord a.2.2 : ℝ))

private theorem dotFormula (a b : Dir) :
    dot (point a) (point b) = scale a * scale b * (dotZ a b : ℝ) := by
  dsimp [dot,point,dotZ]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  classical
  let r := Real.sqrt 2
  have hpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hr₁ : 1≤r := by
    apply (sq_le_sq₀ (by norm_num) hpos.le).mp
    norm_num [hr]
  have hr₂ : r<2 := by
    apply (sq_lt_sq₀ hpos.le (by norm_num)).mp
    norm_num [hr]
  have hhalf : 1/r=r/2 := by
    field_simp
    nlinarith only [hr]
  have hsq : (1/r)*(1/r)=1/2 := by
    field_simp
    nlinarith only [hr]
  have hnorm (a : Dir) (ha : a∈dirs) : dot (point a) (point a)=1 := by
    rw [dotFormula]
    have h := (Finset.mem_filter.mp ha).2
    change scale a * scale a * (normZ a : ℝ) = 1
    rcases h with h | h
    · simp [scale,h]
    · simp only [scale,h,show (2 : ℤ) ≠ 1 by decide,if_false,Int.cast_ofNat]
      change (1/r)*(1/r)*2=1
      rw [hsq]
      norm_num
  have hb (a b : Dir) (ha : a∈dirs) (hb : b∈dirs) (hne : a≠b) :
      dot (point a) (point b) ≤ r/2 := by
    obtain ⟨h,h'⟩ := dotCert a b ha hb hne
    have hle : (dotZ a b : ℝ) ≤ 1 := by exact_mod_cast h
    rw [dotFormula]
    by_cases ha' : normZ a=1 <;> by_cases hb' : normZ b=1
    · have h₀ : (dotZ a b : ℝ) ≤ 0 := by exact_mod_cast h' ha' hb'
      simp only [scale,if_pos ha',if_pos hb',one_mul]
      linarith only [h₀,hpos]
    · simp only [scale,if_pos ha',if_neg hb',one_mul]
      change (1/r)*(dotZ a b : ℝ) ≤ r/2
      rw [← hhalf]
      exact mul_le_of_le_one_right (by positivity) hle
    · simp only [scale,if_neg ha',if_pos hb',mul_one]
      change (1/r)*(dotZ a b : ℝ) ≤ r/2
      rw [← hhalf]
      exact mul_le_of_le_one_right (by positivity) hle
    · simp only [scale,if_neg ha',if_neg hb']
      change (1/r)*(1/r)*(dotZ a b : ℝ) ≤ r/2
      rw [hsq]
      linarith
  have inj : Set.InjOn point (dirs : Set Dir) := by
    intro a ha b hbb e
    by_contra hn
    have h := hb a b ha hbb hn
    rw [← e,hnorm a ha] at h
    linarith
  refine ⟨dirs.image point, by rw [Finset.card_image_of_injOn inj,dirCount], ?_, ?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact hnorm x hx
  · intro a ha b hbb hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hbb
    have hsep := hb x y hx hy (fun he => hne (congrArg point he))
    have h₁ := hnorm x hx
    have h₂ := hnorm y hy
    change 2-r ≤ _
    unfold dot at hsep h₁ h₂
    unfold chordSq
    nlinarith only [hsep,h₁,h₂]