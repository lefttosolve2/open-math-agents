import OMAStatements.S_mo_289962
private def shift : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ)
private theorem shift_apply (x : ℤ × ℤ) : shift x = (0, x.1) := rfl
private def vert (q : ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  if 0 ≤ q then shift else if q % 2 = 0 then LinearMap.id else 0
private theorem shift_exact : Function.Exact shift shift := by
  intro x
  constructor
  · intro hx
    refine ⟨(x.2, 0), ?_⟩
    rw [shift_apply]
    exact Prod.ext (by simpa [shift_apply] using congrArg Prod.snd hx.symm) rfl
  · rintro ⟨y, rfl⟩
    simp [shift_apply]
private theorem vert_exact (q : ℤ) (hq : q + 1 ≠ 0) :
    Function.Exact (vert q) (vert (q + 1)) := by
  by_cases hp : 0 ≤ q
  · have hp' : 0 ≤ q + 1 := by omega
    simpa [vert, hp, hp'] using shift_exact
  · have hp' : ¬ 0 ≤ q + 1 := by omega
    by_cases he : q % 2 = 0
    · have he' : (q + 1) % 2 ≠ 0 := by omega
      intro x
      simp [vert, hp, hp', he, he']
    · have he' : (q + 1) % 2 = 0 := by omega
      intro x
      simp [vert, hp, hp', he, he']
      exact eq_comm
private theorem vert_sq (q : ℤ) (x : ℤ × ℤ) : vert (q + 1) (vert q x) = 0 := by
  by_cases hp : 0 ≤ q
  · have hp' : 0 ≤ q + 1 := by omega
    simp [vert, hp, hp', shift_apply]
  · by_cases hz : q + 1 = 0
    · have he : q % 2 ≠ 0 := by omega
      simp [vert, hp, he]
    · have hp' : ¬ 0 ≤ q + 1 := by omega
      by_cases he : q % 2 = 0
      · have he' : (q + 1) % 2 ≠ 0 := by omega
        simp [vert, hp, hp', he, he']
      · simp [vert, hp, he]
private theorem commute (q : ℤ) (x : ℤ × ℤ) : vert q (shift x) = shift (vert q x) := by
  by_cases hp : 0 ≤ q
  · simp only [vert, if_pos hp]
  · by_cases he : q % 2 = 0
    · simp [vert, hp, he]
    · simp [vert, hp, he]
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289962.main) := by
  intro h
  have h' := h ℤ (fun _ _ => ℤ × ℤ) (fun _ _ => shift) (fun _ q => vert q)
    (by intros; simp [shift_apply]) (fun _ q => vert_sq q)
    (fun _ q => commute q)
    (fun _ _ => shift_exact) (fun _ => vert_exact)
  obtain ⟨z, w, hz, hw⟩ := h' 0 (-1) (0, 1)
    (by norm_num [vert, shift_apply]) ⟨0, by norm_num [shift_apply, vert]⟩
  have hz' := congrArg Prod.snd hz
  have hw' := congrArg Prod.snd hw
  norm_num [vert, shift_apply] at hz' hw'
  omega
