import OMAStatements.S_mo_235072

open OMA.S_mo_235072

private lemma descend_map (f : Frac → Frac)
    (hf : ∀ u v, f (mediant u v) = mediant (f u) (f v))
    (w : List Bool) (u v : Frac) :
    descend w (f u) (f v) = f (descend w u v) := by
  induction w generalizing u v with
  | nil => exact (hf u v).symm
  | cons b w ih =>
    cases b with
    | false => simpa [descend, hf u v] using ih u (mediant u v)
    | true => simpa [descend, hf u v] using ih (mediant u v) v

private lemma descend_bounds (w : List Bool) (u v : Frac)
    (hu : 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ 0 < u.2)
    (hv : 0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ 0 < v.2)
    (hstrict : u.1 < u.2 ∨ v.1 < v.2)
    (hpos : 0 < u.1 ∨ 0 < v.1) :
    0 < (descend w u v).1 ∧ (descend w u v).1 < (descend w u v).2 := by
  induction w generalizing u v with
  | nil =>
    simp only [descend, mediant]
    omega
  | cons b w ih =>
    have hm : 0 ≤ (mediant u v).1 ∧ (mediant u v).1 ≤ (mediant u v).2 ∧ 0 < (mediant u v).2 := by
      simp only [mediant]
      omega
    have hm_strict : (mediant u v).1 < (mediant u v).2 := by
      simp only [mediant]
      omega
    have hm_pos : 0 < (mediant u v).1 := by
      simp only [mediant]
      omega
    cases b with
    | false => exact ih u (mediant u v) hu hm (Or.inr hm_strict) (Or.inr hm_pos)
    | true => exact ih (mediant u v) v hm hv (Or.inl hm_strict) (Or.inl hm_pos)

private lemma box_bounds (w : List Bool) :
    0 < (descend w (0, 1) (1, 1)).1 ∧
    (descend w (0, 1) (1, 1)).1 < (descend w (0, 1) (1, 1)).2 :=
  descend_bounds w (0, 1) (1, 1) (by omega) (by omega) (Or.inl (by omega)) (Or.inr (by omega))

private lemma dyadic_bounds (w : List Bool) : 0 < dyadic w ∧ dyadic w < 1 := by
  induction w with
  | nil => constructor <;> norm_num [dyadic]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [dyadic]
      constructor <;> linarith
    | true =>
      simp only [dyadic]
      constructor <;> linarith

private lemma dyadic_injective : Function.Injective dyadic := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b w₂ =>
      have hb := dyadic_bounds w₂
      cases b <;> simp only [dyadic] at h <;> linarith
  | cons b₁ w₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have hb := dyadic_bounds w₁
      cases b₁ <;> simp only [dyadic] at h <;> linarith
    | cons b₂ w₂ =>
      have hb₁ := dyadic_bounds w₁
      have hb₂ := dyadic_bounds w₂
      cases b₁ <;> cases b₂
      · simp only [dyadic] at h
        have hw : dyadic w₁ = dyadic w₂ := by linarith
        rw [ih hw]
      · simp only [dyadic] at h
        linarith
      · simp only [dyadic] at h
        linarith
      · simp only [dyadic] at h
        have hw : dyadic w₁ = dyadic w₂ := by linarith
        rw [ih hw]

private lemma dyadic_surjective :
    ∀ n k : ℕ, k < 2 ^ n → ∃ w, dyadic w = ((2 * k + 1 : ℕ) : ℚ) / 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨[], by norm_num [dyadic]⟩
  | succ n ih =>
    intro k hk
    by_cases hlt : k < 2 ^ n
    · obtain ⟨w, hw⟩ := ih k hlt
      refine ⟨false :: w, ?_⟩
      simp only [dyadic, hw]
      push_cast
      ring
    · have hk' : k - 2 ^ n < 2 ^ n := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      obtain ⟨w, hw⟩ := ih (k - 2 ^ n) hk'
      refine ⟨true :: w, ?_⟩
      simp only [dyadic, hw]
      have hle : 2 ^ n ≤ k := by omega
      have hcast : ((k - 2 ^ n : ℕ) : ℚ) = (k : ℚ) - (2 ^ n : ℚ) := by
        rw [Nat.cast_sub hle]
        push_cast
        rfl
      push_cast
      rw [hcast]
      have h2n : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
      ring

theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  refine ⟨?_, ?_, ?_, dyadic_injective, dyadic_surjective⟩
  · norm_num [box, descend, mediant, value]
  · intro w
    have hmap := descend_map (fun u => (u.1, u.1 + u.2))
      (fun u v => by simp [mediant]; ring) w (0, 1) (1, 1)
    have hdesc : descend (false :: w) (0, 1) (1, 1) =
        ((descend w (0, 1) (1, 1)).1,
         (descend w (0, 1) (1, 1)).1 + (descend w (0, 1) (1, 1)).2) := by
      simpa [descend, mediant] using hmap
    have hb := box_bounds w
    have hq : ((descend w (0, 1) (1, 1)).2 : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (descend w (0, 1) (1, 1)).2 ≠ 0)
    have hpq : ((descend w (0, 1) (1, 1)).1 : ℚ) + ((descend w (0, 1) (1, 1)).2 : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (descend w (0, 1) (1, 1)).1 + (descend w (0, 1) (1, 1)).2 ≠ 0)
    have hpq' : ((descend w (0, 1) (1, 1)).2 : ℚ) + ((descend w (0, 1) (1, 1)).1 : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (descend w (0, 1) (1, 1)).2 + (descend w (0, 1) (1, 1)).1 ≠ 0)
    simp only [box, value, hdesc]
    push_cast
    field_simp
    ring
  · intro w
    have hmap := descend_map (fun u => (u.2, 2 * u.2 - u.1))
      (fun u v => by simp [mediant]; ring) w (0, 1) (1, 1)
    have hdesc : descend (true :: w) (0, 1) (1, 1) =
        ((descend w (0, 1) (1, 1)).2,
         2 * (descend w (0, 1) (1, 1)).2 - (descend w (0, 1) (1, 1)).1) := by
      simpa [descend, mediant] using hmap
    have hb := box_bounds w
    have hq : ((descend w (0, 1) (1, 1)).2 : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : (descend w (0, 1) (1, 1)).2 ≠ 0)
    have h2qp : 2 * ((descend w (0, 1) (1, 1)).2 : ℚ) - ((descend w (0, 1) (1, 1)).1 : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (descend w (0, 1) (1, 1)).2 - (descend w (0, 1) (1, 1)).1 ≠ 0)
    simp only [box, value, hdesc]
    push_cast
    field_simp
