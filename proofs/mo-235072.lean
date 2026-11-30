import OMAStatements.S_mo_235072

open OMA.S_mo_235072

private lemma map_descend (F : Frac → Frac)
    (hF : ∀ u v, F (mediant u v) = mediant (F u) (F v))
    (w : List Bool) (u v : Frac) :
    F (descend w u v) = descend w (F u) (F v) := by
  induction w generalizing u v with
  | nil => exact hF u v
  | cons b w ih =>
    cases b <;> simp only [descend, ih, hF]

private lemma fraction_bound (w : List Bool) (u v : Frac)
    (hu : 0 < u.2 ∧ 0 ≤ u.1 ∧ u.1 ≤ u.2)
    (hv : 0 < v.2 ∧ 0 ≤ v.1 ∧ v.1 ≤ v.2) :
    0 < (descend w u v).2 ∧ 0 ≤ (descend w u v).1 ∧
      (descend w u v).1 ≤ (descend w u v).2 := by
  have hm (u v : Frac) (hu : 0 < u.2 ∧ 0 ≤ u.1 ∧ u.1 ≤ u.2)
      (hv : 0 < v.2 ∧ 0 ≤ v.1 ∧ v.1 ≤ v.2) :
      0 < (mediant u v).2 ∧ 0 ≤ (mediant u v).1 ∧ (mediant u v).1 ≤ (mediant u v).2 := by
    dsimp [mediant]
    omega
  induction w generalizing u v with
  | nil => exact hm u v hu hv
  | cons b w ih =>
    cases b
    · exact ih u (mediant u v) hu (hm u v hu hv)
    · exact ih (mediant u v) v (hm u v hu hv) hv

private lemma dyadic_bounds (w : List Bool) : 0 < dyadic w ∧ dyadic w < 1 := by
  induction w with
  | nil => norm_num [dyadic]
  | cons b w ih => cases b <;> simp only [dyadic] <;> constructor <;> linarith [ih.1, ih.2]

theorem OMA.solution : type_of% @OMA.S_mo_235072.main := by
  refine ⟨by norm_num [box, descend, mediant, value], ?_, ?_, ?_, ?_⟩
  · intro w
    let F : Frac → Frac := fun u => (u.1, u.1+u.2)
    have he := map_descend F (fun u v => by ext <;> simp [F, mediant] <;> ring) w (0,1) (1,1)
    change F (descend w (0,1) (1,1)) = descend w (0,1) (1,2) at he
    have h := fraction_bound w (0,1) (1,1) (by decide) (by decide)
    unfold box
    rw [show descend (false :: w) (0,1) (1,1) = descend w (0,1) (1,2) from rfl, ← he]
    dsimp [value, F]
    push_cast
    have hh : (0 : ℚ) < ((descend w (0,1) (1,1)).2 : ℚ) := by exact_mod_cast h.1
    have hn : (0 : ℚ) ≤ ((descend w (0,1) (1,1)).1 : ℚ) := by exact_mod_cast h.2.1
    field_simp <;> ring
  · intro w
    let F : Frac → Frac := fun u => (u.2, 2*u.2-u.1)
    have he := map_descend F (fun u v => by ext <;> simp [F, mediant] <;> ring) w (0,1) (1,1)
    change F (descend w (0,1) (1,1)) = descend w (1,2) (1,1) at he
    have h := fraction_bound w (0,1) (1,1) (by decide) (by decide)
    unfold box
    rw [show descend (true :: w) (0,1) (1,1) = descend w (1,2) (1,1) from rfl, ← he]
    dsimp [value, F]
    push_cast
    have hh : (0 : ℚ) < ((descend w (0,1) (1,1)).2 : ℚ) := by exact_mod_cast h.1
    have hn : ((descend w (0,1) (1,1)).1 : ℚ) ≤
        ((descend w (0,1) (1,1)).2 : ℚ) := by exact_mod_cast h.2.2
    have hp : (0 : ℚ) < 2 * (descend w (0,1) (1,1)).2 -
          (descend w (0,1) (1,1)).1 := by linarith
    field_simp <;> ring
  · intro u
    induction u with
    | nil =>
      intro v eq
      cases v with
      | nil => rfl
      | cons b v =>
        have h := dyadic_bounds v
        cases b <;> simp only [dyadic] at eq <;> linarith [h.1, h.2]
    | cons a u ih =>
      intro v eq
      have hu := dyadic_bounds u
      cases v with
      | nil => cases a <;> simp only [dyadic] at eq <;> linarith [hu.1, hu.2]
      | cons b v =>
        have hv := dyadic_bounds v
        cases a <;> cases b <;> simp only [dyadic] at eq
        · exact congrArg (List.cons false) (ih (by linarith))
        · linarith [hu.2, hv.1]
        · linarith [hu.1, hv.2]
        · exact congrArg (List.cons true) (ih (by linarith))
  · intro n
    induction n with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst k
      exact ⟨[], by norm_num [dyadic]⟩
    | succ n ih =>
      intro k hk
      rw [pow_succ] at hk
      by_cases h : k < 2^n
      · obtain ⟨w, hw⟩ := ih k h
        refine ⟨false :: w, ?_⟩
        rw [dyadic, hw, pow_succ (2:ℚ)]
        ring
      · let j := k - 2^n
        have hj : j < 2^n := by omega
        have hk' : k = 2^n + j := by omega
        obtain ⟨w, hw⟩ := ih j hj
        refine ⟨true :: w, ?_⟩
        rw [dyadic, hw, hk']
        push_cast
        rw [pow_succ (2:ℚ) (n+1), pow_succ (2:ℚ) n]
        have hpow : (2 : ℚ)^n ≠ 0 := by positivity
        field_simp <;> ring
