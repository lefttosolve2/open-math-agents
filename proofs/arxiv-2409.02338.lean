import OMAStatements.S_arxiv_2409_02338

def Dρ (ρ ρ' : ℂ) (m : ℕ) : ℂ := ρ ^ m - ρ' ^ m

theorem DR {ρ ρ' s : ℂ} (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (m : ℕ) :
    Dρ ρ ρ' (m + 2) = s * Dρ ρ ρ' (m + 1) - Dρ ρ ρ' m := by
  unfold Dρ
  linear_combination (ρ ^ m * ρ - ρ' ^ m * ρ') * h1 - (ρ ^ m - ρ' ^ m) * h2

theorem D0 (ρ ρ' : ℂ) : Dρ ρ ρ' 0 = 0 := by simp [Dρ]

theorem Dper {ρ ρ' s : ℂ} (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (P : ℕ)
    (hP0 : Dρ ρ ρ' P = 0) (hP1 : Dρ ρ ρ' (P + 1) = Dρ ρ ρ' 1) :
    ∀ m, Dρ ρ ρ' (m + P) = Dρ ρ ρ' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · rw [zero_add, hP0, D0]
    · rw [add_comm]
      exact hP1
    · rw [show m + 2 + P = (m + P) + 2 by ring, DR h1 h2, DR h1 h2,
        show m + P + 1 = (m + 1) + P by ring, ih (m + 1) (by omega), ih m (by omega)]

theorem Dmod {ρ ρ' s : ℂ} (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (P : ℕ)
    (hP0 : Dρ ρ ρ' P = 0) (hP1 : Dρ ρ ρ' (P + 1) = Dρ ρ ρ' 1) (n : ℕ) :
    Dρ ρ ρ' n = Dρ ρ ρ' (n % P) := by
  have hper := Dper h1 h2 P hP0 hP1
  have : ∀ q r, Dρ ρ ρ' (r + P * q) = Dρ ρ ρ' r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + P * (q + 1) = (r + P * q) + P by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n P]
  exact this _ _

theorem cheb {ρ ρ' s : ℂ} (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) :
    let D := Dρ ρ ρ'
    D 2 = s * D 1 ∧
    D 3 = (s ^ 2 - 1) * D 1 ∧
    D 4 = s * (s ^ 2 - 2) * D 1 ∧
    D 5 = ((s ^ 2) ^ 2 - 3 * s ^ 2 + 1) * D 1 ∧
    D 6 = s * ((s ^ 2) ^ 2 - 4 * s ^ 2 + 3) * D 1 ∧
    D 7 = ((s ^ 2) ^ 3 - 5 * (s ^ 2) ^ 2 + 6 * s ^ 2 - 1) * D 1 ∧
    D 8 = s * ((s ^ 2) ^ 3 - 6 * (s ^ 2) ^ 2 + 10 * s ^ 2 - 4) * D 1 ∧
    D 9 = ((s ^ 2) ^ 4 - 7 * (s ^ 2) ^ 3 + 15 * (s ^ 2) ^ 2 - 10 * s ^ 2 + 1) * D 1 ∧
    D 10 = s * ((s ^ 2) ^ 4 - 8 * (s ^ 2) ^ 3 + 21 * (s ^ 2) ^ 2 - 20 * s ^ 2 + 5) * D 1 ∧
    D 11 = ((s ^ 2) ^ 5 - 9 * (s ^ 2) ^ 4 + 28 * (s ^ 2) ^ 3 - 35 * (s ^ 2) ^ 2
      + 15 * s ^ 2 - 1) * D 1 ∧
    D 12 = s * ((s ^ 2) ^ 5 - 10 * (s ^ 2) ^ 4 + 36 * (s ^ 2) ^ 3 - 56 * (s ^ 2) ^ 2
      + 35 * s ^ 2 - 6) * D 1 ∧
    D 13 = ((s ^ 2) ^ 6 - 11 * (s ^ 2) ^ 5 + 45 * (s ^ 2) ^ 4 - 84 * (s ^ 2) ^ 3
      + 70 * (s ^ 2) ^ 2 - 21 * s ^ 2 + 1) * D 1 := by
  intro D
  have R := DR h1 h2
  have e2 : D 2 = s * D 1 := by
    have := R 0
    rw [D0] at this
    linear_combination this
  have e3 : D 3 = (s ^ 2 - 1) * D 1 := by linear_combination R 1 + s * e2
  have e4 : D 4 = s * (s ^ 2 - 2) * D 1 := by linear_combination R 2 + s * e3 - e2
  have e5 : D 5 = ((s ^ 2) ^ 2 - 3 * s ^ 2 + 1) * D 1 := by linear_combination R 3 + s * e4 - e3
  have e6 : D 6 = s * ((s ^ 2) ^ 2 - 4 * s ^ 2 + 3) * D 1 := by
    linear_combination R 4 + s * e5 - e4
  have e7 : D 7 = ((s ^ 2) ^ 3 - 5 * (s ^ 2) ^ 2 + 6 * s ^ 2 - 1) * D 1 := by
    linear_combination R 5 + s * e6 - e5
  have e8 : D 8 = s * ((s ^ 2) ^ 3 - 6 * (s ^ 2) ^ 2 + 10 * s ^ 2 - 4) * D 1 := by
    linear_combination R 6 + s * e7 - e6
  have e9 : D 9 = ((s ^ 2) ^ 4 - 7 * (s ^ 2) ^ 3 + 15 * (s ^ 2) ^ 2 - 10 * s ^ 2 + 1) * D 1 := by
    linear_combination R 7 + s * e8 - e7
  have e10 : D 10 = s * ((s ^ 2) ^ 4 - 8 * (s ^ 2) ^ 3 + 21 * (s ^ 2) ^ 2 - 20 * s ^ 2 + 5) * D 1 := by
    linear_combination R 8 + s * e9 - e8
  have e11 : D 11 = ((s ^ 2) ^ 5 - 9 * (s ^ 2) ^ 4 + 28 * (s ^ 2) ^ 3 - 35 * (s ^ 2) ^ 2
      + 15 * s ^ 2 - 1) * D 1 := by
    linear_combination R 9 + s * e10 - e9
  have e12 : D 12 = s * ((s ^ 2) ^ 5 - 10 * (s ^ 2) ^ 4 + 36 * (s ^ 2) ^ 3 - 56 * (s ^ 2) ^ 2
      + 35 * s ^ 2 - 6) * D 1 := by
    linear_combination R 10 + s * e11 - e10
  have e13 : D 13 = ((s ^ 2) ^ 6 - 11 * (s ^ 2) ^ 5 + 45 * (s ^ 2) ^ 4 - 84 * (s ^ 2) ^ 3
      + 70 * (s ^ 2) ^ 2 - 21 * s ^ 2 + 1) * D 1 := by
    linear_combination R 11 + s * e12 - e11
  exact ⟨e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩

theorem hneq {ρ ρ' s : ℂ} (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (hs : s ^ 2 ≠ 4) :
    Dρ ρ ρ' 1 ≠ 0 := by
  unfold Dρ
  intro h
  apply hs
  have : (ρ - ρ') ^ 2 = s ^ 2 - 4 := by linear_combination (ρ + ρ' + s) * h1 - 4 * h2
  rw [pow_one, pow_one] at h
  rw [h] at this
  linear_combination -this

theorem reduce {ρ ρ' : ℂ} (k : ℕ) :
    (ρ ^ (k - 1) - ρ' ^ (k - 1)) / (ρ - ρ') = Dρ ρ ρ' (k - 1) / Dρ ρ ρ' 1 := by
  simp [Dρ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hke s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hne := hneq h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨e2, e3, e4, e5, e6, e7, -⟩ := cheb h1 h2
    have v6 : Dρ ρ ρ' 6 = 0 := by rw [e6, hs2]; ring
    have v7 : Dρ ρ ρ' 7 = Dρ ρ ρ' 1 := by rw [e7, hs2]; ring
    rw [reduce, Dmod h1 h2 6 v6 v7]
    obtain ⟨j, hj⟩ := hke
    have hr : (k - 1) % 6 = 1 ∨ (k - 1) % 6 = 3 ∨ (k - 1) % 6 = 5 := by omega
    rcases hr with hr | hr | hr
    · rw [hr, if_neg (by omega), if_pos (by omega), div_self hne]
    · rw [hr, if_neg (by omega), if_neg (by omega), e3, hs2]
      simp
    · rw [hr, if_pos (by omega), e5, hs2]
      field_simp
      ring
  · intro k hk hke s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [neg_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    have hne := hneq h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := cheb h1 h2
    have v8 : Dρ ρ ρ' 8 = 0 := by rw [e8, hs2]; ring
    have v9 : Dρ ρ ρ' 9 = Dρ ρ ρ' 1 := by rw [e9, hs2]; ring
    rw [reduce, Dmod h1 h2 8 v8 v9]
    obtain ⟨j, hj⟩ := hke
    have hr : (k - 1) % 8 = 1 ∨ (k - 1) % 8 = 3 ∨ (k - 1) % 8 = 5 ∨ (k - 1) % 8 = 7 := by omega
    rcases hr with hr | hr | hr | hr
    · rw [hr, if_neg (by omega), div_self hne]
    · rw [hr, if_neg (by omega), e3, hs2]
      field_simp
      ring
    · rw [hr, if_pos (by omega), e5, hs2]
      field_simp
      ring
    · rw [hr, if_pos (by omega), e7, hs2]
      field_simp
      ring
  · intro k hk hke s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [neg_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    have hne := hneq h1 h2 (by rw [hs2]; norm_num)
    obtain ⟨e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := cheb h1 h2
    have v12 : Dρ ρ ρ' 12 = 0 := by rw [e12, hs2]; ring
    have v13 : Dρ ρ ρ' 13 = Dρ ρ ρ' 1 := by rw [e13, hs2]; ring
    rw [reduce, Dmod h1 h2 12 v12 v13]
    obtain ⟨j, hj⟩ := hke
    have hr : (k - 1) % 12 = 1 ∨ (k - 1) % 12 = 3 ∨ (k - 1) % 12 = 5 ∨ (k - 1) % 12 = 7 ∨
        (k - 1) % 12 = 9 ∨ (k - 1) % 12 = 11 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr
    · rw [hr, if_neg (by omega), if_pos (by omega), div_self hne]
    · rw [hr, if_neg (by omega), if_neg (by omega), if_pos (by omega), e3, hs2]
      field_simp
      ring
    · rw [hr, if_neg (by omega), if_pos (by omega), e5, hs2]
      field_simp
      ring
    · rw [hr, if_pos (by omega), e7, hs2]
      field_simp
      ring
    · rw [hr, if_neg (by omega), if_neg (by omega), if_neg (by omega), e9, hs2]
      field_simp
      ring
    · rw [hr, if_pos (by omega), e11, hs2]
      field_simp
      ring
