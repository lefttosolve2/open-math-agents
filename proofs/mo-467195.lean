import OMAStatements.S_mo_467195

private noncomputable def omaRot (y : ℝ) : ℝ := y - (⌈y⌉ : ℝ) + 1

private lemma ceil_eq_one_of_pos_le_one {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ⌈x⌉ = 1 := by
  rw [Int.ceil_eq_iff]
  constructor <;> simp only [Int.cast_one] <;> linarith

private lemma ceil_sub_eq_pred {y c : ℝ} (hc1 : c < 1)
    (h : y - (⌈y⌉ : ℝ) + 1 ≤ c) :
    ⌈y - c⌉ = ⌈y⌉ - 1 := by
  rw [Int.ceil_eq_iff]
  constructor
  · rw [Int.cast_sub, Int.cast_one]
    have hlow : (⌈y⌉ : ℝ) - 1 < y :=
      (Int.ceil_eq_iff.mp (rfl : ⌈y⌉ = ⌈y⌉)).1
    linarith
  · rw [Int.cast_sub, Int.cast_one]
    linarith

private lemma ceil_sub_eq_self {y c : ℝ} (hc0 : 0 < c)
    (h : c < y - (⌈y⌉ : ℝ) + 1) :
    ⌈y - c⌉ = ⌈y⌉ := by
  rw [Int.ceil_eq_iff]
  constructor
  · linarith
  · have hhigh : y ≤ (⌈y⌉ : ℝ) :=
      (Int.ceil_eq_iff.mp (rfl : ⌈y⌉ = ⌈y⌉)).2
    linarith

private lemma omaRot_sub_le {y c : ℝ} (hc1 : c < 1)
    (h : omaRot y ≤ c) : omaRot (y - c) = omaRot y + (1 - c) := by
  have h' : y - (⌈y⌉ : ℝ) + 1 ≤ c := by simpa [omaRot] using h
  unfold omaRot
  rw [ceil_sub_eq_pred hc1 h']
  simp only [Int.cast_sub, Int.cast_one]
  ring

private lemma omaRot_sub_gt {y c : ℝ} (hc0 : 0 < c)
    (h : c < omaRot y) : omaRot (y - c) = omaRot y - c := by
  have h' : c < y - (⌈y⌉ : ℝ) + 1 := by simpa [omaRot] using h
  unfold omaRot
  rw [ceil_sub_eq_self hc0 h']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hup hdown n
  induction n with
  | zero =>
      change u 0 = omaRot (x - (0 : ℕ) * c)
      rw [hu0]
      unfold omaRot
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [ceil_eq_one_of_pos_le_one hx0 hx1]
      ring
  | succ n ih =>
      change u (n + 1) = omaRot (x - (n + 1 : ℕ) * c)
      let y : ℝ := x - n * c
      have hih : u n = omaRot y := by
        simpa [omaRot, y] using ih
      have harg : y - c = x - (n + 1 : ℕ) * c := by
        dsimp [y]
        push_cast
        ring
      by_cases hle : u n ≤ c
      · have hle' : omaRot y ≤ c := by
          simpa [hih] using hle
        calc
          u (n + 1) = u n + (1 - c) := hup n hle
          _ = omaRot y + (1 - c) := by rw [hih]
          _ = omaRot (y - c) := (omaRot_sub_le hc1 hle').symm
          _ = omaRot (x - (n + 1 : ℕ) * c) := by rw [harg]
      · have hlt : c < u n := lt_of_not_ge hle
        have hlt' : c < omaRot y := by
          simpa [hih] using hlt
        calc
          u (n + 1) = u n - c := hdown n hlt
          _ = omaRot y - c := by rw [hih]
          _ = omaRot (y - c) := (omaRot_sub_gt hc0 hlt').symm
          _ = omaRot (x - (n + 1 : ℕ) * c) := by rw [harg]
