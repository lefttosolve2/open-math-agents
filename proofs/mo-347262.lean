import OMAStatements.S_mo_347262

open OMA.S_mo_347262

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  have zero_of_last_zero (x : Triple) (hx : Balanced M x) (hc : x.2.2 = 0) :
      x = 0 := by
    rcases x with ⟨a, b, c⟩
    change c = 0 at hc
    subst c
    change a + b = M * 0 at hx
    rw [Nat.mul_zero] at hx
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    rfl
  constructor
  · intro x
    constructor
    · rintro ⟨hx, hn, hatom⟩
      rcases x with ⟨a, b, c⟩
      change a + b = M * c at hx
      have hc0 : c ≠ 0 := fun h => hn (zero_of_last_zero (a, b, c) hx h)
      have hc : c = 1 := by
        by_contra hc1
        have hc_step : c = (c - 1) + 1 := by omega
        have hmul : M * c = M * (c - 1) + M := by
          calc
            M * c = M * ((c - 1) + 1) := congrArg (fun d : ℕ => M * d) hc_step
            _ = _ := Nat.mul_succ M (c - 1)
        let i := min a M
        let j := M - i
        have hia : i ≤ a := min_le_left _ _
        have hiM : i ≤ M := min_le_right _ _
        have hjb : j ≤ b := by
          change M - min a M ≤ b
          by_cases ha : a ≤ M
          · rw [min_eq_left ha]
            omega
          · rw [min_eq_right (by omega : M ≤ a), Nat.sub_self]
            exact Nat.zero_le b
        have hij : i + j = M := by
          change i + (M - i) = M
          omega
        have hu : Balanced M (i, j, 1) := by
          change i + j = M * 1
          simpa only [Nat.mul_one] using hij
        have hv : Balanced M (a - i, b - j, c - 1) := by
          change (a - i) + (b - j) = M * (c - 1)
          omega
        have hadd : (i, j, 1) + (a - i, b - j, c - 1) = (a, b, c) := by
          change (i + (a - i), j + (b - j), 1 + (c - 1)) = (a, b, c)
          have ha : i + (a - i) = a := by omega
          have hb : j + (b - j) = b := by omega
          have hc' : 1 + (c - 1) = c := by omega
          rw [ha, hb, hc']
        rcases hatom _ _ hu hv hadd with h | h
        · have hlast := congrArg (fun y : Triple => y.2.2) h
          change 1 = 0 at hlast
          omega
        · have hlast := congrArg (fun y : Triple => y.2.2) h
          change c - 1 = 0 at hlast
          omega
      subst c
      rw [Nat.mul_one] at hx
      have ha : a < M + 1 := by omega
      have hb : M - a = b := by omega
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [hb]⟩
    · intro hx
      rw [generators, Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hiM := Finset.mem_range.mp hi
      refine ⟨?_, ?_, ?_⟩
      · change i + (M - i) = M * 1
        rw [Nat.mul_one]
        omega
      · intro h
        have hlast := congrArg (fun y : Triple => y.2.2) h
        change 1 = 0 at hlast
        omega
      · intro u v hu hv hadd
        have hlast := congrArg (fun y : Triple => y.2.2) hadd
        change u.2.2 + v.2.2 = 1 at hlast
        have hz : u.2.2 = 0 ∨ v.2.2 = 0 := by omega
        exact hz.imp (zero_of_last_zero u hu) (zero_of_last_zero v hv)
  · have hinj : Function.Injective (fun i : ℕ => (i, M - i, 1)) := by
      intro i j h
      exact congrArg (fun y : Triple => y.1) h
    rw [generators, Finset.card_image_of_injective _ hinj, Finset.card_range]
