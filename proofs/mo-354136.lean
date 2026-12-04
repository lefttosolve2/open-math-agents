import OMAStatements.S_mo_354136

open OMA.S_mo_354136

lemma cover_diagonal_range {R : Type*} [Ring R]
    (p : (R × R) →ₗ[R] R) (hp : ∀ a b, p (a, b) = 0 ↔ a = b) :
    LinearMap.range (diagonal R) = LinearMap.ker p := by
  apply Submodule.ext
  rintro ⟨a, b⟩
  change (∃ x : R, (x, x) = (a, b)) ↔ p (a, b) = 0
  rw [hp a b]
  constructor
  · rintro ⟨x, hx⟩
    exact (congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx)
  · intro h
    exact ⟨a, by cases h; rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_354136.main := by
  refine ⟨?_, ?_, ?_⟩
  · have htwo : (2 : ZMod 2) = 0 := by decide
    have hdouble (a : ZMod 2) : a + a = 0 := by
      rw [← two_mul, htwo, zero_mul]
    refine ⟨?_, ?_, cover_diagonal_range _ ?_, ?_, ?_⟩
    · intro a b h
      exact congrArg Prod.fst h
    · intro a
      exact ⟨(a, 0), add_zero a⟩
    · intro a b
      change a + b = 0 ↔ a = b
      constructor
      · intro h
        calc
          a = a + 0 := (add_zero a).symm
          _ = a + (a + b) := by rw [h]
          _ = (a + a) + b := (add_assoc a a b).symm
          _ = b := by rw [hdouble, zero_add]
      · rintro rfl
        exact hdouble a
    · intro a
      rfl
    · rintro ⟨a, b⟩
      exact add_comm b a
  · rintro ⟨i, p, hi, hs, hr, hfix, hmono⟩
    let a : ℚ := (i 1).1
    have heq : (i 1).1 = (i 1).2 := congrArg Prod.snd (hfix 1)
    have hi1 : i 1 = (a, a) := Prod.ext rfl heq.symm
    have ha : a ≠ 0 := by
      intro haz
      have h : i (1 : ℚ) = i 0 := by rw [hi1, haz, map_zero]; rfl
      exact one_ne_zero (hi h)
    have hp1 : p (a, a) = 0 := by
      have hm : i (1 : ℚ) ∈ LinearMap.range i := ⟨1, rfl⟩
      rw [hr] at hm
      simpa only [LinearMap.mem_ker, hi1] using hm
    have hsplit (x y : ℚ) : p (x, y) = p (x, 0) + p (y, 0) := by
      have hxy : (x, y) = (x, 0) + (0, y) := by
        apply Prod.ext <;> simp
      have hy : p (0, y) = p (y, 0) := hmono (y, 0)
      rw [hxy, map_add, hy]
    have hpa : p (a, 0) = 0 := by
      have h := hsplit a a
      rw [hp1] at h
      linarith
    have hpx (x : ℚ) : p (x, 0) = 0 := by
      have hx : (x, (0 : ℚ)) = (x / a) • (a, (0 : ℚ)) := by
        apply Prod.ext
        · change x = (x / a) * a
          exact (div_mul_cancel₀ x ha).symm
        · change 0 = (x / a) * 0
          simp
      rw [hx, map_smul, hpa, smul_zero]
    obtain ⟨⟨x, y⟩, hxy⟩ := hs (1 : ℚ)
    rw [hsplit, hpx, hpx, zero_add] at hxy
    exact zero_ne_one hxy
  · refine ⟨?_, ?_, cover_diagonal_range _ ?_, ?_, ?_⟩
    · intro a b h
      exact congrArg Prod.fst h
    · intro a
      exact ⟨(a, 0), sub_zero a⟩
    · intro a b
      exact sub_eq_zero
    · intro a
      rfl
    · rintro ⟨a, b⟩
      change b - a = -(a - b)
      ring
