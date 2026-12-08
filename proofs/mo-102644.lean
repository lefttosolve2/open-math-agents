import OMAStatements.S_mo_102644

open OMA.S_mo_102644

namespace OMA.S_mo_102644

lemma int_eq_zero_of_two_mul_bounds {k : ℤ}
    (h1 : (-1 : ℝ) ≤ ((2 * k : ℤ) : ℝ))
    (h2 : ((2 * k : ℤ) : ℝ) ≤ (1 : ℝ)) : k = 0 := by
  have h1' : (-1 : ℤ) ≤ 2 * k := by exact_mod_cast h1
  have h2' : 2 * k ≤ (1 : ℤ) := by exact_mod_cast h2
  omega

lemma int_eq_zero_or_one_of_two_mul_bounds {k : ℤ}
    (h0 : (0 : ℝ) ≤ ((2 * k : ℤ) : ℝ))
    (h2 : ((2 * k : ℤ) : ℝ) ≤ (2 : ℝ)) : k = 0 ∨ k = 1 := by
  have h0' : (0 : ℤ) ≤ 2 * k := by exact_mod_cast h0
  have h2' : 2 * k ≤ (2 : ℤ) := by exact_mod_cast h2
  have hk0 : 0 ≤ k := by omega
  have hk1 : k ≤ 1 := by omega
  omega

lemma orbit_trans_rel {x y z : ℝ} (hxy : orbit x y) (hxz : orbit x z) :
    ∃ k : ℤ, y = z + 2 * (k : ℝ) ∨ y = -z + 2 * (k : ℝ) := by
  unfold orbit at hxy hxz
  rcases hxy with ⟨a, ha | ha⟩
  · rcases hxz with ⟨b, hb | hb⟩
    · refine ⟨b - a, Or.inl ?_⟩
      have h : y + 2 * (a : ℝ) = z + 2 * (b : ℝ) := by
        calc
          y + 2 * (a : ℝ) = x := ha.symm
          _ = z + 2 * (b : ℝ) := hb
      push_cast
      linarith
    · refine ⟨b - a, Or.inr ?_⟩
      have h : y + 2 * (a : ℝ) = -z + 2 * (b : ℝ) := by
        calc
          y + 2 * (a : ℝ) = x := ha.symm
          _ = -z + 2 * (b : ℝ) := hb
      push_cast
      linarith
  · rcases hxz with ⟨b, hb | hb⟩
    · refine ⟨a - b, Or.inr ?_⟩
      have h : -y + 2 * (a : ℝ) = z + 2 * (b : ℝ) := by
        calc
          -y + 2 * (a : ℝ) = x := ha.symm
          _ = z + 2 * (b : ℝ) := hb
      push_cast
      linarith
    · refine ⟨a - b, Or.inl ?_⟩
      have h : -y + 2 * (a : ℝ) = -z + 2 * (b : ℝ) := by
        calc
          -y + 2 * (a : ℝ) = x := ha.symm
          _ = -z + 2 * (b : ℝ) := hb
      push_cast
      linarith

lemma eq_of_orbit_mem_Icc {y z : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h : ∃ k : ℤ, y = z + 2 * (k : ℝ) ∨ y = -z + 2 * (k : ℝ)) : y = z := by
  rcases h with ⟨k, hk | hk⟩
  · have hcast : ((2 * k : ℤ) : ℝ) = 2 * (k : ℝ) := by
      push_cast
      ring
    have hk_lower : (-1 : ℝ) ≤ ((2 * k : ℤ) : ℝ) := by
      rw [hcast]
      linarith
    have hk_upper : ((2 * k : ℤ) : ℝ) ≤ (1 : ℝ) := by
      rw [hcast]
      linarith
    have hk0 : k = 0 := int_eq_zero_of_two_mul_bounds hk_lower hk_upper
    subst k
    norm_num at hk
    linarith
  · have hcast : ((2 * k : ℤ) : ℝ) = 2 * (k : ℝ) := by
      push_cast
      ring
    have hk0R : (0 : ℝ) ≤ ((2 * k : ℤ) : ℝ) := by
      rw [hcast]
      linarith
    have hk2R : ((2 * k : ℤ) : ℝ) ≤ (2 : ℝ) := by
      rw [hcast]
      linarith
    have hk01 : k = 0 ∨ k = 1 := int_eq_zero_or_one_of_two_mul_bounds hk0R hk2R
    rcases hk01 with hk0 | hk1
    · subst k
      norm_num at hk
      linarith
    · subst k
      norm_num at hk
      linarith

end OMA.S_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  constructor
  · intro x
    dsimp [reflectZero]
    ring
  constructor
  · intro x
    dsimp [reflectOne]
    ring
  constructor
  · intro x
    dsimp [reflectZero, reflectOne]
    ring
  · intro x
    let n : ℤ := ⌊x / 2⌋
    let r : ℝ := x - 2 * (n : ℝ)
    have hn_le : (n : ℝ) ≤ x / 2 := by
      dsimp [n]
      exact Int.floor_le (x / 2)
    have hn_lt : x / 2 < (n : ℝ) + 1 := by
      dsimp [n]
      exact Int.lt_floor_add_one (x / 2)
    have hr0 : 0 ≤ r := by
      dsimp [r]
      linarith
    have hr2 : r < 2 := by
      dsimp [r]
      linarith
    by_cases h1 : r ≤ 1
    · refine ⟨r, ?_, ?_⟩
      · constructor
        · exact ⟨hr0, h1⟩
        · unfold orbit
          refine ⟨n, Or.inl ?_⟩
          dsimp [r]
          ring
      · intro y hy
        rcases hy with ⟨hyI, hxy⟩
        have hxr : orbit x r := by
          unfold orbit
          refine ⟨n, Or.inl ?_⟩
          dsimp [r]
          ring
        have hrel := orbit_trans_rel hxy hxr
        exact eq_of_orbit_mem_Icc hyI.1 hyI.2 hr0 h1 hrel
    · have hr1 : 1 < r := not_le.mp h1
      have hy0 : 0 ≤ 2 - r := by linarith
      have hy1 : 2 - r ≤ 1 := by linarith
      refine ⟨2 - r, ?_, ?_⟩
      · constructor
        · exact ⟨hy0, hy1⟩
        · unfold orbit
          refine ⟨n + 1, Or.inr ?_⟩
          dsimp [r]
          push_cast
          ring
      · intro y hy
        rcases hy with ⟨hyI, hxy⟩
        have hxr : orbit x (2 - r) := by
          unfold orbit
          refine ⟨n + 1, Or.inr ?_⟩
          dsimp [r]
          push_cast
          ring
        have hrel := orbit_trans_rel hxy hxr
        exact eq_of_orbit_mem_Icc hyI.1 hyI.2 hy0 hy1 hrel
