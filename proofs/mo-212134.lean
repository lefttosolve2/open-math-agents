import OMAStatements.S_mo_212134
import Mathlib

open OMA.S_mo_212134

private def shade {m n : ℕ} (v : Cell m n) : ℕ := (v.1.val + v.2.val) % 2

private lemma shade_step {m n : ℕ} {u v : Cell m n} (h : SideAdjacent u v) :
    shade u + shade v = 1 := by
  unfold shade
  rcases h with ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> rw [e] <;> omega

private lemma tileSign {m n : ℕ} (s : Equiv.Perm (Cell m n)) (hs : Admissible s) :
    s.sign = (-1 : ℤˣ) ^ s.cycleFactorsFinset.card := by
  classical
  have hsum := s.sum_comp s.support shade (by intro a ha; exact Equiv.Perm.mem_support.mpr ha)
  have hcard : (∑ x ∈ s.support, (shade (s x) + shade x)) = s.support.card := by
    calc
      _ = ∑ _x ∈ s.support, 1 := Finset.sum_congr rfl fun x hx => shade_step ((hs x).resolve_left (Equiv.Perm.mem_support.mp hx))
      _ = _ := by simp
  rw [Finset.sum_add_distrib, hsum] at hcard
  have he : Even s.support.card := ⟨_, hcard.symm⟩
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, pow_add, he.neg_one_pow, one_mul, Equiv.Perm.cycleType_def, Multiset.card_map]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_212134.main := by
  classical
  intro m n p _ _ hp
  letI : Fact p.Prime := ⟨hp⟩
  have hd : (moveMatrix m n p).det = (coloredTilingCount m n p : ZMod p) := by
    rw [Matrix.det_apply', coloredTilingCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : Admissible s
    · have hprod : (∏ i, moveMatrix m n p (s i) i) = 1 := Finset.prod_eq_one fun i _ => by simp [moveMatrix, hs i]
      simp [hs, hprod, tileSign s hs, Nat.cast_sub hp.one_le]
    · have hb := hs
      unfold Admissible at hb
      push_neg at hb
      obtain ⟨i, hne, hn⟩ := hb
      have hprod : (∏ j, moveMatrix m n p (s j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [moveMatrix, hne, hn])
      simp [hs, hprod]
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hd, ne_eq, ZMod.natCast_eq_zero_iff]
