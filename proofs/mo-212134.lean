import OMAStatements.S_mo_212134
import Mathlib

open OMA.S_mo_212134

/- TRUE. The move map is surjective iff the determinant is nonzero in ZMod p. By the Leibniz
formula the determinant is the sum of sign σ over the admissible permutations σ (each cell
goes to itself or to a side neighbour). The grid is bipartite (colour = (row + column) mod 2), so
every cycle of an admissible σ has even length, hence sign σ = (-1)^(number of cycles), and
(p - 1)^k = (-1)^k in ZMod p. So the determinant is the tiling count read in ZMod p. -/

lemma hv_col {m n : ℕ} (u v : Cell m n) (h : SideAdjacent u v) :
    (u.1.val + u.2.val) % 2 = ((v.1.val + v.2.val) + 1) % 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val h1; omega
  · have := congrArg Fin.val h1; omega

lemma hv_even {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (hσ : Admissible σ)
    (c : Equiv.Perm (Cell m n)) (hc : c ∈ σ.cycleFactorsFinset) : 2 ∣ c.support.card := by
  classical
  obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc
  obtain ⟨x, hx⟩ := hcyc.nonempty_support
  have step : ∀ y ∈ c.support, ((c y).1.val + (c y).2.val) % 2 = ((y.1.val + y.2.val) + 1) % 2 := by
    intro y hy
    have hcy : c y ≠ y := Equiv.Perm.mem_support.1 hy
    rw [hagree y hy] at hcy ⊢
    rcases hσ y with h | h
    · exact absurd h hcy
    · exact hv_col _ _ h
  have iter : ∀ k : ℕ, (c ^ k) x ∈ c.support ∧
      (((c ^ k) x).1.val + ((c ^ k) x).2.val) % 2 = ((x.1.val + x.2.val) + k) % 2 := by
    intro k
    induction k with
    | zero => simp [hx]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨Equiv.Perm.apply_mem_support.2 ih.1, ?_⟩
      rw [step _ ih.1]
      omega
  have h1 : (c ^ c.support.card) x = x := by
    rw [← hcyc.orderOf, pow_orderOf_eq_one]; rfl
  have h2 := (iter c.support.card).2
  rw [h1] at h2
  omega

lemma hv_sign {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (hσ : Admissible σ) :
    Equiv.Perm.sign σ = (-1) ^ σ.cycleFactorsFinset.card := by
  classical
  rw [Equiv.Perm.sign_of_cycleType]
  have hcard : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]; rfl
  have hsum : 2 ∣ σ.cycleType.sum := by
    apply Multiset.dvd_sum
    intro x hx
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact hv_even σ hσ c hc
  obtain ⟨k, hk⟩ := hsum
  rw [hcard, hk, pow_add, pow_mul]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_212134.main := by
  intro m n p _ _ hp
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have key : (moveMatrix m n p).det = (coloredTilingCount m n p : ZMod p) := by
    rw [Matrix.det_apply]
    unfold coloredTilingCount
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : Admissible σ
    · rw [if_pos h]
      have hprod : ∏ i, moveMatrix m n p (σ i) i = 1 := by
        apply Finset.prod_eq_one
        intro i _
        unfold moveMatrix
        exact if_pos (h i)
      rw [hprod, hv_sign σ h, Nat.cast_pow, hp1, Units.smul_def, zsmul_eq_mul, mul_one]
      push_cast
      rfl
    · rw [if_neg h]
      unfold Admissible at h
      push_neg at h
      obtain ⟨i, hi⟩ := h
      have hprod : ∏ i, moveMatrix m n p (σ i) i = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        unfold moveMatrix
        exact if_neg (by tauto)
      rw [hprod, smul_zero, Nat.cast_zero]
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, key,
    Ne, ZMod.natCast_eq_zero_iff]
