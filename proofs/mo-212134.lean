import OMAStatements.S_mo_212134

/-!
The Leibniz expansion of `det (moveMatrix m n p)` runs over the admissible permutations, each with
weight `sign σ`. The grid is bipartite under the colouring `(i + j) mod 2`, and an admissible `σ`
swaps colours on its support, so the support has even size and `sign σ = (-1) ^ (number of
cycles)`. Since `p - 1 = -1` in `ZMod p`, the determinant equals the tiling count cast into
`ZMod p`; the move map is onto iff the determinant is nonzero.
-/

namespace OMA.P212134

open OMA.S_mo_212134 Finset Equiv

def col {m n : ℕ} (v : Cell m n) : ℕ := (v.1.val + v.2.val) % 2

theorem col_flip {m n : ℕ} {u v : Cell m n} (h : SideAdjacent u v) : col u ≠ col v := by
  unfold col
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; omega
  · rw [h1]; omega

theorem even_support {m n : ℕ} (σ : Perm (Cell m n)) (h : Admissible σ) :
    Even σ.support.card := by
  classical
  have flip : ∀ v ∈ σ.support, col (σ v) ≠ col v := by
    intro v hv
    rcases h v with h' | h'
    · exact absurd h' (Perm.mem_support.1 hv)
    · exact col_flip h'
  have mapsTo : ∀ c, ∀ v ∈ σ.support.filter (fun v => col v = c),
      σ v ∈ σ.support.filter (fun v => col v = 1 - c) := by
    intro c v hv
    rw [mem_filter] at hv ⊢
    refine ⟨Perm.apply_mem_support.2 hv.1, ?_⟩
    have := flip v hv.1
    have h2 : col (σ v) < 2 := Nat.mod_lt _ (by norm_num)
    have h3 : col v < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have inj : ∀ c, (σ.support.filter (fun v => col v = c)).card ≤
      (σ.support.filter (fun v => col v = 1 - c)).card :=
    fun c => card_le_card_of_injOn σ (mapsTo c) (fun a _ b _ hab => σ.injective hab)
  have h0 := inj 0
  have h1 := inj 1
  simp only [Nat.sub_zero, Nat.sub_self] at h0 h1
  have key := card_filter_add_card_filter_not (s := σ.support) (fun v => col v = 0)
  have e : (σ.support.filter fun v => ¬ col v = 0) = σ.support.filter fun v => col v = 1 := by
    apply filter_congr
    intro v _
    have : col v < 2 := Nat.mod_lt _ (by norm_num)
    omega
  rw [e] at key
  exact ⟨(σ.support.filter fun v => col v = 0).card, by omega⟩

theorem sign_adm {m n : ℕ} (σ : Perm (Cell m n)) (h : Admissible σ) :
    Perm.sign σ = (-1 : ℤˣ) ^ σ.cycleFactorsFinset.card := by
  classical
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType]
  have hc : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by
    rw [Perm.cycleType_def, Multiset.card_map]
    rfl
  rw [hc]
  obtain ⟨a, ha⟩ := even_support σ h
  rw [ha, pow_add, ← two_mul, pow_mul]
  simp

theorem det_eq (m n p : ℕ) (hp : 1 ≤ p) :
    (moveMatrix m n p).det = ((coloredTilingCount m n p : ℕ) : ZMod p) := by
  classical
  rw [Matrix.det_apply, coloredTilingCount, Nat.cast_sum]
  apply sum_congr rfl
  intro σ _
  by_cases h : Admissible σ
  · have hp1 : ∏ i, moveMatrix m n p (σ i) i = 1 := by
      apply prod_eq_one
      intro v _
      simp only [moveMatrix]
      exact if_pos (h v)
    rw [hp1, if_pos h, sign_adm σ h, Nat.cast_pow, Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_self]
    simp [Units.smul_def]
  · have hp0 : ∏ i, moveMatrix m n p (σ i) i = 0 := by
      simp only [Admissible, not_forall] at h
      obtain ⟨v, hv⟩ := h
      apply prod_eq_zero (mem_univ v)
      simp only [moveMatrix]
      exact if_neg hv
    rw [hp0, if_neg h]
    simp

end OMA.P212134

open OMA.S_mo_212134 OMA.P212134 in
theorem OMA.solution : type_of% @OMA.S_mo_212134.main := by
  intro m n p _ _ hp
  haveI := Fact.mk hp
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_eq m n p hp.one_lt.le, Ne, ZMod.natCast_eq_zero_iff]
