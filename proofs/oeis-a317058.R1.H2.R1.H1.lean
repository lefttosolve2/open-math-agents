import OMAReductions.R_oeis_a317058_R1_H2_R1

-- Step oeis-a317058.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a317058.R1.H2.R1
-- Credit: @markgoho

open Finset

theorem OMA.sum_all_pow (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    ∑ x : ZMod p, x ^ k = if (p - 1) ∣ k then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ]
    exact isUnit_iff_ne_zero
  have h := FiniteField.sum_pow_units (ZMod p) k
  rw [ZMod.card] at h
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk.ne',
          add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ k : ZMod p) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := h

theorem OMA.sum_range_p (p k : ℕ) [Fact p.Prime] :
    ∑ j ∈ range p, ((j : ZMod p)) ^ k = ∑ x : ZMod p, x ^ k := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun j => (j : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro j _; exact mem_univ _
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro j hj; exact ZMod.val_cast_of_lt (mem_range.mp hj)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro j _; rfl

theorem OMA.sum_block (p k t : ℕ) [Fact p.Prime] :
    ∑ i ∈ range (p * t), ((i : ZMod p)) ^ k = t * ∑ j ∈ range p, ((j : ZMod p)) ^ k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hx : ∀ x ∈ range p, (((p * t + x : ℕ)) : ZMod p) ^ k = (x : ZMod p) ^ k := by
      intro x _
      push_cast
      simp
    rw [sum_congr rfl hx]
    push_cast
    ring

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1.H1 := by
  intro m k p hk hp hpm
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := hpm
  rw [← ZMod.natCast_eq_natCast_iff, Nat.mul_div_cancel_left t hp.pos]
  have hsum : ((∑ i ∈ range (p * t), i ^ k : ℕ) : ZMod p) =
      ∑ i ∈ range (p * t), ((i : ZMod p)) ^ k := by push_cast; rfl
  rw [hsum, OMA.sum_block, OMA.sum_range_p, OMA.sum_all_pow p k hk]
  by_cases h : (p - 1) ∣ k
  · simp only [h, if_true]
    push_cast [Nat.cast_sub hp.one_le]
    simp
  · simp only [h, if_false]
    simp
