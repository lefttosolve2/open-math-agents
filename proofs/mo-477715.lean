import OMAStatements.S_mo_477715

open Finset

private lemma int_natAbs_sq_cast (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  rw [← Int.natAbs_pow]
  exact Int.natAbs_of_nonneg (sq_nonneg z)

private lemma natAbs_sq_le_toNat {z : ℤ} {S : ℤ} (hS : 0 ≤ S) (h : z ^ 2 ≤ S) :
    z.natAbs ^ 2 ≤ S.toNat := by
  have hz : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := int_natAbs_sq_cast z
  have h' : ((z.natAbs ^ 2 : ℕ) : ℤ) ≤ (S.toNat : ℤ) := by
    simpa [hz, Int.toNat_of_nonneg hS] using h
  exact_mod_cast h'

private lemma natAbs_le_sqrt_of_sq_le {z : ℤ} {S : ℤ} (hS : 0 ≤ S) (h : z ^ 2 ≤ S) :
    z.natAbs ≤ Nat.sqrt S.toNat := by
  rw [Nat.le_sqrt]
  simpa [pow_two] using natAbs_sq_le_toNat hS h

theorem OMA.solution : type_of% @OMA.S_mo_477715.main := by
  intro a r x
  let S : ℤ := (x.sqrt : ℤ) + r
  let T : Finset ℕ := OMA.S_mo_477715.squareTerm a r x
  let f : ℕ → ℕ := fun p => (a p).natAbs

  have hsubset : T.image f ⊆ Finset.range (Nat.sqrt S.toNat + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hpT, rfl⟩
    have hpT' : p ∈ OMA.S_mo_477715.squareTerm a r x := by
      simpa [T] using hpT
    have hp_range : p ∈ Finset.range (x.sqrt + 1) :=
      (Finset.mem_filter.mp hpT').1
    have hp_prop : Nat.Prime p ∧ a p ^ 2 = r + (p : ℤ) :=
      (Finset.mem_filter.mp hpT').2
    have heq : a p ^ 2 = r + (p : ℤ) := hp_prop.2
    have hp_lt : p < x.sqrt + 1 := Finset.mem_range.mp hp_range
    have hp_le : p ≤ x.sqrt := by omega
    have hp_le_int : (p : ℤ) ≤ (x.sqrt : ℤ) := by exact_mod_cast hp_le
    have hsq_le_S : (a p) ^ 2 ≤ S := by
      dsimp [S]
      rw [heq]
      omega
    have hS_nonneg : 0 ≤ S := le_trans (sq_nonneg (a p)) hsq_le_S
    have hle_sqrt : (a p).natAbs ≤ Nat.sqrt S.toNat :=
      natAbs_le_sqrt_of_sq_le hS_nonneg hsq_le_S
    change (a p).natAbs ∈ Finset.range (Nat.sqrt S.toNat + 1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle_sqrt)

  have hinj : Set.InjOn f (↑T) := by
    intro p hpT q hqT hpq
    have hpT' : p ∈ OMA.S_mo_477715.squareTerm a r x := by
      simpa [T] using hpT
    have hqT' : q ∈ OMA.S_mo_477715.squareTerm a r x := by
      simpa [T] using hqT
    have heqp : a p ^ 2 = r + (p : ℤ) := (Finset.mem_filter.mp hpT').2.2
    have heqq : a q ^ 2 = r + (q : ℤ) := (Finset.mem_filter.mp hqT').2.2
    change (a p).natAbs = (a q).natAbs at hpq
    have hsq : (a p) ^ 2 = (a q) ^ 2 := by
      have hcase : a p = a q ∨ a p = - a q :=
        Int.natAbs_eq_natAbs_iff.mp hpq
      rcases hcase with h | h
      · rw [h]
      · rw [h]
        ring
    have hp_eq_q_int : (p : ℤ) = (q : ℤ) := by
      calc
        (p : ℤ) = (a p) ^ 2 - r := by
          rw [heqp]
          ring
        _ = (a q) ^ 2 - r := by
          rw [hsq]
        _ = (q : ℤ) := by
          rw [heqq]
          ring
    exact_mod_cast hp_eq_q_int

  have hcard : (T.image f).card = T.card :=
    Finset.card_image_of_injOn hinj

  have hle : T.card ≤ (Finset.range (Nat.sqrt S.toNat + 1)).card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset

  simpa [T, S] using hle
