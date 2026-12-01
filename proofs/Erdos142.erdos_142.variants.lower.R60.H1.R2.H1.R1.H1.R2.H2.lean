import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R2.H1.R1.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R2.H1.R1.H1.R2
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro N hN A
  haveI : NeZero (4 * N + 1) := ⟨by omega⟩
  let B : ZMod (4 * N + 1) → Finset ℕ :=
    fun x => (Finset.range N).filter (fun b => x + (b : ZMod (4 * N + 1)) ∈ A)
  have hcard : ∀ x : ZMod (4 * N + 1), (B x).card =
      ∑ b ∈ Finset.range N, if x + (b : ZMod (4 * N + 1)) ∈ A then (1 : ℕ) else 0 := by
    intro x
    rw [← Finset.sum_filter]
    simp [B, Finset.sum_const]
  have hAcard : ∑ y : ZMod (4 * N + 1), (if y ∈ A then (1 : ℕ) else 0) = A.card := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (ZMod (4 * N + 1))).filter (fun y => y ∈ A) = A := by
      ext y
      simp
    rw [hfilt]
    simp [Finset.sum_const]
  have hsum : ∑ x : ZMod (4 * N + 1), (B x).card = N * A.card := by
    calc
      ∑ x : ZMod (4 * N + 1), (B x).card
          = ∑ x : ZMod (4 * N + 1), ∑ b ∈ Finset.range N,
              if x + (b : ZMod (4 * N + 1)) ∈ A then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl (fun x _ => hcard x)
      _ = ∑ b ∈ Finset.range N, ∑ x : ZMod (4 * N + 1),
              if x + (b : ZMod (4 * N + 1)) ∈ A then (1 : ℕ) else 0 :=
            Finset.sum_comm
      _ = ∑ _b ∈ Finset.range N, A.card := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            let e : ZMod (4 * N + 1) ≃ ZMod (4 * N + 1) :=
              { toFun := fun x => x + (b : ZMod (4 * N + 1))
                invFun := fun y => y - (b : ZMod (4 * N + 1))
                left_inv := fun x => add_sub_cancel_right x (b : ZMod (4 * N + 1))
                right_inv := fun y => sub_add_cancel y (b : ZMod (4 * N + 1)) }
            have hbij : ∑ x : ZMod (4 * N + 1),
                (if x + (b : ZMod (4 * N + 1)) ∈ A then (1 : ℕ) else 0) =
                ∑ y : ZMod (4 * N + 1), (if y ∈ A then (1 : ℕ) else 0) :=
              Equiv.sum_comp e (fun y : ZMod (4 * N + 1) => if y ∈ A then (1 : ℕ) else 0)
            rw [hbij, hAcard]
      _ = N * A.card := by
            simp [Finset.sum_const, Finset.card_range]
  by_contra hnone
  have hlt_all : ∀ x : ZMod (4 * N + 1), 5 * (B x).card < A.card := by
    intro x
    by_contra hnotlt
    exact hnone ⟨x, B x, Finset.filter_subset _ _, show A.card ≤ 5 * (B x).card by omega,
      fun b hb => (Finset.mem_filter.mp hb).2⟩
  have hne : (Finset.univ : Finset (ZMod (4 * N + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsum_lt : ∑ x : ZMod (4 * N + 1), 5 * (B x).card <
      ∑ _x : ZMod (4 * N + 1), A.card :=
    Finset.sum_lt_sum_of_nonempty hne (fun x _ => hlt_all x)
  have hlhs : ∑ x : ZMod (4 * N + 1), 5 * (B x).card = 5 * (N * A.card) := by
    rw [← Finset.mul_sum, hsum]
  have hrhs : ∑ _x : ZMod (4 * N + 1), A.card = (4 * N + 1) * A.card := by
    simp [Finset.sum_const, Fintype.card_univ, ZMod.card]
  rw [hlhs, hrhs] at hsum_lt
  have hle : (4 * N + 1) * A.card ≤ 5 * (N * A.card) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right A.card (by omega)
  omega
