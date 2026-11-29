import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3_H2_R1

/-!
Proof of `Erdos643.erdos_643.parts.ii.R3.H2.R1.H1`:
Double-counting upper bound on the total charge of any family `H` of subsets of `Fin n`.
Each 2-subset `p ⊆ Fin n` distributes total weight at most `1` across the edges containing it,
and each ordered pair `(x, y)` with `x ≠ y` distributes total weight at most `1 / 2` across
its wings, giving total charge at most `n.choose 2 + (n * (n - 1)) / 2 = 2 * n.choose 2`.
-/

namespace OMA.P_Erdos643_R3_H2_R1_H1

open scoped BigOperators

private lemma sum_filter_one_div_le_one {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ a ∈ s, if P a then (1 : ℚ) / ((s.filter P).card : ℚ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : (s.filter P).card = 0
  · simp [h]
  · have hq : ((s.filter P).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [mul_one_div_cancel hq]

private lemma sum_filter_one_div_two_le {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ a ∈ s, if P a then (1 : ℚ) / (2 * ((s.filter P).card : ℚ)) else 0) ≤ 1 / 2 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : (s.filter P).card = 0
  · simp [h]
  · have hq : ((s.filter P).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
    have heq : ((s.filter P).card : ℚ) * (1 / (2 * ((s.filter P).card : ℚ))) = 1 / 2 := by
      field_simp [hq]
    rw [heq]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  exact Nat.mul_div_cancel' heven

private lemma part1 (n : ℕ) (H : Finset (Finset (Fin n))) :
    (∑ E ∈ H, ∑ p ∈ E.powersetCard 2,
      (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)) ≤ (n.choose 2 : ℚ) := by
  have hrewrite : ∀ E ∈ H,
      (∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        if p ⊆ E then (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ) else 0 := by
    intro E _
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  calc
    (∑ E ∈ H, ∑ p ∈ E.powersetCard 2, (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ))
        = ∑ E ∈ H, ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if p ⊆ E then (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ) else 0 :=
          Finset.sum_congr rfl hrewrite
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          ∑ E ∈ H, if p ⊆ E then (1 : ℚ) / ((H.filter (fun e => p ⊆ e)).card : ℚ) else 0 :=
          Finset.sum_comm
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (1 : ℚ) :=
          Finset.sum_le_sum (fun p _ => sum_filter_one_div_le_one H (fun e => p ⊆ e))
    _ = (n.choose 2 : ℚ) := by
          simp [Finset.card_powersetCard]

private lemma part2 (n : ℕ) (H : Finset (Finset (Fin n))) :
    (∑ E ∈ H, ∑ x : Fin n, ∑ y : Fin n,
      (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
        (1 : ℚ) / (2 * ((H.filter
          (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
      else 0)) ≤ (n.choose 2 : ℚ) := by
  have hswap :
      (∑ E ∈ H, ∑ x : Fin n, ∑ y : Fin n,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ E ∈ H,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact Finset.sum_comm
  rw [hswap]
  have hle :
      (∑ x : Fin n, ∑ y : Fin n, ∑ E ∈ H,
        (if x ∈ E ∧ y ∉ E ∧ insert y (E.erase x) ∈ H then
          (1 : ℚ) / (2 * ((H.filter
            (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)).card : ℚ))
        else 0)) ≤
      ∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : ℚ) else 1 / 2 := by
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      have hzero : ∀ E ∈ H,
          (if x ∈ E ∧ x ∉ E ∧ insert x (E.erase x) ∈ H then
            (1 : ℚ) / (2 * ((H.filter
              (fun e => x ∈ e ∧ x ∉ e ∧ insert x (e.erase x) ∈ H)).card : ℚ))
          else 0) = 0 := by
        intro E _
        split_ifs with h
        · exact absurd h.1 h.2.1
        · rfl
      rw [Finset.sum_eq_zero hzero]
    · simp only [hxy, ite_false]
      exact sum_filter_one_div_two_le H (fun e => x ∈ e ∧ y ∉ e ∧ insert y (e.erase x) ∈ H)
  have heval : (∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : ℚ) else 1 / 2) = (n.choose 2 : ℚ) := by
    have hinner : ∀ x : Fin n,
        (∑ y : Fin n, if x = y then (0 : ℚ) else 1 / 2) = ((n - 1 : ℕ) : ℚ) * (1 / 2) := by
      intro x
      have h1 : (∑ y : Fin n, if x = y then (0 : ℚ) else 1 / 2) =
          ∑ y ∈ (Finset.univ : Finset (Fin n)).erase x, (1 / 2 : ℚ) := by
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun y => ¬ x = y) =
            (Finset.univ : Finset (Fin n)).erase x := by
          ext y
          simp [eq_comm]
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> rfl
      rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
    calc
      (∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : ℚ) else 1 / 2)
          = ∑ _x : Fin n, ((n - 1 : ℕ) : ℚ) * (1 / 2) := Finset.sum_congr rfl (fun x _ => hinner x)
      _ = (n : ℚ) * (((n - 1 : ℕ) : ℚ) * (1 / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ((n * (n - 1) : ℕ) : ℚ) / 2 := by
            push_cast
            ring
      _ = ((2 * n.choose 2 : ℕ) : ℚ) / 2 := by
            rw [two_mul_choose_two]
      _ = (n.choose 2 : ℚ) := by
            push_cast
            ring
  linarith

end OMA.P_Erdos643_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3_H2_R1.H1 := by
  intro n H
  rw [Finset.sum_add_distrib]
  have h1 := OMA.P_Erdos643_R3_H2_R1_H1.part1 n H
  have h2 := OMA.P_Erdos643_R3_H2_R1_H1.part2 n H
  linarith
