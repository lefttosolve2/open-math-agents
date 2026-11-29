import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Bound a matching by partitioning its endpoints into decreasing chains. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ (T : Finset ℕ) (g : ℕ → ℕ), StrictMonoOn g T →
      (∀ r ∈ T,
        let q := g r
        r ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧
        q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        r ∣ 1 + q ^ n.factorization q ∧
        ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1) → T.card ≤ M

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ n.factorization 3 →
    ∀ (T : Finset ℕ) (g : ℕ → ℕ), StrictAntiOn g T →
      (∀ r ∈ T,
        let q := g r
        r ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧
        q ≠ 2 ∧ q % 3 = 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        r ∣ 1 + q ^ n.factorization q ∧
        ∀ k ∈ Finset.Ico 1 (2 * n.factorization q), ¬ r ∣ q ^ k - 1) → T.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(A + 1) * B, fun n hn hthree T g hinj hedge => ?_⟩
  -- Rank each endpoint by the longest increasing chain strictly below it in both coordinates.
  let chains (r : ℕ) := T.powerset.filter (fun (S : Finset ℕ) =>
    StrictMonoOn g S ∧ ∀ x ∈ S, x < r ∧ g x < g r)
  have nonempty (r) : (chains r).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [StrictMonoOn]
  let rank (r : ℕ) := (chains r).sup Finset.card
  have best (r) : ∃ S ∈ chains r, S.card = rank r := by
    obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup _ (nonempty r) Finset.card
    exact ⟨S, hS, heq.symm⟩
  have bounded (r) : rank r ≤ A := by
    obtain ⟨S, hS, heq⟩ := best r
    obtain ⟨hsub, hmono, _⟩ := Finset.mem_filter.mp hS
    rw [← heq]
    exact hA n hn hthree S g hmono (fun x hx => hedge x (Finset.mem_powerset.mp hsub hx))
  have grows {r s : ℕ} (hr : r ∈ T) (hrs : r < s) (hgs : g r < g s) : rank r < rank s := by
    obtain ⟨S, hS, heq⟩ := best r
    obtain ⟨hsub, hmono, hlt⟩ := Finset.mem_filter.mp hS
    have hnew : r ∉ S := fun h => (Nat.lt_irrefl r) (hlt r h).1
    have hchain : insert r S ∈ chains s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hr (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (lt_irrefl _ hxy).elim
          · exact (lt_asymm hxy (hlt _ hy).1).elim
        · rcases Finset.mem_insert.mp hy with hyr | hy
          · exact hyr.symm ▸ (hlt _ hxS).2
          · exact hmono hxS hy hxy
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hrs, hgs⟩
        · exact ⟨(hlt _ hx).1.trans hrs, (hlt _ hx).2.trans hgs⟩
    have hle := Finset.le_sup (f := Finset.card) hchain
    change (insert r S).card ≤ rank s at hle
    rw [Finset.card_insert_of_notMem hnew, heq] at hle
    omega
  calc
    T.card = ∑ i ∈ T.image rank, (T.filter (fun r => rank r = i)).card :=
      Finset.card_eq_sum_card_image rank T
    _ ≤ ∑ _i ∈ T.image rank, B := by
      apply Finset.sum_le_sum
      intro i _
      apply hB n hn hthree _ g
      · intro r hr s hs hrs
        obtain ⟨hrT, hri⟩ := Finset.mem_filter.mp hr
        obtain ⟨hsT, hsi⟩ := Finset.mem_filter.mp hs
        rcases lt_trichotomy (g r) (g s) with h | h | h
        · have := grows hrT hrs h
          omega
        · exact (hrs.ne (hinj hrT hsT h)).elim
        · exact h
      · exact fun r hr => hedge r (Finset.mem_filter.mp hr).1
    _ = (T.image rank).card * B := by simp
    _ ≤ (A + 1) * B := by
      apply Nat.mul_le_mul_right
      have hsub : T.image rank ⊆ Finset.range (A + 1) := by
        intro i hi
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded r))
      simpa using Finset.card_le_card hsub

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
