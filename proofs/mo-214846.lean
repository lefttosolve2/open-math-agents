import OMAStatements.S_mo_214846
import Mathlib

/-!
Write gcd i j as the sum of totient d over the divisors d of gcd i j, i.e. over d in [1, n] dividing
both i and j. Swap the sums: for fixed d the pairs (i, j) with d dividing both number (n / d) ^ 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  unfold OMA.S_mo_214846.G
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have key : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, Nat.gcd i j =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ i ∧ d ∣ j then Nat.totient d else 0 := by
    intro i hi j _
    have hi' := Finset.mem_Icc.mp hi
    have hipos : 0 < i := hi'.1
    have hg : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left _ hipos
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 n).filter (fun d => d ∣ i ∧ d ∣ j) = (Nat.gcd i j).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, hg.ne'⟩
      · rintro ⟨⟨h1, h2⟩, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 hipos, (Nat.le_of_dvd hipos h1).trans hi'.2⟩, h1, h2⟩
    rw [hset]
    exact (Nat.sum_totient _).symm
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, Nat.gcd i j
      = ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
          (if d ∣ i ∧ d ∣ j then Nat.totient d else 0) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => key i hi j hj
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if d ∣ i ∧ d ∣ j then Nat.totient d else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if d ∣ i ∧ d ∣ j then Nat.totient d else 0) := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 n, Nat.totient d * (n / d) ^ 2 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have hc : ((Finset.Icc 1 n).filter (fun x => d ∣ x)).card = n / d := by
          rw [hI]
          exact Nat.Ioc_filter_dvd_card_eq_div n d
        have hrow : ∀ i, ∑ j ∈ Finset.Icc 1 n, (if d ∣ i ∧ d ∣ j then Nat.totient d else 0) =
            if d ∣ i then n / d * Nat.totient d else 0 := by
          intro i
          by_cases h : d ∣ i
          · simp only [h, true_and, if_true]
            rw [← Finset.sum_filter, Finset.sum_const, hc, smul_eq_mul]
          · simp [h]
        rw [Finset.sum_congr rfl fun i _ => hrow i, ← Finset.sum_filter, Finset.sum_const, hc,
          smul_eq_mul]
        ring
