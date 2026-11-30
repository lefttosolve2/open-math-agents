import OMAStatements.S_mo_510477

open OMA.S_mo_510477

private def good (n : ℕ) : Prop := 2 ≤ n ∧ Even n.primeFactorsList.sum

-- Multiplication by 3 flips the parity and gives witnesses in a different residue class.
private def goodWitness (i : ℕ) : ℕ :=
  if Even (3 * i + 2).primeFactorsList.sum then 3 * i + 2 else 3 * (3 * i + 2)

private theorem goodWitness_injective : Function.Injective goodWitness := by
  intro i j hij
  unfold goodWitness at hij
  split at hij <;> split at hij <;> omega

private theorem goodWitness_good (i : ℕ) : good (goodWitness i) := by
  unfold goodWitness
  split
  next hi => exact ⟨by omega, hi⟩
  next hi =>
    refine ⟨by omega, ?_⟩
    have hsum := (Nat.perm_primeFactorsList_mul (a := 3) (b := 3 * i + 2)
      (by omega) (by omega)).sum_eq
    rw [List.sum_append, Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3)] at hsum
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rw [hsum]
    rw [Nat.even_iff] at hi ⊢
    omega

private theorem good_infinite : (Set.ofPred good).Infinite :=
  Set.infinite_of_injective_forall_mem goodWitness_injective goodWitness_good

private theorem evenSopfr_le_linear (n : ℕ) : evenSopfr n ≤ 9 * n + 6 := by
  classical
  have hcard : n + 1 ≤ ((Finset.range (9 * n + 7)).filter good).card := by
    rw [← Finset.card_range (n + 1)]
    apply Finset.card_le_card_of_injOn goodWitness
    · intro i hi
      have hin := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, goodWitness_good i⟩
      unfold goodWitness
      split <;> omega
    · exact goodWitness_injective.injOn
  have hcount : n < Nat.count good (9 * n + 7) := by
    rw [Nat.count_eq_card_filter_range]
    exact hcard
  have hn := Nat.nth_lt_of_lt_count hcount
  change evenSopfr n < 9 * n + 7 at hn
  omega

-- The largest first occurrence can increase by at most C when one prime is added.
private theorem firstGap_le_rank (C : ℕ) (hC : ∀ p : ℕ, p.Prime → debt p ≤ C)
    (k : ℕ) : firstGap (Nat.nth Nat.Prime k) ≤ C * (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hprev : ((Finset.range (Nat.nth Nat.Prime k)).filter Nat.Prime).sup firstGap ≤
        C * k := by
      apply Finset.sup_le
      intro q hq
      obtain ⟨hq, hprime⟩ := Finset.mem_filter.mp hq
      let j := Nat.count Nat.Prime q
      have hj : Nat.nth Nat.Prime j = q := Nat.nth_count hprime
      have hjk : j < k := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
        (by simpa only [hj] using Finset.mem_range.mp hq)
      rw [← hj]
      exact (ih j hjk).trans (Nat.mul_le_mul_left C (by omega))
    have hd := hC (Nat.nth Nat.Prime k)
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k)
    unfold debt at hd
    rw [Nat.mul_succ]
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510477.main) := by
  rintro ⟨C, hC⟩
  let n := 40 * (C + 1)
  let m := C * n + 1
  let first : ℕ → ℕ := fun i => firstGap (Nat.nth Nat.Prime i)
  have hgap (i : ℕ) : gap (first i) = Nat.nth Nat.Prime i := by
    have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    exact Nat.sInf_mem (show {j : ℕ | gap j = Nat.nth Nat.Prime i}.Nonempty from
      (hC _ hprime).1)
  have hinj : Function.Injective first := by
    intro i j h
    apply Nat.nth_injective Nat.infinite_setOfPred_prime
    rw [← hgap i, ← hgap j, h]
  have hsubset : (Finset.range n).image first ⊆ Finset.range m := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    have h := firstGap_le_rank C (fun p hp => (hC p hp).2) i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.trans (Nat.mul_le_mul_left C hi')))
  -- The selected prime gaps are distinct terms of one telescoping sum.
  have hsum : (∑ i ∈ Finset.range n, i) ≤ 9 * m + 6 := calc
    (∑ i ∈ Finset.range n, i) ≤ ∑ i ∈ Finset.range n, gap (first i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hgap]
      exact Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    _ = ∑ j ∈ (Finset.range n).image first, gap j :=
      (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ j ∈ Finset.range m, gap j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
    _ ≤ 9 * m + 6 := by
      have hmono : Monotone evenSopfr := Nat.nth_monotone good_infinite
      simp only [gap]
      rw [Finset.sum_range_tsub hmono]
      exact (Nat.sub_le _ _).trans (evenSopfr_le_linear m)
  have h := Nat.mul_le_mul_right 2 hsum
  rw [Finset.sum_range_id_mul_two] at h
  have hn : n - 1 = 40 * C + 39 := by
    dsimp [n]
    omega
  rw [hn] at h
  dsimp [m, n] at h
  nlinarith
