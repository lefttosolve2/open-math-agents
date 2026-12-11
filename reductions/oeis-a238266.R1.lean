import OMAStatements.S_oeis_a238266

/-!
Doubling preserves each representation and accounts for exactly the even
summands in the new count. The extra representations have two odd summands.
The level set is therefore finite exactly when there are finitely many odd
cores reaching it and every dyadic chain that reaches it later gains a new
odd representation.
-/

namespace OMA.R_oeis_a238266_R1

open OMA.S_oeis_a238266

private theorem form_double (a : ℕ) : IsForm (2 * a) ↔ IsForm a := by
  by_cases ha : a = 0
  · simp [ha, IsForm]
  have htwo : (2 : ℕ).primeFactors = {2} := by decide +kernel
  simp only [IsForm, Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) ha, htwo,
    Finset.singleton_union, Finset.erase_insert_eq_erase]
  have hap : 0 < a := Nat.pos_of_ne_zero ha
  have hb : 0 < 2 * a := by omega
  simp only [hap, hb, true_and]

private def reps (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m / 2)).filter fun i => IsForm i ∧ IsForm (m - i)

private theorem even_card (m : ℕ) :
    ((reps (2 * m)).filter (fun i => 2 ∣ i)).card = ways m := by
  symm
  change (reps m).card = _
  refine Finset.card_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [reps, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨ha0, ham⟩, hf, hg⟩ := ha
    refine ⟨⟨⟨by omega, by omega⟩, (form_double a).mpr hf, ?_⟩, by omega⟩
    rw [← Nat.mul_sub]
    exact (form_double (m - a)).mpr hg
  · intro b hb
    simp only [reps, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    obtain ⟨⟨⟨hb0, hbm⟩, hf, hg⟩, hEven⟩ := hb
    have he : 2 * (b / 2) = b := by omega
    rw [← he] at hf hg
    rw [← Nat.mul_sub] at hg
    exact ⟨⟨by omega, by omega⟩, (form_double _).mp hf, (form_double _).mp hg⟩
  · intro a ha
    omega
  · intro b hb
    have he := (Finset.mem_filter.mp hb).2
    omega

/-- The representations with an odd smaller summand. At an even total both summands are odd. -/
private def oddCount (m : ℕ) : ℕ := ((reps m).filter (fun i => ¬ 2 ∣ i)).card

/-- All even representations come from doubling, with the odd ones contributing the increment. -/
theorem ways_double (m : ℕ) : ways (2 * m) = ways m + oddCount (2 * m) := by
  have h := Finset.card_filter_add_card_filter_not (s := reps (2 * m)) (fun i => 2 ∣ i)
  rw [even_card] at h
  exact h.symm

private def chain (o k : ℕ) : ℕ := 2 ^ k * o

private theorem chain_succ (o k : ℕ) : chain o (k + 1) = 2 * chain o k := by
  simp only [chain, pow_succ']
  ac_rfl

private theorem chain_growth (o k : ℕ) :
    ways (chain o (k + 1)) = ways (chain o k) + oddCount (chain o (k + 1)) := by
  rw [chain_succ, ways_double]

private theorem chain_mono (o : ℕ) : Monotone (fun k => ways (chain o k)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [chain_growth]
  exact Nat.le_add_right _ _

private def level (n o : ℕ) : Set ℕ := {k | ways (chain o k) = n}
private def cores (n : ℕ) : Set ℕ := {o | Odd o ∧ (level n o).Nonempty}

/-- Only finitely many odd cores have a dyadic multiple at a given positive level. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (cores n).Finite

/-- After reaching a positive level, the dyadic chain later acquires an odd representation. -/
def H2 : Prop := ∀ n o j : ℕ, 1 ≤ n → Odd o → j ∈ level n o →
  ∃ k : ℕ, j ≤ k ∧ 0 < oddCount (chain o (k + 1))

theorem finite_level (h : H2) {n o : ℕ} (hn : 1 ≤ n) (ho : o ∈ cores n) :
    (level n o).Finite := by
  obtain ⟨ho, j, hj⟩ := ho
  obtain ⟨k, hjk, hp⟩ := h n o j hn ho hj
  have hge : ways (chain o j) ≤ ways (chain o k) := chain_mono o hjk
  change ways (chain o j) = n at hj
  rw [hj] at hge
  have hg := chain_growth o k
  have hgt : n < ways (chain o (k + 1)) := by omega
  apply (Set.finite_Iio (k + 1)).subset
  intro z hz
  change ways (chain o z) = n at hz
  change z < k + 1
  by_contra! hle
  have hm : ways (chain o (k + 1)) ≤ ways (chain o z) := chain_mono o hle
  omega

/-- The original finite level set is a finite union of images of finite sets of exponents. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238266.main := by
  intro h₁ h₂ n hn
  have hf : (⋃ o ∈ cores n, chain o '' level n o).Finite :=
    (h₁ n hn).biUnion fun o ho => (finite_level h₂ hn ho).image _
  apply hf.subset
  intro m hm
  change ways m = n at hm
  have hm0 : m ≠ 0 := by
    intro he
    subst m
    have hz : ways 0 = 0 := by decide +kernel
    omega
  let o := ordCompl[2] m
  let j := m.factorization 2
  have hodd : Odd o := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two hm0
    exact ⟨o / 2, by omega⟩
  have he : chain o j = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hj : j ∈ level n o := by change ways (chain o j) = n; rwa [he]
  exact Set.mem_iUnion.mpr ⟨o, Set.mem_iUnion.mpr ⟨⟨hodd, j, hj⟩, j, hj, he⟩⟩

private theorem chain_strict {o : ℕ} (ho : Odd o) : StrictMono (chain o) := by
  have hpos : 0 < o := by obtain ⟨t, ht⟩ := ho; omega
  intro j k hjk
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hjk) hpos

/-- The core and growth conditions are also necessary for the conjecture. -/
theorem necessary (h : type_of% @OMA.S_oeis_a238266.main) : H1 ∧ H2 := by
  constructor
  · intro n hn
    apply ((h n hn).image (fun m => ordCompl[2] m)).subset
    intro o ho
    obtain ⟨ho, j, hj⟩ := ho
    have hno : ¬ 2 ∣ o := by obtain ⟨t, ht⟩ := ho; omega
    exact ⟨chain o j, hj, Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two hno⟩
  · intro n o j hn ho hj
    by_contra! hno
    have hf : (chain o '' level n o).Finite := (h n hn).subset (by
      rintro _ ⟨k, hk, rfl⟩
      exact hk)
    have hfinite := (Set.finite_image_iff (chain_strict ho).injective.injOn).mp hf
    obtain ⟨b, hb⟩ := hfinite.bddAbove
    have hstay (k : ℕ) : j + k ∈ level n o := by
      induction k with
      | zero => simpa using hj
      | succ k ih =>
        change ways (chain o (j + k)) = n at ih
        change ways (chain o (j + (k + 1))) = n
        rw [← Nat.add_assoc, chain_growth, ih]
        have hzero : oddCount (chain o (j + k + 1)) = 0 := by
          have hbound := hno (j + k) (by omega)
          omega
        simp [hzero]
    have hl : j + (b + 1) ≤ b := hb (hstay (b + 1))
    omega

end OMA.R_oeis_a238266_R1
