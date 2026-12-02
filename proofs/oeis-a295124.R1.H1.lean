import OMAReductions.R_oeis_a295124_R1

-- Step oeis-a295124.R1.H1: hypothesis H1 of reduction oeis-a295124.R1
-- Credit: @nerd27dk
-- H1 := ∀ k : ℕ, Odd k → Squarefree k →   ∀ l : ℕ, l.Prime → 2^(k.primeFactorsList.length+1)+1 < l →   ∃ t : ℕ, ¬l∣t ∧ ∀ d e : ℕ, k=d*e → ¬l∣2*d+e*t ∧ ¬l∣2*d*t+e
-- Counting: t=0 plus at most two bad residues per factor pair; fewer than l in total.

private lemma card_primeFactors_le_length (k : ℕ) (hk : k ≠ 0) :
    k.primeFactors.card ≤ k.primeFactorsList.length := by
  have hsub : k.primeFactors ⊆ k.primeFactorsList.toFinset := by
    intro p hp
    rw [List.mem_toFinset, Nat.mem_primeFactorsList hk]
    exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  calc k.primeFactors.card ≤ k.primeFactorsList.toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ k.primeFactorsList.length := List.toFinset_card_le _

private lemma card_divisors_sqfree (k : ℕ) (hk : k ≠ 0) (hsq : Squarefree k) :
    k.divisors.card ≤ 2 ^ k.primeFactorsList.length := by
  have h1 : ∀ p ∈ k.primeFactors, k.factorization p = 1 := by
    intro p hp
    have hle := (Nat.squarefree_iff_factorization_le_one hk).mp hsq p
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hprod : ∏ _x ∈ k.primeFactors, 2 = 2 ^ k.primeFactors.card := by
    simp [Finset.prod_const]
  calc k.divisors.card = ∏ x ∈ k.primeFactors, (k.factorization x + 1) :=
        Nat.card_divisors hk
    _ = ∏ _x ∈ k.primeFactors, 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [h1 p hp]
    _ = 2 ^ k.primeFactors.card := hprod
    _ ≤ 2 ^ k.primeFactorsList.length :=
        Nat.pow_le_pow_right (by norm_num) (card_primeFactors_le_length k hk)

theorem OMA.solution : OMA.R_oeis_a295124_R1.H1 := by
  intro k hodd hsq l hl hbig
  have hkpos : 0 < k := hodd.pos
  have hkne : k ≠ 0 := hkpos.ne'
  have hpow2 : (2 : ℕ) ≤ 2 ^ (k.primeFactorsList.length + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k.primeFactorsList.length + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 1 _)
  have hl2 : 2 < l := by omega
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  set D := k.divisors with hD
  set r1 : ℕ → ZMod l :=
    fun d => -(2 * (d : ZMod l)) / ((k / d : ℕ) : ZMod l) with hr1
  set r2 : ℕ → ZMod l :=
    fun d => -((k / d : ℕ) : ZMod l) / (2 * (d : ZMod l)) with hr2
  set S : Finset (ZMod l) := {0} ∪ D.image r1 ∪ D.image r2 with hS
  have hDle : D.card ≤ 2 ^ k.primeFactorsList.length :=
    card_divisors_sqfree k hkne hsq
  have h2len : 2 ^ (k.primeFactorsList.length + 1)
      = 2 * 2 ^ k.primeFactorsList.length := by
    rw [pow_succ]; ring
  have hcard : S.card < l := by
    have hub : S.card ≤ 1 + 2 * D.card := by
      rw [hS]
      have h2 := Finset.card_image_le (s := D) (f := r1)
      have h3 := Finset.card_image_le (s := D) (f := r2)
      have hu0 := Finset.card_union_le
        (({0} : Finset (ZMod l)) ∪ D.image r1) (D.image r2)
      have hu1 := Finset.card_union_le ({0} : Finset (ZMod l)) (D.image r1)
      rw [Finset.card_singleton] at hu1
      omega
    omega
  have huniv : (Finset.univ : Finset (ZMod l)).card = l := by
    rw [Finset.card_univ, ZMod.card]
  have hcard' : S.card < (Finset.univ : Finset (ZMod l)).card := by rwa [huniv]
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
  simp only [hS, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hz
  obtain ⟨hz0, hz1, hz2⟩ :
      z ≠ 0 ∧ (∀ d ∈ D, r1 d ≠ z) ∧ (∀ d ∈ D, r2 d ≠ z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hz (Or.inl (Or.inl h))
    · intro d hd h; exact hz (Or.inl (Or.inr ⟨d, hd, h⟩))
    · intro d hd h; exact hz (Or.inr ⟨d, hd, h⟩)
  have hT : ((z.val : ℕ) : ZMod l) = z := ZMod.natCast_zmod_val z
  have h20 : (2 : ZMod l) ≠ 0 := by
    intro h
    have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  refine ⟨z.val, ?_, ?_⟩
  · intro hdiv
    apply hz0
    have h0 : ((z.val : ℕ) : ZMod l) = 0 :=
      (ZMod.natCast_eq_zero_iff z.val l).mpr hdiv
    rwa [ZMod.natCast_zmod_val] at h0
  · intro d e hke
    have hd0 : d ≠ 0 := fun h => hkne (by rw [hke, h, zero_mul])
    have he0' : e ≠ 0 := fun h => hkne (by rw [hke, h, mul_zero])
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdvd : d ∣ k := ⟨e, hke⟩
    have hdmem : d ∈ D := by
      rw [hD]; exact Nat.mem_divisors.mpr ⟨hdvd, hkne⟩
    have hkdiv : k / d = e := by
      rw [hke, mul_comm d e]; exact Nat.mul_div_cancel _ hdpos
    have hll_of : l ∣ d → l ∣ e → False := by
      intro hld hle
      have hll : l * l ∣ k := by rw [hke]; exact mul_dvd_mul hld hle
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq l hl) hll
    have hr1e : r1 d = -(2 * (d : ZMod l)) / (e : ZMod l) := by
      rw [hr1]; simp only []; rw [hkdiv]
    have hr2e : r2 d = -((e : ZMod l)) / (2 * (d : ZMod l)) := by
      rw [hr2]; simp only []; rw [hkdiv]
    constructor
    · -- ¬ l ∣ 2 * d + e * t
      have hpc : ((2 * d + e * z.val : ℕ) : ZMod l)
          = 2 * (d : ZMod l) + (e : ZMod l) * ((z.val : ℕ) : ZMod l) := by
        push_cast; ring
      by_cases he0 : (e : ZMod l) = 0
      · have hle : l ∣ e := (ZMod.natCast_eq_zero_iff e l).mp he0
        have hld : ¬ l ∣ d := fun h => hll_of h hle
        have hd0' : (d : ZMod l) ≠ 0 :=
          fun h => hld ((ZMod.natCast_eq_zero_iff d l).mp h)
        have h2d : ((2 * d : ℕ) : ZMod l) ≠ 0 := by
          intro h
          push_cast at h
          rcases mul_eq_zero.mp h with h' | h'
          · exact h20 h'
          · exact hd0' h'
        have hET : (e : ZMod l) * ((z.val : ℕ) : ZMod l) = 0 := by
          rw [he0, zero_mul]
        have hsum : ((2 * d + e * z.val : ℕ) : ZMod l) = ((2 * d : ℕ) : ZMod l) := by
          rw [hpc]
          push_cast
          rw [hET, add_zero]
        intro hdiv
        have hcast := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
        rw [hsum] at hcast
        exact h2d hcast
      · have hr1ne : r1 d ≠ z := hz1 d hdmem
        have hfac : 2 * (d : ZMod l) + (e : ZMod l) * z
            = (e : ZMod l) * (z - r1 d) := by
          rw [hr1e]
          field_simp
          ring
        have hne : 2 * (d : ZMod l) + (e : ZMod l) * z ≠ 0 := by
          rw [hfac]
          exact mul_ne_zero he0 (sub_ne_zero.mpr (Ne.symm hr1ne))
        intro hdiv
        have hcast := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
        rw [hpc, hT] at hcast
        exact hne hcast
    · -- ¬ l ∣ 2 * d * t + e
      have hpc : ((2 * d * z.val + e : ℕ) : ZMod l)
          = 2 * (d : ZMod l) * ((z.val : ℕ) : ZMod l) + (e : ZMod l) := by
        push_cast; ring
      have h2d_cast : ((2 * d : ℕ) : ZMod l) = 2 * (d : ZMod l) := by
        push_cast; ring
      by_cases h2d0 : (2 : ZMod l) * (d : ZMod l) = 0
      · have h2ddvd : l ∣ 2 * d := by
          have h0 : ((2 * d : ℕ) : ZMod l) = 0 := by rw [h2d_cast]; exact h2d0
          exact (ZMod.natCast_eq_zero_iff _ l).mp h0
        have hld : l ∣ d := by
          rcases hl.dvd_mul.mp h2ddvd with h | h
          · have hle2 := Nat.le_of_dvd (by norm_num) h
            omega
          · exact h
        have hle : ¬ l ∣ e := fun h => hll_of hld h
        have he0'' : (e : ZMod l) ≠ 0 :=
          fun h => hle ((ZMod.natCast_eq_zero_iff e l).mp h)
        have hecast : ((e : ℕ) : ZMod l) ≠ 0 := he0''
        have hsum : ((2 * d * z.val + e : ℕ) : ZMod l) = ((e : ℕ) : ZMod l) := by
          rw [hpc]
          have h2T : 2 * (d : ZMod l) * ((z.val : ℕ) : ZMod l) = 0 := by
            rw [h2d0, zero_mul]
          rw [h2T, zero_add]
        intro hdiv
        have hcast := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
        rw [hsum] at hcast
        exact hecast hcast
      · have hr2ne : r2 d ≠ z := hz2 d hdmem
        have hDD0 : (d : ZMod l) ≠ 0 := by
          intro h
          apply h2d0
          rw [h, mul_zero]
        have hfac : 2 * (d : ZMod l) * z + (e : ZMod l)
            = (2 * (d : ZMod l)) * (z - r2 d) := by
          rw [hr2e]
          field_simp
          ring
        have hne : 2 * (d : ZMod l) * z + (e : ZMod l) ≠ 0 := by
          rw [hfac]
          exact mul_ne_zero h2d0 (sub_ne_zero.mpr (Ne.symm hr2ne))
        intro hdiv
        have hcast := (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
        rw [hpc, hT] at hcast
        exact hne hcast
