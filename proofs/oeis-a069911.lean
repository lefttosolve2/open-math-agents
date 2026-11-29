import OMAStatements.S_oeis_a069911
import Mathlib

/-!
# Proof of OEIS A069911: Slater's product and the inverse of the A035457 series

We prove `∀ n : ℕ, (a n : ℚ) = -b (4 * n + 3)` using formal power series over `ℚ`:
1. Express the generating functions of `a` and `a035457` as finite products modulo `X ^ (N + 1)`.
2. Prove the generalized Jacobi Triple Product identity in `PowerSeries ℚ` from the finite
   `q`-binomial theorem.
3. Deduce Euler's Pentagonal Number Theorem (`a = 3, b = 1`) and extract its odd-indexed
   coefficients to show `B * ∏ (1 - X ^ k) ≡ W (mod X ^ (N + 1))`.
4. Deduce Watson's Quintuple Product Identity by multiplying the Jacobi Triple Products for
   `(a, b) = (8, 3)` and `(16, 14)` and factoring out `∏ (1 - X ^ (16 * k))`.
5. Combine with the generating function of `a` and cancel the unit `∏ (1 - X ^ k)`.
-/

open OMA.S_oeis_a069911

namespace OMA.S_oeis_a069911.Proof

/-! ### Section 1: Coefficient agreement modulo `X ^ M` -/

private def Agree (M : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ n < M, PowerSeries.coeff n f = PowerSeries.coeff n g

private lemma Agree.refl {M : ℕ} (f : PowerSeries ℚ) : Agree M f f := fun _ _ => rfl

private lemma Agree.symm {M : ℕ} {f g : PowerSeries ℚ} (h : Agree M f g) : Agree M g f :=
  fun n hn => (h n hn).symm

private lemma Agree.trans {M : ℕ} {f g h : PowerSeries ℚ}
    (h1 : Agree M f g) (h2 : Agree M g h) : Agree M f h :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma Agree.mono {M₁ M₂ : ℕ} {f g : PowerSeries ℚ}
    (hle : M₁ ≤ M₂) (h : Agree M₂ f g) : Agree M₁ f g :=
  fun n hn => h n (lt_of_lt_of_le hn hle)

private lemma Agree.mul {M : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : Agree M f₁ g₁) (h2 : Agree M f₂ g₂) : Agree M (f₁ * f₂) (g₁ * g₂) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma Agree.finset_sum {ι : Type*} {s : Finset ι} {M : ℕ}
    {f g : ι → PowerSeries ℚ} (h : ∀ i ∈ s, Agree M (f i) (g i)) :
    Agree M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi n hn

private lemma Agree.finset_prod {ι : Type*} {s : Finset ι} {M : ℕ}
    {f g : ι → PowerSeries ℚ} (h : ∀ i ∈ s, Agree M (f i) (g i)) :
    Agree M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Agree.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma Agree.cancel_right {M : ℕ} {f g u : PowerSeries ℚ}
    (hu : PowerSeries.constantCoeff u ≠ 0) (h : Agree M (f * u) (g * u)) :
    Agree M f g := by
  have hunit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)
  obtain ⟨v, hv⟩ := hunit
  have hmul : Agree M ((f * u) * (v⁻¹ : (PowerSeries ℚ)ˣ)) ((g * u) * (v⁻¹ : (PowerSeries ℚ)ˣ)) :=
    h.mul (Agree.refl _)
  simpa [mul_assoc, ← hv] using hmul

private lemma Agree.cancel_left {M : ℕ} {f g u : PowerSeries ℚ}
    (hu : PowerSeries.constantCoeff u ≠ 0) (h : Agree M (u * f) (u * g)) :
    Agree M f g := by
  apply Agree.cancel_right hu
  simpa [mul_comm] using h

private lemma agree_one_sub_X_pow {M k : ℕ} (hk : M ≤ k) :
    Agree M (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) 1 := by
  intro n hn
  rw [map_sub, PowerSeries.coeff_X_pow]
  have hne : n ≠ k := by omega
  simp [hne]

private lemma constantCoeff_one_sub_X_pow {k : ℕ} (hk : 0 < k) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) = 1 := by
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

private lemma constantCoeff_prod_one_sub_X_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ s, 0 < e i) :
    PowerSeries.constantCoeff (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (e i))) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i hi => constantCoeff_one_sub_X_pow (he i hi)

private lemma coeff_X_pow_mul (k n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (n + k) ((PowerSeries.X : PowerSeries ℚ) ^ k * f) =
      PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (k, n)]
  · simp [PowerSeries.coeff_X_pow]
  · intro p hp hne
    rw [PowerSeries.coeff_X_pow]
    have hp' : p.1 + p.2 = n + k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : p.1 ≠ k := by
      intro h1
      apply hne
      ext
      · exact h1
      · omega
    simp [h1]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

private lemma agree_mul_X_pow_zero {M k : ℕ} (hk : M ≤ k) (f : PowerSeries ℚ) :
    Agree M ((PowerSeries.X : PowerSeries ℚ) ^ k * f) 0 := by
  intro n hn
  rw [PowerSeries.coeff_mul, map_zero]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [PowerSeries.coeff_X_pow]
  have hne : p.1 ≠ k := by omega
  simp [hne]

private lemma agree_prod_filter_le {M : ℕ} (s : Finset ℕ) (h : ∀ i ∈ s, M ≤ i) :
    Agree M (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) 1 := by
  have := Agree.finset_prod (s := s) (M := M)
    (f := fun i => 1 - (PowerSeries.X : PowerSeries ℚ) ^ i) (g := fun _ => 1)
    (fun i hi => agree_one_sub_X_pow (h i hi))
  simpa using this

private lemma agree_prod_subset_of_ge {M : ℕ} {s t : Finset ℕ} (hst : s ⊆ t)
    (hge : ∀ i ∈ t, i ∉ s → M ≤ i) :
    Agree M (∏ i ∈ t, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i))
      (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) := by
  rw [← Finset.prod_sdiff hst]
  have h1 : Agree M (∏ i ∈ t \ s, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) 1 :=
    agree_prod_filter_le (t \ s) fun i hi =>
      hge i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  simpa using h1.mul (Agree.refl _)

/-! ### Section 2: Generating functions of restricted partitions and `expand` -/

private lemma mem_restricted_iff {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {p : Nat.Partition n} :
    p ∈ Nat.Partition.restricted n P ↔ ∀ i ∈ p.parts, P i := by
  simp [Nat.Partition.restricted]

private noncomputable def partGen (T : Finset ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((Nat.Partition.restricted n (· ∈ T)).card : ℚ)

private lemma partGen_empty : partGen ∅ = 1 := by
  ext n
  rw [partGen, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    have hset : Nat.Partition.restricted 0 (· ∈ (∅ : Finset ℕ)) = {Nat.Partition.indiscrete 0} := by
      ext p
      rw [mem_restricted_iff, Finset.mem_singleton]
      constructor
      · intro _
        ext
        have hp0 : p.parts = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hpos := p.parts_pos hx
          have hle := Multiset.le_sum_of_mem hx
          rw [p.parts_sum] at hle
          omega
        rw [hp0]
        simp [Nat.Partition.indiscrete]
      · rintro rfl x hx
        simp [Nat.Partition.indiscrete] at hx
    rw [hset, Finset.card_singleton]
    simp
  | succ m =>
    have hset : Nat.Partition.restricted (m + 1) (· ∈ (∅ : Finset ℕ)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_restricted_iff] at hp
      have hne : p.parts ≠ 0 := by
        intro h0
        have := p.parts_sum
        rw [h0, Multiset.sum_zero] at this
        omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      exact Finset.notMem_empty x (hp x hx)
    rw [hset, Finset.card_empty]
    simp [PowerSeries.coeff_one]

private lemma card_restricted_insert_lt (T : Finset ℕ) (k n : ℕ) (hn : n < k) :
    (Nat.Partition.restricted n (· ∈ insert k T)).card =
      (Nat.Partition.restricted n (· ∈ T)).card := by
  congr 1
  ext p
  rw [mem_restricted_iff, mem_restricted_iff]
  constructor
  · intro hp x hx
    rcases Finset.mem_insert.mp (hp x hx) with rfl | hxT
    · have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      omega
    · exact hxT
  · intro hp x hx
    exact Finset.mem_insert_of_mem (hp x hx)

private lemma card_restricted_insert_ge (T : Finset ℕ) (k n : ℕ) (hk : 0 < k)
    (hkt : k ∉ T) (hn : k ≤ n) :
    (Nat.Partition.restricted n (· ∈ insert k T)).card =
      (Nat.Partition.restricted n (· ∈ T)).card +
      (Nat.Partition.restricted (n - k) (· ∈ insert k T)).card := by
  classical
  let S := Nat.Partition.restricted n (· ∈ insert k T)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun p => k ∉ p.parts)]
  congr 1
  · congr 1
    ext p
    simp only [S, Finset.mem_filter, mem_restricted_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hp, hkn⟩ x hx
      rcases hp x hx with rfl | hxT
      · exact (hkn hx).elim
      · exact hxT
    · intro hp
      exact ⟨fun x hx => Or.inr (hp x hx), fun hkmem => hkt (hp k hkmem)⟩
  · refine Finset.card_bij
      (fun p hp =>
        { parts := p.parts.erase k
          parts_pos := fun hx => p.parts_pos (Multiset.mem_of_mem_erase hx)
          parts_sum := by
            have hkmem : k ∈ p.parts := by
              have := (Finset.mem_filter.mp hp).2
              simpa using this
            have hsum := Multiset.sum_erase hkmem
            rw [p.parts_sum] at hsum
            omega })
      ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, mem_restricted_iff] at hp ⊢
      intro x hx
      exact hp.1 x (Multiset.mem_of_mem_erase hx)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : k ∈ p₁.parts := by simpa using (Finset.mem_filter.mp hp₁).2
      have h2 : k ∈ p₂.parts := by simpa using (Finset.mem_filter.mp hp₂).2
      have hparts : p₁.parts.erase k = p₂.parts.erase k := congrArg Nat.Partition.parts heq
      ext
      rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts]
    · intro q hq
      rw [mem_restricted_iff] at hq
      refine ⟨{ parts := k ::ₘ q.parts
                parts_pos := by
                  intro x hx
                  rcases Multiset.mem_cons.mp hx with rfl | hx'
                  · exact hk
                  · exact q.parts_pos hx'
                parts_sum := by
                  rw [Multiset.sum_cons, q.parts_sum]
                  omega }, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, mem_restricted_iff, not_not]
        refine ⟨?_, Multiset.mem_cons_self k q.parts⟩
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact Finset.mem_insert_self x T
        · exact hq x hx'
      · ext
        simp

private lemma partGen_insert_mul (T : Finset ℕ) (k : ℕ) (hk : 0 < k) (hkt : k ∉ T) :
    partGen (insert k T) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) = partGen T := by
  ext n
  rw [mul_sub, mul_one, map_sub]
  have hcoeff_xk :
      PowerSeries.coeff n (partGen (insert k T) * (PowerSeries.X : PowerSeries ℚ) ^ k) =
        if k ≤ n then PowerSeries.coeff (n - k) (partGen (insert k T)) else 0 := by
    split_ifs with hkn
    · rw [mul_comm]
      have h1 := coeff_X_pow_mul k (n - k) (partGen (insert k T))
      rwa [show n - k + k = n by omega] at h1
    · rw [mul_comm]
      exact agree_mul_X_pow_zero (M := n + 1) (by omega) _ n (by omega)
  rw [hcoeff_xk]
  simp only [partGen, PowerSeries.coeff_mk]
  split_ifs with hkn
  · have hcard := card_restricted_insert_ge T k n hk hkt hkn
    push_cast [hcard]
    ring
  · have hlt : n < k := by omega
    rw [card_restricted_insert_lt T k n hlt, sub_zero]

private lemma partGen_mul_prod (T : Finset ℕ) (hT : ∀ i ∈ T, 0 < i) :
    partGen T * ∏ i ∈ T, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [partGen_empty]
  | insert k T hkt ih =>
    rw [Finset.prod_insert hkt, ← mul_assoc,
      partGen_insert_mul T k (hT k (Finset.mem_insert_self k T)) hkt]
    exact ih fun i hi => hT i (Finset.mem_insert_of_mem hi)

private lemma restricted_gen_agree (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Agree (N + 1)
      ((PowerSeries.mk fun n => ((Nat.Partition.restricted n P).card : ℚ)) *
        ∏ i ∈ (Finset.Icc 1 N).filter P, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) 1 := by
  let T := (Finset.Icc 1 N).filter P
  have hT : ∀ i ∈ T, 0 < i := fun i hi => (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have hagree : Agree (N + 1)
      (PowerSeries.mk fun n => ((Nat.Partition.restricted n P).card : ℚ)) (partGen T) := by
    intro n hn
    simp only [partGen, PowerSeries.coeff_mk]
    congr 2
    ext p
    rw [mem_restricted_iff, mem_restricted_iff]
    constructor
    · intro hp x hx
      have hpos := p.parts_pos hx
      have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hp x hx⟩
    · intro hp x hx
      exact (Finset.mem_filter.mp (hp x hx)).2
  have hmul := hagree.mul (Agree.refl (∏ i ∈ T, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)))
  rwa [partGen_mul_prod T hT] at hmul

private noncomputable def expand (d : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % d = 0 then PowerSeries.coeff (n / d) f else 0

private lemma coeff_expand_mul {d : ℕ} (hd : 0 < d) (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (d * n) (expand d f) = PowerSeries.coeff n f := by
  simp [expand, Nat.mul_div_right _ hd]

private lemma expand_one {d : ℕ} (_hd : 0 < d) : expand d 1 = 1 := by
  ext n
  simp only [expand, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hmod : n % d = 0
    · have hne : n / d ≠ 0 := by
        intro hq
        have := Nat.div_add_mod n d
        rw [hq, hmod] at this
        omega
      simp [h0, hmod, hne]
    · simp [h0, hmod]

private lemma expand_X_pow {d : ℕ} (hd : 0 < d) (k : ℕ) :
    expand d ((PowerSeries.X : PowerSeries ℚ) ^ k) = (PowerSeries.X : PowerSeries ℚ) ^ (d * k) := by
  ext n
  simp only [expand, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases heq : n = d * k
  · subst heq
    simp [Nat.mul_div_right _ hd]
  · by_cases hmod : n % d = 0
    · have hne : n / d ≠ k := by
        intro hq
        apply heq
        have := Nat.div_add_mod n d
        rw [hq, hmod] at this
        omega
      simp [heq, hmod, hne]
    · simp [heq, hmod]

private lemma expand_sub {d : ℕ} (f g : PowerSeries ℚ) :
    expand d (f - g) = expand d f - expand d g := by
  ext n
  simp only [expand, PowerSeries.coeff_mk, map_sub]
  split_ifs <;> ring

private lemma expand_mul {d : ℕ} (hd : 0 < d) (f g : PowerSeries ℚ) :
    expand d (f * g) = expand d f * expand d g := by
  ext n
  simp only [expand, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hmod : n % d = 0
  · simp only [hmod, ↓reduceIte]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun p => p.1 % d = 0 ∧ p.2 % d = 0)]
    · refine Finset.sum_bij (fun p _ => (p.1 / d, p.2 / d)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        have h1 := Nat.div_add_mod p.1 d
        have h2 := Nat.div_add_mod p.2 d
        have h3 := Nat.div_add_mod n d
        have hmul : d * (p.1 / d + p.2 / d) = d * (n / d) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hd hmul
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        have h1 := Nat.div_add_mod p₁.1 d
        have h2 := Nat.div_add_mod p₁.2 d
        have h3 := Nat.div_add_mod p₂.1 d
        have h4 := Nat.div_add_mod p₂.2 d
        ext <;> nlinarith
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        refine ⟨(d * q.1, d * q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Nat.mul_mod_right,
            and_self, and_true]
          have h3 := Nat.div_add_mod n d
          nlinarith
        · ext <;> simp [Nat.mul_div_right _ hd]
      · intro p hp
        simp only [Finset.mem_filter] at hp
        simp [hp.2.1, hp.2.2]
    · intro p _ hne
      by_contra hnot
      apply hne
      by_cases h1 : p.1 % d = 0
      · have h2 : p.2 % d ≠ 0 := fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  · simp only [hmod, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % d = 0
    · have h2 : p.2 % d ≠ 0 := by
        intro h2
        apply hmod
        rw [← hp', Nat.add_mod, h1, h2]
        simp
      simp [h1, h2]
    · simp [h1]

private lemma expand_prod {ι : Type*} {d : ℕ} (hd : 0 < d) (s : Finset ι)
    (f : ι → PowerSeries ℚ) :
    expand d (∏ i ∈ s, f i) = ∏ i ∈ s, expand d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expand_one hd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, expand_mul hd, ih]

private lemma expand_agree {d M : ℕ} {f g : PowerSeries ℚ}
    (h : Agree M f g) : Agree (d * M) (expand d f) (expand d g) := by
  intro n hn
  simp only [expand, PowerSeries.coeff_mk]
  split_ifs with hmod
  · apply h
    exact Nat.div_lt_of_lt_mul hn
  · rfl

private lemma a035457_zero : a035457 0 = 1 := by
  have hset : Nat.Partition.restricted 0 (fun i => i % 4 = 2) = {Nat.Partition.indiscrete 0} := by
    ext p
    rw [mem_restricted_iff, Finset.mem_singleton]
    constructor
    · intro _
      ext
      have hp0 : p.parts = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := p.parts_pos hx
        have hle := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hle
        omega
      rw [hp0]
      simp [Nat.Partition.indiscrete]
    · rintro rfl x hx
      simp [Nat.Partition.indiscrete] at hx
  rw [a035457, hset, Finset.card_singleton]

private noncomputable def P_odd (N : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1))

private noncomputable def P_all (N : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ k)

private lemma b_eq_coeff_P_odd (n N : ℕ) (hn : n < N) :
    b (4 * n + 3) = PowerSeries.coeff (2 * n + 1) (P_odd N) := by
  let G : PowerSeries ℚ := PowerSeries.mk fun m => (a035457 m : ℚ)
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := by
    simp [G, a035457_zero]
  have hGinv : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hG0
  have hgen : Agree (4 * N + 1)
      (G * ∏ i ∈ (Finset.Icc 1 (4 * N)).filter (fun i => i % 4 = 2),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) 1 :=
    restricted_gen_agree (fun i => i % 4 = 2) (4 * N)
  have hfilter : (Finset.Icc 1 (4 * N)).filter (fun i => i % 4 = 2) =
      (Finset.range N).image (fun k => 4 * k + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩
      exact ⟨i / 4, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hprod : ∏ i ∈ (Finset.Icc 1 (4 * N)).filter (fun i => i % 4 = 2),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) = expand 2 (P_odd N) := by
    rw [hfilter, Finset.prod_image (by intro x _ y _ h; dsimp at h; omega)]
    rw [P_odd, expand_prod (by omega)]
    apply Finset.prod_congr rfl
    intro k _
    rw [expand_sub, expand_one (by omega), expand_X_pow (by omega)]
    ring_nf
  rw [hprod] at hgen
  have hagree : Agree (4 * N + 1) (expand 2 (P_odd N)) G⁻¹ := by
    have hmul := (Agree.refl G⁻¹).mul hgen
    have hGinv' : G⁻¹ * G = 1 := by rw [mul_comm, hGinv]
    simpa [← mul_assoc, hGinv'] using hmul
  have hb : b (4 * n + 3) = PowerSeries.coeff (4 * n + 2) G⁻¹ := by
    simp [b, G]
  rw [hb, ← hagree (4 * n + 2) (by omega)]
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by ring
  rw [h2, coeff_expand_mul (by omega)]

/-! ### Section 3: Generalized Jacobi Triple Product in `PowerSeries ℚ` -/

private def qbinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qbinom q n (k + 1) + q ^ (n - k) * qbinom q n k

private lemma qbinom_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qbinom q n 0 = 1 := by
  cases n <;> rfl

private lemma qbinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) :
    ∀ n k, n < k → qbinom q n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [qbinom]
    rw [qbinom_eq_zero_of_lt q n (k + 1) (by omega), qbinom_eq_zero_of_lt q n k (by omega)]
    ring

private lemma qbinom_self {R : Type*} [CommRing R] (q : R) :
    ∀ n, qbinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qbinom, Nat.sub_self, pow_zero, one_mul]
    rw [qbinom_eq_zero_of_lt q n (n + 1) (by omega), qbinom_self q n, zero_add]

private lemma qbinom_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : R) :
    ∀ n k, φ (qbinom q n k) = qbinom (φ q) n k
  | 0, 0 => map_one φ
  | 0, k + 1 => map_zero φ
  | n + 1, 0 => map_one φ
  | n + 1, k + 1 => by
    simp only [qbinom, map_add, map_mul, map_pow, qbinom_map φ q n (k + 1), qbinom_map φ q n k]

private lemma qbinom_thm {R : Type*} [CommRing R] (q : R) :
    ∀ n : ℕ,
      ∏ k ∈ Finset.range n, (1 + Polynomial.X * Polynomial.C (q ^ k)) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j) * Polynomial.X ^ j
  | 0 => by simp [qbinom]
  | n + 1 => by
    rw [Finset.prod_range_succ, qbinom_thm q n]
    ext d
    rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    have hterm1 : ∀ j : ℕ, Polynomial.coeff
        (Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j) * (Polynomial.X : Polynomial R) ^ j) d =
        if d = j then q ^ (j * (j - 1) / 2) * qbinom q n j else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> ring
    have hterm1' : ∀ j : ℕ, Polynomial.coeff
        (Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q (n + 1) j) *
          (Polynomial.X : Polynomial R) ^ j) d =
        if d = j then q ^ (j * (j - 1) / 2) * qbinom q (n + 1) j else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> ring
    have hterm2 :
        Polynomial.coeff
          ((∑ j ∈ Finset.range (n + 1),
              Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j) *
                (Polynomial.X : Polynomial R) ^ j) *
            (Polynomial.X * Polynomial.C (q ^ n))) d =
        if 0 < d ∧ d - 1 < n + 1 then
          q ^ ((d - 1) * (d - 2) / 2) * qbinom q n (d - 1) * q ^ n
        else 0 := by
      rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      have h1 : ∀ j : ℕ,
          Polynomial.coeff
            (Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j) *
                (Polynomial.X : Polynomial R) ^ j *
              (Polynomial.X * Polynomial.C (q ^ n))) d =
          if d = j + 1 then q ^ (j * (j - 1) / 2) * qbinom q n j * q ^ n else 0 := by
        intro j
        have heq : Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j) *
              (Polynomial.X : Polynomial R) ^ j *
            (Polynomial.X * Polynomial.C (q ^ n)) =
            Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q n j * q ^ n) *
              (Polynomial.X : Polynomial R) ^ (j + 1) := by
          simp only [map_mul, pow_succ]
          ac_rfl
        rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> ring
      simp_rw [h1]
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.add_right_cancel_iff, Nat.succ_pos, Nat.add_sub_cancel, true_and]
        by_cases hd' : d' < n + 1
        · rw [if_pos hd', Finset.sum_eq_single d']
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_range.mpr hd')).elim
        · rw [if_neg hd']
          apply Finset.sum_eq_zero
          intro j hj
          have := Finset.mem_range.mp hj
          simp [show d' ≠ j by omega]
    simp_rw [hterm1, hterm1']
    rw [hterm2]
    cases d with
    | zero =>
      simp [qbinom_zero_right]
    | succ d' =>
      by_cases hd' : d' < n + 1
      · have hd'2 : d' + 1 < n + 2 := by omega
        have hsum_rhs : (∑ j ∈ Finset.range (n + 2),
            if d' + 1 = j then q ^ (j * (j - 1) / 2) * qbinom q (n + 1) j else 0) =
            q ^ ((d' + 1) * d' / 2) * qbinom q (n + 1) (d' + 1) := by
          rw [Finset.sum_eq_single (d' + 1)]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro hmem; exact (hmem (Finset.mem_range.mpr hd'2)).elim
        rw [hsum_rhs]
        have hsum_lhs : (∑ j ∈ Finset.range (n + 1),
            if d' + 1 = j then q ^ (j * (j - 1) / 2) * qbinom q n j else 0) =
            q ^ ((d' + 1) * d' / 2) * qbinom q n (d' + 1) := by
          by_cases hlt : d' + 1 < n + 1
          · rw [Finset.sum_eq_single (d' + 1)]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro hmem; exact (hmem (Finset.mem_range.mpr hlt)).elim
          · rw [qbinom_eq_zero_of_lt q n (d' + 1) (by omega), mul_zero]
            apply Finset.sum_eq_zero
            intro j hj
            have := Finset.mem_range.mp hj
            simp [show d' + 1 ≠ j by omega]
        rw [hsum_lhs, if_pos ⟨Nat.succ_pos _, hd'⟩]
        simp only [Nat.add_sub_cancel, qbinom]
        have hexp : d' * (d' - 1) / 2 + n = (d' + 1) * d' / 2 + (n - d') := by
          have h1 : (d' + 1) * d' / 2 = d' * (d' - 1) / 2 + d' := by
            cases d' with
            | zero => simp
            | succ m =>
              have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
              rw [this, Nat.add_mul_div_left _ _ (by omega)]
              simp
          omega
        calc
          q ^ ((d' + 1) * d' / 2) * qbinom q n (d' + 1) +
              q ^ (d' * (d' - 1) / 2) * qbinom q n d' * q ^ n
            = q ^ ((d' + 1) * d' / 2) * qbinom q n (d' + 1) +
              q ^ (d' * (d' - 1) / 2 + n) * qbinom q n d' := by rw [pow_add]; ring
          _ = q ^ ((d' + 1) * d' / 2) * qbinom q n (d' + 1) +
              q ^ ((d' + 1) * d' / 2 + (n - d')) * qbinom q n d' := by rw [hexp]
          _ = q ^ ((d' + 1) * d' / 2) * (qbinom q n (d' + 1) + q ^ (n - d') * qbinom q n d') := by
              rw [pow_add]; ring
      · have h1 : (∑ j ∈ Finset.range (n + 1),
            if d' + 1 = j then q ^ (j * (j - 1) / 2) * qbinom q n j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have := Finset.mem_range.mp hj
          simp [show d' + 1 ≠ j by omega]
        have h2 : (∑ j ∈ Finset.range (n + 2),
            if d' + 1 = j then q ^ (j * (j - 1) / 2) * qbinom q (n + 1) j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have := Finset.mem_range.mp hj
          simp [show d' + 1 ≠ j by omega]
        rw [h1, h2, if_neg (by omega), add_zero]

private lemma tri_int_nonneg (t : ℤ) : 0 ≤ t * (t - 1) / 2 := by
  have h : 0 ≤ t * (t - 1) := by
    rcases le_or_gt t 0 with ht | ht
    · exact mul_nonneg_of_nonpos_of_nonpos ht (by omega)
    · exact mul_nonneg (by omega) (by omega)
  omega

private lemma tri_shift_nat (j M : ℕ) :
    (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat + j * M =
      j * (j - 1) / 2 + M * (M + 1) / 2 := by
  have hnn := tri_int_nonneg ((j : ℤ) - M)
  have heven1 : 2 ∣ ((j : ℤ) - M) * ((j : ℤ) - M - 1) := Int.even_mul_pred_self _ |>.two_dvd
  have heven2 : 2 ∣ (j : ℕ) * (j - 1) := Nat.even_mul_pred_self j |>.two_dvd
  have heven3 : 2 ∣ M * (M + 1) := Nat.even_mul_succ_self M |>.two_dvd
  have h1 : (2 : ℤ) * ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat : ℤ) =
      ((j : ℤ) - M) * ((j : ℤ) - M - 1) := by
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mul_ediv_cancel' heven1
  have h2 : (2 : ℤ) * ((j * (j - 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
    have : 2 * (j * (j - 1) / 2) = j * (j - 1) := Nat.mul_div_cancel' heven2
    cases j with
    | zero => simp
    | succ j' =>
      have hcast : (2 : ℤ) * (((j' + 1) * j' / 2 : ℕ) : ℤ) = ((j' + 1 : ℕ) : ℤ) * (j' : ℤ) := by
        exact_mod_cast this
      push_cast at hcast ⊢
      linarith
  have h3 : (2 : ℤ) * ((M * (M + 1) / 2 : ℕ) : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by
    have : 2 * (M * (M + 1) / 2) = M * (M + 1) := Nat.mul_div_cancel' heven3
    exact_mod_cast this
  have hZ : ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat : ℤ) + (j : ℤ) * (M : ℤ) =
      ((j * (j - 1) / 2 : ℕ) : ℤ) + ((M * (M + 1) / 2 : ℕ) : ℤ) := by
    linarith
  exact_mod_cast hZ

private lemma qbinom_symm (M : ℕ) :
    ∏ k ∈ Finset.range M,
      ((1 + Polynomial.X * Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ k)) *
        (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (k + 1)))) =
      ∑ j ∈ Finset.range (2 * M + 1),
        Polynomial.C ((Polynomial.X : Polynomial ℚ) ^
            ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat) *
          qbinom (Polynomial.X : Polynomial ℚ) (2 * M) j) * Polynomial.X ^ j := by
  let q : Polynomial ℚ := Polynomial.X
  let F : Polynomial (Polynomial ℚ) :=
    ∏ k ∈ Finset.range M,
      ((1 + Polynomial.X * Polynomial.C (q ^ k)) * (Polynomial.X + Polynomial.C (q ^ (k + 1))))
  let G : Polynomial (Polynomial ℚ) :=
    ∑ j ∈ Finset.range (2 * M + 1),
      Polynomial.C (q ^ ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat) *
        qbinom q (2 * M) j) * Polynomial.X ^ j
  let φ : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X * Polynomial.C (q ^ M))
  have hφC : ∀ c : Polynomial ℚ, φ (Polynomial.C c) = Polynomial.C c := fun c => by
    simp [φ]
  have hφX : φ Polynomial.X = Polynomial.X * Polynomial.C (q ^ M) := by
    simp [φ]
  have hφ_eq : φ F = φ G := by
    have hF : φ F = Polynomial.C (q ^ (M * (M + 1) / 2)) *
        ∏ k ∈ Finset.range (2 * M), (1 + Polynomial.X * Polynomial.C (q ^ k)) := by
      simp only [F, map_prod, map_mul, map_add, map_one, hφC, hφX]
      rw [Finset.prod_mul_distrib]
      have hpart1 :
          ∏ k ∈ Finset.range M,
            (1 + Polynomial.X * Polynomial.C (q ^ M) * Polynomial.C (q ^ k)) =
          ∏ k ∈ Finset.range M, (1 + Polynomial.X * Polynomial.C (q ^ (M + k))) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [mul_assoc, ← map_mul, ← pow_add]
      have hpart2 :
          ∏ k ∈ Finset.range M,
            (Polynomial.X * Polynomial.C (q ^ M) + Polynomial.C (q ^ (k + 1))) =
          Polynomial.C (q ^ (M * (M + 1) / 2)) *
            ∏ k ∈ Finset.range M, (1 + Polynomial.X * Polynomial.C (q ^ k)) := by
        have hstep : ∀ k ∈ Finset.range M,
            Polynomial.X * Polynomial.C (q ^ M) + Polynomial.C (q ^ (k + 1)) =
            Polynomial.C (q ^ (k + 1)) * (1 + Polynomial.X * Polynomial.C (q ^ (M - 1 - k))) := by
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [mul_add, mul_one, mul_left_comm, ← map_mul, ← pow_add,
            show k + 1 + (M - 1 - k) = M by omega, add_comm]
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
        apply congrArg₂ (· * ·)
        · rw [← map_prod, Finset.prod_pow_eq_pow_sum]
          apply congrArg Polynomial.C
          apply congrArg (q ^ ·)
          clear hpart1 hstep F G φ hφC hφX
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by omega)]
        · rw [← Finset.prod_range_reflect (fun k => 1 + Polynomial.X * Polynomial.C (q ^ k)) M]
      rw [hpart1, hpart2, ← mul_assoc, mul_comm (∏ k ∈ Finset.range M, _), mul_assoc]
      apply congrArg (Polynomial.C (q ^ (M * (M + 1) / 2)) * ·)
      rw [two_mul, Finset.prod_range_add, mul_comm]
    have hG : φ G = Polynomial.C (q ^ (M * (M + 1) / 2)) *
        ∑ j ∈ Finset.range (2 * M + 1),
          Polynomial.C (q ^ (j * (j - 1) / 2) * qbinom q (2 * M) j) * Polynomial.X ^ j := by
      simp only [G, map_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, hφC, hφX, mul_pow, ← map_pow, ← pow_mul]
      have h1 : Polynomial.C (q ^ ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat) *
          qbinom q (2 * M) j) * (Polynomial.X ^ j * Polynomial.C (q ^ (M * j))) =
          Polynomial.C (q ^ ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat + j * M) *
            qbinom q (2 * M) j) * Polynomial.X ^ j := by
        rw [mul_comm (Polynomial.X ^ j), ← mul_assoc, ← map_mul, pow_add, mul_comm M j]
        apply congrArg (· * Polynomial.X ^ j)
        exact congrArg Polynomial.C (by ac_rfl)
      rw [h1, tri_shift_nat j M, pow_add, ← mul_assoc, ← map_mul]
      apply congrArg (· * Polynomial.X ^ j)
      exact congrArg Polynomial.C (by ac_rfl)
    rw [hF, hG, qbinom_thm q (2 * M)]
  apply Polynomial.ext
  intro d
  have hcoeff_φ : ∀ P : Polynomial (Polynomial ℚ),
      Polynomial.coeff (φ P) d = Polynomial.coeff P d * q ^ (M * d) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, Polynomial.coeff_add, ih₁, ih₂, add_mul]
    | monomial n a =>
      have hmon : φ (Polynomial.monomial n a) =
          Polynomial.C (a * q ^ (M * n)) * Polynomial.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hφC, hφX, mul_pow,
          ← map_pow, ← pow_mul, mul_comm (Polynomial.X ^ n), ← mul_assoc, ← map_mul]
      rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases h : d = n
      · subst h; simp
      · have h' : n ≠ d := Ne.symm h
        simp [h, h']
  have hd : Polynomial.coeff F d * q ^ (M * d) = Polynomial.coeff G d * q ^ (M * d) := by
    rw [← hcoeff_φ F, ← hcoeff_φ G, hφ_eq]
  have hqne : q ^ (M * d) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  exact mul_right_cancel₀ hqne hd

private lemma qbinom_prod_eq {R : Type*} [CommRing R] (q : R) :
    ∀ n j, j ≤ n →
      (∏ i ∈ Finset.Icc 1 j, (1 - q ^ i)) * (∏ i ∈ Finset.Icc 1 (n - j), (1 - q ^ i)) *
        qbinom q n j = ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i)
  | 0, 0, _ => by simp [qbinom]
  | n + 1, 0, _ => by simp [qbinom]
  | n + 1, j + 1, hjn => by
    by_cases hlt : j + 1 ≤ n
    · simp only [qbinom, mul_add]
      have hsplit1 : ∏ i ∈ Finset.Icc 1 (n + 1 - (j + 1)), (1 - q ^ i) =
          (∏ i ∈ Finset.Icc 1 (n - (j + 1)), (1 - q ^ i)) * (1 - q ^ (n - j)) := by
        have h1 : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        have h2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [h1, h2, Finset.prod_Icc_succ_top (by omega)]
      have hsplit2 : ∏ i ∈ Finset.Icc 1 (j + 1), (1 - q ^ i) =
          (∏ i ∈ Finset.Icc 1 j, (1 - q ^ i)) * (1 - q ^ (j + 1)) := by
        rw [Finset.prod_Icc_succ_top (by omega)]
      have hterm1 :
          (∏ i ∈ Finset.Icc 1 (j + 1), (1 - q ^ i)) *
            (∏ i ∈ Finset.Icc 1 (n + 1 - (j + 1)), (1 - q ^ i)) * qbinom q n (j + 1) =
          (1 - q ^ (n - j)) * ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) := by
        rw [hsplit1, ← qbinom_prod_eq q n (j + 1) hlt]
        ring
      have hterm2 :
          (∏ i ∈ Finset.Icc 1 (j + 1), (1 - q ^ i)) *
            (∏ i ∈ Finset.Icc 1 (n + 1 - (j + 1)), (1 - q ^ i)) *
            (q ^ (n - j) * qbinom q n j) =
          q ^ (n - j) * (1 - q ^ (j + 1)) * ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) := by
        have heq : n + 1 - (j + 1) = n - j := by omega
        rw [hsplit2, heq, ← qbinom_prod_eq q n j (by omega)]
        ring
      rw [hterm1, hterm2, Finset.prod_Icc_succ_top (by omega)]
      have hcomb : (1 - q ^ (n - j)) + q ^ (n - j) * (1 - q ^ (j + 1)) = 1 - q ^ (n + 1) := by
        have hpow : q ^ (n - j) * q ^ (j + 1) = q ^ (n + 1) := by
          rw [← pow_add, show n - j + (j + 1) = n + 1 by omega]
        linear_combination -hpow
      calc
        (1 - q ^ (n - j)) * ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) +
            q ^ (n - j) * (1 - q ^ (j + 1)) * ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i)
          = ((1 - q ^ (n - j)) + q ^ (n - j) * (1 - q ^ (j + 1))) *
              ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) := by ring
        _ = (1 - q ^ (n + 1)) * ∏ i ∈ Finset.Icc 1 n, (1 - q ^ i) := by rw [hcomb]
        _ = (∏ i ∈ Finset.Icc 1 n, (1 - q ^ i)) * (1 - q ^ (n + 1)) := mul_comm _ _
    · have heq : j + 1 = n + 1 := by omega
      rw [heq, Nat.sub_self, qbinom_self]
      simp

private lemma jtp_exp_ge_abs {a b : ℕ} (hb : 0 < b) (hba : b < a) (m : ℤ) :
    |m| ≤ (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m := by
  have heven : 2 ∣ m * (m - 1) := Int.even_mul_pred_self m |>.two_dvd
  have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Int.mul_ediv_cancel' heven
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]
    have htri : 0 ≤ m * (m - 1) / 2 := tri_int_nonneg m
    have h1 : 0 ≤ (a : ℤ) * (m * (m - 1) / 2) := mul_nonneg (by omega) htri
    have h2' : m ≤ (b : ℤ) * m := by nlinarith
    linarith
  · rw [abs_of_neg hm]
    let u : ℤ := -m
    have hu : 1 ≤ u := by omega
    have htri : m * (m - 1) / 2 = u * (u + 1) / 2 := by
      have : m * (m - 1) = u * (u + 1) := by dsimp [u]; ring
      rw [this]
    have htri2 : u ≤ u * (u + 1) / 2 := by
      have hev : 2 ∣ u * (u + 1) := Int.even_mul_succ_self u |>.two_dvd
      have := Int.mul_ediv_cancel' hev
      nlinarith
    have hbm : (b : ℤ) * m = -(b : ℤ) * u := by dsimp [u]; ring
    rw [htri, hbm]
    nlinarith

private noncomputable def jtpSeries (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m = (n : ℤ) then
        if m % 2 = 0 then (1 : ℚ) else -1
      else 0

private lemma coeff_jtpSeries_Icc {a b : ℕ} (hb : 0 < b) (hba : b < a) (n M : ℕ) (hM : n ≤ M) :
    PowerSeries.coeff n (jtpSeries a b) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m = (n : ℤ) then
          if m % 2 = 0 then (1 : ℚ) else -1
        else 0 := by
  simp only [jtpSeries, PowerSeries.coeff_mk]
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _ hnot
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    have hne : (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m ≠ (n : ℤ) := by
      intro heq
      have hge := jtp_exp_ge_abs hb hba m
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by omega)] at hge; omega
      · rw [abs_of_nonneg (by omega)] at hge; omega
    simp [hne]

private theorem jtp_agree (a b : ℕ) (hb : 0 < b) (hba : b < a) (N : ℕ) :
    Agree (N + 1)
      ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k))) *
        (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) *
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k - b))))
      (jtpSeries a b) := by
  let M : ℕ := 2 * N + 2
  let q : PowerSeries ℚ := PowerSeries.X ^ a
  let z : PowerSeries ℚ := -(PowerSeries.X ^ b)
  let evalInner : Polynomial ℚ →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom (PowerSeries.C (R := ℚ)) q
  let evalOuter : Polynomial (Polynomial ℚ) →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom evalInner z
  have hevalOuterC : ∀ c : Polynomial ℚ, evalOuter (Polynomial.C c) = evalInner c := fun c => by
    simp [evalOuter]
  have hevalOuterX : evalOuter Polynomial.X = z := by
    simp [evalOuter]
  have hevalInnerX : evalInner Polynomial.X = q := by
    simp [evalInner]
  have hsymm := congrArg evalOuter (qbinom_symm M)
  have hlhs :
      evalOuter (∏ k ∈ Finset.range M,
        ((1 + Polynomial.X * Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ k)) *
          (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ (k + 1))))) =
      ((-1 : PowerSeries ℚ) ^ M * PowerSeries.X ^ (b * M)) *
        ((∏ k ∈ Finset.range M, (1 - PowerSeries.X ^ (a * k + b))) *
          (∏ k ∈ Finset.range M, (1 - PowerSeries.X ^ (a * (k + 1) - b)))) := by
    simp only [map_prod, map_mul, map_add, map_one, map_pow, hevalOuterC, hevalOuterX, hevalInnerX]
    rw [Finset.prod_mul_distrib]
    have h1 : ∏ k ∈ Finset.range M, (1 + z * q ^ k) =
        ∏ k ∈ Finset.range M, (1 - PowerSeries.X ^ (a * k + b)) := by
      apply Finset.prod_congr rfl
      intro k _
      simp only [z, q, ← pow_mul, neg_mul, ← pow_add, add_comm b (a * k)]
      ring
    have h2 : ∏ k ∈ Finset.range M, (z + q ^ (k + 1)) =
        ((-1 : PowerSeries ℚ) ^ M * PowerSeries.X ^ (b * M)) *
          ∏ k ∈ Finset.range M, (1 - PowerSeries.X ^ (a * (k + 1) - b)) := by
      have hfactor : ∀ k ∈ Finset.range M,
          z + q ^ (k + 1) =
            ((-1 : PowerSeries ℚ) * PowerSeries.X ^ b) *
              (1 - PowerSeries.X ^ (a * (k + 1) - b)) := by
        intro k _
        simp only [z, q, ← pow_mul]
        have hle : b ≤ a * (k + 1) := by nlinarith
        have hadd : b + (a * (k + 1) - b) = a * (k + 1) := by omega
        calc
          -(PowerSeries.X : PowerSeries ℚ) ^ b + PowerSeries.X ^ (a * (k + 1))
            = -PowerSeries.X ^ b + PowerSeries.X ^ (b + (a * (k + 1) - b)) := by rw [hadd]
          _ = -PowerSeries.X ^ b + PowerSeries.X ^ b * PowerSeries.X ^ (a * (k + 1) - b) := by
              rw [pow_add]
          _ = (-1 * PowerSeries.X ^ b) * (1 - PowerSeries.X ^ (a * (k + 1) - b)) := by ring
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, mul_pow, ← pow_mul]
    rw [h1, h2]
    ring
  have hrhs :
      evalOuter (∑ j ∈ Finset.range (2 * M + 1),
        Polynomial.C ((Polynomial.X : Polynomial ℚ) ^
            ((((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat) *
          qbinom (Polynomial.X : Polynomial ℚ) (2 * M) j) * Polynomial.X ^ j) =
      ((-1 : PowerSeries ℚ) ^ M * PowerSeries.X ^ (b * M)) *
        ∑ j ∈ Finset.range (2 * M + 1),
          (if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
            PowerSeries.X ^
              ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) + (b : ℤ) * ((j : ℤ) - M)).toNat *
            qbinom q (2 * M) j := by
    simp only [map_sum, map_mul, map_pow, hevalOuterC, hevalOuterX, qbinom_map, hevalInnerX]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let m : ℤ := (j : ℤ) - M
    have hm_tri : 0 ≤ m * (m - 1) / 2 := tri_int_nonneg m
    have hm_exp : 0 ≤ (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m := by
      have := jtp_exp_ge_abs hb hba m
      have := abs_nonneg m
      linarith
    have hexp_eq :
        a * (m * (m - 1) / 2).toNat + b * j =
          b * M + ((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat := by
      have h1 : ((m * (m - 1) / 2).toNat : ℤ) = m * (m - 1) / 2 := Int.toNat_of_nonneg hm_tri
      have h2 : (((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat : ℤ) =
          (a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m := Int.toNat_of_nonneg hm_exp
      have hZ : (a : ℤ) * ((m * (m - 1) / 2).toNat : ℤ) + (b : ℤ) * (j : ℤ) =
          (b : ℤ) * (M : ℤ) + (((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat : ℤ) := by
        rw [h1, h2]; dsimp [m]; ring
      exact_mod_cast hZ
    have hsign : (-1 : PowerSeries ℚ) ^ j =
        (-1 : PowerSeries ℚ) ^ M * (if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) := by
      by_cases hjm : m % 2 = 0
      · simp only [hjm, ↓reduceIte, mul_one]
        rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
        · have hj0 : j % 2 = 0 := by omega
          rw [show j = 2 * (j / 2) by omega, show M = 2 * (M / 2) by omega,
            pow_mul, pow_mul]
          norm_num
        · have hj1 : j % 2 = 1 := by omega
          rw [show j = 2 * (j / 2) + 1 by omega, show M = 2 * (M / 2) + 1 by omega,
            pow_succ, pow_succ, pow_mul, pow_mul]
          norm_num
      · simp only [hjm, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
        · have hj1 : j % 2 = 1 := by omega
          rw [show j = 2 * (j / 2) + 1 by omega, show M = 2 * (M / 2) by omega,
            pow_succ, pow_mul, pow_mul]
          norm_num
        · have hj0 : j % 2 = 0 := by omega
          rw [show j = 2 * (j / 2) by omega, show M = 2 * (M / 2) + 1 by omega,
            pow_succ, pow_mul, pow_mul]
          norm_num
    have hzpow : z ^ j = (-1 : PowerSeries ℚ) ^ j * PowerSeries.X ^ (b * j) := by
      simp only [z]
      rw [show -(PowerSeries.X : PowerSeries ℚ) ^ b = (-1) * PowerSeries.X ^ b by ring,
        mul_pow, ← pow_mul]
    rw [hzpow, hsign]
    have hqpow : q ^ (m * (m - 1) / 2).toNat =
        PowerSeries.X ^ (a * (m * (m - 1) / 2).toNat) := by
      simp only [q, ← pow_mul]
    rw [hqpow]
    calc
      PowerSeries.X ^ (a * (m * (m - 1) / 2).toNat) * qbinom q (2 * M) j *
          ((-1) ^ M * (if m % 2 = 0 then 1 else -1) * PowerSeries.X ^ (b * j))
        = (-1) ^ M * (if m % 2 = 0 then 1 else -1) *
            (PowerSeries.X ^ (a * (m * (m - 1) / 2).toNat) * PowerSeries.X ^ (b * j)) *
            qbinom q (2 * M) j := by ring
      _ = (-1) ^ M * (if m % 2 = 0 then 1 else -1) *
            PowerSeries.X ^ (a * (m * (m - 1) / 2).toNat + b * j) *
            qbinom q (2 * M) j := by rw [← pow_add]
      _ = (-1) ^ M * (if m % 2 = 0 then 1 else -1) *
            (PowerSeries.X ^ (b * M) *
              PowerSeries.X ^ ((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat) *
            qbinom q (2 * M) j := by rw [hexp_eq, pow_add (PowerSeries.X : PowerSeries ℚ)]
      _ = (-1) ^ M * PowerSeries.X ^ (b * M) *
            ((if m % 2 = 0 then 1 else -1) *
              PowerSeries.X ^ ((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat *
              qbinom q (2 * M) j) := by ring
  rw [hlhs, hrhs] at hsymm
  have hcancel :
      (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) *
        (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b))) =
      ∑ j ∈ Finset.range (2 * M + 1),
        (if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
          PowerSeries.X ^
            ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) + (b : ℤ) * ((j : ℤ) - M)).toNat *
          qbinom q (2 * M) j := by
    have hsign_cancel :
        PowerSeries.X ^ (b * M) *
          ((∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) *
            (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b)))) =
        PowerSeries.X ^ (b * M) *
          ∑ j ∈ Finset.range (2 * M + 1),
            (if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
              PowerSeries.X ^
                ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
                  (b : ℤ) * ((j : ℤ) - M)).toNat *
              qbinom q (2 * M) j := by
      have h1 := congrArg (fun x => (-1 : PowerSeries ℚ) ^ M * x) hsymm
      have hsq : (-1 : PowerSeries ℚ) ^ M * (-1 : PowerSeries ℚ) ^ M = 1 := by
        rw [← mul_pow]; norm_num
      simpa [← mul_assoc, hsq] using h1
    ext n
    rw [← coeff_X_pow_mul (b * M) n, ← coeff_X_pow_mul (b * M) n, hsign_cancel]
  let QN : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k))
  have hQN_unit : PowerSeries.constantCoeff QN ≠ 0 := by
    rw [constantCoeff_prod_one_sub_X_pow]
    · exact one_ne_zero
    · intro i hi
      have := (Finset.mem_Icc.mp hi).1
      nlinarith
  have hqbinom_agree : ∀ j ∈ Finset.range (2 * M + 1),
      |(j : ℤ) - M| ≤ N → Agree (N + 1) (QN * qbinom q (2 * M) j) 1 := by
    intro j hj hjm
    have hj_le : j ≤ 2 * M := by have := Finset.mem_range.mp hj; omega
    have hj_ge : N ≤ j := by
      have := (abs_le.mp hjm).1
      omega
    have h2Mj_ge : N ≤ 2 * M - j := by
      have := (abs_le.mp hjm).2
      omega
    have hprod_eq := qbinom_prod_eq q (2 * M) j hj_le
    have hprod_agree : ∀ K : ℕ, N ≤ K →
        Agree (N + 1) (∏ i ∈ Finset.Icc 1 K, (1 - q ^ i)) QN := by
      intro K hNK
      have heq : (∏ i ∈ Finset.Icc 1 K, (1 - q ^ i)) =
          ∏ i ∈ Finset.Icc 1 K, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * i)) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [q, ← pow_mul]
      rw [heq]
      have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right hNK
      rw [← Finset.prod_sdiff hsub]
      have htail : Agree (N + 1)
          (∏ i ∈ Finset.Icc 1 K \ Finset.Icc 1 N,
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * i))) 1 := by
        have := Agree.finset_prod (M := N + 1)
          (s := Finset.Icc 1 K \ Finset.Icc 1 N)
          (f := fun i => 1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * i))
          (g := fun _ => 1)
          (fun i hi => by
            have hi1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1
            have hi2 := (Finset.mem_sdiff.mp hi).2
            rw [Finset.mem_Icc] at hi2
            have hi_gt : N + 1 ≤ i := by omega
            apply agree_one_sub_X_pow
            nlinarith)
        simpa using this
      simpa using htail.mul (Agree.refl QN)
    have h1 := hprod_agree j hj_ge
    have h2 := hprod_agree (2 * M - j) h2Mj_ge
    have h3 := hprod_agree (2 * M) (by omega)
    have hmul : Agree (N + 1) (QN * (QN * qbinom q (2 * M) j)) (QN * 1) := by
      have := ((h1.mul h2).mul (Agree.refl (qbinom q (2 * M) j))).symm.trans
        (by rw [hprod_eq]; exact h3)
      simpa [mul_assoc] using this
    exact Agree.cancel_left hQN_unit hmul
  have hlhs_agree :
      Agree (N + 1)
        (QN * ((∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) *
          (∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b)))))
        (QN * (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) *
          (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k - b)))) := by
    rw [mul_assoc QN]
    apply (Agree.refl QN).mul
    apply Agree.mul
    · rw [← Finset.prod_sdiff (Finset.range_mono (show N ≤ M by omega))]
      have htail : Agree (N + 1)
          (∏ k ∈ Finset.range M \ Finset.range N,
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))) 1 := by
        have := Agree.finset_prod (M := N + 1)
          (s := Finset.range M \ Finset.range N)
          (f := fun k => 1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k + b))
          (g := fun _ => 1)
          (fun k hk => by
            have hk2 : N ≤ k := by
              have : ¬ k < N := by simpa using (Finset.mem_sdiff.mp hk).2
              omega
            apply agree_one_sub_X_pow
            nlinarith)
        simpa using this
      simpa using htail.mul (Agree.refl _)
    · have hshift : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * k - b))) =
          ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b)) := by
        symm
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hshift, ← Finset.prod_sdiff (Finset.range_mono (show N ≤ M by omega))]
      have htail : Agree (N + 1)
          (∏ k ∈ Finset.range M \ Finset.range N,
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b))) 1 := by
        have := Agree.finset_prod (M := N + 1)
          (s := Finset.range M \ Finset.range N)
          (f := fun k => 1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (k + 1) - b))
          (g := fun _ => 1)
          (fun k hk => by
            have hk2 : N ≤ k := by
              have : ¬ k < N := by simpa using (Finset.mem_sdiff.mp hk).2
              omega
            have hle : b + (N + 1) ≤ a * (k + 1) := by nlinarith
            apply agree_one_sub_X_pow
            omega)
        simpa using this
      simpa using htail.mul (Agree.refl _)
  have hrhs_agree :
      Agree (N + 1)
        (QN * ∑ j ∈ Finset.range (2 * M + 1),
          (if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
            PowerSeries.X ^
              ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
                (b : ℤ) * ((j : ℤ) - M)).toNat *
            qbinom q (2 * M) j)
        (jtpSeries a b) := by
    rw [Finset.mul_sum]
    have hstep1 :
        Agree (N + 1)
          (∑ j ∈ Finset.range (2 * M + 1),
            QN * ((if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
              PowerSeries.X ^
                ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
                  (b : ℤ) * ((j : ℤ) - M)).toNat *
              qbinom q (2 * M) j))
          (∑ j ∈ Finset.range (2 * M + 1),
            (if ((j : ℤ) - M) % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
              PowerSeries.X ^
                ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
                  (b : ℤ) * ((j : ℤ) - M)).toNat) := by
      apply Agree.finset_sum
      intro j hj
      let m : ℤ := (j : ℤ) - M
      let E : ℕ := ((a : ℤ) * (m * (m - 1) / 2) + (b : ℤ) * m).toNat
      by_cases hjm : |m| ≤ N
      · have hqb := hqbinom_agree j hj hjm
        have hrearr :
            QN * ((if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
              PowerSeries.X ^ E * qbinom q (2 * M) j) =
            ((if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) * PowerSeries.X ^ E) *
              (QN * qbinom q (2 * M) j) := by ring
        have hres := (Agree.refl ((if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
          PowerSeries.X ^ E)).mul hqb
        rw [mul_one] at hres
        rwa [← hrearr] at hres
      · have hE : N + 1 ≤ E := by
          have hge := jtp_exp_ge_abs hb hba m
          omega
        have h1 : Agree (N + 1)
            (PowerSeries.X ^ E *
              (QN * (if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) * qbinom q (2 * M) j)) 0 :=
          agree_mul_X_pow_zero hE _
        have h2 : Agree (N + 1)
            (PowerSeries.X ^ E * (if m % 2 = 0 then (1 : PowerSeries ℚ) else -1)) 0 :=
          agree_mul_X_pow_zero hE _
        have h1' : Agree (N + 1)
            (QN * ((if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) *
              PowerSeries.X ^ E * qbinom q (2 * M) j)) 0 := by
          convert h1 using 1; ring
        have h2' : Agree (N + 1)
            ((if m % 2 = 0 then (1 : PowerSeries ℚ) else -1) * PowerSeries.X ^ E) 0 := by
          convert h2 using 1; ring
        exact h1'.trans h2'.symm
    apply hstep1.trans
    intro n hn
    rw [map_sum, coeff_jtpSeries_Icc hb hba n M (by omega)]
    refine Finset.sum_bij (fun j _ => (j : ℤ) - M) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨(m + M).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have hm_exp : 0 ≤ (a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
          (b : ℤ) * ((j : ℤ) - M) := by
        have := jtp_exp_ge_abs hb hba ((j : ℤ) - M)
        have := abs_nonneg ((j : ℤ) - M)
        linarith
      by_cases hm2 : ((j : ℤ) - M) % 2 = 0
      · simp only [hm2, ↓reduceIte, one_mul, PowerSeries.coeff_X_pow]
        by_cases heq : (a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
            (b : ℤ) * ((j : ℤ) - M) = (n : ℤ)
        · have heq' : n = ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
              (b : ℤ) * ((j : ℤ) - M)).toNat := by omega
          rw [if_pos heq', if_pos heq]
        · have heq' : n ≠ ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
              (b : ℤ) * ((j : ℤ) - M)).toNat := by omega
          rw [if_neg heq', if_neg heq]
      · simp only [hm2, ↓reduceIte, neg_mul, one_mul, map_neg, PowerSeries.coeff_X_pow]
        by_cases heq : (a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
            (b : ℤ) * ((j : ℤ) - M) = (n : ℤ)
        · have heq' : n = ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
              (b : ℤ) * ((j : ℤ) - M)).toNat := by omega
          rw [if_pos heq', if_pos heq]
        · have heq' : n ≠ ((a : ℤ) * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2) +
              (b : ℤ) * ((j : ℤ) - M)).toNat := by omega
          rw [if_neg heq', if_neg heq, neg_zero]
  exact hlhs_agree.symm.trans (by rw [hcancel]; exact hrhs_agree)

/-! ### Section 4: Euler Pentagonal Number Theorem and `B * P_all N ≡ W` -/

private lemma euler_pentagonal_agree (N : ℕ) : Agree (N + 1) (P_all N) (jtpSeries 3 1) := by
  have hjtp := jtp_agree 3 1 (by omega) (by omega) N
  refine Agree.trans ?_ hjtp
  have hprod :
      (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k))) *
        (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k + 1))) *
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k - 1))) =
      ∏ i ∈ (Finset.Icc 1 (3 * N)), (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
    have h1 : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k))) =
        ∏ i ∈ (Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 0),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨3 * k, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h2 : (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k + 1))) =
        ∏ i ∈ (Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 1),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨3 * k + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h3 : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (3 * k - 1))) =
        ∏ i ∈ (Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 2),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 3 + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨3 * k - 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    rw [h1, h2, h3]
    have hdisj12 : Disjoint
        ((Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 0))
        ((Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      omega
    rw [← Finset.prod_union hdisj12]
    have hdisj123 : Disjoint
        (((Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 0)) ∪
          ((Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 1)))
        ((Finset.Icc 1 (3 * N)).filter (fun i => i % 3 = 2)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter] at hi1 hi2
      omega
    rw [← Finset.prod_union hdisj123]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hprod]
  exact (agree_prod_subset_of_ge (M := N + 1) (Finset.Icc_subset_Icc_right (by omega))
    fun i hi hnot => by
      simp only [Finset.mem_Icc] at hi hnot
      omega).symm

private noncomputable def W : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    (∑ r ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      if 12 * r ^ 2 + 5 * r = (n : ℤ) then (1 : ℚ) else 0) -
    (∑ r ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      if 12 * r ^ 2 + 11 * r + 2 = (n : ℤ) then (1 : ℚ) else 0)

private lemma quad1_ge_abs (r : ℤ) : |r| ≤ 12 * r ^ 2 + 5 * r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; nlinarith
  · rw [abs_of_neg hr]; nlinarith

private lemma quad2_ge_abs (r : ℤ) : |r| - 1 ≤ 12 * r ^ 2 + 11 * r + 2 := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; nlinarith
  · rw [abs_of_neg hr]; nlinarith

private lemma coeff_W_Icc (n M : ℕ) (hM : n + 1 ≤ M) :
    PowerSeries.coeff n W =
      (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if 12 * r ^ 2 + 5 * r = (n : ℤ) then (1 : ℚ) else 0) -
      (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if 12 * r ^ 2 + 11 * r + 2 = (n : ℤ) then (1 : ℚ) else 0) := by
  simp only [W, PowerSeries.coeff_mk]
  congr 1
  · apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r _ hnot
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hne : 12 * r ^ 2 + 5 * r ≠ (n : ℤ) := by
        intro heq
        have := quad1_ge_abs r
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by omega)] at this; omega
        · rw [abs_of_nonneg (by omega)] at this; omega
      simp [hne]
  · apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r _ hnot
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hne : 12 * r ^ 2 + 11 * r + 2 ≠ (n : ℤ) := by
        intro heq
        have := quad2_ge_abs r
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by omega)] at this; omega
        · rw [abs_of_nonneg (by omega)] at this; omega
      simp [hne]

private lemma neg_coeff_odd_pentagonal (n : ℕ) :
    -PowerSeries.coeff (2 * n + 1) (jtpSeries 3 1) = PowerSeries.coeff n W := by
  let M : ℕ := n + 2
  rw [coeff_jtpSeries_Icc (by omega) (by omega) (2 * n + 1) (4 * M) (by omega),
    coeff_W_Icc n M (by omega)]
  rw [← Finset.sum_neg_distrib]
  have hsplit : ∀ m : ℤ,
      (3 : ℤ) * (m * (m - 1) / 2) + (1 : ℤ) * m = m * (3 * m - 1) / 2 := by
    intro m
    have hev1 : 2 ∣ m * (m - 1) := Int.even_mul_pred_self m |>.two_dvd
    have hev2 : 2 ∣ m * (3 * m - 1) := by
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (6 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
    have h1 := Int.mul_ediv_cancel' hev1
    have h2 := Int.mul_ediv_cancel' hev2
    linarith
  have hcast3 : ((3 : ℕ) : ℤ) = 3 := rfl
  have hcast1 : ((1 : ℕ) : ℤ) = 1 := rfl
  simp_rw [hcast3, hcast1, hsplit]
  let S := Finset.Icc (-((4 * M : ℕ) : ℤ)) ((4 * M : ℕ) : ℤ)
  have hzero_other : ∀ m ∈ S,
      m % 4 ≠ 1 → m % 4 ≠ 2 →
      -(if m * (3 * m - 1) / 2 = ((2 * n + 1 : ℕ) : ℤ) then
          if m % 2 = 0 then (1 : ℚ) else -1
        else 0) = 0 := by
    intro m _ h1 h2
    have hne : m * (3 * m - 1) / 2 ≠ ((2 * n + 1 : ℕ) : ℤ) := by
      have hmod : m % 4 = 0 ∨ m % 4 = 3 := by omega
      rcases hmod with h0 | h3
      · let r := m / 4
        have hm : m = 4 * r := by omega
        rw [hm]
        have : 4 * r * (3 * (4 * r) - 1) / 2 = 2 * (r * (12 * r - 1)) := by
          have : 4 * r * (3 * (4 * r) - 1) = 2 * (2 * (r * (12 * r - 1))) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by omega)]
        omega
      · let r := m / 4
        have hm : m = 4 * r + 3 := by omega
        rw [hm]
        have : (4 * r + 3) * (3 * (4 * r + 3) - 1) / 2 = 2 * ((4 * r + 3) * (3 * r + 2)) := by
          have : (4 * r + 3) * (3 * (4 * r + 3) - 1) =
              2 * (2 * ((4 * r + 3) * (3 * r + 2))) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by omega)]
        omega
    rw [if_neg hne, neg_zero]
  let S1 := S.filter (fun m => m % 4 = 1)
  let S2 := S.filter (fun m => m % 4 = 2)
  have hsum_eq : ∑ m ∈ S,
      -(if m * (3 * m - 1) / 2 = ((2 * n + 1 : ℕ) : ℤ) then
          if m % 2 = 0 then (1 : ℚ) else -1
        else 0) =
      (∑ m ∈ S1,
        -(if m * (3 * m - 1) / 2 = ((2 * n + 1 : ℕ) : ℤ) then
            if m % 2 = 0 then (1 : ℚ) else -1
          else 0)) +
      (∑ m ∈ S2,
        -(if m * (3 * m - 1) / 2 = ((2 * n + 1 : ℕ) : ℤ) then
            if m % 2 = 0 then (1 : ℚ) else -1
          else 0)) := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2
      omega
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at hm
      rcases hm with h | h <;> exact h.1
    · intro m hm hnot
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
      exact hzero_other m hm (hnot.1 hm) (hnot.2 hm)
  -- Drop r = M from both RHS sums (12*M^2 + 5*M > n and 12*M^2 + 11*M + 2 > n)
  have hM_ge : (n : ℤ) + 2 ≤ (M : ℤ) := by dsimp [M]; omega
  have hdrop1 : (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if 12 * r ^ 2 + 5 * r = (n : ℤ) then (1 : ℚ) else 0) =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
        if 12 * r ^ 2 + 5 * r = (n : ℤ) then (1 : ℚ) else 0 := by
    symm
    apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr hnot
      simp only [Finset.mem_Icc] at hr hnot
      have hrM : r = (M : ℤ) := by omega
      subst hrM
      have hne : 12 * (M : ℤ) ^ 2 + 5 * (M : ℤ) ≠ (n : ℤ) := by nlinarith
      rw [if_neg hne]
  have hdrop2 : (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if 12 * r ^ 2 + 11 * r + 2 = (n : ℤ) then (1 : ℚ) else 0) =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
        if 12 * r ^ 2 + 11 * r + 2 = (n : ℤ) then (1 : ℚ) else 0 := by
    symm
    apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr hnot
      simp only [Finset.mem_Icc] at hr hnot
      have hrM : r = (M : ℤ) := by omega
      subst hrM
      have hne : 12 * (M : ℤ) ^ 2 + 11 * (M : ℤ) + 2 ≠ (n : ℤ) := by nlinarith
      rw [if_neg hne]
  rw [hsum_eq, hdrop1, hdrop2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij (fun m _ => m / 4) ?_ ?_ ?_ ?_
    · intro m hm; simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [S1, Finset.mem_filter] at hm₁ hm₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      refine ⟨4 * r + 1, ?_, by omega⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc]; omega
    · intro m hm
      simp only [S1, Finset.mem_filter] at hm
      let r := m / 4
      have hmr : m = 4 * r + 1 := by omega
      have hodd : m % 2 ≠ 0 := by omega
      have hval : m * (3 * m - 1) / 2 = 2 * (12 * r ^ 2 + 5 * r) + 1 := by
        rw [hmr]
        have : (4 * r + 1) * (3 * (4 * r + 1) - 1) = 2 * (2 * (12 * r ^ 2 + 5 * r) + 1) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by omega)]
      simp only [hodd, ↓reduceIte, hval]
      have hiff : 2 * (12 * r ^ 2 + 5 * r) + 1 = ((2 * n + 1 : ℕ) : ℤ) ↔
          12 * r ^ 2 + 5 * r = (n : ℤ) := by push_cast; omega
      by_cases hcond : 12 * r ^ 2 + 5 * r = (n : ℤ)
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]; ring
      · rw [if_neg (mt hiff.mp hcond), if_neg hcond]; ring
  · refine Finset.sum_bij (fun m _ => m / 4) ?_ ?_ ?_ ?_
    · intro m hm; simp only [S2, S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [S2, Finset.mem_filter] at hm₁ hm₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      refine ⟨4 * r + 2, ?_, by omega⟩
      simp only [S2, S, Finset.mem_filter, Finset.mem_Icc]; omega
    · intro m hm
      simp only [S2, Finset.mem_filter] at hm
      let r := m / 4
      have hmr : m = 4 * r + 2 := by omega
      have heven : m % 2 = 0 := by omega
      have hval : m * (3 * m - 1) / 2 = 2 * (12 * r ^ 2 + 11 * r + 2) + 1 := by
        rw [hmr]
        have : (4 * r + 2) * (3 * (4 * r + 2) - 1) =
            2 * (2 * (12 * r ^ 2 + 11 * r + 2) + 1) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by omega)]
      simp only [heven, ↓reduceIte, hval]
      have hiff : 2 * (12 * r ^ 2 + 11 * r + 2) + 1 = ((2 * n + 1 : ℕ) : ℤ) ↔
          12 * r ^ 2 + 11 * r + 2 = (n : ℤ) := by push_cast; omega
      by_cases hcond : 12 * r ^ 2 + 11 * r + 2 = (n : ℤ)
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      · rw [if_neg (mt hiff.mp hcond), if_neg hcond]

private noncomputable def B : PowerSeries ℚ :=
  PowerSeries.mk fun n => -b (4 * n + 3)

private lemma B_mul_P_all_agree_W (N : ℕ) : Agree (N + 1) (B * P_all N) W := by
  intro n hn
  have hprod : P_odd (N + 1) * expand 2 (P_all (N + 1)) = P_all (2 * (N + 1)) := by
    rw [P_all, expand_prod (by omega)]
    have hexp : ∏ k ∈ Finset.Icc 1 (N + 1),
          expand 2 (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) =
        ∏ k ∈ Finset.Icc 1 (N + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * k)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [expand_sub, expand_one (by omega), expand_X_pow (by omega)]
    rw [hexp, P_odd, P_all]
    have h1 : (∏ k ∈ Finset.range (N + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * k + 1))) =
        ∏ i ∈ (Finset.Icc 1 (2 * (N + 1))).filter (fun i => i % 2 = 1),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨2 * k + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h2 : (∏ k ∈ Finset.Icc 1 (N + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * k))) =
        ∏ i ∈ (Finset.Icc 1 (2 * (N + 1))).filter (fun i => i % 2 = 0),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨2 * k, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    rw [h1, h2]
    have hdisj : Disjoint
        ((Finset.Icc 1 (2 * (N + 1))).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 (2 * (N + 1))).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.prod_union hdisj]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hP_agree : Agree (N + 1) (P_all N) (P_all (N + 1)) := by
    exact (agree_prod_subset_of_ge (M := N + 1) (Finset.Icc_subset_Icc_right (by omega))
      fun i hi hnot => by simp only [Finset.mem_Icc] at hi hnot; omega).symm
  have hcoeff_eq :
      PowerSeries.coeff n (B * P_all N) =
        -PowerSeries.coeff (2 * n + 1) (P_odd (N + 1) * expand 2 (P_all (N + 1))) := by
    rw [((Agree.refl B).mul hP_agree) n hn]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_neg_distrib]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun p => p.2 % 2 = 0)]
    · refine Finset.sum_bij (fun p _ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h
        ext <;> omega
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        refine ⟨(2 * q.1 + 1, 2 * q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · ext <;> omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have h1 : p.1 = 2 * (p.1 / 2) + 1 := by omega
        have h2 : p.2 = 2 * (p.2 / 2) := by omega
        have hlt : p.1 / 2 < N + 1 := by omega
        have hcoeff1 : PowerSeries.coeff p.1 (P_odd (N + 1)) = b (4 * (p.1 / 2) + 3) := by
          conv_lhs => rw [h1]
          exact (b_eq_coeff_P_odd (p.1 / 2) (N + 1) hlt).symm
        have hcoeff2 : PowerSeries.coeff p.2 (expand 2 (P_all (N + 1))) =
            PowerSeries.coeff (p.2 / 2) (P_all (N + 1)) := by
          conv_lhs => rw [h2]
          exact coeff_expand_mul (by omega) (p.2 / 2) (P_all (N + 1))
        rw [hcoeff1, hcoeff2]
        simp [B]
    · intro p _ hne
      by_contra hnot
      apply hne
      simp [expand, hnot]
  rw [hcoeff_eq, hprod]
  have heuler := euler_pentagonal_agree (2 * (N + 1)) (2 * n + 1) (by omega)
  rw [heuler, neg_coeff_odd_pentagonal]

/-! ### Section 5: Watson Quintuple Product Identity and `OMA.solution` -/

private lemma jtp_8_3_mul_16_14_D2_zero (n : ℕ) :
    let M : ℕ := 3 * n + 10
    let D := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)
    let D2 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 2)
    ∑ mk ∈ D2,
      (if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
        if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
      else 0) = 0 := by
  intro M D D2
  let D2' := D2.filter (fun mk => (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ))
  have hfilt :
      ∑ mk ∈ D2,
        (if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0) =
      ∑ mk ∈ D2', (if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1) := by
    exact (Finset.sum_filter _ _).symm
  rw [hfilt]
  let f : ℤ × ℤ → ℤ × ℤ := fun mk =>
    let r := (mk.1 + 2 * mk.2 - 2) / 3
    (2 * mk.2 - r, 2 * r + 1 - mk.2)
  have hinv : ∀ mk ∈ D2', f mk ∈ D2' ∧ f (f mk) = mk ∧
      ((f mk).1 + (f mk).2) % 2 ≠ (mk.1 + mk.2) % 2 := by
    intro mk hmk
    simp only [D2', D2, D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmk
    obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hmod⟩, heq⟩ := hmk
    let r : ℤ := (mk.1 + 2 * mk.2 - 2) / 3
    have hsr : mk.1 + 2 * mk.2 = 3 * r + 2 := by omega
    have hbound_m : |mk.1| ≤ (n : ℤ) := by
      have h1 : |mk.1| ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      have h2 : 0 ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h <;> nlinarith
      linarith
    have hbound_k : |mk.2| ≤ (n : ℤ) := by
      have h1 : 0 ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h <;> nlinarith
      have h2 : |mk.2| ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      linarith
    have hm_le : -(n : ℤ) ≤ mk.1 ∧ mk.1 ≤ (n : ℤ) := abs_le.mp hbound_m
    have hk_le : -(n : ℤ) ≤ mk.2 ∧ mk.2 ≤ (n : ℤ) := abs_le.mp hbound_k
    have hval_eq :
        (4 * (2 * mk.2 - r) ^ 2 - (2 * mk.2 - r)) +
          (8 * (2 * r + 1 - mk.2) ^ 2 + 6 * (2 * r + 1 - mk.2)) =
        (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) := by
      have hm_eq : mk.1 = 3 * r + 2 - 2 * mk.2 := by omega
      rw [hm_eq]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [D2', D2, D, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      change (4 * (2 * mk.2 - r) ^ 2 - (2 * mk.2 - r)) +
          (8 * (2 * r + 1 - mk.2) ^ 2 + 6 * (2 * r + 1 - mk.2)) = (n : ℤ)
      linarith
    · simp only [f]
      have hr' : ((2 * mk.2 - r) + 2 * (2 * r + 1 - mk.2) - 2) / 3 = r := by omega
      ext
      · change 2 * (2 * r + 1 - mk.2) -
            ((2 * mk.2 - r) + 2 * (2 * r + 1 - mk.2) - 2) / 3 = mk.1
        rw [hr']; omega
      · change 2 * (((2 * mk.2 - r) + 2 * (2 * r + 1 - mk.2) - 2) / 3) + 1 -
            (2 * r + 1 - mk.2) = mk.2
        rw [hr']; omega
    · simp only [f]
      omega
  have hneg : ∑ mk ∈ D2', (if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1) =
      -(∑ mk ∈ D2', (if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun mk _ => f mk) ?_ ?_ ?_ ?_
    · intro mk hmk; exact (hinv mk hmk).1
    · intro mk₁ h₁ mk₂ h₂ heq
      have := congrArg f heq
      rw [(hinv mk₁ h₁).2.1, (hinv mk₂ h₂).2.1] at this
      exact this
    · intro mk hmk
      exact ⟨f mk, (hinv mk hmk).1, (hinv mk hmk).2.1⟩
    · intro mk hmk
      have hpar := (hinv mk hmk).2.2
      split_ifs with h1 h2
      · omega
      · ring
      · ring
      · exfalso
        have h1' : (mk.1 + mk.2) % 2 = 1 := by omega
        have h2' : ((f mk).1 + (f mk).2) % 2 = 1 := by omega
        omega
  linarith

private lemma jtp_8_3_mul_16_14_D0 (n : ℕ) :
    let M : ℕ := 3 * n + 10
    let D := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)
    let D0 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 0)
    (∑ mk ∈ D0,
      if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
        if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
      else 0) =
    ∑ jr ∈ D,
      if (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) = (n : ℤ) then
        if jr.1 % 2 = 0 then (1 : ℚ) else -1
      else 0 := by
  intro M D D0
  let D0' := D0.filter (fun mk => (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ))
  let R0' := D.filter (fun jr => (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) = (n : ℤ))
  have hL : (∑ mk ∈ D0,
      if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
        if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
      else 0) = ∑ mk ∈ D0', (if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1) :=
    (Finset.sum_filter _ _).symm
  have hR : (∑ jr ∈ D,
      if (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) = (n : ℤ) then
        if jr.1 % 2 = 0 then (1 : ℚ) else -1
      else 0) = ∑ jr ∈ R0', (if jr.1 % 2 = 0 then (1 : ℚ) else -1) :=
    (Finset.sum_filter _ _).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun mk _ => (mk.2 - (mk.1 + 2 * mk.2) / 3, (mk.1 + 2 * mk.2) / 3))
    ?_ ?_ ?_ ?_
  · intro mk hmk
    simp only [D0', D0, R0', D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmk ⊢
    obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hmod⟩, heq⟩ := hmk
    let r : ℤ := (mk.1 + 2 * mk.2) / 3
    have hsr : mk.1 + 2 * mk.2 = 3 * r := by omega
    have hbound_m : |mk.1| ≤ (n : ℤ) := by
      have h1 : |mk.1| ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      have h2 : 0 ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h <;> nlinarith
      linarith
    have hbound_k : |mk.2| ≤ (n : ℤ) := by
      have h1 : 0 ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h <;> nlinarith
      have h2 : |mk.2| ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      linarith
    have hm_le := abs_le.mp hbound_m
    have hk_le := abs_le.mp hbound_k
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    have hm_eq : mk.1 = 3 * r - 2 * mk.2 := by omega
    have hident : (24 * (mk.2 - r) ^ 2 + 8 * (mk.2 - r)) + (12 * r ^ 2 + 5 * r) =
        (4 * (3 * r - 2 * mk.2) ^ 2 - (3 * r - 2 * mk.2)) + (8 * mk.2 ^ 2 + 6 * mk.2) := by
      ring
    rw [← hm_eq] at hident
    change (24 * (mk.2 - r) ^ 2 + 8 * (mk.2 - r)) + (12 * r ^ 2 + 5 * r) = (n : ℤ)
    linarith
  · intro mk₁ h₁ mk₂ h₂ heq
    simp only [D0', D0, Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro jr hjr
    simp only [R0', D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjr
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, heq⟩ := hjr
    have hbound_j : |jr.1| ≤ (n : ℤ) := by
      have h1 : |jr.1| ≤ 24 * jr.1 ^ 2 + 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      have h2 : 0 ≤ 12 * jr.2 ^ 2 + 5 * jr.2 := by
        rcases le_or_gt 0 jr.2 with h | h <;> nlinarith
      linarith
    have hbound_r : |jr.2| ≤ (n : ℤ) := by
      have h1 : 0 ≤ 24 * jr.1 ^ 2 + 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h <;> nlinarith
      have h2 : |jr.2| ≤ 12 * jr.2 ^ 2 + 5 * jr.2 := quad1_ge_abs jr.2
      linarith
    have hj_le := abs_le.mp hbound_j
    have hr_le := abs_le.mp hbound_r
    refine ⟨(jr.2 - 2 * jr.1, jr.1 + jr.2), ?_, ?_⟩
    · simp only [D0', D0, D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      have hident : (4 * (jr.2 - 2 * jr.1) ^ 2 - (jr.2 - 2 * jr.1)) +
          (8 * (jr.1 + jr.2) ^ 2 + 6 * (jr.1 + jr.2)) =
          (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) := by ring
      linarith
    · ext <;> omega
  · intro mk hmk
    simp only [D0', D0, Finset.mem_filter] at hmk
    have hpar : (mk.1 + mk.2) % 2 = 0 ↔ (mk.2 - (mk.1 + 2 * mk.2) / 3) % 2 = 0 := by omega
    by_cases h : (mk.1 + mk.2) % 2 = 0
    · rw [if_pos h, if_pos (hpar.mp h)]
    · rw [if_neg h, if_neg (mt hpar.mpr h)]

private lemma jtp_8_3_mul_16_14_D1 (n : ℕ) :
    let M : ℕ := 3 * n + 10
    let D := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)
    let D1 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 1)
    (∑ mk ∈ D1,
      if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
        if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
      else 0) =
    ∑ jr ∈ D,
      if (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) = (n : ℤ) then
        if jr.1 % 2 = 0 then (-1 : ℚ) else 1
      else 0 := by
  intro M D D1
  let D1' := D1.filter (fun mk => (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ))
  let R1' := D.filter (fun jr => (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) = (n : ℤ))
  have hL : (∑ mk ∈ D1,
      if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
        if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
      else 0) = ∑ mk ∈ D1', (if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1) :=
    (Finset.sum_filter _ _).symm
  have hR : (∑ jr ∈ D,
      if (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) = (n : ℤ) then
        if jr.1 % 2 = 0 then (-1 : ℚ) else 1
      else 0) = ∑ jr ∈ R1', (if jr.1 % 2 = 0 then (-1 : ℚ) else 1) :=
    (Finset.sum_filter _ _).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun mk _ => (mk.2 - (mk.1 + 2 * mk.2 - 1) / 3, (mk.1 + 2 * mk.2 - 1) / 3))
    ?_ ?_ ?_ ?_
  · intro mk hmk
    simp only [D1', D1, R1', D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmk ⊢
    obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hmod⟩, heq⟩ := hmk
    let r : ℤ := (mk.1 + 2 * mk.2 - 1) / 3
    have hsr : mk.1 + 2 * mk.2 = 3 * r + 1 := by omega
    have hbound_m : |mk.1| ≤ (n : ℤ) := by
      have h1 : |mk.1| ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      have h2 : 0 ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h <;> nlinarith
      linarith
    have hbound_k : |mk.2| ≤ (n : ℤ) := by
      have h1 : 0 ≤ 4 * mk.1 ^ 2 - mk.1 := by
        rcases le_or_gt 0 mk.1 with h | h <;> nlinarith
      have h2 : |mk.2| ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
        rcases le_or_gt 0 mk.2 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]; nlinarith
      linarith
    have hm_le := abs_le.mp hbound_m
    have hk_le := abs_le.mp hbound_k
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    have hm_eq : mk.1 = 3 * r + 1 - 2 * mk.2 := by omega
    have hident : (24 * (mk.2 - r) ^ 2 - 8 * (mk.2 - r)) + (12 * r ^ 2 + 13 * r + 3) =
        (4 * (3 * r + 1 - 2 * mk.2) ^ 2 - (3 * r + 1 - 2 * mk.2)) + (8 * mk.2 ^ 2 + 6 * mk.2) := by
      ring
    rw [← hm_eq] at hident
    change (24 * (mk.2 - r) ^ 2 - 8 * (mk.2 - r)) + (12 * r ^ 2 + 13 * r + 3) = (n : ℤ)
    linarith
  · intro mk₁ h₁ mk₂ h₂ heq
    simp only [D1', D1, Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro jr hjr
    simp only [R1', D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjr
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, heq⟩ := hjr
    have hbound_j : |jr.1| ≤ (n : ℤ) := by
      have h1 : |jr.1| ≤ 24 * jr.1 ^ 2 - 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h
        · rw [abs_of_nonneg h]
          rcases le_or_gt 1 jr.1 with h1' | h1'
          · nlinarith
          · have h0 : jr.1 = 0 := by omega
            rw [h0]; norm_num
        · rw [abs_of_neg h]; nlinarith
      have h2 : 0 ≤ 12 * jr.2 ^ 2 + 13 * jr.2 + 3 := by
        rcases le_or_gt 0 jr.2 with h | h
        · nlinarith
        · rcases le_or_gt (-2) jr.2 with h2' | h2'
          · have h12 : jr.2 = -1 ∨ jr.2 = -2 := by omega
            rcases h12 with h' | h' <;> rw [h'] <;> norm_num
          · nlinarith
      linarith
    have hbound_r : |jr.2| ≤ (n : ℤ) + 1 := by
      have h1 : 0 ≤ 24 * jr.1 ^ 2 - 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h
        · rcases le_or_gt 1 jr.1 with h1' | h1'
          · nlinarith
          · have h0 : jr.1 = 0 := by omega
            rw [h0]; norm_num
        · nlinarith
      have h2 : |jr.2| - 1 ≤ 12 * jr.2 ^ 2 + 13 * jr.2 + 3 := by
        rcases le_or_gt 0 jr.2 with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_neg h]
          rcases le_or_gt (-2) jr.2 with h2' | h2'
          · have h12 : jr.2 = -1 ∨ jr.2 = -2 := by omega
            rcases h12 with h' | h' <;> rw [h'] <;> norm_num
          · nlinarith
      linarith
    have hj_le := abs_le.mp hbound_j
    have hr_le := abs_le.mp hbound_r
    refine ⟨(jr.2 + 1 - 2 * jr.1, jr.1 + jr.2), ?_, ?_⟩
    · simp only [D1', D1, D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
      have hident : (4 * (jr.2 + 1 - 2 * jr.1) ^ 2 - (jr.2 + 1 - 2 * jr.1)) +
          (8 * (jr.1 + jr.2) ^ 2 + 6 * (jr.1 + jr.2)) =
          (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) := by ring
      linarith
    · ext <;> omega
  · intro mk hmk
    simp only [D1', D1, Finset.mem_filter] at hmk
    have hpar : (mk.1 + mk.2) % 2 = 0 ↔ (mk.2 - (mk.1 + 2 * mk.2 - 1) / 3) % 2 ≠ 0 := by omega
    by_cases h : (mk.1 + mk.2) % 2 = 0
    · rw [if_pos h, if_neg (hpar.mp h)]
    · rw [if_neg h, if_pos (by have := mt hpar.mpr h; omega)]

private lemma jtp_8_3_mul_jtp_16_14 :
    jtpSeries 8 3 * jtpSeries 16 14 = expand 16 (jtpSeries 3 1) * W := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let M : ℕ := 3 * n + 10
  have hlhs :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (jtpSeries 8 3) * PowerSeries.coeff p.2 (jtpSeries 16 14) =
      ∑ mk ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
        if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0 := by
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (jtpSeries 8 3) * PowerSeries.coeff p.2 (jtpSeries 16 14) =
        ∑ mk ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
          if 4 * mk.1 ^ 2 - mk.1 = (p.1 : ℤ) ∧ 8 * mk.2 ^ 2 + 6 * mk.2 = (p.2 : ℤ) then
            if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
          else 0 := by
      intro p hp
      have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_jtpSeries_Icc (by omega) (by omega) p.1 M (by omega),
        coeff_jtpSeries_Icc (by omega) (by omega) p.2 M (by omega),
        Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro mk _
      have he1 : ((8 : ℕ) : ℤ) * (mk.1 * (mk.1 - 1) / 2) + ((3 : ℕ) : ℤ) * mk.1 =
          4 * mk.1 ^ 2 - mk.1 := by
        have hev := Int.even_mul_pred_self mk.1 |>.two_dvd
        have := Int.mul_ediv_cancel' hev
        push_cast; linarith
      have he2 : ((16 : ℕ) : ℤ) * (mk.2 * (mk.2 - 1) / 2) + ((14 : ℕ) : ℤ) * mk.2 =
          8 * mk.2 ^ 2 + 6 * mk.2 := by
        have hev := Int.even_mul_pred_self mk.2 |>.two_dvd
        have := Int.mul_ediv_cancel' hev
        push_cast; linarith
      rw [he1, he2]
      by_cases h1' : 4 * mk.1 ^ 2 - mk.1 = (p.1 : ℤ)
      · by_cases h2' : 8 * mk.2 ^ 2 + 6 * mk.2 = (p.2 : ℤ)
        · simp only [h1', h2', and_self, ↓reduceIte]
          by_cases hm1 : mk.1 % 2 = 0 <;> by_cases hm2 : mk.2 % 2 = 0
          · have : (mk.1 + mk.2) % 2 = 0 := by omega
            simp [hm1, hm2, this]
          · have : (mk.1 + mk.2) % 2 ≠ 0 := by omega
            simp [hm1, hm2, this]
          · have : (mk.1 + mk.2) % 2 ≠ 0 := by omega
            simp [hm1, hm2, this]
          · have : (mk.1 + mk.2) % 2 = 0 := by omega
            simp [hm1, hm2, this]
        · simp [h1', h2']
      · simp [h1']
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro mk _
    have hnn1 : 0 ≤ 4 * mk.1 ^ 2 - mk.1 := by
      rcases le_or_gt 0 mk.1 with h | h <;> nlinarith
    have hnn2 : 0 ≤ 8 * mk.2 ^ 2 + 6 * mk.2 := by
      rcases le_or_gt 0 mk.2 with h | h <;> nlinarith
    by_cases hsum : (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ)
    · rw [if_pos hsum]
      let p0 : ℕ × ℕ := ((4 * mk.1 ^ 2 - mk.1).toNat, (8 * mk.2 ^ 2 + 6 * mk.2).toNat)
      rw [Finset.sum_eq_single p0]
      · have hp01 : (p0.1 : ℤ) = 4 * mk.1 ^ 2 - mk.1 := by dsimp [p0]; omega
        have hp02 : (p0.2 : ℤ) = 8 * mk.2 ^ 2 + 6 * mk.2 := by dsimp [p0]; omega
        simp [hp01, hp02]
      · intro p _ hne
        have hnot : ¬(4 * mk.1 ^ 2 - mk.1 = (p.1 : ℤ) ∧ 8 * mk.2 ^ 2 + 6 * mk.2 = (p.2 : ℤ)) := by
          intro h; apply hne; ext <;> dsimp [p0] <;> omega
        rw [if_neg hnot]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        dsimp [p0]; omega
    · rw [if_neg hsum]
      apply Finset.sum_eq_zero
      intro p hp
      have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hnot : ¬(4 * mk.1 ^ 2 - mk.1 = (p.1 : ℤ) ∧ 8 * mk.2 ^ 2 + 6 * mk.2 = (p.2 : ℤ)) := by
        intro h; omega
      rw [if_neg hnot]
  have hrhs :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (expand 16 (jtpSeries 3 1)) * PowerSeries.coeff p.2 W =
      (∑ jr ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
        if (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) = (n : ℤ) then
          if jr.1 % 2 = 0 then (1 : ℚ) else -1
        else 0) +
      (∑ jr ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
        if (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) = (n : ℤ) then
          if jr.1 % 2 = 0 then (-1 : ℚ) else 1
        else 0) := by
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (expand 16 (jtpSeries 3 1)) * PowerSeries.coeff p.2 W =
        (∑ jr ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
          if 24 * jr.1 ^ 2 + 8 * jr.1 = (p.1 : ℤ) ∧ 12 * jr.2 ^ 2 + 5 * jr.2 = (p.2 : ℤ) then
            if jr.1 % 2 = 0 then (1 : ℚ) else -1
          else 0) +
        (∑ jr ∈ (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M),
          if 24 * jr.1 ^ 2 - 8 * jr.1 = (p.1 : ℤ) ∧ 12 * jr.2 ^ 2 + 13 * jr.2 + 3 = (p.2 : ℤ) then
            if jr.1 % 2 = 0 then (-1 : ℚ) else 1
          else 0) := by
      intro p hp
      have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hW := coeff_W_Icc p.2 M (by omega)
      have hE1 : PowerSeries.coeff p.1 (expand 16 (jtpSeries 3 1)) =
          ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
            if 24 * j ^ 2 + 8 * j = (p.1 : ℤ) then
              if j % 2 = 0 then (1 : ℚ) else -1
            else 0 := by
        simp only [expand, PowerSeries.coeff_mk]
        by_cases hmod : p.1 % 16 = 0
        · simp only [hmod, ↓reduceIte]
          rw [coeff_jtpSeries_Icc (by omega) (by omega) (p.1 / 16) M (by omega)]
          refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro m₁ _ m₂ _ h; omega
          · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩
          · intro m _
            have hev := Int.even_mul_pred_self m |>.two_dvd
            have h2 := Int.mul_ediv_cancel' hev
            have hdiv := Nat.div_add_mod p.1 16
            have hiff : ((3 : ℕ) : ℤ) * (m * (m - 1) / 2) + ((1 : ℕ) : ℤ) * m =
                  ((p.1 / 16 : ℕ) : ℤ) ↔
                24 * (-m) ^ 2 + 8 * (-m) = (p.1 : ℤ) := by
              push_cast
              constructor <;> intro h <;> linarith
            have hpar : m % 2 = 0 ↔ (-m) % 2 = 0 := by omega
            by_cases hcond : ((3 : ℕ) : ℤ) * (m * (m - 1) / 2) + ((1 : ℕ) : ℤ) * m =
                ((p.1 / 16 : ℕ) : ℤ)
            · rw [if_pos hcond, if_pos (hiff.mp hcond)]
              by_cases hm2 : m % 2 = 0
              · rw [if_pos hm2, if_pos (hpar.mp hm2)]
              · rw [if_neg hm2, if_neg (mt hpar.mpr hm2)]
            · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]
        · simp only [hmod, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hne : 24 * j ^ 2 + 8 * j ≠ (p.1 : ℤ) := by
            intro h
            have hdiv16 : (16 : ℤ) ∣ (p.1 : ℤ) := by
              rw [← h]
              rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨6 * k ^ 2 + k, by ring⟩
              · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
            omega
          rw [if_neg hne]
      have hE2 : PowerSeries.coeff p.1 (expand 16 (jtpSeries 3 1)) =
          ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
            if 24 * j ^ 2 - 8 * j = (p.1 : ℤ) then
              if j % 2 = 0 then (1 : ℚ) else -1
            else 0 := by
        rw [hE1]
        refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩
        · intro j _
          have heq : 24 * j ^ 2 + 8 * j = 24 * (-j) ^ 2 - 8 * (-j) := by ring
          have hpar : j % 2 = 0 ↔ (-j) % 2 = 0 := by omega
          rw [heq]
          by_cases hc : 24 * (-j) ^ 2 - 8 * (-j) = (p.1 : ℤ)
          · rw [if_pos hc, if_pos hc]
            by_cases hj2 : j % 2 = 0
            · rw [if_pos hj2, if_pos (hpar.mp hj2)]
            · rw [if_neg hj2, if_neg (mt hpar.mpr hj2)]
          · rw [if_neg hc, if_neg hc]
      have hW2 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
            if 12 * r ^ 2 + 11 * r + 2 = (p.2 : ℤ) then (1 : ℚ) else 0) =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
            if 12 * r ^ 2 + 13 * r + 3 = (p.2 : ℤ) then (1 : ℚ) else 0 := by
        have hM_ge : (p.2 : ℤ) + 10 ≤ (M : ℤ) := by dsimp [M]; omega
        have hsub1 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
              if 12 * r ^ 2 + 11 * r + 2 = (p.2 : ℤ) then (1 : ℚ) else 0) =
            ∑ r ∈ Finset.Icc (-(M : ℤ)) (M - 1),
              if 12 * r ^ 2 + 11 * r + 2 = (p.2 : ℤ) then (1 : ℚ) else 0 := by
          symm
          apply Finset.sum_subset
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r hr hnot
            simp only [Finset.mem_Icc] at hr hnot
            have hrM : r = (M : ℤ) := by omega
            subst hrM
            have hne : 12 * (M : ℤ) ^ 2 + 11 * (M : ℤ) + 2 ≠ (p.2 : ℤ) := by nlinarith
            rw [if_neg hne]
        have hsub2 : (∑ r ∈ Finset.Icc (-(M : ℤ)) M,
              if 12 * r ^ 2 + 13 * r + 3 = (p.2 : ℤ) then (1 : ℚ) else 0) =
            ∑ r ∈ Finset.Icc (-(M : ℤ)) (M - 1),
              if 12 * r ^ 2 + 13 * r + 3 = (p.2 : ℤ) then (1 : ℚ) else 0 := by
          symm
          apply Finset.sum_subset
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r hr hnot
            simp only [Finset.mem_Icc] at hr hnot
            have hrM : r = (M : ℤ) := by omega
            subst hrM
            have hne : 12 * (M : ℤ) ^ 2 + 13 * (M : ℤ) + 3 ≠ (p.2 : ℤ) := by nlinarith
            rw [if_neg hne]
        rw [hsub1, hsub2]
        refine Finset.sum_bij (fun r _ => -r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro r hr; exact ⟨-r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega, by omega⟩
        · intro r _
          have : 12 * (-r - 1) ^ 2 + 13 * (-r - 1) + 3 = 12 * r ^ 2 + 11 * r + 2 := by ring
          rw [this]
      rw [hW, mul_sub, sub_eq_add_neg, hW2]
      congr 1
      · rw [hE1, Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro jr _
        by_cases hc1 : 24 * jr.1 ^ 2 + 8 * jr.1 = (p.1 : ℤ)
        · by_cases hc2 : 12 * jr.2 ^ 2 + 5 * jr.2 = (p.2 : ℤ)
          · simp [hc1, hc2]
          · simp [hc1, hc2]
        · simp [hc1]
      · rw [hE2, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro jr _
        by_cases hc1 : 24 * jr.1 ^ 2 - 8 * jr.1 = (p.1 : ℤ)
        · by_cases hc2 : 12 * jr.2 ^ 2 + 13 * jr.2 + 3 = (p.2 : ℤ)
          · by_cases hpar : jr.1 % 2 = 0 <;> simp [hc1, hc2, hpar]
          · simp [hc1, hc2]
        · simp [hc1]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro jr _
      have hnn1 : 0 ≤ 24 * jr.1 ^ 2 + 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h <;> nlinarith
      have hnn2 : 0 ≤ 12 * jr.2 ^ 2 + 5 * jr.2 := by
        rcases le_or_gt 0 jr.2 with h | h <;> nlinarith
      by_cases hsum : (24 * jr.1 ^ 2 + 8 * jr.1) + (12 * jr.2 ^ 2 + 5 * jr.2) = (n : ℤ)
      · rw [if_pos hsum]
        let p0 : ℕ × ℕ := ((24 * jr.1 ^ 2 + 8 * jr.1).toNat, (12 * jr.2 ^ 2 + 5 * jr.2).toNat)
        rw [Finset.sum_eq_single p0]
        · have hp01 : (p0.1 : ℤ) = 24 * jr.1 ^ 2 + 8 * jr.1 := by dsimp [p0]; omega
          have hp02 : (p0.2 : ℤ) = 12 * jr.2 ^ 2 + 5 * jr.2 := by dsimp [p0]; omega
          simp [hp01, hp02]
        · intro p _ hne
          have hnot : ¬(24 * jr.1 ^ 2 + 8 * jr.1 = (p.1 : ℤ) ∧
              12 * jr.2 ^ 2 + 5 * jr.2 = (p.2 : ℤ)) := by
            intro h; apply hne; ext <;> dsimp [p0] <;> omega
          rw [if_neg hnot]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          dsimp [p0]; omega
      · rw [if_neg hsum]
        apply Finset.sum_eq_zero
        intro p hp
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hnot : ¬(24 * jr.1 ^ 2 + 8 * jr.1 = (p.1 : ℤ) ∧
            12 * jr.2 ^ 2 + 5 * jr.2 = (p.2 : ℤ)) := by
          intro h; omega
        rw [if_neg hnot]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro jr _
      have hnn1 : 0 ≤ 24 * jr.1 ^ 2 - 8 * jr.1 := by
        rcases le_or_gt 0 jr.1 with h | h
        · rcases le_or_gt 1 jr.1 with h1' | h1'
          · nlinarith
          · have h0 : jr.1 = 0 := by omega
            rw [h0]; norm_num
        · nlinarith
      have hnn2 : 0 ≤ 12 * jr.2 ^ 2 + 13 * jr.2 + 3 := by
        rcases le_or_gt 0 jr.2 with h | h
        · nlinarith
        · have : jr.2 ≤ -1 := by omega
          nlinarith
      by_cases hsum : (24 * jr.1 ^ 2 - 8 * jr.1) + (12 * jr.2 ^ 2 + 13 * jr.2 + 3) = (n : ℤ)
      · rw [if_pos hsum]
        let p0 : ℕ × ℕ :=
          ((24 * jr.1 ^ 2 - 8 * jr.1).toNat, (12 * jr.2 ^ 2 + 13 * jr.2 + 3).toNat)
        rw [Finset.sum_eq_single p0]
        · have hp01 : (p0.1 : ℤ) = 24 * jr.1 ^ 2 - 8 * jr.1 := by dsimp [p0]; omega
          have hp02 : (p0.2 : ℤ) = 12 * jr.2 ^ 2 + 13 * jr.2 + 3 := by dsimp [p0]; omega
          simp [hp01, hp02]
        · intro p _ hne
          have hnot : ¬(24 * jr.1 ^ 2 - 8 * jr.1 = (p.1 : ℤ) ∧
              12 * jr.2 ^ 2 + 13 * jr.2 + 3 = (p.2 : ℤ)) := by
            intro h; apply hne; ext <;> dsimp [p0] <;> omega
          rw [if_neg hnot]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          dsimp [p0]; omega
      · rw [if_neg hsum]
        apply Finset.sum_eq_zero
        intro p hp
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hnot : ¬(24 * jr.1 ^ 2 - 8 * jr.1 = (p.1 : ℤ) ∧
            12 * jr.2 ^ 2 + 13 * jr.2 + 3 = (p.2 : ℤ)) := by
          intro h; omega
        rw [if_neg hnot]
  rw [hlhs, hrhs]
  let D := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)
  let D0 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 0)
  let D1 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 1)
  let D2 := D.filter (fun mk => (mk.1 + 2 * mk.2) % 3 = 2)
  have hD_split :
      ∑ mk ∈ D,
        (if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0) =
      (∑ mk ∈ D0,
        if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0) +
      (∑ mk ∈ D1,
        if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0) +
      (∑ mk ∈ D2,
        if (4 * mk.1 ^ 2 - mk.1) + (8 * mk.2 ^ 2 + 6 * mk.2) = (n : ℤ) then
          if (mk.1 + mk.2) % 2 = 0 then (1 : ℚ) else -1
        else 0) := by
    have hd01 : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [D0, D1, Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint (D0 ∪ D1) D2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd012]
    congr 1
    ext x
    simp only [D0, D1, D2, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ D
    · simp only [hx, true_and, true_iff]; omega
    · simp [hx]
  rw [hD_split, jtp_8_3_mul_16_14_D2_zero n, add_zero, jtp_8_3_mul_16_14_D0 n, jtp_8_3_mul_16_14_D1 n]

private lemma watson_quintuple_agree (N : ℕ) :
    Agree (N + 1)
      (∏ i ∈ (Finset.Icc 1 N).filter
          (fun i => i % 16 ∉ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ i))
      W := by
  let S_miss : Finset ℕ := (Finset.Icc 1 N).filter
    (fun i => i % 16 ∉ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ))
  let Q16 : PowerSeries ℚ := expand 16 (P_all N)
  have hQ16_eq : Q16 = ∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k)) := by
    dsimp only [Q16, P_all]
    rw [expand_prod (by omega)]
    apply Finset.prod_congr rfl
    intro k _
    rw [expand_sub, expand_one (by omega), expand_X_pow (by omega)]
  have hQ16_unit : PowerSeries.constantCoeff Q16 ≠ 0 := by
    rw [hQ16_eq, constantCoeff_prod_one_sub_X_pow]
    · exact one_ne_zero
    · intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
  have hQ16_agree : Agree (N + 1) Q16 (expand 16 (jtpSeries 3 1)) :=
    (expand_agree (d := 16) (euler_pentagonal_agree N)).mono (by omega)
  have hj1 := jtp_agree 8 3 (by omega) (by omega) N
  have hj2 := jtp_agree 16 14 (by omega) (by omega) N
  have hj1_prod :
      Agree (N + 1)
        ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k))) *
          (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k + 3))) *
          (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k - 3))))
        (∏ i ∈ (Finset.Icc 1 N).filter (fun i => i % 8 ∈ ({0, 3, 5} : Finset ℕ)),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) := by
    have h1 : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k))) =
        ∏ i ∈ (Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 0),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 8) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨8 * k, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h2 : (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k + 3))) =
        ∏ i ∈ (Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 3),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 8) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨8 * k + 3, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h3 : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (8 * k - 3))) =
        ∏ i ∈ (Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 5),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 8 + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨8 * k - 3, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    rw [h1, h2, h3]
    have hd1 : Disjoint
        ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 0))
        ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 3)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint
        (((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 0)) ∪
          ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 3)))
        ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 5)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [← Finset.prod_union hd1, ← Finset.prod_union hd2]
    have hunion :
        ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 0)) ∪
          ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 3)) ∪
          ((Finset.Icc 1 (8 * N)).filter (fun i => i % 8 = 5)) =
        (Finset.Icc 1 (8 * N)).filter (fun i => i % 8 ∈ ({0, 3, 5} : Finset ℕ)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [hunion]
    exact agree_prod_subset_of_ge (M := N + 1)
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
      fun i hi hnot => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hi hnot
        by_contra hlt
        exact hnot ⟨⟨hi.1.1, by omega⟩, hi.2⟩
  have hj2_prod :
      Agree (N + 1)
        ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k))) *
          (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k + 14))) *
          (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k - 14))))
        (Q16 * ∏ i ∈ (Finset.Icc 1 N).filter (fun i => i % 16 ∈ ({2, 14} : Finset ℕ)),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) := by
    rw [← hQ16_eq, mul_assoc]
    apply (Agree.refl Q16).mul
    have h2 : (∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k + 14))) =
        ∏ i ∈ (Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 14),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 16) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨16 * k + 14, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    have h3 : (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (16 * k - 14))) =
        ∏ i ∈ (Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 2),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
      symm
      refine Finset.prod_bij (fun i _ => i / 16 + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ h₁ i₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨16 * k - 14, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; congr 2; omega
    rw [h2, h3]
    have hd : Disjoint
        ((Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 14))
        ((Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 2)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.prod_union hd]
    have hunion :
        ((Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 14)) ∪
          ((Finset.Icc 1 (16 * N)).filter (fun i => i % 16 = 2)) =
        (Finset.Icc 1 (16 * N)).filter (fun i => i % 16 ∈ ({2, 14} : Finset ℕ)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [hunion]
    exact agree_prod_subset_of_ge (M := N + 1)
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)))
      fun i hi hnot => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hi hnot
        by_contra hlt
        exact hnot ⟨⟨hi.1.1, by omega⟩, hi.2⟩
  have hcombine :
      (∏ i ∈ (Finset.Icc 1 N).filter (fun i => i % 8 ∈ ({0, 3, 5} : Finset ℕ)),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) *
      (∏ i ∈ (Finset.Icc 1 N).filter (fun i => i % 16 ∈ ({2, 14} : Finset ℕ)),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) =
      ∏ i ∈ S_miss, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i) := by
    have hd : Disjoint
        ((Finset.Icc 1 N).filter (fun i => i % 8 ∈ ({0, 3, 5} : Finset ℕ)))
        ((Finset.Icc 1 N).filter (fun i => i % 16 ∈ ({2, 14} : Finset ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    rw [← Finset.prod_union hd]
    congr 1
    ext i
    simp only [S_miss, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    by_cases hI : i ∈ Finset.Icc 1 N
    · simp only [hI, true_and]
      have hmod8 : i % 8 = (i % 16) % 8 := by omega
      have hlt16 : i % 16 < 16 := Nat.mod_lt i (by omega)
      omega
    · simp [hI]
  have hQ16_mul : Agree (N + 1) (Q16 * ∏ i ∈ S_miss, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i))
      (Q16 * W) := by
    have h1 : Agree (N + 1)
        (Q16 * ∏ i ∈ S_miss, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i))
        (jtpSeries 8 3 * jtpSeries 16 14) := by
      have hm := (hj1_prod.symm.trans hj1).mul (hj2_prod.symm.trans hj2)
      convert hm using 1
      rw [← hcombine]
      ring
    have h2 : Agree (N + 1) (jtpSeries 8 3 * jtpSeries 16 14) (Q16 * W) := by
      rw [jtp_8_3_mul_jtp_16_14]
      exact hQ16_agree.symm.mul (Agree.refl W)
    exact h1.trans h2
  exact Agree.cancel_left hQ16_unit hQ16_mul

theorem main_proof : ∀ n : ℕ, (a n : ℚ) = -b (4 * n + 3) := by
  intro n
  let A : PowerSeries ℚ := PowerSeries.mk fun k => (a k : ℚ)
  let S_A : Finset ℕ := (Finset.Icc 1 n).filter
    (fun i => i % 16 ∈ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ))
  let S_miss : Finset ℕ := (Finset.Icc 1 n).filter
    (fun i => i % 16 ∉ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ))
  have hA : Agree (n + 1) (A * ∏ i ∈ S_A, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) 1 :=
    restricted_gen_agree (fun i => i % 16 ∈ ({1, 4, 6, 7, 9, 10, 12, 15} : Finset ℕ)) n
  have hW : Agree (n + 1) (∏ i ∈ S_miss, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) W :=
    watson_quintuple_agree n
  have hpart : (∏ i ∈ S_A, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) *
      (∏ i ∈ S_miss, (1 - (PowerSeries.X : PowerSeries ℚ) ^ i)) = P_all n := by
    have hd : Disjoint S_A S_miss := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_A, S_miss, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [← Finset.prod_union hd, P_all]
    congr 1
    ext i
    simp only [S_A, S_miss, Finset.mem_union, Finset.mem_filter]
    tauto
  have hAP : Agree (n + 1) (A * P_all n) W := by
    have h1 := hA.mul hW
    simpa [mul_assoc, hpart] using h1
  have hBP : Agree (n + 1) (B * P_all n) W := B_mul_P_all_agree_W n
  have hP_unit : PowerSeries.constantCoeff (P_all n) ≠ 0 := by
    rw [P_all, constantCoeff_prod_one_sub_X_pow]
    · exact one_ne_zero
    · intro i hi; exact (Finset.mem_Icc.mp hi).1
  have hAB : Agree (n + 1) A B := Agree.cancel_right hP_unit (hAP.trans hBP.symm)
  have hcoeff := hAB n (Nat.lt_succ_self n)
  simpa [A, B] using hcoeff

end OMA.S_oeis_a069911.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a069911.main :=
  OMA.S_oeis_a069911.Proof.main_proof
