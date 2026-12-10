import OMAReductions.R_Grimm_grimm_conjecture_R1
import Mathlib

/-!
# A fractional Hall bound for Grimm's conjecture

Divide one unit equally among the occurrences of each prime. The sum of the
shortfalls below one bounds the number of unmatched terms after rounding down.
Prime multiplicities in a positive interval are differences of integer quotients.

In a minimal obstruction each prime recurs. If all occur twice, counting
incidences forces at least two terms with a single distinct prime divisor.
Otherwise a prime is shared by at least three selected positions. Both tests
can be confined to runs failing the explicit fractional certificate.
-/
namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R2
open Finset

theorem demand_bound {α : Type*} [Fintype α] (F : α → Finset ℕ) (T : Finset α) :
    (T.card : ℚ) ≤ (T.biUnion F).card + (∑ i, max 0 (1 - (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))) := by
  classical
  let P := T.biUnion F
  have mass : ∑ i ∈ T, (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹) ≤ (P.card : ℚ) := by
    calc
      _ = ∑ i ∈ T, ∑ p ∈ P, if p ∈ F i then (((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹) else 0 := by
        apply sum_congr rfl
        intro i hi
        have eq : P.filter (fun p => p ∈ F i) = F i := by
          ext p
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun hp => mem_biUnion.mpr ⟨i,hi,hp⟩
        rw [← sum_filter, eq]
      _ = ∑ p ∈ P, ((T.filter fun i => p ∈ F i).card : ℚ) / ((univ.filter fun j => p ∈ F j).card : ℚ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ _p ∈ P, (1 : ℚ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨i,hi,hip⟩ := mem_biUnion.mp hp
        have pos : 0 < (univ.filter fun j => p ∈ F j).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hip⟩⟩
        apply (div_le_one (by exact_mod_cast pos : (0:ℚ) < (univ.filter fun j => p ∈ F j).card)).2
        exact_mod_cast card_le_card (filter_subset_filter (p := fun i => p ∈ F i) (subset_univ T))
      _ = _ := by simp
  have need : (T.card : ℚ) ≤ ∑ i ∈ T, ((∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹) + max 0 (1-(∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))) := by
    calc
      _ = ∑ _i ∈ T, (1:ℚ) := by simp
      _ ≤ _ := sum_le_sum fun i hi => by linarith [le_max_right (0:ℚ) (1-(∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))]
  rw [sum_add_distrib] at need
  have inc : ∑ i ∈ T, max 0 (1-(∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹)) ≤ (∑ i, max 0 (1 - (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => le_max_left _ _)
  exact need.trans (add_le_add mass inc)

theorem representatives {α : Type*} [Fintype α] (F : α → Finset ℕ) (h : (∑ i, max 0 (1 - (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))) < 1) :
    ∃ f : α ↪ ℕ, ∀ i, f i ∈ F i := by
  classical
  have hall (T : Finset α) : T.card ≤ (T.biUnion F).card := by
    have bd := demand_bound F T
    by_contra! bad
    have lb : ((T.biUnion F).card : ℚ) + 1 ≤ T.card := by exact_mod_cast bad
    linarith
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  exact ⟨⟨f,inj⟩,mem⟩

/-- With d spare labels the loss bound guarantees at most d unmatched positions. -/
theorem partial_representatives {α : Type*} [Fintype α] (F : α → Finset ℕ) (d : ℕ)
    (h : (∑ i, max 0 (1 - (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹))) < d+1) : ∃ T : Finset α, Fintype.card α ≤ T.card + d ∧
      ∃ f : (i : T) → ℕ, Function.Injective f ∧ ∀ i : T, f i ∈ F i.val := by
  classical
  let A (i : α) := (F i).disjSum (univ : Finset (Fin d))
  have hall (T : Finset α) : T.card ≤ (T.biUnion A).card := by
    obtain h0 | ⟨i,hi⟩ := T.eq_empty_or_nonempty
    · simp [h0]
    have eq : T.biUnion A = (T.biUnion F).disjSum (univ : Finset (Fin d)) := by
      ext p
      cases p with
      | inl p => simp [A]
      | inr p => simp only [mem_biUnion, A, inr_mem_disjSum, mem_univ, and_true, iff_true]; exact ⟨i,hi⟩
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
    have hd := demand_bound F T
    by_contra! bad
    have hb : ((T.biUnion F).card : ℚ)+d+1 ≤ T.card := by exact_mod_cast bad
    linarith
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  let Z := univ.image f
  have size : Z.card = Fintype.card α := by simp [Z,card_image_of_injective _ inj]
  have spare : Z.toRight.card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin d)
  have count := Z.card_toLeft_add_card_toRight
  let T := univ.filter fun i => (f i).isLeft
  have label (i : T) : ∃ p : ℕ, f i = Sum.inl p := by
    have hi : (f i).isLeft := (mem_filter.mp i.property).2
    cases eq : f i with
    | inl p => exact ⟨p,rfl⟩
    | inr p => simp [eq] at hi
  choose g hg using label
  have sur : ∀ p ∈ Z.toLeft, p ∈ univ.image g := by
    intro p hp
    have hmem : Sum.inl p ∈ Z := mem_toLeft.mp hp
    obtain ⟨i,_,eq⟩ := mem_image.mp hmem
    let a : T := ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [eq]⟩⟩
    exact mem_image.mpr ⟨a,mem_univ _,Sum.inl.inj ((hg a).symm.trans eq)⟩
  have bound : Z.toLeft.card ≤ T.card :=
    (card_le_card sur).trans (card_image_le.trans_eq (by simp))
  refine ⟨T,by omega,g,?_,?_⟩
  · intro i j he
    exact Subtype.ext (inj ((hg i).trans ((congrArg Sum.inl he).trans (hg j).symm)))
  · intro i
    have hm := mem i.val
    rw [hg i] at hm
    exact inl_mem_disjSum.mp hm

/-- Exact count on a positive interval [m+1,m+k]. -/
theorem interval_mult (m k p : ℕ) (hp : p.Prime) :
    (univ.filter fun i : Fin k => p ∈ (m+1+i.val).primeFactors).card = (m+k)/p - m/p := by
  let b (a : ℕ) : ℕ := if p ∣ a+1 then 1 else 0
  have pref (t : ℕ) : ∑ a ∈ range t, b a = t/p := by
    simpa [b, ← sum_filter] using Nat.card_multiples t p
  have cnt : (univ.filter fun i : Fin k => p ∈ (m+1+i.val).primeFactors).card =
      ∑ i : Fin k, b (m+i.val) := by
    simp [b, Nat.mem_primeFactors, hp, Nat.add_right_comm]
  rw [cnt, Fin.sum_univ_eq_sum_range (fun z => b (m+z))]
  have whole := pref (m+k)
  rw [sum_range_add, pref] at whole
  omega

theorem interval_certificate (m k : ℕ)
    (h : (∑ i : Fin k, max 0 (1 - ∑ p ∈ (m+1+i.val).primeFactors,
      (((m+k)/p - m/p : ℕ) : ℚ)⁻¹)) < 1) :
    ∃ ps : Fin k ↪ ℕ, ∀ i, (ps i).Prime ∧ ps i ∣ m+1+i.val := by
  let F (i : Fin k) := (m+1+i.val).primeFactors
  have eq (i : Fin k) : (∑ p ∈ F i, ((univ.filter fun j => p ∈ F j).card : ℚ)⁻¹) = ∑ p ∈ F i, (((m+k)/p-m/p : ℕ) : ℚ)⁻¹ := by
    apply sum_congr rfl
    intro p hp
    rw [interval_mult m k p (Nat.prime_of_mem_primeFactors hp)]
  obtain ⟨ps,hm⟩ := representatives F (by simpa only [eq,F] using h)
  exact ⟨ps,fun i => ⟨Nat.prime_of_mem_primeFactors (hm i), Nat.dvd_of_mem_primeFactors (hm i)⟩⟩

/-- The primes in the obstruction all occur twice; at least two terms are prime powers. -/
def H1 : Prop := ∀ m k : ℕ, 4 ≤ k → (∀ i : Fin k, (m+1+i.val).Composite) →
    1 ≤ (∑ i : Fin k, max 0 (1 - ∑ p ∈ (m+1+i.val).primeFactors,
      (((m+k)/p - m/p : ℕ) : ℚ)⁻¹)) →
    ∀ T : Finset (Fin k), let F (i : Fin k) := (m+1+i.val).primeFactors
    let P := T.biUnion F
    let occ (p : ℕ) := (T.filter fun i => p ∈ F i).card
    (∀ p ∈ P, occ p = 2) → 2 ≤ (T.filter fun i => (F i).card = 1).card →
    P.card + 1 ≠ T.card

/-- A recurring prime has three or more multiples in the obstructing selection. -/
def H2 : Prop := ∀ m k : ℕ, 4 ≤ k → (∀ i : Fin k, (m+1+i.val).Composite) →
    1 ≤ (∑ i : Fin k, max 0 (1 - ∑ p ∈ (m+1+i.val).primeFactors,
      (((m+k)/p - m/p : ℕ) : ℚ)⁻¹)) →
    ∀ T : Finset (Fin k), let F (i : Fin k) := (m+1+i.val).primeFactors
    let P := T.biUnion F
    let occ (p : ℕ) := (T.filter fun i => p ∈ F i).card
    (∀ p ∈ P, 2 ≤ occ p) → (∃ p ∈ P, 3 ≤ occ p) →
    P.card + 1 ≠ T.card


theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1.H2 := by
  classical
  intro two triple n k hn hk comp
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  by_cases easy : (∑ i : Fin k, max 0 (1 - ∑ p ∈ (m+1+i.val).primeFactors,
        (((m+k)/p - m/p : ℕ) : ℚ)⁻¹)) < 1
  · exact interval_certificate m k easy
  let F (i : Fin k) := (m+1+i.val).primeFactors
  have hp (i : Fin k) : 1 ≤ (F i).card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr (comp i).1)
  -- Minimal deficient sets and the deletion count follow the argument of @tlliuca.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Grimm.grimm_conjecture.R2.lean (via LTS Wiki)
  have hall (T : Finset (Fin k)) : T.card ≤ (T.biUnion F).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_contra! bad
      let P := T.biUnion F
      let occ (p : ℕ) := (T.filter fun i => p ∈ F i).card
      have del (u : Fin k) (hu : u ∈ T) : (T.erase u).biUnion F = P := by
        refine eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left F (erase_subset ..)) ?_
        have := ih _ (erase_ssubset hu)
        have := card_erase_of_mem hu
        change (T.biUnion F).card ≤ _
        omega
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
      have tight : P.card+1 = T.card := by
        have ht := ih _ (erase_ssubset ha)
        rw [del a ha] at ht
        have := card_erase_of_mem ha
        change P.card < T.card at bad
        omega
      have repeatP (p : ℕ) (hpP : p ∈ P) : 2 ≤ occ p := by
        obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hpP
        have hq : p ∈ (T.erase i).biUnion F := del i hi ▸ hpP
        obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hq
        exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_of_mem_erase hj,hpj⟩,
          i,mem_filter.mpr ⟨hi,hpi⟩,(mem_erase.mp hj).1⟩
      by_cases many : ∃ p ∈ P, 3 ≤ occ p
      · exact triple m k hk comp (not_lt.mp easy) T repeatP many tight
      have twice (p : ℕ) (h : p ∈ P) : occ p = 2 := by
        have := repeatP p h
        exact le_antisymm (by by_contra! hh; exact many ⟨p,h,hh⟩) this
      apply two m k hk comp (not_lt.mp easy) T twice _ tight
      have edges : ∑ i ∈ T, (F i).card = 2 * P.card := by
        calc
          _ = ∑ i ∈ T, ∑ p ∈ P, (if p ∈ F i then 1 else 0 : ℕ) := by
            apply sum_congr rfl
            intro i hi
            have eq : P.filter (fun p => p ∈ F i) = F i := by
              ext p
              simp only [mem_filter, and_iff_right_iff_imp]
              exact fun h => mem_biUnion.mpr ⟨i,hi,h⟩
            rw [← sum_filter,eq]; simp
          _ = ∑ p ∈ P, occ p := by rw [sum_comm]; simp [occ]
          _ = _ := by rw [sum_congr rfl twice]; simp [Nat.mul_comm]
      have lower : ∑ i ∈ T, 2 ≤ ∑ i ∈ T, ((F i).card + if (F i).card=1 then 1 else 0) :=
        sum_le_sum fun i _ => by have := hp i; split_ifs <;> omega
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, Nat.mul_one] at lower
      change 2 ≤ (T.filter fun i => (F i).card = 1).card
      omega
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  exact ⟨⟨f,inj⟩,fun i => ⟨Nat.prime_of_mem_primeFactors (mem i),Nat.dvd_of_mem_primeFactors (mem i)⟩⟩

end OMA.R_Grimm_grimm_conjecture_R1_H2_R2
