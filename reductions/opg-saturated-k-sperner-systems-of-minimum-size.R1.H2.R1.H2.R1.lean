import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1

/-!
# A biased counting bound for dual set families

When each member of one family has size at least `2r`, color each coordinate
with one of three symbols, two of which select it into the test set. A member
of the wide family is contained in the test set for at most a `(4/9)^r`
fraction of assignments. A member of the other family is missed for at most
a `(1/3)^r` fraction. Duality covers all assignments, giving the bound
`(9/4)^r`. Interchanging the two families gives the same result when the
other family is wide. The remaining hypotheses require a member of size
less than `2r` on both sides and distinguish whether such members can
meet in exactly one vertex.
-/

namespace OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H2_R1

open Finset

/-- Narrow members on opposite sides can meet in exactly one vertex. -/
def H1 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 4 * r < n →
    ∀ P Q : Finset (Finset (Fin n)),
      (∀ A ∈ P, ∀ B ∈ Q, (A ∩ B).Nonempty) →
      (∀ T : Finset (Fin n), (∃ A ∈ P, A ⊆ T) ∨ (∃ B ∈ Q, Disjoint B T)) →
      (∀ A ∈ P, r ≤ A.card) → (∀ B ∈ Q, r ≤ B.card) →
      (∃ A ∈ P, ∃ B ∈ Q, A.card < 2 * r ∧ B.card < 2 * r ∧ (A ∩ B).card = 1) →
      (2 : ℝ) ^ (d * r) ≤ P.card + Q.card

/-- Both sides have narrow members and all opposite narrow members meet at least twice. -/
def H2 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 4 * r < n →
    ∀ P Q : Finset (Finset (Fin n)),
      (∀ A ∈ P, ∀ B ∈ Q, (A ∩ B).Nonempty) →
      (∀ T : Finset (Fin n), (∃ A ∈ P, A ⊆ T) ∨ (∃ B ∈ Q, Disjoint B T)) →
      (∀ A ∈ P, r ≤ A.card) → (∀ B ∈ Q, r ≤ B.card) →
      (∃ A ∈ P, A.card < 2 * r) → (∃ B ∈ Q, B.card < 2 * r) →
      (∀ A ∈ P, ∀ B ∈ Q, A.card < 2 * r → B.card < 2 * r → 2 ≤ (A ∩ B).card) →
      (2 : ℝ) ^ (d * r) ≤ P.card + Q.card

section

private def event {n : ℕ} (S : Finset (Fin n)) (A : Finset (Fin 3)) : Finset (Fin n → Fin 3) :=
  Fintype.piFinset fun i => if i ∈ S then A else univ

private theorem event_card {n : ℕ} (S : Finset (Fin n)) (A : Finset (Fin 3)) :
    ((event S A).card : ℝ) = 3 ^ n * ((A.card : ℝ) / 3) ^ S.card := by
  have hprod : (event S A).card = A.card ^ S.card * 3 ^ (n - S.card) := by
    rw [event, Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not univ (· ∈ S)]
    have hS : (univ.filter (· ∈ S)) = S := by ext; simp
    have hSc : (univ.filter (· ∉ S)) = univ \ S := by ext; simp
    rw [hS, hSc]
    have left : (∏ i ∈ S, (if i ∈ S then A else univ).card) = A.card ^ S.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_pos hi]
    have right : (∏ i ∈ univ \ S, (if i ∈ S then A else univ).card) = 3 ^ (n - S.card) := by
      have hc : (univ \ S).card = n - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [← hc, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Finset.mem_sdiff.mp hi).2, Finset.card_univ, Fintype.card_fin]
    rw [left, right]
  have hSn : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [hprod]
  push_cast
  rw [div_pow, mul_div_assoc', eq_div_iff (by positivity), mul_right_comm, mul_assoc,
    ← pow_add, Nat.add_sub_of_le hSn, mul_comm]

private theorem wide_left {r n : ℕ} (P Q : Finset (Finset (Fin n)))
    (dual : ∀ T : Finset (Fin n), (∃ A ∈ P, A ⊆ T) ∨ (∃ B ∈ Q, Disjoint B T))
    (pwide : ∀ A ∈ P, 2 * r ≤ A.card) (qwide : ∀ B ∈ Q, r ≤ B.card) :
    (9 / 4 : ℝ) ^ r ≤ P.card + Q.card := by
  classical
  let L : Finset (Fin 3) := {0, 1}
  let R : Finset (Fin 3) := {2}
  have hL : L.card = 2 := by decide
  have hR : R.card = 1 := by decide
  have covers : (univ : Finset (Fin n → Fin 3)) ⊆
      (P.biUnion fun A => event A L) ∪ (Q.biUnion fun B => event B R) := by
    intro x _
    let T : Finset (Fin n) := univ.filter fun i => x i ∈ L
    rcases dual T with ⟨A, hA, hAT⟩ | ⟨B, hB, hBT⟩
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨A, hA, Fintype.mem_piFinset.mpr fun i => ?_⟩
      by_cases hi : i ∈ A
      · simpa only [if_pos hi] using (Finset.mem_filter.mp (hAT hi)).2
      · simp [hi]
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨B, hB, Fintype.mem_piFinset.mpr fun i => ?_⟩
      by_cases hi : i ∈ B
      · have hxi : x i ∉ L := fun h => Finset.disjoint_left.mp hBT hi (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        rw [if_pos hi]
        exact (show ∀ j : Fin 3, j ∉ ({0, 1} : Finset (Fin 3)) → j ∈ ({2} : Finset (Fin 3)) by
          decide) (x i) hxi
      · simp [hi]
  have hcard : (3 : ℝ) ^ n ≤
      (∑ A ∈ P, ((event A L).card : ℝ)) + (∑ B ∈ Q, ((event B R).card : ℝ)) := by
    have hc := (Finset.card_le_card covers).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin] at hc
    exact_mod_cast hc
  have pbound (A : Finset (Fin n)) (hA : A ∈ P) :
      ((event A L).card : ℝ) ≤ 3 ^ n * (4 / 9 : ℝ) ^ r := by
    rw [event_card, hL]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (2 / 3 : ℝ) ^ A.card ≤ (2 / 3 : ℝ) ^ (2 * r) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (pwide A hA)
      _ = (4 / 9 : ℝ) ^ r := by rw [pow_mul]; norm_num
  have qbound (B : Finset (Fin n)) (hB : B ∈ Q) :
      ((event B R).card : ℝ) ≤ 3 ^ n * (4 / 9 : ℝ) ^ r := by
    rw [event_card, hR]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (qwide B hB)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have h := hcard.trans (add_le_add (Finset.sum_le_sum pbound) (Finset.sum_le_sum qbound))
  simp only [sum_const, nsmul_eq_mul, ← add_mul] at h
  have ht : (3 : ℝ) ^ n ≤ 3 ^ n * ((P.card + Q.card) * (4 / 9 : ℝ) ^ r) := by
    simpa only [mul_left_comm] using h
  have hone := (le_mul_iff_one_le_right (by positivity : 0 < (3 : ℝ) ^ n)).mp ht
  have hpos : 0 < (4 / 9 : ℝ) ^ r := by positivity
  have hdiv := (div_le_iff₀ hpos).mpr hone
  rwa [one_div, ← inv_pow, show (4 / 9 : ℝ)⁻¹ = 9 / 4 by norm_num] at hdiv

private theorem dual_swap {n : ℕ} {P Q : Finset (Finset (Fin n))}
    (dual : ∀ T : Finset (Fin n), (∃ A ∈ P, A ⊆ T) ∨ (∃ B ∈ Q, Disjoint B T))
    (T : Finset (Fin n)) : (∃ B ∈ Q, B ⊆ T) ∨ (∃ A ∈ P, Disjoint A T) := by
  rcases dual (univ \ T) with ⟨A, hA, hAT⟩ | ⟨B, hB, hBT⟩
  · exact Or.inr ⟨A, hA, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hAT hx)).2⟩
  · refine Or.inl ⟨B, hB, fun x hx => ?_⟩
    by_contra hn
    exact Finset.disjoint_left.mp hBT hx (Finset.mem_sdiff.mpr ⟨mem_univ x, hn⟩)

theorem main : H1 → H2 → OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1.H2 := by
  rintro ⟨d₁, hd₁, R₁, h₁⟩ ⟨d₂, hd₂, R₂, h₂⟩
  let D := Real.logb 2 (9 / 4)
  have hD : 1 < D := by
    dsimp [D]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_one]
    norm_num
  let d := min D (min d₁ d₂)
  have hd : 1 < d := lt_min hD (lt_min hd₁ hd₂)
  refine ⟨d, hd, max R₁ R₂, fun r n hr hn P Q hc ht hp hq => ?_⟩
  have mono (x : ℝ) (hx : d ≤ x) : (2 : ℝ) ^ (d * r) ≤ (2 : ℝ) ^ (x * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hx (by positivity))
  have large_rate : (2 : ℝ) ^ (d * r) ≤ (9 / 4 : ℝ) ^ r := by
    refine (mono D (min_le_left _ _)).trans_eq ?_
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    dsimp [D]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  by_cases pwide : ∀ A ∈ P, 2 * r ≤ A.card
  · exact large_rate.trans (wide_left P Q ht pwide hq)
  by_cases qwide : ∀ B ∈ Q, 2 * r ≤ B.card
  · exact large_rate.trans (by simpa only [add_comm] using wide_left Q P (dual_swap ht) qwide hp)
  by_cases single : ∃ A ∈ P, ∃ B ∈ Q, A.card < 2 * r ∧ B.card < 2 * r ∧ (A ∩ B).card = 1
  · exact (mono d₁ ((min_le_right _ _).trans (min_le_left _ _))).trans
      (h₁ r n ((le_max_left _ _).trans hr) hn P Q hc ht hp hq single)
  · push Not at pwide qwide single
    have twice (A : Finset (Fin n)) (hA : A ∈ P) (B : Finset (Fin n)) (hB : B ∈ Q)
        (hAs : A.card < 2 * r) (hBs : B.card < 2 * r) : 2 ≤ (A ∩ B).card := by
      have hp := Finset.card_pos.mpr (hc A hA B hB)
      have hn := single A hA B hB hAs hBs
      omega
    exact (mono d₂ ((min_le_right _ _).trans (min_le_right _ _))).trans
      (h₂ r n ((le_max_right _ _).trans hr) hn P Q hc ht hp hq pwide qwide twice)

end

end OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H2_R1
