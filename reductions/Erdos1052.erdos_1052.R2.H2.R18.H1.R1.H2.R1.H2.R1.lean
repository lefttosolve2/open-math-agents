import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1

/-! Bound the full graph height using the capacity of the prime three. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1_H2_R1

/-! A chain avoiding shifts divisible by three has bounded length. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ f : ℕ → ℕ, (∀ i ≤ K, f i ∈ S ∧ ¬ 3 ∣ 1 + f i) →
          ¬ (∀ i < K, f i ∣ 1 + f (i+1))

/-- A bound on path length gives a finite height function for a relation. -/
def H2 : Prop :=
  ∀ (E : ℕ → ℕ → Prop) (K : ℕ),
    (¬ ∃ f : ℕ → ℕ, ∀ i < K+1, E (f i) (f (i+1))) →
    ∃ h : ℕ → Fin (K+1), ∀ r p, E r p → h r < h p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1.H2 := by
  classical
  intro chains heights c odd pow exc
  obtain ⟨K, hk⟩ := chains c odd pow exc
  let M := c.factorization 3 + 1
  refine ⟨(2*M+2)*(K+1), ?_⟩
  intro a S b u ha hs sub hp bal
  let D := S.filter (fun p => 3 ∣ 1+p)
  have cap : D.card ≤ M :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1.shift_capacity odd.pos.ne'
      Nat.prime_three (by decide) (fun p h => (hp p h).1) bal
  let E := fun r p : ℕ => (r ∈ S ∧ ¬ 3 ∣ 1+r) ∧ (p ∈ S ∧ ¬ 3 ∣ 1+p) ∧ r ∣ 1+p
  obtain ⟨h, hh⟩ := heights E K (by
    rintro ⟨f, hf⟩
    exact hk a S ha hs sub hp bal f (fun i hi => (hf i (by omega)).1)
      (fun i hi => (hf i (by omega)).2.2))
  let t := fun p : ℕ => (D.filter (fun x => x < p)).card
  let w := fun p : ℕ => 2*t p + if p ∈ D then 1 else 0
  have wb (p) : w p ≤ 2*M+1 := by
    have ht : t p ≤ D.card := Finset.card_filter_le ..
    dsimp [w]
    split <;> omega
  refine ⟨fun p => ⟨w p * (K+1) + (h p).val, ?_⟩, ?_⟩
  · have hv := (h p).isLt
    have hw := Nat.mul_le_mul_right (K+1) (wb p)
    have eq : (2*M+2)*(K+1) = (2*M+1)*(K+1) + (K+1) := by ring
    omega
  · intro p ps r rs _ dvd
    have pr : r < p := by
      have le := Nat.le_of_dvd (by omega : 0 < 1+p) dvd
      have rp := (hp r rs).1
      have pp := (hp p ps).1
      have p3 := (Finset.mem_Icc.mp (sub ps)).1
      have po := pp.odd_of_ne_two (by omega)
      have ro := rp.odd_of_ne_two (by have := (Finset.mem_Icc.mp (sub rs)).1; omega)
      obtain ⟨i, hi⟩ := po
      obtain ⟨j, hj⟩ := ro
      have ne : r ≠ p := by
        rintro rfl
        have := (Nat.dvd_add_iff_left (dvd_refl r)).mpr dvd
        exact rp.not_dvd_one this
      omega
    have inc : D.filter (fun x => x < r) ⊆ D.filter (fun x => x < p) :=
      fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        lt_trans (Finset.mem_filter.mp hx).2 pr⟩
    have weak : t r ≤ t p := Finset.card_le_card inc
    have strong (rd : r ∈ D) : t r < t p := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun eq => by
        have mem : r ∈ D.filter (fun x => x < p) := Finset.mem_filter.mpr ⟨rd, pr⟩
        rw [← eq] at mem
        exact lt_irrefl r (Finset.mem_filter.mp mem).2⟩)
    change w r * (K+1) + (h r).val < w p * (K+1) + (h p).val
    by_cases jump : w r < w p
    · have := Nat.mul_le_mul_right (K+1) (Nat.succ_le_of_lt jump)
      rw [Nat.succ_mul] at this
      have := (h r).isLt
      omega
    · have rd : r ∉ D := by
        intro hr
        have := strong hr
        simp only [w, if_pos hr] at jump
        split at jump <;> omega
      have pd : p ∉ D := by
        intro hp'
        simp only [w, if_pos hp', if_neg rd] at jump
        omega
      have eq : w r = w p := by simp only [w, if_neg rd, if_neg pd] at *; omega
      rw [eq]
      exact Nat.add_lt_add_left (hh r p ⟨⟨rs, fun e => rd (Finset.mem_filter.mpr ⟨rs,e⟩)⟩,
        ⟨ps, fun e => pd (Finset.mem_filter.mpr ⟨ps,e⟩)⟩, dvd⟩) _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R1_H2_R1_H2_R1
