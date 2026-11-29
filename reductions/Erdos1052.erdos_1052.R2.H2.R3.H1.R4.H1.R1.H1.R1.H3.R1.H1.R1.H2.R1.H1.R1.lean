import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let P := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ C : Finset ℕ, C ⊆ P.image (fun p : ℕ => orderOf (2 : ZMod p)) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ x ∣ y ∧ ¬ y ∣ x) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) →
        (∃ p ∈ P, ∀ x ∈ C, x ∣ p - 1) → C.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let P := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ C : Finset ℕ, C ⊆ P.image (fun p : ℕ => orderOf (2 : ZMod p)) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ x ∣ y ∧ ¬ y ∣ x) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) →
        (∀ y ∈ C, ∃ p ∈ P, orderOf (2 : ZMod p) = y ∧
          ∀ x ∈ C, x < y → ¬ x ∣ p - 1) → C.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ c hc hp
  obtain ⟨k, hk⟩ := h₁ c hc hp
  obtain ⟨l, hl⟩ := h₂ c hc hp
  refine ⟨2 ^ ((k+1)+l+1), ?_⟩
  intro t S a b u ha hs hsub hprime he C hC hanti hcop
  let P := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
  have hw (y : ℕ) (hy : y ∈ C) : ∃ p ∈ P, orderOf (2 : ZMod p) = y :=
    Finset.mem_image.mp (hC hy)
  let w (y : ℕ) := if hy : y ∈ C then (hw y hy).choose else 0
  have spec (y : ℕ) (hy : y ∈ C) : w y ∈ P ∧ orderOf (2 : ZMod (w y)) = y := by
    have eqw : w y = (hw y hy).choose := dif_pos hy
    rw [eqw]
    exact (hw y hy).choose_spec
  let R (x y : ℕ) := min x y ∣ w (max x y) - 1
  apply Nat.le_of_lt
  apply OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.packing R (by intro x y h; simpa [R, min_comm, max_comm] using h) (k+1) l C
  · intro D hD hpair
    by_cases hn : D.Nonempty
    · let m := D.max' hn
      have hm : m ∈ D := D.max'_mem hn
      have hE : D.erase m ⊆ C := fun _ hx => hD (Finset.mem_of_mem_erase hx)
      have bound := hk t S ha hs hsub hprime he (D.erase m) (hE.trans hC)
        (fun _ hx _ hy hxy => hanti (hE hx) (hE hy) hxy)
        (fun _ hx _ hy hxy => hcop (hE hx) (hE hy) hxy) (by
          refine ⟨w m, (spec m (hD hm)).1, ?_⟩
          intro x hx
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
          have hle : x ≤ m := D.le_max' x hmem
          simpa [R, min_eq_left hle, max_eq_right hle] using hpair hmem hm hne)
      have := Finset.card_erase_add_one hm
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  · intro D hD hpair
    apply hl t S ha hs hsub hprime he D (hD.trans hC)
      (fun _ hx _ hy hxy => hanti (hD hx) (hD hy) hxy)
      (fun _ hx _ hy hxy => hcop (hD hx) (hD hy) hxy)
    intro y hy
    refine ⟨w y, (spec y (hD hy)).1, (spec y (hD hy)).2, ?_⟩
    intro x hx hlt
    simpa [R, min_eq_left hlt.le, max_eq_right hlt.le] using hpair hx hy hlt.ne

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
