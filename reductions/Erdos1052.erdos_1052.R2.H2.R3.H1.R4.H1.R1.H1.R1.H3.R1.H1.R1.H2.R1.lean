import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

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
      ∀ C : Finset ℕ, C ⊆ ((S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).image (fun p : ℕ => orderOf (2 : ZMod p))) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ x ∣ y ∧ ¬ y ∣ x) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) → C.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ C : Finset ℕ, C ⊆ ((S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).image (fun p : ℕ => orderOf (2 : ZMod p))) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ x ∣ y ∧ ¬ y ∣ x) →
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) → C.card ≤ K

lemma packing (R : ℕ → ℕ → Prop) (sym : ∀ x y, R x y → R y x) (h w : ℕ) (D : Finset ℕ)
    (hc : ∀ C ⊆ D, (C : Set ℕ).Pairwise (fun x y => R x y) → C.card ≤ h)
    (hi : ∀ C ⊆ D, (C : Set ℕ).Pairwise (fun x y => ¬ R x y) → C.card ≤ w) :
    D.card < 2 ^ (h+w+1) := by
  classical
  by_cases hn : D.Nonempty
  · let m := D.min' hn
    have hm : m ∈ D := D.min'_mem hn
    let A := (D.erase m).filter (fun x => R m x)
    let B := (D.erase m).filter (fun x => ¬ (R m x))
    have partition : A.card + B.card = (D.erase m).card :=
      Finset.card_filter_add_card_filter_not ..
    have hs : (D.erase m).card + 1 = D.card := Finset.card_erase_add_one hm
    have hpos := hc {m} (by simpa using hm) (by simp)
    have wpos := hi {m} (by simpa using hm) (by simp)
    simp only [Finset.card_singleton] at hpos wpos
    have ha := packing R sym (h-1) w A (by
      intro C hC hpair
      have he (x) (hx : x ∈ C) := Finset.mem_filter.mp (hC hx)
      have hnot : m ∉ C := fun hx => Finset.notMem_erase m D (he m hx).1
      have hb := hc (insert m C) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hm
        · exact Finset.mem_of_mem_erase (he x hx).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (he y hy).2
          · exact sym _ _ (he x hx).2
          · exact hpair hx hy hxy)
      rw [Finset.card_insert_of_notMem hnot] at hb
      omega) (fun C hC => hi C (fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hC hx)).1))
    have hb := packing R sym h (w-1) B (fun C hC => hc C (fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hC hx)).1)) (by
      intro C hC hpair
      have he (x) (hx : x ∈ C) := Finset.mem_filter.mp (hC hx)
      have hnot : m ∉ C := fun hx => Finset.notMem_erase m D (he m hx).1
      have hz := hi (insert m C) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hm
        · exact Finset.mem_of_mem_erase (he x hx).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (he y hy).2
          · exact fun h => (he x hx).2 (sym _ _ h)
          · exact hpair hx hy hxy)
      rw [Finset.card_insert_of_notMem hnot] at hz
      omega)
    rw [show h-1+w+1 = h+w by omega] at ha
    rw [show h+(w-1)+1 = h+w by omega] at hb
    rw [pow_succ]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
termination_by h+w

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  intro h₁ h₂ c hc hp
  obtain ⟨k, hk⟩ := h₁ c hc hp
  obtain ⟨l, hl⟩ := h₂ c hc hp
  refine ⟨2 ^ (k+l+1), ?_⟩
  intro t S a b u ha hs hsub hprime he C hC hanti
  apply Nat.le_of_lt
  apply packing (fun x y => Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) (fun _ _ h => h.symm) k l C
  · intro D hD
    exact hk t S ha hs hsub hprime he D (hD.trans hC)
      (fun _ hx _ hy hxy => hanti (hD hx) (hD hy) hxy)
  · intro D hD
    exact hl t S ha hs hsub hprime he D (hD.trans hC)
      (fun _ hx _ hy hxy => hanti (hD hx) (hD hy) hxy)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
