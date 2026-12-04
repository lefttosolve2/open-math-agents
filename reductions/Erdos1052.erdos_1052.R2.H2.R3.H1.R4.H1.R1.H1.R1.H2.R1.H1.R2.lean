import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R2

open scoped Classical

def H1 : Prop :=
  ∀ (t b u : ℕ) (S : Finset ℕ), Odd (b / 2 ^ (4*t+2)) →
    b ≠ 0 → 2 ^ (4*t+2) ∣ b → (∀ p ∈ S, Odd p) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    (S.filter (fun q => 2 ^ (t+1) ∣ 1 + q)).card ≤ 4

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ((T.filter (fun p => ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p))).image
        (fun p : ℕ => orderOf (2 : ZMod p))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro pack small c hc hpow
  obtain ⟨K, hK⟩ := small c hc hpow
  refine ⟨4 + K, ?_⟩
  intro t S a b u ha hcard hsub hp heq
  let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
  let q := fun p : ℕ => ordCompl[2] (1+p)
  let L := T.filter (fun p => 2 ^ (t+1) ∣ 1 + q p)
  let D := T.filter (fun p => ¬ 2 ^ (t+1) ∣ 1 + q p)
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have oddS : ∀ p ∈ S, Odd p := by
    intro p hm
    exact (hp p hm).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hm)).1; omega)
  have hpack := pack t b u S (by simpa [b, a, Nat.mul_comm] using hc)
    (by have := hc.pos; dsimp [b]; positivity) (by exact dvd_mul_right _ _) oddS heq
  have propL (p : ℕ) (hm : p ∈ L) :
      1 + p = 2 * q p ∧ q p ∈ S ∧ 2 ^ (t+1) ∣ 1 + q p := by
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp hm
    have h := (Finset.mem_filter.mp ht).2
    exact ⟨h.1.2, h.2.1, hd⟩
  have bound : L.card ≤ 4 := by
    calc
      L.card = (L.image q).card := (Finset.card_image_of_injOn (by
        intro x hx y hy he
        have := (propL x hx).1
        have := (propL y hy).1
        omega)).symm
      _ ≤ _ := Finset.card_le_card (show L.image q ⊆ S.filter (fun r => 2 ^ (t+1) ∣ 1 + r) from by
        intro r hr
        obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_filter.mpr (propL p hm).2)
      _ ≤ 4 := hpack
  have split : T = L ∪ D := by ext p; simp [L, D]; tauto
  change (T.image f).card ≤ 4 + K
  rw [split, Finset.image_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans bound) (hK t S ha hcard hsub hp heq))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R2
