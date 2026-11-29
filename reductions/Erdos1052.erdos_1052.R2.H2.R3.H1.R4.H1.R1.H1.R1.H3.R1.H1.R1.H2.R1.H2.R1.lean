import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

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
        ∀ r : ℕ, r.Prime → (∀ x ∈ C, r ∣ ordCompl[2] x) → C.card ≤ K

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
        (C : Set ℕ).Pairwise (fun x y : ℕ => ¬ Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) →
        ∀ z ∈ C, ∀ f : ℕ → ℕ, Set.InjOn f (C.erase z) →
          (∀ x ∈ C.erase z, (f x).Prime ∧ f x ∣ ordCompl[2] z ∧ f x ∣ ordCompl[2] x) →
          (C.erase z).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ c hc hp
  obtain ⟨k, hk⟩ := h₁ c hc hp
  obtain ⟨l, hl⟩ := h₂ c hc hp
  refine ⟨k*l+1, ?_⟩
  intro t S a b u ha hs hsub hprime he C hC hanti hpair
  by_cases hn : C.Nonempty
  · obtain ⟨z, hz⟩ := hn
    let D := C.erase z
    have hex (x : ℕ) (hx : x ∈ D) :=
      Nat.Prime.not_coprime_iff_dvd.mp
        (hpair hz (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm)
    let f (x : ℕ) := if hx : x ∈ D then (hex x hx).choose else 1
    have hf (x : ℕ) (hx : x ∈ D) :
        (f x).Prime ∧ f x ∣ ordCompl[2] z ∧ f x ∣ ordCompl[2] x := by
      simpa [f, hx] using (hex x hx).choose_spec
    have hfib := Finset.card_le_mul_card_image (f := f) D k (by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      let F := D.filter (fun y => f y = f x)
      have hFC : F ⊆ C := fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
      apply hk t S ha hs hsub hprime he F (hFC.trans hC)
        (fun _ hy _ hw hyw => hanti (hFC hy) (hFC hw) hyw) (f x) (hf x hx).1
      intro y hy
      obtain ⟨hyD, hyf⟩ := Finset.mem_filter.mp hy
      exact hyf ▸ (hf y hyD).2.2)
    obtain ⟨U, hUD, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (D : Set ℕ) (D.image f) (f := f) (by
        intro r hr
        exact Finset.mem_image.mp hr)
    have hUC : insert z U ⊆ C := Finset.insert_subset hz
      (fun y hy => Finset.mem_of_mem_erase (hUD hy))
    have hnot : z ∉ U := fun h => Finset.notMem_erase z C (hUD h)
    have hsmall := hl t S ha hs hsub hprime he (insert z U) (hUC.trans hC)
      (fun _ hy _ hw hyw => hanti (hUC hy) (hUC hw) hyw)
      (fun _ hy _ hw hyw => hpair (hUC hy) (hUC hw) hyw)
      z (Finset.mem_insert_self ..) f
    rw [Finset.erase_insert hnot] at hsmall
    have bound := hsmall hinj (fun x hx => hf x (hUD hx))
    rw [← himg, Finset.card_image_of_injOn hinj] at hfib
    have htotal := hfib.trans (Nat.mul_le_mul_left k bound)
    have hcard : D.card + 1 = C.card := Finset.card_erase_add_one hz
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
