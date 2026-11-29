import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ t p : ℕ, p.Prime → 3 ≤ p → p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) →
    ∃ d : ℕ, d ∣ 2*t+1 ∧ orderOf (2 : ZMod p) = 4*d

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
      ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ 2*t+1 ∧ ∃ p ∈ T,
        ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p) ∧ orderOf (2 : ZMod p) = 4*d) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → x ∣ y ∨ y ∣ x) → D.card ≤ K

def H3 : Prop :=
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
      ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ 2*t+1 ∧ ∃ p ∈ T,
        ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p) ∧ orderOf (2 : ZMod p) = 4*d) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬ x ∣ y) → D.card ≤ K

lemma bound_layers (D : Finset ℕ) (A B : ℕ)
    (hc : ∀ C ⊆ D, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∣ y ∨ y ∣ x) → C.card ≤ A)
    (hi : ∀ C ⊆ D, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ x ∣ y) → C.card ≤ B) :
    D.card ≤ (A+1)*B := by
  classical
  let chains (z : ℕ) := D.powerset.filter fun C =>
    (∀ x ∈ C, x ∣ z) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∣ y ∨ y ∣ x)
  let rank (z : ℕ) := (chains z).sup Finset.card
  have best (z : ℕ) : ∃ C ∈ chains z, rank z = C.card := by
    apply Finset.exists_mem_eq_sup
    exact ⟨∅, by simp [chains]⟩
  have rises {x y : ℕ} (hy : y ∈ D) (hne : x ≠ y) (hxy : x ∣ y) :
      rank x < rank y := by
    obtain ⟨C, hm, he⟩ := best x
    obtain ⟨hs, hd, hC⟩ := Finset.mem_filter.mp hm
    have hny : y ∉ C := fun h => hne (Nat.dvd_antisymm hxy (hd y h))
    have hm' : insert y C ∈ chains y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact dvd_refl _
        · exact dvd_trans (hd v hv) hxy
      · intro v hv w hw h
        rcases Finset.mem_insert.mp hv with ev | hvC
        · rcases Finset.mem_insert.mp hw with ew | hwC
          · exact False.elim (h (ev.trans ew.symm))
          · exact Or.inr (ev ▸ dvd_trans (hd w hwC) hxy)
        · rcases Finset.mem_insert.mp hw with ew | hwC
          · exact Or.inl (ew ▸ dvd_trans (hd v hvC) hxy)
          · exact hC v hvC w hwC h
    have hle : (insert y C).card ≤ rank y := Finset.le_sup hm'
    rw [Finset.card_insert_of_notMem hny] at hle
    omega
  have range_bound (x : ℕ) : rank x ∈ Finset.range (A+1) := by
    obtain ⟨C, hm, he⟩ := best x
    obtain ⟨hs, _, hC⟩ := Finset.mem_filter.mp hm
    have := hc C (Finset.mem_powerset.mp hs) hC
    exact Finset.mem_range.mpr (by omega)
  calc
    D.card = ∑ i ∈ Finset.range (A+1), (D.filter (fun x => rank x = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => range_bound x)
    _ ≤ ∑ _i ∈ Finset.range (A+1), B := by
      apply Finset.sum_le_sum
      intro i _
      apply hi _ (Finset.filter_subset _ _)
      intro x hx y hy hn hd
      obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyD, hy'⟩ := Finset.mem_filter.mp hy
      have := rises hyD hn hd
      omega
    _ = _ := by simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro orders chain antichain c hc hpow
  obtain ⟨A, ha⟩ := chain c hc hpow
  obtain ⟨B, hb⟩ := antichain c hc hpow
  refine ⟨(A+1)*B, ?_⟩
  intro t S a b u hmin hcard hsub hp heq
  let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
  let P := T.filter (fun p => ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p))
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  let D := P.image (fun p => f p / 4)
  have encode (p : ℕ) (hm : p ∈ P) : ∃ d : ℕ, d ∣ 2*t+1 ∧ f p = 4*d := by
    have ht := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    exact orders t p (hp p ht.1).1 (Finset.mem_Icc.mp (hsub ht.1)).1 ht.2.1.1
  have repr (d : ℕ) (hd : d ∈ D) : d ∣ 2*t+1 ∧ ∃ p ∈ T,
      ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p) ∧ f p = 4*d := by
    obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨e, he, hf⟩ := encode p hm
    have he' : f p / 4 = e := by omega
    rw [he']
    exact ⟨he, p, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, hf⟩
  have cover : P.image f ⊆ D.image (fun d => 4*d) := by
    intro v hv
    obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨e, _, he⟩ := encode p hm
    exact Finset.mem_image.mpr ⟨f p / 4, Finset.mem_image_of_mem _ hm, by omega⟩
  change (P.image f).card ≤ _
  apply (Finset.card_le_card cover).trans
  apply Finset.card_image_le.trans
  apply bound_layers
  · intro C hs
    exact ha t S hmin hcard hsub hp heq C (fun d hd => repr d (hs hd))
  · intro C hs
    exact hb t S hmin hcard hsub hp heq C (fun d hd => repr d (hs hd))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
