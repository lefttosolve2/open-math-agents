import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1

-- The 3-adic valuation budgets the exceptional primes, including 3 itself.
def H1 : Prop :=
  ∀ (c a u : ℕ) (S : Finset ℕ), 0 < c →
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
    0 < u → (S.filter (fun p => p % 3 ≠ 1)).card ≤ c.factorization 3 + 2

-- Only edges internal to the residue class 1 require a height estimate.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          ∃ level : ℕ → Fin K, ∀ q ∈ S, ∀ p ∈ S,
            q % 3 = 1 → p % 3 = 1 → q < p → q ∣ p+1 → level q < level p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro budget height c hc hm hn
  obtain ⟨K, hK⟩ := height c hc hm hn
  let B := c.factorization 3 + 2
  refine ⟨(2*B+1)*(K+1), ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp he
  obtain ⟨lev, hl⟩ := hK a ha S hs hsub hp he
  let T := S.filter (fun p => p % 3 ≠ 1)
  have hcpos : 0 < c := by obtain ⟨k,hk⟩ := hc; omega
  have bound : T.card ≤ B := budget c a _ S hcpos (fun p h => (hp p h).1) he
    (Finset.prod_pos (fun i hi => by positivity))
  let L := fun x : ℕ => T.filter (fun t => t < x)
  let U := fun x : ℕ => T.filter (fun t => t ≤ x)
  let row := fun x => (L x).card + (U x).card
  have next {i j : ℕ} (h : i < j) (x : ℕ) :
      i*(K+1)+(lev x).val < j*(K+1) := by
    have hmul := Nat.mul_le_mul_right (K+1) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hmul
    have := (lev x).isLt
    omega
  refine ⟨fun x => ⟨row x*(K+1)+(lev x).val, next (by
    have h₁ : (L x).card ≤ T.card := Finset.card_le_card (Finset.filter_subset ..)
    have h₂ : (U x).card ≤ T.card := Finset.card_le_card (Finset.filter_subset ..)
    dsimp [row]
    omega) x⟩, ?_⟩
  intro q hq p hpm hlt hd
  change row q*(K+1)+(lev q).val < row p*(K+1)+(lev p).val
  have lsub : L q ⊆ L p := Finset.monotone_filter_right T (fun _ _ h => lt_trans h hlt)
  have usub : U q ⊆ U p := Finset.monotone_filter_right T (fun _ _ h => le_trans h hlt.le)
  have ml := Finset.card_le_card lsub
  have mu := Finset.card_le_card usub
  by_cases hr : row q < row p
  · exact lt_of_lt_of_le (next hr q) (Nat.le_add_right _ _)
  have eqr : row q = row p := by dsimp [row] at hr ⊢; omega
  have goodQ : q % 3 = 1 := by
    by_contra bad
    have hin : q ∈ L p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq,bad⟩,hlt⟩
    have hout : q ∉ L q := by simp [L]
    have := Finset.card_lt_card (show L q ⊂ L p from
      Finset.ssubset_iff_subset_ne.mpr ⟨lsub, fun e => hout (e ▸ hin)⟩)
    dsimp [row] at eqr
    omega
  have goodP : p % 3 = 1 := by
    by_contra bad
    have hin : p ∈ U p := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpm,bad⟩,le_rfl⟩
    have hout : p ∉ U q := by simp [U, Nat.not_le_of_lt hlt]
    have := Finset.card_lt_card (show U q ⊂ U p from
      Finset.ssubset_iff_subset_ne.mpr ⟨usub, fun e => hout (e ▸ hin)⟩)
    dsimp [row] at eqr
    omega
  rw [eqr]
  exact Nat.add_lt_add_left (hl q hq p hpm goodQ goodP hlt hd) _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1
