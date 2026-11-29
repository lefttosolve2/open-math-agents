import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-! Bound a chain by grouping its prime witnesses by increasing subsequence length. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    ∀ (T : Finset ℕ) (f : ℕ → ℕ),
      (∀ d ∈ T, d ≤ b ∧ f d ∈ m.primeFactors ∧ f d ^ 2 ≤ m ∧ n.factorization (f d) = 1 ∧ q ∣ 1 + f d ∧
      f d ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ f d ∣ 1 + 2 ^ e) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x) →
      (∀ x ∈ T, ∀ y ∈ T, x.factorization 3 = y.factorization 3) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → f x ≤ f y) → T.card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    ∀ (T : Finset ℕ) (f : ℕ → ℕ),
      (∀ d ∈ T, d ≤ b ∧ f d ∈ m.primeFactors ∧ f d ^ 2 ≤ m ∧ n.factorization (f d) = 1 ∧ q ∣ 1 + f d ∧
      f d ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ f d ∣ 1 + 2 ^ e) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x) →
      (∀ x ∈ T, ∀ y ∈ T, x.factorization 3 = y.factorization 3) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → f x > f y) → T.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(A + 1) * B, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs T hT hc he
  have witnesses := fun d (hd : d ∈ T) => (Finset.mem_filter.mp (hT hd)).2
  choose g hg using witnesses
  let f (d : ℕ) := if h : d ∈ T then g d h else 0
  have valid (d) (hd : d ∈ T) := And.intro
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hT hd)).1)) (hg d hd)
  let good (U : Finset ℕ) := ∀ x ∈ U, ∀ y ∈ U, x < y → f x ≤ f y
  let candidates (d : ℕ) := T.powerset.filter (fun U =>
    good U ∧ ∀ x ∈ U, x < d ∧ f x ≤ f d)
  let rank (d : ℕ) := (candidates d).sup Finset.card
  have incBound (U : Finset ℕ) (hu : U ⊆ T) (hm : good U) : U.card ≤ A := by
    apply hA n q hn ha hq hne hv hs U f
    · intro d hd
      simpa [f, hu hd] using valid d (hu hd)
    · exact fun x hx y hy => hc x (hu hx) y (hu hy)
    · exact fun x hx y hy => he x (hu hx) y (hu hy)
    · exact hm
  have bound (d : ℕ) : rank d ≤ A := by
    apply Finset.sup_le
    intro U hU
    obtain ⟨hsu, hm, _⟩ := Finset.mem_filter.mp hU
    exact incBound U (Finset.mem_powerset.mp hsu) hm
  have rise (x y : ℕ) (hx : x ∈ T) (hlt : x < y) (hle : f x ≤ f y) : rank x < rank y := by
    have nonempty : (candidates x).Nonempty := ⟨∅, by simp [candidates, good]⟩
    obtain ⟨U, hU, eq⟩ := Finset.exists_mem_eq_sup (s := candidates x) nonempty Finset.card
    obtain ⟨sub, sorted, below⟩ := Finset.mem_filter.mp hU
    have fresh : x ∉ U := fun h => (lt_irrefl x) (below x h).1
    have next : insert x U ∈ candidates y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp sub)), ?_, ?_⟩
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hix | hiU
        · subst i
          rcases Finset.mem_insert.mp hj with hjx | hjU
          · omega
          · exact (lt_asymm hij (below j hjU).1).elim
        · rcases Finset.mem_insert.mp hj with hjx | hjU
          · simpa [hjx] using (below i hiU).2
          · exact sorted i hiU j hjU hij
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨hlt, hle⟩
        · exact ⟨(below i hi).1.trans hlt, (below i hi).2.trans hle⟩
    have card := Finset.le_sup (f := Finset.card) next
    change (insert x U).card ≤ rank y at card
    rw [Finset.card_insert_of_notMem fresh] at card
    change rank x = U.card at eq
    omega
  have imageBound : (T.image rank).card ≤ A + 1 := by
    apply (Finset.card_le_card (t := Finset.range (A+1)) ?_).trans (by simp)
    intro r hr
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound d))
  rw [Nat.mul_comm]
  apply (Finset.card_le_mul_card_image T B (fun r _ => ?_)).trans (Nat.mul_le_mul_left B imageBound)
  apply hB n q hn ha hq hne hv hs _ f
  · intro d hd
    have h := (Finset.mem_filter.mp hd).1
    simpa [f, h] using valid d h
  · intro x hx y hy
    exact hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  · intro x hx y hy
    exact he x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  · intro x hx y hy hlt
    obtain ⟨hxt, hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyr⟩ := Finset.mem_filter.mp hy
    by_contra! hle
    have := rise x y hxt hlt hle
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
