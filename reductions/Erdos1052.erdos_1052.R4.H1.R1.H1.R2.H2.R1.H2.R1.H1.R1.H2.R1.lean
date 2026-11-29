import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-! Split divisibility antichains by coprimality of their odd parts. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) → T.card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Nat.Coprime (ordCompl[2] x) (ordCompl[2] y)) → T.card ≤ C

lemma ramsey (r : ℕ → ℕ → Prop) (sym : ∀ x y, r x y → r y x)
    (a b : ℕ) : ∃ N : ℕ, ∀ T : Finset ℕ,
    (∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → r x y) → U.card ≤ a) →
    (∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ r x y) → U.card ≤ b) →
    T.card ≤ N := by
  classical
  induction a generalizing b with
  | zero =>
    refine ⟨0, fun T hp _ => ?_⟩
    by_contra! h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    have := hp {x} (by simpa using hx) (by simp)
    simp at this
  | succ a ia =>
    induction b with
    | zero =>
      refine ⟨0, fun T _ hn => ?_⟩
      by_contra! h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp h
      have := hn {x} (by simpa using hx) (by simp)
      simp at this
    | succ b ib =>
      obtain ⟨A,hA⟩ := ia (b+1)
      obtain ⟨B,hB⟩ := ib
      refine ⟨A+B+1, fun T hp hn => ?_⟩
      by_cases ht : T.Nonempty
      · obtain ⟨v,hv⟩ := ht
        let D := T.erase v
        have sub : D ⊆ T := Finset.erase_subset _ _
        have extend (f : ℕ → ℕ → Prop) (fs : ∀ x y, f x y → f y x)
            (k : ℕ) (bound : ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x y) → U.card ≤ k+1)
            (U : Finset ℕ) (hu : U ⊆ D) (edge : ∀ x ∈ U, f v x)
            (hc : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x y) : U.card ≤ k := by
          have nv : v ∉ U := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
          have m := bound (insert v U) (Finset.insert_subset hv (fun x h => sub (hu h))) (by
            intro x h y j ne
            rcases Finset.mem_insert.mp h with h | h
            · subst x
              exact edge _ ((Finset.mem_insert.mp j).resolve_left ne.symm)
            · rcases Finset.mem_insert.mp j with j | j
              · subst y
                exact fs _ _ (edge _ h)
              · exact hc _ h _ j ne)
          simpa [Finset.card_insert_of_notMem nv] using m
        have L := hA (D.filter (r v)) (fun U hu => extend r sym a hp U (hu.trans (Finset.filter_subset _ _))
          (fun _ hx => (Finset.mem_filter.mp (hu hx)).2))
          (fun U h => hn U (h.trans ((Finset.filter_subset _ _).trans sub)))
        have R := hB (D.filter (fun x => ¬ r v x))
          (fun U h => hp U (h.trans ((Finset.filter_subset _ _).trans sub)))
          (fun U hu => extend (fun x y => ¬ r x y) (fun x y h j => h (sym y x j)) b hn U
            (hu.trans (Finset.filter_subset _ _)) (fun _ hx => (Finset.mem_filter.mp (hu hx)).2))
        have part := Finset.card_filter_add_card_filter_not (s := D) (r v)
        have size : D.card = T.card - 1 := Finset.card_erase_of_mem hv
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  obtain ⟨N,hN⟩ := ramsey (fun x y => Nat.Coprime (ordCompl[2] x) (ordCompl[2] y))
    (fun _ _ h => h.symm) A B
  refine ⟨N, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs T ht hc
  apply hN T
  · intro U hu
    exact hA n q hn ha hq hne hv hs U (hu.trans ht) (fun x hx y hy => hc x (hu hx) y (hu hy))
  · intro U hu
    exact hB n q hn ha hq hne hv hs U (hu.trans ht) (fun x hx y hy => hc x (hu hx) y (hu hy))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1
