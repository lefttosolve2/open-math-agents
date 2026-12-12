import OMAReductions.R_mo_199797_R1

-- Reduction mo-199797.R1.H1.R1 of step mo-199797.R1.H1
-- Credit: @para1lel

namespace OMA.R_mo_199797_R1_H1_R1

open OMA.S_mo_199797

/-- Each prefix is extended by exactly `2 ^ padding` full tapes. -/
private theorem lift_tapes {r₀ r padding : ℕ} (h : r₀ + padding = r)
    (good : Finset (Fin r₀ → Bool)) :
    ∃ full : Finset (Fin r → Bool), full.card = good.card * 2 ^ padding ∧
      ∀ t ∈ full, (fun i => t (Fin.cast h (Fin.castAdd padding i))) ∈ good := by
  classical
  let split : (Fin r₀ → Bool) × (Fin padding → Bool) ≃ (Fin r → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin r₀) (Fin padding) Bool).symm.trans
      ((finSumFinEquiv.trans (finCongr h)).arrowCongr (Equiv.refl Bool))
  refine ⟨(good ×ˢ Finset.univ).map split.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product]
    simp
  · intro t ht
    obtain ⟨⟨p, tail⟩, hp, rfl⟩ := Finset.mem_map.mp ht
    have hp' : p ∈ good := (Finset.mem_product.mp hp).1
    have hprefix : (fun i => split (p, tail) (Fin.cast h (Fin.castAdd padding i))) = p := by
      funext i
      have hh : (finSumFinEquiv.trans (finCongr h)) (Sum.inl i) =
          Fin.cast h (Fin.castAdd padding i) := rfl
      rw [← hh]
      simp [split, Equiv.arrowCongr_apply]
    change (fun i => split (p, tail) (Fin.cast h (Fin.castAdd padding i))) ∈ good
    rw [hprefix]
    exact hp'

/-- A fixed-length counting machine on untrimmed input, with unary length and confidence.
The estimate is read directly as a dyadic, before taking any root. -/
def H1 : Prop :=
  ∃ (count : List Bool → List Bool) (countBits : Polynomial ℕ),
    bitPolynomialTime count ∧
    ∀ (B : InputNFA) (m s : ℕ), 0 < B.alphabetSize → 0 < m → 1 ≤ s →
      let input := encodeInstance B m s
      let r := countBits.eval input.length
      ∃ good : Finset (Fin r → Bool),
        (2 ^ s - 1) * 2 ^ r ≤ 2 ^ s * good.card ∧
        ∀ t ∈ good,
          let e := decodeOutput (count (input ++ List.ofFn t))
          (3 / 4 : ℝ) * wordCount B m ≤ e ∧ e ≤ (5 / 4 : ℝ) * wordCount B m

/-- A deterministic polynomial-time wrapper for any bit machine with dyadic output.
Trim the automaton, call the counter with a prefix of the available tape, and round
the root. The wrapper's postcondition is independent of the counter's accuracy. -/
def H2 : Prop := by
  classical
  exact ∀ (count : List Bool → List Bool) (countBits : Polynomial ℕ),
    bitPolynomialTime count →
    ∃ (run : List Bool → List Bool) (randomBits : Polynomial ℕ),
      bitPolynomialTime run ∧
      ∀ (A : InputNFA) (k s : ℕ), 0 < A.alphabetSize → 2 ≤ k → 1 ≤ s →
        let u := fun p : Fin A.stateCount =>
          (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
          (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
        let B : InputNFA :=
          { stateCount := A.stateCount
            alphabetSize := A.alphabetSize
            initial := fun p => decide (u p)
            final := fun p => decide (u p)
            transition := fun p a q => decide (A.transition p a q = true ∧
              ∃ w, Nonempty (A.toNFA.Path q p w)) }
        let m := 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))
        let input := encodeInstance B m s
        let r₀ := countBits.eval input.length
        let r := randomBits.eval (encodeInstance A k s).length
        ∃ (padding : ℕ) (h : r₀ + padding = r),
          ∀ t : Fin r → Bool,
            let short : Fin r₀ → Bool := fun i => t (Fin.cast h (Fin.castAdd padding i))
            let e := decodeOutput (count (input ++ List.ofFn short))
            let z := decodeOutput (run (encodeInstance A k s ++ List.ofFn t))
            if wordCount B 1 = 0 then z = 0 else |z - e ^ (1 / (m : ℝ))| ≤ 1 / (2 * (k : ℝ))

theorem main : H1 → H2 → OMA.R_mo_199797_R1.H1 := by
  classical
  intro hcount hwrap
  obtain ⟨count, countBits, htime, hgood⟩ := hcount
  obtain ⟨run, randomBits, hruntime, hrun⟩ := hwrap count countBits htime
  refine ⟨run, randomBits, hruntime, ?_⟩
  intro A k s ha hk hs
  let u := fun p : Fin A.stateCount =>
    (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
    (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
  let B : InputNFA :=
    { stateCount := A.stateCount
      alphabetSize := A.alphabetSize
      initial := fun p => decide (u p)
      final := fun p => decide (u p)
      transition := fun p a q => decide (A.transition p a q = true ∧
        ∃ w, Nonempty (A.toNFA.Path q p w)) }
  let m := 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))
  let input := encodeInstance B m s
  let r₀ := countBits.eval input.length
  let r := randomBits.eval (encodeInstance A k s).length
  have hm : 0 < m := by
    have : 0 < k := by omega
    dsimp [m]
    positivity
  obtain ⟨good, hcard, hcounted⟩ := hgood B m s ha hm hs
  obtain ⟨padding, h, hw⟩ := hrun A k s ha hk hs
  obtain ⟨full, hfull, hprefix⟩ := lift_tapes h good
  let e (t : Fin r → Bool) :=
    decodeOutput (count (input ++ List.ofFn (fun i => t (Fin.cast h (Fin.castAdd padding i)))))
  refine ⟨full, e, ?_, ?_⟩
  · calc
      (2 ^ s - 1) * 2 ^ r = (2 ^ s - 1) * 2 ^ (r₀ + padding) :=
        congrArg (fun n : ℕ => (2 ^ s - 1) * 2 ^ n) h.symm
      _ = ((2 ^ s - 1) * 2 ^ r₀) * 2 ^ padding := by
        rw [pow_add, Nat.mul_assoc]
      _ ≤ (2 ^ s * good.card) * 2 ^ padding := Nat.mul_le_mul_right _ hcard
      _ = 2 ^ s * full.card := by rw [hfull, Nat.mul_assoc]
  · intro t ht
    have hcounted' := hcounted _ (hprefix t ht)
    have hwrapped := hw t
    change (if wordCount B 1 = 0 then _ else _) at hwrapped ⊢
    split_ifs at hwrapped ⊢
    · exact hwrapped
    · exact ⟨hcounted'.1, hcounted'.2, hwrapped⟩

end OMA.R_mo_199797_R1_H1_R1
