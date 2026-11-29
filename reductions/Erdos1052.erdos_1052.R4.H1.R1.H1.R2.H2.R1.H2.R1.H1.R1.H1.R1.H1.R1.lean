import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- Chains with distinct three-free parts as well as distinct valuations. -/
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
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x) → Set.InjOn (fun d : ℕ => d.factorization 3) (↑T : Set ℕ) →
    Set.InjOn (fun d : ℕ => ordCompl[3] d) (↑T : Set ℕ) → T.card ≤ C

/-- Chains in a single tower of powers of three times a fixed base. -/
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
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x) → Set.InjOn (fun d : ℕ => d.factorization 3) (↑T : Set ℕ) →
    ∀ u : ℕ, (∀ d ∈ T, ordCompl[3] d = u) → T.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs T hT hc hi
  let v := fun d : ℕ => ordCompl[3] d
  have layers : (T.image v).card ≤ A := by
    choose f hf using fun r (hr : r ∈ T.image v) => Finset.mem_image.mp hr
    let U := (T.image v).attach.image (fun r => f r.val r.property)
    have sub : U ⊆ T := by
      intro d hd
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
      exact (hf _ r.property).1
    have section_eq (r : {r // r ∈ T.image v}) : v (f r.val r.property) = r.val :=
      (hf _ r.property).2
    have inj : Set.InjOn v (↑U : Set ℕ) := by
      intro x hx y hy hxy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      have hrs : r = s := Subtype.ext ((section_eq r).symm.trans (hxy.trans (section_eq s)))
      subst s
      rfl
    have im : T.image v ⊆ U.image v := by
      intro r hr
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨⟨r, hr⟩, by simp, rfl⟩, (hf r hr).2⟩
    exact (Finset.card_le_card im).trans (Finset.card_image_le.trans
      (hA n q hn ha hq hne hv hs U (sub.trans hT)
        (fun x hx y hy => hc x (sub hx) y (sub hy)) (hi.mono sub) inj))
  apply (Finset.card_le_mul_card_image T B (fun r _ => ?_)).trans (Nat.mul_le_mul_left B layers)
  refine hB n q hn ha hq hne hv hs _ ((Finset.filter_subset _ _).trans hT) ?_ ?_ r ?_
  · intro x hx y hy
    exact hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  · exact hi.mono (Finset.filter_subset _ _)
  · exact fun x hx => Finset.mem_filter.mp hx |>.2

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
