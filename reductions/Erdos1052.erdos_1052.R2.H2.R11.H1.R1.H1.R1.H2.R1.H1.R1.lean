import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

-- Every reachable prime admits a path of uniformly bounded length.
def H1 : Prop :=
  ∃ d : ℕ, ∀ a : ℕ,
    let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p
    let C := (Finset.Icc 5 (2 ^ a + 1)).filter reach
    let L := fun n : ℕ => Nat.rec (motive := fun _ => ℕ → Prop)
      (fun t => t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1)
      (fun _ prev r => ∃ q, prev q ∧ r.Prime ∧ 3 < r ∧ r ∣ q + 1) n
    ((a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ)) ∨
     (a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
      ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8)) →
    14 ≤ a → (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ C, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ C, p) → ∀ p ∈ C, ∃ n ≤ d, L n p

-- At each fixed depth the number of distinct path endpoints is uniformly bounded.
def H2 : Prop :=
  ∀ n : ℕ, ∃ b : ℕ, ∀ a : ℕ,
    let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p
    let C := (Finset.Icc 5 (2 ^ a + 1)).filter reach
    let L := fun n : ℕ => Nat.rec (motive := fun _ => ℕ → Prop)
      (fun t => t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1)
      (fun _ prev r => ∃ q, prev q ∧ r.Prime ∧ 3 < r ∧ r ∣ q + 1) n
    ((a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ)) ∨
     (a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
      ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8)) →
    14 ≤ a → (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ C, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ C, p) → (@Finset.filter ℕ (L n) (fun p => Classical.propDecidable (L n p)) C).card ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨d, hd⟩ hw
  choose b hb using hw
  refine ⟨∑ n ∈ Finset.range (d + 1), b n, ?_⟩
  intro a
  dsimp only
  intro hs ha hg he
  let L := fun n : ℕ => Nat.rec (motive := fun _ => ℕ → Prop)
    (fun t => t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1)
    (fun _ prev r => ∃ q, prev q ∧ r.Prime ∧ 3 < r ∧ r ∣ q + 1) n
  let C := (Finset.Icc 5 (2 ^ a + 1)).filter (fun p => ∃ t : ℕ,
    t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
    Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p)
  change C.card ≤ _
  let levels := Finset.range (d + 1)
  have cover : C ⊆ levels.biUnion (fun n => @Finset.filter ℕ (L n) (fun p => Classical.propDecidable (L n p)) C) := by
    intro p hp
    obtain ⟨n, hn, hnp⟩ := hd a hs ha hg he p hp
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
      by simpa only [Finset.mem_filter] using And.intro hp hnp⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun n _ => hb n a hs ha hg he))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R1_H2_R1_H1_R1
