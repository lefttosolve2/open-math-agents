import OMAStatements.S_mo_448180

/-!
Independent finite kernel verification for the exact 1≤n≤6 target.
Known Niven/de Bruijn result recalled by Richard Stanley, MathOverflow448180:
https://mathoverflow.net/questions/448180 (CC BY-SA).
Formal statement: @zarnab222-dev. No general product-of-chains claim is made.
-/

namespace D8Descent
open OMA.S_mo_448180

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert1 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (1-1)).powerset},
    beta 1 S.val ≤ beta 1 ((Finset.Icc 1 (1-1)).filter Odd) ∧
      beta 1 S.val ≤ beta 1 ((Finset.Icc 1 (1-1)).filter Even) := by
  have ho : beta 1 ((Finset.Icc 1 (1-1)).filter Odd) = 1 := by decide +kernel
  have he : beta 1 ((Finset.Icc 1 (1-1)).filter Even) = 1 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (1-1)).powerset}, beta 1 S.val ≤ 1 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert2 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (2-1)).powerset},
    beta 2 S.val ≤ beta 2 ((Finset.Icc 1 (2-1)).filter Odd) ∧
      beta 2 S.val ≤ beta 2 ((Finset.Icc 1 (2-1)).filter Even) := by
  have ho : beta 2 ((Finset.Icc 1 (2-1)).filter Odd) = 1 := by decide +kernel
  have he : beta 2 ((Finset.Icc 1 (2-1)).filter Even) = 1 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (2-1)).powerset}, beta 2 S.val ≤ 1 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert3 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (3-1)).powerset},
    beta 3 S.val ≤ beta 3 ((Finset.Icc 1 (3-1)).filter Odd) ∧
      beta 3 S.val ≤ beta 3 ((Finset.Icc 1 (3-1)).filter Even) := by
  have ho : beta 3 ((Finset.Icc 1 (3-1)).filter Odd) = 2 := by decide +kernel
  have he : beta 3 ((Finset.Icc 1 (3-1)).filter Even) = 2 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (3-1)).powerset}, beta 3 S.val ≤ 2 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert4 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (4-1)).powerset},
    beta 4 S.val ≤ beta 4 ((Finset.Icc 1 (4-1)).filter Odd) ∧
      beta 4 S.val ≤ beta 4 ((Finset.Icc 1 (4-1)).filter Even) := by
  have ho : beta 4 ((Finset.Icc 1 (4-1)).filter Odd) = 5 := by decide +kernel
  have he : beta 4 ((Finset.Icc 1 (4-1)).filter Even) = 5 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (4-1)).powerset}, beta 4 S.val ≤ 5 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert5 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (5-1)).powerset},
    beta 5 S.val ≤ beta 5 ((Finset.Icc 1 (5-1)).filter Odd) ∧
      beta 5 S.val ≤ beta 5 ((Finset.Icc 1 (5-1)).filter Even) := by
  have ho : beta 5 ((Finset.Icc 1 (5-1)).filter Odd) = 16 := by decide +kernel
  have he : beta 5 ((Finset.Icc 1 (5-1)).filter Even) = 16 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (5-1)).powerset}, beta 5 S.val ≤ 16 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert6 : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (6-1)).powerset},
    beta 6 S.val ≤ beta 6 ((Finset.Icc 1 (6-1)).filter Odd) ∧
      beta 6 S.val ≤ beta 6 ((Finset.Icc 1 (6-1)).filter Even) := by
  have ho : beta 6 ((Finset.Icc 1 (6-1)).filter Odd) = 61 := by decide +kernel
  have he : beta 6 ((Finset.Icc 1 (6-1)).filter Even) = 61 := by decide +kernel
  have hb : ∀ S : {S : Finset ℕ // S ∈ (Finset.Icc 1 (6-1)).powerset}, beta 6 S.val ≤ 61 := by
    intro S
    fin_cases S <;> decide +kernel
  intro S
  rw [ho,he]
  exact ⟨hb S,hb S⟩

end D8Descent

open OMA.S_mo_448180

theorem OMA.solution : type_of% @OMA.S_mo_448180.main := by
  intro n hn S hS
  obtain ⟨h1,h6⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact D8Descent.cert1 ⟨S,hS⟩
  · exact D8Descent.cert2 ⟨S,hS⟩
  · exact D8Descent.cert3 ⟨S,hS⟩
  · exact D8Descent.cert4 ⟨S,hS⟩
  · exact D8Descent.cert5 ⟨S,hS⟩
  · exact D8Descent.cert6 ⟨S,hS⟩

