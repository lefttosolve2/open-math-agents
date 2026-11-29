import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

/-!
Every prime of `S` is odd and at least 3. A child `y ∣ 1 + x` of `x` is odd while `1 + x` is
even, so `y ≤ x`; walking down the path never increases the prime, and `t ∣ 2 ^ a + 1`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H2 := by
  intro c hc hcore a S b u ha hcard hsubset hprimeAll edge sole t ht htdvd q hq hpath
  have h3 x (hx : x ∈ S) : 3 ≤ x := (mem_Icc.1 (hsubset hx)).1
  have ho x (hx : x ∈ S) : x % 2 = 1 :=
    Nat.odd_iff.1 ((hprimeAll x hx).1.odd_of_ne_two (by have := h3 x hx; omega))
  have key : ∀ {r}, Relation.ReflTransGen sole t r → r ∈ S ∧ r ≤ t := by
    intro r hp
    induction hp with
    | refl => exact ⟨ht, le_rfl⟩
    | tail _ hs ih =>
      have := Nat.le_of_dvd (by omega) hs.1.2
      have := ho _ ih.1
      have := ho _ hs.1.1
      exact ⟨hs.1.1, by omega⟩
  have := key hpath
  exact ⟨h3 _ this.1, this.2, Nat.le_of_dvd (by positivity) htdvd⟩
