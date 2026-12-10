import OMAReductions.R_oeis_a299924_R1

/-!
A sufficient binary quadratic condition for two representations in A299924.
The ordered triples (u+v,u,u+2v) and (u,u+2v,u+v) have equal norm and
equal weighted sum. A closed subfamily below gives two witnesses for
infinitely many odd arguments. The remaining cases retain Sun's conditions.
-/

namespace OMA.R_oeis_a299924_R1_H3_R1
open OMA.S_oeis_a299924

private theorem coordinate_bound {x n : ℕ} (h : x^2 ≤ n^2) : x ≤ n :=
  le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le n) h

theorem two_of_cyclic {n : ℕ} (hc : ∃ u v w : ℕ, 0 < v ∧ IsPow4 (6*u+7*v) ∧
    3*u^2 + 6*u*v + 5*v^2 + w^2 = n^2) : 2 ≤ a n := by
  classical
  obtain ⟨u,v,w,hv,hp,hn⟩ := hc
  let x := u+v
  let y := u
  let z := u+2*v
  have hs : x^2+y^2+z^2+w^2 = n^2 := by
    dsimp [x,y,z]
    rw [← hn]
    ring
  have hb : x < n+1 ∧ y < n+1 ∧ z < n+1 ∧ w < n+1 := by
    have h₁ : x^2 ≤ n^2 := by omega
    have h₂ : y^2 ≤ n^2 := by omega
    have h₃ : z^2 ≤ n^2 := by omega
    have h₄ : w^2 ≤ n^2 := by omega
    exact ⟨Nat.lt_succ_of_le (coordinate_bound h₁), Nat.lt_succ_of_le (coordinate_bound h₂),
           Nat.lt_succ_of_le (coordinate_bound h₃), Nat.lt_succ_of_le (coordinate_bound h₄)⟩
  unfold a
  apply Finset.one_lt_card.mpr
  refine ⟨(x,y,z,w), ?_, (y,z,x,w), ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, hs, ?_⟩
    · simpa only [Finset.mem_product, Finset.mem_range] using hb
    · change IsPow4 (x + 2*y + 3*z)
      have he : x + 2*y + 3*z = 6*u + 7*v := by dsimp [x,y,z]; ring
      exact he.symm ▸ hp
  · apply Finset.mem_filter.mpr
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hb.2.1, hb.2.2.1, hb.1, hb.2.2.2⟩
    · change y^2+z^2+x^2+w^2 = n^2
      rw [← hs]
      ring
    · change IsPow4 (y + 2*z + 3*x)
      have he : y + 2*z + 3*x = 6*u + 7*v := by dsimp [x,y,z]; ring
      exact he.symm ▸ hp
  · intro h
    have e : x = y := congrArg Prod.fst h
    dsimp [x,y] at e
    omega

lemma parameters (t : ℕ) : ∃ u : ℕ, t ≤ u ∧ 6*u+28 = 4^(t+3) := by
  induction t with
  | zero => exact ⟨6, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨4*u+14, by omega, ?_⟩
    calc
      6*(4*u+14)+28 = (6*u+28)*4 := by ring
      _ = 4^((t+1)+3) := by
        rw [he]
        exact (pow_succ (4 : ℕ) (t+3)).symm

theorem oddArgument_two (t : ℕ) : ∃ n : ℕ, t ≤ n ∧ n % 4 = 1 ∧ 2 ≤ a n := by
  obtain ⟨u,hu,he⟩ := parameters t
  refine ⟨12*u^2 + 96*u + 321, by omega, by omega, two_of_cyclic ?_⟩
  refine ⟨4*u,16,12*u^2+96*u+319,by decide,⟨t+4,?_⟩,?_⟩
  · calc
      6*(4*u)+7*16 = (6*u+28)*4 := by ring
      _ = 4^(t+4) := by
        rw [he]
        exact (pow_succ (4 : ℕ) (t+3)).symm
  · ring

def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → n ∉ ({1,2,3,4,7,11,13,14,17,44,49,61,68} : Finset ℕ) → ¬ (∃ u v w : ℕ, 0 < v ∧ IsPow4 (6*u+7*v) ∧
    3*u^2 + 6*u*v + 5*v^2 + w^2 = n^2) → 2 ≤ a n

def H2 : Prop := ∀ n : ℕ, 0 < n → Even n → ¬ 8 ∣ n →
  n ∉ ({1,2,3,4,7,11,13,14,17,44,49,61,68} : Finset ℕ) → ¬ (∃ u v w : ℕ, 0 < v ∧ IsPow4 (6*u+7*v) ∧
    3*u^2 + 6*u*v + 5*v^2 + w^2 = n^2) → 2 ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a299924_R1.H3 := by
  intro ho he n hn h8 hne
  by_cases hc : ∃ u v w : ℕ, 0 < v ∧ IsPow4 (6*u+7*v) ∧
    3*u^2 + 6*u*v + 5*v^2 + w^2 = n^2
  · exact two_of_cyclic hc
  · rcases Nat.even_or_odd n with h | h
    · exact he n hn h h8 hne hc
    · exact ho n hn h hne hc

end OMA.R_oeis_a299924_R1_H3_R1