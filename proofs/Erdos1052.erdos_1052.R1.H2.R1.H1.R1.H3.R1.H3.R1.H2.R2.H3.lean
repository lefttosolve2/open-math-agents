import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2
import Mathlib

/-!
# Pre-verified proof of PR #41691 H3 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R2.H3`)
Layer bound for finite networks with strictly decreasing rank and unique predecessors:
`P.card ≤ (D + 1) * T.card`.
Credit: @DPS0340
-/

namespace Scratch41691H3

open Finset

theorem h3 :
    ∀ (P T : Finset ℕ) (R : ℕ → ℕ → Prop) (rank : ℕ → ℕ) (D : ℕ),
      (∀ p ∈ P, rank p ≤ D) →
      (∀ p ∈ P, p ∉ T → ∃ r ∈ P, R p r) →
      (∀ p ∈ P, ∀ r ∈ P, R p r → rank r < rank p) →
      (∀ p ∈ P, ∀ s ∈ P, ∀ r ∈ P, R p r → R s r → p = s) →
      P.card ≤ (D + 1) * T.card := by
  intro P T R rank D hrank hstep hdec huniq
  classical
  let nxt : ℕ → ℕ := fun p =>
    if h : p ∈ P ∧ p ∉ T then Classical.choose (hstep p h.1 h.2) else p
  have hnxt_spec : ∀ p ∈ P, p ∉ T → nxt p ∈ P ∧ R p (nxt p) := by
    intro p hp hnot
    have hcond : p ∈ P ∧ p ∉ T := ⟨hp, hnot⟩
    simp only [nxt, hcond]
    exact Classical.choose_spec (hstep p hp hnot)
  have hreach : ∀ k : ℕ, ∀ p ∈ P, rank p ≤ k →
      ∃ m ≤ k, nxt^[m] p ∈ P ∧ nxt^[m] p ∈ T ∧
        ∀ j < m, nxt^[j] p ∈ P ∧ nxt^[j] p ∉ T := by
    intro k
    induction k with
    | zero =>
      intro p hp hr0
      by_cases hT : p ∈ T
      · exact ⟨0, le_rfl, hp, hT, fun j hj => by omega⟩
      · obtain ⟨hrP, hR⟩ := hnxt_spec p hp hT
        have := hdec p hp (nxt p) hrP hR
        omega
    | succ k ih =>
      intro p hp hrk
      by_cases hT : p ∈ T
      · exact ⟨0, Nat.zero_le _, hp, hT, fun j hj => by omega⟩
      · obtain ⟨hrP, hR⟩ := hnxt_spec p hp hT
        have hlt : rank (nxt p) < rank p := hdec p hp (nxt p) hrP hR
        obtain ⟨m, hmle, hmP, hmT, hprev⟩ := ih (nxt p) hrP (by omega)
        refine ⟨m + 1, by omega, ?_, ?_, ?_⟩
        · simpa [Function.iterate_succ_apply] using hmP
        · simpa [Function.iterate_succ_apply] using hmT
        · intro j hj
          cases j with
          | zero => exact ⟨hp, hT⟩
          | succ j' =>
            simpa [Function.iterate_succ_apply] using hprev j' (by omega)
  have hex : ∀ p : ℕ, ∃ m : ℕ, p ∈ P →
      m ≤ D ∧ nxt^[m] p ∈ P ∧ nxt^[m] p ∈ T ∧
        ∀ j < m, nxt^[j] p ∈ P ∧ nxt^[j] p ∉ T := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨m, hmle, hmP, hmT, hprev⟩ := hreach D p hp (hrank p hp)
      exact ⟨m, fun _ => ⟨hmle, hmP, hmT, hprev⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose len hlen using hex
  have hlen_unique : ∀ p m₁ m₂ : ℕ,
      nxt^[m₁] p ∈ T → (∀ j < m₁, nxt^[j] p ∉ T) →
      nxt^[m₂] p ∈ T → (∀ j < m₂, nxt^[j] p ∉ T) → m₁ = m₂ := by
    intro p m₁ m₂ h1 hn1 h2 hn2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hn2 m₁ hlt h1
    · exact hn1 m₂ hgt h2
  have hkey_inj : ∀ k : ℕ, ∀ p ∈ P, ∀ q ∈ P,
      len p = k → len q = k → nxt^[k] p = nxt^[k] q → p = q := by
    intro k
    induction k with
    | zero =>
      intro p _ q _ _ _ heq
      simpa using heq
    | succ k ih =>
      intro p hp q hq hlp hlq heq
      have hsp := hlen p hp
      have hsq := hlen q hq
      have hp_notT : p ∉ T := by
        have := hsp.2.2.2 0 (by omega)
        simpa using this.2
      have hq_notT : q ∉ T := by
        have := hsq.2.2.2 0 (by omega)
        simpa using this.2
      obtain ⟨hnpP, hRp⟩ := hnxt_spec p hp hp_notT
      obtain ⟨hnqP, hRq⟩ := hnxt_spec q hq hq_notT
      have hsp' := hlen (nxt p) hnpP
      have hsq' := hlen (nxt q) hnqP
      have hlen_np : len (nxt p) = k := by
        apply hlen_unique (nxt p) (len (nxt p)) k hsp'.2.2.1 (fun j hj => (hsp'.2.2.2 j hj).2)
        · have := hsp.2.2.1
          rw [hlp, Function.iterate_succ_apply] at this
          exact this
        · intro j hj
          have := (hsp.2.2.2 (j + 1) (by omega)).2
          rwa [Function.iterate_succ_apply] at this
      have hlen_nq : len (nxt q) = k := by
        apply hlen_unique (nxt q) (len (nxt q)) k hsq'.2.2.1 (fun j hj => (hsq'.2.2.2 j hj).2)
        · have := hsq.2.2.1
          rw [hlq, Function.iterate_succ_apply] at this
          exact this
        · intro j hj
          have := (hsq.2.2.2 (j + 1) (by omega)).2
          rwa [Function.iterate_succ_apply] at this
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at heq
      have hnxt_eq : nxt p = nxt q := ih (nxt p) hnpP (nxt q) hnqP hlen_np hlen_nq heq
      exact huniq p hp q hq (nxt p) hnpP hRp (hnxt_eq ▸ hRq)
  let phi : ℕ → ℕ × ℕ := fun p => (len p, nxt^[len p] p)
  have hinj : Set.InjOn phi (P : Set ℕ) := by
    intro p hp q hq heq
    have h1 : len p = len q := congrArg Prod.fst heq
    have h2 : nxt^[len p] p = nxt^[len q] q := congrArg Prod.snd heq
    rw [← h1] at h2
    exact hkey_inj (len p) p hp q hq rfl h1.symm h2
  have himg : P.image phi ⊆ range (D + 1) ×ˢ T := by
    intro xy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxy
    have hsp := hlen p hp
    dsimp only [phi]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hsp.2.2.1⟩
  calc P.card = (P.image phi).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (range (D + 1) ×ˢ T).card := Finset.card_le_card himg
    _ = (D + 1) * T.card := by simp

end Scratch41691H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R2.H3 := Scratch41691H3.h3
