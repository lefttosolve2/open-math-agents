import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1.H1 := by
  rintro ⟨c, r, -, hr, hN, hcond⟩
  have key : ∀ b : Bool, ∃ f : ℕ → ℕ, (∀ i, c (f i) = b) ∧ (∀ x, c x = b → ∃ i, f i = x) ∧
      StrictMono (fun i => r (f i)) := by
    intro b
    classical
    let p : ℕ → Prop := fun n => ∃ x, c x = b ∧ r x = n
    have hS : (setOf p).Infinite := by
      have hinf : {x | c x = b}.Infinite := by
        apply Set.infinite_of_forall_exists_gt
        intro a
        cases b
        · obtain ⟨x, hx, hc⟩ := (hN (a + 1)).1
          exact ⟨x, hc, by omega⟩
        · obtain ⟨x, hx, hc⟩ := (hN (a + 1)).2
          exact ⟨x, hc, by omega⟩
      have he : setOf p = r '' {x | c x = b} := by
        ext n
        exact Iff.rfl
      rw [he]
      exact hinf.image hr.injOn
    have hmem : ∀ i, ∃ x, c x = b ∧ r x = Nat.nth p i := fun i => Nat.nth_mem_of_infinite hS i
    choose f hf using hmem
    refine ⟨f, fun i => (hf i).1, ?_, ?_⟩
    · intro x hx
      have hp : p (r x) := ⟨x, hx, rfl⟩
      refine ⟨Nat.count p (r x), hr ?_⟩
      rw [(hf _).2, Nat.nth_count hp]
    · intro i j hij
      show r (f i) < r (f j)
      rw [(hf i).2, (hf j).2]
      exact Nat.nth_strictMono hS hij
  have apfree : ∀ (b : Bool) (f : ℕ → ℕ), (∀ i, c (f i) = b) → StrictMono (fun i => r (f i)) →
      ∀ i j k : ℕ, i < j → j < k → f i + f k ≠ 2 * f j := by
    intro b f hc hmono i j k hij hjk heq
    have h1 : r (f i) < r (f j) := hmono hij
    have h2 : r (f j) < r (f k) := hmono hjk
    have ci := hc i
    have cj := hc j
    have ck := hc k
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · obtain ⟨d, hd⟩ : ∃ d, f j = f i + d := ⟨f j - f i, by omega⟩
      have hk : f k = f i + 2 * d := by omega
      have := hcond (f i) d (by omega) (by rw [← hd, ci, cj]) (by rw [← hd, ← hk, cj, ck])
      exact this.1 ⟨by rw [← hd]; exact h1, by rw [← hd, ← hk]; exact h2⟩
    · rw [h] at h1
      exact lt_irrefl _ h1
    · obtain ⟨d, hd⟩ : ∃ d, f j = f k + d := ⟨f j - f k, by omega⟩
      have hi : f i = f k + 2 * d := by omega
      have := hcond (f k) d (by omega) (by rw [← hd, ck, cj]) (by rw [← hd, ← hi, cj, ci])
      exact this.2 ⟨by rw [← hd, ← hi]; exact h1, by rw [← hd]; exact h2⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := key false
  obtain ⟨v, hv1, hv2, hv3⟩ := key true
  refine ⟨u, v, fun a b h => hu3.injective (congrArg r h), fun a b h => hv3.injective (congrArg r h),
    ?_, apfree false u hu1 hu3, apfree true v hv1 hv3⟩
  intro x
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    have := hv1 j
    rw [hj, hu1 i] at this
    exact absurd this (by decide)
  · intro h
    cases hcx : c x
    · exact hu2 x hcx
    · exact absurd (hv2 x hcx) h
