import OMAStatements.S_mo_77855
import Mathlib

namespace OMA.W2652
open OMA.S_mo_77855

theorem auxA (x : Nat) : ∀ (k : Nat) (r : (j : Nat) → j < k → Nat) (j : Nat) (hj : j < k),
    memHF j x = true → r j hj + 1 ≤ rankHFAux x k r := by
  intro k
  induction k with
  | zero => intro r j hj; omega
  | succ k ih =>
    intro r j hj hm
    simp only [rankHFAux]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have := ih (fun i hi => r i (Nat.lt_succ_of_lt hi)) j h hm
      split_ifs
      · exact le_trans this (Nat.le_max_left _ _)
      · exact this
    · subst h
      rw [if_pos hm]
      exact Nat.le_max_right _ _

theorem mem_lt (y x : Nat) (h : memHF y x = true) : y < x := by
  unfold memHF at h
  have h1 : 2 ^ y ≤ x := Nat.ge_two_pow_of_testBit h
  have h2 : y < 2 ^ y := Nat.lt_two_pow_self
  omega

theorem rank_lt (y x : Nat) (h : memHF y x = true) : rankHF y < rankHF x := by
  have hlt := mem_lt y x h
  rw [rankHF.eq_1 x]
  exact auxA x x (fun j _ => rankHF j) y hlt h

theorem rank_bound : ∀ r x : Nat, rankHF x ≤ r → x < rankBound r := by
  intro r
  induction r with
  | zero =>
    intro x hx
    show x < 1
    have : x < 2 ^ 0 := by
      apply Nat.lt_pow_two_of_testBit
      intro i _
      by_contra hc
      have hm : memHF i x = true := by simpa [memHF] using hc
      have := rank_lt i x hm
      omega
    simpa using this
  | succ r ih =>
    intro x hx
    show x < 2 ^ rankBound r
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_contra hc
    have hm : memHF i x = true := by simpa [memHF] using hc
    have h1 := rank_lt i x hm
    have h2 := ih i (by omega)
    omega

theorem part2 (bSet : Nat) (C : Nat → Prop) (f : Nat → Nat)
    (hC : ∀ a : Nat, C a → memHF (f a) bSet = true) :
    (isSmall C ↔ ∀ b : Nat, memHF b bSet = true → isSmall (fun a => C a ∧ f a = b)) := by
  constructor
  · rintro ⟨N, hN⟩ b _
    exact ⟨N, fun a ha => hN a ha.1⟩
  · intro h
    have key : ∀ K : Nat, ∃ N : Nat, ∀ a : Nat, C a → f a < K → a < N := by
      intro K
      induction K with
      | zero => exact ⟨0, fun a _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
      | succ K ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases hK : memHF K bSet = true
        · obtain ⟨N', hN'⟩ := h K hK
          refine ⟨max N N', fun a ha hlt => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
          · exact lt_of_lt_of_le (hN a ha h1) (le_max_left _ _)
          · exact lt_of_lt_of_le (hN' a ⟨ha, h1⟩) (le_max_right _ _)
        · refine ⟨N, fun a ha hlt => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
          · exact hN a ha h1
          · exact absurd (h1 ▸ hC a ha) hK
    obtain ⟨N, hN⟩ := key bSet
    exact ⟨N, fun a ha => hN a ha (mem_lt _ _ (hC a ha))⟩

theorem part3 (A B : Nat → Prop) (f : Nat → Nat)
    (hs : ∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b) :
    (∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b) ∧
    (∀ b : Nat, B b → isSmall (fun a => scottSub A f a ∧ f a = b)) := by
  have ex : ∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b := by
    intro b hb
    classical
    have hne : ∃ m : Nat, ∃ a : Nat, A a ∧ f a = b ∧ rankHF a = m := by
      obtain ⟨a, ha, hf⟩ := hs b hb
      exact ⟨_, a, ha, hf, rfl⟩
    obtain ⟨a, ha, hf, hr⟩ := Nat.find_spec hne
    refine ⟨a, ⟨ha, fun a' ha' hf' => ?_⟩, hf⟩
    rw [hr]
    exact Nat.find_min' hne ⟨a', ha', hf'.trans hf, rfl⟩
  refine ⟨ex, fun b hb => ?_⟩
  obtain ⟨a0, h0, hf0⟩ := ex b hb
  refine ⟨rankBound (rankHF a0), fun a ha => ?_⟩
  apply rank_bound
  exact ha.1.2 a0 h0.1 (hf0.trans ha.2.symm)

end OMA.W2652

open OMA.S_mo_77855 in
theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  refine ⟨⟨OMA.W2652.rank_lt, OMA.W2652.rank_bound⟩, OMA.W2652.part2,
    ⟨fun _ => OMA.W2652.part3, fun _ P => Classical.em P⟩, ?_, ?_⟩
  · refine ⟨fun w a => a = 1 ∨ (w = true ∧ a = 0), fun _ b => b = 0, fun _ => 0, ?_, ?_, rfl, ?_⟩
    · rintro w w' a hle (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · rcases hle with h | h
        · rw [h] at h1; exact absurd h1 (by decide)
        · exact Or.inr ⟨h, h2⟩
    · intro w b hb
      exact ⟨1, Or.inl rfl, hb.symm⟩
    · rintro a ⟨ha, hmin⟩
      rcases ha with ha | ⟨ha, _⟩
      · subst ha
        have h1 := hmin true (Or.inr rfl) 0 (Or.inr ⟨rfl, rfl⟩) rfl
        have h2 := OMA.W2652.rank_lt 0 1 (by decide)
        omega
      · exact absurd ha (by decide)
  · intro z h
    have := h (z - 1)
    omega
