import OMAStatements.S_mo_77855
import Mathlib

namespace OMA.P_mo_77855
open OMA.S_mo_77855

theorem aux_ge (x : ℕ) : ∀ (k : ℕ) (r : (j : ℕ) → j < k → ℕ) (j : ℕ) (hj : j < k),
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

theorem mem_lt {y x : ℕ} (h : memHF y x = true) : y < x :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.ge_two_pow_of_testBit h)

theorem rank_mono (y x : ℕ) (h : memHF y x = true) : rankHF y < rankHF x := by
  have := aux_ge x x (fun j _ => rankHF j) y (mem_lt h) h
  have e : rankHF x = rankHFAux x x (fun j _ => rankHF j) := by rw [rankHF]
  omega

theorem rank_bound : ∀ r x : ℕ, rankHF x ≤ r → x < rankBound r := by
  intro r
  induction r with
  | zero =>
    intro x hx
    have : x = 0 := Nat.zero_of_testBit_eq_false (fun i => by
      by_contra hc
      have := rank_mono i x (by simpa [memHF] using hc)
      omega)
    simp [this, rankBound]
  | succ r ih =>
    intro x hx
    simp only [rankBound]
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_contra hc
    have h1 := rank_mono i x (by simpa [memHF] using hc)
    have := ih i (by omega)
    omega

theorem p2 (bSet : Nat) (C : Nat → Prop) (f : Nat → Nat)
    (hC : ∀ a : Nat, C a → memHF (f a) bSet = true) :
    (isSmall C ↔ ∀ b : Nat, memHF b bSet = true → isSmall (fun a => C a ∧ f a = b)) := by
  constructor
  · rintro ⟨N, hN⟩ b _
    exact ⟨N, fun a ha => hN a ha.1⟩
  · intro H
    have key : ∀ b, ∃ N, memHF b bSet = true → ∀ a, C a ∧ f a = b → a < N := by
      intro b
      by_cases hb : memHF b bSet = true
      · obtain ⟨N, hN⟩ := H b hb; exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose N hN using key
    refine ⟨∑ b ∈ Finset.range bSet, N b, fun a ha => ?_⟩
    have hm := hC a ha
    have h1 := hN (f a) hm a ⟨ha, rfl⟩
    have h2 : N (f a) ≤ ∑ b ∈ Finset.range bSet, N b :=
      Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (mem_lt hm))
    omega

theorem p3 : ((∀ P : Prop, P ∨ ¬ P) ↔
      ∀ (A B : Nat → Prop) (f : Nat → Nat),
        (∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b) →
        (∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b) ∧
        (∀ b : Nat, B b → isSmall (fun a => scottSub A f a ∧ f a = b))) := by
  classical
  refine ⟨fun _ A B f hs => ⟨?_, ?_⟩, fun _ P => Classical.em P⟩
  · intro b hb
    have ex : ∃ r, ∃ a, A a ∧ f a = b ∧ rankHF a = r := by
      obtain ⟨a, ha, hfa⟩ := hs b hb; exact ⟨_, a, ha, hfa, rfl⟩
    obtain ⟨a, ha, hfa, hr⟩ := Nat.find_spec ex
    refine ⟨a, ⟨ha, fun a' ha' hf' => ?_⟩, hfa⟩
    rw [hr]
    exact Nat.find_min' ex ⟨a', ha', hf'.trans hfa, rfl⟩
  · intro b _
    by_cases hne : ∃ a0, scottSub A f a0 ∧ f a0 = b
    · obtain ⟨a0, ⟨hA0, _⟩, hf0⟩ := hne
      refine ⟨rankBound (rankHF a0), fun a ⟨⟨_, hmin⟩, hfa⟩ => ?_⟩
      exact rank_bound _ _ (hmin a0 hA0 (hf0.trans hfa.symm))
    · push Not at hne
      exact ⟨0, fun a ha => absurd ha.2 (hne a ha.1)⟩

theorem p4 : ∃ (A_K B_K : Bool → Nat → Prop) (f : Nat → Nat),
      (∀ w w' a, kripkeLe w w' → A_K w a → A_K w' a) ∧
      (∀ w b, B_K w b → ∃ a, A_K w a ∧ f a = b) ∧
      B_K false 0 ∧
      ∀ a : Nat, ¬ scottKripke A_K f false a := by
  refine ⟨fun w a => a = 1 ∨ (w = true ∧ a = 0), fun _ b => b = 0, fun _ => 0, ?_, ?_, rfl, ?_⟩
  · intro w w' a hw ha
    rcases hw with rfl | rfl <;> rcases ha with h | ⟨h1, h2⟩ <;> simp_all
  · intro w b hb; exact ⟨1, Or.inl rfl, hb.symm⟩
  · rintro a ⟨ha, hmin⟩
    rcases ha with rfl | ⟨h, _⟩
    · have := hmin true (Or.inr rfl) 0 (Or.inr ⟨rfl, rfl⟩) rfl
      have := rank_mono 0 1 (by decide)
      omega
    · exact absurd h (by decide)

end OMA.P_mo_77855

open OMA.S_mo_77855 OMA.P_mo_77855 in
/-- Rank monotonicity via the auxiliary fold, binary-length bounds via testBit, Scott's trick via Nat.find, and an explicit 2-world Kripke model. -/
theorem OMA.solution : type_of% @OMA.S_mo_77855.main :=
  ⟨⟨rank_mono, rank_bound⟩, fun bSet C f hC => p2 bSet C f hC, p3, p4,
    fun z h => by have := h (z - 1); omega⟩
