import OMAStatements.S_mo_444961
import Mathlib

namespace OMA.P_mo_444961
open OMA.S_mo_444961

theorem bits_below (P : ℕ → Prop) [DecidablePred P] :
    ∀ K, ∃ y : ℕ, ∀ i, Nat.testBit y i = true ↔ (i < K ∧ P i) := by
  intro K
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨y, hy⟩ := ih
    by_cases hK : P K
    · refine ⟨y ||| 2 ^ K, fun i => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hy]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · simp at h; subst h; exact ⟨by omega, hK⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact Or.inl ⟨h, h2⟩
        · right; simp [h]
    · refine ⟨y, fun i => ?_⟩
      rw [hy]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact ⟨h, h2⟩
        · subst h; exact absurd h2 hK

/-- A number whose bits below `K` are exactly `P`, with bit `K` set (so it exceeds every `i < K`). -/
theorem bits (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ∃ x : ℕ, K < x ∧ ∀ i, i < K → (Nat.testBit x i = true ↔ P i) := by
  obtain ⟨y, hy⟩ := bits_below P K
  refine ⟨y ||| 2 ^ K, ?_, fun i hi => ?_⟩
  · have : Nat.testBit (y ||| 2 ^ K) K = true := by simp
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit this)
  · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hy]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨_, h⟩ | h); exact h; omega
    · intro h; exact Or.inl ⟨hi, h⟩

theorem edge_big {x a : ℕ} (h : a < x) : radoEdge x a ↔ Nat.testBit x a = true := by
  unfold radoEdge
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩); omega; exact h2
  · intro h2; exact Or.inr ⟨h, h2⟩

theorem extension (A B : List Nat) (hAB : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  classical
  let K := (A ++ B).sum + 1
  have hK : ∀ i ∈ A ++ B, i < K := fun i hi => by
    have := List.le_sum_of_mem hi; omega
  obtain ⟨x, hx, hb⟩ := bits (fun i => i ∈ A) K
  refine ⟨x, fun a ha => ?_, fun b hb' => ?_⟩
  · have := hK a (List.mem_append_left _ ha)
    rw [edge_big (by omega), hb a this]; exact ha
  · have := hK b (List.mem_append_right _ hb')
    rw [edge_big (by omega), hb b this]
    intro hbA; exact hAB b hbA hb'

/-- Swapping a pair of large equal-type vertices preserves all formulas over `M`. -/
theorem swap_eval (M : List Nat) (a b : Nat) (ha : ∀ m ∈ M, m < a) (hb : ∀ m ∈ M, m < b)
    (hma : ∀ m ∈ M, Nat.testBit a m = Nat.testBit b m) :
    ∀ θ : GraphFormula2, paramsIn M θ → (evalFormula2 θ (a, b) ↔ evalFormula2 θ (b, a)) := by
  have e : ∀ m ∈ M, (radoEdge a m ↔ radoEdge b m) := fun m hm => by
    rw [edge_big (ha m hm), edge_big (hb m hm), hma m hm]
  intro θ
  induction θ with
  | varEq => intro _; simp only [evalFormula2]; exact ⟨Eq.symm, Eq.symm⟩
  | varEdge =>
    intro _; simp only [evalFormula2, radoEdge]; tauto
  | eqParam1 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    have := ha m hm; have := hb m hm; constructor <;> intro h <;> omega
  | eqParam2 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]
    have := ha m hm; have := hb m hm; constructor <;> intro h <;> omega
  | edgeParam1 m => intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]; exact e m hm
  | edgeParam2 m =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]; exact (e m hm).symm
  | not φ ih => intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]; rw [ih hm]
  | and φ ψ ih1 ih2 =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]; rw [ih1 hm.1, ih2 hm.2]
  | or φ ψ ih1 ih2 =>
    intro hm; simp only [paramsIn] at hm; simp only [evalFormula2]; rw [ih1 hm.1, ih2 hm.2]

theorem p4 (M : List Nat) : ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂) := by
  let K := M.sum + 1
  have hK : ∀ m ∈ M, m < K := fun m hm => by have := List.le_sum_of_mem hm; omega
  have hlt : ∀ m ∈ M, m < 2 ^ K := fun m hm => lt_trans (hK m hm) Nat.lt_two_pow_self
  have hlt2 : ∀ m ∈ M, m < 2 ^ (K + 1) := fun m hm =>
    lt_trans (hlt m hm) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨(2 ^ K, 2 ^ (K + 1)), ?_, fun θ hθ hd => ⟨_, _, hd,
    (swap_eval M _ _ hlt hlt2 (fun m hm => ?_) θ hθ).mp hd, fun x ⟨h1, h2⟩ => h1.2 h2.1⟩⟩
  · simp only [ne_eq]; intro h
    have := Nat.pow_right_injective (le_refl 2) h; omega
  · rw [Nat.testBit_two_pow, Nat.testBit_two_pow]
    have := hK m hm
    simp only [decide_eq_decide]; omega

theorem p3 (seq : Nat → Nat × Nat) (hs : IsPairIndiscernible seq) (h0 : (seq 0).1 ≠ (seq 0).2)
    (I : List Nat) : ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i) := by
  obtain ⟨h1, h2⟩ := hs
  have disj : ∀ i j, (seq i).1 ≠ (seq j).2 := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have a1 := ((h1 i j 0 1 h one_pos).2.2.1).mp hij
      have a2 := ((h1 i j 0 2 h two_pos).2.2.1).mp hij
      have a3 := ((h1 1 2 0 1 one_lt_two one_pos).2.1).mp (a1.symm.trans a2)
      exact h0 (a1.trans a3.symm)
    · subst h; exact h0 ((h2 i 0).mp hij)
    · have a1 := ((h1 j i 0 1 h one_pos).2.2.2).mp hij.symm
      have a2 := ((h1 j i 0 2 h two_pos).2.2.2).mp hij.symm
      have a3 := ((h1 1 2 0 1 one_lt_two one_pos).1).mp (a1.symm.trans a2)
      exact h0 (a3.trans a1.symm)
  obtain ⟨x, hA, hB⟩ := extension (I.map fun i => (seq i).1) (I.map fun i => (seq i).2)
    (by
      intro a ha hb
      simp only [List.mem_map] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, hj⟩ := hb
      exact disj i j hj.symm)
  exact ⟨x, fun i hi => ⟨hA _ (List.mem_map_of_mem hi), hB _ (List.mem_map_of_mem hi)⟩⟩

end OMA.P_mo_444961

open OMA.S_mo_444961 OMA.P_mo_444961 in
/-- BIT-graph witnesses built bit by bit (extension, shattering), indiscernibility forces disjoint parameter sets, and two large symmetric vertices give the swap counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  classical
  refine ⟨fun u v => by unfold radoEdge; tauto, fun u h => by unfold radoEdge at h; omega,
    extension, ?_, p3, p4⟩
  intro n
  refine ⟨fun i => i.1, fun S => ?_⟩
  obtain ⟨b, hb, hbits⟩ := bits (fun i => ∃ h : i < n, S ⟨i, h⟩ = true) n
  refine ⟨b, fun i => ?_⟩
  have hi := i.2
  rw [show radoEdge i.1 b ↔ Nat.testBit b i.1 = true from by
    unfold radoEdge
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; omega
    · intro h; exact Or.inl ⟨by omega, h⟩, hbits _ hi]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
