import OMAStatements.S_mo_444961
import Mathlib

namespace OMA

open OMA.S_mo_444961

def lorF : List Nat → Nat → Nat
  | [], N => 2 ^ N
  | a :: A, N => lorF A N ||| 2 ^ a

theorem lorF_bit (A : List Nat) (N i : Nat) :
    Nat.testBit (lorF A N) i = true ↔ (i ∈ A ∨ i = N) := by
  induction A with
  | nil => simp [lorF, Nat.testBit_two_pow, eq_comm]
  | cons a A ih =>
    simp only [lorF, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h.symm)
    · rintro ((h | h) | h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)

theorem rado_symm (u v : Nat) : radoEdge u v ↔ radoEdge v u := by
  unfold radoEdge; tauto

theorem rado_ext (A B : List Nat) (hAB : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
  let N := (A ++ B).sum + 1
  have hlt : ∀ c ∈ A ++ B, c < N := fun c hc => Nat.lt_succ_of_le (List.le_sum_of_mem hc)
  refine ⟨lorF A N, ?_, ?_⟩
  · have hN : 2 ^ N ≤ lorF A N := Nat.ge_two_pow_of_testBit ((lorF_bit A N N).2 (Or.inr rfl))
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    intro a ha
    have : a < N := hlt a (List.mem_append_left _ ha)
    right
    exact ⟨by omega, (lorF_bit A N a).2 (Or.inl ha)⟩
  · have hN : 2 ^ N ≤ lorF A N := Nat.ge_two_pow_of_testBit ((lorF_bit A N N).2 (Or.inr rfl))
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    intro b hb
    have : b < N := hlt b (List.mem_append_right _ hb)
    rintro (⟨h1, _⟩ | ⟨_, h3⟩)
    · omega
    · rcases (lorF_bit A N b).1 h3 with h | h
      · exact hAB b h hb
      · omega

theorem no_edge_pow (k m : Nat) (hm : m < k) : ¬ radoEdge (2 ^ k) m := by
  have : k < 2 ^ k := Nat.lt_two_pow_self
  rintro (⟨h1, _⟩ | ⟨_, h3⟩)
  · omega
  · rw [Nat.testBit_two_pow] at h3
    simp at h3
    omega

theorem swap_lemma (M : List Nat) (a b : Nat)
    (ha : ∀ m ∈ M, a ≠ m ∧ ¬ radoEdge a m) (hb : ∀ m ∈ M, b ≠ m ∧ ¬ radoEdge b m) :
    ∀ θ : GraphFormula2, paramsIn M θ → (evalFormula2 θ (a, b) ↔ evalFormula2 θ (b, a)) := by
  intro θ
  induction θ with
  | varEq => intro _; simp only [evalFormula2]; exact eq_comm
  | varEdge => intro _; simp only [evalFormula2]; exact rado_symm a b
  | eqParam1 m =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    exact iff_of_false (ha m h).1 (hb m h).1
  | eqParam2 m =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    exact iff_of_false (hb m h).1 (ha m h).1
  | edgeParam1 m =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    exact iff_of_false (ha m h).2 (hb m h).2
  | edgeParam2 m =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    exact iff_of_false (hb m h).2 (ha m h).2
  | not φ ih =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    rw [ih h]
  | and φ ψ ih1 ih2 =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    rw [ih1 h.1, ih2 h.2]
  | or φ ψ ih1 ih2 =>
    intro h; simp only [paramsIn] at h; simp only [evalFormula2]
    rw [ih1 h.1, ih2 h.2]

theorem indisc_disj (seq : Nat → Nat × Nat) (hs : IsPairIndiscernible seq)
    (h0 : (seq 0).1 ≠ (seq 0).2) (i j : Nat) : (seq i).1 ≠ (seq j).2 := by
  obtain ⟨h1, h2⟩ := hs
  have hd : ∀ k, (seq k).1 ≠ (seq k).2 := fun k h => h0 ((h2 k 0).1 h)
  intro h
  rcases lt_trichotomy i j with hij | hij | hij
  · have e1 := ((h1 i j 0 1 hij (by omega)).2.2.1).1 h
    have e2 := ((h1 i j 0 2 hij (by omega)).2.2.1).1 h
    have e3 := ((h1 i j 1 2 hij (by omega)).2.2.1).1 h
    exact hd 1 (by rw [e3, ← e2, e1])
  · subst hij; exact hd i h
  · have e1 := ((h1 j i 0 1 hij (by omega)).2.2.2).1 h.symm
    have e2 := ((h1 j i 0 2 hij (by omega)).2.2.2).1 h.symm
    have e3 := ((h1 j i 1 2 hij (by omega)).2.2.2).1 h.symm
    exact hd 1 (by rw [← e1, e2, ← e3])

end OMA

open OMA OMA.S_mo_444961 in
theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨rado_symm, ?_, rado_ext, ?_, ?_, ?_⟩
  · intro u h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro n
    refine ⟨fun i => i.val, fun S => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := rado_ext (((List.finRange n).filter (fun i => S i)).map Fin.val)
      (((List.finRange n).filter (fun i => !S i)).map Fin.val) (by
        intro a ha hb
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha hb
        obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨j, hj, hji⟩ := hb
        have : j = i := Fin.ext hji
        subst this
        simp_all)
    refine ⟨x, fun i => ?_⟩
    rw [rado_symm]
    by_cases hS : S i = true
    · simp only [hS, iff_true]
      exact hx1 _ (by simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]; exact ⟨i, hS, rfl⟩)
    · rw [Bool.not_eq_true] at hS
      simp only [hS, Bool.false_eq_true, iff_false]
      exact hx2 _ (by simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]; exact ⟨i, by simp [hS], rfl⟩)
  · intro seq hs h0 I
    obtain ⟨x, hx1, hx2⟩ := rado_ext (I.map (fun i => (seq i).1)) (I.map (fun i => (seq i).2)) (by
      intro a ha hb
      simp only [List.mem_map] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, hj⟩ := hb
      exact indisc_disj seq hs h0 i j hj.symm)
    exact ⟨x, fun i hi => ⟨hx1 _ (List.mem_map_of_mem hi), hx2 _ (List.mem_map_of_mem (f := fun i => (seq i).2) hi)⟩⟩
  · intro M
    let N := M.sum + 1
    have hlt : ∀ m ∈ M, m < N := fun m hm => Nat.lt_succ_of_le (List.le_sum_of_mem hm)
    have hN1 : N < 2 ^ N := Nat.lt_two_pow_self
    have hN2 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    refine ⟨(2 ^ N, 2 ^ (N + 1)), by simp only; omega, ?_⟩
    intro θ hθ hd
    have ha : ∀ m ∈ M, 2 ^ N ≠ m ∧ ¬ radoEdge (2 ^ N) m := fun m hm => by
      have := hlt m hm
      exact ⟨by omega, no_edge_pow N m this⟩
    have hb : ∀ m ∈ M, 2 ^ (N + 1) ≠ m ∧ ¬ radoEdge (2 ^ (N + 1)) m := fun m hm => by
      have := hlt m hm
      exact ⟨by omega, no_edge_pow (N + 1) m (by omega)⟩
    refine ⟨(2 ^ N, 2 ^ (N + 1)), (2 ^ (N + 1), 2 ^ N), hd,
      (swap_lemma M _ _ ha hb θ hθ).1 hd, ?_⟩
    rintro x ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
    exact h2 h3
