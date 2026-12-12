import OMAStatements.S_mo_444961
import Mathlib

/-!
Extension axiom: for disjoint finite lists `A`, `B`, the number whose binary digits are
exactly `A` together with one huge position `K` is adjacent to every element of `A` (they
are its bits) and to no element of `B` (they are smaller than it and are not bits).
Independence follows by taking the bits prescribed by `S`. Non-dividing: indiscernibility
and the distinct coordinates force first coordinates to avoid second coordinates, so the
extension axiom applies. For the last part take `d = (2^K, 2^(K+1))` with `K` above all
parameters: every atomic formula with parameters in `M` has the same value on `d` and on
its swap, and `φ(x; d)`, `φ(x; swap d)` are contradictory.
-/

open OMA.S_mo_444961 in
theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  have hsym : ∀ u v, radoEdge u v ↔ radoEdge v u := fun _ _ => or_comm
  have bits : ∀ (A : List ℕ) (K i : ℕ),
      (A.foldr (fun a acc => acc ||| 2 ^ a) (2 ^ K)).testBit i = true ↔ i ∈ A ∨ i = K := by
    intro A K i
    induction A with
    | nil =>
      simp only [List.foldr_nil, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · intro h
        exact Or.inr h.symm
      · rintro (h | h)
        · cases h
        · exact h.symm
    | cons a as ih =>
      simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
        decide_eq_true_eq, List.mem_cons]
      rw [eq_comm (a := a)]
      tauto
  have ext : ∀ A B : List ℕ, (∀ a ∈ A, a ∉ B) →
      ∃ x : ℕ, (∀ a ∈ A, radoEdge x a) ∧ (∀ b ∈ B, ¬ radoEdge x b) := by
    intro A B hAB
    obtain ⟨K, hK⟩ : ∃ K, K = (A ++ B).sum + 1 := ⟨_, rfl⟩
    refine ⟨A.foldr (fun a acc => acc ||| 2 ^ a) (2 ^ K), ?_, ?_⟩
    · intro a ha
      have h : (A.foldr (fun a acc => acc ||| 2 ^ a) (2 ^ K)).testBit a = true :=
        (bits A K a).2 (Or.inl ha)
      exact Or.inr ⟨lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h), h⟩
    · intro b hb hE
      have hbK : b < K := by
        have := List.le_sum_of_mem (List.mem_append.2 (Or.inr hb) : b ∈ A ++ B)
        omega
      have hKx : 2 ^ K ≤ A.foldr (fun a acc => acc ||| 2 ^ a) (2 ^ K) :=
        Nat.ge_two_pow_of_testBit ((bits A K K).2 (Or.inr rfl))
      have hK2 : K < 2 ^ K := Nat.lt_two_pow_self
      rcases hE with ⟨hlt, _⟩ | ⟨_, hbit⟩
      · omega
      · rcases (bits A K b).1 hbit with h | h
        · exact hAB b h hb
        · omega
  refine ⟨hsym, ?_, ext, ?_, ?_, ?_⟩
  · intro u h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h
  · intro n
    refine ⟨fun i => i.val, fun S => ?_⟩
    obtain ⟨x, hA, hB⟩ := ext (((List.finRange n).filter (fun i => S i)).map Fin.val)
      (((List.finRange n).filter (fun i => !S i)).map Fin.val) (by
        intro a ha hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        obtain ⟨j, hj, hji⟩ := List.mem_map.1 hb
        have hij : j = i := Fin.ext hji
        subst hij
        simp only [List.mem_filter] at hi hj
        rw [hi.2] at hj
        exact absurd hj.2 (by decide))
    refine ⟨x, fun i => ?_⟩
    rw [hsym]
    constructor
    · intro h
      by_contra hS
      exact hB i.val (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [hS]⟩,
        rfl⟩) h
    · intro hS
      exact hA i.val (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hS⟩, rfl⟩)
  · intro seq hind h0 I
    obtain ⟨hI, hD⟩ := hind
    have hdiag : ∀ i, (seq i).1 ≠ (seq i).2 := fun i h => h0 ((hD i 0).1 h)
    have hdisj : ∀ i j, (seq i).1 ≠ (seq j).2 := by
      intro i j h
      rcases lt_trichotomy i j with hij | rfl | hij
      · have e : ∀ i' j', i' < j' → (seq i').1 = (seq j').2 := fun i' j' h' =>
          ((hI i j i' j' hij h').2.2.1).1 h
        have e02 := e 0 2 (by norm_num)
        have e12 := e 1 2 (by norm_num)
        have e01 := e 0 1 (by norm_num)
        exact hdiag 1 (e12.trans (e02.symm.trans e01))
      · exact hdiag i h
      · have e : ∀ i' j', i' < j' → (seq i').2 = (seq j').1 := fun i' j' h' =>
          ((hI j i i' j' hij h').2.2.2).1 h.symm
        have e02 := e 0 2 (by norm_num)
        have e12 := e 1 2 (by norm_num)
        have e01 := e 0 1 (by norm_num)
        exact hdiag 1 (e01.symm.trans (e02.trans e12.symm))
    obtain ⟨x, hA, hB⟩ := ext (I.map fun i => (seq i).1) (I.map fun i => (seq i).2) (by
      intro a ha hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, _, hj⟩ := List.mem_map.1 hb
      exact hdisj i j hj.symm)
    exact ⟨x, fun i hi => ⟨hA _ (List.mem_map_of_mem hi), hB _ (List.mem_map_of_mem hi)⟩⟩
  · intro M
    obtain ⟨K, hK⟩ : ∃ K, K = M.sum + 1 := ⟨_, rfl⟩
    have hsmall : ∀ m ∈ M, m < K := fun m hm => by
      have := List.le_sum_of_mem hm
      omega
    have hK2 : 2 ^ K < 2 ^ (K + 1) := by
      have : K < 2 ^ K := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    have hnot : ∀ c, K ≤ c → ∀ m ∈ M, ¬ radoEdge (2 ^ c) m ∧ 2 ^ c ≠ m := by
      intro c hc m hm
      have h1 := hsmall m hm
      have h2 : c < 2 ^ c := Nat.lt_two_pow_self
      refine ⟨?_, by omega⟩
      rintro (⟨hlt, _⟩ | ⟨_, hb⟩)
      · omega
      · rw [Nat.testBit_two_pow] at hb
        have := of_decide_eq_true hb
        omega
    have key : ∀ θ : GraphFormula2, paramsIn M θ →
        (evalFormula2 θ (2 ^ K, 2 ^ (K + 1)) ↔ evalFormula2 θ (2 ^ (K + 1), 2 ^ K)) := by
      intro θ
      induction θ with
      | varEq => exact fun _ => eq_comm
      | varEdge => exact fun _ => hsym _ _
      | eqParam1 m =>
        exact fun hm => iff_of_false (hnot K le_rfl m hm).2 (hnot (K + 1) (by omega) m hm).2
      | eqParam2 m =>
        exact fun hm => iff_of_false (hnot (K + 1) (by omega) m hm).2 (hnot K le_rfl m hm).2
      | edgeParam1 m =>
        exact fun hm => iff_of_false (hnot K le_rfl m hm).1 (hnot (K + 1) (by omega) m hm).1
      | edgeParam2 m =>
        exact fun hm => iff_of_false (hnot (K + 1) (by omega) m hm).1 (hnot K le_rfl m hm).1
      | not φ ih => exact fun hm => not_congr (ih hm)
      | and φ ψ ih1 ih2 => exact fun hm => and_congr (ih1 hm.1) (ih2 hm.2)
      | or φ ψ ih1 ih2 => exact fun hm => or_congr (ih1 hm.1) (ih2 hm.2)
    refine ⟨(2 ^ K, 2 ^ (K + 1)), ne_of_lt hK2, ?_⟩
    intro θ hθ hev
    exact ⟨_, _, hev, (key θ hθ).1 hev, fun _ h => h.1.2 h.2.1⟩
