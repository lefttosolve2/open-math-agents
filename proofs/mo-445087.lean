import OMAStatements.S_mo_445087
import Mathlib

open OMA.S_mo_445087 in
theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, ?_⟩
  · intro H addH zeroH z ha hc h0 hzz
    have h0l : ∀ x, addH zeroH x = x := fun x => by rw [hc]; exact h0 x
    have hlc : ∀ x y w, addH x (addH y w) = addH y (addH x w) := fun x y w => by
      rw [← ha, hc x y, ha]
    have hzz' : ∀ x w, addH x (addH x w) = w := fun x w => by rw [← ha, hzz, h0l]
    have hfold : ∀ (l : List H) (x : H), l.foldl addH x = addH x (l.foldl addH zeroH) := by
      intro l
      induction l with
      | nil => intro x; simp [h0]
      | cons a l ih =>
        intro x
        simp only [List.foldl_cons]
        rw [ih (addH x a), ih (addH zeroH a), h0l, ha]
    have hcons : ∀ a (l : List H), (a :: l).foldl addH zeroH = addH a (l.foldl addH zeroH) := by
      intro a l; rw [List.foldl_cons, hfold, h0l]
    have happ : ∀ l1 l2 : List H, (l1 ++ l2).foldl addH zeroH
        = addH (l1.foldl addH zeroH) (l2.foldl addH zeroH) := by
      intro l1 l2; rw [List.foldl_append, hfold]
    have hpar1 : ∀ n, parityBool (n+1) = !parityBool n := by
      intro n
      unfold parityBool
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n+1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (n+1) % 2 = 0 := by omega
        simp [h, h']
    have hparadd : ∀ m n, parityBool (m+n) = xor (parityBool m) (parityBool n) := by
      intro m n
      unfold parityBool
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · have h' : (m+n) % 2 = 0 := by omega
        simp [h, h2, h']
      · have h' : (m+n) % 2 = 1 := by omega
        simp [h, h2, h']
      · have h' : (m+n) % 2 = 1 := by omega
        simp [h, h2, h']
      · have h' : (m+n) % 2 = 0 := by omega
        simp [h, h2, h']
    have hP : ∀ a b : Bool, (if xor a b then z else zeroH)
        = addH (if a then z else zeroH) (if b then z else zeroH) := by
      intro a b; cases a <;> cases b <;> simp [h0, h0l, hzz]
    have hJ : ∀ L, johnsonLift addH zeroH z L
        = addH (L.foldl addH zeroH) (if parityBool L.length then z else zeroH) := fun L => rfl
    have p1 : ∀ u v t : H, t = addH (addH u v) z →
        johnsonLift addH zeroH z [u, v] = johnsonLift addH zeroH z [t] := by
      intro u v t ht
      subst ht
      simp [johnsonLift, parityBool, h0, h0l, ha, hzz, hzz']
    have p2 : ∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
      intro L1 L2 hm
      rcases hm with ⟨hl, hs⟩ | ⟨rest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨u, v, t, rest, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hJ, hJ, hl, hs]
      · rw [hJ, hJ, hcons, List.length_cons, hpar1]
        cases parityBool L1.length <;> simp [ha, hc, hlc, hzz, hzz', h0, h0l]
      · rw [hJ, hJ, hcons, List.length_cons, hpar1]
        cases parityBool L2.length <;> simp [ha, hc, hlc, hzz, hzz', h0, h0l]
      · have ht' : t = addH z (addH u v) := by rw [← ht, ha, hzz, h0]
        subst ht'
        rw [hJ, hJ]
        simp only [hcons, List.length_cons, hpar1]
        cases parityBool rest.length <;> simp [ha, hc, hlc, hzz, hzz', h0, h0l]
      · have ht' : t = addH z (addH u v) := by rw [← ht, ha, hzz, h0]
        subst ht'
        rw [hJ, hJ]
        simp only [hcons, List.length_cons, hpar1]
        cases parityBool rest.length <;> simp [ha, hc, hlc, hzz, hzz', h0, h0l]
    have p3 : ∀ (chain : List (List H)) (L₁ L₂ : List H),
        chain.head? = some L₁ → chain.getLast? = some L₂ →
        isMoveChain addH zeroH z chain →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
      intro chain
      induction chain with
      | nil => intro L1 L2 h1; simp at h1
      | cons a rest ih =>
        intro L1 L2 h1 h2 hch
        cases rest with
        | nil =>
          simp at h1 h2
          rw [← h1, ← h2]
        | cons b rest' =>
          simp only [List.head?_cons, Option.some.injEq] at h1
          rw [List.getLast?_cons_cons] at h2
          subst h1
          exact (p2 _ _ hch.1).trans (ih b L2 rfl h2 hch.2)
    have p4 : ∀ L₁ L₂ : List H,
        johnsonLift addH zeroH z (L₁ ++ L₂) =
          addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂) := by
      intro L1 L2
      rw [hJ, hJ, hJ, happ, List.length_append, hparadd, hP]
      simp only [ha, hc, hlc]
    refine ⟨p1, p2, p3, p4, ?_, ?_⟩
    · intro ξ hξ hξ0 hξz
      constructor
      · intro L1 L2
        unfold spinQuad
        rw [p4, hξ]
      · intro L1 L2 L3 k h
        unfold spinQuad
        rw [h, hξ, hξ]
        cases parityBool k <;> simp [hξz, hξ0]
    · intro ξ1 ξ2 _ _ h1 h2
      exact ⟨by simp [addMod2, h1, h2], fun L => rfl⟩
  · decide
