import OMAStatements.S_mo_445087

open OMA.S_mo_445087

private theorem zero_addH {H : Type} {addH : H → H → H} {zeroH : H}
    (hcomm : ∀ x y, addH x y = addH y x) (hzero : ∀ x, addH x zeroH = x) (x : H) :
    addH zeroH x = x := by
  rw [hcomm, hzero]

private theorem foldl_shift {H : Type} (addH : H → H → H) (zeroH : H)
    (hassoc : ∀ x y z, addH (addH x y) z = addH x (addH y z))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (l : List H) (init : H) :
    l.foldl addH init = addH init (l.foldl addH zeroH) := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    exact (hzero init).symm
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_addH hcomm hzero]
    rw [ih (addH init x), ih x, hassoc]

private theorem foldl_cons_eq {H : Type} (addH : H → H → H) (zeroH : H)
    (hassoc : ∀ x y z, addH (addH x y) z = addH x (addH y z))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (x : H) (xs : List H) :
    (x :: xs).foldl addH zeroH = addH x (xs.foldl addH zeroH) := by
  simp only [List.foldl_cons, zero_addH hcomm hzero]
  exact foldl_shift addH zeroH hassoc hcomm hzero xs x

private theorem foldl_append_eq {H : Type} (addH : H → H → H) (zeroH : H)
    (hassoc : ∀ x y z, addH (addH x y) z = addH x (addH y z))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (L₁ L₂ : List H) :
    (L₁ ++ L₂).foldl addH zeroH = addH (L₁.foldl addH zeroH) (L₂.foldl addH zeroH) := by
  rw [List.foldl_append]
  exact foldl_shift addH zeroH hassoc hcomm hzero L₂ (L₁.foldl addH zeroH)

private theorem parityBool_succ (m : Nat) : parityBool (m + 1) = !(parityBool m) := by
  unfold parityBool
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (m + 1) % 2 = 1 := by omega
    rw [h0, h']
    rfl
  · have h' : (m + 1) % 2 = 0 := by omega
    rw [h1, h']
    rfl

private theorem parityBool_add (m n : Nat) :
    parityBool (m + n) = addMod2 (parityBool m) (parityBool n) := by
  unfold parityBool addMod2
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm0 | hm1 <;> rcases hn with hn0 | hn1
  · have h : (m + n) % 2 = 0 := by omega
    rw [hm0, hn0, h]; rfl
  · have h : (m + n) % 2 = 1 := by omega
    rw [hm0, hn1, h]; rfl
  · have h : (m + n) % 2 = 1 := by omega
    rw [hm1, hn0, h]; rfl
  · have h : (m + n) % 2 = 0 := by omega
    rw [hm1, hn1, h]; rfl

private theorem fiber_term_flip {H : Type} (addH : H → H → H) (zeroH z : H)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (b : Bool) :
    addH z (if b then z else zeroH) = if !b then z else zeroH := by
  cases b
  · simp [hzero]
  · simp [hself]

private theorem fiber_term_add {H : Type} (addH : H → H → H) (zeroH z : H)
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (b₁ b₂ : Bool) :
    addH (if b₁ then z else zeroH) (if b₂ then z else zeroH) =
      if addMod2 b₁ b₂ then z else zeroH := by
  cases b₁ <;> cases b₂
  · simp [addMod2, hzero]
  · simp [addMod2, zero_addH hcomm hzero]
  · simp [addMod2, hzero]
  · simp [addMod2, hself]

private theorem johnsonLift_cons_z {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (rest : List H) :
    johnsonLift addH zeroH z (z :: rest) = johnsonLift addH zeroH z rest := by
  unfold johnsonLift
  rw [foldl_cons_eq addH zeroH hassoc hcomm hzero z rest, List.length_cons, parityBool_succ]
  rw [hcomm z (rest.foldl addH zeroH), hassoc]
  rw [fiber_term_flip addH zeroH z hzero hself (!parityBool rest.length)]
  simp

private theorem johnsonLift_band {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (u v t : H) (rest : List H) (hband : addH t (addH u v) = z) :
    johnsonLift addH zeroH z (u :: v :: rest) = johnsonLift addH zeroH z (t :: rest) := by
  have ht : t = addH (addH u v) z := by
    have h1 : addH (addH t (addH u v)) (addH u v) = addH z (addH u v) :=
      congrArg (fun w => addH w (addH u v)) hband
    rw [hassoc, hself, hzero, hcomm z (addH u v)] at h1
    exact h1
  unfold johnsonLift
  rw [foldl_cons_eq addH zeroH hassoc hcomm hzero u (v :: rest),
      foldl_cons_eq addH zeroH hassoc hcomm hzero v rest,
      foldl_cons_eq addH zeroH hassoc hcomm hzero t rest,
      ← hassoc u v (rest.foldl addH zeroH), ht]
  rw [List.length_cons, List.length_cons, List.length_cons,
      parityBool_succ (rest.length + 1), parityBool_succ rest.length]
  simp only [Bool.not_not]
  rw [hassoc (addH u v) z (rest.foldl addH zeroH),
      hcomm z (rest.foldl addH zeroH),
      ← hassoc (addH u v) (rest.foldl addH zeroH) z,
      hassoc (addH (addH u v) (rest.foldl addH zeroH)) z,
      fiber_term_flip addH zeroH z hzero hself (!parityBool rest.length)]
  simp

private theorem johnsonLift_move {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    {L₁ L₂ : List H} (hm : johnsonMove addH zeroH z L₁ L₂) :
    johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
  rcases hm with ⟨hlen, hsum⟩ | ⟨rest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨u, v, t, rest, hband, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · unfold johnsonLift
    rw [hlen, hsum]
  · exact (johnsonLift_cons_z addH zeroH z hassoc hcomm hzero hself L₁).symm
  · exact johnsonLift_cons_z addH zeroH z hassoc hcomm hzero hself L₂
  · exact johnsonLift_band addH zeroH z hassoc hcomm hzero hself u v t rest hband
  · exact (johnsonLift_band addH zeroH z hassoc hcomm hzero hself u v t rest hband).symm

private theorem johnsonLift_chain {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (chain : List (List H)) :
    ∀ L₁ L₂ : List H,
      chain.head? = some L₁ → chain.getLast? = some L₂ →
      isMoveChain addH zeroH z chain →
      johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
  induction chain with
  | nil =>
    intro _ _ hhead _ _
    cases hhead
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro L₁ L₂ hhead hlast _
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      rw [← hhead, ← hlast]
    | cons b tail =>
      intro L₁ L₂ hhead hlast hchain
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hlast' : (b :: tail).getLast? = some L₂ := by
        simpa only [List.getLast?_cons_cons] using hlast
      have hstep : johnsonLift addH zeroH z a = johnsonLift addH zeroH z b :=
        johnsonLift_move addH zeroH z hassoc hcomm hzero hself hchain.1
      have hrest : johnsonLift addH zeroH z b = johnsonLift addH zeroH z L₂ :=
        ih b L₂ rfl hlast' hchain.2
      rw [← hhead, hstep, hrest]

private theorem johnsonLift_append {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH)
    (L₁ L₂ : List H) :
    johnsonLift addH zeroH z (L₁ ++ L₂) =
      addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂) := by
  unfold johnsonLift
  rw [foldl_append_eq addH zeroH hassoc hcomm hzero L₁ L₂,
      List.length_append, parityBool_add,
      ← fiber_term_add addH zeroH z hcomm hzero hself (parityBool L₁.length) (parityBool L₂.length)]
  let A := L₁.foldl addH zeroH
  let B := L₂.foldl addH zeroH
  let C := if parityBool L₁.length then z else zeroH
  let D := if parityBool L₂.length then z else zeroH
  change addH (addH A B) (addH C D) = addH (addH A C) (addH B D)
  rw [hassoc A B (addH C D), ← hassoc B C D, hcomm B C, hassoc C B D, ← hassoc A C (addH B D)]

theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, ?_⟩
  · intro H addH zeroH z hassoc hcomm hzero hself
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v t ht
      have hband : addH t (addH u v) = z := by
        rw [ht, hcomm (addH u v) z, hassoc, hself, hzero]
      exact johnsonLift_band addH zeroH z hassoc hcomm hzero hself u v t [] hband
    · intro L₁ L₂ hm
      exact johnsonLift_move addH zeroH z hassoc hcomm hzero hself hm
    · intro chain L₁ L₂ hhead hlast hchain
      exact johnsonLift_chain addH zeroH z hassoc hcomm hzero hself chain L₁ L₂ hhead hlast hchain
    · intro L₁ L₂
      exact johnsonLift_append addH zeroH z hassoc hcomm hzero hself L₁ L₂
    · intro ξ hξ_add hξ_zero hξ_z
      refine ⟨?_, ?_⟩
      · intro L₁ L₂
        unfold spinQuad
        rw [johnsonLift_append addH zeroH z hassoc hcomm hzero hself L₁ L₂, hξ_add]
      · intro L₁ L₂ L₃ k hL₃
        unfold spinQuad
        rw [hL₃, hξ_add, hξ_add]
        cases hpk : parityBool k
        · simp [hξ_zero]
        · simp [hξ_z]
    · intro ξ₁ ξ₂ _ _ hξ₁z hξ₂z
      refine ⟨?_, ?_⟩
      · rw [hξ₁z, hξ₂z]
        rfl
      · intro L
        rfl
  · exact ⟨by decide, by decide, by decide, by decide⟩
