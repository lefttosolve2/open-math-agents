import OMAReductions.R_mo_156324_R1

-- Step mo-156324.R1.H4: hypothesis H4 of reduction mo-156324.R1
-- Credit: @para1lel
-- H4 := ∀ f g : List Bool → List Bool, PolyTime id id f → PolyTime id id g →     PolyTime id id (g ∘ f)

open Turing

-- Transport a phase of the computation along an injective renaming of its stacks.
section

variable {K K' : Type*} {Γ : K → Type*} {Γ' : K' → Type*}
variable {σ σ' Λ Λ' : Type*}

private noncomputable def tmCompPackStacks (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k))
    (S : ∀ k, List (Γ k)) (j : K') : List (Γ' j) := by
  classical
  exact if h : ∃ k, i k = j then
    h.choose_spec ▸ (S h.choose).map (e h.choose)
  else []

@[simp] private theorem tmCompPackStacks_image (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k))
    (S : ∀ k, List (Γ k)) (k : K) :
    tmCompPackStacks i e S (i k) = (S k).map (e k) := by
  classical
  have h : ∃ a, i a = i k := ⟨k, rfl⟩
  unfold tmCompPackStacks
  rw [dif_pos h]
  have transport (a : K) (ha : a = k) (hi : i a = i k) :
      (hi ▸ (S a).map (e a) : List (Γ' (i k))) = (S k).map (e k) := by
    subst a
    rfl
  exact transport h.choose (i.injective h.choose_spec) h.choose_spec

@[simp] private theorem tmCompPackStacks_off (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k))
    (S : ∀ k, List (Γ k)) {j : K'} (h : j ∉ Set.range i) :
    tmCompPackStacks i e S j = [] := by
  classical
  exact dif_neg h

private theorem tmCompPackStacks_update [DecidableEq K] [DecidableEq K']
    (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k)) (S : ∀ k, List (Γ k))
    (k : K) (s : List (Γ k)) :
    tmCompPackStacks i e (Function.update S k s) =
      Function.update (tmCompPackStacks i e S) (i k) (s.map (e k)) := by
  funext j
  by_cases hj : j ∈ Set.range i
  · obtain ⟨a, rfl⟩ := hj
    by_cases ha : a = k
    · subst a
      simp
    · have hi : i a ≠ i k := fun h ↦ ha (i.injective h)
      simp [Function.update_of_ne ha, Function.update_of_ne hi]
  · have hi : j ≠ i k := fun h ↦ hj ⟨k, h.symm⟩
    simp [hj, Function.update_of_ne hi]

private def tmCompPackLabel (l : Λ → Λ') (stop : Option Λ') : Option Λ → Option Λ'
  | some a => some (l a)
  | none => stop

private noncomputable def tmCompPackCfg (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k))
    (put : σ → σ') (l : Λ → Λ') (stop : Option Λ') (c : TM2.Cfg Γ Λ σ) :
    TM2.Cfg Γ' Λ' σ' :=
  ⟨tmCompPackLabel l stop c.l, put c.var, tmCompPackStacks i e c.stk⟩

private def tmCompLiftStmt (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k))
    (put : σ → σ') (get : σ' → σ) (l : Λ → Λ') (stop : Option Λ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (i k) (fun v ↦ e k (f (get v))) (tmCompLiftStmt i e put get l stop q)
  | .peek k f q => .peek (i k) (fun v a ↦ put (f (get v) (a.map (e k).symm)))
      (tmCompLiftStmt i e put get l stop q)
  | .pop k f q => .pop (i k) (fun v a ↦ put (f (get v) (a.map (e k).symm)))
      (tmCompLiftStmt i e put get l stop q)
  | .load f q => .load (put ∘ f ∘ get) (tmCompLiftStmt i e put get l stop q)
  | .branch f q₁ q₂ => .branch (f ∘ get) (tmCompLiftStmt i e put get l stop q₁)
      (tmCompLiftStmt i e put get l stop q₂)
  | .goto f => .goto (l ∘ f ∘ get)
  | .halt => match stop with
    | none => .halt
    | some a => .goto fun _ ↦ a

private theorem tmCompLiftStmt_stepAux [DecidableEq K] [DecidableEq K']
    (i : K ↪ K') (e : ∀ k, Γ k ≃ Γ' (i k)) (put : σ → σ') (get : σ' → σ)
    (hget : Function.LeftInverse get put) (l : Λ → Λ') (stop : Option Λ')
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (tmCompLiftStmt i e put get l stop q) (put v) (tmCompPackStacks i e S) =
      tmCompPackCfg i e put l stop (TM2.stepAux q v S) := by
  have head (k : K) (s : List (Γ k)) : ((s.map (e k)).head?).map (e k).symm = s.head? := by
    cases s <;> simp
  induction q generalizing v S with
  | push k f q ih =>
      simpa [tmCompLiftStmt, hget v, tmCompPackStacks_update] using
        ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simpa [tmCompLiftStmt, hget v, head] using ih (f v (S k).head?) S
  | pop k f q ih =>
      simpa [tmCompLiftStmt, hget v, head, tmCompPackStacks_update] using
        ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
      simpa [tmCompLiftStmt, hget v] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      cases h : f v <;> simp [tmCompLiftStmt, hget v, h, ih₁, ih₂]
  | goto f =>
      simp [tmCompLiftStmt, tmCompPackCfg, tmCompPackLabel, hget v]
  | halt =>
      cases stop <;> rfl

end

-- The first output stack is also the second input stack.
private abbrev tmCompIndex (A B : FinTM2) := A.K ⊕ { k : B.K // k ≠ B.k₀ }

private abbrev tmCompAlphabet (A B : FinTM2) : tmCompIndex A B → Type
  | .inl k => A.Γ k
  | .inr k => B.Γ k.1

private abbrev tmCompLeftIndex (A B : FinTM2) : A.K ↪ tmCompIndex A B :=
  ⟨Sum.inl, Sum.inl_injective⟩

private noncomputable def tmCompRightIndex (A B : FinTM2) : B.K ↪ tmCompIndex A B := by
  classical
  refine ⟨fun k => if h : k = B.k₀ then .inl A.k₁ else .inr ⟨k, h⟩, ?_⟩
  intro i j hij
  by_cases hi : i = B.k₀ <;> by_cases hj : j = B.k₀
  · exact hi.trans hj.symm
  · simp [hi, hj] at hij
  · simp [hi, hj] at hij
  · simpa [hi, hj] using hij

@[simp] private theorem tmCompRightIndex_input (A B : FinTM2) :
    tmCompRightIndex A B B.k₀ = Sum.inl A.k₁ := by
  classical
  simp [tmCompRightIndex]

@[simp] private theorem tmCompRightIndex_other (A B : FinTM2)
    (k : { k : B.K // k ≠ B.k₀ }) : tmCompRightIndex A B k.1 = Sum.inr k := by
  classical
  simp [tmCompRightIndex, k.2]

private def tmCompLeftAlphabet (A B : FinTM2) (k : A.K) :
    A.Γ k ≃ tmCompAlphabet A B (tmCompLeftIndex A B k) := Equiv.refl _

private noncomputable def tmCompRightAlphabet (A B : FinTM2)
    (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁) (k : B.K) :
    B.Γ k ≃ tmCompAlphabet A B (tmCompRightIndex A B k) := by
  classical
  by_cases hk : k = B.k₀
  · subst k
    exact handoff.trans (Equiv.cast (congrArg (tmCompAlphabet A B)
      (tmCompRightIndex_input A B).symm))
  · exact Equiv.cast (congrArg (tmCompAlphabet A B)
      (tmCompRightIndex_other A B ⟨k, hk⟩).symm)


private theorem tmCompRightAlphabet_input (A B : FinTM2)
    (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁) (a : B.Γ B.k₀) :
    cast (congrArg (tmCompAlphabet A B) (tmCompRightIndex_input A B))
      (tmCompRightAlphabet A B handoff B.k₀ a) = handoff a := by
  classical
  unfold tmCompRightAlphabet
  split
  · change cast _ (cast _ (handoff a)) = _
    exact cast_cast _ _ _
  · contradiction

private theorem tmCompInitStacks (A : FinTM2) (s : List (A.Γ A.k₀)) :
    (initList A s).stk = Function.update (fun _ => []) A.k₀ s := by
  funext j
  by_cases hj : j = A.k₀
  · subst j
    simp [initList]
  · simp [initList, hj, Function.update_of_ne]

private theorem tmCompHaltStacks (A : FinTM2) (s : List (A.Γ A.k₁)) :
    (haltList A s).stk = Function.update (fun _ => []) A.k₁ s := by
  funext j
  by_cases hj : j = A.k₁
  · subst j
    simp [haltList]
  · simp [haltList, hj, Function.update_of_ne]

private theorem tmCompPackSingle {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ : K → Type} {Γ' : K' → Type} (i : K ↪ K')
    (e : ∀ k, Γ k ≃ Γ' (i k)) (k : K) (s : List (Γ k)) :
    tmCompPackStacks i e (Function.update (fun _ => []) k s) =
      Function.update (fun _ => []) (i k) (s.map (e k)) := by
  rw [tmCompPackStacks_update]
  congr 1
  funext j
  by_cases hj : j ∈ Set.range i
  · obtain ⟨l, rfl⟩ := hj
    simp
  · simp [hj]

private theorem tmCompSingleTransport {K : Type} [DecidableEq K] {Γ : K → Type}
    {i j : K} (h : i = j) (s : List (Γ i)) :
    Function.update (fun _ => []) i s =
      Function.update (fun _ => []) j (s.map fun a => cast (congrArg Γ h) a) := by
  cases h
  simp

private def tmCompLeftState (A B : FinTM2) (v : A.σ) : A.σ × B.σ :=
  (v, B.initialState)

private def tmCompRightState (A B : FinTM2) (v : B.σ) : A.σ × B.σ :=
  (A.initialState, v)

private noncomputable abbrev tmCompMachine (A B : FinTM2)
    (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁) : FinTM2 := by
  classical
  letI : Fintype A.K := A.kFin
  letI : Fintype B.K := B.kFin
  letI : Fintype A.Λ := A.ΛFin
  letI : Fintype B.Λ := B.ΛFin
  letI : Fintype A.σ := A.σFin
  letI : Fintype B.σ := B.σFin
  exact {
    K := tmCompIndex A B
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := tmCompLeftIndex A B A.k₀
    k₁ := tmCompRightIndex A B B.k₁
    Γ := tmCompAlphabet A B
    Λ := A.Λ ⊕ B.Λ
    main := .inl A.main
    ΛFin := inferInstance
    σ := A.σ × B.σ
    initialState := (A.initialState, B.initialState)
    σFin := inferInstance
    Γk₀Fin := A.Γk₀Fin
    m := Sum.elim
      (tmCompLiftStmt (tmCompLeftIndex A B) (tmCompLeftAlphabet A B)
        (tmCompLeftState A B) Prod.fst Sum.inl (some (Sum.inr B.main)) ∘ A.m)
      (tmCompLiftStmt (tmCompRightIndex A B) (tmCompRightAlphabet A B handoff)
        (tmCompRightState A B) Prod.snd Sum.inr none ∘ B.m)
  }

private noncomputable def tmCompLeftCfg (A B : FinTM2)
    (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁) (c : A.Cfg) : (tmCompMachine A B handoff).Cfg :=
  tmCompPackCfg (tmCompLeftIndex A B) (tmCompLeftAlphabet A B)
    (tmCompLeftState A B) Sum.inl (some (Sum.inr B.main)) c

private noncomputable def tmCompRightCfg (A B : FinTM2)
    (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁) (c : B.Cfg) : (tmCompMachine A B handoff).Cfg :=
  tmCompPackCfg (tmCompRightIndex A B) (tmCompRightAlphabet A B handoff)
    (tmCompRightState A B) Sum.inr none c

private theorem tmCompLeftStep (A B : FinTM2) (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁)
    {c d : A.Cfg} (h : A.step c = some d) :
    (tmCompMachine A B handoff).step (tmCompLeftCfg A B handoff c) =
      some (tmCompLeftCfg A B handoff d) := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp at h
    | some q =>
      have hd := Option.some.inj h
      subst d
      exact congrArg some (tmCompLiftStmt_stepAux (tmCompLeftIndex A B)
        (tmCompLeftAlphabet A B) (tmCompLeftState A B) Prod.fst (fun _ => rfl)
        Sum.inl (some (Sum.inr B.main)) (A.m q) v S)

private theorem tmCompRightStep (A B : FinTM2) (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁)
    {c d : B.Cfg} (h : B.step c = some d) :
    (tmCompMachine A B handoff).step (tmCompRightCfg A B handoff c) =
      some (tmCompRightCfg A B handoff d) := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp at h
    | some q =>
      have hd := Option.some.inj h
      subst d
      exact congrArg some (tmCompLiftStmt_stepAux (tmCompRightIndex A B)
        (tmCompRightAlphabet A B handoff) (tmCompRightState A B) Prod.snd (fun _ => rfl)
        Sum.inr none (B.m q) v S)

private theorem tmCompLeftInit (A B : FinTM2) (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁)
    (s : List (A.Γ A.k₀)) :
    tmCompLeftCfg A B handoff (initList A s) = initList (tmCompMachine A B handoff) s := by
  change TM2.Cfg.mk (some (Sum.inl A.main)) (A.initialState, B.initialState) _ =
    TM2.Cfg.mk (some (Sum.inl A.main)) (A.initialState, B.initialState)
      (initList (tmCompMachine A B handoff) s).stk
  congr 1
  rw [tmCompInitStacks A s, tmCompInitStacks (tmCompMachine A B handoff) s]
  simpa only [tmCompLeftAlphabet, Equiv.coe_refl, List.map_id_fun, id_eq] using
    tmCompPackSingle (tmCompLeftIndex A B) (tmCompLeftAlphabet A B) A.k₀ s

private theorem tmCompHandoff (A B : FinTM2) (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁)
    (s : List (B.Γ B.k₀)) :
    tmCompLeftCfg A B handoff (haltList A (s.map handoff)) =
      tmCompRightCfg A B handoff (initList B s) := by
  change TM2.Cfg.mk (some (Sum.inr B.main)) (A.initialState, B.initialState) _ =
    TM2.Cfg.mk (some (Sum.inr B.main)) (A.initialState, B.initialState) _
  congr 1
  rw [tmCompHaltStacks, tmCompInitStacks, tmCompPackSingle, tmCompPackSingle]
  simp only [tmCompLeftAlphabet, Equiv.coe_refl, List.map_id_fun, id_eq]
  symm
  rw [tmCompSingleTransport (tmCompRightIndex_input A B), List.map_map]
  have hmap := congrArg (fun m : B.Γ B.k₀ → A.Γ A.k₁ => s.map m)
    (funext (tmCompRightAlphabet_input A B handoff))
  exact congrArg (Function.update (fun _ => []) (Sum.inl A.k₁)) hmap

private theorem tmCompRightHalt (A B : FinTM2) (handoff : B.Γ B.k₀ ≃ A.Γ A.k₁)
    (s : List (B.Γ B.k₁)) :
    tmCompRightCfg A B handoff (haltList B s) = haltList (tmCompMachine A B handoff)
      (s.map (tmCompRightAlphabet A B handoff B.k₁)) := by
  change TM2.Cfg.mk none (A.initialState, B.initialState) _ =
    TM2.Cfg.mk none (A.initialState, B.initialState)
      (haltList (tmCompMachine A B handoff)
        (s.map (tmCompRightAlphabet A B handoff B.k₁))).stk
  congr 1
  rw [tmCompHaltStacks B s, tmCompHaltStacks (tmCompMachine A B handoff)]
  exact tmCompPackSingle (tmCompRightIndex A B) (tmCompRightAlphabet A B handoff) B.k₁ s

-- Bound the length of the intermediate word by counting pushes.
private theorem tmCompIterateSomeSucc {σ : Type*} {f : σ → Option σ}
    {a b : σ} {n : ℕ} (h : (flip bind f)^[n + 1] (some a) = some b) :
    ∃ c, f a = some c ∧ (flip bind f)^[n] (some c) = some b := by
  change (flip bind f)^[n] (f a) = some b at h
  cases hf : f a with
  | none =>
    have hn := Function.iterate_fixed (f := flip bind f) (x := none) rfl n
    rw [hf, hn] at h
    cases h
  | some c => exact ⟨c, rfl, by simpa only [hf] using h⟩

private def tmCompMapEvalsToInTime {σ τ : Type*} {f : σ → Option σ} {g : τ → Option τ}
    (pack : σ → τ) (hstep : ∀ a b, f a = some b → g (pack a) = some (pack b))
    {a b : σ} {m : ℕ} (h : StateTransition.EvalsToInTime f a (some b) m) :
    StateTransition.EvalsToInTime g (pack a) (some (pack b)) m := by
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  have lift : ∀ (n : ℕ) (a : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (pack a)) = some (pack b) := by
    intro n a he
    induction n generalizing a with
    | zero =>
      change some a = some b at he
      cases he
      rfl
    | succ n ih =>
      obtain ⟨c, hc, he'⟩ := tmCompIterateSomeSucc he
      change (flip bind g)^[n] (g (pack a)) = some (pack b)
      rw [hstep a c hc]
      exact ih c he'
  exact lift h.steps a h.evals_in_steps

private def tmCompPushCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => tmCompPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => tmCompPushCount q
  | .branch _ q₁ q₂ => max (tmCompPushCount q₁) (tmCompPushCount q₂)
  | .goto _ | .halt => 0

private theorem tmCompStepAuxLength {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (i : K) :
    ((Turing.TM2.stepAux q v S).stk i).length ≤ (S i).length + tmCompPushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [Turing.TM2.stepAux, tmCompPushCount]
    apply (ih _ _).trans
    by_cases h : i = k
    · subst i
      simp only [Function.update_self, List.length_cons]
      omega
    · simp only [Function.update_of_ne h]
      omega
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [Turing.TM2.stepAux, tmCompPushCount]
    apply (ih _ _).trans
    by_cases h : i = k
    · subst i
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load f q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, tmCompPushCount]
    cases f v with
    | false => exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    | true => exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [Turing.TM2.stepAux, tmCompPushCount]
  | halt => simp [Turing.TM2.stepAux, tmCompPushCount]

private noncomputable def tmCompMaxPushes (tm : Turing.FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l => tmCompPushCount (tm.m l)

private theorem tmCompStepLength (tm : Turing.FinTM2) {a b : tm.Cfg} (i : tm.K)
    (h : tm.step a = some b) : (b.stk i).length ≤ (a.stk i).length + tmCompMaxPushes tm := by
  let _ : Fintype tm.Λ := tm.ΛFin
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none => simp [Turing.TM2.step] at h
  | some l =>
    simp only [Turing.FinTM2.step, Turing.TM2.step] at h
    cases h
    have hmax : tmCompPushCount (tm.m l) ≤ tmCompMaxPushes tm :=
      Finset.le_sup (f := fun l => tmCompPushCount (tm.m l)) (Finset.mem_univ l)
    exact (tmCompStepAuxLength (tm.m l) v S i).trans (Nat.add_le_add_left hmax _)

private theorem tmCompRunLength (tm : Turing.FinTM2) (i : tm.K) {a b : tm.Cfg} {m : ℕ}
    (h : StateTransition.EvalsToInTime tm.step a (some b) m) :
    (b.stk i).length ≤ (a.stk i).length + m * tmCompMaxPushes tm := by
  have hrun : ∀ (n : ℕ) (a : tm.Cfg), (flip bind tm.step)^[n] (some a) = some b →
      (b.stk i).length ≤ (a.stk i).length + n * tmCompMaxPushes tm := by
    intro n a he
    induction n generalizing a with
    | zero =>
      change some a = some b at he
      cases he
      simp
    | succ n ih =>
      obtain ⟨c, hc, he'⟩ := tmCompIterateSomeSucc he
      have h₁ := tmCompStepLength tm i hc
      have h₂ := ih c he'
      rw [Nat.succ_mul]
      omega
  exact (hrun h.steps a h.evals_in_steps).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

private theorem tmCompInitLength (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (i : tm.K) :
    ((Turing.initList tm s).stk i).length ≤ s.length := by
  by_cases hi : i = tm.k₀
  · subst i
    simp [Turing.initList]
  · simp [Turing.initList, hi]

private theorem tmCompOutputLengthBound {f : List Bool → List Bool}
    (h : Turing.TM2ComputableInPolyTime id id f) :
    ∃ P : Polynomial ℕ, ∀ a : List Bool, (f a).length ≤ P.eval a.length := by
  refine ⟨Polynomial.X + h.time * Polynomial.C (tmCompMaxPushes h.tm), fun a => ?_⟩
  have hrun := tmCompRunLength h.tm h.tm.k₁ (h.outputsFun a)
  have hin := tmCompInitLength h.tm (a.map h.inputAlphabet.invFun) h.tm.k₁
  have hbound := hrun.trans (Nat.add_le_add_right hin _)
  simpa [Turing.haltList, Polynomial.eval_add, Polynomial.eval_mul] using hbound

private theorem tmCompEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private theorem tmCompTimeBound (p q P : Polynomial ℕ) {n k : ℕ} (hk : k ≤ P.eval n) :
    p.eval n + q.eval k ≤ (p + q.comp P).eval n := by
  rw [Polynomial.eval_add, Polynomial.eval_comp]
  exact Nat.add_le_add_left (tmCompEvalMono q hk) _

private theorem tmCompPolynomials {f g : List Bool → List Bool}
    (F : TM2ComputableInPolyTime id id f) (G : TM2ComputableInPolyTime id id g)
    (hF : ∀ k, Finite (F.tm.Γ k)) (hG : ∀ k, Finite (G.tm.Γ k)) :
    ∃ H : TM2ComputableInPolyTime id id (g ∘ f), ∀ k, Finite (H.tm.Γ k) := by
  classical
  obtain ⟨P, hP⟩ := tmCompOutputLengthBound F
  let A := F.tm
  let B := G.tm
  let handoff : B.Γ B.k₀ ≃ A.Γ A.k₁ := G.inputAlphabet.trans F.outputAlphabet.symm
  let out := tmCompRightAlphabet A B handoff B.k₁
  refine ⟨{
    tm := tmCompMachine A B handoff
    inputAlphabet := F.inputAlphabet
    outputAlphabet := out.symm.trans G.outputAlphabet
    time := F.time + G.time.comp P
    outputsFun := ?_
  }, ?_⟩
  · intro a
    let input := a.map F.inputAlphabet.symm
    let mid := (f a).map G.inputAlphabet.symm
    let output := (g (f a)).map G.outputAlphabet.symm
    have hMid : mid.map handoff = (f a).map F.outputAlphabet.symm := by
      simp [mid, handoff, List.map_map, Function.comp_def]
    have hOut : output.map out = (g (f a)).map (out.symm.trans G.outputAlphabet).symm := by
      simp [output, List.map_map, Function.comp_def]
    have hFirst : StateTransition.EvalsToInTime A.step (initList A input)
        (some (haltList A (mid.map handoff))) (F.time.eval a.length) := by
      rw [hMid]
      exact F.outputsFun a
    have hSecond : StateTransition.EvalsToInTime B.step (initList B mid)
        (some (haltList B output)) (G.time.eval (f a).length) := G.outputsFun (f a)
    have hFirst' := tmCompMapEvalsToInTime (tmCompLeftCfg A B handoff)
      (fun _ _ h => tmCompLeftStep A B handoff h) hFirst
    have hSecond' := tmCompMapEvalsToInTime (tmCompRightCfg A B handoff)
      (fun _ _ h => tmCompRightStep A B handoff h) hSecond
    rw [tmCompLeftInit, tmCompHandoff] at hFirst'
    rw [tmCompRightHalt] at hSecond'
    have hBoth := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hFirst' hSecond'
    change StateTransition.EvalsToInTime (tmCompMachine A B handoff).step
      (initList (tmCompMachine A B handoff) input)
      (some (haltList (tmCompMachine A B handoff)
        ((g (f a)).map (out.symm.trans G.outputAlphabet).symm))) _
    rw [← hOut]
    exact ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans (by
      rw [add_comm]
      exact tmCompTimeBound F.time G.time P (hP a))⟩
  · intro k
    cases k with
    | inl k => exact hF k
    | inr k => exact hG k.1

theorem OMA.solution : OMA.R_mo_156324_R1.H4 := by
  rintro f g ⟨F, hF⟩ ⟨G, hG⟩
  exact tmCompPolynomials F G hF hG

