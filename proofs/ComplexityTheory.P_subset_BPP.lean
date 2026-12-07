import FormalConjectures.Millennium.PvsNP

open Turing Computability ComplexityTheory Function BitstringEncoding Polynomial TM2 List

namespace P

def RIn {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁; let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [iterate_add_apply, e₁, e₂]⟩

inductive Ph | p | r | m deriving DecidableEq
instance : Fintype Ph := ⟨{.p, .r, .m}, by rintro (_ | _ | _) <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Option M.K → Type := fun k => Option.casesOn k (M.Γ M.k₀) M.Γ
abbrev St := ∀ k, List (M.Γ k)
abbrev L := List (M.Γ M.k₀)
abbrev O := Option (M.Γ M.k₀)

def lS : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × O M)
  | .push k f q => .push (some k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (some k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (some k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

def prg : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × O M)
  | .inl l => lS M (M.m l)
  | .inr .p =>
    .pop (some M.k₀) (fun v o => (v.1, o)) <| .branch (fun v => v.2.map e == some true)
      (.pop (some M.k₀) (fun v o => (v.1, o)) <|
        .push none (fun v => v.2.getD (e.symm false)) <| .goto fun _ => .inr .p)
      (.goto fun _ => .inr .r)
  | .inr .r =>
    .pop (some M.k₀) (fun v o => (v.1, o)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr .r) (.goto fun _ => .inr .m)
  | .inr .m =>
    .pop none (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (some M.k₀) (fun v => v.2.getD (e.symm false)) <| .goto fun _ => .inr .m)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin; letI := M.Γk₀Fin
  { K := Option M.K, k₀ := some M.k₀, k₁ := some M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr .p, σ := M.σ × O M, initialState := (M.initialState, none),
    Γk₀Fin := M.Γk₀Fin, m := prg M e }

def mk (a : L M) (S : St M) : ∀ k : Option M.K, List (G M k)
  | none => a | some k => S k

variable {M e}

@[simp] lemma u0 (a a' : L M) (S : St M) : Function.update (mk M a S) none a' = mk M a' S := by
  funext k; cases k <;> simp [Function.update, mk]

@[simp] lemma us (a : L M) (S : St M) (k : M.K) (v : List (M.Γ k)) :
    Function.update (mk M a S) (some k) v = mk M a (Function.update S k v) := by
  funext k'; cases k' with
  | none => simp [Function.update, mk]
  | some k' => by_cases h : k' = k <;> subst_vars <;> simp [Function.update, mk, *]

def lC (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] c.stk⟩
def cf (l : Ph) (o : O M) (a : L M) (S : St M) : (N M e).Cfg := ⟨some (.inr l), (M.initialState, o), mk M a S⟩

lemma sA (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : St M) :
    stepAux (lS M q) (v, none) (mk M [] S) = lC (e := e) (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, us]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma st1 (l : Ph) (o : O M) (a : L M) (S : St M) {d : (N M e).Cfg}
    (h : stepAux (prg M e (.inr l)) (M.initialState, o) (mk M a S) = d) :
    RIn (N M e).step (cf l o a S) (some d) 1 := ⟨1, le_rfl, congrArg some h⟩

lemma p_run (s : List Bool) (r a : L M) (o : O M) (S : St M) :
    RIn (N M e).step (cf .p o a (update S M.k₀ ((delimit s).map e.symm ++ r)))
      (some (cf .r (some (e.symm false)) ((s.map e.symm).reverse ++ a) (update S M.k₀ r))) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st1 .p o a _ (by simp [prg, stepAux, mk, cf, delimit, update_idem]; rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc, Nat.add_comm] using
      (st1 .p o a _ (by simp [prg, stepAux, mk, cf, delimit, update_idem]; rfl)).tr
        (ih (e.symm c :: a) (some (e.symm c)))

lemma r_run (t a : L M) (o : O M) (S : St M) :
    RIn (N M e).step (cf .r o a (update S M.k₀ t)) (some (cf .m none a (update S M.k₀ []))) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact st1 .r o a _ (by simp [prg, stepAux, mk, cf, update_idem]; rfl)
  | cons b t ih =>
    simpa [Nat.add_comm] using
      (st1 .r o a _ (by simp [prg, stepAux, mk, cf, update_idem]; rfl)).tr (ih (some b))

lemma m_run (a : L M) (o : O M) (S : St M) :
    RIn (N M e).step (cf .m o a S)
      (some (lC ⟨some M.main, M.initialState, update S M.k₀ (a.reverse ++ S M.k₀)⟩)) (a.length + 1) := by
  induction a generalizing o S with
  | nil => simpa using st1 .m o [] S (by simp [prg, stepAux, mk, lC]; rfl)
  | cons c a ih =>
    have h := (st1 .m o (c :: a) S (by simp [prg, stepAux, mk, cf]; rfl)).tr (ih (some c) _)
    simp only [Function.update_self, Function.update_idem, reverse_cons, append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm] at h ⊢
    exact h

lemma hhl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC, haltList]; congr 1; funext k; cases k with
  | none => rfl
  | some k =>
    by_cases h : k = M.k₁
    · subst h; simp only [mk]; split <;> [split <;> [rfl; contradiction]; contradiction]
    · simp only [mk, dif_neg h]; split
      · rename_i heq; exact absurd (Option.some.inj heq) h
      · rfl

end P

open P in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  let T := M.tm; let e := M.inputAlphabet
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N T e, inputAlphabet := e, outputAlphabet := M.outputAlphabet, time := X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1; let t := bitEncode p.2
  let E := (toEncoding (α := List Bool × List Bool)).encode p
  have he : E = delimit s ++ t := rfl
  let Z : St T := fun _ => []
  have h1 := p_run (M := T) (e := e) s (t.map e.symm) [] none Z
  have h2 := r_run (M := T) (e := e) (t.map e.symm) (s.map e.symm).reverse (some (e.symm false)) Z
  have h3 := m_run (M := T) (e := e) (s.map e.symm).reverse none (update Z T.k₀ [])
  simp only [append_nil, reverse_reverse, length_reverse, length_map, update_self, update_idem] at h1 h2 h3
  have hi : initList (N T e) (E.map e.invFun) =
      cf .p none [] (update Z T.k₀ ((delimit s).map e.symm ++ t.map e.symm)) := by
    simp only [initList, cf, he]; congr 1; funext k; cases k with
    | none => rfl
    | some k =>
      by_cases h : k = T.k₀
      · subst h; simp [P.mk, Z, Function.update, N]; rfl
      · simp [P.mk, Z, Function.update, N, h]
  have hM : Function.update Z T.k₀ (s.map e.symm) = (initList T (s.map e.invFun)).stk := by
    funext k; by_cases h : k = T.k₀ <;> subst_vars <;> simp [initList, Z, Function.update, *]
  have h4 : RIn (N T e).step (lC (initList T (s.map e.invFun)))
      (some (haltList (N T e) ((toEncoding (α := Bool)).encode (L p.1) |>.map M.outputAlphabet.invFun)))
      (M.time.eval s.length) := by
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
    refine ⟨k, hkl, ?_⟩
    have hsc : Semiconj (Option.map lC) (flip bind T.step) (flip bind (N T e).step) := by
      rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (T.m l) v S).symm]
    have hit := (hsc.iterate_right k) (some (initList T (s.map e.invFun)))
    change (flip bind (N T e).step)^[k] (Option.map lC (some _)) = _
    rw [← hit]; exact (congrArg (Option.map lC) hk).trans (congrArg some (hhl _))
  rw [hM] at h3
  have hrun := hi ▸ ((h1.tr h2).tr h3).tr h4
  have hn : E.length = 2 * s.length + 1 + t.length := by rw [he]; simp [length_delimit]
  have ev_le : M.time.eval s.length ≤ M.time.eval E.length := by
    have hle : s.length ≤ E.length := by omega
    induction M.time using Polynomial.induction_on' with
    | add _ _ hp hq => simpa using add_le_add hp hq
    | monomial _ _ => simpa using Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (X + 2 + M.time).eval E.length := by
    rw [eval_add, eval_add, eval_X, eval_ofNat]; omega
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)
