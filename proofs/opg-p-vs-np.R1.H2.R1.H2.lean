import OMAReductions.R_opg_p_vs_np_R1_H2_R1

/-!
# Polynomial-time verification of a prefix certificate

The verifier parses into a reversed query, a reversed word and the remaining
suffix. Malformed inputs set a sticky rejection flag. The machine simulates f
on the word, storing another copy for the prefix test. It assembles the
proposed query in reverse while checking the prefix, and compares the two
reversed queries. All scans have length bounded by the original input and
the polynomial output bound of f.

The subroutine embedding, timing and output length bounds are from
@mcmorrod-web, PR #167253. The transfer lemmas adapt the same file's
mapFst machine.
-/

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d3e98762739a202f40f7148bda2b8d4b89fe4fa/proofs/ComplexityTheory.P_ne_NP.R5.H1.lean (via LTS Wiki)

open Computability StateTransition Turing OMA.S_opg_p_vs_np

namespace PrefixVerifier

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inl [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

def embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f => simp [embedStmt, TM2.stepAux]
  | halt => simp [embedStmt, TM2.stepAux]

lemma iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h; cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩; rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h; nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

def evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h1; omega
      · simp only [Function.update_of_ne hk] at h1; omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]; have := ih₂ v S; omega
      · simp only [cond_true]; have := ih₁ v S; omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

def tmMaxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma stmtMaxPushes_le_tmMaxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tmMaxPushes tm := by
  unfold tmMaxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tmMaxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h; nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_tmMaxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tmMaxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tmMaxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tmMaxPushes tm + steps * tmMaxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tmMaxPushes tm := by rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList; dsimp only; split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (tmMaxPushes h.tm)

lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    simpa using initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
  rw [hhalt] at hlen
  have hmul : hout.steps * tmMaxPushes h.tm ≤ h.time.eval (eα a).length * tmMaxPushes h.tm :=
    Nat.mul_le_mul_right _ hout.steps_le_m
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

private def tapes (src query rev word candidate : List Bool) : Fin 5 → List Bool
  | 0 => src
  | 1 => query
  | 2 => rev
  | 3 => word
  | 4 => candidate

private lemma upd_src (src query rev word candidate v : List Bool) :
    Function.update (tapes src query rev word candidate) 0 v =
      tapes v query rev word candidate := by
  funext k; fin_cases k <;> rfl

private lemma upd_query (src query rev word candidate v : List Bool) :
    Function.update (tapes src query rev word candidate) 1 v =
      tapes src v rev word candidate := by
  funext k; fin_cases k <;> rfl

private lemma upd_rev (src query rev word candidate v : List Bool) :
    Function.update (tapes src query rev word candidate) 2 v =
      tapes src query v word candidate := by
  funext k; fin_cases k <;> rfl

private lemma upd_word (src query rev word candidate v : List Bool) :
    Function.update (tapes src query rev word candidate) 3 v =
      tapes src query rev v candidate := by
  funext k; fin_cases k <;> rfl

private lemma upd_candidate (src query rev word candidate v : List Bool) :
    Function.update (tapes src query rev word candidate) 4 v =
      tapes src query rev word v := by
  funext k; fin_cases k <;> rfl

private def parse : List Bool → Bool → Option (List Bool × List Bool) :=
  List.rec (fun _ => none) (fun b t rest data =>
    if data then (rest false).map (fun r => (b :: r.1, r.2))
    else if b then rest true else some ([], t))

private def decode : List Bool → Bool × List Bool × List Bool
  | [] => (false, [], [])
  | [true] => (false, [], [])
  | false :: w => (true, [], w)
  | true :: b :: w =>
    let r := decode w
    (r.1, b :: r.2.1, r.2.2)

private lemma decode_spec (w : List Bool) :
    parse w false = (if (decode w).1 then some (decode w).2 else none) ∧
    (decode w).2.1.length + (decode w).2.2.length ≤ w.length := by
  induction w using decode.induct with
  | case1 => exact ⟨rfl, le_rfl⟩
  | case2 => exact ⟨rfl, by decide⟩
  | case3 t => exact ⟨rfl, by simp [decode]⟩
  | case4 b t ih =>
    constructor
    · change (parse t false).map (fun r => (b :: r.1, r.2)) = _
      rw [ih.1, decode]
      cases (decode t).1 <;> rfl
    · simp only [decode, List.length_cons]
      have := ih.2
      omega

private lemma eq_scan (b : Bool) (l r : List Bool) :
    decide (r = b :: l) = ((r.head? == some b) && decide (r.tail = l)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  cases r <;> simp

private lemma prefix_scan (b : Bool) (l r : List Bool) :
    decide ((b :: l) <+: r) = ((r.head? == some b) && decide (l <+: r.tail)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  cases r with
  | nil => simp
  | cons x xs => simp only [List.cons_prefix_cons, List.head?_cons, List.tail_cons,
      Option.some.injEq, eq_comm (a := b) (b := x)]

private lemma rev_cons (b : Bool) (l q : List Bool) :
    (encodeBitsWithEnd (b :: l)).reverse ++ q =
      (encodeBitsWithEnd l).reverse ++ b :: true :: q := by
  simp [encodeBitsWithEnd]

end PrefixVerifier

open PrefixVerifier

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H2 := by
  intro f hf
  obtain ⟨m⟩ := hf
  let M := m.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := Fin 5 ⊕ M.K
      k₀ := .inl 0
      k₁ := .inl 0
      Γ := Sum.elim (fun _ => Bool) M.Γ
      Λ := Fin 9 ⊕ M.Λ
      main := .inl 0
      σ := (Option Bool × Bool) × M.σ
      initialState := ((none, true), M.initialState)
      Γk₀Fin := Bool.fintype
      m := fun
        | .inr l => embedStmt (Γ_H := fun _ : Fin 5 => Bool) (fun _ => 4) (M.m l)
        -- Read the first field of the verifier input into its own stack.
        | .inl 0 =>
            .pop (.inl 0) (fun s o => ((o, true), s.2))
              (.branch (fun s => s.1.1 == some true)
                (.pop (.inl 0) (fun s o => ((o, true), s.2))
                  (.push (.inl 1) (fun s => s.1.1.getD false)
                    (.load (fun s => ((none, true), s.2)) (.goto fun _ => .inl 0))))
                (.load (fun s => ((none, true), s.2)) (.goto fun _ => .inl 1)))
        | .inl 1 =>
            .pop (.inl 0) (fun s (o : Option Bool) => ((none, decide (o = some false)), s.2))
              (.goto fun _ => .inl 2)
        -- An empty stack while reading either a marker or a bit rejects.
        | .inl 2 =>
            .pop (.inl 0) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1 == some true)
                (.pop (.inl 0) (fun s o => ((o, s.1.2), s.2))
                  (.branch (fun s => s.1.1.isSome)
                    (.push (.inl 2) (fun s => s.1.1.getD false)
                      (.load (fun s => ((none, s.1.2), s.2)) (.goto fun _ => .inl 2)))
                    (.load (fun s => ((none, false), s.2)) (.goto fun _ => .inl 3))))
                (.load (fun s => ((none, s.1.2 && s.1.1.isSome), s.2)) (.goto fun _ => .inl 3)))
        -- Load the embedded machine and save the same word for the prefix check.
        | .inl 3 =>
            .pop (.inl 2) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (.inl 3) (fun s => s.1.1.getD false)
                  (.push (.inr M.k₀) (fun s => m.inputAlphabet.invFun (s.1.1.getD false))
                    (.load (fun s => ((none, s.1.2), s.2)) (.goto fun _ => .inl 3))))
                (.goto fun _ => .inr M.main))
        -- Delimit f's output in reverse order on the candidate stack.
        | .inl 4 =>
            .pop (.inr M.k₁) (fun s o => ((o.map m.outputAlphabet, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (.inl 4) (fun _ => true)
                  (.push (.inl 4) (fun s => s.1.1.getD false)
                    (.load (fun s => ((none, s.1.2), s.2)) (.goto fun _ => .inl 4))))
                (.push (.inl 4) (fun _ => false) (.goto fun _ => .inl 5)))
        -- Scan the suffix against the saved word, then require one further true bit.
        | .inl 5 =>
            .pop (.inl 0) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.push (.inl 4) (fun s => s.1.1.getD false)
                  (.pop (.inl 3) (fun s (o : Option Bool) => ((none, s.1.2 && (o == s.1.1)), s.2))
                    (.goto fun _ => .inl 5)))
                (.pop (.inl 3) (fun s (o : Option Bool) => ((none, s.1.2 && (o == some true)), s.2))
                  (.goto fun _ => .inl 6)))
        | .inl 6 =>
            .pop (.inl 3) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.load (fun s => ((none, s.1.2), s.2)) (.goto fun _ => .inl 6))
                (.goto fun _ => .inl 7))
        -- Equality must exhaust both stacks.
        | .inl 7 =>
            .pop (.inl 4) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.pop (.inl 1) (fun s (o : Option Bool) => ((none, s.1.2 && (o == s.1.1)), s.2))
                  (.goto fun _ => .inl 7))
                (.peek (.inl 1) (fun s o => ((none, s.1.2 && o.isNone), s.2))
                  (.goto fun _ => .inl 8)))
        | .inl 8 =>
            .pop (.inl 1) (fun s o => ((o, s.1.2), s.2))
              (.branch (fun s => s.1.1.isSome)
                (.load (fun s => ((none, s.1.2), s.2)) (.goto fun _ => .inl 8))
                (.push (.inl 0) (fun s => s.1.2)
                  (.load (fun s => ((none, true), s.2)) .halt))) }
  have queryPass : ∀ (l rest q : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 0), ((none, true), M.initialState),
           mkStk (tapes (encodeBitsWithEnd l ++ rest) q [] [] []) (fun _ => [])⟩
        (some ⟨some (.inl 1), ((none, true), M.initialState),
           mkStk (tapes rest (l.reverse ++ q) [] [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro rest q
        have hs : tm.step ⟨some (.inl 0), ((none, true), M.initialState),
           mkStk (tapes (encodeBitsWithEnd [] ++ rest) q [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 1), ((none, true), M.initialState),
           mkStk (tapes rest q [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons, encodeBitsWithEnd, List.cons_append]
          simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_src]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest q
        have hs : tm.step ⟨some (.inl 0), ((none, true), M.initialState),
           mkStk (tapes (encodeBitsWithEnd (b :: l) ++ rest) q [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 0), ((none, true), M.initialState),
           mkStk (tapes (encodeBitsWithEnd l ++ rest) (b :: q) [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons, encodeBitsWithEnd, List.cons_append]
          simp only [beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_src, update_mkStk_inl, upd_src, update_mkStk_inl, upd_query]; rfl
        have hr := ih rest (b :: q)
        have he : l.reverse ++ b :: q = (b :: l).reverse ++ q := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have tag (l q : List Bool) : tm.step ⟨some (.inl 1), ((none, true), M.initialState),
           mkStk (tapes l q [] [] []) (fun _ => [])⟩ =
      some ⟨some (.inl 2), ((none, decide (l.head? = some false)), M.initialState),
           mkStk (tapes l.tail q [] [] []) (fun _ => [])⟩ := by
    change some (TM2.stepAux (tm.m (.inl 1)) _ _) = _
    dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
      List.head?_nil, List.tail_nil, List.tail_cons]
    congr 1; congr 1; erw [update_mkStk_inl, upd_src]
  have endMarker (l q r : List Bool) (v : Bool) : tm.step ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes (false :: l) q r [] []) (fun _ => [])⟩ =
      some ⟨some (.inl 3), ((none, v), M.initialState),
           mkStk (tapes l q r [] []) (fun _ => [])⟩ := by
    change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
    dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
      List.head?_nil, List.tail_nil, List.tail_cons]
    simp only [show ((some false : Option Bool) == some true) = false from rfl, cond_false]
    simp only [Option.isSome_some, Bool.and_true]
    congr 1; congr 1; erw [update_mkStk_inl, upd_src]
  have certPass : ∀ (l q r : List Bool) (v : Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes l q r [] []) (fun _ => [])⟩
        (some ⟨some (.inl 3), ((none, v && (decode l).1), M.initialState),
           mkStk (tapes (decode l).2.2 q ((decode l).2.1.reverse ++ r) [] []) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l using List.twoStepInduction with
    | nil =>
        intro q r v
        have hs : tm.step ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes [] q r [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 3), ((none, false), M.initialState),
           mkStk (tapes [] q r [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [show ((none : Option Bool) == some true) = false from rfl, cond_false,
            Option.isSome_none, Bool.and_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_src]
        simp only [decode, Bool.and_false, List.reverse_nil, List.nil_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | singleton x =>
        intro q r v
        cases x with
        | false =>
          simp only [decode, Bool.and_true, List.reverse_nil, List.nil_append]
          exact evalsToInTime_mono (evalsToInTime_step (endMarker [] q r v)
            (EvalsToInTime.refl _ _)) (by simp)
        | true =>
          have hs : tm.step ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes [true] q r [] []) (fun _ => [])⟩ =
              some ⟨some (.inl 3), ((none, false), M.initialState),
           mkStk (tapes [] q r [] []) (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
            dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
              List.head?_nil, List.tail_nil, List.tail_cons]
            simp only [beq_self_eq_true, cond_true]
            change some (bif (none : Option Bool).isSome then _ else _) = _
            simp only [Option.isSome_none, cond_false]
            congr 1; congr 1; erw [update_mkStk_inl, upd_src, update_mkStk_inl, upd_src]; rfl
          simp only [decode, Bool.and_false, List.reverse_nil, List.nil_append]
          exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
    | cons_cons x b l ih _ =>
        intro q r v
        cases x with
        | false =>
          simp only [decode, Bool.and_true, List.reverse_nil, List.nil_append]
          exact evalsToInTime_mono (evalsToInTime_step (endMarker (b :: l) q r v)
            (EvalsToInTime.refl _ _)) (by simp)
        | true =>
          have hs : tm.step ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes (true :: b :: l) q r [] []) (fun _ => [])⟩ =
              some ⟨some (.inl 2), ((none, v), M.initialState),
           mkStk (tapes l q (b :: r) [] []) (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m (.inl 2)) _ _) = _
            dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
              List.head?_nil, List.tail_nil, List.tail_cons]
            simp only [beq_self_eq_true, cond_true, Option.isSome_some]
            congr 1; congr 1; erw [update_mkStk_inl, upd_src, update_mkStk_inl, upd_src, update_mkStk_inl, upd_rev]; rfl
          have hr := ih q (b :: r) v
          simp only [decode, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact evalsToInTime_mono (evalsToInTime_step hs hr) (by simp)
  have load (p q : List Bool) (v : Bool) : ∀ (l a : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 3), ((none, v), M.initialState),
           mkStk (tapes p q l a []) (initList M (a.map m.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.inr M.main), ((none, v), M.initialState),
           mkStk (tapes p q [] (l.reverse ++ a) []) (initList M ((l.reverse ++ a).map m.inputAlphabet.invFun)).stk⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro a
        have hs : tm.step ⟨some (.inl 3), ((none, v), M.initialState),
           mkStk (tapes p q [] a []) (initList M (a.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inr M.main), ((none, v), M.initialState),
           mkStk (tapes p q [] a []) (initList M (a.map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_rev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro a
        have hs : tm.step ⟨some (.inl 3), ((none, v), M.initialState),
           mkStk (tapes p q (b :: l) a []) (initList M (a.map m.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 3), ((none, v), M.initialState),
           mkStk (tapes p q l (b :: a) []) (initList M ((b :: a).map m.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 3)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_rev, update_mkStk_inl, upd_word, update_mkStk_inr]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hr := ih (b :: a)
        have he : l.reverse ++ b :: a = (b :: l).reverse ++ a := by simp
        rw [he] at hr; exact evalsToInTime_step hs hr
  have output (p q a : List Bool) (v : Bool) : ∀ (l c : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 4), ((none, v), M.initialState),
           mkStk (tapes p q [] a c) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩
        (some ⟨some (.inl 5), ((none, v), M.initialState),
           mkStk (tapes p q [] a ((encodeBitsWithEnd l).reverse ++ c)) (fun _ => [])⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro c
        have hhd : (haltList M ([].map m.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
        have hs : tm.step ⟨some (.inl 4), ((none, v), M.initialState),
           mkStk (tapes p q [] a c) (haltList M ([].map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 5), ((none, v), M.initialState),
           mkStk (tapes p q [] a (false :: c)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          rw [hhd]
          simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_candidate]
          dsimp only [mkStk]; congr 1
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp
          · simp [haltList, hk]
        simp only [encodeBitsWithEnd, List.reverse_singleton, List.singleton_append]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro c
        have hhd : (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk M.k₁ =
            m.outputAlphabet.invFun b :: l.map m.outputAlphabet.invFun := by simp [haltList]
        have hs : tm.step ⟨some (.inl 4), ((none, v), M.initialState),
           mkStk (tapes p q [] a c) (haltList M ((b :: l).map m.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (.inl 4), ((none, v), M.initialState),
           mkStk (tapes p q [] a (b :: true :: c)) (haltList M (l.map m.outputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (.inl 4)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inr, update_mkStk_inl, upd_candidate, update_mkStk_inl, upd_candidate]
          dsimp only [mkStk]; congr 1
          · simp [m.outputAlphabet.apply_symm_apply]; rfl
          funext k
          by_cases hk : k = M.k₁
          · subst hk; simp [haltList]
          · simp [haltList, hk]
        rw [rev_cons]
        exact evalsToInTime_step hs (ih (b :: true :: c))
  have clearWord (q c : List Bool) (v : Bool) : ∀ (a : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 6), ((none, v), M.initialState),
           mkStk (tapes [] q [] a c) (fun _ => [])⟩
        (some ⟨some (.inl 7), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] c) (fun _ => [])⟩)
        (a.length + 1) := by
    intro a
    induction a with
    | nil =>
        have hs : tm.step ⟨some (.inl 6), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] c) (fun _ => [])⟩ =
            some ⟨some (.inl 7), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] c) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_word]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b a ih =>
        have hs : tm.step ⟨some (.inl 6), ((none, v), M.initialState),
           mkStk (tapes [] q [] (b :: a) c) (fun _ => [])⟩ =
            some ⟨some (.inl 6), ((none, v), M.initialState),
           mkStk (tapes [] q [] a c) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 6)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_word]
        exact evalsToInTime_step hs ih
  have discard (v : Bool) : ∀ (q : List Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 8), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] []) (fun _ => [])⟩
        (some ⟨none, ((none, true), M.initialState),
           mkStk (tapes [v] [] [] [] []) (fun _ => [])⟩)
        (q.length + 1) := by
    intro q
    induction q with
    | nil =>
        have hs : tm.step ⟨some (.inl 8), ((none, v), M.initialState),
           mkStk (tapes [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, ((none, true), M.initialState),
           mkStk (tapes [v] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query, update_mkStk_inl, upd_src]; rfl
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b q ih =>
        have hs : tm.step ⟨some (.inl 8), ((none, v), M.initialState),
           mkStk (tapes [] (b :: q) [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 8), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 8)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_query]
        exact evalsToInTime_step hs ih
  have scanPrefix (q : List Bool) : ∀ (p a c : List Bool) (v : Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 5), ((none, v), M.initialState),
           mkStk (tapes p q [] a c) (fun _ => [])⟩
        (some ⟨some (.inl 7), ((none, v && decide ((p ++ [true]) <+: a)), M.initialState),
           mkStk (tapes [] q [] [] (p.reverse ++ c)) (fun _ => [])⟩)
        (p.length + a.length + 2) := by
    intro p
    induction p with
    | nil =>
        intro a c v
        have hs : tm.step ⟨some (.inl 5), ((none, v), M.initialState),
           mkStk (tapes [] q [] a c) (fun _ => [])⟩ =
            some ⟨some (.inl 6), ((none, v && (a.head? == some true)), M.initialState),
           mkStk (tapes [] q [] a.tail c) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_src, update_mkStk_inl, upd_word]; rfl
        have hu := evalsToInTime_step hs (clearWord q c _ a.tail)
        have he : decide ([true] <+: a) = (a.head? == some true) := by
          rw [prefix_scan]; simp
        rw [List.nil_append, he, List.reverse_nil, List.nil_append]
        exact evalsToInTime_mono hu (by simp)
    | cons b p ih =>
        intro a c v
        have hs : tm.step ⟨some (.inl 5), ((none, v), M.initialState),
           mkStk (tapes (b :: p) q [] a c) (fun _ => [])⟩ =
            some ⟨some (.inl 5), ((none, v && (a.head? == some b)), M.initialState),
           mkStk (tapes p q [] a.tail (b :: c)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 5)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_src, update_mkStk_inl, upd_candidate, update_mkStk_inl, upd_word]; rfl
        have hu := evalsToInTime_step hs (ih a.tail (b :: c) _)
        rw [List.cons_append, prefix_scan, ← Bool.and_assoc, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact evalsToInTime_mono hu (by simp; omega)
  have scanEq : ∀ (c q : List Bool) (v : Bool),
      EvalsToInTime tm.step
        ⟨some (.inl 7), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] c) (fun _ => [])⟩
        (some ⟨none, ((none, true), M.initialState),
           mkStk (tapes [v && decide (q = c)] [] [] [] []) (fun _ => [])⟩)
        (c.length + q.length + 2) := by
    intro c
    induction c with
    | nil =>
        intro q v
        have hs : tm.step ⟨some (.inl 7), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] []) (fun _ => [])⟩ =
            some ⟨some (.inl 8), ((none, v && q.head?.isNone), M.initialState),
           mkStk (tapes [] q [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_candidate]
        have hu := evalsToInTime_step hs (discard _ q)
        have he : decide (q = []) = q.head?.isNone := by cases q <;> simp
        rw [he]
        exact evalsToInTime_mono hu (by simp)
    | cons b c ih =>
        intro q v
        have hs : tm.step ⟨some (.inl 7), ((none, v), M.initialState),
           mkStk (tapes [] q [] [] (b :: c)) (fun _ => [])⟩ =
            some ⟨some (.inl 7), ((none, v && (q.head? == some b)), M.initialState),
           mkStk (tapes [] q.tail [] [] c) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (.inl 7)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, tapes, Sum.elim, List.head?_cons,
            List.head?_nil, List.tail_nil, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_candidate, update_mkStk_inl, upd_query]; rfl
        have hu := evalsToInTime_step hs (ih q.tail _)
        rw [eq_scan, ← Bool.and_assoc]
        exact evalsToInTime_mono hu (by simp; omega)
  have hnilM : (initList M ([].map m.inputAlphabet.invFun)).stk = fun _ => [] := by
    funext k; unfold initList; dsimp only; split_ifs with hk
    · cases hk; rfl
    · rfl
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := m.time + Polynomial.C 3 * outputPoly m + Polynomial.C 9 * Polynomial.X + Polynomial.C 12
    outputsFun := fun ⟨q, w⟩ => by
      let t := decide (w.head? = some false)
      let d := decode w.tail
      let a := d.2.1
      let p := d.2.2
      let v := t && d.1
      let u := v && decide ((p ++ [true]) <+: a)
      let c := encodeBitPair (f a, p)
      let result := u && decide (q.reverse = c.reverse)
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (encodeBitPair (q, w))) =
          ⟨some (.inl 0), ((none, true), M.initialState),
           mkStk (tapes (encodeBitsWithEnd q ++ w) [] [] [] []) (fun _ => [])⟩ := by
        unfold initList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk, tapes, encodeBitPair]; try rfl)
        | inr k => simp [tm, mkStk]
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (encodeBool result)) =
          ⟨none, ((none, true), M.initialState),
           mkStk (tapes [result] [] [] [] []) (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k; cases k with
        | inl k => fin_cases k <;> (simp [tm, mkStk, tapes]; try rfl)
        | inr k => simp [tm, mkStk]
      have hspec : (t && (parse w.tail false).any (fun r =>
          decide (q = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) = result := by
        rw [(decode_spec w.tail).1]
        unfold result c u v p a d
        cases hv : (decode w.tail).1 <;>
          simp [List.reverse_inj, Bool.and_assoc, Bool.and_comm]
      have r1 := queryPass q w []
      rw [List.append_nil] at r1
      have r2 := evalsToInTime_step (tag w q.reverse) (certPass w.tail q.reverse [] t)
      rw [List.append_nil] at r2
      have r3 := load p q.reverse v a.reverse []
      rw [hnilM, List.reverse_reverse, List.append_nil, List.length_reverse] at r3
      have r4 := evalsToInTime_embed (Γ_H := fun _ : Fin 5 => Bool) (fun _ => 4)
        tm.m (fun _ => rfl) (none, v) (tapes p q.reverse [] a []) (m.outputsFun a)
      have r5 := output p q.reverse a v (f a) []
      rw [List.append_nil] at r5
      have r6 := scanPrefix q.reverse p a (encodeBitsWithEnd (f a)).reverse v
      have hc : p.reverse ++ (encodeBitsWithEnd (f a)).reverse = c.reverse := by
        rw [← List.reverse_append]; rfl
      rw [hc] at r6
      have r7 := scanEq c.reverse q.reverse u
      have run := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans r1 r2)
        (evalsToInTime_trans r3 r4)) (evalsToInTime_trans (evalsToInTime_trans r5 r6) r7)
      rw [← hinit, ← hhalt, ← hspec] at run
      exact evalsToInTime_mono run (by
        have hd : a.length + p.length ≤ w.tail.length := (decode_spec w.tail).2
        have hpair := OMA.R_opg_p_vs_np_R1_H2_R1.pair_length q w
        have hcLen : c.length = 2 * (f a).length + 1 + p.length :=
          OMA.R_opg_p_vs_np_R1_H2_R1.pair_length _ _
        have ha : a.length ≤ (encodeBitPair (q, w)).length := by
          simp only [List.length_tail] at hd
          omega
        have htime := poly_eval_mono m.time ha
        have hout : (f a).length ≤ (outputPoly m).eval (encodeBitPair (q,w)).length :=
          (output_length_le_outputPoly m a).trans (poly_eval_mono (outputPoly m) ha)
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
          id_eq, List.length_reverse]
        simp only [List.length_tail] at hd ⊢
        omega) }⟩

