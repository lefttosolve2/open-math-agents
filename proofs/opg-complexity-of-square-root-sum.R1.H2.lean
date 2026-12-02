import OMAReductions.R_opg_complexity_of_square_root_sum_R1

/-!
# Proof of `opg-complexity-of-square-root-sum.R1.H2`

We prove that preprocessing away zero radicands `(t, l) ↦ (t, l.filter (fun a => a != 0))`
preserves polynomial-time computability under `encodeInstance`:
1. We prove polynomial-time composition `tm2Comp` for `Turing.TM2ComputableInPolyTime`
   (over any inhabited intermediate alphabet).
2. We build a 3-stack, 4-label linear-time `FinTM2` machine over `Computability.Γ'` that copies
   the threshold block verbatim, skips empty comma-only blocks (which encode `0`), copies every
   nonempty radicand block verbatim, and reverses onto the output stack.
3. Composing this linear-time preprocessor with any polynomial-time solver `g` proves `H2`.
-/

namespace OMA.OpGSqrtSumR1H2

open Computability StateTransition Turing
open OMA.S_opg_complexity_of_square_root_sum

section Helpers

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section Composition

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

private lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

private lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

private def fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (CompStack K₁ K₂) :=
  Fintype.ofEquiv (Unit ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl () => .scratch
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .scratch => .inl ()
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CompLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .rev1
        | .inl 1 => .rev2
        | .inl 2 => .done
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .rev1 => .inl 0
        | .rev2 => .inl 1
        | .done => .inl 2
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private theorem tm2Comp
    {α β γ αΓ βΓ γΓ : Type} [Inhabited βΓ]
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  letI : Fintype M₁.K := M₁.kFin
  letI : Fintype M₂.K := M₂.kFin
  letI : Fintype M₁.Λ := M₁.ΛFin
  letI : Fintype M₂.Λ := M₂.ΛFin
  letI : Fintype M₁.σ := M₁.σFin
  letI : Fintype M₂.σ := M₂.σFin
  letI : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  letI : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
  letI : Fintype βΓ := Fintype.ofEquiv (M₂.Γ M₂.k₀) h2.inputAlphabet
  letI : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  letI : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  let b0 : βΓ := default
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ βΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option βΓ × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD b0)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD b0))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List βΓ),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1
          congr 1
          erw [update_mkCompStk_left]
          congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1
          congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List βΓ),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1
          congr 1
          erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1
          congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by
        simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end Composition

section StripZerosMachine

private inductive ZStack
  | inp
  | rev
  | out
  deriving DecidableEq

private inductive ZLabel
  | copyThresh
  | filterStart
  | filterRest
  | revOut
  deriving DecidableEq

private def fintypeZStack : Fintype ZStack :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun
        | 0 => .inp
        | 1 => .rev
        | 2 => .out
      invFun := fun
        | .inp => 0
        | .rev => 1
        | .out => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def fintypeZLabel : Fintype ZLabel :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | 0 => .copyThresh
        | 1 => .filterStart
        | 2 => .filterRest
        | 3 => .revOut
      invFun := fun
        | .copyThresh => 0
        | .filterStart => 1
        | .filterRest => 2
        | .revOut => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private def mkZStk (i r o : List Γ') : ∀ _ : ZStack, List Γ'
  | .inp => i
  | .rev => r
  | .out => o

private def stripZerosFinTM2 : FinTM2 :=
  letI : Fintype ZStack := fintypeZStack
  letI : Fintype ZLabel := fintypeZLabel
  { K := ZStack
    k₀ := .inp
    k₁ := .out
    Γ := fun _ => Γ'
    Λ := ZLabel
    main := .copyThresh
    σ := Option Γ'
    initialState := none
    Γk₀Fin := inferInstance
    m := fun
      | .copyThresh =>
          .pop .inp (fun _ o => o)
            (.branch (fun o => o.isSome)
              (.push .rev (fun o => o.getD .blank)
                (.branch (fun o => o == some .comma)
                  (.load (fun _ => none) (.goto fun _ => .filterStart))
                  (.load (fun _ => none) (.goto fun _ => .copyThresh))))
              (.load (fun _ => none) (.goto fun _ => .revOut)))
      | .filterStart =>
          .pop .inp (fun _ o => o)
            (.branch (fun o => o.isSome)
              (.branch (fun o => o == some .comma)
                (.load (fun _ => none) (.goto fun _ => .filterStart))
                (.push .rev (fun o => o.getD .blank)
                  (.load (fun _ => none) (.goto fun _ => .filterRest))))
              (.load (fun _ => none) (.goto fun _ => .revOut)))
      | .filterRest =>
          .pop .inp (fun _ o => o)
            (.branch (fun o => o.isSome)
              (.push .rev (fun o => o.getD .blank)
                (.branch (fun o => o == some .comma)
                  (.load (fun _ => none) (.goto fun _ => .filterStart))
                  (.load (fun _ => none) (.goto fun _ => .filterRest))))
              (.load (fun _ => none) (.goto fun _ => .revOut)))
      | .revOut =>
          .pop .rev (fun _ o => o)
            (.branch (fun o => o.isSome)
              (.push .out (fun o => o.getD .blank)
                (.load (fun _ => none) (.goto fun _ => .revOut)))
              (.load (fun _ => none) .halt)) }

private lemma some_bit_beq_comma (b : Bool) : (some (Γ'.bit b) == some Γ'.comma) = false := by
  cases b <;> rfl

private lemma encodeNat_ne_nil_of_ne_zero {a : ℕ} (ha : a ≠ 0) :
    Computability.encodeNat a ≠ [] := by
  unfold Computability.encodeNat
  rcases h : (a : Num) with _ | p
  · exfalso
    apply ha
    have h0 : ((a : Num) : ℕ) = 0 := by rw [h]; rfl
    simpa [Num.to_of_nat] using h0
  · exact Computability.encodePosNum_nonempty p

private def eval_copyThresh_bits :
    ∀ (bs : List Bool) (rest acc : List Γ'),
      EvalsToInTime stripZerosFinTM2.step
        ⟨some .copyThresh, none, mkZStk (bs.map Γ'.bit ++ [Γ'.comma] ++ rest) acc []⟩
        (some ⟨some .filterStart, none,
          mkZStk rest ((bs.map Γ'.bit ++ [Γ'.comma]).reverse ++ acc) []⟩)
        (bs.length + 1)
  | [], rest, acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .copyThresh, none, mkZStk ([Γ'.comma] ++ rest) acc []⟩ =
          some ⟨some .filterStart, none, mkZStk rest (Γ'.comma :: acc) []⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .copyThresh) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.singleton_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
          beq_self_eq_true]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: bs, rest, acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .copyThresh, none,
            mkZStk ((b :: bs).map Γ'.bit ++ [Γ'.comma] ++ rest) acc []⟩ =
          some ⟨some .copyThresh, none,
            mkZStk (bs.map Γ'.bit ++ [Γ'.comma] ++ rest) (Γ'.bit b :: acc) []⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .copyThresh) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.map_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
          some_bit_beq_comma, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_copyThresh_bits bs rest (Γ'.bit b :: acc)
      have heq : (bs.map Γ'.bit ++ [Γ'.comma]).reverse ++ Γ'.bit b :: acc =
          ((b :: bs).map Γ'.bit ++ [Γ'.comma]).reverse ++ acc := by
        simp [List.append_assoc]
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private def eval_filterRest_bits :
    ∀ (bs : List Bool) (rest acc : List Γ'),
      EvalsToInTime stripZerosFinTM2.step
        ⟨some .filterRest, none, mkZStk (bs.map Γ'.bit ++ [Γ'.comma] ++ rest) acc []⟩
        (some ⟨some .filterStart, none,
          mkZStk rest ((bs.map Γ'.bit ++ [Γ'.comma]).reverse ++ acc) []⟩)
        (bs.length + 1)
  | [], rest, acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .filterRest, none, mkZStk ([Γ'.comma] ++ rest) acc []⟩ =
          some ⟨some .filterStart, none, mkZStk rest (Γ'.comma :: acc) []⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .filterRest) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.singleton_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
          beq_self_eq_true]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: bs, rest, acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .filterRest, none,
            mkZStk ((b :: bs).map Γ'.bit ++ [Γ'.comma] ++ rest) acc []⟩ =
          some ⟨some .filterRest, none,
            mkZStk (bs.map Γ'.bit ++ [Γ'.comma] ++ rest) (Γ'.bit b :: acc) []⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .filterRest) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.map_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, cond_true, Option.getD_some,
          some_bit_beq_comma, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_filterRest_bits bs rest (Γ'.bit b :: acc)
      have heq : (bs.map Γ'.bit ++ [Γ'.comma]).reverse ++ Γ'.bit b :: acc =
          ((b :: bs).map Γ'.bit ++ [Γ'.comma]).reverse ++ acc := by
        simp [List.append_assoc]
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private def eval_filterStart_list :
    ∀ (l : List ℕ) (acc : List Γ'),
      EvalsToInTime stripZerosFinTM2.step
        ⟨some .filterStart, none, mkZStk (l.flatMap encodeNumber) acc []⟩
        (some ⟨some .revOut, none,
          mkZStk [] (((l.filter (fun a => a != 0)).flatMap encodeNumber).reverse ++ acc) []⟩)
        ((l.flatMap encodeNumber).length + 1)
  | [], acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .filterStart, none, mkZStk [] acc []⟩ =
          some ⟨some .revOut, none, mkZStk [] acc []⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .filterStart) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | a :: t, acc => by
      by_cases ha : a = 0
      · subst ha
        have hstep : stripZerosFinTM2.step
            ⟨some .filterStart, none, mkZStk (Γ'.comma :: t.flatMap encodeNumber) acc []⟩ =
            some ⟨some .filterStart, none, mkZStk (t.flatMap encodeNumber) acc []⟩ := by
          change some (TM2.stepAux (stripZerosFinTM2.m .filterStart) _ _) = _
          simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, beq_self_eq_true]
          congr 1; congr 1; funext k; cases k <;> rfl
        have hrest := eval_filterStart_list t acc
        have h0 : encodeNumber 0 = [Γ'.comma] := rfl
        have h1 : (0 :: t).flatMap encodeNumber = Γ'.comma :: t.flatMap encodeNumber := by
          simp [List.flatMap_cons, h0]
        have h2 : (0 :: t).filter (fun x => x != 0) = t.filter (fun x => x != 0) := by
          simp
        rw [h1, h2, List.length_cons]
        exact evalsToInTime_mono (evalsToInTime_step hstep hrest) (by omega)
      · have hne_bits : Computability.encodeNat a ≠ [] := encodeNat_ne_nil_of_ne_zero ha
        rcases hbits : Computability.encodeNat a with _ | ⟨b, bs⟩
        · exact absurd hbits hne_bits
        · have henc_a : encodeNumber a = Γ'.bit b :: (bs.map Γ'.bit ++ [Γ'.comma]) := by
            simp [encodeNumber, hbits]
          have hstep : stripZerosFinTM2.step
              ⟨some .filterStart, none,
                mkZStk (Γ'.bit b :: (bs.map Γ'.bit ++ [Γ'.comma] ++ t.flatMap encodeNumber))
                  acc []⟩ =
              some ⟨some .filterRest, none,
                mkZStk (bs.map Γ'.bit ++ [Γ'.comma] ++ t.flatMap encodeNumber)
                  (Γ'.bit b :: acc) []⟩ := by
            change some (TM2.stepAux (stripZerosFinTM2.m .filterStart) _ _) = _
            simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond_true, some_bit_beq_comma, cond_false,
              Option.getD_some]
            congr 1; congr 1; funext k; cases k <;> rfl
          have hmid := eval_filterRest_bits bs (t.flatMap encodeNumber) (Γ'.bit b :: acc)
          have hrev_a : (bs.map Γ'.bit ++ [Γ'.comma]).reverse ++ Γ'.bit b :: acc =
              (encodeNumber a).reverse ++ acc := by
            rw [henc_a]
            simp [List.append_assoc]
          rw [hrev_a] at hmid
          have htail := eval_filterStart_list t ((encodeNumber a).reverse ++ acc)
          have hne_bool : (a != 0) = true := bne_iff_ne.mpr ha
          have hfilt : (a :: t).filter (fun x => x != 0) = a :: t.filter (fun x => x != 0) := by
            simp [hne_bool]
          have hrev_all :
              ((t.filter (fun x => x != 0)).flatMap encodeNumber).reverse ++
                ((encodeNumber a).reverse ++ acc) =
              (((a :: t).filter (fun x => x != 0)).flatMap encodeNumber).reverse ++ acc := by
            rw [hfilt, List.flatMap_cons, List.reverse_append, List.append_assoc]
          rw [hrev_all] at htail
          have hcomb := (evalsToInTime_step hstep hmid).trans _ _ _ _ _ _ htail
          have hflat : (a :: t).flatMap encodeNumber =
              Γ'.bit b :: (bs.map Γ'.bit ++ [Γ'.comma] ++ t.flatMap encodeNumber) := by
            rw [List.flatMap_cons, henc_a, List.cons_append, List.append_assoc]
          rw [hflat]
          refine evalsToInTime_mono hcomb ?_
          simp only [List.length_cons, List.length_append, List.length_map]
          omega

private def eval_revOut :
    ∀ (xs acc : List Γ'),
      EvalsToInTime stripZerosFinTM2.step
        ⟨some .revOut, none, mkZStk [] xs acc⟩
        (some ⟨none, none, mkZStk [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1)
  | [], acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .revOut, none, mkZStk [] [] acc⟩ =
          some ⟨none, none, mkZStk [] [] acc⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .revOut) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, acc => by
      have hstep : stripZerosFinTM2.step
          ⟨some .revOut, none, mkZStk [] (x :: xs) acc⟩ =
          some ⟨some .revOut, none, mkZStk [] xs (x :: acc)⟩ := by
        change some (TM2.stepAux (stripZerosFinTM2.m .revOut) _ _) = _
        simp only [stripZerosFinTM2, TM2.stepAux, mkZStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_revOut xs (x :: acc)
      have heq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private lemma length_flatMap_filter_le (l : List ℕ) :
    ((l.filter (fun a => a != 0)).flatMap encodeNumber).length ≤
      (l.flatMap encodeNumber).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      by_cases h : (a != 0) = true
      · simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, List.length_append]
        omega
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.length_append]
        omega

private noncomputable def stripZerosPoly :
    TM2ComputableInPolyTime encodeInstance encodeInstance
      (fun p : ℕ × List ℕ => (p.1, p.2.filter (fun a => a != 0))) where
  tm := stripZerosFinTM2
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨t, l⟩ => by
    unfold TM2OutputsInTime
    have hinit : initList stripZerosFinTM2 (List.map (Equiv.refl Γ').invFun (encodeInstance (t, l))) =
        ⟨some .copyThresh, none,
          mkZStk ((Computability.encodeNat t).map Γ'.bit ++ [Γ'.comma] ++ l.flatMap encodeNumber)
            [] []⟩ := by
      unfold initList
      congr 1
      funext k
      split_ifs with hk
      · cases hk
        change List.map (Equiv.refl Γ').invFun (encodeInstance (t, l)) = _
        simp [mkZStk, encodeInstance, encodeNumber, List.append_assoc]
        rfl
      · cases k
        · exact absurd rfl hk
        · rfl
        · rfl
    have hhalt : haltList stripZerosFinTM2
          (List.map (Equiv.refl Γ').invFun (encodeInstance (t, l.filter (fun a => a != 0)))) =
        ⟨none, none, mkZStk [] [] (encodeInstance (t, l.filter (fun a => a != 0)))⟩ := by
      unfold haltList
      congr 1
      funext k
      split_ifs with hk
      · cases hk
        change List.map (Equiv.refl Γ').invFun (encodeInstance (t, l.filter (fun a => a != 0))) = _
        simp [mkZStk]
        rfl
      · cases k
        · rfl
        · rfl
        · exact absurd rfl hk
    have hp1 := eval_copyThresh_bits (Computability.encodeNat t) (l.flatMap encodeNumber) []
    have hrev_t : ((Computability.encodeNat t).map Γ'.bit ++ [Γ'.comma]).reverse ++ [] =
        (encodeNumber t).reverse := by
      simp [encodeNumber]
    rw [hrev_t] at hp1
    have hp2 := eval_filterStart_list l (encodeNumber t).reverse
    have hrev_all :
        ((l.filter (fun a => a != 0)).flatMap encodeNumber).reverse ++ (encodeNumber t).reverse =
          (encodeInstance (t, l.filter (fun a => a != 0))).reverse := by
      simp [encodeInstance]
    rw [hrev_all] at hp2
    have hp3 := eval_revOut (encodeInstance (t, l.filter (fun a => a != 0))).reverse []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
    have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
    change EvalsToInTime stripZerosFinTM2.step
      (initList stripZerosFinTM2 (List.map (Equiv.refl Γ').invFun (encodeInstance (t, l))))
      (some (haltList stripZerosFinTM2
        (List.map (Equiv.refl Γ').invFun (encodeInstance (t, l.filter (fun a => a != 0))))))
      _
    rw [hinit, hhalt]
    refine evalsToInTime_mono hchain ?_
    have hle := length_flatMap_filter_le l
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      encodeInstance, encodeNumber, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hle ⊢
    omega

end StripZerosMachine

end OMA.OpGSqrtSumR1H2

theorem OMA.solution : OMA.R_opg_complexity_of_square_root_sum_R1.H2 := by
  intro g ⟨hg⟩
  exact OMA.OpGSqrtSumR1H2.tm2Comp OMA.OpGSqrtSumR1H2.stripZerosPoly hg
