import OMAStatements.S_mo_480132

/-!
# MathOverflow 480132: A Quasi-Equation Strictly Between Adjacent Equations

Constructive affirmative resolution of MathOverflow question 480132 (`OMA.S_mo_480132.main`).
-/

namespace OMA.S_mo_480132

/-- The weaker equation `((x₀ * x₁) * x₂) = (x₃ * (x₄ * x₅))`. -/
def eqWeak : Equation :=
  (.op (.op (.var 0) (.var 1)) (.var 2), .op (.var 3) (.op (.var 4) (.var 5)))

/-- The stronger equation `(x₀ * x₁) = (x₂ * x₃)`. -/
def eqStrong : Equation :=
  (.op (.var 0) (.var 1), .op (.var 2) (.var 3))

/-- The intermediate quasi-equation
`((x₀ * x₁ = x₂ * x₃) ∧ (x₀ * x₂ = x₇ * (x₈ * x₉))) → (x₀ * x₁ = x₄ * (x₅ * x₆))`. -/
def quasiMid : QuasiEquation where
  premises :=
    [ (.op (.var 0) (.var 1), .op (.var 2) (.var 3))
    , (.op (.var 0) (.var 2), .op (.var 7) (.op (.var 8) (.var 9))) ]
  conclusion := (.op (.var 0) (.var 1), .op (.var 4) (.op (.var 5) (.var 6)))

/-! ### Step 2: Strict implication chain `eqWeak < quasiMid < eqStrong` -/

private lemma eqStrong_op_eq {α : Type} {op : α → α → α}
    (h : (asQuasi eqStrong).valid α op) (a b c d : α) :
    op a b = op c d := by
  let assign : ℕ → α
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  exact h assign (by simp [asQuasi])

private lemma eqWeak_op_eq {α : Type} {op : α → α → α}
    (h : (asQuasi eqWeak).valid α op) (a b c d r s : α) :
    op (op a b) c = op d (op r s) := by
  let assign : ℕ → α
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => r
    | _ => s
  exact h assign (by simp [asQuasi])

private lemma eqWeak_left_const {α : Type} {op : α → α → α}
    (h : (asQuasi eqWeak).valid α op) (a b c z : α) :
    op (op a b) c = op (op z z) z :=
  (eqWeak_op_eq h a b c z z z).trans (eqWeak_op_eq h z z z z z z).symm

private lemma eqWeak_right_const {α : Type} {op : α → α → α}
    (h : (asQuasi eqWeak).valid α op) (d r s z : α) :
    op d (op r s) = op (op z z) z :=
  (eqWeak_op_eq h z z z d r s).symm

/-- 3-element magma on `Fin 3` with `1 * 1 = 2` and all other products `0`. -/
def opA (x y : Fin 3) : Fin 3 :=
  if x = 1 ∧ y = 1 then 2 else 0

private lemma opA_ne_one (x y : Fin 3) : opA x y ≠ 1 := by
  unfold opA; split_ifs <;> omega

/-- 4-element magma on `Fin 4` with `1 * 1 = 2 * 2 = 3` and all other products `0`. -/
def opB (x y : Fin 4) : Fin 4 :=
  if (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2) then 3 else 0

private lemma opB_range (x y : Fin 4) : opB x y = 0 ∨ opB x y = 3 := by
  unfold opB; split_ifs <;> simp

/-- 3-element one-sided magma on `Fin 3` with `1 * 2 = 2` and all other products `0`. -/
def opL (x y : Fin 3) : Fin 3 :=
  if x = 1 ∧ y = 2 then 2 else 0

private lemma opL_ne_one (x y : Fin 3) : opL x y ≠ 1 := by
  unfold opL; split_ifs <;> omega

private lemma opL_self (x : Fin 3) : opL x x = 0 := by
  unfold opL; split_ifs with h
  · exact absurd (h.1.symm.trans h.2) (by omega)
  · rfl

lemma valid_quasiMid_opA : quasiMid.valid (Fin 3) opA := by
  intro assign hprem
  have hp1 : opA (assign 0) (assign 1) = opA (assign 2) (assign 3) :=
    hprem _ (.head _)
  have hp2 : opA (assign 0) (assign 2) = opA (assign 7) (opA (assign 8) (assign 9)) :=
    hprem _ (.tail _ (.head _))
  have hrhs2 : opA (assign 7) (opA (assign 8) (assign 9)) = 0 := by
    unfold opA
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact opA_ne_one (assign 8) (assign 9) h2
  have hrhsC : opA (assign 4) (opA (assign 5) (assign 6)) = 0 := by
    unfold opA
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact opA_ne_one (assign 5) (assign 6) h2
  change opA (assign 0) (assign 1) = opA (assign 4) (opA (assign 5) (assign 6))
  rw [hrhsC]
  by_cases h01 : assign 0 = 1 ∧ assign 1 = 1
  · exfalso
    have h01_val : opA (assign 0) (assign 1) = 2 := if_pos h01
    have h23 : assign 2 = 1 ∧ assign 3 = 1 :=
      Decidable.byContradiction fun hnot => by
        have h0 : opA (assign 2) (assign 3) = 0 := if_neg hnot
        rw [h01_val, h0] at hp1
        exact absurd hp1 (by omega)
    have h02_val : opA (assign 0) (assign 2) = 2 := if_pos ⟨h01.1, h23.1⟩
    rw [h02_val, hrhs2] at hp2
    exact absurd hp2 (by omega)
  · exact if_neg h01

lemma not_valid_quasiMid_opB : ¬ quasiMid.valid (Fin 4) opB := by
  intro hq
  let σ : ℕ → Fin 4
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | _ => 0
  have hc : opB 1 1 = opB 0 (opB 0 0) := by
    apply hq σ
    intro ep hep
    simp only [quasiMid, List.mem_cons, List.not_mem_nil, or_false] at hep
    rcases hep with rfl | rfl <;> rfl
  have h11 : opB 1 1 = 3 := rfl
  have h000 : opB 0 (opB 0 0) = 0 := rfl
  rw [h11, h000] at hc
  exact absurd hc (by omega)

lemma implies_eqStrong_quasiMid : implies (asQuasi eqStrong) quasiMid := by
  intro α op h assign _
  exact eqStrong_op_eq h _ _ _ _

lemma not_implies_quasiMid_eqStrong : ¬ implies quasiMid (asQuasi eqStrong) := by
  intro h
  have hs := eqStrong_op_eq (h (Fin 3) opA valid_quasiMid_opA) 1 1 0 0
  have h11 : opA 1 1 = 2 := rfl
  have h00 : opA 0 0 = 0 := rfl
  rw [h11, h00] at hs
  exact absurd hs (by omega)

lemma implies_quasiMid_eqWeak : implies quasiMid (asQuasi eqWeak) := by
  intro α op hq assign _
  let a := assign 0
  let b := assign 1
  let c := assign 2
  let d := assign 3
  let r := assign 4
  let s := assign 5
  let σ : ℕ → α
    | 0 => op a b
    | 1 => c
    | 2 => op a b
    | 3 => c
    | 4 => d
    | 5 => r
    | 6 => s
    | 7 => op a b
    | 8 => a
    | _ => b
  apply hq σ
  intro ep hep
  simp only [quasiMid, List.mem_cons, List.not_mem_nil, or_false] at hep
  rcases hep with rfl | rfl <;> rfl

lemma not_implies_eqWeak_quasiMid : ¬ implies (asQuasi eqWeak) quasiMid := by
  intro h
  have hw : (asQuasi eqWeak).valid (Fin 4) opB := by
    intro assign _
    have hL : opB (opB (assign 0) (assign 1)) (assign 2) = 0 := by
      rcases opB_range (assign 0) (assign 1) with h0 | h3
      · rw [h0]; rfl
      · rw [h3]; rfl
    have hR : opB (assign 3) (opB (assign 4) (assign 5)) = 0 := by
      rcases opB_range (assign 4) (assign 5) with h0 | h3
      · rw [h0]; simp [opB]
      · rw [h3]; simp [opB]
    exact hL.trans hR.symm
  exact not_valid_quasiMid_opB (h (Fin 4) opB hw)

lemma strictlyBelow_eqWeak_quasiMid : strictlyBelow (asQuasi eqWeak) quasiMid :=
  ⟨implies_quasiMid_eqWeak, not_implies_eqWeak_quasiMid⟩

lemma strictlyBelow_quasiMid_eqStrong : strictlyBelow quasiMid (asQuasi eqStrong) :=
  ⟨implies_eqStrong_quasiMid, not_implies_quasiMid_eqStrong⟩

lemma strictlyBelow_eqWeak_eqStrong : strictlyBelow (asQuasi eqWeak) (asQuasi eqStrong) :=
  ⟨fun α op hs => implies_quasiMid_eqWeak α op (implies_eqStrong_quasiMid α op hs),
   fun h => not_implies_eqWeak_quasiMid
     (fun α op hw => implies_eqStrong_quasiMid α op (h α op hw))⟩

/-! ### Step 3: No single equation lies strictly between `eqWeak` and `eqStrong` -/

/-- Rightmost variable index of a term. -/
def Term.rightVar : Term → ℕ
  | .var j => j
  | .op _ r => r.rightVar

/-- Left-right mirror image of a term, swapping the two arguments of every `.op`. -/
def Term.mirror : Term → Term
  | .var i => .var i
  | .op l r => .op r.mirror l.mirror

private lemma Term.eval_mirror {α : Type} (op : α → α → α) (assign : ℕ → α) :
    ∀ s : Term, s.mirror.eval op assign = s.eval (fun x y => op y x) assign
  | .var _ => rfl
  | .op l r => by
    simp [Term.mirror, Term.eval, Term.eval_mirror op assign l, Term.eval_mirror op assign r]

/-- Recognizer for right-associated combs `x_{i₁} * (x_{i₂} * ⋯ * x_j)` with `j ∉ {i₁, …}`. -/
def Term.isRightComb : Term → Bool
  | .var _ => false
  | .op (.var i) (.var j) => i != j
  | .op (.var i) r@(.op _ _) => r.isRightComb && (i != r.rightVar)
  | .op (.op _ _) _ => false

private lemma eval_opL_eq_two_imp_rightVar {assign : ℕ → Fin 3} :
    ∀ s : Term, s.eval opL assign = 2 → assign s.rightVar = 2
  | .var _, h => h
  | .op _ r, h => by
    apply eval_opL_eq_two_imp_rightVar r
    simp only [Term.eval, opL] at h
    split_ifs at h with hc
    · exact hc.2
    · exact absurd h (by omega)

lemma eval_opL_eq_zero_of_not_rightComb (assign : ℕ → Fin 3) :
    ∀ s : Term, (∀ k, s ≠ .var k) → s.isRightComb = false → s.eval opL assign = 0
  | .var k, hne, _ => absurd rfl (hne k)
  | .op (.op l₁ l₂) r, _, _ => by
    change opL ((Term.op l₁ l₂).eval opL assign) (r.eval opL assign) = 0
    unfold opL
    split_ifs with hc
    · exact absurd hc.1 (opL_ne_one _ _)
    · rfl
  | .op (.var i) (.var j), _, hrc => by
    simp only [Term.isRightComb, bne_eq_false_iff_eq] at hrc
    subst hrc
    exact opL_self (assign i)
  | .op (.var i) (.op r₁ r₂), _, hrc => by
    simp only [Term.isRightComb, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hrc
    rcases hrc with hr | hi
    · have h0 : (Term.op r₁ r₂).eval opL assign = 0 :=
        eval_opL_eq_zero_of_not_rightComb assign (.op r₁ r₂) (by simp) hr
      change opL (assign i) ((Term.op r₁ r₂).eval opL assign) = 0
      rw [h0]; simp [opL]
    · change opL (assign i) ((Term.op r₁ r₂).eval opL assign) = 0
      unfold opL
      split_ifs with hc
      · have hrv := eval_opL_eq_two_imp_rightVar (.op r₁ r₂) hc.2
        rw [← hi, hc.1] at hrv
        exact absurd hrv (by omega)
      · rfl

private lemma not_eqWeak_opL : ¬ (asQuasi eqWeak).valid (Fin 3) opL := by
  intro hw
  have h := eqWeak_op_eq hw 1 1 2 1 1 2
  have hL : opL (opL 1 1) 2 = 0 := rfl
  have hR : opL 1 (opL 1 2) = 2 := rfl
  rw [hL, hR] at h
  exact absurd h (by omega)

private lemma not_eqWeak_opR : ¬ (asQuasi eqWeak).valid (Fin 3) (fun x y => opL y x) := by
  intro hw
  have h := eqWeak_op_eq hw 2 1 1 2 1 1
  have hL : opL 1 (opL 1 2) = 2 := rfl
  have hR : opL (opL 1 1) 2 = 0 := rfl
  rw [hL, hR] at h
  exact absurd h (by omega)

/-- Recognizer for terms of syntactic depth at least `2`. -/
def Term.isDepthGe2 : Term → Bool
  | .op (.op _ _) _ => true
  | .op _ (.op _ _) => true
  | _ => false

private lemma eval_eq_const_of_isDepthGe2 {α : Type} {op : α → α → α}
    (hw : (asQuasi eqWeak).valid α op) (assign : ℕ → α) (z : α) :
    ∀ s : Term, s.isDepthGe2 = true → s.eval op assign = op (op z z) z
  | .op (.op _ _) _, _ => eqWeak_left_const hw _ _ _ z
  | .op (.var _) (.op _ _), _ => eqWeak_right_const hw _ _ _ z
  | .var _, h => by simp [Term.isDepthGe2] at h
  | .op (.var _) (.var _), h => by simp [Term.isDepthGe2] at h

private lemma not_both_rightComb_of_isDepthGe2 :
    ∀ s : Term, s.isDepthGe2 = true → ¬ (s.isRightComb = true ∧ s.mirror.isRightComb = true)
  | .op (.op _ _) _, _, ⟨h1, _⟩ => by simp [Term.isRightComb] at h1
  | .op (.var _) (.op _ _), _, ⟨_, h2⟩ => by simp [Term.mirror, Term.isRightComb] at h2
  | .var _, h, _ => by simp [Term.isDepthGe2] at h
  | .op (.var _) (.var _), h, _ => by simp [Term.isDepthGe2] at h

private lemma eq_op_vars_of_not_var_not_depthGe2 :
    ∀ s : Term, (∀ k, s ≠ .var k) → s.isDepthGe2 = false → ∃ a b : ℕ, s = .op (.var a) (.var b)
  | .var k, hne, _ => absurd rfl (hne k)
  | .op (.var a) (.var b), _, _ => ⟨a, b, rfl⟩
  | .op (.op _ _) _, _, h => by simp [Term.isDepthGe2] at h
  | .op (.var _) (.op _ _), _, h => by simp [Term.isDepthGe2] at h

private lemma implies_var_op_depthGe2_eqStrong {a b : ℕ} {u : Term}
    (hab : a ≠ b) (hu : u.isDepthGe2 = true)
    (h1 : implies (asQuasi (.op (.var a) (.var b), u)) (asQuasi eqWeak)) :
    implies (asQuasi (.op (.var a) (.var b), u)) (asQuasi eqStrong) := by
  intro α op hmid assign _
  have hw : (asQuasi eqWeak).valid α op := h1 α op hmid
  let z := assign 0
  have hop : ∀ x y : α, op x y = op (op z z) z := by
    intro x y
    let σ : ℕ → α := fun k => if k = a then x else y
    have heq : op (σ a) (σ b) = u.eval op σ := hmid σ (by simp [asQuasi])
    simp only [σ, if_true, if_neg hab.symm] at heq
    exact heq.trans (eval_eq_const_of_isDepthGe2 hw σ z u hu)
  exact (hop (assign 0) (assign 1)).trans (hop (assign 2) (assign 3)).symm

private lemma implies_var_op_sq_eqStrong {a b c : ℕ} (hab : a ≠ b)
    (h1 : implies (asQuasi (.op (.var a) (.var b), .op (.var c) (.var c))) (asQuasi eqWeak)) :
    implies (asQuasi (.op (.var a) (.var b), .op (.var c) (.var c))) (asQuasi eqStrong) := by
  intro α op hmid assign _
  have hw : (asQuasi eqWeak).valid α op := h1 α op hmid
  let z := assign 0
  let c₀ := op (op z z) z
  have hop : ∀ x y : α, op x y = c₀ := by
    intro x y
    by_cases hca : c = a
    · subst hca
      let σ₁ : ℕ → α := fun k => if k = c then x else c₀
      have h₁ : op (σ₁ c) (σ₁ b) = op (σ₁ c) (σ₁ c) := hmid σ₁ (by simp [asQuasi])
      simp only [σ₁, if_true, if_neg hab.symm] at h₁
      have hxx : op x x = c₀ := h₁.symm.trans (eqWeak_right_const hw x (op z z) z z)
      let σ₂ : ℕ → α := fun k => if k = c then x else y
      have h₂ : op (σ₂ c) (σ₂ b) = op (σ₂ c) (σ₂ c) := hmid σ₂ (by simp [asQuasi])
      simp only [σ₂, if_true, if_neg hab.symm] at h₂
      exact h₂.trans hxx
    · by_cases hcb : c = b
      · subst hcb
        let σ₁ : ℕ → α := fun k => if k = c then y else c₀
        have h₁ : op (σ₁ a) (σ₁ c) = op (σ₁ c) (σ₁ c) := hmid σ₁ (by simp [asQuasi])
        simp only [σ₁, if_true, if_neg hab] at h₁
        have hyy : op y y = c₀ := h₁.symm.trans (eqWeak_left_const hw (op z z) z y z)
        let σ₂ : ℕ → α := fun k => if k = c then y else x
        have h₂ : op (σ₂ a) (σ₂ c) = op (σ₂ c) (σ₂ c) := hmid σ₂ (by simp [asQuasi])
        simp only [σ₂, if_true, if_neg hab] at h₂
        exact h₂.trans hyy
      · let σ : ℕ → α := fun k => if k = a then x else if k = b then y else c₀
        have h₀ : op (σ a) (σ b) = op (σ c) (σ c) := hmid σ (by simp [asQuasi])
        simp only [σ, if_true, if_neg hab.symm, if_neg hca, if_neg hcb] at h₀
        exact h₀.trans (eqWeak_left_const hw (op z z) z c₀ z)
  exact (hop (assign 0) (assign 1)).trans (hop (assign 2) (assign 3)).symm

private lemma implies_symm_eq {t u : Term} {q : QuasiEquation}
    (h : implies (asQuasi (u, t)) q) : implies (asQuasi (t, u)) q :=
  fun α op htu => h α op fun assign hp => (htu assign hp).symm

private lemma implies_var_op_var_op_of_fresh {a b c d : ℕ}
    (hab : a ≠ b) (hfresh : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b))
    (h1 : implies (asQuasi (.op (.var a) (.var b), .op (.var c) (.var d))) (asQuasi eqWeak)) :
    implies (asQuasi (.op (.var a) (.var b), .op (.var c) (.var d))) (asQuasi eqStrong) := by
  intro α op hmid assign _
  have hw : (asQuasi eqWeak).valid α op := h1 α op hmid
  let z := assign 0
  let c₀ := op (op z z) z
  have hop : ∀ x y : α, op x y = c₀ := by
    intro x y
    let σ : ℕ → α := fun k => if k = a then x else if k = b then y else c₀
    have h₀ : op (σ a) (σ b) = op (σ c) (σ d) := hmid σ (by simp [asQuasi])
    have ha : σ a = x := if_pos rfl
    have hb : σ b = y := by simp [σ, hab.symm]
    rw [ha, hb] at h₀
    rcases hfresh with ⟨hca, hcb⟩ | ⟨hda, hdb⟩
    · have hsc : σ c = c₀ := by simp [σ, hca, hcb]
      rw [hsc] at h₀
      exact h₀.trans (eqWeak_left_const hw (op z z) z (σ d) z)
    · have hsd : σ d = c₀ := by simp [σ, hda, hdb]
      rw [hsd] at h₀
      exact h₀.trans (eqWeak_right_const hw (σ c) (op z z) z z)
  exact (hop (assign 0) (assign 1)).trans (hop (assign 2) (assign 3)).symm

/-- `eqWeak` and `eqStrong` form a covering pair in the implication preorder of single equations. -/
lemma no_equation_strictly_between :
    ¬ ∃ mid : Equation,
      strictlyBelow (asQuasi eqWeak) (asQuasi mid) ∧
      strictlyBelow (asQuasi mid) (asQuasi eqStrong) := by
  rintro ⟨⟨t, u⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  -- Evaluating in the 2-element zero magma `(Bool, fun _ _ => false)` excludes bare variables.
  have hzero : (asQuasi (t, u)).valid Bool (fun _ _ => false) :=
    h3 Bool (fun _ _ => false) (fun _ _ => rfl)
  have ht_nv : ∀ k, t ≠ .var k := by
    intro k htk; subst htk
    cases u with
    | var j =>
      by_cases hkj : k = j
      · subst hkj; exact h2 (fun _ _ _ _ _ => rfl)
      · have hf : decide (k = k) = decide (j = k) :=
          hzero (fun m => decide (m = k)) (by simp [asQuasi])
        simp [Ne.symm hkj] at hf
    | op _ _ =>
      exact Bool.noConfusion (hzero (fun _ => true) (by simp [asQuasi]))
  have hu_nv : ∀ k, u ≠ .var k := by
    intro k huk; subst huk
    cases t with
    | var j => exact ht_nv j rfl
    | op _ _ =>
      exact Bool.noConfusion (hzero (fun _ => true) (by simp [asQuasi]))
  -- Testing in `opL` and its opposite forces both a right comb and a left comb among `{t, u}`.
  have hrc : t.isRightComb = true ∨ u.isRightComb = true := by
    cases htr : t.isRightComb with
    | true => exact .inl rfl
    | false =>
      cases hur : u.isRightComb with
      | true => exact .inr rfl
      | false =>
        exfalso
        refine not_eqWeak_opL (h1 (Fin 3) opL fun assign _ => ?_)
        exact (eval_opL_eq_zero_of_not_rightComb assign t ht_nv htr).trans
          (eval_opL_eq_zero_of_not_rightComb assign u hu_nv hur).symm
  have hlc : t.mirror.isRightComb = true ∨ u.mirror.isRightComb = true := by
    cases htl : t.mirror.isRightComb with
    | true => exact .inl rfl
    | false =>
      cases hul : u.mirror.isRightComb with
      | true => exact .inr rfl
      | false =>
        exfalso
        have htm_nv : ∀ k, t.mirror ≠ .var k := by
          intro k hk; cases t with
          | var j => exact ht_nv j rfl
          | op _ _ => simp [Term.mirror] at hk
        have hum_nv : ∀ k, u.mirror ≠ .var k := by
          intro k hk; cases u with
          | var j => exact hu_nv j rfl
          | op _ _ => simp [Term.mirror] at hk
        refine not_eqWeak_opR (h1 (Fin 3) (fun x y => opL y x) fun assign _ => ?_)
        change t.eval (fun x y => opL y x) assign = u.eval (fun x y => opL y x) assign
        rw [← Term.eval_mirror opL assign t, ← Term.eval_mirror opL assign u]
        exact (eval_opL_eq_zero_of_not_rightComb assign t.mirror htm_nv htl).trans
          (eval_opL_eq_zero_of_not_rightComb assign u.mirror hum_nv hul).symm
  -- Exhaust all depth combinations for `(t, u)`.
  cases hdt : t.isDepthGe2 with
  | true =>
    cases hdu : u.isDepthGe2 with
    | true =>
      refine h2 fun α op hw assign _ => ?_
      exact (eval_eq_const_of_isDepthGe2 hw assign (assign 0) t hdt).trans
        (eval_eq_const_of_isDepthGe2 hw assign (assign 0) u hdu).symm
    | false =>
      obtain ⟨c, d, rfl⟩ := eq_op_vars_of_not_var_not_depthGe2 u hu_nv hdu
      have hcd : c ≠ d := by
        rintro rfl
        simp only [Term.mirror, Term.isRightComb, bne_self_eq_false, Bool.false_eq_true,
          or_false] at hrc hlc
        exact not_both_rightComb_of_isDepthGe2 t hdt ⟨hrc, hlc⟩
      exact h4 (implies_symm_eq
        (implies_var_op_depthGe2_eqStrong hcd hdt (implies_symm_eq h1)))
  | false =>
    obtain ⟨a, b, rfl⟩ := eq_op_vars_of_not_var_not_depthGe2 t ht_nv hdt
    cases hdu : u.isDepthGe2 with
    | true =>
      have hab : a ≠ b := by
        rintro rfl
        simp only [Term.mirror, Term.isRightComb, bne_self_eq_false, Bool.false_eq_true,
          false_or] at hrc hlc
        exact not_both_rightComb_of_isDepthGe2 u hdu ⟨hrc, hlc⟩
      exact h4 (implies_var_op_depthGe2_eqStrong hab hdu h1)
    | false =>
      obtain ⟨c, d, rfl⟩ := eq_op_vars_of_not_var_not_depthGe2 u hu_nv hdu
      by_cases hab : a = b
      · subst hab
        have hcd : c ≠ d := by
          rintro rfl; simp [Term.isRightComb] at hrc
        exact h4 (implies_symm_eq (implies_var_op_sq_eqStrong hcd (implies_symm_eq h1)))
      · by_cases hcd : c = d
        · subst hcd
          exact h4 (implies_var_op_sq_eqStrong hab h1)
        · by_cases hca : c = a
          · subst hca
            by_cases hdb : d = b
            · subst hdb; exact h2 (fun _ _ _ _ _ => rfl)
            · by_cases hda : d = c
              · exact hcd hda.symm
              · exact h4 (implies_var_op_var_op_of_fresh hab (.inr ⟨hda, hdb⟩) h1)
          · by_cases hcb : c = b
            · subst hcb
              by_cases hda : d = a
              · subst hda
                -- Commutativity holds in `(Bool, Bool.and)`, which refutes `eqWeak`.
                have hw_and : (asQuasi eqWeak).valid Bool Bool.and :=
                  h1 Bool Bool.and (fun assign _ => Bool.and_comm (assign d) (assign c))
                have hf : (false : Bool) = true :=
                  eqWeak_op_eq hw_and true false false true true true
                exact Bool.noConfusion hf
              · by_cases hdb : d = c
                · exact hcd hdb.symm
                · exact h4 (implies_var_op_var_op_of_fresh hab (.inr ⟨hda, hdb⟩) h1)
            · exact h4 (implies_var_op_var_op_of_fresh hab (.inl ⟨hca, hcb⟩) h1)

end OMA.S_mo_480132

/-- Affirmative solution to MathOverflow 480132 (`OMA.S_mo_480132.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_480132.main :=
  ⟨OMA.S_mo_480132.eqWeak, OMA.S_mo_480132.eqStrong,
    OMA.S_mo_480132.strictlyBelow_eqWeak_eqStrong,
    OMA.S_mo_480132.no_equation_strictly_between,
    OMA.S_mo_480132.quasiMid,
    OMA.S_mo_480132.strictlyBelow_eqWeak_quasiMid,
    OMA.S_mo_480132.strictlyBelow_quasiMid_eqStrong⟩
