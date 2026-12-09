import OMAStatements.S_mo_233424

/-!
# Proof of consistency, ω-consistency, and Gödelian provability predicate for SU (MO 233424)

1. Consistency and ω-consistency via Herbrand closed-term models, monotone constraint
   refinement, and Zorn's lemma for a fixed-point constraint (`MO233424Proof`).
2. Henkin completeness of the pure membership fragment over Adjunctive Set Theory (AST,
   without extensionality) and the Diagonal Lemma bridge (`MO233424AST`).
3. Strong representability of all primitive-recursive functions and relations over Zermelo
   numerals in AST without extensionality, plus a definable cut for Rosser (`MO233424Primrec`).
4. Explicit injective Gödel coding, primitive-recursive proof checker `checkProof` for all
   16 rules of SU, full Diagonal Lemma, unprovable Gödel sentence `G`, and undecidable
   Gödel-Rosser sentence `R` (`MO233424Checker`, `MO233424Finale`).
-/

namespace MO233424Proof

open OMA.S_mo_233424

abbrev ClosedTerm := {t : Term // termBound t = 0}

mutual
  private theorem shiftTerm_eq_of_bound_le :
      ∀ (t : Term) (c d : ℕ), termBound t ≤ c → shiftTerm c d t = t
    | Term.var k, c, d, h => by
      simp only [termBound] at h
      simp only [shiftTerm, show k < c by omega, ite_true]
    | Term.setAbs α, c, d, h => by
      simp only [termBound] at h
      simp only [shiftTerm, shiftFormula_eq_of_bound_le α (c + 1) d (by omega)]

  private theorem shiftFormula_eq_of_bound_le :
      ∀ (φ : Formula) (c d : ℕ), formulaBound φ ≤ c → shiftFormula c d φ = φ
    | Formula.mem s t, c, d, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [shiftFormula, shiftTerm_eq_of_bound_le s c d h.1,
        shiftTerm_eq_of_bound_le t c d h.2]
    | Formula.falsum, _, _, _ => rfl
    | Formula.imp φ ψ, c, d, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [shiftFormula, shiftFormula_eq_of_bound_le φ c d h.1,
        shiftFormula_eq_of_bound_le ψ c d h.2]
    | Formula.all α, c, d, h => by
      simp only [formulaBound] at h
      simp only [shiftFormula, shiftFormula_eq_of_bound_le α (c + 1) d (by omega)]
end

mutual
  private theorem substAtTerm_eq_of_bound_le :
      ∀ (d : ℕ) (w t : Term), termBound t ≤ d → substAtTerm d w t = t
    | d, w, Term.var k, h => by
      simp only [termBound] at h
      simp only [substAtTerm, show k < d by omega, ite_true]
    | d, w, Term.setAbs α, h => by
      simp only [termBound] at h
      simp only [substAtTerm, substAtFormula_eq_of_bound_le (d + 1) w α (by omega)]

  private theorem substAtFormula_eq_of_bound_le :
      ∀ (d : ℕ) (w : Term) (φ : Formula), formulaBound φ ≤ d → substAtFormula d w φ = φ
    | d, w, Formula.mem s t, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [substAtFormula, substAtTerm_eq_of_bound_le d w s h.1,
        substAtTerm_eq_of_bound_le d w t h.2]
    | _, _, Formula.falsum, _ => rfl
    | d, w, Formula.imp φ ψ, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [substAtFormula, substAtFormula_eq_of_bound_le d w φ h.1,
        substAtFormula_eq_of_bound_le d w ψ h.2]
    | d, w, Formula.all α, h => by
      simp only [formulaBound] at h
      simp only [substAtFormula, substAtFormula_eq_of_bound_le (d + 1) w α (by omega)]
end

mutual
  private def substClosedTerm (d : ℕ) (ρ : ℕ → ClosedTerm) : Term → Term
    | Term.var k => if k < d then Term.var k else (ρ (k - d)).val
    | Term.setAbs α => Term.setAbs (substClosedFormula (d + 1) ρ α)

  private def substClosedFormula (d : ℕ) (ρ : ℕ → ClosedTerm) : Formula → Formula
    | Formula.mem s t => Formula.mem (substClosedTerm d ρ s) (substClosedTerm d ρ t)
    | Formula.falsum => Formula.falsum
    | Formula.imp φ ψ => Formula.imp (substClosedFormula d ρ φ) (substClosedFormula d ρ ψ)
    | Formula.all α => Formula.all (substClosedFormula (d + 1) ρ α)
end

mutual
  private theorem termBound_substClosedTerm :
      ∀ (d : ℕ) (ρ : ℕ → ClosedTerm) (t : Term), termBound (substClosedTerm d ρ t) ≤ d
    | d, ρ, Term.var k => by
      simp only [substClosedTerm]
      split_ifs with h
      · simp only [termBound]; omega
      · rw [(ρ (k - d)).property]; omega
    | d, ρ, Term.setAbs α => by
      simp only [substClosedTerm, termBound]
      have := formulaBound_substClosedFormula (d + 1) ρ α
      omega

  private theorem formulaBound_substClosedFormula :
      ∀ (d : ℕ) (ρ : ℕ → ClosedTerm) (φ : Formula), formulaBound (substClosedFormula d ρ φ) ≤ d
    | d, ρ, Formula.mem s t => by
      simp only [substClosedFormula, formulaBound, max_le_iff]
      exact ⟨termBound_substClosedTerm d ρ s, termBound_substClosedTerm d ρ t⟩
    | _, _, Formula.falsum => by simp [substClosedFormula, formulaBound]
    | d, ρ, Formula.imp φ ψ => by
      simp only [substClosedFormula, formulaBound, max_le_iff]
      exact ⟨formulaBound_substClosedFormula d ρ φ, formulaBound_substClosedFormula d ρ ψ⟩
    | d, ρ, Formula.all α => by
      simp only [substClosedFormula, formulaBound]
      have := formulaBound_substClosedFormula (d + 1) ρ α
      omega
end

private def evalTerm (ρ : ℕ → ClosedTerm) (t : Term) : ClosedTerm :=
  ⟨substClosedTerm 0 ρ t, Nat.eq_zero_of_le_zero (termBound_substClosedTerm 0 ρ t)⟩

private def consEnv (w : ClosedTerm) (ρ : ℕ → ClosedTerm) : ℕ → ClosedTerm
  | 0 => w
  | k + 1 => ρ k

private def insEnv (pos : ℕ) (w : ClosedTerm) (ρ : ℕ → ClosedTerm) (k : ℕ) : ClosedTerm :=
  if k < pos then ρ k
  else if k = pos then w
  else ρ (k - 1)

private lemma insEnv_zero (w : ClosedTerm) (ρ : ℕ → ClosedTerm) :
    insEnv 0 w ρ = consEnv w ρ := by
  funext k
  cases k <;> simp [insEnv, consEnv]

mutual
  private theorem substClosedTerm_eq_of_bound_le :
      ∀ (d : ℕ) (ρ : ℕ → ClosedTerm) (t : Term), termBound t ≤ d → substClosedTerm d ρ t = t
    | d, ρ, Term.var k, h => by
      simp only [termBound] at h
      simp only [substClosedTerm, show k < d by omega, ite_true]
    | d, ρ, Term.setAbs α, h => by
      simp only [termBound] at h
      simp only [substClosedTerm, substClosedFormula_eq_of_bound_le (d + 1) ρ α (by omega)]

  private theorem substClosedFormula_eq_of_bound_le :
      ∀ (d : ℕ) (ρ : ℕ → ClosedTerm) (φ : Formula),
        formulaBound φ ≤ d → substClosedFormula d ρ φ = φ
    | d, ρ, Formula.mem s t, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [substClosedFormula, substClosedTerm_eq_of_bound_le d ρ s h.1,
        substClosedTerm_eq_of_bound_le d ρ t h.2]
    | _, _, Formula.falsum, _ => rfl
    | d, ρ, Formula.imp φ ψ, h => by
      simp only [formulaBound, max_le_iff] at h
      simp only [substClosedFormula, substClosedFormula_eq_of_bound_le d ρ φ h.1,
        substClosedFormula_eq_of_bound_le d ρ ψ h.2]
    | d, ρ, Formula.all α, h => by
      simp only [formulaBound] at h
      simp only [substClosedFormula, substClosedFormula_eq_of_bound_le (d + 1) ρ α (by omega)]
end

private lemma evalTerm_closed (ρ : ℕ → ClosedTerm) (w : ClosedTerm) :
    evalTerm ρ w.val = w :=
  Subtype.ext (substClosedTerm_eq_of_bound_le 0 ρ w.val (by rw [w.property]))

mutual
  private theorem substClosedTerm_shiftTerm :
      ∀ (m c d : ℕ), m ≤ c → ∀ (ρ₁ ρ₂ : ℕ → ClosedTerm) (t : Term),
        (∀ k, m ≤ k → k < c → ρ₁ (k - m) = ρ₂ (k - m)) →
        (∀ k, m ≤ k → c ≤ k → ρ₁ (k - m) = ρ₂ (k + d - m)) →
        substClosedTerm m ρ₁ t = substClosedTerm m ρ₂ (shiftTerm c d t)
    | m, c, d, hmc, ρ₁, ρ₂, Term.var k, hlo, hhi => by
      simp only [shiftTerm]
      by_cases hkc : k < c
      · simp only [hkc, ite_true, substClosedTerm]
        by_cases hkm : k < m
        · simp only [hkm, ite_true]
        · simp only [hkm, ite_false]
          rw [hlo k (by omega) hkc]
      · simp only [hkc, ite_false, substClosedTerm]
        have hkm : ¬ k < m := by omega
        have hkdm : ¬ k + d < m := by omega
        simp only [hkm, hkdm, ite_false]
        rw [hhi k (by omega) (by omega)]
    | m, c, d, hmc, ρ₁, ρ₂, Term.setAbs α, hlo, hhi => by
      simp only [shiftTerm, substClosedTerm]
      congr 1
      apply substClosedFormula_shiftFormula (m + 1) (c + 1) d (by omega) ρ₁ ρ₂ α
      · intro k h1 h2
        have hk : k - (m + 1) = (k - 1) - m := by omega
        rw [hk]
        exact hlo (k - 1) (by omega) (by omega)
      · intro k h1 h2
        have hk1 : k - (m + 1) = (k - 1) - m := by omega
        have hk2 : k + d - (m + 1) = (k - 1) + d - m := by omega
        rw [hk1, hk2]
        exact hhi (k - 1) (by omega) (by omega)

  private theorem substClosedFormula_shiftFormula :
      ∀ (m c d : ℕ), m ≤ c → ∀ (ρ₁ ρ₂ : ℕ → ClosedTerm) (φ : Formula),
        (∀ k, m ≤ k → k < c → ρ₁ (k - m) = ρ₂ (k - m)) →
        (∀ k, m ≤ k → c ≤ k → ρ₁ (k - m) = ρ₂ (k + d - m)) →
        substClosedFormula m ρ₁ φ = substClosedFormula m ρ₂ (shiftFormula c d φ)
    | m, c, d, hmc, ρ₁, ρ₂, Formula.mem s t, hlo, hhi => by
      simp only [shiftFormula, substClosedFormula]
      rw [substClosedTerm_shiftTerm m c d hmc ρ₁ ρ₂ s hlo hhi,
        substClosedTerm_shiftTerm m c d hmc ρ₁ ρ₂ t hlo hhi]
    | _, _, _, _, _, _, Formula.falsum, _, _ => rfl
    | m, c, d, hmc, ρ₁, ρ₂, Formula.imp φ ψ, hlo, hhi => by
      simp only [shiftFormula, substClosedFormula]
      rw [substClosedFormula_shiftFormula m c d hmc ρ₁ ρ₂ φ hlo hhi,
        substClosedFormula_shiftFormula m c d hmc ρ₁ ρ₂ ψ hlo hhi]
    | m, c, d, hmc, ρ₁, ρ₂, Formula.all α, hlo, hhi => by
      simp only [shiftFormula, substClosedFormula]
      congr 1
      apply substClosedFormula_shiftFormula (m + 1) (c + 1) d (by omega) ρ₁ ρ₂ α
      · intro k h1 h2
        have hk : k - (m + 1) = (k - 1) - m := by omega
        rw [hk]
        exact hlo (k - 1) (by omega) (by omega)
      · intro k h1 h2
        have hk1 : k - (m + 1) = (k - 1) - m := by omega
        have hk2 : k + d - (m + 1) = (k - 1) + d - m := by omega
        rw [hk1, hk2]
        exact hhi (k - 1) (by omega) (by omega)
end

mutual
  private theorem substClosedTerm_shiftTerm_add :
      ∀ (b m d : ℕ), m ≤ d → ∀ (ρ : ℕ → ClosedTerm) (t : Term),
        substClosedTerm (b + m) ρ (shiftTerm b d t) =
          substClosedTerm b (fun j => ρ (j + (d - m))) t
    | b, m, d, hmd, ρ, Term.var k => by
      simp only [shiftTerm]
      by_cases hkb : k < b
      · have h1 : k < b + m := by omega
        simp only [hkb, h1, ite_true, substClosedTerm]
      · have h1 : ¬ k + d < b + m := by omega
        simp only [hkb, h1, ite_false, substClosedTerm]
        have h2 : k + d - (b + m) = (k - b) + (d - m) := by omega
        rw [h2]
    | b, m, d, hmd, ρ, Term.setAbs α => by
      simp only [shiftTerm, substClosedTerm]
      congr 1
      have heq : b + m + 1 = (b + 1) + m := by omega
      rw [heq]
      exact substClosedFormula_shiftFormula_add (b + 1) m d hmd ρ α

  private theorem substClosedFormula_shiftFormula_add :
      ∀ (b m d : ℕ), m ≤ d → ∀ (ρ : ℕ → ClosedTerm) (φ : Formula),
        substClosedFormula (b + m) ρ (shiftFormula b d φ) =
          substClosedFormula b (fun j => ρ (j + (d - m))) φ
    | b, m, d, hmd, ρ, Formula.mem s t => by
      simp only [shiftFormula, substClosedFormula]
      rw [substClosedTerm_shiftTerm_add b m d hmd ρ s,
        substClosedTerm_shiftTerm_add b m d hmd ρ t]
    | _, _, _, _, _, Formula.falsum => rfl
    | b, m, d, hmd, ρ, Formula.imp φ ψ => by
      simp only [shiftFormula, substClosedFormula]
      rw [substClosedFormula_shiftFormula_add b m d hmd ρ φ,
        substClosedFormula_shiftFormula_add b m d hmd ρ ψ]
    | b, m, d, hmd, ρ, Formula.all α => by
      simp only [shiftFormula, substClosedFormula]
      congr 1
      have heq : b + m + 1 = (b + 1) + m := by omega
      rw [heq]
      exact substClosedFormula_shiftFormula_add (b + 1) m d hmd ρ α
end

mutual
  private theorem substClosedTerm_substAtTerm :
      ∀ (m d : ℕ), m ≤ d → ∀ (a : Term) (ρ : ℕ → ClosedTerm) (t : Term),
        substClosedTerm m (insEnv (d - m) (evalTerm (fun j => ρ (j + (d - m))) a) ρ) t =
          substClosedTerm m ρ (substAtTerm d a t)
    | m, d, hmd, a, ρ, Term.var k => by
      simp only [substAtTerm]
      by_cases hkd : k < d
      · simp only [hkd, ite_true, substClosedTerm]
        by_cases hkm : k < m
        · simp only [hkm, ite_true]
        · simp only [hkm, ite_false, insEnv, show k - m < d - m by omega, ite_true]
      · by_cases hkeq : k = d
        · subst hkeq
          have hkm : ¬ k < m := by omega
          simp only [hkd, ite_false, ite_true, substClosedTerm, hkm, insEnv,
            Nat.lt_irrefl, evalTerm]
          have h := substClosedTerm_shiftTerm_add 0 m k hmd ρ a
          simpa using h.symm
        · have hkm : ¬ k < m := by omega
          have hkm1 : ¬ k - 1 < m := by omega
          have hlt : ¬ k - m < d - m := by omega
          have hne : ¬ k - m = d - m := by omega
          simp only [hkd, hkeq, ite_false, substClosedTerm, hkm, hkm1, insEnv, hlt, hne]
          have heq : k - m - 1 = k - 1 - m := by omega
          rw [heq]
    | m, d, hmd, a, ρ, Term.setAbs α => by
      simp only [substAtTerm, substClosedTerm]
      congr 1
      have h := substClosedFormula_substAtFormula (m + 1) (d + 1) (by omega) a ρ α
      have heq : d + 1 - (m + 1) = d - m := by omega
      rwa [heq] at h

  private theorem substClosedFormula_substAtFormula :
      ∀ (m d : ℕ), m ≤ d → ∀ (a : Term) (ρ : ℕ → ClosedTerm) (φ : Formula),
        substClosedFormula m (insEnv (d - m) (evalTerm (fun j => ρ (j + (d - m))) a) ρ) φ =
          substClosedFormula m ρ (substAtFormula d a φ)
    | m, d, hmd, a, ρ, Formula.mem s t => by
      simp only [substAtFormula, substClosedFormula]
      rw [substClosedTerm_substAtTerm m d hmd a ρ s,
        substClosedTerm_substAtTerm m d hmd a ρ t]
    | _, _, _, _, _, Formula.falsum => rfl
    | m, d, hmd, a, ρ, Formula.imp φ ψ => by
      simp only [substAtFormula, substClosedFormula]
      rw [substClosedFormula_substAtFormula m d hmd a ρ φ,
        substClosedFormula_substAtFormula m d hmd a ρ ψ]
    | m, d, hmd, a, ρ, Formula.all α => by
      simp only [substAtFormula, substClosedFormula]
      congr 1
      have h := substClosedFormula_substAtFormula (m + 1) (d + 1) (by omega) a ρ α
      have heq : d + 1 - (m + 1) = d - m := by omega
      rwa [heq] at h
end

mutual
  private theorem substAtTerm_substClosedTerm_succ :
      ∀ (d : ℕ) (w : ClosedTerm) (ρ : ℕ → ClosedTerm) (t : Term),
        substAtTerm d w.val (substClosedTerm (d + 1) ρ t) = substClosedTerm d (consEnv w ρ) t
    | d, w, ρ, Term.var k => by
      simp only [substClosedTerm]
      by_cases hkd : k < d
      · have h1 : k < d + 1 := by omega
        simp only [h1, hkd, ite_true, substAtTerm]
      · by_cases hkeq : k = d
        · subst hkeq
          simp only [Nat.lt_succ_self, ite_true, substAtTerm, Nat.lt_irrefl, ite_false,
            Nat.sub_self, consEnv]
          exact shiftTerm_eq_of_bound_le w.val 0 k (by rw [w.property])
        · have h1 : ¬ k < d + 1 := by omega
          simp only [h1, hkd, ite_false]
          have hsub := substAtTerm_eq_of_bound_le d w.val (ρ (k - (d + 1))).val
            (by rw [(ρ (k - (d + 1))).property]; omega)
          rw [hsub]
          have hpos : k - d = (k - (d + 1)) + 1 := by omega
          rw [hpos, consEnv]
    | d, w, ρ, Term.setAbs α => by
      simp only [substClosedTerm, substAtTerm]
      congr 1
      exact substAtFormula_substClosedFormula_succ (d + 1) w ρ α

  private theorem substAtFormula_substClosedFormula_succ :
      ∀ (d : ℕ) (w : ClosedTerm) (ρ : ℕ → ClosedTerm) (φ : Formula),
        substAtFormula d w.val (substClosedFormula (d + 1) ρ φ) =
          substClosedFormula d (consEnv w ρ) φ
    | d, w, ρ, Formula.mem s t => by
      simp only [substClosedFormula, substAtFormula]
      rw [substAtTerm_substClosedTerm_succ d w ρ s,
        substAtTerm_substClosedTerm_succ d w ρ t]
    | _, _, _, Formula.falsum => rfl
    | d, w, ρ, Formula.imp φ ψ => by
      simp only [substClosedFormula, substAtFormula]
      rw [substAtFormula_substClosedFormula_succ d w ρ φ,
        substAtFormula_substClosedFormula_succ d w ρ ψ]
    | d, w, ρ, Formula.all α => by
      simp only [substClosedFormula, substAtFormula]
      congr 1
      exact substAtFormula_substClosedFormula_succ (d + 1) w ρ α
end

-- The 3 special closed set terms
private def emptyRaw : Term := Term.setAbs (neg (eqTerm (Term.var 0) (Term.var 0)))
private def univRaw : Term := Term.setAbs (eqTerm (Term.var 0) (Term.var 0))

private def adjRaw (a b : Term) : Term :=
  Term.setAbs (disj (Formula.mem (Term.var 0) a) (eqTerm (Term.var 0) b))

private lemma emptyRaw_closed : termBound emptyRaw = 0 := rfl
private lemma univRaw_closed : termBound univRaw = 0 := rfl

private lemma adjRaw_closed (a b : ClosedTerm) : termBound (adjRaw a.val b.val) = 0 := by
  have hsb : shiftTerm 0 1 b.val = b.val :=
    shiftTerm_eq_of_bound_le b.val 0 1 (by rw [b.property])
  simp only [adjRaw, disj, neg, eqTerm, termBound, formulaBound, hsb, a.property, b.property]
  rfl

private def emptyCT : ClosedTerm := ⟨emptyRaw, emptyRaw_closed⟩
private def univCT : ClosedTerm := ⟨univRaw, univRaw_closed⟩
private def adjCT (a b : ClosedTerm) : ClosedTerm := ⟨adjRaw a.val b.val, adjRaw_closed a b⟩

abbrev ChoiceFn := ClosedTerm × ClosedTerm → Bool

private def memRelRaw (E : ChoiceFn) (w : ClosedTerm) : Term → Bool
  | Term.setAbs α =>
    if Term.setAbs α = emptyRaw then false
    else if Term.setAbs α = univRaw then true
    else
      match α with
      | Formula.imp (Formula.imp (Formula.mem (Term.var 0) a) Formula.falsum)
          (Formula.all (Formula.imp (Formula.mem (Term.var 1) (Term.var 0))
            (Formula.mem b (Term.var 0)))) =>
        if termBound a = 0 ∧ termBound b = 0 then
          memRelRaw E w a || decide (w.val = b)
        else if hu : termBound (Term.setAbs α) = 0 then E (w, ⟨Term.setAbs α, hu⟩) else false
      | _ => if hu : termBound (Term.setAbs α) = 0 then E (w, ⟨Term.setAbs α, hu⟩) else false
  | Term.var _ => false

private def memRel (E : ChoiceFn) (w u : ClosedTerm) : Prop :=
  memRelRaw E w u.val = true

private lemma memRel_empty (E : ChoiceFn) (w : ClosedTerm) : ¬ memRel E w emptyCT := by
  change memRelRaw E w emptyRaw ≠ true
  rw [emptyRaw, memRelRaw]
  · simp [emptyRaw]
  · intro a b h; simp [neg, eqTerm] at h

private lemma memRel_univ (E : ChoiceFn) (w : ClosedTerm) : memRel E w univCT := by
  change memRelRaw E w univRaw = true
  have hne : Term.setAbs (eqTerm (Term.var 0) (Term.var 0)) ≠ emptyRaw := by decide
  rw [univRaw, memRelRaw]
  · simp only [hne, ite_false, univRaw, ite_true]
  · intro a b h; simp [eqTerm] at h

private lemma memRel_adj (E : ChoiceFn) (w a b : ClosedTerm) :
    memRel E w (adjCT a b) ↔ memRel E w a ∨ w = b := by
  have hsb : shiftTerm 0 1 b.val = b.val :=
    shiftTerm_eq_of_bound_le b.val 0 1 (by rw [b.property])
  have h1 : adjRaw a.val b.val ≠ emptyRaw := by
    simp [adjRaw, emptyRaw, disj, neg, eqTerm]
  have h2 : adjRaw a.val b.val ≠ univRaw := by
    simp [adjRaw, univRaw, disj, neg, eqTerm]
  have hraw : memRelRaw E w (adjRaw a.val b.val) =
      (memRelRaw E w a.val || decide (w.val = b.val)) := by
    conv_lhs =>
      unfold adjRaw disj neg eqTerm
      rw [hsb]
      simp only [shiftTerm, Nat.not_lt_zero, ite_false]
      rw [memRelRaw]
    have h1' :
        Term.setAbs (Formula.imp (Formula.imp (Formula.mem (Term.var 0) a.val) Formula.falsum)
          (Formula.all (Formula.imp (Formula.mem (Term.var 1) (Term.var 0))
            (Formula.mem b.val (Term.var 0))))) ≠ emptyRaw := by
      simpa [adjRaw, disj, neg, eqTerm, shiftTerm, hsb] using h1
    have h2' :
        Term.setAbs (Formula.imp (Formula.imp (Formula.mem (Term.var 0) a.val) Formula.falsum)
          (Formula.all (Formula.imp (Formula.mem (Term.var 1) (Term.var 0))
            (Formula.mem b.val (Term.var 0))))) ≠ univRaw := by
      simpa [adjRaw, disj, neg, eqTerm, shiftTerm, hsb] using h2
    simp only [h1', h2', ite_false, a.property, b.property, and_self, ite_true]
  simp only [memRel, adjCT, hraw, Bool.or_eq_true, decide_eq_true_eq, Subtype.ext_iff]

private def evalFormula (E : ChoiceFn) : (ℕ → ClosedTerm) → Formula → Prop
  | ρ, Formula.mem s t => memRel E (evalTerm ρ s) (evalTerm ρ t)
  | _, Formula.falsum => False
  | ρ, Formula.imp φ ψ => evalFormula E ρ φ → evalFormula E ρ ψ
  | ρ, Formula.all α => ∀ w : ClosedTerm, evalFormula E (consEnv w ρ) α

private lemma evalFormula_neg (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (φ : Formula) :
    evalFormula E ρ (neg φ) ↔ ¬ evalFormula E ρ φ := Iff.rfl

private lemma evalFormula_disj (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (φ ψ : Formula) :
    evalFormula E ρ (disj φ ψ) ↔ evalFormula E ρ φ ∨ evalFormula E ρ ψ := by
  simp only [disj, evalFormula, evalFormula_neg]
  tauto

private lemma evalFormula_conj (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (φ ψ : Formula) :
    evalFormula E ρ (conj φ ψ) ↔ evalFormula E ρ φ ∧ evalFormula E ρ ψ := by
  simp only [conj, evalFormula, evalFormula_neg]
  tauto

private lemma evalFormula_iff (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (φ ψ : Formula) :
    evalFormula E ρ (iff φ ψ) ↔ (evalFormula E ρ φ ↔ evalFormula E ρ ψ) := by
  simp only [iff, evalFormula_conj, evalFormula]
  tauto

private lemma evalFormula_ex (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (α : Formula) :
    evalFormula E ρ (ex α) ↔ ∃ w : ClosedTerm, evalFormula E (consEnv w ρ) α := by
  simp only [ex, evalFormula, evalFormula_neg]
  push Not
  rfl

private lemma evalFormula_notMem (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (a b : Term) :
    evalFormula E ρ (notMem a b) ↔ ¬ memRel E (evalTerm ρ a) (evalTerm ρ b) := Iff.rfl

private lemma evalTerm_shift01 (ρ : ℕ → ClosedTerm) (w : ClosedTerm) (t : Term) :
    evalTerm (consEnv w ρ) (shiftTerm 0 1 t) = evalTerm ρ t := by
  apply Subtype.ext
  exact (substClosedTerm_shiftTerm 0 0 1 (le_refl 0) ρ (consEnv w ρ) t
    (by intro k _ h; omega) (by intro k _ _; simp [consEnv])).symm

private theorem evalFormula_shift (E : ChoiceFn) :
    ∀ (φ : Formula) (c d : ℕ) (ρ₁ ρ₂ : ℕ → ClosedTerm),
      (∀ k, k < c → ρ₁ k = ρ₂ k) →
      (∀ k, c ≤ k → ρ₁ k = ρ₂ (k + d)) →
      (evalFormula E ρ₁ φ ↔ evalFormula E ρ₂ (shiftFormula c d φ))
  | Formula.mem s t, c, d, ρ₁, ρ₂, hlo, hhi => by
    simp only [shiftFormula, evalFormula]
    have hs : evalTerm ρ₁ s = evalTerm ρ₂ (shiftTerm c d s) :=
      Subtype.ext (substClosedTerm_shiftTerm 0 c d (Nat.zero_le c) ρ₁ ρ₂ s
        (fun k _ h => by simpa using hlo k h) (fun k _ h => by simpa using hhi k h))
    have ht : evalTerm ρ₁ t = evalTerm ρ₂ (shiftTerm c d t) :=
      Subtype.ext (substClosedTerm_shiftTerm 0 c d (Nat.zero_le c) ρ₁ ρ₂ t
        (fun k _ h => by simpa using hlo k h) (fun k _ h => by simpa using hhi k h))
    rw [hs, ht]
  | Formula.falsum, _, _, _, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, c, d, ρ₁, ρ₂, hlo, hhi => by
    simp only [shiftFormula, evalFormula,
      evalFormula_shift E φ c d ρ₁ ρ₂ hlo hhi,
      evalFormula_shift E ψ c d ρ₁ ρ₂ hlo hhi]
  | Formula.all α, c, d, ρ₁, ρ₂, hlo, hhi => by
    simp only [shiftFormula, evalFormula]
    apply forall_congr'
    intro w
    apply evalFormula_shift E α (c + 1) d (consEnv w ρ₁) (consEnv w ρ₂)
    · intro k hk
      cases k with
      | zero => rfl
      | succ k' => exact hlo k' (by omega)
    · intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        have hadd : k' + 1 + d = (k' + d) + 1 := by omega
        rw [hadd]
        exact hhi k' (by omega)

private lemma evalFormula_shift01 (E : ChoiceFn) (w : ClosedTerm) (ρ : ℕ → ClosedTerm)
    (φ : Formula) :
    evalFormula E (consEnv w ρ) (shiftFormula 0 1 φ) ↔ evalFormula E ρ φ :=
  (evalFormula_shift E φ 0 1 ρ (consEnv w ρ)
    (fun _ h => by omega) (fun _ _ => rfl)).symm

private theorem evalFormula_substAt (E : ChoiceFn) :
    ∀ (φ : Formula) (d : ℕ) (a : Term) (ρ : ℕ → ClosedTerm),
      (evalFormula E (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) φ ↔
        evalFormula E ρ (substAtFormula d a φ))
  | Formula.mem s t, d, a, ρ => by
    simp only [substAtFormula, evalFormula]
    have hs : evalTerm (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) s =
        evalTerm ρ (substAtTerm d a s) := by
      apply Subtype.ext
      change substClosedTerm 0 (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) s =
        substClosedTerm 0 ρ (substAtTerm d a s)
      simpa only [Nat.sub_zero] using substClosedTerm_substAtTerm 0 d (Nat.zero_le d) a ρ s
    have ht : evalTerm (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) t =
        evalTerm ρ (substAtTerm d a t) := by
      apply Subtype.ext
      change substClosedTerm 0 (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) t =
        substClosedTerm 0 ρ (substAtTerm d a t)
      simpa only [Nat.sub_zero] using substClosedTerm_substAtTerm 0 d (Nat.zero_le d) a ρ t
    rw [hs, ht]
  | Formula.falsum, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, d, a, ρ => by
    simp only [substAtFormula, evalFormula,
      evalFormula_substAt E φ d a ρ,
      evalFormula_substAt E ψ d a ρ]
  | Formula.all α, d, a, ρ => by
    simp only [substAtFormula, evalFormula]
    apply forall_congr'
    intro w
    have h1 := evalFormula_substAt E α (d + 1) a (consEnv w ρ)
    have henv : consEnv w (insEnv d (evalTerm (fun j => ρ (j + d)) a) ρ) =
        insEnv (d + 1) (evalTerm (fun j => consEnv w ρ (j + (d + 1))) a) (consEnv w ρ) := by
      funext k
      cases k with
      | zero => simp [consEnv, insEnv]
      | succ k' =>
        simp only [consEnv, insEnv]
        split_ifs <;> try omega
        · rfl
        · congr 1
        · cases k' with
          | zero => omega
          | succ k'' => rfl
    rwa [henv]

private lemma evalFormula_subst0 (E : ChoiceFn) (a : Term) (ρ : ℕ → ClosedTerm) (α : Formula) :
    evalFormula E ρ (subst0 a α) ↔ evalFormula E (consEnv (evalTerm ρ a) ρ) α := by
  have h := evalFormula_substAt E α 0 a ρ
  simpa [subst0, insEnv_zero] using h.symm

private lemma evalFormula_eqTerm (E : ChoiceFn) (ρ : ℕ → ClosedTerm) (a b : Term) :
    evalFormula E ρ (eqTerm a b) ↔ evalTerm ρ a = evalTerm ρ b := by
  simp only [eqTerm, evalFormula, evalTerm_shift01]
  constructor
  · intro h
    have hsing := h (adjCT emptyCT (evalTerm ρ a))
    have hvar : evalTerm (consEnv (adjCT emptyCT (evalTerm ρ a)) ρ) (Term.var 0) =
        adjCT emptyCT (evalTerm ρ a) := Subtype.ext rfl
    rw [hvar, memRel_adj, memRel_adj] at hsing
    have hmem : memRel E (evalTerm ρ a) emptyCT ∨ evalTerm ρ a = evalTerm ρ a := Or.inr rfl
    rcases hsing hmem with hemp | heq
    · exact False.elim (memRel_empty E _ hemp)
    · exact heq.symm
  · intro heq u
    rw [heq]
    exact id

private theorem evalFormula_substClosed (E : ChoiceFn) :
    ∀ (φ : Formula) (ρ ρ' : ℕ → ClosedTerm),
      (evalFormula E ρ' (substClosedFormula 0 ρ φ) ↔ evalFormula E ρ φ)
  | Formula.mem s t, ρ, ρ' => by
    simp only [substClosedFormula, evalFormula]
    have hs : evalTerm ρ' (substClosedTerm 0 ρ s) = evalTerm ρ s :=
      Subtype.ext (substClosedTerm_eq_of_bound_le 0 ρ' _ (termBound_substClosedTerm 0 ρ s))
    have ht : evalTerm ρ' (substClosedTerm 0 ρ t) = evalTerm ρ t :=
      Subtype.ext (substClosedTerm_eq_of_bound_le 0 ρ' _ (termBound_substClosedTerm 0 ρ t))
    rw [hs, ht]
  | Formula.falsum, _, _ => Iff.rfl
  | Formula.imp φ ψ, ρ, ρ' => by
    simp only [substClosedFormula, evalFormula,
      evalFormula_substClosed E φ ρ ρ',
      evalFormula_substClosed E ψ ρ ρ']
  | Formula.all α, ρ, ρ' => by
    simp only [substClosedFormula, evalFormula]
    apply forall_congr'
    intro w
    have hsub := substAtFormula_substClosedFormula_succ 0 w ρ α
    have hev := evalFormula_subst0 E w.val ρ' (substClosedFormula 1 ρ α)
    rw [evalTerm_closed] at hev
    rw [← hev, show subst0 w.val (substClosedFormula 1 ρ α) =
        substClosedFormula 0 (consEnv w ρ) α from hsub]
    exact evalFormula_substClosed E α (consEnv w ρ) ρ'

private lemma evalFormula_subst0_substClosed1 (E : ChoiceFn) (w : ClosedTerm)
    (ρ ρ' : ℕ → ClosedTerm) (α : Formula) :
    evalFormula E ρ' (subst0 w.val (substClosedFormula 1 ρ α)) ↔
      evalFormula E (consEnv w ρ) α := by
  change evalFormula E ρ' (substAtFormula 0 w.val (substClosedFormula 1 ρ α)) ↔ _
  rw [substAtFormula_substClosedFormula_succ 0 w ρ α, evalFormula_substClosed]

private def IsSpecialClosed (u : Term) : Prop :=
  u = emptyRaw ∨ u = univRaw ∨
    ∃ a b : ClosedTerm, u = adjRaw a.val b.val

private lemma memRel_of_not_special (E : ChoiceFn) (w u : ClosedTerm)
    (hns : ¬ IsSpecialClosed u.val) :
    memRel E w u ↔ E (w, u) = true := by
  cases hu : u.val with
  | var k =>
    have h0 := u.property
    rw [hu] at h0
    simp [termBound] at h0
  | setAbs α =>
    have h1 : Term.setAbs α ≠ emptyRaw := fun h => hns (Or.inl (hu.trans h))
    have h2 : Term.setAbs α ≠ univRaw := fun h => hns (Or.inr (Or.inl (hu.trans h)))
    have hb : termBound (Term.setAbs α) = 0 := hu ▸ u.property
    have hu_eq : (⟨Term.setAbs α, hb⟩ : ClosedTerm) = u := Subtype.ext hu.symm
    simp only [memRel, hu]
    unfold memRelRaw
    simp only [h1, h2, ite_false]
    cases α with
    | imp φ ψ =>
      cases φ with
      | imp φ₁ φ₂ =>
        cases φ₁ with
        | mem t₁ a =>
          cases t₁ with
          | var k =>
            cases k with
            | zero =>
              cases φ₂ with
              | falsum =>
                cases ψ with
                | all ψ₁ =>
                  cases ψ₁ with
                  | imp ψ₂ ψ₃ =>
                    cases ψ₂ with
                    | mem t₂ t₃ =>
                      cases t₂ with
                      | var k2 =>
                        cases k2 with
                        | succ k2' =>
                          cases k2' with
                          | zero =>
                            cases t₃ with
                            | var k3 =>
                              cases k3 with
                              | zero =>
                                cases ψ₃ with
                                | mem b t4 =>
                                  cases t4 with
                                  | var k4 =>
                                    cases k4 with
                                    | zero =>
                                      by_cases hab : termBound a = 0 ∧ termBound b = 0
                                      · exfalso
                                        apply hns
                                        right; right
                                        refine ⟨⟨a, hab.1⟩, ⟨b, hab.2⟩, ?_⟩
                                        rw [hu]
                                        simp only [adjRaw, disj, neg, eqTerm, shiftTerm,
                                          Nat.not_lt_zero, ite_false,
                                          shiftTerm_eq_of_bound_le b 0 1 (by rw [hab.2])]
                                      · simp [hab, hb, hu_eq]
                                    | succ _ => simp [hb, hu_eq]
                                  | setAbs _ => simp [hb, hu_eq]
                                | falsum | imp _ _ | all _ => simp [hb, hu_eq]
                              | succ _ => simp [hb, hu_eq]
                            | setAbs _ => simp [hb, hu_eq]
                          | succ _ => simp [hb, hu_eq]
                        | zero => simp [hb, hu_eq]
                      | setAbs _ => simp [hb, hu_eq]
                    | falsum | imp _ _ | all _ => simp [hb, hu_eq]
                  | mem _ _ | falsum | all _ => simp [hb, hu_eq]
                | mem _ _ | falsum | imp _ _ => simp [hb, hu_eq]
              | mem _ _ | imp _ _ | all _ => simp [hb, hu_eq]
            | succ _ => simp [hb, hu_eq]
          | setAbs _ => simp [hb, hu_eq]
        | falsum | imp _ _ | all _ => simp [hb, hu_eq]
      | mem _ _ | falsum | all _ => simp [hb, hu_eq]
    | mem _ _ | falsum | all _ => simp [hb, hu_eq]

abbrev Constraint := ClosedTerm × ClosedTerm → Set Bool

private def ProdSet (D : Constraint) : Set ChoiceFn :=
  {E | ∀ p, E p ∈ D p}

private def ValidIn (D : Constraint) (φ : Formula) : Prop :=
  ∀ E ∈ ProdSet D, ∀ ρ : ℕ → ClosedTerm, evalFormula E ρ φ

private def refine (D : Constraint) (p : ClosedTerm × ClosedTerm) : Set Bool :=
  match p.2.val with
  | Term.setAbs γ =>
    {b : Bool |
      (ValidIn D (subst0 p.1.val γ) → b = true) ∧
      (∀ β : Formula, γ = neg β → ValidIn D (subst0 p.1.val β) → b = false)}
  | _ => Set.univ

private lemma refine_mono : Monotone refine := by
  intro D₁ D₂ hle p b hb
  have hprod : ProdSet D₁ ⊆ ProdSet D₂ := fun E hE q => hle q (hE q)
  have hval : ∀ φ, ValidIn D₂ φ → ValidIn D₁ φ := fun φ h E hE => h E (hprod hE)
  unfold refine at hb ⊢
  cases h : p.2.val with
  | var _ => simp [h] at hb ⊢
  | setAbs γ =>
    simp only [h, Set.mem_ofPred_eq] at hb ⊢
    exact ⟨fun hv => hb.1 (hval _ hv), fun β hγ hv => hb.2 β hγ (hval _ hv)⟩

private lemma prodSet_nonempty (D : Constraint) (hD : ∀ p, (D p).Nonempty) :
    (ProdSet D).Nonempty :=
  ⟨fun p => (hD p).some, fun p => (hD p).some_mem⟩

private lemma refine_nonempty (D : Constraint) (hD : ∀ p, (D p).Nonempty) :
    ∀ p, (refine D p).Nonempty := by
  obtain ⟨E₀, hE₀⟩ := prodSet_nonempty D hD
  intro p
  unfold refine
  cases h : p.2.val with
  | var _ => exact ⟨true, trivial⟩
  | setAbs γ =>
    by_cases h1 : ValidIn D (subst0 p.1.val γ)
    · refine ⟨true, fun _ => rfl, ?_⟩
      intro β hγ h2
      subst hγ
      have hneg : evalFormula E₀ (fun _ => emptyCT) (subst0 p.1.val (neg β)) :=
        h1 E₀ hE₀ _
      have hpos : evalFormula E₀ (fun _ => emptyCT) (subst0 p.1.val β) :=
        h2 E₀ hE₀ _
      change ¬ evalFormula E₀ (fun _ => emptyCT) (subst0 p.1.val β) at hneg
      exact False.elim (hneg hpos)
    · exact ⟨false, fun hv => False.elim (h1 hv), fun _ _ _ => rfl⟩

private lemma exists_fixed_constraint :
    ∃ D : Constraint, (∀ p, (D p).Nonempty) ∧ refine D = D := by
  let A : Set (OrderDual Constraint) :=
    {D | refine (OrderDual.ofDual D) ≤ OrderDual.ofDual D ∧
      ∀ p, (OrderDual.ofDual D p).Nonempty}
  have htop : OrderDual.toDual (⊤ : Constraint) ∈ A :=
    ⟨le_top, fun _ => ⟨true, trivial⟩⟩
  obtain ⟨D, _, hmax⟩ := zorn_le_nonempty₀ A (fun C hCA hC _ _ => by
    let Dinf : Constraint := fun p => {b | ∀ d ∈ C, b ∈ OrderDual.ofDual d p}
    have hDinf_le : ∀ d ∈ C, Dinf ≤ OrderDual.ofDual d :=
      fun d hdC p b hb => hb d hdC
    refine ⟨OrderDual.toDual Dinf, ⟨?_, ?_⟩, ?_⟩
    · intro p b hb d hdC
      exact ((refine_mono (hDinf_le d hdC)).trans (hCA hdC).1) p hb
    · intro p
      change (Dinf p).Nonempty
      by_contra hne_p
      rw [Set.not_nonempty_iff_eq_empty] at hne_p
      have ht : ¬ ∀ d ∈ C, true ∈ OrderDual.ofDual d p := by
        intro h
        have hm : true ∈ Dinf p := h
        rw [hne_p] at hm
        exact hm
      have hf : ¬ ∀ d ∈ C, false ∈ OrderDual.ofDual d p := by
        intro h
        have hm : false ∈ Dinf p := h
        rw [hne_p] at hm
        exact hm
      push Not at ht hf
      obtain ⟨d₁, hd₁C, ht₁⟩ := ht
      obtain ⟨d₂, hd₂C, hf₂⟩ := hf
      rcases hC.total hd₁C hd₂C with hle | hle
      · obtain ⟨b, hb⟩ := (hCA hd₂C).2 p
        cases b
        · exact hf₂ hb
        · exact ht₁ (hle p hb)
      · obtain ⟨b, hb⟩ := (hCA hd₁C).2 p
        cases b
        · exact hf₂ (hle p hb)
        · exact ht₁ hb
    · intro d hdC
      exact hDinf_le d hdC) (OrderDual.toDual (⊤ : Constraint)) htop
  let D₀ : Constraint := OrderDual.ofDual D
  have hDA : D ∈ A := hmax.prop
  have hG : refine D₀ ≤ D₀ := hDA.1
  have hne : ∀ p, (D₀ p).Nonempty := hDA.2
  have hGD_mem : OrderDual.toDual (refine D₀) ∈ A :=
    ⟨refine_mono hG, refine_nonempty D₀ hne⟩
  have hle_back : D₀ ≤ refine D₀ := hmax.le_of_ge hGD_mem hG
  exact ⟨D₀, hne, le_antisymm hG hle_back⟩

private lemma prodSet_forall_eq_true (D : Constraint) (hD : ∀ p, (D p).Nonempty)
    (p : ClosedTerm × ClosedTerm) (h : ∀ E ∈ ProdSet D, E p = true) :
    false ∉ D p := by
  intro hf
  let E : ChoiceFn := fun q => if q = p then false else (hD q).some
  have hE : E ∈ ProdSet D := by
    intro q
    simp only [E]
    split_ifs with hq
    · subst hq; exact hf
    · exact (hD q).some_mem
  have := h E hE
  simp [E] at this

private lemma prodSet_forall_eq_false (D : Constraint) (hD : ∀ p, (D p).Nonempty)
    (p : ClosedTerm × ClosedTerm) (h : ∀ E ∈ ProdSet D, E p = false) :
    true ∉ D p := by
  intro ht
  let E : ChoiceFn := fun q => if q = p then true else (hD q).some
  have hE : E ∈ ProdSet D := by
    intro q
    simp only [E]
    split_ifs with hq
    · subst hq; exact ht
    · exact (hD q).some_mem
  have := h E hE
  simp [E] at this

private lemma soundness_of_fixed (D : Constraint) (hne : ∀ p, (D p).Nonempty)
    (hfix : refine D = D) :
    ∀ {φ : Formula}, Provable φ → ValidIn D φ := by
  intro φ hprov
  induction hprov with
  | propK _ _ =>
    intro _ _ _ h _; exact h
  | propS _ _ _ =>
    intro _ _ _ h1 h2 h3; exact h1 h3 (h2 h3)
  | dne _ =>
    intro _ _ _ h
    by_contra hnp
    exact h hnp
  | allElim α t =>
    intro E _ ρ hall
    rw [evalFormula_subst0]
    exact hall (evalTerm ρ t)
  | allDist φ _ =>
    intro E _ ρ hall hφ w
    exact hall w ((evalFormula_shift01 E w ρ φ).mpr hφ)
  | mp _ _ ih1 ih2 =>
    intro E hE ρ
    exact ih1 E hE ρ (ih2 E hE ρ)
  | gen _ ih =>
    intro E hE ρ w
    exact ih E hE (consEnv w ρ)
  | @shift ψ _ ih =>
    intro E hE ρ
    have h := evalFormula_shift E ψ 0 1 (fun k => ρ (k + 1)) ρ
      (fun _ h => by omega) (fun _ _ => rfl)
    exact h.mp (ih E hE (fun k => ρ (k + 1)))
  | axEmpty =>
    intro E _ ρ
    unfold emptyAxiom
    rw [evalFormula_ex]
    refine ⟨emptyCT, ?_⟩
    intro w
    rw [evalFormula_notMem]
    exact memRel_empty E w
  | axUniv =>
    intro E _ ρ
    unfold univAxiom
    rw [evalFormula_ex]
    refine ⟨univCT, ?_⟩
    intro w
    exact memRel_univ E w
  | axAdj =>
    intro E _ ρ x y
    rw [evalFormula_ex]
    refine ⟨adjCT x y, ?_⟩
    intro w
    rw [evalFormula_iff, evalFormula_disj, evalFormula_eqTerm]
    exact memRel_adj E w x y
  | axLeibniz α =>
    intro E _ ρ x y heq hαx
    rw [evalFormula_eqTerm] at heq
    have hxy : x = y := heq
    subst hxy
    have h1 := evalFormula_shift E α 0 1 (consEnv x ρ) (consEnv x (consEnv x ρ))
      (fun _ h => by omega) (fun k _ => by cases k <;> rfl)
    have h2 := evalFormula_shift E α 1 1 (consEnv x ρ) (consEnv x (consEnv x ρ))
      (fun k hk => by cases k <;> [rfl; omega])
      (fun k hk => by cases k with | zero => omega | succ k' => rfl)
    exact h2.mp (h1.mpr hαx)
  | ruleMemIntro α a _ ih =>
    intro E hE ρ
    simp only [evalFormula]
    set w := evalTerm ρ a
    set u := evalTerm ρ (Term.setAbs α)
    have hu_val : u.val = Term.setAbs (substClosedFormula 1 ρ α) := rfl
    have hval_sub : ValidIn D (subst0 w.val (substClosedFormula 1 ρ α)) := by
      intro E' hE' ρ'
      rw [evalFormula_subst0_substClosed1]
      exact (evalFormula_subst0 E' a ρ α).mp (ih E' hE' ρ)
    by_cases hsp : IsSpecialClosed u.val
    · rcases hsp with hemp | huniv | ⟨c, d, hadj⟩
      · have hγ : substClosedFormula 1 ρ α = neg (eqTerm (Term.var 0) (Term.var 0)) := by
          rw [hu_val] at hemp
          exact Term.setAbs.inj hemp
        have hcontra := hval_sub E hE ρ
        rw [hγ] at hcontra
        change ¬ evalFormula E ρ (subst0 w.val (eqTerm (Term.var 0) (Term.var 0))) at hcontra
        rw [evalFormula_subst0, evalFormula_eqTerm] at hcontra
        exact False.elim (hcontra rfl)
      · have hu_u : u = univCT := Subtype.ext huniv
        rw [hu_u]
        exact memRel_univ E w
      · have hγ : substClosedFormula 1 ρ α =
            disj (Formula.mem (Term.var 0) c.val) (eqTerm (Term.var 0) d.val) := by
          rw [hu_val] at hadj
          exact Term.setAbs.inj hadj
        have hsat := hval_sub E hE ρ
        rw [hγ, evalFormula_subst0, evalTerm_closed, evalFormula_disj, evalFormula_eqTerm] at hsat
        have hc : evalTerm (consEnv w ρ) c.val = c := evalTerm_closed _ c
        have hd : evalTerm (consEnv w ρ) d.val = d := evalTerm_closed _ d
        have hv : evalTerm (consEnv w ρ) (Term.var 0) = w := Subtype.ext rfl
        simp only [evalFormula, hv, hc, hd] at hsat
        have hu_adj : u = adjCT c d := Subtype.ext hadj
        rw [hu_adj, memRel_adj]
        exact hsat
    · rw [memRel_of_not_special E w u hsp]
      have hmemD : E (w, u) ∈ refine D (w, u) := by rw [hfix]; exact hE (w, u)
      unfold refine at hmemD
      simp only [hu_val, Set.mem_ofPred_eq] at hmemD
      exact hmemD.1 hval_sub
  | ruleMemElim α a _ ih =>
    intro E hE ρ
    rw [evalFormula_subst0]
    set w := evalTerm ρ a
    set u := evalTerm ρ (Term.setAbs α)
    have hu_val : u.val = Term.setAbs (substClosedFormula 1 ρ α) := rfl
    have hall_mem : ∀ E' ∈ ProdSet D, memRel E' w u := fun E' hE' => ih E' hE' ρ
    by_cases hsp : IsSpecialClosed u.val
    · rcases hsp with hemp | huniv | ⟨c, d, hadj⟩
      · have hu_e : u = emptyCT := Subtype.ext hemp
        have hm := hall_mem E hE
        rw [hu_e] at hm
        exact False.elim (memRel_empty E w hm)
      · have hγ : substClosedFormula 1 ρ α = eqTerm (Term.var 0) (Term.var 0) := by
          rw [hu_val] at huniv
          exact Term.setAbs.inj huniv
        have hsat : evalFormula E ρ (subst0 w.val (substClosedFormula 1 ρ α)) := by
          rw [hγ, evalFormula_subst0, evalFormula_eqTerm]
        exact (evalFormula_subst0_substClosed1 E w ρ ρ α).mp hsat
      · have hγ : substClosedFormula 1 ρ α =
            disj (Formula.mem (Term.var 0) c.val) (eqTerm (Term.var 0) d.val) := by
          rw [hu_val] at hadj
          exact Term.setAbs.inj hadj
        have hu_adj : u = adjCT c d := Subtype.ext hadj
        have hmem := hall_mem E hE
        rw [hu_adj, memRel_adj] at hmem
        have hsat : evalFormula E ρ (subst0 w.val (substClosedFormula 1 ρ α)) := by
          rw [hγ, evalFormula_subst0, evalTerm_closed, evalFormula_disj, evalFormula_eqTerm]
          have hc : evalTerm (consEnv w ρ) c.val = c := evalTerm_closed _ c
          have hd : evalTerm (consEnv w ρ) d.val = d := evalTerm_closed _ d
          have hv : evalTerm (consEnv w ρ) (Term.var 0) = w := Subtype.ext rfl
          simpa only [evalFormula, hv, hc, hd] using hmem
        exact (evalFormula_subst0_substClosed1 E w ρ ρ α).mp hsat
    · have hfalse : false ∉ D (w, u) :=
        prodSet_forall_eq_true D hne (w, u) fun E' hE' =>
          (memRel_of_not_special E' w u hsp).mp (hall_mem E' hE')
      rw [← hfix] at hfalse
      unfold refine at hfalse
      simp only [hu_val, Set.mem_ofPred_eq, not_and] at hfalse
      have hval_sub : ValidIn D (subst0 w.val (substClosedFormula 1 ρ α)) := by
        by_contra hnv
        exact hfalse (fun h => False.elim (hnv h)) (fun _ _ _ => trivial)
      exact (evalFormula_subst0_substClosed1 E w ρ ρ α).mp (hval_sub E hE ρ)
  | ruleNotMemIntro α a _ ih =>
    intro E hE ρ
    rw [evalFormula_notMem]
    set w := evalTerm ρ a
    set u := evalTerm ρ (Term.setAbs (neg α))
    have hu_val : u.val = Term.setAbs (neg (substClosedFormula 1 ρ α)) := rfl
    have hval_sub : ValidIn D (subst0 w.val (substClosedFormula 1 ρ α)) := by
      intro E' hE' ρ'
      rw [evalFormula_subst0_substClosed1]
      exact (evalFormula_subst0 E' a ρ α).mp (ih E' hE' ρ)
    by_cases hsp : IsSpecialClosed u.val
    · rcases hsp with hemp | huniv | ⟨c, d, hadj⟩
      · have hu_e : u = emptyCT := Subtype.ext hemp
        rw [hu_e]
        exact memRel_empty E w
      · exfalso
        rw [hu_val] at huniv
        have := Term.setAbs.inj huniv
        simp [neg, eqTerm] at this
      · exfalso
        rw [hu_val] at hadj
        have := Term.setAbs.inj hadj
        simp [neg, disj, eqTerm] at this
    · rw [memRel_of_not_special E w u hsp]
      have hmemD : E (w, u) ∈ refine D (w, u) := by rw [hfix]; exact hE (w, u)
      unfold refine at hmemD
      simp only [hu_val, Set.mem_ofPred_eq] at hmemD
      rw [hmemD.2 (substClosedFormula 1 ρ α) rfl hval_sub]
      simp
  | ruleNotMemElim α a _ ih =>
    intro E hE ρ
    rw [evalFormula_subst0]
    set w := evalTerm ρ a
    set u := evalTerm ρ (Term.setAbs (neg α))
    have hu_val : u.val = Term.setAbs (neg (substClosedFormula 1 ρ α)) := rfl
    have hall_nmem : ∀ E' ∈ ProdSet D, ¬ memRel E' w u := fun E' hE' => ih E' hE' ρ
    by_cases hsp : IsSpecialClosed u.val
    · rcases hsp with hemp | huniv | ⟨c, d, hadj⟩
      · rw [hu_val] at hemp
        have hγ : neg (substClosedFormula 1 ρ α) = neg (eqTerm (Term.var 0) (Term.var 0)) :=
          Term.setAbs.inj hemp
        have hβ : substClosedFormula 1 ρ α = eqTerm (Term.var 0) (Term.var 0) :=
          (Formula.imp.inj hγ).1
        have hsat : evalFormula E ρ (subst0 w.val (substClosedFormula 1 ρ α)) := by
          rw [hβ, evalFormula_subst0, evalFormula_eqTerm]
        exact (evalFormula_subst0_substClosed1 E w ρ ρ α).mp hsat
      · exfalso
        rw [hu_val] at huniv
        have := Term.setAbs.inj huniv
        simp [neg, eqTerm] at this
      · exfalso
        rw [hu_val] at hadj
        have := Term.setAbs.inj hadj
        simp [neg, disj, eqTerm] at this
    · have htrue : true ∉ D (w, u) :=
        prodSet_forall_eq_false D hne (w, u) fun E' hE' => by
          have hn := hall_nmem E' hE'
          rw [memRel_of_not_special E' w u hsp] at hn
          cases hb : E' (w, u)
          · rfl
          · exact False.elim (hn hb)
      rw [← hfix] at htrue
      unfold refine at htrue
      simp only [hu_val, Set.mem_ofPred_eq, not_and] at htrue
      have hval_sub : ValidIn D (subst0 w.val (substClosedFormula 1 ρ α)) := by
        by_contra hnv
        apply htrue (fun _ => trivial)
        intro β hneg hβ
        have hβeq : β = substClosedFormula 1 ρ α := (Formula.imp.inj hneg).1.symm
        subst hβeq
        exact False.elim (hnv hβ)
      exact (evalFormula_subst0_substClosed1 E w ρ ρ α).mp (hval_sub E hE ρ)

theorem su_consistent : ¬ Provable Formula.falsum := by
  obtain ⟨D, hne, hfix⟩ := exists_fixed_constraint
  obtain ⟨E₀, hE₀⟩ := prodSet_nonempty D hne
  intro h
  exact soundness_of_fixed D hne hfix h E₀ hE₀ (fun _ => emptyCT)

theorem su_omega_consistent :
    ∀ α : Formula, (∀ t : Term, termBound t = 0 → Provable (subst0 t α)) →
      ¬ Provable (ex (neg α)) := by
  obtain ⟨D, hne, hfix⟩ := exists_fixed_constraint
  obtain ⟨E₀, hE₀⟩ := prodSet_nonempty D hne
  intro α hall hex
  have h1 := soundness_of_fixed D hne hfix hex E₀ hE₀ (fun _ => emptyCT)
  rw [evalFormula_ex] at h1
  obtain ⟨w, hw⟩ := h1
  have h2 := soundness_of_fixed D hne hfix (hall w.val w.property) E₀ hE₀ (fun _ => emptyCT)
  rw [evalFormula_subst0, evalTerm_closed] at h2
  exact hw h2

end MO233424Proof

namespace MO233424AST

open OMA.S_mo_233424

private def liftSubst (σ : ℕ → Term) : ℕ → Term
  | 0 => Term.var 0
  | k + 1 => shiftTerm 0 1 (σ k)

private def consSubst (t : Term) (σ : ℕ → Term) : ℕ → Term
  | 0 => t
  | k + 1 => σ k

private def renSubst (ρ : ℕ → ℕ) : ℕ → Term := fun k => Term.var (ρ k)

private def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ρ k + 1

private lemma liftSubst_renSubst (ρ : ℕ → ℕ) :
    liftSubst (renSubst ρ) = renSubst (liftRen ρ) := by
  funext k; cases k <;> rfl

mutual
  private def substEnvTerm (σ : ℕ → Term) : Term → Term
    | Term.var k => σ k
    | Term.setAbs α => Term.setAbs (substEnvFormula (liftSubst σ) α)

  private def substEnvFormula (σ : ℕ → Term) : Formula → Formula
    | Formula.mem s t => Formula.mem (substEnvTerm σ s) (substEnvTerm σ t)
    | Formula.falsum => Formula.falsum
    | Formula.imp φ ψ => Formula.imp (substEnvFormula σ φ) (substEnvFormula σ ψ)
    | Formula.all α => Formula.all (substEnvFormula (liftSubst σ) α)
end

private lemma liftSubst_var : liftSubst Term.var = Term.var := by
  funext k; cases k <;> rfl

mutual
  private theorem substEnvTerm_var : ∀ t : Term, substEnvTerm Term.var t = t
    | Term.var _ => rfl
    | Term.setAbs α => by simp [substEnvTerm, liftSubst_var, substEnvFormula_var α]

  private theorem substEnvFormula_var : ∀ φ : Formula, substEnvFormula Term.var φ = φ
    | Formula.mem s t => by simp [substEnvFormula, substEnvTerm_var s, substEnvTerm_var t]
    | Formula.falsum => rfl
    | Formula.imp φ ψ => by simp [substEnvFormula, substEnvFormula_var φ, substEnvFormula_var ψ]
    | Formula.all α => by simp [substEnvFormula, liftSubst_var, substEnvFormula_var α]
end

mutual
  private theorem substEnvTerm_congr :
      ∀ (t : Term) (b : ℕ) (σ₁ σ₂ : ℕ → Term),
        termBound t ≤ b → (∀ k, k < b → σ₁ k = σ₂ k) →
        substEnvTerm σ₁ t = substEnvTerm σ₂ t
    | Term.var k, b, σ₁, σ₂, hb, h => by
      simp only [termBound] at hb; exact h k (by omega)
    | Term.setAbs α, b, σ₁, σ₂, hb, h => by
      simp only [termBound] at hb; simp only [substEnvTerm]; congr 1
      apply substEnvFormula_congr α (b + 1) (liftSubst σ₁) (liftSubst σ₂) (by omega)
      intro k hk; cases k with
      | zero => rfl
      | succ k' => simp only [liftSubst, h k' (by omega)]

  private theorem substEnvFormula_congr :
      ∀ (φ : Formula) (b : ℕ) (σ₁ σ₂ : ℕ → Term),
        formulaBound φ ≤ b → (∀ k, k < b → σ₁ k = σ₂ k) →
        substEnvFormula σ₁ φ = substEnvFormula σ₂ φ
    | Formula.mem s t, b, σ₁, σ₂, hb, h => by
      simp only [formulaBound, max_le_iff] at hb
      simp only [substEnvFormula, substEnvTerm_congr s b σ₁ σ₂ hb.1 h,
        substEnvTerm_congr t b σ₁ σ₂ hb.2 h]
    | Formula.falsum, _, _, _, _, _ => rfl
    | Formula.imp φ ψ, b, σ₁, σ₂, hb, h => by
      simp only [formulaBound, max_le_iff] at hb
      simp only [substEnvFormula, substEnvFormula_congr φ b σ₁ σ₂ hb.1 h,
        substEnvFormula_congr ψ b σ₁ σ₂ hb.2 h]
    | Formula.all α, b, σ₁, σ₂, hb, h => by
      simp only [formulaBound] at hb; simp only [substEnvFormula]; congr 1
      apply substEnvFormula_congr α (b + 1) (liftSubst σ₁) (liftSubst σ₂) (by omega)
      intro k hk; cases k with
      | zero => rfl
      | succ k' => simp only [liftSubst, h k' (by omega)]
end

private def shiftRen (c d : ℕ) (k : ℕ) : ℕ := if k < c then k else k + d

private lemma liftSubst_shiftRen (c d : ℕ) :
    liftSubst (renSubst (shiftRen c d)) = renSubst (shiftRen (c + 1) d) := by
  funext k; cases k with
  | zero => simp [liftSubst, renSubst, shiftRen]
  | succ k' =>
    simp only [liftSubst, renSubst, shiftRen, shiftTerm, Nat.not_lt_zero, ite_false]
    by_cases h : k' < c
    · simp [h, show k' + 1 < c + 1 by omega]
    · simp [h, show ¬ k' + 1 < c + 1 by omega]; omega

mutual
  private theorem shiftTerm_eq_substEnv :
      ∀ (c d : ℕ) (t : Term), shiftTerm c d t = substEnvTerm (renSubst (shiftRen c d)) t
    | c, d, Term.var k => by
        simp only [shiftTerm, substEnvTerm, renSubst, shiftRen]; split_ifs <;> rfl
    | c, d, Term.setAbs α => by
      simp only [shiftTerm, substEnvTerm, liftSubst_shiftRen, shiftFormula_eq_substEnv (c + 1) d α]

  private theorem shiftFormula_eq_substEnv :
      ∀ (c d : ℕ) (φ : Formula), shiftFormula c d φ = substEnvFormula (renSubst (shiftRen c d)) φ
    | c, d, Formula.mem s t => by
      simp only [shiftFormula, substEnvFormula, shiftTerm_eq_substEnv c d s,
        shiftTerm_eq_substEnv c d t]
    | _, _, Formula.falsum => rfl
    | c, d, Formula.imp φ ψ => by
      simp only [shiftFormula, substEnvFormula, shiftFormula_eq_substEnv c d φ,
        shiftFormula_eq_substEnv c d ψ]
    | c, d, Formula.all α => by
      simp only [shiftFormula, substEnvFormula, liftSubst_shiftRen,
        shiftFormula_eq_substEnv (c + 1) d α]
end

mutual
  private theorem termBound_shiftTerm :
      ∀ (c d : ℕ) (t : Term), termBound (shiftTerm c d t) ≤ termBound t + d
    | c, d, Term.var k => by
      simp only [shiftTerm]
      split_ifs <;> simp only [termBound] <;> omega
    | c, d, Term.setAbs α => by
      simp only [shiftTerm, termBound]
      have := formulaBound_shiftFormula (c + 1) d α
      omega

  private theorem formulaBound_shiftFormula :
      ∀ (c d : ℕ) (φ : Formula), formulaBound (shiftFormula c d φ) ≤ formulaBound φ + d
    | c, d, Formula.mem s t => by
      simp only [shiftFormula, formulaBound]
      have h1 := termBound_shiftTerm c d s
      have h2 := termBound_shiftTerm c d t
      omega
    | _, _, Formula.falsum => by simp [shiftFormula, formulaBound]
    | c, d, Formula.imp φ ψ => by
      simp only [shiftFormula, formulaBound]
      have h1 := formulaBound_shiftFormula c d φ
      have h2 := formulaBound_shiftFormula c d ψ
      omega
    | c, d, Formula.all α => by
      simp only [shiftFormula, formulaBound]
      have := formulaBound_shiftFormula (c + 1) d α
      omega
end

mutual
  private theorem termBound_substEnvTerm :
      ∀ (b m : ℕ) (σ : ℕ → Term) (t : Term),
        termBound t ≤ b → (∀ k, k < b → termBound (σ k) ≤ m) →
        termBound (substEnvTerm σ t) ≤ m
    | b, m, σ, Term.var k, hb, h => by
      simp only [termBound] at hb; exact h k (by omega)
    | b, m, σ, Term.setAbs α, hb, h => by
      simp only [termBound] at hb; simp only [substEnvTerm, termBound]
      have hα := formulaBound_substEnvFormula (b + 1) (m + 1) (liftSubst σ) α (by omega) (by
        intro k hk; cases k with
        | zero => simp [liftSubst, termBound]
        | succ k' =>
          simp only [liftSubst]
          have := termBound_shiftTerm 0 1 (σ k')
          have := h k' (by omega)
          omega)
      omega

  private theorem formulaBound_substEnvFormula :
      ∀ (b m : ℕ) (σ : ℕ → Term) (φ : Formula),
        formulaBound φ ≤ b → (∀ k, k < b → termBound (σ k) ≤ m) →
        formulaBound (substEnvFormula σ φ) ≤ m
    | b, m, σ, Formula.mem s t, hb, h => by
      simp only [formulaBound, max_le_iff] at hb
      simp only [substEnvFormula, formulaBound, max_le_iff]
      exact ⟨termBound_substEnvTerm b m σ s hb.1 h, termBound_substEnvTerm b m σ t hb.2 h⟩
    | _, _, _, Formula.falsum, _, _ => by simp [substEnvFormula, formulaBound]
    | b, m, σ, Formula.imp φ ψ, hb, h => by
      simp only [formulaBound, max_le_iff] at hb
      simp only [substEnvFormula, formulaBound, max_le_iff]
      exact ⟨formulaBound_substEnvFormula b m σ φ hb.1 h,
        formulaBound_substEnvFormula b m σ ψ hb.2 h⟩
    | b, m, σ, Formula.all α, hb, h => by
      simp only [formulaBound] at hb; simp only [substEnvFormula, formulaBound]
      have hα := formulaBound_substEnvFormula (b + 1) (m + 1) (liftSubst σ) α (by omega) (by
        intro k hk; cases k with
        | zero => simp [liftSubst, termBound]
        | succ k' =>
          simp only [liftSubst]
          have := termBound_shiftTerm 0 1 (σ k')
          have := h k' (by omega)
          omega)
      omega
end

mutual
  private theorem shiftTerm_shiftTerm :
      ∀ (c d₁ d₂ : ℕ) (t : Term), shiftTerm c d₂ (shiftTerm c d₁ t) = shiftTerm c (d₁ + d₂) t
    | c, d₁, d₂, Term.var k => by
      by_cases h : k < c
      · simp [shiftTerm, h]
      · have h2 : ¬ k + d₁ < c := by omega
        simp only [shiftTerm, h, h2, ite_false]
        congr 1; omega
    | c, d₁, d₂, Term.setAbs α => by
      simp only [shiftTerm, shiftFormula_shiftFormula (c + 1) d₁ d₂ α]

  private theorem shiftFormula_shiftFormula :
      ∀ (c d₁ d₂ : ℕ) (φ : Formula),
        shiftFormula c d₂ (shiftFormula c d₁ φ) = shiftFormula c (d₁ + d₂) φ
    | c, d₁, d₂, Formula.mem s t => by
      simp only [shiftFormula, shiftTerm_shiftTerm c d₁ d₂ s, shiftTerm_shiftTerm c d₁ d₂ t]
    | _, _, _, Formula.falsum => rfl
    | c, d₁, d₂, Formula.imp φ ψ => by
      simp only [shiftFormula, shiftFormula_shiftFormula c d₁ d₂ φ,
        shiftFormula_shiftFormula c d₁ d₂ ψ]
    | c, d₁, d₂, Formula.all α => by
      simp only [shiftFormula, shiftFormula_shiftFormula (c + 1) d₁ d₂ α]
end

private def substAtEnv (d : ℕ) (a : Term) (k : ℕ) : Term :=
  if k < d then Term.var k else if k = d then shiftTerm 0 d a else Term.var (k - 1)

private lemma liftSubst_substAtEnv (d : ℕ) (a : Term) :
    liftSubst (substAtEnv d a) = substAtEnv (d + 1) a := by
  funext k; cases k with
  | zero => simp [liftSubst, substAtEnv]
  | succ k' =>
    simp only [liftSubst, substAtEnv]
    by_cases hlt : k' < d
    · simp [hlt, show k' + 1 < d + 1 by omega, shiftTerm]
    · by_cases heq : k' = d
      · subst heq; simp [shiftTerm_shiftTerm]
      · simp only [hlt, heq, show ¬ k' + 1 < d + 1 by omega, show ¬ k' + 1 = d + 1 by omega,
          ite_false, shiftTerm, Nat.not_lt_zero]
        congr 1; omega

mutual
  private theorem substAtTerm_eq_substEnv :
      ∀ (d : ℕ) (a t : Term), substAtTerm d a t = substEnvTerm (substAtEnv d a) t
    | _, _, Term.var _ => rfl
    | d, a, Term.setAbs α => by
      simp only [substAtTerm, substEnvTerm, liftSubst_substAtEnv,
        substAtFormula_eq_substEnv (d + 1) a α]

  private theorem substAtFormula_eq_substEnv :
      ∀ (d : ℕ) (a : Term) (φ : Formula),
        substAtFormula d a φ = substEnvFormula (substAtEnv d a) φ
    | d, a, Formula.mem s t => by
      simp only [substAtFormula, substEnvFormula, substAtTerm_eq_substEnv d a s,
        substAtTerm_eq_substEnv d a t]
    | _, _, Formula.falsum => rfl
    | d, a, Formula.imp φ ψ => by
      simp only [substAtFormula, substEnvFormula, substAtFormula_eq_substEnv d a φ,
        substAtFormula_eq_substEnv d a ψ]
    | d, a, Formula.all α => by
      simp only [substAtFormula, substEnvFormula, liftSubst_substAtEnv,
        substAtFormula_eq_substEnv (d + 1) a α]
end

private lemma subst0_eq_substEnv (a : Term) (φ : Formula) :
    subst0 a φ = substEnvFormula (consSubst a Term.var) φ := by
  rw [subst0, substAtFormula_eq_substEnv]
  congr 1; funext k; cases k with
  | zero =>
    simp only [substAtEnv, consSubst, Nat.not_lt_zero, ite_false, ite_true]
    rw [shiftTerm_eq_substEnv]
    have h : renSubst (shiftRen 0 0) = Term.var := by funext j; simp [renSubst, shiftRen]
    rw [h, substEnvTerm_var]
  | succ _ => simp [substAtEnv, consSubst]

mutual
  private theorem substEnvTerm_renSubst_comp :
      ∀ (ρ₁ ρ₂ : ℕ → ℕ) (t : Term),
        substEnvTerm (renSubst ρ₂) (substEnvTerm (renSubst ρ₁) t) =
          substEnvTerm (renSubst (ρ₂ ∘ ρ₁)) t
    | _, _, Term.var _ => rfl
    | ρ₁, ρ₂, Term.setAbs α => by
      simp only [substEnvTerm, liftSubst_renSubst]
      have h : liftRen ρ₂ ∘ liftRen ρ₁ = liftRen (ρ₂ ∘ ρ₁) := by
        funext k; cases k <;> rfl
      rw [substEnvFormula_renSubst_comp (liftRen ρ₁) (liftRen ρ₂) α, h]

  private theorem substEnvFormula_renSubst_comp :
      ∀ (ρ₁ ρ₂ : ℕ → ℕ) (φ : Formula),
        substEnvFormula (renSubst ρ₂) (substEnvFormula (renSubst ρ₁) φ) =
          substEnvFormula (renSubst (ρ₂ ∘ ρ₁)) φ
    | ρ₁, ρ₂, Formula.mem s t => by
      simp only [substEnvFormula, substEnvTerm_renSubst_comp ρ₁ ρ₂ s,
        substEnvTerm_renSubst_comp ρ₁ ρ₂ t]
    | _, _, Formula.falsum => rfl
    | ρ₁, ρ₂, Formula.imp φ ψ => by
      simp only [substEnvFormula, substEnvFormula_renSubst_comp ρ₁ ρ₂ φ,
        substEnvFormula_renSubst_comp ρ₁ ρ₂ ψ]
    | ρ₁, ρ₂, Formula.all α => by
      simp only [substEnvFormula, liftSubst_renSubst]
      have h : liftRen ρ₂ ∘ liftRen ρ₁ = liftRen (ρ₂ ∘ ρ₁) := by
        funext k; cases k <;> rfl
      rw [substEnvFormula_renSubst_comp (liftRen ρ₁) (liftRen ρ₂) α, h]
end

mutual
  private theorem substEnvTerm_subst_ren :
      ∀ (ρ : ℕ → ℕ) (σ : ℕ → Term) (t : Term),
        substEnvTerm σ (substEnvTerm (renSubst ρ) t) = substEnvTerm (σ ∘ ρ) t
    | _, _, Term.var _ => rfl
    | ρ, σ, Term.setAbs α => by
      simp only [substEnvTerm, liftSubst_renSubst]
      have h : liftSubst σ ∘ liftRen ρ = liftSubst (σ ∘ ρ) := by
        funext k; cases k <;> rfl
      rw [substEnvFormula_subst_ren (liftRen ρ) (liftSubst σ) α, h]

  private theorem substEnvFormula_subst_ren :
      ∀ (ρ : ℕ → ℕ) (σ : ℕ → Term) (φ : Formula),
        substEnvFormula σ (substEnvFormula (renSubst ρ) φ) = substEnvFormula (σ ∘ ρ) φ
    | ρ, σ, Formula.mem s t => by
      simp only [substEnvFormula, substEnvTerm_subst_ren ρ σ s, substEnvTerm_subst_ren ρ σ t]
    | _, _, Formula.falsum => rfl
    | ρ, σ, Formula.imp φ ψ => by
      simp only [substEnvFormula, substEnvFormula_subst_ren ρ σ φ,
        substEnvFormula_subst_ren ρ σ ψ]
    | ρ, σ, Formula.all α => by
      simp only [substEnvFormula, liftSubst_renSubst]
      have h : liftSubst σ ∘ liftRen ρ = liftSubst (σ ∘ ρ) := by
        funext k; cases k <;> rfl
      rw [substEnvFormula_subst_ren (liftRen ρ) (liftSubst σ) α, h]
end

private lemma liftSubst_ren_comm (σ : ℕ → Term) (ρ : ℕ → ℕ) :
    (fun k => substEnvTerm (renSubst (liftRen ρ)) (liftSubst σ k)) =
      liftSubst (fun k => substEnvTerm (renSubst ρ) (σ k)) := by
  funext k; cases k with
  | zero => rfl
  | succ k' =>
    simp only [liftSubst, shiftTerm_eq_substEnv, substEnvTerm_renSubst_comp]
    apply congrArg (fun f => substEnvTerm f (σ k')); funext j
    simp [Function.comp, renSubst, shiftRen, liftRen]

mutual
  private theorem substEnvTerm_ren_subst :
      ∀ (σ : ℕ → Term) (ρ : ℕ → ℕ) (t : Term),
        substEnvTerm (renSubst ρ) (substEnvTerm σ t) =
          substEnvTerm (fun k => substEnvTerm (renSubst ρ) (σ k)) t
    | _, _, Term.var _ => rfl
    | σ, ρ, Term.setAbs α => by
      simp only [substEnvTerm, liftSubst_renSubst]
      rw [substEnvFormula_ren_subst (liftSubst σ) (liftRen ρ) α, liftSubst_ren_comm]

  private theorem substEnvFormula_ren_subst :
      ∀ (σ : ℕ → Term) (ρ : ℕ → ℕ) (φ : Formula),
        substEnvFormula (renSubst ρ) (substEnvFormula σ φ) =
          substEnvFormula (fun k => substEnvTerm (renSubst ρ) (σ k)) φ
    | σ, ρ, Formula.mem s t => by
      simp only [substEnvFormula, substEnvTerm_ren_subst σ ρ s, substEnvTerm_ren_subst σ ρ t]
    | _, _, Formula.falsum => rfl
    | σ, ρ, Formula.imp φ ψ => by
      simp only [substEnvFormula, substEnvFormula_ren_subst σ ρ φ,
        substEnvFormula_ren_subst σ ρ ψ]
    | σ, ρ, Formula.all α => by
      simp only [substEnvFormula, liftSubst_renSubst]
      rw [substEnvFormula_ren_subst (liftSubst σ) (liftRen ρ) α, liftSubst_ren_comm]
end

private lemma liftSubst_comp_comm (σ τ : ℕ → Term) :
    (fun k => substEnvTerm (liftSubst τ) (liftSubst σ k)) =
      liftSubst (fun k => substEnvTerm τ (σ k)) := by
  funext k; cases k with
  | zero => rfl
  | succ k' =>
    simp only [liftSubst, shiftTerm_eq_substEnv, substEnvTerm_subst_ren, substEnvTerm_ren_subst]
    congr 1; funext j; simp [Function.comp, shiftRen, liftSubst, shiftTerm_eq_substEnv]

mutual
  private theorem substEnvTerm_comp :
      ∀ (σ τ : ℕ → Term) (t : Term),
        substEnvTerm τ (substEnvTerm σ t) = substEnvTerm (fun k => substEnvTerm τ (σ k)) t
    | _, _, Term.var _ => rfl
    | σ, τ, Term.setAbs α => by
      simp only [substEnvTerm]
      rw [substEnvFormula_comp (liftSubst σ) (liftSubst τ) α, liftSubst_comp_comm]

  private theorem substEnvFormula_comp :
      ∀ (σ τ : ℕ → Term) (φ : Formula),
        substEnvFormula τ (substEnvFormula σ φ) = substEnvFormula (fun k => substEnvTerm τ (σ k)) φ
    | σ, τ, Formula.mem s t => by
      simp only [substEnvFormula, substEnvTerm_comp σ τ s, substEnvTerm_comp σ τ t]
    | _, _, Formula.falsum => rfl
    | σ, τ, Formula.imp φ ψ => by
      simp only [substEnvFormula, substEnvFormula_comp σ τ φ, substEnvFormula_comp σ τ ψ]
    | σ, τ, Formula.all α => by
      simp only [substEnvFormula]
      rw [substEnvFormula_comp (liftSubst σ) (liftSubst τ) α, liftSubst_comp_comm]
end

private lemma subst0_substEnv_lift (t : Term) (σ : ℕ → Term) (α : Formula) :
    subst0 t (substEnvFormula (liftSubst σ) α) = substEnvFormula (consSubst t σ) α := by
  rw [subst0_eq_substEnv, substEnvFormula_comp]
  congr 1; funext k; cases k with
  | zero => rfl
  | succ k' =>
    simp only [liftSubst, consSubst, shiftTerm_eq_substEnv, substEnvTerm_subst_ren]
    have h : consSubst t Term.var ∘ shiftRen 0 1 = Term.var := by
      funext j; simp [Function.comp, shiftRen, consSubst]
    rw [h, substEnvTerm_var]

private lemma subst0_shift01_term (t a : Term) :
    substEnvTerm (consSubst t Term.var) (shiftTerm 0 1 a) = a := by
  rw [shiftTerm_eq_substEnv, substEnvTerm_subst_ren]
  have : consSubst t Term.var ∘ shiftRen 0 1 = Term.var := by
    funext j; simp [Function.comp, shiftRen, consSubst]
  rw [this, substEnvTerm_var]

private lemma subst0_shift01_formula (t : Term) (φ : Formula) :
    subst0 t (shiftFormula 0 1 φ) = φ := by
  rw [subst0_eq_substEnv, shiftFormula_eq_substEnv, substEnvFormula_subst_ren]
  have : consSubst t Term.var ∘ shiftRen 0 1 = Term.var := by
    funext j; simp [Function.comp, shiftRen, consSubst]
  rw [this, substEnvFormula_var]

-- ============================================================================
-- NATURAL DEDUCTION TOOLKIT OVER `Provable` (RIGHT-NESTED `impList`)
-- ============================================================================

private def impList : List Formula → Formula → Formula
  | [], φ => φ
  | ψ :: L, φ => impList L (Formula.imp ψ φ)

private def Derives (L : List Formula) (φ : Formula) : Prop :=
  Provable (impList L φ)

private lemma p_id (φ : Formula) : Provable (Formula.imp φ φ) :=
  Provable.mp (Provable.mp (Provable.propS φ (Formula.imp φ φ) φ)
    (Provable.propK φ (Formula.imp φ φ))) (Provable.propK φ φ)

private lemma d_prov {L : List Formula} {φ : Formula} (h : Provable φ) : Derives L φ := by
  induction L generalizing φ with
  | nil => exact h
  | cons ψ L ih => exact ih (Provable.mp (Provable.propK φ ψ) h)

private lemma d_mp {L : List Formula} {φ ψ : Formula}
    (h1 : Derives L (Formula.imp φ ψ)) (h2 : Derives L φ) : Derives L ψ := by
  induction L generalizing φ ψ with
  | nil => exact Provable.mp h1 h2
  | cons χ L ih =>
    have hS : Derives L (Formula.imp (Formula.imp χ (Formula.imp φ ψ))
        (Formula.imp (Formula.imp χ φ) (Formula.imp χ ψ))) :=
      d_prov (Provable.propS χ φ ψ)
    exact ih (ih hS h1) h2

private lemma d_head (φ : Formula) (L : List Formula) : Derives (φ :: L) φ := by
  show Derives L (Formula.imp φ φ)
  exact d_prov (p_id φ)

private lemma d_tail {L : List Formula} {φ : Formula} (ψ : Formula) (h : Derives L φ) :
    Derives (ψ :: L) φ := by
  show Derives L (Formula.imp ψ φ)
  exact d_mp (d_prov (Provable.propK φ ψ)) h

private lemma d_ax {L : List Formula} {φ : Formula} (h : φ ∈ L) : Derives L φ := by
  induction L with
  | nil => cases h
  | cons ψ L ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact d_head _ _
    · exact d_tail ψ (ih h')

private lemma d_intro {L : List Formula} {φ ψ : Formula} (h : Derives (φ :: L) ψ) :
    Derives L (Formula.imp φ ψ) := h

private lemma d_weaken {L₁ L₂ : List Formula} {φ : Formula}
    (hsub : ∀ ψ ∈ L₁, ψ ∈ L₂) (h : Derives L₁ φ) : Derives L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact d_prov h
  | cons ψ L₁ ih =>
    have h1 : Derives L₂ (Formula.imp ψ φ) :=
      ih (fun χ hχ => hsub χ (List.mem_cons_of_mem ψ hχ)) h
    exact d_mp h1 (d_ax (hsub ψ (List.mem_cons_self ..)))

private lemma d_exfalso {L : List Formula} {φ : Formula} (h : Derives L Formula.falsum) :
    Derives L φ :=
  d_mp (d_prov (Provable.dne φ)) (d_intro (d_tail (neg φ) h))

private lemma d_byContra {L : List Formula} {φ : Formula}
    (h : Derives (neg φ :: L) Formula.falsum) : Derives L φ :=
  d_mp (d_prov (Provable.dne φ)) (d_intro h)

private lemma d_not_imp_left {L : List Formula} {φ ψ : Formula}
    (h : Derives L (neg (Formula.imp φ ψ))) : Derives L φ := by
  apply d_byContra
  have h2 : Derives (neg φ :: L) (Formula.imp φ ψ) :=
    d_intro (d_exfalso (d_mp (φ := φ) (d_tail φ (d_head (neg φ) L)) (d_head φ _)))
  exact d_mp (d_tail _ h) h2

private lemma d_not_imp_right {L : List Formula} {φ ψ : Formula}
    (h : Derives L (neg (Formula.imp φ ψ))) : Derives L (neg ψ) := by
  apply d_intro
  have h2 : Derives (ψ :: L) (Formula.imp φ ψ) := d_intro (d_tail φ (d_head ψ L))
  exact d_mp (d_tail _ h) h2

private lemma d_conjIntro {L : List Formula} {φ ψ : Formula}
    (h1 : Derives L φ) (h2 : Derives L ψ) : Derives L (conj φ ψ) :=
  d_intro (d_mp (d_mp (d_head _ _) (d_tail _ h1)) (d_tail _ h2))

private lemma d_conjLeft {L : List Formula} {φ ψ : Formula} (h : Derives L (conj φ ψ)) :
    Derives L φ := d_not_imp_left h

private lemma d_conjRight {L : List Formula} {φ ψ : Formula} (h : Derives L (conj φ ψ)) :
    Derives L ψ := d_mp (d_prov (Provable.dne ψ)) (d_not_imp_right h)

private lemma d_iffIntro {L : List Formula} {φ ψ : Formula}
    (h1 : Derives (φ :: L) ψ) (h2 : Derives (ψ :: L) φ) : Derives L (iff φ ψ) :=
  d_conjIntro (d_intro h1) (d_intro h2)

private lemma d_iffMp {L : List Formula} {φ ψ : Formula}
    (h1 : Derives L (iff φ ψ)) (h2 : Derives L φ) : Derives L ψ :=
  d_mp (d_conjLeft h1) h2

private lemma d_iffMpr {L : List Formula} {φ ψ : Formula}
    (h1 : Derives L (iff φ ψ)) (h2 : Derives L ψ) : Derives L φ :=
  d_mp (d_conjRight h1) h2

private lemma d_allElim {L : List Formula} {α : Formula} (t : Term)
    (h : Derives L (Formula.all α)) : Derives L (subst0 t α) :=
  d_mp (d_prov (Provable.allElim α t)) h

private lemma d_exIntro {L : List Formula} {α : Formula} (t : Term)
    (h : Derives L (subst0 t α)) : Derives L (ex α) :=
  d_intro (d_mp (d_allElim t (d_head _ _)) (d_tail _ h))

private lemma provable_substEnv :
    ∀ (k : ℕ) (φ : Formula) (σ : ℕ → Term),
      formulaBound φ ≤ k → Provable φ → Provable (substEnvFormula σ φ)
  | 0, φ, σ, hb, hp => by
    have h : substEnvFormula σ φ = φ := by
      rw [substEnvFormula_congr φ 0 σ Term.var hb (fun _ h => by omega), substEnvFormula_var]
    rwa [h]
  | k + 1, φ, σ, hb, hp => by
    have hgen : Provable (Formula.all φ) := Provable.gen hp
    have hb' : formulaBound (Formula.all φ) ≤ k := by simp [formulaBound]; omega
    have hih := provable_substEnv k (Formula.all φ) (fun j => σ (j + 1)) hb' hgen
    have helim := Provable.mp (Provable.allElim _ (σ 0)) hih
    have heq : subst0 (σ 0) (substEnvFormula (liftSubst (fun j => σ (j + 1))) φ) =
        substEnvFormula σ φ := by
      rw [subst0_substEnv_lift]
      congr 1; funext j; cases j <;> rfl
    rwa [heq] at helim

private lemma fresh_allIntro_imp (c : ℕ) (φ α : Formula)
    (hφ : formulaBound φ ≤ c) (hα : formulaBound α ≤ c + 1)
    (h : Provable (Formula.imp φ (subst0 (Term.var c) α))) :
    Provable (Formula.imp φ (Formula.all α)) := by
  let σ : ℕ → Term := fun j => if j = c then Term.var 0 else Term.var (j + 1)
  have hb_sub : formulaBound (subst0 (Term.var c) α) ≤ c + 1 := by
    rw [subst0_eq_substEnv]
    apply formulaBound_substEnvFormula (c + 1) (c + 1) (consSubst (Term.var c) Term.var) α hα
    intro k hk; cases k with
    | zero => simp [consSubst, termBound]
    | succ k' => simp [consSubst, termBound]; omega
  have hsub := provable_substEnv (c + 1) _ σ (by simp [formulaBound]; omega) h
  have h1 : substEnvFormula σ φ = shiftFormula 0 1 φ := by
    rw [shiftFormula_eq_substEnv]
    apply substEnvFormula_congr φ c σ (renSubst (shiftRen 0 1)) hφ
    intro k hk; simp [σ, renSubst, shiftRen, show k ≠ c by omega]
  have h2 : substEnvFormula σ (subst0 (Term.var c) α) = α := by
    rw [subst0_eq_substEnv, substEnvFormula_comp]
    rw [substEnvFormula_congr α (c + 1) _ Term.var hα]
    · exact substEnvFormula_var α
    · intro k hk; cases k with
      | zero => simp [consSubst, substEnvTerm, σ]
      | succ k' =>
        have hne : k' ≠ c := by omega
        simp [consSubst, substEnvTerm, σ, hne]
  simp only [substEnvFormula, h1, h2] at hsub
  exact Provable.mp (Provable.allDist φ α) (Provable.gen hsub)

private def conjList : List Formula → Formula
  | [] => Formula.imp Formula.falsum Formula.falsum
  | [ψ] => ψ
  | ψ :: L => conj ψ (conjList L)

private lemma formulaBound_conjList (L : List Formula) (c : ℕ)
    (hL : ∀ ψ ∈ L, formulaBound ψ ≤ c) : formulaBound (conjList L) ≤ c := by
  induction L with
  | nil => simp [conjList, formulaBound]
  | cons ψ L ih =>
    cases L with
    | nil => exact hL ψ (by simp)
    | cons _ _ =>
      have h1 := hL ψ (by simp)
      have h2 := ih (fun ξ hξ => hL ξ (List.mem_cons_of_mem ψ hξ))
      simp only [conjList, conj, neg, formulaBound]; omega

private lemma derives_iff_conjList (L : List Formula) (φ : Formula) :
    Derives L φ ↔ Provable (Formula.imp (conjList L) φ) := by
  constructor
  · intro h
    have hmem : ∀ ψ ∈ L, Derives [conjList L] ψ := by
      clear h
      induction L with
      | nil => intro _ h; cases h
      | cons ψ L ih =>
        cases L with
        | nil =>
          intro χ hχ
          have : χ = ψ := by simpa using hχ
          subst this; exact d_head _ _
        | cons _ _ =>
          intro ξ hξ
          rcases List.mem_cons.mp hξ with rfl | hξ'
          · exact d_conjLeft (d_head _ _)
          · exact d_mp (d_prov (ih ξ hξ')) (d_conjRight (d_head _ _))
    have hstep : ∀ (M : List Formula) (θ : Formula),
        (∀ ψ ∈ M, Derives [conjList L] ψ) → Derives M θ → Derives [conjList L] θ := by
      intro M θ hm hM
      induction M generalizing θ with
      | nil => exact d_prov hM
      | cons ψ M ihM =>
        have h1 := ihM (Formula.imp ψ θ) (fun ξ hξ => hm ξ (List.mem_cons_of_mem ψ hξ)) hM
        exact d_mp h1 (hm ψ (by simp))
    exact hstep L φ hmem h
  · intro h
    have hconj : Derives L (conjList L) := by
      clear h
      induction L with
      | nil => exact p_id Formula.falsum
      | cons ψ L ih =>
        cases L with
        | nil => exact d_head _ _
        | cons _ _ => exact d_conjIntro (d_head _ _) (d_tail ψ ih)
    exact d_mp (d_prov h) hconj

private lemma fresh_allIntro (c : ℕ) (L : List Formula) (α : Formula)
    (hL : ∀ ψ ∈ L, formulaBound ψ ≤ c) (hα : formulaBound α ≤ c + 1)
    (h : Derives L (subst0 (Term.var c) α)) : Derives L (Formula.all α) := by
  rw [derives_iff_conjList] at h ⊢
  exact fresh_allIntro_imp c (conjList L) α (formulaBound_conjList L c hL) hα h

private lemma d_exElim {L : List Formula} {α ψ : Formula}
    (c : ℕ) (hL : ∀ χ ∈ L, formulaBound χ ≤ c)
    (hα : formulaBound α ≤ c + 1) (hψ : formulaBound ψ ≤ c)
    (hex : Derives L (ex α)) (hbody : Derives (subst0 (Term.var c) α :: L) ψ) :
    Derives L ψ := by
  apply d_byContra
  have h1 : Derives (neg ψ :: L) (neg (subst0 (Term.var c) α)) :=
    d_intro (d_mp (φ := ψ) (d_tail _ (d_head (neg ψ) L))
      (d_weaken (by intro x hx; simp at hx ⊢; tauto) hbody))
  have h2 : Derives (neg ψ :: L) (Formula.all (neg α)) :=
    fresh_allIntro c (neg ψ :: L) (neg α)
      (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · simp [neg, formulaBound, hψ]
          · exact hL x hx')
      (by simp [neg, formulaBound, hα]) h1
  exact d_mp (d_tail _ hex) h2

-- ============================================================================
-- EXPLICIT INJECTIVE CODING (REUSED IN PART 4 + HENKIN ENUMERATION)
-- ============================================================================

mutual
  def encTerm : Term → ℕ
    | Term.var k => Nat.pair 0 k + 1
    | Term.setAbs α => Nat.pair 1 (encFormula α) + 1

  def encFormula : Formula → ℕ
    | Formula.mem s t => Nat.pair 0 (Nat.pair (encTerm s) (encTerm t)) + 1
    | Formula.falsum => Nat.pair 1 0 + 1
    | Formula.imp φ ψ => Nat.pair 2 (Nat.pair (encFormula φ) (encFormula ψ)) + 1
    | Formula.all α => Nat.pair 3 (encFormula α) + 1
end

mutual
  private def decTerm : ℕ → Option Term
    | 0 => none
    | n + 1 =>
      if (Nat.unpair n).1 = 0 then some (Term.var (Nat.unpair n).2)
      else if (Nat.unpair n).1 = 1 then (decFormula (Nat.unpair n).2).map Term.setAbs
      else none
  termination_by n => n
  decreasing_by
    exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

  private def decFormula : ℕ → Option Formula
    | 0 => none
    | n + 1 =>
      if (Nat.unpair n).1 = 0 then
        match decTerm (Nat.unpair (Nat.unpair n).2).1,
              decTerm (Nat.unpair (Nat.unpair n).2).2 with
        | some s, some t => some (Formula.mem s t)
        | _, _ => none
      else if (Nat.unpair n).1 = 1 then
        if (Nat.unpair n).2 = 0 then some Formula.falsum else none
      else if (Nat.unpair n).1 = 2 then
        match decFormula (Nat.unpair (Nat.unpair n).2).1,
              decFormula (Nat.unpair (Nat.unpair n).2).2 with
        | some φ, some ψ => some (Formula.imp φ ψ)
        | _, _ => none
      else if (Nat.unpair n).1 = 3 then
        (decFormula (Nat.unpair n).2).map Formula.all
      else none
  termination_by n => n
  decreasing_by
    all_goals
      first
      | exact Nat.lt_succ_of_le (Nat.unpair_right_le n)
      | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le n))
      | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le n))
end

mutual
  private theorem decTerm_encTerm : ∀ t : Term, decTerm (encTerm t) = some t
    | Term.var k => by rw [encTerm, decTerm]; simp [Nat.unpair_pair]
    | Term.setAbs α => by
      rw [encTerm, decTerm]
      simp [Nat.unpair_pair, decFormula_encFormula α]

  private theorem decFormula_encFormula : ∀ φ : Formula, decFormula (encFormula φ) = some φ
    | Formula.mem s t => by
      rw [encFormula, decFormula]
      simp [Nat.unpair_pair, decTerm_encTerm s, decTerm_encTerm t]
    | Formula.falsum => by rw [encFormula, decFormula]; simp [Nat.unpair_pair]
    | Formula.imp φ ψ => by
      rw [encFormula, decFormula]
      simp [Nat.unpair_pair, decFormula_encFormula φ, decFormula_encFormula ψ]
    | Formula.all α => by
      rw [encFormula, decFormula]
      simp [Nat.unpair_pair, decFormula_encFormula α]
end

theorem encFormula_injective : Function.Injective encFormula := by
  intro φ ψ h
  have := congrArg decFormula h
  rw [decFormula_encFormula, decFormula_encFormula] at this
  exact Option.some.inj this

-- ============================================================================
-- HENKIN COMPLETENESS FOR PURE {∈} FORMULAS OVER AST (EMPTY + ADJUNCTION)
-- ============================================================================

private def maxBound : List Formula → ℕ
  | [] => 0
  | ψ :: L => max (formulaBound ψ) (maxBound L)

private lemma formulaBound_le_maxBound {L : List Formula} {ψ : Formula} (h : ψ ∈ L) :
    formulaBound ψ ≤ maxBound L := by
  induction L with
  | nil => cases h
  | cons χ L ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

private def enumFormula (n : ℕ) : Formula :=
  (decFormula n).getD Formula.falsum

private lemma enumFormula_surj (φ : Formula) : ∃ n, enumFormula n = φ :=
  ⟨encFormula φ, by simp [enumFormula, decFormula_encFormula]⟩

private noncomputable def henkinStep (n : ℕ) (Γ : List Formula) : List Formula := by
  classical
  exact
    if n % 2 = 0 then
      if ¬ Derives (enumFormula (n / 2) :: Γ) Formula.falsum then
        enumFormula (n / 2) :: Γ
      else neg (enumFormula (n / 2)) :: Γ
    else
      Formula.imp
        (subst0 (Term.var (max (maxBound Γ) (formulaBound (enumFormula (n / 2)))))
          (enumFormula (n / 2)))
        (Formula.all (enumFormula (n / 2))) :: Γ

private noncomputable def henkinSeq (φ₀ : Formula) : ℕ → List Formula
  | 0 => [neg φ₀]
  | n + 1 => henkinStep n (henkinSeq φ₀ n)

private lemma henkinSeq_subset (φ₀ : Formula) {m n : ℕ} (h : m ≤ n) :
    ∀ ψ ∈ henkinSeq φ₀ m, ψ ∈ henkinSeq φ₀ n := by
  induction h with
  | refl => exact fun _ hp => hp
  | step _ ih =>
    intro ψ hψ
    have hm := ih ψ hψ
    unfold henkinSeq henkinStep
    split_ifs <;> exact List.mem_cons_of_mem _ hm

private lemma henkinSeq_consistent (φ₀ : Formula) (hnp : ¬ Provable φ₀) :
    ∀ n, ¬ Derives (henkinSeq φ₀ n) Formula.falsum := by
  intro n
  induction n with
  | zero => intro hc; exact hnp (d_byContra hc)
  | succ n ih =>
    unfold henkinSeq henkinStep
    by_cases hev : n % 2 = 0
    · simp only [hev, ite_true]
      by_cases hcons : ¬ Derives (enumFormula (n / 2) :: henkinSeq φ₀ n) Formula.falsum
      · simp only [hcons]; exact hcons
      · simp only [hcons, ite_false]
        intro hneg
        have hpos : Derives (enumFormula (n / 2) :: henkinSeq φ₀ n) Formula.falsum :=
          not_not.mp hcons
        exact ih (d_mp (d_intro hneg) (d_intro hpos))
    · simp only [hev, ite_false]
      intro hbot
      set α := enumFormula (n / 2)
      set Γ := henkinSeq φ₀ n
      set c := max (maxBound Γ) (formulaBound α)
      have hnimp : Derives Γ (neg (Formula.imp (subst0 (Term.var c) α) (Formula.all α))) :=
        d_intro hbot
      have hsub : Derives Γ (subst0 (Term.var c) α) := d_not_imp_left hnimp
      have hnall : Derives Γ (neg (Formula.all α)) := d_not_imp_right hnimp
      have hall : Derives Γ (Formula.all α) :=
        fresh_allIntro c Γ α
          (fun ψ hψ => (formulaBound_le_maxBound hψ).trans (le_max_left _ _))
          (by have := le_max_right (maxBound Γ) (formulaBound α); omega) hsub
      exact ih (d_mp hnall hall)

private def HenkinSet (φ₀ : Formula) : Set Formula :=
  {ψ | ∃ n, ψ ∈ henkinSeq φ₀ n}

private lemma henkin_finite_consistent (φ₀ : Formula) (hnp : ¬ Provable φ₀)
    (L : List Formula) (hL : ∀ ψ ∈ L, ψ ∈ HenkinSet φ₀) :
    ¬ Derives L Formula.falsum := by
  have hex : ∃ N, ∀ ψ ∈ L, ψ ∈ henkinSeq φ₀ N := by
    induction L with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons ψ L ih =>
      obtain ⟨n₁, hn₁⟩ := hL ψ (by simp)
      obtain ⟨n₂, hn₂⟩ := ih (fun χ hχ => hL χ (List.mem_cons_of_mem ψ hχ))
      refine ⟨max n₁ n₂, fun χ hχ => ?_⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact henkinSeq_subset φ₀ (le_max_left n₁ n₂) χ hn₁
      · exact henkinSeq_subset φ₀ (le_max_right n₁ n₂) χ (hn₂ χ hχ')
  obtain ⟨N, hN⟩ := hex
  intro hbot
  exact henkinSeq_consistent φ₀ hnp N (d_weaken hN hbot)

private lemma henkin_mem_or_neg (φ₀ : Formula) (ψ : Formula) :
    ψ ∈ HenkinSet φ₀ ∨ neg ψ ∈ HenkinSet φ₀ := by
  obtain ⟨k, hk⟩ := enumFormula_surj ψ
  have hstep : henkinSeq φ₀ (2 * k + 1) = henkinStep (2 * k) (henkinSeq φ₀ (2 * k)) := rfl
  unfold henkinStep at hstep
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [if_pos hev, hdiv, hk] at hstep
  by_cases hc : ¬ Derives (ψ :: henkinSeq φ₀ (2 * k)) Formula.falsum
  · left; exact ⟨2 * k + 1, by rw [hstep, if_pos hc]; exact List.mem_cons_self ..⟩
  · right; exact ⟨2 * k + 1, by rw [hstep, if_neg hc]; exact List.mem_cons_self ..⟩

private lemma henkin_closed_derives (φ₀ : Formula) (hnp : ¬ Provable φ₀)
    (L : List Formula) (hL : ∀ ψ ∈ L, ψ ∈ HenkinSet φ₀) {χ : Formula}
    (h : Derives L χ) : χ ∈ HenkinSet φ₀ := by
  rcases henkin_mem_or_neg φ₀ χ with hmem | hneg
  · exact hmem
  · exfalso
    apply henkin_finite_consistent φ₀ hnp (neg χ :: L)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h'
        · exact hneg
        · exact hL ψ h')
    exact d_mp (d_head _ _) (d_tail _ h)

private lemma henkin_provable (φ₀ : Formula) (hnp : ¬ Provable φ₀) {χ : Formula}
    (h : Provable χ) : χ ∈ HenkinSet φ₀ :=
  henkin_closed_derives φ₀ hnp [] (fun _ h => by cases h) h

private lemma henkin_witness (φ₀ : Formula) (α : Formula) :
    ∃ c : ℕ, Formula.imp (subst0 (Term.var c) α) (Formula.all α) ∈ HenkinSet φ₀ := by
  obtain ⟨k, hk⟩ := enumFormula_surj α
  have hstep : henkinSeq φ₀ (2 * k + 2) = henkinStep (2 * k + 1) (henkinSeq φ₀ (2 * k + 1)) := rfl
  unfold henkinStep at hstep
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [hodd, ite_false, hdiv, hk] at hstep
  refine ⟨max (maxBound (henkinSeq φ₀ (2 * k + 1))) (formulaBound α), 2 * k + 2, ?_⟩
  rw [hstep]
  exact List.mem_cons_self ..

mutual
  def IsPureTerm : Term → Prop
    | Term.var _ => True
    | Term.setAbs _ => False

  def IsPureFormula : Formula → Prop
    | Formula.mem s t => IsPureTerm s ∧ IsPureTerm t
    | Formula.falsum => True
    | Formula.imp φ ψ => IsPureFormula φ ∧ IsPureFormula ψ
    | Formula.all α => IsPureFormula α
end

def consVal {M : Type} (w : M) (ρ : ℕ → M) : ℕ → M
  | 0 => w
  | k + 1 => ρ k

def satPure {M : Type} (mem : M → M → Prop) : (ℕ → M) → Formula → Prop
  | ρ, Formula.mem (Term.var i) (Term.var j) => mem (ρ i) (ρ j)
  | _, Formula.mem _ _ => False
  | _, Formula.falsum => False
  | ρ, Formula.imp φ ψ => satPure mem ρ φ → satPure mem ρ ψ
  | ρ, Formula.all α => ∀ w : M, satPure mem (consVal w ρ) α

private def henkinEq (φ₀ : Formula) (s t : Term) : Prop :=
  eqTerm s t ∈ HenkinSet φ₀

private lemma henkinEq_refl (φ₀ : Formula) (hnp : ¬ Provable φ₀) (s : Term) :
    henkinEq φ₀ s s :=
  henkin_provable φ₀ hnp (Provable.gen (p_id _))

private lemma substEnv_eqTerm (σ : ℕ → Term) (a b : Term) :
    substEnvFormula σ (eqTerm a b) = eqTerm (substEnvTerm σ a) (substEnvTerm σ b) := by
  have hsh : ∀ u : Term, substEnvTerm (liftSubst σ) (shiftTerm 0 1 u) =
      shiftTerm 0 1 (substEnvTerm σ u) := by
    intro u
    rw [shiftTerm_eq_substEnv, shiftTerm_eq_substEnv,
      substEnvTerm_subst_ren, substEnvTerm_ren_subst]
    apply congrArg (fun f => substEnvTerm f u); funext k
    simp [Function.comp, shiftRen, liftSubst, shiftTerm_eq_substEnv]
  simp only [eqTerm, substEnvFormula, substEnvTerm, liftSubst, hsh]

private lemma henkinEq_trans (φ₀ : Formula) (hnp : ¬ Provable φ₀) {s t r : Term}
    (h1 : henkinEq φ₀ s t) (h2 : henkinEq φ₀ t r) : henkinEq φ₀ s r := by
  have hprov : Provable (Formula.imp (eqTerm s t) (Formula.imp (eqTerm t r) (eqTerm s r))) := by
    let c := max (termBound s) (max (termBound t) (termBound r))
    show Derives [] (Formula.imp (eqTerm s t) (Formula.imp (eqTerm t r) (eqTerm s r)))
    apply d_intro; apply d_intro
    apply fresh_allIntro c [eqTerm t r, eqTerm s t]
      (Formula.imp (Formula.mem (shiftTerm 0 1 s) (Term.var 0))
        (Formula.mem (shiftTerm 0 1 r) (Term.var 0)))
    · intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · simp only [eqTerm, formulaBound, termBound]
        have := termBound_shiftTerm 0 1 t; have := termBound_shiftTerm 0 1 r; omega
      · have : ψ = eqTerm s t := by simpa using hψ'
        subst this
        simp only [eqTerm, formulaBound, termBound]
        have := termBound_shiftTerm 0 1 s; have := termBound_shiftTerm 0 1 t; omega
    · simp only [formulaBound, termBound]
      have := termBound_shiftTerm 0 1 s; have := termBound_shiftTerm 0 1 r; omega
    · have hsub1 : ∀ a : Term, substAtTerm 0 (Term.var c) (shiftTerm 0 1 a) = a := by
        intro a
        rw [substAtTerm_eq_substEnv]
        have : substAtEnv 0 (Term.var c) = consSubst (Term.var c) Term.var := by
          funext k; cases k <;> simp [substAtEnv, consSubst, shiftTerm]
        rw [this]; exact subst0_shift01_term (Term.var c) a
      have he1 : Derives [eqTerm t r, eqTerm s t]
          (Formula.imp (Formula.mem s (Term.var c)) (Formula.mem t (Term.var c))) := by
        have h := d_allElim (Term.var c) (d_tail (eqTerm t r) (d_head (eqTerm s t) []))
        simpa only [subst0, substAtFormula, substAtTerm, hsub1, Nat.not_lt_zero, ite_false,
          ite_true, shiftTerm, Nat.add_zero] using h
      have he2 : Derives [eqTerm t r, eqTerm s t]
          (Formula.imp (Formula.mem t (Term.var c)) (Formula.mem r (Term.var c))) := by
        have h := d_allElim (Term.var c) (d_head (eqTerm t r) [eqTerm s t])
        simpa only [subst0, substAtFormula, substAtTerm, hsub1, Nat.not_lt_zero, ite_false,
          ite_true, shiftTerm, Nat.add_zero] using h
      have hgoal : Derives [eqTerm t r, eqTerm s t]
          (Formula.imp (Formula.mem s (Term.var c)) (Formula.mem r (Term.var c))) :=
        d_intro (d_mp (d_tail _ he2) (d_mp (d_tail _ he1) (d_head _ _)))
      simpa only [subst0, substAtFormula, substAtTerm, hsub1, Nat.not_lt_zero, ite_false,
        ite_true, shiftTerm, Nat.add_zero] using hgoal
  exact henkin_closed_derives φ₀ hnp [eqTerm t r, eqTerm s t]
    (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl <;> assumption)
    (d_mp (d_mp (d_prov hprov) (d_tail _ (d_head _ _))) (d_head _ _))

private lemma provable_leibniz_inst (α : Formula) (s t : Term) :
    Provable (Formula.imp (eqTerm s t) (Formula.imp (subst0 s α) (subst0 t α))) := by
  have h1 := Provable.mp (Provable.allElim _ s) (Provable.axLeibniz α)
  have h1_eq : subst0 s (Formula.all (Formula.imp (eqTerm (Term.var 1) (Term.var 0))
      (Formula.imp (shiftFormula 0 1 α) (shiftFormula 1 1 α)))) =
      Formula.all (Formula.imp (eqTerm (shiftTerm 0 1 s) (Term.var 0))
        (Formula.imp (shiftFormula 0 1 (subst0 s α)) α)) := by
    rw [subst0_eq_substEnv]
    simp only [substEnvFormula, substEnv_eqTerm, substEnvTerm, liftSubst, consSubst]
    congr 1; congr 1; congr 1
    · rw [shiftFormula_eq_substEnv, shiftFormula_eq_substEnv, substEnvFormula_subst_ren,
        subst0_eq_substEnv, substEnvFormula_ren_subst]
      apply congrArg (fun f => substEnvFormula f α); funext k; cases k with
      | zero => simp [Function.comp, shiftRen, liftSubst, consSubst, shiftTerm_eq_substEnv]
      | succ k' => simp [Function.comp, shiftRen, liftSubst, consSubst, shiftTerm_eq_substEnv]
    · rw [shiftFormula_eq_substEnv, substEnvFormula_subst_ren]
      have h : liftSubst (consSubst s Term.var) ∘ shiftRen 1 1 = Term.var := by
        funext k; cases k with
        | zero => rfl
        | succ k' => simp [Function.comp, shiftRen, liftSubst, consSubst, shiftTerm]
      rw [h, substEnvFormula_var]
  rw [h1_eq] at h1
  have h2 := Provable.mp (Provable.allElim _ t) h1
  have h2_eq : subst0 t (Formula.imp (eqTerm (shiftTerm 0 1 s) (Term.var 0))
      (Formula.imp (shiftFormula 0 1 (subst0 s α)) α)) =
      Formula.imp (eqTerm s t) (Formula.imp (subst0 s α) (subst0 t α)) := by
    rw [subst0_eq_substEnv]
    simp only [substEnvFormula, substEnv_eqTerm, substEnvTerm, consSubst, subst0_shift01_term]
    congr 1; congr 1
    · rw [← subst0_eq_substEnv, subst0_shift01_formula]
    · rw [← subst0_eq_substEnv]
  rwa [h2_eq] at h2

private lemma henkinEq_symm (φ₀ : Formula) (hnp : ¬ Provable φ₀) {s t : Term}
    (h : henkinEq φ₀ s t) : henkinEq φ₀ t s := by
  let α := eqTerm (Term.var 0) (shiftTerm 0 1 s)
  have hleib := provable_leibniz_inst α s t
  have hsub : ∀ u : Term, subst0 u α = eqTerm u s := by
    intro u
    rw [subst0_eq_substEnv]
    simp only [α, substEnv_eqTerm, substEnvTerm, consSubst, subst0_shift01_term]
  rw [hsub s, hsub t] at hleib
  exact henkin_closed_derives φ₀ hnp [eqTerm s s, eqTerm s t]
    (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl
        · exact henkinEq_refl φ₀ hnp s
        · exact h)
    (d_mp (d_mp (d_prov hleib) (d_tail _ (d_head _ _))) (d_head _ _))

private lemma henkin_mem_congr (φ₀ : Formula) (hnp : ¬ Provable φ₀) {s₁ s₂ t₁ t₂ : Term}
    (hs : henkinEq φ₀ s₁ s₂) (ht : henkinEq φ₀ t₁ t₂) :
    (Formula.mem s₁ t₁ ∈ HenkinSet φ₀) = (Formula.mem s₂ t₂ ∈ HenkinSet φ₀) := by
  have hdir : ∀ {a₁ a₂ b₁ b₂ : Term}, henkinEq φ₀ a₁ a₂ → henkinEq φ₀ b₁ b₂ →
      Formula.mem a₁ b₁ ∈ HenkinSet φ₀ → Formula.mem a₂ b₂ ∈ HenkinSet φ₀ := by
    intro a₁ a₂ b₁ b₂ ha hb hmem
    have hstep1 : Formula.mem a₂ b₁ ∈ HenkinSet φ₀ := by
      have helim : Provable (Formula.imp (eqTerm a₁ a₂)
          (Formula.imp (Formula.mem a₁ b₁) (Formula.mem a₂ b₁))) := by
        have h := Provable.allElim
          (Formula.imp (Formula.mem (shiftTerm 0 1 a₁) (Term.var 0))
            (Formula.mem (shiftTerm 0 1 a₂) (Term.var 0))) b₁
        rw [subst0_eq_substEnv] at h
        simp only [substEnvFormula, substEnvTerm, consSubst, subst0_shift01_term] at h
        exact h
      exact henkin_closed_derives φ₀ hnp [Formula.mem a₁ b₁, eqTerm a₁ a₂]
        (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl <;> assumption)
        (d_mp (d_mp (d_prov helim) (d_tail _ (d_head _ _))) (d_head _ _))
    have hleib := provable_leibniz_inst (Formula.mem (shiftTerm 0 1 a₂) (Term.var 0)) b₁ b₂
    have hsub : ∀ b : Term, subst0 b (Formula.mem (shiftTerm 0 1 a₂) (Term.var 0)) =
        Formula.mem a₂ b := by
      intro b
      rw [subst0_eq_substEnv]
      simp only [substEnvFormula, substEnvTerm, consSubst, subst0_shift01_term]
    rw [hsub b₁, hsub b₂] at hleib
    exact henkin_closed_derives φ₀ hnp [Formula.mem a₂ b₁, eqTerm b₁ b₂]
      (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl <;> assumption)
      (d_mp (d_mp (d_prov hleib) (d_tail _ (d_head _ _))) (d_head _ _))
  exact propext ⟨hdir hs ht, hdir (henkinEq_symm φ₀ hnp hs) (henkinEq_symm φ₀ hnp ht)⟩

private abbrev HenkinModel (φ₀ : Formula) := Quot (henkinEq φ₀)

private def henkinMem (φ₀ : Formula) (hnp : ¬ Provable φ₀) :
    HenkinModel φ₀ → HenkinModel φ₀ → Prop :=
  Quot.lift₂ (fun s t => Formula.mem s t ∈ HenkinSet φ₀)
    (fun s _ _ ht => henkin_mem_congr φ₀ hnp (henkinEq_refl φ₀ hnp s) ht)
    (fun _ _ t hs => henkin_mem_congr φ₀ hnp hs (henkinEq_refl φ₀ hnp t))

private theorem truth_lemma_pure (φ₀ : Formula) (hnp : ¬ Provable φ₀) :
    ∀ (φ : Formula), IsPureFormula φ → ∀ (σ : ℕ → Term),
      satPure (henkinMem φ₀ hnp) (fun k => Quot.mk (henkinEq φ₀) (σ k)) φ ↔
        substEnvFormula σ φ ∈ HenkinSet φ₀
  | Formula.mem s t, hp, σ => by
    cases s with
    | setAbs _ => exact False.elim hp.1
    | var i =>
      cases t with
      | setAbs _ => exact False.elim hp.2
      | var j => rfl
  | Formula.falsum, _, _ => by
    constructor
    · intro h; exact False.elim h
    · intro h
      exact henkin_finite_consistent φ₀ hnp [Formula.falsum]
        (by intro ψ hψ; simp at hψ; subst hψ; exact h) (d_head _ _)
  | Formula.imp φ ψ, hp, σ => by
    simp only [satPure, substEnvFormula,
      truth_lemma_pure φ₀ hnp φ hp.1 σ, truth_lemma_pure φ₀ hnp ψ hp.2 σ]
    constructor
    · intro h
      rcases henkin_mem_or_neg φ₀ (substEnvFormula σ φ) with hφ | hnφ
      · exact henkin_closed_derives φ₀ hnp [substEnvFormula σ ψ]
          (by intro χ hχ; simp at hχ; subst hχ; exact h hφ)
          (d_mp (d_prov (Provable.propK _ _)) (d_head _ _))
      · exact henkin_closed_derives φ₀ hnp [neg (substEnvFormula σ φ)]
          (by intro χ hχ; simp at hχ; subst hχ; exact hnφ)
          (d_intro (d_exfalso (d_mp (φ := substEnvFormula σ φ)
            (d_tail _ (d_head _ _)) (d_head _ _))))
    · intro himp hφ
      exact henkin_closed_derives φ₀ hnp [substEnvFormula σ φ,
          Formula.imp (substEnvFormula σ φ) (substEnvFormula σ ψ)]
        (by intro χ hχ; simp at hχ; rcases hχ with rfl | rfl <;> assumption)
        (d_mp (d_tail _ (d_head _ _)) (d_head _ _))
  | Formula.all α, hp, σ => by
    simp only [satPure, substEnvFormula]
    constructor
    · intro hall
      obtain ⟨c, hc⟩ := henkin_witness φ₀ (substEnvFormula (liftSubst σ) α)
      have hsub := hall (Quot.mk (henkinEq φ₀) (Term.var c))
      have heq : consVal (Quot.mk (henkinEq φ₀) (Term.var c))
          (fun k => Quot.mk (henkinEq φ₀) (σ k)) =
          (fun k => Quot.mk (henkinEq φ₀) (consSubst (Term.var c) σ k)) := by
        funext k; cases k <;> rfl
      rw [heq, truth_lemma_pure φ₀ hnp α hp (consSubst (Term.var c) σ)] at hsub
      rw [← subst0_substEnv_lift] at hsub
      exact henkin_closed_derives φ₀ hnp
        [subst0 (Term.var c) (substEnvFormula (liftSubst σ) α),
          Formula.imp (subst0 (Term.var c) (substEnvFormula (liftSubst σ) α))
            (Formula.all (substEnvFormula (liftSubst σ) α))]
        (by intro χ hχ; simp at hχ; rcases hχ with rfl | rfl <;> assumption)
        (d_mp (d_tail _ (d_head _ _)) (d_head _ _))
    · intro hall w
      refine Quot.inductionOn w fun t => ?_
      have heq : consVal (Quot.mk (henkinEq φ₀) t) (fun k => Quot.mk (henkinEq φ₀) (σ k)) =
          (fun k => Quot.mk (henkinEq φ₀) (consSubst t σ k)) := by
        funext k; cases k <;> rfl
      rw [heq, truth_lemma_pure φ₀ hnp α hp (consSubst t σ), ← subst0_substEnv_lift]
      exact henkin_closed_derives φ₀ hnp [Formula.all (substEnvFormula (liftSubst σ) α)]
        (by intro χ hχ; simp at hχ; subst hχ; exact hall)
        (d_allElim t (d_head _ _))

lemma satPure_neg {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {φ : Formula} :
    satPure mem ρ (neg φ) ↔ ¬ satPure mem ρ φ := Iff.rfl

lemma satPure_disj {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {φ ψ : Formula} :
    satPure mem ρ (disj φ ψ) ↔ satPure mem ρ φ ∨ satPure mem ρ ψ := by
  simp only [disj, satPure, satPure_neg]; tauto

lemma satPure_conj {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {φ ψ : Formula} :
    satPure mem ρ (conj φ ψ) ↔ satPure mem ρ φ ∧ satPure mem ρ ψ := by
  simp only [conj, satPure, satPure_neg]; tauto

lemma satPure_iff {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {φ ψ : Formula} :
    satPure mem ρ (iff φ ψ) ↔ (satPure mem ρ φ ↔ satPure mem ρ ψ) := by
  simp only [iff, satPure_conj, satPure]; tauto

lemma satPure_ex {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {α : Formula} :
    satPure mem ρ (ex α) ↔ ∃ w : M, satPure mem (consVal w ρ) α := by
  simp only [ex, satPure, satPure_neg]; push Not; rfl

lemma satPure_notMem {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {i j : ℕ} :
    satPure mem ρ (notMem (Term.var i) (Term.var j)) ↔ ¬ mem (ρ i) (ρ j) := Iff.rfl

lemma satPure_eqTerm_var {M : Type} {mem : M → M → Prop} {ρ : ℕ → M} {i j : ℕ} :
    satPure mem ρ (eqTerm (Term.var i) (Term.var j)) ↔ ∀ u : M, mem (ρ i) u → mem (ρ j) u := by
  simp only [eqTerm, shiftTerm, Nat.not_lt_zero, ite_false, satPure, consVal]

structure ASTModel (M : Type) (mem : M → M → Prop) : Prop where
  hasEmpty : ∃ e : M, ∀ x : M, ¬ mem x e
  hasAdj : ∀ x y : M, ∃ z : M, ∀ w : M, mem w z ↔ mem w x ∨ w = y

lemma ASTModel.eq_iff {M : Type} {mem : M → M → Prop} (hM : ASTModel M mem) (a b : M) :
    (∀ u : M, mem a u → mem b u) ↔ a = b := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := hM.hasEmpty
    obtain ⟨s, hs⟩ := hM.hasAdj e a
    have ha : mem a s := (hs a).mpr (Or.inr rfl)
    rcases (hs b).mp (h s ha) with hb | hba
    · exact False.elim (he b hb)
    · exact hba.symm
  · rintro rfl _ h; exact h

lemma ASTModel.satPure_eqTerm {M : Type} {mem : M → M → Prop} (hM : ASTModel M mem)
    (ρ : ℕ → M) (i j : ℕ) :
    satPure mem ρ (eqTerm (Term.var i) (Term.var j)) ↔ ρ i = ρ j := by
  rw [satPure_eqTerm_var, hM.eq_iff]

theorem ast_complete (φ : Formula) (hpure : IsPureFormula φ)
    (hvalid : ∀ (M : Type) (mem : M → M → Prop), ASTModel M mem →
      ∀ ρ : ℕ → M, satPure mem ρ φ) :
    Provable φ := by
  by_contra hnp
  have hM : ASTModel (HenkinModel φ) (henkinMem φ hnp) := by
    refine ⟨?_, ?_⟩
    · have hemp : emptyAxiom ∈ HenkinSet φ := henkin_provable φ hnp Provable.axEmpty
      have hsub : substEnvFormula Term.var emptyAxiom = emptyAxiom := substEnvFormula_var _
      rw [← hsub, ← truth_lemma_pure φ hnp emptyAxiom
        (by simp [emptyAxiom, ex, neg, notMem, IsPureFormula, IsPureTerm])] at hemp
      unfold emptyAxiom at hemp
      rw [satPure_ex] at hemp
      exact hemp
    · have hadj : adjAxiom ∈ HenkinSet φ := henkin_provable φ hnp Provable.axAdj
      have hsub : substEnvFormula Term.var adjAxiom = adjAxiom := substEnvFormula_var _
      rw [← hsub, ← truth_lemma_pure φ hnp adjAxiom
        (by simp [adjAxiom, ex, iff, conj, disj, neg, eqTerm, shiftTerm,
          IsPureFormula, IsPureTerm])] at hadj
      simp only [adjAxiom, satPure, satPure_ex, satPure_iff, satPure_disj, satPure_eqTerm_var,
        consVal] at hadj
      intro x y
      obtain ⟨z, hz⟩ := hadj x y
      refine ⟨z, fun w => ?_⟩
      rw [hz w]
      have heq_iff : (∀ u : HenkinModel φ, henkinMem φ hnp w u → henkinMem φ hnp y u) ↔ w = y := by
        refine Quot.inductionOn w fun sw => Quot.inductionOn y fun sy => ?_
        constructor
        · intro hall
          have hmem : eqTerm sw sy ∈ HenkinSet φ := by
            have hsat : satPure (henkinMem φ hnp)
                (fun k => Quot.mk (henkinEq φ) (consSubst sw (consSubst sy Term.var) k))
                (eqTerm (Term.var 0) (Term.var 1)) := by
              rw [satPure_eqTerm_var]; exact hall
            rw [truth_lemma_pure φ hnp (eqTerm (Term.var 0) (Term.var 1))
                (by simp [eqTerm, shiftTerm, IsPureFormula, IsPureTerm])] at hsat
            simpa only [substEnv_eqTerm, substEnvTerm, consSubst] using hsat
          exact Quot.sound hmem
        · intro heq u hwu; rw [← heq]; exact hwu
      rw [heq_iff]
  have hsat := hvalid (HenkinModel φ) (henkinMem φ hnp) hM
    (fun k => Quot.mk (henkinEq φ) (Term.var k))
  rw [truth_lemma_pure φ hnp φ hpure Term.var, substEnvFormula_var] at hsat
  exact henkin_finite_consistent φ hnp [φ, neg φ]
    (by intro ψ hψ; simp at hψ; rcases hψ with rfl | rfl
        · exact hsat
        · exact ⟨0, by simp [henkinSeq]⟩)
    (d_mp (φ := φ) (d_tail _ (d_head _ _)) (d_head _ _))

-- Diagonal Lemma Bridge for ARBITRARY ψ : Formula (even with setAbs terms!)
theorem diag_bridge (A B R ψ : Formula)
    (hA : formulaBound A ≤ 1) (hB : formulaBound B ≤ 1)
    (hR : formulaBound R ≤ 2) (hψ : formulaBound ψ ≤ 1)
    (hExA : Provable (ex A))
    (hRep : Provable (Formula.all (Formula.all (Formula.imp (shiftFormula 0 1 A) (iff R B))))) :
    Provable (iff (ex (conj A (ex (conj R ψ)))) (ex (conj B ψ))) := by
  have hsub_ex : ∀ (t : Term),
      subst0 t (ex (conj R ψ)) = ex (conj (substAtFormula 1 t R) ψ) := by
    intro t
    rw [subst0_eq_substEnv]
    simp only [ex, conj, neg, substEnvFormula]
    congr 3; congr 1; congr 1
    · rw [substAtFormula_eq_substEnv]
      apply congrArg (fun f => substEnvFormula f R); funext k; cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' => simp [liftSubst, consSubst, substAtEnv, shiftTerm]
    · rw [substEnvFormula_congr ψ 1 (liftSubst (consSubst t Term.var)) Term.var hψ
        (fun k hk => by cases k <;> [rfl; omega]), substEnvFormula_var]
  have hsub_R : ∀ (t u : Term),
      subst0 u (substAtFormula 1 t R) = substEnvFormula (consSubst u (consSubst t Term.var)) R := by
    intro t u
    rw [subst0_eq_substEnv, substAtFormula_eq_substEnv, substEnvFormula_comp]
    apply congrArg (fun f => substEnvFormula f R); funext k; cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero =>
        change substEnvTerm (consSubst u Term.var) (shiftTerm 0 1 t) = t
        exact subst0_shift01_term u t
      | succ k'' => rfl
  have hRepInst : ∀ (t u : Term),
      Provable (Formula.imp (subst0 t A)
        (iff (substEnvFormula (consSubst u (consSubst t Term.var)) R) (subst0 u B))) := by
    intro t u
    have h1 := Provable.mp (Provable.allElim _ t) hRep
    have h2 := Provable.mp (Provable.allElim _ u) h1
    have hcomp : ∀ φ : Formula,
        subst0 u (substAtFormula 1 t φ) =
          substEnvFormula (consSubst u (consSubst t Term.var)) φ := by
      intro φ
      rw [subst0_eq_substEnv, substAtFormula_eq_substEnv, substEnvFormula_comp]
      apply congrArg (fun f => substEnvFormula f φ); funext k; cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero =>
          change substEnvTerm (consSubst u Term.var) (shiftTerm 0 1 t) = t
          exact subst0_shift01_term u t
        | succ k'' => rfl
    have hA' : substEnvFormula (consSubst u (consSubst t Term.var)) (shiftFormula 0 1 A) =
        subst0 t A := by
      rw [shiftFormula_eq_substEnv, substEnvFormula_subst_ren, subst0_eq_substEnv]
      rfl
    have hB' : substEnvFormula (consSubst u (consSubst t Term.var)) B = subst0 u B := by
      rw [subst0_eq_substEnv]
      apply substEnvFormula_congr B 1 _ _ hB
      intro k hk; cases k <;> [rfl; omega]
    have h2' : subst0 u (substAtFormula 1 t (Formula.imp (shiftFormula 0 1 A) (iff R B))) =
        Formula.imp (subst0 t A)
          (iff (substEnvFormula (consSubst u (consSubst t Term.var)) R) (subst0 u B)) := by
      rw [hcomp]
      simp only [iff, conj, neg, substEnvFormula, hA', hB']
    exact h2' ▸ h2
  have hb_exR : formulaBound (ex (conj R ψ)) ≤ 1 := by
    simp only [ex, conj, neg, formulaBound]; omega
  have hb_G : formulaBound (ex (conj A (ex (conj R ψ)))) = 0 := by
    simp only [ex, conj, neg, formulaBound]; omega
  have hb_RHS : formulaBound (ex (conj B ψ)) = 0 := by
    simp only [ex, conj, neg, formulaBound]; omega
  show Derives [] (iff (ex (conj A (ex (conj R ψ)))) (ex (conj B ψ)))
  apply d_iffIntro
  · apply d_exElim 0
      (by intro χ hχ; simp at hχ; subst hχ; omega)
      (by simp only [ex, conj, neg, formulaBound]; omega)
      (by omega)
      (d_head _ _)
    have hAx : Derives [subst0 (Term.var 0) (conj A (ex (conj R ψ))),
        ex (conj A (ex (conj R ψ)))] (subst0 (Term.var 0) A) :=
      d_conjLeft (d_head _ _)
    have hexRy : Derives [subst0 (Term.var 0) (conj A (ex (conj R ψ))),
        ex (conj A (ex (conj R ψ)))] (ex (conj (substAtFormula 1 (Term.var 0) R) ψ)) := by
      have h : Derives [subst0 (Term.var 0) (conj A (ex (conj R ψ))),
          ex (conj A (ex (conj R ψ)))] (subst0 (Term.var 0) (ex (conj R ψ))) :=
        d_conjRight (d_head _ _)
      rwa [hsub_ex] at h
    have hb_sub0 : formulaBound (subst0 (Term.var 0) (conj A (ex (conj R ψ)))) ≤ 1 := by
      rw [subst0_eq_substEnv]
      apply formulaBound_substEnvFormula 1 1 _ _ (by simp only [ex, conj, neg, formulaBound]; omega)
      intro k hk; cases k <;> [simp [consSubst, termBound]; omega]
    have hb_subR : formulaBound (substAtFormula 1 (Term.var 0) R) ≤ 2 := by
      rw [substAtFormula_eq_substEnv]
      apply formulaBound_substEnvFormula 2 2 _ _ hR
      intro k hk; cases k with
      | zero => simp [substAtEnv, termBound]
      | succ k' =>
        cases k' with
        | zero => simp [substAtEnv, shiftTerm, termBound]
        | succ _ => omega
    apply d_exElim 1
      (by intro χ hχ; simp at hχ; rcases hχ with rfl | rfl <;> omega)
      (by simp only [conj, neg, formulaBound]; omega)
      (by omega) hexRy
    let L1 : List Formula :=
      [subst0 (Term.var 1) (conj (substAtFormula 1 (Term.var 0) R) ψ),
       subst0 (Term.var 0) (conj A (ex (conj R ψ))), ex (conj A (ex (conj R ψ)))]
    have hR01 : Derives L1
        (substEnvFormula (consSubst (Term.var 1) (consSubst (Term.var 0) Term.var)) R) := by
      have h : Derives L1 (subst0 (Term.var 1) (substAtFormula 1 (Term.var 0) R)) :=
        d_conjLeft (d_head _ _)
      rwa [hsub_R] at h
    have hψ1 : Derives L1 (subst0 (Term.var 1) ψ) := d_conjRight (d_head _ _)
    have hB1 : Derives L1 (subst0 (Term.var 1) B) :=
      d_iffMp (d_mp (d_prov (hRepInst (Term.var 0) (Term.var 1))) (d_tail _ hAx)) hR01
    exact d_exIntro (Term.var 1) (d_conjIntro hB1 hψ1)
  · apply d_exElim 0
      (by intro χ hχ; simp at hχ; subst hχ; omega)
      (by simp only [conj, neg, formulaBound]; omega)
      (by omega)
      (d_head _ _)
    have hB0 : Derives [subst0 (Term.var 0) (conj B ψ), ex (conj B ψ)]
        (subst0 (Term.var 0) B) := d_conjLeft (d_head _ _)
    have hψ0 : Derives [subst0 (Term.var 0) (conj B ψ), ex (conj B ψ)]
        (subst0 (Term.var 0) ψ) := d_conjRight (d_head _ _)
    have hb_subB : formulaBound (subst0 (Term.var 0) (conj B ψ)) ≤ 1 := by
      rw [subst0_eq_substEnv]
      apply formulaBound_substEnvFormula 1 1 _ _ (by simp only [conj, neg, formulaBound]; omega)
      intro k hk; cases k <;> [simp [consSubst, termBound]; omega]
    apply d_exElim 1
      (by intro χ hχ; simp at hχ; rcases hχ with rfl | rfl <;> omega)
      (by omega)
      (by omega)
      (d_prov hExA)
    let L2 : List Formula :=
      [subst0 (Term.var 1) A, subst0 (Term.var 0) (conj B ψ), ex (conj B ψ)]
    have hA1 : Derives L2 (subst0 (Term.var 1) A) := d_head _ _
    have hR10 : Derives L2
        (substEnvFormula (consSubst (Term.var 0) (consSubst (Term.var 1) Term.var)) R) :=
      d_iffMpr (d_mp (d_prov (hRepInst (Term.var 1) (Term.var 0))) hA1) (d_tail _ hB0)
    have hR10' : Derives L2 (subst0 (Term.var 0) (substAtFormula 1 (Term.var 1) R)) := by
      rwa [hsub_R]
    have hexRy : Derives L2 (subst0 (Term.var 1) (ex (conj R ψ))) := by
      rw [hsub_ex]
      exact d_exIntro (Term.var 0) (d_conjIntro hR10' (d_tail _ hψ0))
    exact d_exIntro (Term.var 1) (d_conjIntro hA1 hexRy)

end MO233424AST


-- ============================================================================
-- PART 3: STRONG REPRESENTABILITY OF ALL `Nat.Primrec` FUNCTIONS IN `AST`
-- ============================================================================

namespace MO233424Primrec

open OMA.S_mo_233424 MO233424AST

-- Pure formula builders parameterized by de Bruijn variable indices
def eqV (i j : ℕ) : Formula := eqTerm (Term.var i) (Term.var j)
def memV (i j : ℕ) : Formula := Formula.mem (Term.var i) (Term.var j)
def zeroV (i : ℕ) : Formula := Formula.all (notMem (Term.var 0) (Term.var (i + 1)))
def succV (i j : ℕ) : Formula := Formula.all (iff (memV 0 (j + 1)) (eqV 0 (i + 1)))

def pairV (p a b : ℕ) : Formula :=
  ex (ex
    (conj (succV (a + 2) 1)
      (conj
        (Formula.all (iff (memV 0 1) (disj (eqV 0 (a + 3)) (eqV 0 (b + 3)))))
        (Formula.all (iff (memV 0 (p + 3)) (disj (eqV 0 2) (eqV 0 1)))))))

def memPairV (S a b : ℕ) : Formula :=
  ex (conj (pairV 0 (a + 1) (b + 1)) (memV 0 (S + 1)))

def eqZV (a b : ℕ) : Formula :=
  ex
    (conj (memPairV 0 (a + 1) (b + 1))
      (Formula.all (Formula.all
        (Formula.imp (memPairV 2 1 0)
          (disj (conj (zeroV 1) (zeroV 0))
            (ex (ex
              (conj (memPairV 4 1 0)
                (conj (succV 1 3) (succV 0 2))))))))))

def ltZV (a b : ℕ) : Formula :=
  ex
    (conj (memPairV 0 (a + 1) (b + 1))
      (Formula.all (Formula.all
        (Formula.imp (memPairV 2 1 0)
          (disj (ex (conj (eqZV 0 2) (succV 0 1)))
            (ex (conj (memPairV 3 2 0) (succV 0 1))))))))

def leZV (a b : ℕ) : Formula := disj (ltZV a b) (eqZV a b)

def cutV (p : ℕ) : Formula :=
  conj
    (Formula.all (Formula.imp (zeroV 0) (leZV 0 (p + 1))))
    (Formula.all (Formula.all
      (Formula.imp (leZV 1 (p + 2))
        (Formula.imp (succV 1 0)
          (disj (eqZV 1 (p + 2)) (leZV 0 (p + 2)))))))

def addV (a b c : ℕ) : Formula :=
  ex
    (conj (memPairV 0 (b + 1) (c + 1))
      (Formula.all (Formula.all
        (Formula.imp (memPairV 2 1 0)
          (disj (conj (zeroV 1) (eqZV (a + 3) 0))
            (ex (ex
              (conj (memPairV 4 1 0)
                (conj (succV 1 3) (succV 0 2))))))))))

def mulV (a b c : ℕ) : Formula :=
  ex
    (conj (memPairV 0 (b + 1) (c + 1))
      (Formula.all (Formula.all
        (Formula.imp (memPairV 2 1 0)
          (disj (conj (zeroV 1) (zeroV 0))
            (ex (ex
              (conj (memPairV 4 1 0)
                (conj (succV 1 3) (addV (a + 5) 0 2))))))))))

def pairNatV (a b c : ℕ) : Formula :=
  disj
    (conj (ltZV a b)
      (ex (conj (mulV (b + 1) (b + 1) 0) (addV 0 (a + 1) (c + 1)))))
    (conj (leZV b a)
      (ex (ex
        (conj (mulV (a + 2) (a + 2) 1)
          (conj (addV 1 (a + 2) 0) (addV 0 (b + 2) (c + 2)))))))

-- Purity and bound lemmas for all builders
private lemma pure_neg {φ} (h : IsPureFormula φ) : IsPureFormula (neg φ) := ⟨h, trivial⟩
private lemma pure_disj {φ ψ} (h1 : IsPureFormula φ) (h2 : IsPureFormula ψ) :
    IsPureFormula (disj φ ψ) := ⟨pure_neg h1, h2⟩
private lemma pure_conj {φ ψ} (h1 : IsPureFormula φ) (h2 : IsPureFormula ψ) :
    IsPureFormula (conj φ ψ) := pure_neg ⟨h1, pure_neg h2⟩
private lemma pure_iff {φ ψ} (h1 : IsPureFormula φ) (h2 : IsPureFormula ψ) :
    IsPureFormula (iff φ ψ) := pure_conj ⟨h1, h2⟩ ⟨h2, h1⟩
private lemma pure_ex {α} (h : IsPureFormula α) : IsPureFormula (ex α) :=
  pure_neg (pure_neg h)

private lemma pure_eqV (i j) : IsPureFormula (eqV i j) := by
  simp [eqV, eqTerm, shiftTerm, IsPureFormula, IsPureTerm]
private lemma pure_memV (i j) : IsPureFormula (memV i j) := ⟨trivial, trivial⟩
private lemma pure_zeroV (i) : IsPureFormula (zeroV i) := pure_neg (pure_memV 0 (i + 1))
private lemma pure_succV (i j) : IsPureFormula (succV i j) :=
  pure_iff (pure_memV 0 (j + 1)) (pure_eqV 0 (i + 1))
private lemma pure_pairV (p a b) : IsPureFormula (pairV p a b) :=
  pure_ex (pure_ex (pure_conj (pure_succV _ _)
    (pure_conj (pure_iff (pure_memV _ _) (pure_disj (pure_eqV _ _) (pure_eqV _ _)))
      (pure_iff (pure_memV _ _) (pure_disj (pure_eqV _ _) (pure_eqV _ _))))))
private lemma pure_memPairV (S a b) : IsPureFormula (memPairV S a b) :=
  pure_ex (pure_conj (pure_pairV _ _ _) (pure_memV _ _))
private lemma pure_eqZV (a b) : IsPureFormula (eqZV a b) :=
  pure_ex (pure_conj (pure_memPairV _ _ _)
    ⟨pure_memPairV _ _ _, pure_disj (pure_conj (pure_zeroV _) (pure_zeroV _))
      (pure_ex (pure_ex (pure_conj (pure_memPairV _ _ _)
        (pure_conj (pure_succV _ _) (pure_succV _ _)))))⟩)
private lemma pure_ltZV (a b) : IsPureFormula (ltZV a b) :=
  pure_ex (pure_conj (pure_memPairV _ _ _)
    ⟨pure_memPairV _ _ _, pure_disj (pure_ex (pure_conj (pure_eqZV _ _) (pure_succV _ _)))
      (pure_ex (pure_conj (pure_memPairV _ _ _) (pure_succV _ _)))⟩)
private lemma pure_leZV (a b) : IsPureFormula (leZV a b) :=
  pure_disj (pure_ltZV a b) (pure_eqZV a b)
private lemma pure_cutV (p) : IsPureFormula (cutV p) :=
  pure_conj ⟨pure_zeroV _, pure_leZV _ _⟩
    ⟨pure_leZV _ _, ⟨pure_succV _ _, pure_disj (pure_eqZV _ _) (pure_leZV _ _)⟩⟩
private lemma pure_addV (a b c) : IsPureFormula (addV a b c) :=
  pure_ex (pure_conj (pure_memPairV _ _ _)
    ⟨pure_memPairV _ _ _, pure_disj (pure_conj (pure_zeroV _) (pure_eqZV _ _))
      (pure_ex (pure_ex (pure_conj (pure_memPairV _ _ _)
        (pure_conj (pure_succV _ _) (pure_succV _ _)))))⟩)
private lemma pure_mulV (a b c) : IsPureFormula (mulV a b c) :=
  pure_ex (pure_conj (pure_memPairV _ _ _)
    ⟨pure_memPairV _ _ _, pure_disj (pure_conj (pure_zeroV _) (pure_zeroV _))
      (pure_ex (pure_ex (pure_conj (pure_memPairV _ _ _)
        (pure_conj (pure_succV _ _) (pure_addV _ _ _)))))⟩)
private lemma pure_pairNatV (a b c) : IsPureFormula (pairNatV a b c) :=
  pure_disj (pure_conj (pure_ltZV _ _) (pure_ex (pure_conj (pure_mulV _ _ _) (pure_addV _ _ _))))
    (pure_conj (pure_leZV _ _) (pure_ex (pure_ex
      (pure_conj (pure_mulV _ _ _) (pure_conj (pure_addV _ _ _) (pure_addV _ _ _))))))

lemma pure_numeral : ∀ n, IsPureFormula (numeral n)
  | 0 => pure_zeroV 0
  | n + 1 => pure_ex (pure_conj (pure_numeral n) (pure_iff (pure_memV _ _) (pure_eqV _ _)))

lemma bound_numeral : ∀ n, formulaBound (numeral n) ≤ 1
  | 0 => by simp [numeral, notMem, neg, formulaBound, termBound]
  | n + 1 => by
    have ih := bound_numeral n
    simp only [numeral, ex, conj, iff, neg, eqTerm, shiftTerm, formulaBound, termBound,
      Nat.not_lt_zero, ite_false]
    omega

private lemma bound_neg {φ b} (h : formulaBound φ ≤ b) : formulaBound (neg φ) ≤ b :=
  max_le h (Nat.zero_le _)
private lemma bound_imp {φ ψ b} (h1 : formulaBound φ ≤ b) (h2 : formulaBound ψ ≤ b) :
    formulaBound (Formula.imp φ ψ) ≤ b := max_le h1 h2
private lemma bound_disj {φ ψ b} (h1 : formulaBound φ ≤ b) (h2 : formulaBound ψ ≤ b) :
    formulaBound (disj φ ψ) ≤ b := bound_imp (bound_neg h1) h2
private lemma bound_conj {φ ψ b} (h1 : formulaBound φ ≤ b) (h2 : formulaBound ψ ≤ b) :
    formulaBound (conj φ ψ) ≤ b := bound_neg (bound_imp h1 (bound_neg h2))
private lemma bound_iff {φ ψ b} (h1 : formulaBound φ ≤ b) (h2 : formulaBound ψ ≤ b) :
    formulaBound (iff φ ψ) ≤ b := bound_conj (bound_imp h1 h2) (bound_imp h2 h1)
private lemma bound_all {α b} (h : formulaBound α ≤ b + 1) : formulaBound (Formula.all α) ≤ b :=
  Nat.sub_le_of_le_add h
private lemma bound_ex {α b} (h : formulaBound α ≤ b + 1) : formulaBound (ex α) ≤ b :=
  bound_neg (bound_all (bound_neg h))

private lemma bound_eqV (i j) : formulaBound (eqV i j) ≤ max (i + 1) (j + 1) := by
  simp only [eqV, eqTerm, shiftTerm, Nat.not_lt_zero, ite_false, formulaBound, termBound]; omega
private lemma bound_memV (i j) : formulaBound (memV i j) ≤ max (i + 1) (j + 1) := le_rfl
private lemma bound_zeroV (i) : formulaBound (zeroV i) ≤ i + 1 :=
  bound_all (bound_neg ((bound_memV 0 (i + 1)).trans (by omega)))
private lemma bound_succV (i j) : formulaBound (succV i j) ≤ max (i + 1) (j + 1) :=
  bound_all (bound_iff
    ((bound_memV 0 (j + 1)).trans (by omega))
    ((bound_eqV 0 (i + 1)).trans (by omega)))
private lemma bound_pairV (p a b) :
    formulaBound (pairV p a b) ≤ max (p + 1) (max (a + 1) (b + 1)) :=
  bound_ex (bound_ex (bound_conj
    ((bound_succV (a + 2) 1).trans (by omega))
    (bound_conj
      (bound_all (bound_iff
        ((bound_memV 0 1).trans (by omega))
        (bound_disj ((bound_eqV 0 (a + 3)).trans (by omega))
          ((bound_eqV 0 (b + 3)).trans (by omega)))))
      (bound_all (bound_iff
        ((bound_memV 0 (p + 3)).trans (by omega))
        (bound_disj ((bound_eqV 0 2).trans (by omega))
          ((bound_eqV 0 1).trans (by omega))))))))
private lemma bound_memPairV (S a b) :
    formulaBound (memPairV S a b) ≤ max (S + 1) (max (a + 1) (b + 1)) :=
  bound_ex (bound_conj
    ((bound_pairV 0 (a + 1) (b + 1)).trans (by omega))
    ((bound_memV 0 (S + 1)).trans (by omega)))
private lemma bound_eqZV (a b) : formulaBound (eqZV a b) ≤ max (a + 1) (b + 1) :=
  bound_ex (bound_conj
    ((bound_memPairV 0 (a + 1) (b + 1)).trans (by omega))
    (bound_all (bound_all (bound_imp
      ((bound_memPairV 2 1 0).trans (by omega))
      (bound_disj
        (bound_conj ((bound_zeroV 1).trans (by omega)) ((bound_zeroV 0).trans (by omega)))
        (bound_ex (bound_ex (bound_conj
          ((bound_memPairV 4 1 0).trans (by omega))
          (bound_conj ((bound_succV 1 3).trans (by omega))
            ((bound_succV 0 2).trans (by omega)))))))))))
private lemma bound_ltZV (a b) : formulaBound (ltZV a b) ≤ max (a + 1) (b + 1) :=
  bound_ex (bound_conj
    ((bound_memPairV 0 (a + 1) (b + 1)).trans (by omega))
    (bound_all (bound_all (bound_imp
      ((bound_memPairV 2 1 0).trans (by omega))
      (bound_disj
        (bound_ex (bound_conj ((bound_eqZV 0 2).trans (by omega))
          ((bound_succV 0 1).trans (by omega))))
        (bound_ex (bound_conj ((bound_memPairV 3 2 0).trans (by omega))
          ((bound_succV 0 1).trans (by omega)))))))))
private lemma bound_leZV (a b) : formulaBound (leZV a b) ≤ max (a + 1) (b + 1) :=
  bound_disj (bound_ltZV a b) (bound_eqZV a b)
private lemma bound_cutV (p) : formulaBound (cutV p) ≤ p + 1 :=
  bound_conj
    (bound_all (bound_imp ((bound_zeroV 0).trans (by omega))
      ((bound_leZV 0 (p + 1)).trans (by omega))))
    (bound_all (bound_all (bound_imp
      ((bound_leZV 1 (p + 2)).trans (by omega))
      (bound_imp ((bound_succV 1 0).trans (by omega))
        (bound_disj ((bound_eqZV 1 (p + 2)).trans (by omega))
          ((bound_leZV 0 (p + 2)).trans (by omega)))))))
private lemma bound_addV (a b c) :
    formulaBound (addV a b c) ≤ max (a + 1) (max (b + 1) (c + 1)) :=
  bound_ex (bound_conj
    ((bound_memPairV 0 (b + 1) (c + 1)).trans (by omega))
    (bound_all (bound_all (bound_imp
      ((bound_memPairV 2 1 0).trans (by omega))
      (bound_disj
        (bound_conj ((bound_zeroV 1).trans (by omega)) ((bound_eqZV (a + 3) 0).trans (by omega)))
        (bound_ex (bound_ex (bound_conj
          ((bound_memPairV 4 1 0).trans (by omega))
          (bound_conj ((bound_succV 1 3).trans (by omega))
            ((bound_succV 0 2).trans (by omega)))))))))))
private lemma bound_mulV (a b c) :
    formulaBound (mulV a b c) ≤ max (a + 1) (max (b + 1) (c + 1)) :=
  bound_ex (bound_conj
    ((bound_memPairV 0 (b + 1) (c + 1)).trans (by omega))
    (bound_all (bound_all (bound_imp
      ((bound_memPairV 2 1 0).trans (by omega))
      (bound_disj
        (bound_conj ((bound_zeroV 1).trans (by omega)) ((bound_zeroV 0).trans (by omega)))
        (bound_ex (bound_ex (bound_conj
          ((bound_memPairV 4 1 0).trans (by omega))
          (bound_conj ((bound_succV 1 3).trans (by omega))
            ((bound_addV (a + 5) 0 2).trans (by omega)))))))))))
private lemma bound_pairNatV (a b c) :
    formulaBound (pairNatV a b c) ≤ max (a + 1) (max (b + 1) (c + 1)) :=
  bound_disj
    (bound_conj ((bound_ltZV a b).trans (by omega))
      (bound_ex (bound_conj ((bound_mulV (b + 1) (b + 1) 0).trans (by omega))
        ((bound_addV 0 (a + 1) (c + 1)).trans (by omega)))))
    (bound_conj ((bound_leZV b a).trans (by omega))
      (bound_ex (bound_ex (bound_conj ((bound_mulV (a + 2) (a + 2) 1).trans (by omega))
        (bound_conj ((bound_addV 1 (a + 2) 0).trans (by omega))
          ((bound_addV 0 (b + 2) (c + 2)).trans (by omega)))))))

-- Semantic predicates on any ASTModel (M, mem)
section Semantics
variable {M : Type} {mem : M → M → Prop}

def IsZero (mem : M → M → Prop) (x : M) : Prop := ∀ w, ¬ mem w x
def IsSucc (mem : M → M → Prop) (x y : M) : Prop := ∀ w, mem w y ↔ w = x

def IsPair (mem : M → M → Prop) (p a b : M) : Prop :=
  ∃ u v : M, IsSucc mem a u ∧ (∀ w, mem w v ↔ w = a ∨ w = b) ∧
    (∀ w, mem w p ↔ w = u ∨ w = v)

def MemPair (mem : M → M → Prop) (S a b : M) : Prop :=
  ∃ p : M, IsPair mem p a b ∧ mem p S

def IsNum (mem : M → M → Prop) : ℕ → M → Prop
  | 0, x => IsZero mem x
  | n + 1, x => ∃ y : M, IsNum mem n y ∧ IsSucc mem y x

def EqZ (mem : M → M → Prop) (a b : M) : Prop :=
  ∃ S : M, MemPair mem S a b ∧
    ∀ u v : M, MemPair mem S u v →
      (IsZero mem u ∧ IsZero mem v) ∨
      ∃ u' v' : M, MemPair mem S u' v' ∧ IsSucc mem u' u ∧ IsSucc mem v' v

def LtZ (mem : M → M → Prop) (a b : M) : Prop :=
  ∃ S : M, MemPair mem S a b ∧
    ∀ u v : M, MemPair mem S u v →
      (∃ u' : M, EqZ mem u' u ∧ IsSucc mem u' v) ∨
      ∃ v' : M, MemPair mem S u v' ∧ IsSucc mem v' v

def LeZ (mem : M → M → Prop) (a b : M) : Prop := LtZ mem a b ∨ EqZ mem a b

def Cut (mem : M → M → Prop) (p : M) : Prop :=
  (∀ z : M, IsZero mem z → LeZ mem z p) ∧
  (∀ u v : M, LeZ mem u p → IsSucc mem u v → EqZ mem u p ∨ LeZ mem v p)

def AddRel (mem : M → M → Prop) (a b c : M) : Prop :=
  ∃ S : M, MemPair mem S b c ∧
    ∀ u v : M, MemPair mem S u v →
      (IsZero mem u ∧ EqZ mem a v) ∨
      ∃ u' v' : M, MemPair mem S u' v' ∧ IsSucc mem u' u ∧ IsSucc mem v' v

def MulRel (mem : M → M → Prop) (a b c : M) : Prop :=
  ∃ S : M, MemPair mem S b c ∧
    ∀ u v : M, MemPair mem S u v →
      (IsZero mem u ∧ IsZero mem v) ∨
      ∃ u' v' : M, MemPair mem S u' v' ∧ IsSucc mem u' u ∧ AddRel mem a v' v

def PairNatRel (mem : M → M → Prop) (a b c : M) : Prop :=
  (LtZ mem a b ∧ ∃ s : M, MulRel mem b b s ∧ AddRel mem s a c) ∨
  (LeZ mem b a ∧ ∃ s t : M, MulRel mem a a s ∧ AddRel mem s a t ∧ AddRel mem t b c)

-- Exact correspondence between satPure and semantic predicates in any ASTModel
lemma sat_eqV (hM : ASTModel M mem) (ρ : ℕ → M) (i j : ℕ) :
    satPure mem ρ (eqV i j) ↔ ρ i = ρ j := hM.satPure_eqTerm ρ i j

lemma sat_zeroV (ρ : ℕ → M) (i : ℕ) :
    satPure mem ρ (zeroV i) ↔ IsZero mem (ρ i) := Iff.rfl

lemma sat_succV (hM : ASTModel M mem) (ρ : ℕ → M) (i j : ℕ) :
    satPure mem ρ (succV i j) ↔ IsSucc mem (ρ i) (ρ j) := by
  simp only [succV, satPure, satPure_iff, memV, sat_eqV hM, consVal, IsSucc]

lemma sat_pairV (hM : ASTModel M mem) (ρ : ℕ → M) (p a b : ℕ) :
    satPure mem ρ (pairV p a b) ↔ IsPair mem (ρ p) (ρ a) (ρ b) := by
  simp only [pairV, satPure_ex, satPure_conj, sat_succV hM, satPure, satPure_iff,
    satPure_disj, memV, sat_eqV hM, consVal, IsPair]

lemma sat_memPairV (hM : ASTModel M mem) (ρ : ℕ → M) (S a b : ℕ) :
    satPure mem ρ (memPairV S a b) ↔ MemPair mem (ρ S) (ρ a) (ρ b) := by
  simp only [memPairV, satPure_ex, satPure_conj, sat_pairV hM, memV, satPure, consVal, MemPair]

lemma sat_numeral (hM : ASTModel M mem) : ∀ (n : ℕ) (ρ : ℕ → M),
    satPure mem ρ (numeral n) ↔ IsNum mem n (ρ 0)
  | 0, _ => Iff.rfl
  | n + 1, ρ => by
    simp only [numeral, satPure_ex, satPure_conj, sat_numeral hM n, satPure, satPure_iff,
      hM.satPure_eqTerm, consVal, IsNum, IsSucc]

lemma sat_eqZV (hM : ASTModel M mem) (ρ : ℕ → M) (a b : ℕ) :
    satPure mem ρ (eqZV a b) ↔ EqZ mem (ρ a) (ρ b) := by
  simp only [eqZV, satPure_ex, satPure_conj, satPure, satPure_disj, sat_memPairV hM,
    sat_zeroV, sat_succV hM, consVal, EqZ]

lemma sat_ltZV (hM : ASTModel M mem) (ρ : ℕ → M) (a b : ℕ) :
    satPure mem ρ (ltZV a b) ↔ LtZ mem (ρ a) (ρ b) := by
  simp only [ltZV, satPure_ex, satPure_conj, satPure, satPure_disj, sat_memPairV hM,
    sat_eqZV hM, sat_succV hM, consVal, LtZ]

lemma sat_leZV (hM : ASTModel M mem) (ρ : ℕ → M) (a b : ℕ) :
    satPure mem ρ (leZV a b) ↔ LeZ mem (ρ a) (ρ b) := by
  simp only [leZV, satPure_disj, sat_ltZV hM, sat_eqZV hM, LeZ]

lemma sat_cutV (hM : ASTModel M mem) (ρ : ℕ → M) (p : ℕ) :
    satPure mem ρ (cutV p) ↔ Cut mem (ρ p) := by
  simp only [cutV, satPure_conj, satPure, satPure_disj, sat_zeroV, sat_leZV hM,
    sat_succV hM, sat_eqZV hM, consVal, Cut]

lemma sat_addV (hM : ASTModel M mem) (ρ : ℕ → M) (a b c : ℕ) :
    satPure mem ρ (addV a b c) ↔ AddRel mem (ρ a) (ρ b) (ρ c) := by
  simp only [addV, satPure_ex, satPure_conj, satPure, satPure_disj, sat_memPairV hM,
    sat_zeroV, sat_eqZV hM, sat_succV hM, consVal, AddRel]

lemma sat_mulV (hM : ASTModel M mem) (ρ : ℕ → M) (a b c : ℕ) :
    satPure mem ρ (mulV a b c) ↔ MulRel mem (ρ a) (ρ b) (ρ c) := by
  simp only [mulV, satPure_ex, satPure_conj, satPure, satPure_disj, sat_memPairV hM,
    sat_zeroV, sat_succV hM, sat_addV hM, consVal, MulRel]

lemma sat_pairNatV (hM : ASTModel M mem) (ρ : ℕ → M) (a b c : ℕ) :
    satPure mem ρ (pairNatV a b c) ↔ PairNatRel mem (ρ a) (ρ b) (ρ c) := by
  simp only [pairNatV, satPure_disj, satPure_conj, satPure_ex, sat_ltZV hM, sat_leZV hM,
    sat_mulV hM, sat_addV hM, consVal, PairNatRel]

-- Pure AST semantic proofs (ZERO Hilbert combinators!)
lemma exists_succ (hM : ASTModel M mem) (x : M) : ∃ y : M, IsSucc mem x y := by
  obtain ⟨e, he⟩ := hM.hasEmpty
  obtain ⟨y, hy⟩ := hM.hasAdj e x
  exact ⟨y, fun w => by simp [hy, he w]⟩

lemma exists_pair (hM : ASTModel M mem) (a b : M) : ∃ p : M, IsPair mem p a b := by
  obtain ⟨e, he⟩ := hM.hasEmpty
  obtain ⟨u, hu⟩ := exists_succ hM a
  obtain ⟨v, hv⟩ := hM.hasAdj u b
  obtain ⟨s, hs⟩ := exists_succ hM u
  obtain ⟨p, hp⟩ := hM.hasAdj s v
  exact ⟨p, u, v, hu, fun w => by rw [hv, hu], fun w => by rw [hp, hs]⟩

lemma pair_inj {p a b c d : M} (h1 : IsPair mem p a b) (h2 : IsPair mem p c d) :
    a = c ∧ b = d := by
  rcases h1 with ⟨u, v, hu, hv, hp⟩
  rcases h2 with ⟨u', v', hu', hv', hp'⟩
  have ha_u : mem a u := (hu a).mpr rfl
  have hc_u' : mem c u' := (hu' c).mpr rfl
  have hu_p : mem u p := (hp u).mpr (Or.inl rfl)
  have hv_p : mem v p := (hp v).mpr (Or.inr rfl)
  have hv'_p : mem v' p := (hp' v').mpr (Or.inr rfl)
  rcases (hp' u).mp hu_p with rfl | rfl
  · have hac : a = c := (hu' a).mp ha_u
    subst hac
    rcases (hp' v).mp hv_p with rfl | rfl
    · have hba : b = a := (hu b).mp ((hv b).mpr (Or.inr rfl))
      rcases (hp v').mp hv'_p with rfl | rfl
      · exact ⟨rfl, hba.trans ((hu d).mp ((hv' d).mpr (Or.inr rfl))).symm⟩
      · exact ⟨rfl, hba.trans ((hu d).mp ((hv' d).mpr (Or.inr rfl))).symm⟩
    · have hb : b = a ∨ b = d := (hv' b).mp ((hv b).mpr (Or.inr rfl))
      have hd : d = a ∨ d = b := (hv d).mp ((hv' d).mpr (Or.inr rfl))
      rcases hb with rfl | rfl
      · rcases hd with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · have hca : c = a := (hu c).mp ((hv' c).mpr (Or.inl rfl))
    have hda : d = a := (hu d).mp ((hv' d).mpr (Or.inr rfl))
    subst hca; subst hda
    rcases (hp' v).mp hv_p with rfl | rfl
    · exact ⟨rfl, (hu' b).mp ((hv b).mpr (Or.inr rfl))⟩
    · exact ⟨rfl, by rcases (hv' b).mp ((hv b).mpr (Or.inr rfl)) with h | h <;> exact h⟩

lemma exists_memPair_singleton (hM : ASTModel M mem) (a b : M) :
    ∃ S : M, MemPair mem S a b ∧ ∀ u v : M, MemPair mem S u v → u = a ∧ v = b := by
  obtain ⟨p, hp⟩ := exists_pair hM a b
  obtain ⟨S, hS⟩ := exists_succ hM p
  refine ⟨S, ⟨p, hp, (hS p).mpr rfl⟩, fun u v ⟨q, hq, hqS⟩ => ?_⟩
  have hqp : q = p := (hS q).mp hqS
  subst hqp
  exact pair_inj hq hp

lemma exists_memPair_adj (hM : ASTModel M mem) (S a b : M) :
    ∃ S' : M, MemPair mem S' a b ∧
      (∀ u v, MemPair mem S u v → MemPair mem S' u v) ∧
      (∀ u v, MemPair mem S' u v → MemPair mem S u v ∨ (u = a ∧ v = b)) := by
  obtain ⟨p, hp⟩ := exists_pair hM a b
  obtain ⟨S', hS'⟩ := hM.hasAdj S p
  refine ⟨S', ⟨p, hp, (hS' p).mpr (Or.inr rfl)⟩,
    fun u v ⟨q, hq, hqS⟩ => ⟨q, hq, (hS' q).mpr (Or.inl hqS)⟩,
    fun u v ⟨q, hq, hqS'⟩ => ?_⟩
  rcases (hS' q).mp hqS' with hqS | rfl
  · exact Or.inl ⟨q, hq, hqS⟩
  · exact Or.inr (pair_inj hq hp)

lemma exists_isNum (hM : ASTModel M mem) : ∀ n : ℕ, ∃ x : M, IsNum mem n x
  | 0 => hM.hasEmpty
  | n + 1 => by
    obtain ⟨y, hy⟩ := exists_isNum hM n
    obtain ⟨x, hx⟩ := exists_succ hM y
    exact ⟨x, y, hy, hx⟩

lemma succ_pred_unique {x y₁ y₂ : M} (h1 : IsSucc mem y₁ x) (h2 : IsSucc mem y₂ x) :
    y₁ = y₂ := (h2 y₁).mp ((h1 y₁).mpr rfl)

lemma zero_not_succ {x y : M} (hz : IsZero mem x) (hs : IsSucc mem y x) : False :=
  hz y ((hs y).mpr rfl)

lemma isNum_inj : ∀ {m n : ℕ} {x : M}, IsNum mem m x → IsNum mem n x → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h0, ⟨_, _, hs⟩ => False.elim (zero_not_succ h0 hs)
  | _ + 1, 0, _, ⟨_, _, hs⟩, h0 => False.elim (zero_not_succ h0 hs)
  | m + 1, n + 1, _, ⟨y₁, hy₁, hs₁⟩, ⟨y₂, hy₂, hs₂⟩ => by
    have := succ_pred_unique hs₁ hs₂; subst this
    exact congrArg Nat.succ (isNum_inj hy₁ hy₂)

lemma isNum_eqZ (hM : ASTModel M mem) :
    ∀ {n : ℕ} {a b : M}, IsNum mem n a → IsNum mem n b → EqZ mem a b
  | 0, a, b, ha, hb => by
    obtain ⟨S, hSab, hS⟩ := exists_memPair_singleton hM a b
    exact ⟨S, hSab, fun u v huv => by rcases hS u v huv with ⟨rfl, rfl⟩; exact Or.inl ⟨ha, hb⟩⟩
  | n + 1, a, b, ⟨a', ha', hsa⟩, ⟨b', hb', hsb⟩ => by
    obtain ⟨S, hS, hcl⟩ := isNum_eqZ hM ha' hb'
    obtain ⟨S', hS'ab, hsub, hmem⟩ := exists_memPair_adj hM S a b
    refine ⟨S', hS'ab, fun u v huv => ?_⟩
    rcases hmem u v huv with h | ⟨rfl, rfl⟩
    · rcases hcl u v h with hz | ⟨u', v', hu', h1, h2⟩
      · exact Or.inl hz
      · exact Or.inr ⟨u', v', hsub u' v' hu', h1, h2⟩
    · exact Or.inr ⟨a', b', hsub a' b' hS, hsa, hsb⟩

lemma isNum_of_eqZ : ∀ {n : ℕ} {a b : M}, IsNum mem n a → EqZ mem a b → IsNum mem n b
  | 0, a, b, ha, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨_, hb⟩ | ⟨_, _, _, hsa, _⟩
    · exact hb
    · exact False.elim (zero_not_succ ha hsa)
  | n + 1, a, b, ⟨a₀, ha₀, hsa₀⟩, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨hza, _⟩ | ⟨u', v', hu', hsu, hsv⟩
    · exact False.elim (zero_not_succ hza hsa₀)
    · have : u' = a₀ := succ_pred_unique hsu hsa₀
      subst this
      exact ⟨v', isNum_of_eqZ ha₀ ⟨S, hu', hcl⟩, hsv⟩

lemma ltZ_of_lt (hM : ASTModel M mem) :
    ∀ {m n : ℕ} {a b : M}, m < n → IsNum mem m a → IsNum mem n b → LtZ mem a b
  | _, 0, _, _, hlt, _, _ => by omega
  | m, n + 1, a, b, hlt, ha, ⟨b', hb', hsb⟩ => by
    by_cases heq : m = n
    · subst heq
      obtain ⟨S, hSab, hS⟩ := exists_memPair_singleton hM a b
      refine ⟨S, hSab, fun u v huv => ?_⟩
      rcases hS u v huv with ⟨rfl, rfl⟩
      exact Or.inl ⟨b', isNum_eqZ hM hb' ha, hsb⟩
    · obtain ⟨S, hS, hcl⟩ := ltZ_of_lt hM (by omega : m < n) ha hb'
      obtain ⟨S', hS'ab, hsub, hmem⟩ := exists_memPair_adj hM S a b
      refine ⟨S', hS'ab, fun u v huv => ?_⟩
      rcases hmem u v huv with h | ⟨rfl, rfl⟩
      · rcases hcl u v h with hs | ⟨v', hv', hsv⟩
        · exact Or.inl hs
        · exact Or.inr ⟨v', hsub u v' hv', hsv⟩
      · exact Or.inr ⟨b', hsub u b' hS, hsb⟩

lemma ltZ_bound : ∀ {n : ℕ} {a b : M}, IsNum mem n b → LtZ mem a b → ∃ m < n, IsNum mem m a
  | 0, a, b, hb, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨_, _, hs⟩ | ⟨_, _, hs⟩
    · exact False.elim (zero_not_succ hb hs)
    · exact False.elim (zero_not_succ hb hs)
  | n + 1, a, b, ⟨b₀, hb₀, hsb₀⟩, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨u', heq, hsu⟩ | ⟨v', hv', hsv⟩
    · have : u' = b₀ := succ_pred_unique hsu hsb₀
      subst this
      exact ⟨n, Nat.lt_succ_self n, isNum_of_eqZ hb₀ heq⟩
    · have : v' = b₀ := succ_pred_unique hsv hsb₀
      subst this
      obtain ⟨m, hm, hma⟩ := ltZ_bound hb₀ ⟨S, hv', hcl⟩
      exact ⟨m, Nat.lt_succ_of_lt hm, hma⟩

lemma leZ_of_le (hM : ASTModel M mem) {m n : ℕ} {a b : M}
    (hle : m ≤ n) (ha : IsNum mem m a) (hb : IsNum mem n b) : LeZ mem a b := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Or.inr (isNum_eqZ hM ha hb)
  · exact Or.inl (ltZ_of_lt hM hlt ha hb)

lemma isNum_of_eqZ_right : ∀ {n : ℕ} {a b : M}, IsNum mem n b → EqZ mem a b → IsNum mem n a
  | 0, a, b, hb, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨ha, _⟩ | ⟨_, _, _, _, hsb⟩
    · exact ha
    · exact False.elim (zero_not_succ hb hsb)
  | n + 1, a, b, ⟨b₀, hb₀, hsb₀⟩, ⟨S, hSab, hcl⟩ => by
    rcases hcl a b hSab with ⟨_, hzb⟩ | ⟨u', v', hu', hsu, hsv⟩
    · exact False.elim (zero_not_succ hzb hsb₀)
    · have : v' = b₀ := succ_pred_unique hsv hsb₀
      subst this
      exact ⟨u', isNum_of_eqZ_right hb₀ ⟨S, hu', hcl⟩, hsu⟩

lemma leZ_bound {n : ℕ} {a b : M} (hb : IsNum mem n b) (hle : LeZ mem a b) :
    ∃ m ≤ n, IsNum mem m a := by
  rcases hle with hlt | heq
  · obtain ⟨m, hm, hma⟩ := ltZ_bound hb hlt
    exact ⟨m, le_of_lt hm, hma⟩
  · exact ⟨n, le_refl n, isNum_of_eqZ_right hb heq⟩

lemma ltZ_step (hM : ASTModel M mem) {a b c : M} (h : LtZ mem a b) (hs : IsSucc mem b c) :
    LtZ mem a c := by
  rcases h with ⟨S, hSab, hcl⟩
  obtain ⟨S', hS'ac, hsub, hmem⟩ := exists_memPair_adj hM S a c
  refine ⟨S', hS'ac, fun u v huv => ?_⟩
  rcases hmem u v huv with h' | ⟨rfl, rfl⟩
  · rcases hcl u v h' with h1 | ⟨v', hv', hsv⟩
    · exact Or.inl h1
    · exact Or.inr ⟨v', hsub u v' hv', hsv⟩
  · exact Or.inr ⟨b, hsub u b hSab, hs⟩

lemma cut_of_isNum (hM : ASTModel M mem) {n : ℕ} {p : M} (hp : IsNum mem n p) :
    Cut mem p := by
  refine ⟨fun z hz => leZ_of_le hM (Nat.zero_le n) hz hp, fun u v hle hsv => ?_⟩
  obtain ⟨m, hm, hmu⟩ := leZ_bound hp hle
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · exact Or.inl (isNum_eqZ hM hmu hp)
  · exact Or.inr (leZ_of_le hM hlt ⟨u, hmu, hsv⟩ hp)

lemma cut_total (hM : ASTModel M mem) :
    ∀ {q : ℕ} {p qx : M}, Cut mem p → IsNum mem q qx → LtZ mem p qx ∨ LeZ mem qx p
  | 0, _, _, hcut, hq => Or.inr (hcut.1 _ hq)
  | q + 1, p, qx, hcut, ⟨q₀, hq₀, hsq⟩ => by
    rcases cut_total hM hcut hq₀ with hlt | hle
    · exact Or.inl (ltZ_step hM hlt hsq)
    · rcases hcut.2 q₀ qx hle hsq with heq | hle'
      · exact Or.inl (ltZ_of_lt hM (Nat.lt_succ_self q) (isNum_of_eqZ hq₀ heq) ⟨q₀, hq₀, hsq⟩)
      · exact Or.inr hle'

lemma addRel_iff (hM : ASTModel M mem) :
    ∀ {m n : ℕ} {a b c : M}, IsNum mem m a → IsNum mem n b →
      (AddRel mem a b c ↔ IsNum mem (m + n) c)
  | m, 0, a, b, c, ha, hb => by
    constructor
    · rintro ⟨S, hSbc, hcl⟩
      rcases hcl b c hSbc with ⟨_, heq⟩ | ⟨_, _, _, hsb, _⟩
      · exact isNum_of_eqZ ha heq
      · exact False.elim (zero_not_succ hb hsb)
    · intro hc
      obtain ⟨S, hSbc, hS⟩ := exists_memPair_singleton hM b c
      refine ⟨S, hSbc, fun u v huv => ?_⟩
      rcases hS u v huv with ⟨rfl, rfl⟩
      exact Or.inl ⟨hb, isNum_eqZ hM ha hc⟩
  | m, n + 1, a, b, c, ha, ⟨b₀, hb₀, hsb₀⟩ => by
    constructor
    · rintro ⟨S, hSbc, hcl⟩
      rcases hcl b c hSbc with ⟨hzb, _⟩ | ⟨u', v', hu', hsu, hsv⟩
      · exact False.elim (zero_not_succ hzb hsb₀)
      · have : u' = b₀ := succ_pred_unique hsu hsb₀
        subst this
        have hv' : IsNum mem (m + n) v' := (addRel_iff hM ha hb₀).mp ⟨S, hu', hcl⟩
        exact ⟨v', hv', hsv⟩
    · rintro ⟨c₀, hc₀, hsc₀⟩
      obtain ⟨S, hS, hcl⟩ := (addRel_iff hM ha hb₀).mpr hc₀
      obtain ⟨S', hS'bc, hsub, hmem⟩ := exists_memPair_adj hM S b c
      refine ⟨S', hS'bc, fun u v huv => ?_⟩
      rcases hmem u v huv with h | ⟨rfl, rfl⟩
      · rcases hcl u v h with h1 | ⟨u', v', hu', h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨u', v', hsub u' v' hu', h1, h2⟩
      · exact Or.inr ⟨b₀, c₀, hsub b₀ c₀ hS, hsb₀, hsc₀⟩

lemma mulRel_iff (hM : ASTModel M mem) :
    ∀ {m n : ℕ} {a b c : M}, IsNum mem m a → IsNum mem n b →
      (MulRel mem a b c ↔ IsNum mem (m * n) c)
  | m, 0, a, b, c, _, hb => by
    simp only [Nat.mul_zero]
    constructor
    · rintro ⟨S, hSbc, hcl⟩
      rcases hcl b c hSbc with ⟨_, hzc⟩ | ⟨_, _, _, hsb, _⟩
      · exact hzc
      · exact False.elim (zero_not_succ hb hsb)
    · intro hc
      obtain ⟨S, hSbc, hS⟩ := exists_memPair_singleton hM b c
      refine ⟨S, hSbc, fun u v huv => ?_⟩
      rcases hS u v huv with ⟨rfl, rfl⟩
      exact Or.inl ⟨hb, hc⟩
  | m, n + 1, a, b, c, ha, ⟨b₀, hb₀, hsb₀⟩ => by
    constructor
    · rintro ⟨S, hSbc, hcl⟩
      rcases hcl b c hSbc with ⟨hzb, _⟩ | ⟨u', v', hu', hsu, hadd⟩
      · exact False.elim (zero_not_succ hzb hsb₀)
      · have : u' = b₀ := succ_pred_unique hsu hsb₀
        subst this
        have hv' : IsNum mem (m * n) v' := (mulRel_iff hM ha hb₀).mp ⟨S, hu', hcl⟩
        have hc : IsNum mem (m + m * n) c := (addRel_iff hM ha hv').mp hadd
        rwa [Nat.mul_succ, Nat.add_comm]
    · intro hc
      obtain ⟨c₀, hc₀⟩ := exists_isNum hM (m * n)
      obtain ⟨S, hS, hcl⟩ := (mulRel_iff hM ha hb₀).mpr hc₀
      obtain ⟨S', hS'bc, hsub, hmem⟩ := exists_memPair_adj hM S b c
      have hadd : AddRel mem a c₀ c :=
        (addRel_iff hM ha hc₀).mpr (by rwa [Nat.add_comm, ← Nat.mul_succ])
      refine ⟨S', hS'bc, fun u v huv => ?_⟩
      rcases hmem u v huv with h | ⟨rfl, rfl⟩
      · rcases hcl u v h with h1 | ⟨u', v', hu', h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨u', v', hsub u' v' hu', h1, h2⟩
      · exact Or.inr ⟨b₀, c₀, hsub b₀ c₀ hS, hsb₀, hadd⟩

lemma pairNatRel_iff (hM : ASTModel M mem) {m n : ℕ} {a b c : M}
    (ha : IsNum mem m a) (hb : IsNum mem n b) :
    PairNatRel mem a b c ↔ IsNum mem (Nat.pair m n) c := by
  unfold PairNatRel Nat.pair
  by_cases hlt : m < n
  · simp only [hlt, ite_true]
    constructor
    · rintro (⟨_, s, hm, ha'⟩ | ⟨hle, _⟩)
      · have hs := (mulRel_iff hM hb hb).mp hm
        exact (addRel_iff hM hs ha).mp ha'
      · obtain ⟨k, hk, hkb⟩ := leZ_bound ha hle
        have := isNum_inj hb hkb; omega
    · intro hc
      left
      refine ⟨ltZ_of_lt hM hlt ha hb, ?_⟩
      obtain ⟨s, hs⟩ := exists_isNum hM (n * n)
      exact ⟨s, (mulRel_iff hM hb hb).mpr hs, (addRel_iff hM hs ha).mpr hc⟩
  · simp only [hlt, ite_false]
    constructor
    · rintro (⟨hlt', _⟩ | ⟨_, s, t, hm, ha1, ha2⟩)
      · obtain ⟨k, hk, hka⟩ := ltZ_bound hb hlt'
        have := isNum_inj ha hka; omega
      · have hs := (mulRel_iff hM ha ha).mp hm
        have ht := (addRel_iff hM hs ha).mp ha1
        exact (addRel_iff hM ht hb).mp ha2
    · intro hc
      right
      refine ⟨leZ_of_le hM (by omega) hb ha, ?_⟩
      obtain ⟨s, hs⟩ := exists_isNum hM (m * m)
      obtain ⟨t, ht⟩ := exists_isNum hM (m * m + m)
      exact ⟨s, t, (mulRel_iff hM ha ha).mpr hs, (addRel_iff hM hs ha).mpr ht,
        (addRel_iff hM ht hb).mpr hc⟩

end Semantics

private def sub2Ren (outIdx inIdx : ℕ) : ℕ → ℕ
  | 0 => outIdx
  | 1 => inIdx
  | k + 2 => k + 2

private lemma renPure : ∀ (ρ : ℕ → ℕ) (φ : Formula),
    IsPureFormula φ → IsPureFormula (substEnvFormula (renSubst ρ) φ)
  | ρ, Formula.mem s t, ⟨hs, ht⟩ => by
    cases s with | setAbs _ => exact False.elim hs | var _ =>
    cases t with | setAbs _ => exact False.elim ht | var _ => exact ⟨trivial, trivial⟩
  | _, Formula.falsum, _ => trivial
  | ρ, Formula.imp φ ψ, ⟨h1, h2⟩ => ⟨renPure ρ φ h1, renPure ρ ψ h2⟩
  | ρ, Formula.all α, h => by
    simp only [substEnvFormula, liftSubst_renSubst]
    exact renPure (liftRen ρ) α h

private lemma satPure_ren {M : Type} {mem : M → M → Prop} :
    ∀ (φ : Formula), IsPureFormula φ → ∀ (r : ℕ → ℕ) (ρ : ℕ → M),
      satPure mem ρ (substEnvFormula (renSubst r) φ) ↔ satPure mem (fun k => ρ (r k)) φ
  | Formula.mem s t, ⟨hs, ht⟩, _, _ => by
    cases s with | setAbs _ => exact False.elim hs | var _ =>
    cases t with | setAbs _ => exact False.elim ht | var _ => exact Iff.rfl
  | Formula.falsum, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, ⟨h1, h2⟩, r, ρ => by
    simp only [substEnvFormula, satPure, satPure_ren φ h1 r ρ, satPure_ren ψ h2 r ρ]
  | Formula.all α, h, r, ρ => by
    simp only [substEnvFormula, liftSubst_renSubst, satPure]
    apply forall_congr'; intro w
    rw [satPure_ren α h (liftRen r) (consVal w ρ)]
    have heq : (fun k => consVal w ρ (liftRen r k)) = consVal w (fun k => ρ (r k)) := by
      funext k; cases k <;> rfl
    rw [heq]

private lemma satPure_congr {M : Type} {mem : M → M → Prop} :
    ∀ (φ : Formula) (b : ℕ) (ρ₁ ρ₂ : ℕ → M),
      IsPureFormula φ → formulaBound φ ≤ b → (∀ k, k < b → ρ₁ k = ρ₂ k) →
      (satPure mem ρ₁ φ ↔ satPure mem ρ₂ φ)
  | Formula.mem s t, b, ρ₁, ρ₂, ⟨hs, ht⟩, hb, h => by
    cases s with | setAbs _ => exact False.elim hs | var i =>
    cases t with | setAbs _ => exact False.elim ht | var j =>
    simp only [formulaBound, termBound, max_le_iff] at hb
    simp only [satPure, h i (by omega), h j (by omega)]
  | Formula.falsum, _, _, _, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, b, ρ₁, ρ₂, ⟨h1, h2⟩, hb, h => by
    simp only [formulaBound, max_le_iff] at hb
    simp only [satPure, satPure_congr φ b ρ₁ ρ₂ h1 hb.1 h, satPure_congr ψ b ρ₁ ρ₂ h2 hb.2 h]
  | Formula.all α, b, ρ₁, ρ₂, hp, hb, h => by
    simp only [formulaBound] at hb; simp only [satPure]
    apply forall_congr'; intro w
    apply satPure_congr α (b + 1) (consVal w ρ₁) (consVal w ρ₂) hp (by omega)
    intro k hk; cases k <;> [rfl; exact h _ (by omega)]

def applyRep (R : Formula) (inIdx outIdx : ℕ) : Formula :=
  substEnvFormula (renSubst (sub2Ren outIdx inIdx)) R

lemma pure_applyRep {R : Formula} (h : IsPureFormula R) (inIdx outIdx : ℕ) :
    IsPureFormula (applyRep R inIdx outIdx) := renPure _ R h

lemma bound_applyRep {R : Formula} (hb : formulaBound R ≤ 2) (inIdx outIdx : ℕ) :
    formulaBound (applyRep R inIdx outIdx) ≤ max (inIdx + 1) (outIdx + 1) := by
  apply formulaBound_substEnvFormula 2 (max (inIdx + 1) (outIdx + 1)) _ R hb
  intro k hk
  cases k with
  | zero => simp [renSubst, sub2Ren, termBound]
  | succ k' =>
    cases k' with
    | zero => simp [renSubst, sub2Ren, termBound]
    | succ _ => omega

structure RepFormula (f : ℕ → ℕ) where
  form : Formula
  pure : IsPureFormula form
  bound : formulaBound form ≤ 2
  spec : ∀ (M : Type) (mem : M → M → Prop), ASTModel M mem →
    ∀ (n : ℕ) (x y : M) (ρ : ℕ → M),
      IsNum mem n x → (satPure mem (consVal y (consVal x ρ)) form ↔ IsNum mem (f n) y)

lemma RepFormula.sat_apply {f : ℕ → ℕ} (rf : RepFormula f) {M : Type} {mem : M → M → Prop}
    (hM : ASTModel M mem) (inIdx outIdx : ℕ) (ρ : ℕ → M) {n : ℕ}
    (hx : IsNum mem n (ρ inIdx)) :
    satPure mem ρ (applyRep rf.form inIdx outIdx) ↔ IsNum mem (f n) (ρ outIdx) := by
  rw [applyRep, satPure_ren rf.form rf.pure]
  have hc := satPure_congr (mem := mem) rf.form 2 (fun k => ρ (sub2Ren outIdx inIdx k))
    (consVal (ρ outIdx) (consVal (ρ inIdx) ρ)) rf.pure rf.bound (by
      intro k hk; cases k with
      | zero => rfl
      | succ k' => cases k' with | zero => rfl | succ _ => omega)
  rw [hc]
  exact rf.spec M mem hM n (ρ inIdx) (ρ outIdx) ρ hx

private def rep_zero : RepFormula (fun _ => 0) where
  form := zeroV 0
  pure := pure_zeroV 0
  bound := (bound_zeroV 0).trans (by omega)
  spec := fun _ _ _ _ _ _ _ _ => Iff.rfl

private def rep_succ : RepFormula Nat.succ where
  form := ex (conj (succV 2 0) (eqZV 0 1))
  pure := pure_ex (pure_conj (pure_succV 2 0) (pure_eqZV 0 1))
  bound := bound_ex (bound_conj ((bound_succV 2 0).trans (by omega))
    ((bound_eqZV 0 1).trans (by omega)))
  spec := fun M mem hM n x y ρ hx => by
    simp only [satPure_ex, satPure_conj, sat_succV hM, sat_eqZV hM, consVal]
    constructor
    · rintro ⟨y', hsy', heq⟩
      exact isNum_of_eqZ (n := n + 1) ⟨x, hx, hsy'⟩ heq
    · intro hy
      obtain ⟨y', hsy'⟩ := exists_succ hM x
      exact ⟨y', hsy', isNum_eqZ hM (n := n + 1) ⟨x, hx, hsy'⟩ hy⟩

private def rep_left : RepFormula (fun n => (Nat.unpair n).1) where
  form := ex (conj (leZV 1 2) (conj (leZV 0 2) (pairNatV 1 0 2)))
  pure := pure_ex (pure_conj (pure_leZV 1 2) (pure_conj (pure_leZV 0 2) (pure_pairNatV 1 0 2)))
  bound := bound_ex (bound_conj ((bound_leZV 1 2).trans (by omega))
    (bound_conj ((bound_leZV 0 2).trans (by omega)) ((bound_pairNatV 1 0 2).trans (by omega))))
  spec := fun M mem hM n x y ρ hx => by
    simp only [satPure_ex, satPure_conj, sat_leZV hM, sat_pairNatV hM, consVal]
    constructor
    · rintro ⟨b, hley, hleb, hpair⟩
      obtain ⟨a₀, _, ha₀⟩ := leZ_bound hx hley
      obtain ⟨b₀, _, hb₀⟩ := leZ_bound hx hleb
      have hnx := (pairNatRel_iff hM ha₀ hb₀).mp hpair
      have heq := isNum_inj hnx hx
      have h1 : (Nat.unpair n).1 = a₀ := by rw [← heq, Nat.unpair_pair]
      rwa [h1]
    · intro hy
      obtain ⟨b, hb⟩ := exists_isNum hM (Nat.unpair n).2
      refine ⟨b, leZ_of_le hM (Nat.unpair_left_le n) hy hx,
        leZ_of_le hM (Nat.unpair_right_le n) hb hx, ?_⟩
      exact (pairNatRel_iff hM hy hb).mpr (by rwa [Nat.pair_unpair])

private def rep_right : RepFormula (fun n => (Nat.unpair n).2) where
  form := ex (conj (leZV 0 2) (conj (leZV 1 2) (pairNatV 0 1 2)))
  pure := pure_ex (pure_conj (pure_leZV 0 2) (pure_conj (pure_leZV 1 2) (pure_pairNatV 0 1 2)))
  bound := bound_ex (bound_conj ((bound_leZV 0 2).trans (by omega))
    (bound_conj ((bound_leZV 1 2).trans (by omega)) ((bound_pairNatV 0 1 2).trans (by omega))))
  spec := fun M mem hM n x y ρ hx => by
    simp only [satPure_ex, satPure_conj, sat_leZV hM, sat_pairNatV hM, consVal]
    constructor
    · rintro ⟨a, hlea, hley, hpair⟩
      obtain ⟨a₀, _, ha₀⟩ := leZ_bound hx hlea
      obtain ⟨b₀, _, hb₀⟩ := leZ_bound hx hley
      have hnx := (pairNatRel_iff hM ha₀ hb₀).mp hpair
      have heq := isNum_inj hnx hx
      have h2 : (Nat.unpair n).2 = b₀ := by rw [← heq, Nat.unpair_pair]
      rwa [h2]
    · intro hy
      obtain ⟨a, ha⟩ := exists_isNum hM (Nat.unpair n).1
      refine ⟨a, leZ_of_le hM (Nat.unpair_left_le n) ha hx,
        leZ_of_le hM (Nat.unpair_right_le n) hy hx, ?_⟩
      exact (pairNatRel_iff hM ha hy).mpr (by rwa [Nat.pair_unpair])

private def rep_pair {f g : ℕ → ℕ} (rf : RepFormula f) (rg : RepFormula g) :
    RepFormula (fun n => Nat.pair (f n) (g n)) where
  form := ex (ex (conj (applyRep rf.form 3 1)
    (conj (applyRep rg.form 3 0) (pairNatV 1 0 2))))
  pure := pure_ex (pure_ex (pure_conj (pure_applyRep rf.pure 3 1)
    (pure_conj (pure_applyRep rg.pure 3 0) (pure_pairNatV 1 0 2))))
  bound := bound_ex (bound_ex (bound_conj
    ((bound_applyRep rf.bound 3 1).trans (by omega))
    (bound_conj ((bound_applyRep rg.bound 3 0).trans (by omega))
      ((bound_pairNatV 1 0 2).trans (by omega)))))
  spec := fun M mem hM n x y ρ hx => by
    simp only [satPure_ex, satPure_conj, sat_pairNatV hM, consVal]
    constructor
    · rintro ⟨u, v, hfu, hgv, hpair⟩
      have hu := (rf.sat_apply hM 3 1 (consVal v (consVal u (consVal y (consVal x ρ)))) hx).mp hfu
      have hv := (rg.sat_apply hM 3 0 (consVal v (consVal u (consVal y (consVal x ρ)))) hx).mp hgv
      exact (pairNatRel_iff hM hu hv).mp hpair
    · intro hy
      obtain ⟨u, hu⟩ := exists_isNum hM (f n)
      obtain ⟨v, hv⟩ := exists_isNum hM (g n)
      refine ⟨u, v, ?_, ?_, (pairNatRel_iff hM hu hv).mpr hy⟩
      · exact (rf.sat_apply hM 3 1 (consVal v (consVal u (consVal y (consVal x ρ)))) hx).mpr hu
      · exact (rg.sat_apply hM 3 0 (consVal v (consVal u (consVal y (consVal x ρ)))) hx).mpr hv

private def rep_comp {f g : ℕ → ℕ} (rf : RepFormula f) (rg : RepFormula g) :
    RepFormula (fun n => f (g n)) where
  form := ex (conj (applyRep rg.form 2 0) (applyRep rf.form 0 1))
  pure := pure_ex (pure_conj (pure_applyRep rg.pure 2 0) (pure_applyRep rf.pure 0 1))
  bound := bound_ex (bound_conj
    ((bound_applyRep rg.bound 2 0).trans (by omega))
    ((bound_applyRep rf.bound 0 1).trans (by omega)))
  spec := fun M mem hM n x y ρ hx => by
    simp only [satPure_ex, satPure_conj]
    constructor
    · rintro ⟨u, hgu, hfu⟩
      have hu := (rg.sat_apply hM 2 0 (consVal u (consVal y (consVal x ρ))) hx).mp hgu
      exact (rf.sat_apply hM 0 1 (consVal u (consVal y (consVal x ρ))) hu).mp hfu
    · intro hy
      obtain ⟨u, hu⟩ := exists_isNum hM (g n)
      exact ⟨u,
        (rg.sat_apply hM 2 0 (consVal u (consVal y (consVal x ρ))) hx).mpr hu,
        (rf.sat_apply hM 0 1 (consVal u (consVal y (consVal x ρ))) hu).mpr hy⟩

private def rep_prec {f g : ℕ → ℕ} (rf : RepFormula f) (rg : RepFormula g) :
    RepFormula (Nat.unpaired fun z n =>
      Nat.rec (f z) (fun k ih => g (Nat.pair z (Nat.pair k ih))) n) where
  form :=
    ex (ex (ex
      (conj (applyRep rep_left.form 4 2)
        (conj (applyRep rep_right.form 4 1)
          (conj (memPairV 0 1 3)
            (Formula.all (Formula.all
              (Formula.imp (memPairV 2 1 0)
                (disj (conj (zeroV 1) (applyRep rf.form 4 0))
                  (ex (ex (ex (ex
                    (conj (memPairV 6 3 2)
                      (conj (succV 3 5)
                        (conj (pairNatV 3 2 1)
                          (conj (pairNatV 8 1 0)
                            (applyRep rg.form 0 4))))))))))))))))))
  pure :=
    pure_ex (pure_ex (pure_ex
      (pure_conj (pure_applyRep rep_left.pure 4 2)
        (pure_conj (pure_applyRep rep_right.pure 4 1)
          (pure_conj (pure_memPairV 0 1 3)
            ⟨pure_memPairV 2 1 0,
              pure_disj (pure_conj (pure_zeroV 1) (pure_applyRep rf.pure 4 0))
                (pure_ex (pure_ex (pure_ex (pure_ex
                  (pure_conj (pure_memPairV 6 3 2)
                    (pure_conj (pure_succV 3 5)
                      (pure_conj (pure_pairNatV 3 2 1)
                        (pure_conj (pure_pairNatV 8 1 0)
                          (pure_applyRep rg.pure 0 4)))))))))⟩)))))
  bound := bound_ex (bound_ex (bound_ex (bound_conj
    ((bound_applyRep rep_left.bound 4 2).trans (by omega))
    (bound_conj ((bound_applyRep rep_right.bound 4 1).trans (by omega))
      (bound_conj ((bound_memPairV 0 1 3).trans (by omega))
        (bound_all (bound_all (bound_imp
          ((bound_memPairV 2 1 0).trans (by omega))
          (bound_disj
            (bound_conj ((bound_zeroV 1).trans (by omega))
              ((bound_applyRep rf.bound 4 0).trans (by omega)))
            (bound_ex (bound_ex (bound_ex (bound_ex (bound_conj
              ((bound_memPairV 6 3 2).trans (by omega))
              (bound_conj ((bound_succV 3 5).trans (by omega))
                (bound_conj ((bound_pairNatV 3 2 1).trans (by omega))
                  (bound_conj ((bound_pairNatV 8 1 0).trans (by omega))
                    ((bound_applyRep rg.bound 0 4).trans (by omega)))))))))))))))))))
  spec := fun M mem hM x_nat x y ρ hx => by
    let z₀ := (Nat.unpair x_nat).1
    let n₀ := (Nat.unpair x_nat).2
    let recVal : ℕ → ℕ := fun k =>
      Nat.rec (f z₀) (fun j ih => g (Nat.pair z₀ (Nat.pair j ih))) k
    change satPure mem (consVal y (consVal x ρ)) _ ↔ IsNum mem (recVal n₀) y
    simp only [satPure_ex, satPure_conj, sat_memPairV hM, satPure, satPure_disj,
      sat_zeroV, sat_succV hM, sat_pairNatV hM, consVal]
    -- Helper: semantic closure property of S
    let GoodSet (z S : M) : Prop :=
      ∀ u v : M, MemPair mem S u v →
        (IsZero mem u ∧ IsNum mem (f z₀) v) ∨
        ∃ u' v' p1 p2 : M, MemPair mem S u' v' ∧ IsSucc mem u' u ∧
          PairNatRel mem u' v' p1 ∧ PairNatRel mem z p1 p2 ∧
          ∀ k : ℕ, IsNum mem k p2 → IsNum mem (g k) v
    have hfwd : ∀ (z S : M), IsNum mem z₀ z → GoodSet z S →
        ∀ (k : ℕ) (u v : M), IsNum mem k u → MemPair mem S u v → IsNum mem (recVal k) v := by
      intro z S hz hgood k
      induction k with
      | zero =>
        intro u v hu huv
        rcases hgood u v huv with ⟨_, hfv⟩ | ⟨_, _, _, _, _, hsu, _, _, _⟩
        · exact hfv
        · exact False.elim (zero_not_succ hu hsu)
      | succ k ih =>
        rintro u v ⟨u₀, hu₀, hsu₀⟩ huv
        rcases hgood u v huv with ⟨hzu, _⟩ | ⟨u', v', p1, p2, hu', hsu, hp1, hp2, hgv⟩
        · exact False.elim (zero_not_succ hzu hsu₀)
        · have : u' = u₀ := succ_pred_unique hsu hsu₀
          subst this
          have hv' : IsNum mem (recVal k) v' := ih u' v' hu₀ hu'
          have hnp1 : IsNum mem (Nat.pair k (recVal k)) p1 := (pairNatRel_iff hM hu₀ hv').mp hp1
          have hnp2 : IsNum mem (Nat.pair z₀ (Nat.pair k (recVal k))) p2 :=
            (pairNatRel_iff hM hz hnp1).mp hp2
          exact hgv _ hnp2
    constructor
    · rintro ⟨z, nx, S, hleft, hright, hSnx, hcl⟩
      have hz : IsNum mem z₀ z :=
        (rep_left.sat_apply hM 4 2 (consVal S (consVal nx (consVal z (consVal y (consVal x ρ)))))
          hx).mp hleft
      have hnx : IsNum mem n₀ nx :=
        (rep_right.sat_apply hM 4 1 (consVal S (consVal nx (consVal z (consVal y (consVal x ρ)))))
          hx).mp hright
      have hgood : GoodSet z S := by
        intro u v huv
        rcases hcl u v huv with ⟨hzu, hrf⟩ | ⟨u', v', p1, p2, hu', hsu, hp1, hp2, hrg⟩
        · left
          refine ⟨hzu, ?_⟩
          exact (rf.sat_apply hM 4 0 _ hz).mp hrf
        · right
          refine ⟨u', v', p1, p2, hu', hsu, hp1, hp2, fun k hkp2 => ?_⟩
          exact (rg.sat_apply hM 0 4 _ hkp2).mp hrg
      exact hfwd z S hz hgood n₀ nx y hnx hSnx
    · intro hy
      obtain ⟨z, hz⟩ := exists_isNum hM z₀
      obtain ⟨nx, hnx⟩ := exists_isNum hM n₀
      -- Build witness set S by induction on k for any u, v with IsNum k u and IsNum (recVal k) v
      have hbwd : ∀ (k : ℕ) (u v : M), IsNum mem k u → IsNum mem (recVal k) v →
          ∃ S : M, MemPair mem S u v ∧
            ∀ (a b : M), MemPair mem S a b →
              (IsZero mem a ∧ satPure mem
                (consVal b (consVal a (consVal S
                  (consVal nx (consVal z (consVal y (consVal x ρ)))))))
                (applyRep rf.form 4 0)) ∨
              ∃ u' v' p1 p2 : M, MemPair mem S u' v' ∧ IsSucc mem u' a ∧
                PairNatRel mem u' v' p1 ∧ PairNatRel mem z p1 p2 ∧
                satPure mem
                  (consVal p2 (consVal p1 (consVal v' (consVal u'
                    (consVal b (consVal a (consVal S
                      (consVal nx (consVal z (consVal y (consVal x ρ)))))))))))
                  (applyRep rg.form 0 4) := by
        intro k
        induction k with
        | zero =>
          intro u v hu hv
          obtain ⟨S, hSuv, hS⟩ := exists_memPair_singleton hM u v
          refine ⟨S, hSuv, fun a b hab => ?_⟩
          rcases hS a b hab with ⟨rfl, rfl⟩
          left
          exact ⟨hu, (rf.sat_apply hM 4 0 _ hz).mpr hv⟩
        | succ k ih =>
          rintro u v ⟨u₀, hu₀, hsu₀⟩ hv
          obtain ⟨v₀, hv₀⟩ := exists_isNum hM (recVal k)
          obtain ⟨S, hS, hcl⟩ := ih u₀ v₀ hu₀ hv₀
          obtain ⟨S', hS'uv, hsub, hmem⟩ := exists_memPair_adj hM S u v
          obtain ⟨p1, hp1⟩ := exists_isNum hM (Nat.pair k (recVal k))
          obtain ⟨p2, hp2⟩ := exists_isNum hM (Nat.pair z₀ (Nat.pair k (recVal k)))
          refine ⟨S', hS'uv, fun a b hab => ?_⟩
          rcases hmem a b hab with h | ⟨rfl, rfl⟩
          · rcases hcl a b h with ⟨hza, hrf⟩ | ⟨u', v', q1, q2, hu', hsu, hq1, hq2, hrg⟩
            · left
              have hfb := (rf.sat_apply hM 4 0 _ hz).mp hrf
              exact ⟨hza, (rf.sat_apply hM 4 0 _ hz).mpr hfb⟩
            · right
              refine ⟨u', v', q1, q2, hsub u' v' hu', hsu, hq1, hq2, ?_⟩
              -- satPure of applyRep rg.form 0 4 only depends on var 0 (q2) and var 4 (b)!
              have hcongr := satPure_congr (mem := mem) (applyRep rg.form 0 4) 5
                (consVal q2 (consVal q1 (consVal v' (consVal u'
                  (consVal b (consVal a (consVal S
                    (consVal nx (consVal z (consVal y (consVal x ρ)))))))))))
                (consVal q2 (consVal q1 (consVal v' (consVal u'
                  (consVal b (consVal a (consVal S'
                    (consVal nx (consVal z (consVal y (consVal x ρ)))))))))))
                (pure_applyRep rg.pure 0 4)
                ((bound_applyRep rg.bound 0 4).trans (by omega))
                (by intro i hi; match i with | 0 | 1 | 2 | 3 | 4 => rfl | i + 5 => omega)
              exact hcongr.mp hrg
          · right
            refine ⟨u₀, v₀, p1, p2, hsub u₀ v₀ hS, hsu₀,
              (pairNatRel_iff hM hu₀ hv₀).mpr hp1, (pairNatRel_iff hM hz hp1).mpr hp2, ?_⟩
            exact (rg.sat_apply hM 0 4 _ hp2).mpr hv
      obtain ⟨S, hSnx, hcl⟩ := hbwd n₀ nx y hnx hy
      exact ⟨z, nx, S,
        (rep_left.sat_apply hM 4 2 _ hx).mpr hz,
        (rep_right.sat_apply hM 4 1 _ hx).mpr hnx,
        hSnx, hcl⟩

-- MASTER THEOREM: EVERY Nat.Primrec function is strongly represented in AST!
theorem nat_primrec_rep {f : ℕ → ℕ} (hf : Nat.Primrec f) : Nonempty (RepFormula f) := by
  induction hf with
  | zero => exact ⟨rep_zero⟩
  | succ => exact ⟨rep_succ⟩
  | left => exact ⟨rep_left⟩
  | right => exact ⟨rep_right⟩
  | pair _ _ ihf ihg => exact ⟨rep_pair ihf.some ihg.some⟩
  | comp _ _ ihf ihg => exact ⟨rep_comp ihf.some ihg.some⟩
  | prec _ _ ihf ihg => exact ⟨rep_prec ihf.some ihg.some⟩

-- Corollary: EVERY Primrec₂ (g : ℕ → ℕ → Bool) is strongly represented by a pure 2-var formula
-- `φ_g` with `var 0` = first arg `p`, `var 1` = second arg `y`!
theorem primrec2_bool_rep {g : ℕ → ℕ → Bool} (hg : Primrec₂ g) :
    ∃ φ : Formula, IsPureFormula φ ∧ formulaBound φ ≤ 2 ∧
      ∀ (M : Type) (mem : M → M → Prop), ASTModel M mem →
        ∀ (p n : ℕ) (px nx : M) (ρ : ℕ → M),
          IsNum mem p px → IsNum mem n nx →
          (satPure mem (consVal px (consVal nx ρ)) φ ↔ g p n = true) := by
  let f : ℕ → ℕ := fun k => bif g (Nat.unpair k).1 (Nat.unpair k).2 then 1 else 0
  have hf_prim : Primrec f := by
    have hcomp : Primrec (fun k : ℕ => g (Nat.unpair k).1 (Nat.unpair k).2) :=
      hg.comp (Primrec.nat_iff.mpr Nat.Primrec.left) (Primrec.nat_iff.mpr Nat.Primrec.right)
    exact Primrec.cond hcomp (Primrec.const 1) (Primrec.const 0)
  have hf_nat : Nat.Primrec f := Primrec.nat_iff.mp hf_prim
  obtain ⟨rf⟩ := nat_primrec_rep hf_nat
  -- var 0 = px (p), var 1 = nx (n)
  -- φ := ∃ k (0), ∃ r (0) [so k = 1, r = 0, px = 2, nx = 3],
  --        pairNatV 2 3 1 ∧ applyRep rf.form 1 0 ∧ ∃ z (0), zeroV 0 ∧ succV 0 1
  let φ : Formula :=
    ex (ex
      (conj (pairNatV 2 3 1)
        (conj (applyRep rf.form 1 0)
          (ex (conj (zeroV 0) (succV 0 1))))))
  refine ⟨φ, ?_, ?_, ?_⟩
  · exact pure_ex (pure_ex (pure_conj (pure_pairNatV 2 3 1)
      (pure_conj (pure_applyRep rf.pure 1 0)
        (pure_ex (pure_conj (pure_zeroV 0) (pure_succV 0 1))))))
  · exact bound_ex (bound_ex (bound_conj ((bound_pairNatV 2 3 1).trans (by omega))
      (bound_conj ((bound_applyRep rf.bound 1 0).trans (by omega))
        (bound_ex (bound_conj ((bound_zeroV 0).trans (by omega))
          ((bound_succV 0 1).trans (by omega)))))))
  · intro M mem hM p n px nx ρ hpx hnx
    simp only [φ, satPure_ex, satPure_conj, sat_pairNatV hM, sat_zeroV, sat_succV hM, consVal]
    constructor
    · rintro ⟨k, r, hpair, hrf, z, hz, hsz⟩
      have hk : IsNum mem (Nat.pair p n) k := (pairNatRel_iff hM hpx hnx).mp hpair
      have hr : IsNum mem (f (Nat.pair p n)) r :=
        (rf.sat_apply hM 1 0 (consVal r (consVal k (consVal px (consVal nx ρ)))) hk).mp hrf
      have hr1 : IsNum mem 1 r := ⟨z, hz, hsz⟩
      have hfeq : f (Nat.pair p n) = 1 := isNum_inj hr hr1
      simp only [f, Nat.unpair_pair] at hfeq
      cases hgb : g p n
      · simp [hgb] at hfeq
      · rfl
    · intro htrue
      obtain ⟨k, hk⟩ := exists_isNum hM (Nat.pair p n)
      obtain ⟨z, hz⟩ := hM.hasEmpty
      obtain ⟨r, hsz⟩ := exists_succ hM z
      have hr1 : IsNum mem (f (Nat.pair p n)) r := by
        simp only [f, Nat.unpair_pair, htrue, cond_true]
        exact ⟨z, hz, hsz⟩
      exact ⟨k, r, (pairNatRel_iff hM hpx hnx).mpr hk,
        (rf.sat_apply hM 1 0 (consVal r (consVal k (consVal px (consVal nx ρ)))) hk).mpr hr1,
        z, hz, hsz⟩

end MO233424Primrec

namespace MO233424Checker

open OMA.S_mo_233424 MO233424AST

-- Basic Primrec combinators
private lemma prim_left : Primrec (fun n : ℕ => (Nat.unpair n).1) :=
  Primrec.nat_iff.mpr Nat.Primrec.left

private lemma prim_right : Primrec (fun n : ℕ => (Nat.unpair n).2) :=
  Primrec.nat_iff.mpr Nat.Primrec.right

private lemma prim_natPair : Primrec₂ Nat.pair := Primrec.encode

private lemma prim_pair_succ {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => Nat.pair (f x) (g x) + 1) :=
  Primrec.succ.comp (prim_natPair.comp hf hg)

-- Code-level constructors matching encTerm / encFormula
def cVar (k : ℕ) : ℕ := Nat.pair 0 k + 1
def cSetAbs (a : ℕ) : ℕ := Nat.pair 1 a + 1
def cMem (s t : ℕ) : ℕ := Nat.pair 0 (Nat.pair s t) + 1
def cFalsum : ℕ := Nat.pair 1 0 + 1
def cImp (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b) + 1
def cAll (a : ℕ) : ℕ := Nat.pair 3 a + 1
def cNeg (a : ℕ) : ℕ := cImp a cFalsum
def cDisj (a b : ℕ) : ℕ := cImp (cNeg a) b
def cConj (a b : ℕ) : ℕ := cNeg (cImp a (cNeg b))
def cIff (a b : ℕ) : ℕ := cConj (cImp a b) (cImp b a)
def cEx (a : ℕ) : ℕ := cNeg (cAll (cNeg a))
def cNotMem (s t : ℕ) : ℕ := cNeg (cMem s t)

private lemma prim_cVar : Primrec cVar := prim_pair_succ (Primrec.const 0) Primrec.id
private lemma prim_cSetAbs : Primrec cSetAbs := prim_pair_succ (Primrec.const 1) Primrec.id
private lemma prim_cMem : Primrec₂ cMem :=
  prim_pair_succ (Primrec.const 0) (prim_natPair.comp Primrec.fst Primrec.snd)
private lemma prim_cImp : Primrec₂ cImp :=
  prim_pair_succ (Primrec.const 2) (prim_natPair.comp Primrec.fst Primrec.snd)
private lemma prim_cAll : Primrec cAll := prim_pair_succ (Primrec.const 3) Primrec.id
private lemma prim_cNeg : Primrec cNeg := prim_cImp.comp Primrec.id (Primrec.const cFalsum)
private lemma prim_cConj : Primrec₂ cConj :=
  prim_cNeg.comp (prim_cImp.comp Primrec.fst (prim_cNeg.comp Primrec.snd))
private lemma prim_cIff : Primrec₂ cIff :=
  prim_cConj.comp (prim_cImp.comp Primrec.fst Primrec.snd) (prim_cImp.comp Primrec.snd Primrec.fst)
private lemma prim_cEx : Primrec cEx :=
  prim_cNeg.comp (prim_cAll.comp prim_cNeg)
private lemma prim_cNotMem : Primrec₂ cNotMem :=
  prim_cNeg.comp (prim_cMem.comp Primrec.fst Primrec.snd)

lemma cNeg_enc (φ : Formula) : cNeg (encFormula φ) = encFormula (neg φ) := rfl
lemma cDisj_enc (φ ψ : Formula) : cDisj (encFormula φ) (encFormula ψ) = encFormula (disj φ ψ) := rfl
lemma cConj_enc (φ ψ : Formula) : cConj (encFormula φ) (encFormula ψ) = encFormula (conj φ ψ) := rfl
lemma cIff_enc (φ ψ : Formula) : cIff (encFormula φ) (encFormula ψ) = encFormula (iff φ ψ) := rfl
lemma cEx_enc (α : Formula) : cEx (encFormula α) = encFormula (ex α) := rfl
lemma cNotMem_enc (s t : Term) : cNotMem (encTerm s) (encTerm t) = encFormula (notMem s t) := rfl

-- Helper: unpair bounds
private lemma unpair_left_lt_succ (n : ℕ) : (Nat.unpair n).1 < n + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_left_le n)

private lemma unpair_right_lt_succ (n : ℕ) : (Nat.unpair n).2 < n + 1 :=
  Nat.lt_succ_of_le (Nat.unpair_right_le n)

private lemma unpair_right_left_lt_succ (n : ℕ) : (Nat.unpair (Nat.unpair n).2).1 < n + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le n))

private lemma unpair_right_right_lt_succ (n : ℕ) : (Nat.unpair (Nat.unpair n).2).2 < n + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le n))

-- ============================================================================
-- 1. PRIMITIVE-RECURSIVE SYNTAX RECOGNIZER (isTerm, isFormula)
-- ============================================================================

def codeIsSyntax : ℕ → Bool × Bool
  | 0 => (false, false)
  | n + 1 =>
    let t := (Nat.unpair n).1
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    let isT := (t == 0) || ((t == 1) && (codeIsSyntax a).2)
    let isF := ((t == 0) && (codeIsSyntax a1).1 && (codeIsSyntax a2).1) ||
               ((t == 1) && (a == 0)) ||
               ((t == 2) && (codeIsSyntax a1).2 && (codeIsSyntax a2).2) ||
               ((t == 3) && (codeIsSyntax a).2)
    (isT, isF)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact unpair_right_lt_succ n
    | exact unpair_right_left_lt_succ n
    | exact unpair_right_right_lt_succ n

def codeIsTerm (n : ℕ) : Bool := (codeIsSyntax n).1
def codeIsForm (n : ℕ) : Bool := (codeIsSyntax n).2

private def codeIsSyntaxStep (prev : List (Bool × Bool)) : Option (Bool × Bool) :=
  if prev.length = 0 then some (false, false)
  else
    let n := prev.length - 1
    let t := (Nat.unpair n).1
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    let ga := (prev[a]?).getD (false, false)
    let ga1 := (prev[a1]?).getD (false, false)
    let ga2 := (prev[a2]?).getD (false, false)
    let isT := (t == 0) || ((t == 1) && ga.2)
    let isF := ((t == 0) && ga1.1 && ga2.1) ||
               ((t == 1) && (a == 0)) ||
               ((t == 2) && ga1.2 && ga2.2) ||
               ((t == 3) && ga.2)
    some (isT, isF)

private lemma prim_codeIsSyntaxStep : Primrec codeIsSyntaxStep := by
  have hlen : Primrec (fun p : List (Bool × Bool) => p.length) := Primrec.list_length
  have hn : Primrec (fun p : List (Bool × Bool) => p.length - 1) :=
    Primrec.nat_sub.comp hlen (Primrec.const 1)
  have ht : Primrec (fun p : List (Bool × Bool) => (Nat.unpair (p.length - 1)).1) :=
    prim_left.comp hn
  have ha : Primrec (fun p : List (Bool × Bool) => (Nat.unpair (p.length - 1)).2) :=
    prim_right.comp hn
  have ha1 : Primrec (fun p : List (Bool × Bool) =>
      (Nat.unpair (Nat.unpair (p.length - 1)).2).1) := prim_left.comp ha
  have ha2 : Primrec (fun p : List (Bool × Bool) =>
      (Nat.unpair (Nat.unpair (p.length - 1)).2).2) := prim_right.comp ha
  have hga : Primrec (fun p : List (Bool × Bool) =>
      (p[(Nat.unpair (p.length - 1)).2]?).getD (false, false)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id ha)
      (Primrec.const (false, false))
  have hga1 : Primrec (fun p : List (Bool × Bool) =>
      (p[(Nat.unpair (Nat.unpair (p.length - 1)).2).1]?).getD (false, false)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id ha1)
      (Primrec.const (false, false))
  have hga2 : Primrec (fun p : List (Bool × Bool) =>
      (p[(Nat.unpair (Nat.unpair (p.length - 1)).2).2]?).getD (false, false)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id ha2)
      (Primrec.const (false, false))
  have hisT : Primrec (fun p : List (Bool × Bool) =>
      ((Nat.unpair (p.length - 1)).1 == 0) ||
      (((Nat.unpair (p.length - 1)).1 == 1) &&
        ((p[(Nat.unpair (p.length - 1)).2]?).getD (false, false)).2)) :=
    Primrec.or.comp (Primrec.beq.comp ht (Primrec.const 0))
      (Primrec.and.comp (Primrec.beq.comp ht (Primrec.const 1)) (Primrec.snd.comp hga))
  have hisF : Primrec (fun p : List (Bool × Bool) =>
      ((((Nat.unpair (p.length - 1)).1 == 0) &&
        ((p[(Nat.unpair (Nat.unpair (p.length - 1)).2).1]?).getD (false, false)).1) &&
        ((p[(Nat.unpair (Nat.unpair (p.length - 1)).2).2]?).getD (false, false)).1) ||
      (((Nat.unpair (p.length - 1)).1 == 1) && ((Nat.unpair (p.length - 1)).2 == 0)) ||
      ((((Nat.unpair (p.length - 1)).1 == 2) &&
        ((p[(Nat.unpair (Nat.unpair (p.length - 1)).2).1]?).getD (false, false)).2) &&
        ((p[(Nat.unpair (Nat.unpair (p.length - 1)).2).2]?).getD (false, false)).2) ||
      (((Nat.unpair (p.length - 1)).1 == 3) &&
        ((p[(Nat.unpair (p.length - 1)).2]?).getD (false, false)).2)) :=
    Primrec.or.comp
      (Primrec.or.comp
        (Primrec.or.comp
          (Primrec.and.comp
            (Primrec.and.comp (Primrec.beq.comp ht (Primrec.const 0)) (Primrec.fst.comp hga1))
            (Primrec.fst.comp hga2))
          (Primrec.and.comp (Primrec.beq.comp ht (Primrec.const 1))
            (Primrec.beq.comp ha (Primrec.const 0))))
        (Primrec.and.comp
          (Primrec.and.comp (Primrec.beq.comp ht (Primrec.const 2)) (Primrec.snd.comp hga1))
          (Primrec.snd.comp hga2)))
      (Primrec.and.comp (Primrec.beq.comp ht (Primrec.const 3)) (Primrec.snd.comp hga))
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
    (Primrec.const (some (false, false)))
    (Primrec.option_some.comp (Primrec.pair hisT hisF))

private lemma prim_codeIsSyntax : Primrec codeIsSyntax := by
  have h : Primrec₂ (fun (_ : Unit) (n : ℕ) => codeIsSyntax n) := by
    apply Primrec.nat_strong_rec (g := fun (_ : Unit) prev => codeIsSyntaxStep prev)
    · exact prim_codeIsSyntaxStep.comp Primrec.snd
    · intro _ n
      cases n with
      | zero => simp [codeIsSyntaxStep, codeIsSyntax]
      | succ n =>
        unfold codeIsSyntaxStep
        have hlen : (List.map codeIsSyntax (List.range (n + 1))).length = n + 1 := by simp
        simp only [hlen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel]
        have h1 : (List.map codeIsSyntax (List.range (n + 1)))[(Nat.unpair n).2]? =
            some (codeIsSyntax (Nat.unpair n).2) := by
          rw [List.getElem?_map, List.getElem?_range (unpair_right_lt_succ n)]; rfl
        have h2 : (List.map codeIsSyntax (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).1]? =
            some (codeIsSyntax (Nat.unpair (Nat.unpair n).2).1) := by
          rw [List.getElem?_map, List.getElem?_range (unpair_right_left_lt_succ n)]; rfl
        have h3 : (List.map codeIsSyntax (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).2]? =
            some (codeIsSyntax (Nat.unpair (Nat.unpair n).2).2) := by
          rw [List.getElem?_map, List.getElem?_range (unpair_right_right_lt_succ n)]; rfl
        rw [h1, h2, h3]
        simp only [Option.getD_some]
        rw [codeIsSyntax]
  exact h.comp (Primrec.const ()) Primrec.id

private lemma prim_codeIsTerm : Primrec codeIsTerm := Primrec.fst.comp prim_codeIsSyntax
private lemma prim_codeIsForm : Primrec codeIsForm := Primrec.snd.comp prim_codeIsSyntax

mutual
  lemma codeIsTerm_encTerm : ∀ t : Term, codeIsTerm (encTerm t) = true
    | Term.var k => by rw [codeIsTerm, encTerm, codeIsSyntax]; simp [Nat.unpair_pair]
    | Term.setAbs α => by
      have ih := codeIsForm_encFormula α
      rw [codeIsTerm, encTerm, codeIsSyntax]
      simp [Nat.unpair_pair, codeIsForm] at ih ⊢; exact ih

  lemma codeIsForm_encFormula : ∀ φ : Formula, codeIsForm (encFormula φ) = true
    | Formula.mem s t => by
      have h1 := codeIsTerm_encTerm s; have h2 := codeIsTerm_encTerm t
      rw [codeIsForm, encFormula, codeIsSyntax]
      simp [Nat.unpair_pair, codeIsTerm] at h1 h2 ⊢; exact ⟨h1, h2⟩
    | Formula.falsum => by rw [codeIsForm, encFormula, codeIsSyntax]; simp [Nat.unpair_pair]
    | Formula.imp φ ψ => by
      have h1 := codeIsForm_encFormula φ; have h2 := codeIsForm_encFormula ψ
      rw [codeIsForm, encFormula, codeIsSyntax]
      simp [Nat.unpair_pair, codeIsForm] at h1 h2 ⊢; exact ⟨h1, h2⟩
    | Formula.all α => by
      have ih := codeIsForm_encFormula α
      rw [codeIsForm, encFormula, codeIsSyntax]
      simp [Nat.unpair_pair, codeIsForm] at ih ⊢; exact ih
end

lemma exists_of_codeIsSyntax : ∀ n : ℕ,
    (codeIsTerm n = true → ∃ t : Term, encTerm t = n) ∧
    (codeIsForm n = true → ∃ φ : Formula, encFormula φ = n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp [codeIsTerm, codeIsForm, codeIsSyntax]
    | succ m =>
      constructor
      · intro hT
        rw [codeIsTerm, codeIsSyntax] at hT
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hT
        rcases hT with ht0 | ⟨ht1, ha⟩
        · refine ⟨Term.var (Nat.unpair m).2, ?_⟩
          rw [encTerm, ← ht0, Nat.pair_unpair]
        · obtain ⟨α, hα⟩ := (ih _ (unpair_right_lt_succ m)).2 ha
          refine ⟨Term.setAbs α, ?_⟩
          rw [encTerm, hα, ← ht1, Nat.pair_unpair]
      · intro hF
        rw [codeIsForm, codeIsSyntax] at hF
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hF
        rcases hF with (((⟨⟨ht0, ha1⟩, ha2⟩ | ⟨ht1, ha0⟩) | ⟨⟨ht2, ha1⟩, ha2⟩) | ⟨ht3, ha⟩)
        · obtain ⟨s, hs⟩ := (ih _ (unpair_right_left_lt_succ m)).1 ha1
          obtain ⟨t, ht⟩ := (ih _ (unpair_right_right_lt_succ m)).1 ha2
          refine ⟨Formula.mem s t, ?_⟩
          rw [encFormula, hs, ht, Nat.pair_unpair, ← ht0, Nat.pair_unpair]
        · refine ⟨Formula.falsum, ?_⟩
          rw [encFormula, ← ha0, ← ht1, Nat.pair_unpair]
        · obtain ⟨φ, hφ⟩ := (ih _ (unpair_right_left_lt_succ m)).2 ha1
          obtain ⟨ψ, hψ⟩ := (ih _ (unpair_right_right_lt_succ m)).2 ha2
          refine ⟨Formula.imp φ ψ, ?_⟩
          rw [encFormula, hφ, hψ, Nat.pair_unpair, ← ht2, Nat.pair_unpair]
        · obtain ⟨α, hα⟩ := (ih _ (unpair_right_lt_succ m)).2 ha
          refine ⟨Formula.all α, ?_⟩
          rw [encFormula, hα, ← ht3, Nat.pair_unpair]

-- ============================================================================
-- 2. PRIMITIVE-RECURSIVE SHIFT (codeShiftTerm, codeShiftForm)
-- ============================================================================

private def shiftCell (d : ℕ) (getA getA1 getA2 : List (ℕ × ℕ)) (n c : ℕ) : ℕ × ℕ :=
  let t := (Nat.unpair n).1
  let a := (Nat.unpair n).2
  let termRes :=
    if t = 0 then (if a < c then cVar a else cVar (a + d))
    else if t = 1 then cSetAbs ((getA[c + 1]?).getD (0, 0)).2
    else 0
  let formRes :=
    if t = 0 then cMem ((getA1[c]?).getD (0, 0)).1 ((getA2[c]?).getD (0, 0)).1
    else if t = 1 then cFalsum
    else if t = 2 then cImp ((getA1[c]?).getD (0, 0)).2 ((getA2[c]?).getD (0, 0)).2
    else if t = 3 then cAll ((getA[c + 1]?).getD (0, 0)).2
    else 0
  (termRes, formRes)

def codeShiftRow (dm : ℕ × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => List.map (fun _ => (0, 0)) (List.range (dm.2 + 1))
  | n + 1 =>
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    List.map (shiftCell dm.1 (codeShiftRow dm a) (codeShiftRow dm a1) (codeShiftRow dm a2) n)
      (List.range (dm.2 + 1))
termination_by n => n
decreasing_by
  all_goals
    first
    | exact unpair_right_lt_succ n
    | exact unpair_right_left_lt_succ n
    | exact unpair_right_right_lt_succ n

private def codeShiftRowStep (dm : ℕ × ℕ) (prev : List (List (ℕ × ℕ))) :
    Option (List (ℕ × ℕ)) :=
  if prev.length = 0 then
    some (List.map (fun _ => (0, 0)) (List.range (dm.2 + 1)))
  else
    let n := prev.length - 1
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    let ga := (prev[a]?).getD []
    let ga1 := (prev[a1]?).getD []
    let ga2 := (prev[a2]?).getD []
    some (List.map (shiftCell dm.1 ga ga1 ga2 n) (List.range (dm.2 + 1)))

private lemma prim_codeShiftRowStep : Primrec₂ codeShiftRowStep := by
  let S := (ℕ × ℕ) × List (List (ℕ × ℕ))
  have hd : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hM : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have hprev : Primrec (fun x : S => x.2) := Primrec.snd
  have hlen : Primrec (fun x : S => x.2.length) := Primrec.list_length.comp hprev
  have hn : Primrec (fun x : S => x.2.length - 1) :=
    Primrec.nat_sub.comp hlen (Primrec.const 1)
  have ha : Primrec (fun x : S => (Nat.unpair (x.2.length - 1)).2) := prim_right.comp hn
  have ha1 : Primrec (fun x : S => (Nat.unpair (Nat.unpair (x.2.length - 1)).2).1) :=
    prim_left.comp ha
  have ha2 : Primrec (fun x : S => (Nat.unpair (Nat.unpair (x.2.length - 1)).2).2) :=
    prim_right.comp ha
  have hga : Primrec (fun x : S => (x.2[(Nat.unpair (x.2.length - 1)).2]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha) (Primrec.const [])
  have hga1 : Primrec (fun x : S =>
      (x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).1]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha1) (Primrec.const [])
  have hga2 : Primrec (fun x : S =>
      (x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).2]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha2) (Primrec.const [])
  have hrange : Primrec (fun x : S => List.range (x.1.2 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp hM)
  have hcell : Primrec₂ (fun (x : S) (c : ℕ) =>
      shiftCell x.1.1
        ((x.2[(Nat.unpair (x.2.length - 1)).2]?).getD [])
        ((x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).1]?).getD [])
        ((x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).2]?).getD [])
        (x.2.length - 1) c) := by
    have hd' : Primrec (fun p : S × ℕ => p.1.1.1) := hd.comp Primrec.fst
    have hn' : Primrec (fun p : S × ℕ => p.1.2.length - 1) := hn.comp Primrec.fst
    have ht' : Primrec (fun p : S × ℕ => (Nat.unpair (p.1.2.length - 1)).1) := prim_left.comp hn'
    have ha' : Primrec (fun p : S × ℕ => (Nat.unpair (p.1.2.length - 1)).2) := prim_right.comp hn'
    have hc' : Primrec (fun p : S × ℕ => p.2) := Primrec.snd
    have hc1' : Primrec (fun p : S × ℕ => p.2 + 1) := Primrec.succ.comp hc'
    have hga' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga.comp Primrec.fst) hc1')
        (Primrec.const (0, 0))
    have hga1' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga1.comp Primrec.fst) hc')
        (Primrec.const (0, 0))
    have hga2' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga2.comp Primrec.fst) hc')
        (Primrec.const (0, 0))
    have hterm : Primrec (fun p : S × ℕ =>
        if (Nat.unpair (p.1.2.length - 1)).1 = 0 then
          (if (Nat.unpair (p.1.2.length - 1)).2 < p.2 then
            cVar (Nat.unpair (p.1.2.length - 1)).2
           else cVar ((Nat.unpair (p.1.2.length - 1)).2 + p.1.1.1))
        else if (Nat.unpair (p.1.2.length - 1)).1 = 1 then
          cSetAbs (((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)).2
        else 0) :=
      Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0))
        (Primrec.ite (Primrec.nat_lt.comp ha' hc')
          (prim_cVar.comp ha')
          (prim_cVar.comp (Primrec.nat_add.comp ha' hd')))
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
          (prim_cSetAbs.comp (Primrec.snd.comp hga'))
          (Primrec.const 0))
    have hform : Primrec (fun p : S × ℕ =>
        if (Nat.unpair (p.1.2.length - 1)).1 = 0 then
          cMem
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD
              (0, 0)).1
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD
              (0, 0)).1
        else if (Nat.unpair (p.1.2.length - 1)).1 = 1 then cFalsum
        else if (Nat.unpair (p.1.2.length - 1)).1 = 2 then
          cImp
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD
              (0, 0)).2
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD
              (0, 0)).2
        else if (Nat.unpair (p.1.2.length - 1)).1 = 3 then
          cAll (((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)).2
        else 0) :=
      Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0))
        (prim_cMem.comp (Primrec.fst.comp hga1') (Primrec.fst.comp hga2'))
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
          (Primrec.const cFalsum)
          (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 2))
            (prim_cImp.comp (Primrec.snd.comp hga1') (Primrec.snd.comp hga2'))
            (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 3))
              (prim_cAll.comp (Primrec.snd.comp hga'))
              (Primrec.const 0))))
    exact Primrec.pair hterm hform
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
    (Primrec.option_some.comp (Primrec.list_map hrange (Primrec.const (0, 0))))
    (Primrec.option_some.comp (Primrec.list_map hrange hcell))

private lemma prim_codeShiftRow : Primrec₂ codeShiftRow := by
  apply Primrec.nat_strong_rec (g := codeShiftRowStep)
  · exact prim_codeShiftRowStep
  · intro dm s
    cases s with
    | zero => simp [codeShiftRowStep, codeShiftRow]
    | succ n =>
      unfold codeShiftRowStep
      have hlen : (List.map (codeShiftRow dm) (List.range (n + 1))).length = n + 1 := by simp
      simp only [hlen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have h1 : (List.map (codeShiftRow dm) (List.range (n + 1)))[(Nat.unpair n).2]? =
          some (codeShiftRow dm (Nat.unpair n).2) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_lt_succ n)]; rfl
      have h2 :
          (List.map (codeShiftRow dm) (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).1]? =
          some (codeShiftRow dm (Nat.unpair (Nat.unpair n).2).1) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_left_lt_succ n)]; rfl
      have h3 :
          (List.map (codeShiftRow dm) (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).2]? =
          some (codeShiftRow dm (Nat.unpair (Nat.unpair n).2).2) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_right_lt_succ n)]; rfl
      rw [h1, h2, h3]
      simp only [Option.getD_some]
      rw [codeShiftRow]

def codeShiftTerm (c d n : ℕ) : ℕ :=
  ((codeShiftRow (d, c + n) n)[c]?.getD (0, 0)).1

def codeShiftForm (c d n : ℕ) : ℕ :=
  ((codeShiftRow (d, c + n) n)[c]?.getD (0, 0)).2

private lemma prim_codeShiftTerm :
    Primrec (fun p : (ℕ × ℕ) × ℕ => codeShiftTerm p.1.1 p.1.2 p.2) := by
  have hrow : Primrec (fun p : (ℕ × ℕ) × ℕ => codeShiftRow (p.1.2, p.1.1 + p.2) p.2) :=
    prim_codeShiftRow.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      Primrec.snd
  exact Primrec.fst.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hrow (Primrec.fst.comp Primrec.fst))
      (Primrec.const (0, 0)))

private lemma prim_codeShiftForm :
    Primrec (fun p : (ℕ × ℕ) × ℕ => codeShiftForm p.1.1 p.1.2 p.2) := by
  have hrow : Primrec (fun p : (ℕ × ℕ) × ℕ => codeShiftRow (p.1.2, p.1.1 + p.2) p.2) :=
    prim_codeShiftRow.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      Primrec.snd
  exact Primrec.snd.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hrow (Primrec.fst.comp Primrec.fst))
      (Primrec.const (0, 0)))

private lemma codeShiftRow_get {d M n c : ℕ} (hc : c ≤ M) :
    (codeShiftRow (d, M) (n + 1))[c]?.getD (0, 0) =
      shiftCell d
        (codeShiftRow (d, M) (Nat.unpair n).2)
        (codeShiftRow (d, M) (Nat.unpair (Nat.unpair n).2).1)
        (codeShiftRow (d, M) (Nat.unpair (Nat.unpair n).2).2) n c := by
  rw [codeShiftRow, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hc)]
  rfl

mutual
  private lemma codeShiftRow_encTerm : ∀ (t : Term) (c d M : ℕ), c + encTerm t ≤ M →
      ((codeShiftRow (d, M) (encTerm t))[c]?.getD (0, 0)).1 = encTerm (shiftTerm c d t)
    | Term.var k, c, d, M, hM => by
      have hc : c ≤ M := by rw [encTerm] at hM; omega
      rw [encTerm, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, ite_true, shiftTerm]
      split_ifs <;> rfl
    | Term.setAbs α, c, d, M, hM => by
      have hc : c ≤ M := by rw [encTerm] at hM; omega
      have hα : (c + 1) + encFormula α ≤ M := by
        have := Nat.right_le_pair 1 (encFormula α)
        rw [encTerm] at hM; omega
      rw [encTerm, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, one_ne_zero, ite_false, ite_true,
        codeShiftRow_encFormula α (c + 1) d M hα, shiftTerm]
      rfl

  private lemma codeShiftRow_encFormula : ∀ (φ : Formula) (c d M : ℕ), c + encFormula φ ≤ M →
      ((codeShiftRow (d, M) (encFormula φ))[c]?.getD (0, 0)).2 = encFormula (shiftFormula c d φ)
    | Formula.mem s t, c, d, M, hM => by
      have hc : c ≤ M := by rw [encFormula] at hM; omega
      have hs : c + encTerm s ≤ M := by
        have h1 := Nat.left_le_pair (encTerm s) (encTerm t)
        have h2 := Nat.right_le_pair 0 (Nat.pair (encTerm s) (encTerm t))
        rw [encFormula] at hM; omega
      have ht : c + encTerm t ≤ M := by
        have h1 := Nat.right_le_pair (encTerm s) (encTerm t)
        have h2 := Nat.right_le_pair 0 (Nat.pair (encTerm s) (encTerm t))
        rw [encFormula] at hM; omega
      rw [encFormula, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, ite_true,
        codeShiftRow_encTerm s c d M hs, codeShiftRow_encTerm t c d M ht, shiftFormula]
      rfl
    | Formula.falsum, c, d, M, hM => by
      have hc : c ≤ M := by rw [encFormula] at hM; omega
      rw [encFormula, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, one_ne_zero, ite_false, ite_true, shiftFormula]
      rfl
    | Formula.imp φ ψ, c, d, M, hM => by
      have hc : c ≤ M := by rw [encFormula] at hM; omega
      have hφ : c + encFormula φ ≤ M := by
        have h1 := Nat.left_le_pair (encFormula φ) (encFormula ψ)
        have h2 := Nat.right_le_pair 2 (Nat.pair (encFormula φ) (encFormula ψ))
        rw [encFormula] at hM; omega
      have hψ : c + encFormula ψ ≤ M := by
        have h1 := Nat.right_le_pair (encFormula φ) (encFormula ψ)
        have h2 := Nat.right_le_pair 2 (Nat.pair (encFormula φ) (encFormula ψ))
        rw [encFormula] at hM; omega
      rw [encFormula, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
        ite_true, codeShiftRow_encFormula φ c d M hφ, codeShiftRow_encFormula ψ c d M hψ,
        shiftFormula]
      rfl
    | Formula.all α, c, d, M, hM => by
      have hc : c ≤ M := by rw [encFormula] at hM; omega
      have hα : (c + 1) + encFormula α ≤ M := by
        have := Nat.right_le_pair 3 (encFormula α)
        rw [encFormula] at hM; omega
      rw [encFormula, codeShiftRow_get hc]
      simp only [shiftCell, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
        ite_true, codeShiftRow_encFormula α (c + 1) d M hα, shiftFormula]
      rfl
end

lemma codeShiftTerm_enc (c d : ℕ) (t : Term) :
    codeShiftTerm c d (encTerm t) = encTerm (shiftTerm c d t) :=
  codeShiftRow_encTerm t c d (c + encTerm t) le_rfl

lemma codeShiftForm_enc (c d : ℕ) (φ : Formula) :
    codeShiftForm c d (encFormula φ) = encFormula (shiftFormula c d φ) :=
  codeShiftRow_encFormula φ c d (c + encFormula φ) le_rfl

-- ============================================================================
-- 3. PRIMITIVE-RECURSIVE SUBSTITUTION (codeSubst0Form)
-- ============================================================================

private def substCell (aCode : ℕ) (getA getA1 getA2 : List (ℕ × ℕ)) (n d : ℕ) : ℕ × ℕ :=
  let t := (Nat.unpair n).1
  let a := (Nat.unpair n).2
  let termRes :=
    if t = 0 then
      (if a < d then cVar a
       else if a = d then codeShiftTerm 0 d aCode
       else cVar (a - 1))
    else if t = 1 then cSetAbs ((getA[d + 1]?).getD (0, 0)).2
    else 0
  let formRes :=
    if t = 0 then cMem ((getA1[d]?).getD (0, 0)).1 ((getA2[d]?).getD (0, 0)).1
    else if t = 1 then cFalsum
    else if t = 2 then cImp ((getA1[d]?).getD (0, 0)).2 ((getA2[d]?).getD (0, 0)).2
    else if t = 3 then cAll ((getA[d + 1]?).getD (0, 0)).2
    else 0
  (termRes, formRes)

def codeSubstRow (am : ℕ × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => List.map (fun _ => (0, 0)) (List.range (am.2 + 1))
  | n + 1 =>
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    List.map (substCell am.1 (codeSubstRow am a) (codeSubstRow am a1) (codeSubstRow am a2) n)
      (List.range (am.2 + 1))
termination_by n => n
decreasing_by
  all_goals
    first
    | exact unpair_right_lt_succ n
    | exact unpair_right_left_lt_succ n
    | exact unpair_right_right_lt_succ n

private def codeSubstRowStep (am : ℕ × ℕ) (prev : List (List (ℕ × ℕ))) :
    Option (List (ℕ × ℕ)) :=
  if prev.length = 0 then
    some (List.map (fun _ => (0, 0)) (List.range (am.2 + 1)))
  else
    let n := prev.length - 1
    let a := (Nat.unpair n).2
    let a1 := (Nat.unpair a).1
    let a2 := (Nat.unpair a).2
    let ga := (prev[a]?).getD []
    let ga1 := (prev[a1]?).getD []
    let ga2 := (prev[a2]?).getD []
    some (List.map (substCell am.1 ga ga1 ga2 n) (List.range (am.2 + 1)))

private lemma prim_codeSubstRowStep : Primrec₂ codeSubstRowStep := by
  let S := (ℕ × ℕ) × List (List (ℕ × ℕ))
  have haC : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hM : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have hprev : Primrec (fun x : S => x.2) := Primrec.snd
  have hlen : Primrec (fun x : S => x.2.length) := Primrec.list_length.comp hprev
  have hn : Primrec (fun x : S => x.2.length - 1) :=
    Primrec.nat_sub.comp hlen (Primrec.const 1)
  have ha : Primrec (fun x : S => (Nat.unpair (x.2.length - 1)).2) := prim_right.comp hn
  have ha1 : Primrec (fun x : S => (Nat.unpair (Nat.unpair (x.2.length - 1)).2).1) :=
    prim_left.comp ha
  have ha2 : Primrec (fun x : S => (Nat.unpair (Nat.unpair (x.2.length - 1)).2).2) :=
    prim_right.comp ha
  have hga : Primrec (fun x : S => (x.2[(Nat.unpair (x.2.length - 1)).2]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha) (Primrec.const [])
  have hga1 : Primrec (fun x : S =>
      (x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).1]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha1) (Primrec.const [])
  have hga2 : Primrec (fun x : S =>
      (x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).2]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hprev ha2) (Primrec.const [])
  have hrange : Primrec (fun x : S => List.range (x.1.2 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp hM)
  have hcell : Primrec₂ (fun (x : S) (d : ℕ) =>
      substCell x.1.1
        ((x.2[(Nat.unpair (x.2.length - 1)).2]?).getD [])
        ((x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).1]?).getD [])
        ((x.2[(Nat.unpair (Nat.unpair (x.2.length - 1)).2).2]?).getD [])
        (x.2.length - 1) d) := by
    have haC' : Primrec (fun p : S × ℕ => p.1.1.1) := haC.comp Primrec.fst
    have hn' : Primrec (fun p : S × ℕ => p.1.2.length - 1) := hn.comp Primrec.fst
    have ht' : Primrec (fun p : S × ℕ => (Nat.unpair (p.1.2.length - 1)).1) := prim_left.comp hn'
    have ha' : Primrec (fun p : S × ℕ => (Nat.unpair (p.1.2.length - 1)).2) := prim_right.comp hn'
    have hd' : Primrec (fun p : S × ℕ => p.2) := Primrec.snd
    have hd1' : Primrec (fun p : S × ℕ => p.2 + 1) := Primrec.succ.comp hd'
    have hga' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga.comp Primrec.fst) hd1')
        (Primrec.const (0, 0))
    have hga1' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga1.comp Primrec.fst) hd')
        (Primrec.const (0, 0))
    have hga2' : Primrec (fun p : S × ℕ =>
        ((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD (0, 0)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (hga2.comp Primrec.fst) hd')
        (Primrec.const (0, 0))
    have hshift : Primrec (fun p : S × ℕ => codeShiftTerm 0 p.2 p.1.1.1) :=
      prim_codeShiftTerm.comp (Primrec.pair (Primrec.pair (Primrec.const 0) hd') haC')
    have hterm : Primrec (fun p : S × ℕ =>
        if (Nat.unpair (p.1.2.length - 1)).1 = 0 then
          (if (Nat.unpair (p.1.2.length - 1)).2 < p.2 then
            cVar (Nat.unpair (p.1.2.length - 1)).2
           else if (Nat.unpair (p.1.2.length - 1)).2 = p.2 then
            codeShiftTerm 0 p.2 p.1.1.1
           else cVar ((Nat.unpair (p.1.2.length - 1)).2 - 1))
        else if (Nat.unpair (p.1.2.length - 1)).1 = 1 then
          cSetAbs (((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)).2
        else 0) :=
      Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0))
        (Primrec.ite (Primrec.nat_lt.comp ha' hd')
          (prim_cVar.comp ha')
          (Primrec.ite (Primrec.eq.comp ha' hd')
            hshift
            (prim_cVar.comp (Primrec.nat_sub.comp ha' (Primrec.const 1)))))
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
          (prim_cSetAbs.comp (Primrec.snd.comp hga'))
          (Primrec.const 0))
    have hform : Primrec (fun p : S × ℕ =>
        if (Nat.unpair (p.1.2.length - 1)).1 = 0 then
          cMem
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD
              (0, 0)).1
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD
              (0, 0)).1
        else if (Nat.unpair (p.1.2.length - 1)).1 = 1 then cFalsum
        else if (Nat.unpair (p.1.2.length - 1)).1 = 2 then
          cImp
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).1]?.getD [])[p.2]?).getD
              (0, 0)).2
            (((p.1.2[(Nat.unpair (Nat.unpair (p.1.2.length - 1)).2).2]?.getD [])[p.2]?).getD
              (0, 0)).2
        else if (Nat.unpair (p.1.2.length - 1)).1 = 3 then
          cAll (((p.1.2[(Nat.unpair (p.1.2.length - 1)).2]?.getD [])[p.2 + 1]?).getD (0, 0)).2
        else 0) :=
      Primrec.ite (Primrec.eq.comp ht' (Primrec.const 0))
        (prim_cMem.comp (Primrec.fst.comp hga1') (Primrec.fst.comp hga2'))
        (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 1))
          (Primrec.const cFalsum)
          (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 2))
            (prim_cImp.comp (Primrec.snd.comp hga1') (Primrec.snd.comp hga2'))
            (Primrec.ite (Primrec.eq.comp ht' (Primrec.const 3))
              (prim_cAll.comp (Primrec.snd.comp hga'))
              (Primrec.const 0))))
    exact Primrec.pair hterm hform
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
    (Primrec.option_some.comp (Primrec.list_map hrange (Primrec.const (0, 0))))
    (Primrec.option_some.comp (Primrec.list_map hrange hcell))

private lemma prim_codeSubstRow : Primrec₂ codeSubstRow := by
  apply Primrec.nat_strong_rec (g := codeSubstRowStep)
  · exact prim_codeSubstRowStep
  · intro am s
    cases s with
    | zero => simp [codeSubstRowStep, codeSubstRow]
    | succ n =>
      unfold codeSubstRowStep
      have hlen : (List.map (codeSubstRow am) (List.range (n + 1))).length = n + 1 := by simp
      simp only [hlen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have h1 : (List.map (codeSubstRow am) (List.range (n + 1)))[(Nat.unpair n).2]? =
          some (codeSubstRow am (Nat.unpair n).2) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_lt_succ n)]; rfl
      have h2 :
          (List.map (codeSubstRow am) (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).1]? =
          some (codeSubstRow am (Nat.unpair (Nat.unpair n).2).1) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_left_lt_succ n)]; rfl
      have h3 :
          (List.map (codeSubstRow am) (List.range (n + 1)))[(Nat.unpair (Nat.unpair n).2).2]? =
          some (codeSubstRow am (Nat.unpair (Nat.unpair n).2).2) := by
        rw [List.getElem?_map, List.getElem?_range (unpair_right_right_lt_succ n)]; rfl
      rw [h1, h2, h3]
      simp only [Option.getD_some]
      rw [codeSubstRow]

def codeSubst0Form (aCode n : ℕ) : ℕ :=
  ((codeSubstRow (aCode, n) n)[0]?.getD (0, 0)).2

private lemma prim_codeSubst0Form : Primrec₂ codeSubst0Form := by
  have hrow : Primrec (fun p : ℕ × ℕ => codeSubstRow (p.1, p.2) p.2) :=
    prim_codeSubstRow.comp (Primrec.pair Primrec.fst Primrec.snd) Primrec.snd
  exact Primrec.snd.comp
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hrow (Primrec.const 0))
      (Primrec.const (0, 0)))

private lemma codeSubstRow_get {aCode M n d : ℕ} (hd : d ≤ M) :
    (codeSubstRow (aCode, M) (n + 1))[d]?.getD (0, 0) =
      substCell aCode
        (codeSubstRow (aCode, M) (Nat.unpair n).2)
        (codeSubstRow (aCode, M) (Nat.unpair (Nat.unpair n).2).1)
        (codeSubstRow (aCode, M) (Nat.unpair (Nat.unpair n).2).2) n d := by
  rw [codeSubstRow, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hd)]
  rfl

mutual
  private lemma codeSubstRow_encTerm : ∀ (t a : Term) (d M : ℕ), d + encTerm t ≤ M →
      ((codeSubstRow (encTerm a, M) (encTerm t))[d]?.getD (0, 0)).1 = encTerm (substAtTerm d a t)
    | Term.var k, a, d, M, hM => by
      have hd : d ≤ M := by rw [encTerm] at hM; omega
      rw [encTerm, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, ite_true, substAtTerm]
      split_ifs with h1 h2
      · rfl
      · exact codeShiftTerm_enc 0 d a
      · rfl
    | Term.setAbs α, a, d, M, hM => by
      have hd : d ≤ M := by rw [encTerm] at hM; omega
      have hα : (d + 1) + encFormula α ≤ M := by
        have := Nat.right_le_pair 1 (encFormula α)
        rw [encTerm] at hM; omega
      rw [encTerm, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, one_ne_zero, ite_false, ite_true,
        codeSubstRow_encFormula α a (d + 1) M hα, substAtTerm]
      rfl

  private lemma codeSubstRow_encFormula : ∀ (φ : Formula) (a : Term) (d M : ℕ),
      d + encFormula φ ≤ M →
      ((codeSubstRow (encTerm a, M) (encFormula φ))[d]?.getD (0, 0)).2 =
        encFormula (substAtFormula d a φ)
    | Formula.mem s t, a, d, M, hM => by
      have hd : d ≤ M := by rw [encFormula] at hM; omega
      have hs : d + encTerm s ≤ M := by
        have h1 := Nat.left_le_pair (encTerm s) (encTerm t)
        have h2 := Nat.right_le_pair 0 (Nat.pair (encTerm s) (encTerm t))
        rw [encFormula] at hM; omega
      have ht : d + encTerm t ≤ M := by
        have h1 := Nat.right_le_pair (encTerm s) (encTerm t)
        have h2 := Nat.right_le_pair 0 (Nat.pair (encTerm s) (encTerm t))
        rw [encFormula] at hM; omega
      rw [encFormula, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, ite_true,
        codeSubstRow_encTerm s a d M hs, codeSubstRow_encTerm t a d M ht, substAtFormula]
      rfl
    | Formula.falsum, _, d, M, hM => by
      have hd : d ≤ M := by rw [encFormula] at hM; omega
      rw [encFormula, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, one_ne_zero, ite_false, ite_true, substAtFormula]
      rfl
    | Formula.imp φ ψ, a, d, M, hM => by
      have hd : d ≤ M := by rw [encFormula] at hM; omega
      have hφ : d + encFormula φ ≤ M := by
        have h1 := Nat.left_le_pair (encFormula φ) (encFormula ψ)
        have h2 := Nat.right_le_pair 2 (Nat.pair (encFormula φ) (encFormula ψ))
        rw [encFormula] at hM; omega
      have hψ : d + encFormula ψ ≤ M := by
        have h1 := Nat.right_le_pair (encFormula φ) (encFormula ψ)
        have h2 := Nat.right_le_pair 2 (Nat.pair (encFormula φ) (encFormula ψ))
        rw [encFormula] at hM; omega
      rw [encFormula, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
        ite_true, codeSubstRow_encFormula φ a d M hφ, codeSubstRow_encFormula ψ a d M hψ,
        substAtFormula]
      rfl
    | Formula.all α, a, d, M, hM => by
      have hd : d ≤ M := by rw [encFormula] at hM; omega
      have hα : (d + 1) + encFormula α ≤ M := by
        have := Nat.right_le_pair 3 (encFormula α)
        rw [encFormula] at hM; omega
      rw [encFormula, codeSubstRow_get hd]
      simp only [substCell, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
        ite_true, codeSubstRow_encFormula α a (d + 1) M hα, substAtFormula]
      rfl
end

lemma codeSubst0Form_enc (a : Term) (φ : Formula) :
    codeSubst0Form (encTerm a) (encFormula φ) = encFormula (subst0 a φ) := by
  simpa [codeSubst0Form, subst0] using codeSubstRow_encFormula φ a 0 (encFormula φ) (by omega)

-- ============================================================================
-- 4. PRIMITIVE-RECURSIVE PROOF CHECKER FOR SU
-- ============================================================================

def inPrev (prev : List ℕ) (c : ℕ) : Bool :=
  prev.foldl (fun acc e => acc || ((Nat.unpair e).1 == c)) false

private lemma prim_inPrev : Primrec₂ inPrev := by
  unfold Primrec₂ inPrev
  apply Primrec.list_foldl
    (h := fun (p : List ℕ × ℕ) (sb : Bool × ℕ) => sb.1 || ((Nat.unpair sb.2).1 == p.2))
    Primrec.fst (Primrec.const false)
  exact Primrec.or.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.beq.comp (prim_left.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))

private lemma foldl_or_init (prev : List ℕ) (c : ℕ) (init : Bool) :
    prev.foldl (fun acc e => acc || ((Nat.unpair e).1 == c)) init =
      (init || prev.foldl (fun acc e => acc || ((Nat.unpair e).1 == c)) false) := by
  induction prev generalizing init with
  | nil => simp
  | cons e prev ih =>
    simp only [List.foldl_cons, Bool.false_or]
    rw [ih (init || ((Nat.unpair e).1 == c)), ih ((Nat.unpair e).1 == c), Bool.or_assoc]

lemma inPrev_eq_true (prev : List ℕ) (c : ℕ) :
    inPrev prev c = true ↔ ∃ e ∈ prev, (Nat.unpair e).1 = c := by
  induction prev with
  | nil => simp [inPrev]
  | cons e prev ih =>
    simp only [inPrev, List.foldl_cons, Bool.false_or]
    rw [foldl_or_init, Bool.or_eq_true, beq_iff_eq]
    simp only [List.mem_cons]
    constructor
    · rintro (he | hrest)
      · exact ⟨e, Or.inl rfl, he⟩
      · obtain ⟨e', he', hc⟩ := ih.mp hrest
        exact ⟨e', Or.inr he', hc⟩
    · rintro ⟨e', rfl | he', hc⟩
      · exact Or.inl hc
      · exact Or.inr (ih.mpr ⟨e', he', hc⟩)

private def cEq10 : ℕ := encFormula (eqTerm (Term.var 1) (Term.var 0))
private def cEmptyAx : ℕ := encFormula emptyAxiom
private def cUnivAx : ℕ := encFormula univAxiom
private def cAdjAx : ℕ := encFormula adjAxiom

def checkLine (prev : List ℕ) (entry : ℕ) : Bool :=
  let f := (Nat.unpair entry).1
  let info := (Nat.unpair entry).2
  let tag := (Nat.unpair info).1
  let args := (Nat.unpair info).2
  let a := (Nat.unpair args).1
  let b := (Nat.unpair args).2
  let b1 := (Nat.unpair b).1
  let b2 := (Nat.unpair b).2
  if tag = 0 then
    codeIsForm a && codeIsForm b && (f == cImp a (cImp b a))
  else if tag = 1 then
    codeIsForm a && codeIsForm b1 && codeIsForm b2 &&
      (f == cImp (cImp a (cImp b1 b2)) (cImp (cImp a b1) (cImp a b2)))
  else if tag = 2 then
    codeIsForm a && (f == cImp (cNeg (cNeg a)) a)
  else if tag = 3 then
    codeIsForm a && codeIsTerm b && (f == cImp (cAll a) (codeSubst0Form b a))
  else if tag = 4 then
    codeIsForm a && codeIsForm b &&
      (f == cImp (cAll (cImp (codeShiftForm 0 1 a) b)) (cImp a (cAll b)))
  else if tag = 5 then
    inPrev prev a && inPrev prev (cImp a f)
  else if tag = 6 then
    inPrev prev a && (f == cAll a)
  else if tag = 7 then
    inPrev prev a && (f == codeShiftForm 0 1 a)
  else if tag = 8 then
    f == cEmptyAx
  else if tag = 9 then
    f == cUnivAx
  else if tag = 10 then
    f == cAdjAx
  else if tag = 11 then
    codeIsForm a &&
      (f == cAll (cAll (cImp cEq10 (cImp (codeShiftForm 0 1 a) (codeShiftForm 1 1 a)))))
  else if tag = 12 then
    codeIsForm a && codeIsTerm b && inPrev prev (codeSubst0Form b a) &&
      (f == cMem b (cSetAbs a))
  else if tag = 13 then
    codeIsForm a && codeIsTerm b && inPrev prev (cMem b (cSetAbs a)) &&
      (f == codeSubst0Form b a)
  else if tag = 14 then
    codeIsForm a && codeIsTerm b && inPrev prev (codeSubst0Form b a) &&
      (f == cNotMem b (cSetAbs (cNeg a)))
  else if tag = 15 then
    codeIsForm a && codeIsTerm b && inPrev prev (cNotMem b (cSetAbs (cNeg a))) &&
      (f == codeSubst0Form b a)
  else false

private lemma prim_checkLine : Primrec₂ checkLine := by
  let P := List ℕ × ℕ
  have hprev : Primrec (fun x : P => x.1) := Primrec.fst
  have hf : Primrec (fun x : P => (Nat.unpair x.2).1) := prim_left.comp Primrec.snd
  have hinfo : Primrec (fun x : P => (Nat.unpair x.2).2) := prim_right.comp Primrec.snd
  have htag : Primrec (fun x : P => (Nat.unpair (Nat.unpair x.2).2).1) := prim_left.comp hinfo
  have hargs : Primrec (fun x : P => (Nat.unpair (Nat.unpair x.2).2).2) := prim_right.comp hinfo
  have ha : Primrec (fun x : P => (Nat.unpair (Nat.unpair (Nat.unpair x.2).2).2).1) :=
    prim_left.comp hargs
  have hb : Primrec (fun x : P => (Nat.unpair (Nat.unpair (Nat.unpair x.2).2).2).2) :=
    prim_right.comp hargs
  have hb1 : Primrec (fun x : P =>
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair x.2).2).2).2).1) := prim_left.comp hb
  have hb2 : Primrec (fun x : P =>
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair x.2).2).2).2).2) := prim_right.comp hb
  have hFa := prim_codeIsForm.comp ha
  have hFb := prim_codeIsForm.comp hb
  have hTb := prim_codeIsTerm.comp hb
  have hFb1 := prim_codeIsForm.comp hb1
  have hFb2 := prim_codeIsForm.comp hb2
  have hsub := prim_codeSubst0Form.comp hb ha
  have hsh01 := prim_codeShiftForm.comp (Primrec.pair (Primrec.const (0, 1)) ha)
  have hsh11 := prim_codeShiftForm.comp (Primrec.pair (Primrec.const (1, 1)) ha)
  have hmem := prim_cMem.comp hb (prim_cSetAbs.comp ha)
  have hnmem := prim_cNotMem.comp hb (prim_cSetAbs.comp (prim_cNeg.comp ha))
  unfold Primrec₂ checkLine
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp hFa hFb)
      (Primrec.beq.comp hf (prim_cImp.comp ha (prim_cImp.comp hb ha)))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hFa hFb1) hFb2)
      (Primrec.beq.comp hf
        (prim_cImp.comp (prim_cImp.comp ha (prim_cImp.comp hb1 hb2))
          (prim_cImp.comp (prim_cImp.comp ha hb1) (prim_cImp.comp ha hb2))))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) ?_ ?_
  · exact Primrec.and.comp hFa
      (Primrec.beq.comp hf (prim_cImp.comp (prim_cNeg.comp (prim_cNeg.comp ha)) ha))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp hFa hTb)
      (Primrec.beq.comp hf (prim_cImp.comp (prim_cAll.comp ha) hsub))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp hFa hFb)
      (Primrec.beq.comp hf
        (prim_cImp.comp (prim_cAll.comp (prim_cImp.comp hsh01 hb))
          (prim_cImp.comp ha (prim_cAll.comp hb))))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) ?_ ?_
  · exact Primrec.and.comp (prim_inPrev.comp hprev ha)
      (prim_inPrev.comp hprev (prim_cImp.comp ha hf))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) ?_ ?_
  · exact Primrec.and.comp (prim_inPrev.comp hprev ha) (Primrec.beq.comp hf (prim_cAll.comp ha))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 7)) ?_ ?_
  · exact Primrec.and.comp (prim_inPrev.comp hprev ha) (Primrec.beq.comp hf hsh01)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 8)) ?_ ?_
  · exact Primrec.beq.comp hf (Primrec.const cEmptyAx)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 9)) ?_ ?_
  · exact Primrec.beq.comp hf (Primrec.const cUnivAx)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 10)) ?_ ?_
  · exact Primrec.beq.comp hf (Primrec.const cAdjAx)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 11)) ?_ ?_
  · exact Primrec.and.comp hFa
      (Primrec.beq.comp hf
        (prim_cAll.comp (prim_cAll.comp
          (prim_cImp.comp (Primrec.const cEq10) (prim_cImp.comp hsh01 hsh11)))))
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 12)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hFa hTb)
      (prim_inPrev.comp hprev hsub)) (Primrec.beq.comp hf hmem)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 13)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hFa hTb)
      (prim_inPrev.comp hprev hmem)) (Primrec.beq.comp hf hsub)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 14)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hFa hTb)
      (prim_inPrev.comp hprev hsub)) (Primrec.beq.comp hf hnmem)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 15)) ?_ ?_
  · exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hFa hTb)
      (prim_inPrev.comp hprev hnmem)) (Primrec.beq.comp hf hsub)
  exact Primrec.const false

def checkAllLines (lines : List ℕ) : Bool :=
  (List.range lines.length).foldl
    (fun acc i => acc && checkLine (lines.take i) (lines[i]?.getD 0)) true

def checkProof (p target : ℕ) : Bool :=
  let lines := (Encodable.decode (α := List ℕ) p).getD []
  (0 < lines.length) &&
  ((Nat.unpair (lines[lines.length - 1]?.getD 0)).1 == target) &&
  checkAllLines lines

lemma primrec_checkProof : Primrec₂ checkProof := by
  have hlines : Primrec (fun x : ℕ × ℕ => (Encodable.decode (α := List ℕ) x.1).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const [])
  have hlen : Primrec (fun x : ℕ × ℕ => ((Encodable.decode (α := List ℕ) x.1).getD []).length) :=
    Primrec.list_length.comp hlines
  have hpos : Primrec (fun x : ℕ × ℕ =>
      decide (0 < ((Encodable.decode (α := List ℕ) x.1).getD []).length)) := by
    have hp : PrimrecPred (fun x : ℕ × ℕ =>
        0 < ((Encodable.decode (α := List ℕ) x.1).getD []).length) :=
      Primrec.nat_lt.comp (Primrec.const 0) hlen
    exact hp.decide
  have hlast : Primrec (fun x : ℕ × ℕ =>
      (Nat.unpair ((((Encodable.decode (α := List ℕ) x.1).getD [])[
        ((Encodable.decode (α := List ℕ) x.1).getD []).length - 1]?).getD 0)).1 == x.2) :=
    Primrec.beq.comp
      (prim_left.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hlines (Primrec.nat_sub.comp hlen (Primrec.const 1)))
          (Primrec.const 0)))
      Primrec.snd
  have hall : Primrec (fun x : ℕ × ℕ =>
      checkAllLines ((Encodable.decode (α := List ℕ) x.1).getD [])) := by
    unfold checkAllLines
    apply Primrec.list_foldl
      (h := fun (x : ℕ × ℕ) (sb : Bool × ℕ) =>
        sb.1 && checkLine (((Encodable.decode (α := List ℕ) x.1).getD []).take sb.2)
          ((((Encodable.decode (α := List ℕ) x.1).getD [])[sb.2]?).getD 0))
      (Primrec.list_range.comp hlen) (Primrec.const true)
    have hlines' : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) =>
        (Encodable.decode (α := List ℕ) p.1.1).getD []) :=
      hlines.comp Primrec.fst
    have hi' : Primrec (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (prim_checkLine.comp
        (Primrec.list_take.comp hi' hlines')
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp hlines' hi') (Primrec.const 0)))
  exact Primrec.and.comp (Primrec.and.comp hpos hlast) hall

-- Soundness & Completeness of checkProof
private lemma foldl_and_init (xs : List ℕ) (f : ℕ → Bool) (init : Bool) :
    xs.foldl (fun acc i => acc && f i) init =
      (init && xs.foldl (fun acc i => acc && f i) true) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.true_and]
    rw [ih (init && f x), ih (f x), Bool.and_assoc]

private lemma foldl_and_eq_true (xs : List ℕ) (f : ℕ → Bool) :
    xs.foldl (fun acc i => acc && f i) true = true ↔ ∀ i ∈ xs, f i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.true_and]
    rw [foldl_and_init, Bool.and_eq_true, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨hx, hxs⟩ i (rfl | hi)
      · exact hx
      · exact hxs i hi
    · intro h
      exact ⟨h x (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩

private lemma checkAllLines_iff (lines : List ℕ) :
    checkAllLines lines = true ↔
      ∀ i < lines.length, checkLine (lines.take i) (lines[i]?.getD 0) = true := by
  rw [checkAllLines, foldl_and_eq_true]
  simp only [List.mem_range]

private lemma checkLine_sound {prev : List ℕ} {entry : ℕ}
    (hprev : ∀ e ∈ prev, ∃ ψ : Formula, (Nat.unpair e).1 = encFormula ψ ∧ Provable ψ)
    (hcheck : checkLine prev entry = true) :
    ∃ ψ : Formula, (Nat.unpair entry).1 = encFormula ψ ∧ Provable ψ := by
  have hmem_prev : ∀ c, inPrev prev c = true → ∃ ψ : Formula, c = encFormula ψ ∧ Provable ψ := by
    intro c hc
    obtain ⟨e, he, hce⟩ := (inPrev_eq_true prev c).mp hc
    obtain ⟨ψ, hψ, hp⟩ := hprev e he
    exact ⟨ψ, hce.symm.trans hψ, hp⟩
  unfold checkLine at hcheck
  dsimp only at hcheck
  match htag : (Nat.unpair (Nat.unpair entry).2).1 with
  | 0 =>
    simp only [htag, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨ha, hb⟩, hf⟩ := hcheck
    obtain ⟨φ, hφ⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨ψ, hψ⟩ := (exists_of_codeIsSyntax _).2 hb
    exact ⟨Formula.imp φ (Formula.imp ψ φ), by rw [hf, ← hφ, ← hψ]; rfl, Provable.propK φ ψ⟩
  | 1 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨ha, hb1⟩, hb2⟩, hf⟩ := hcheck
    obtain ⟨φ, hφ⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨ψ, hψ⟩ := (exists_of_codeIsSyntax _).2 hb1
    obtain ⟨χ, hχ⟩ := (exists_of_codeIsSyntax _).2 hb2
    exact ⟨Formula.imp (Formula.imp φ (Formula.imp ψ χ))
      (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)),
      by rw [hf, ← hφ, ← hψ, ← hχ]; rfl, Provable.propS φ ψ χ⟩
  | 2 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨ha, hf⟩ := hcheck
    obtain ⟨φ, hφ⟩ := (exists_of_codeIsSyntax _).2 ha
    exact ⟨Formula.imp (neg (neg φ)) φ, by rw [hf, ← hφ]; rfl, Provable.dne φ⟩
  | 3 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨ha, hb⟩, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨t, ht⟩ := (exists_of_codeIsSyntax _).1 hb
    refine ⟨Formula.imp (Formula.all α) (subst0 t α), ?_, Provable.allElim α t⟩
    rw [hf, ← hα, ← ht, codeSubst0Form_enc]; rfl
  | 4 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨ha, hb⟩, hf⟩ := hcheck
    obtain ⟨φ, hφ⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 hb
    refine ⟨Formula.imp (Formula.all (Formula.imp (shiftFormula 0 1 φ) α))
      (Formula.imp φ (Formula.all α)), ?_, Provable.allDist φ α⟩
    rw [hf, ← hφ, ← hα, codeShiftForm_enc]; rfl
  | 5 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at hcheck
    obtain ⟨ha, himp⟩ := hcheck
    obtain ⟨φ, hφ, hpφ⟩ := hmem_prev _ ha
    obtain ⟨χ, hχ, hpχ⟩ := hmem_prev _ himp
    cases χ with
    | mem s t =>
      simp only [cImp, encFormula] at hχ
      have := congrArg (fun k => (Nat.unpair (k - 1)).1) hχ
      simp [Nat.unpair_pair] at this
    | falsum =>
      simp only [cImp, encFormula] at hχ
      have := congrArg (fun k => (Nat.unpair (k - 1)).1) hχ
      simp [Nat.unpair_pair] at this
    | all α =>
      simp only [cImp, encFormula] at hχ
      have := congrArg (fun k => (Nat.unpair (k - 1)).1) hχ
      simp [Nat.unpair_pair] at this
    | imp φ' ψ =>
      simp only [cImp, encFormula] at hχ
      have hp1 := congrArg (fun k => (Nat.unpair (Nat.unpair (k - 1)).2).1) hχ
      have hp2 := congrArg (fun k => (Nat.unpair (Nat.unpair (k - 1)).2).2) hχ
      simp only [Nat.add_sub_cancel, Nat.unpair_pair] at hp1 hp2
      have hφeq : φ' = φ := encFormula_injective (hp1.symm.trans hφ)
      subst hφeq
      exact ⟨ψ, hp2, Provable.mp hpχ hpφ⟩
  | 6 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨ha, hf⟩ := hcheck
    obtain ⟨α, hα, hpα⟩ := hmem_prev _ ha
    exact ⟨Formula.all α, by rw [hf, hα]; rfl, Provable.gen hpα⟩
  | 7 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨ha, hf⟩ := hcheck
    obtain ⟨φ, hφ, hpφ⟩ := hmem_prev _ ha
    refine ⟨shiftFormula 0 1 φ, ?_, Provable.shift hpφ⟩
    rw [hf, hφ, codeShiftForm_enc]
  | 8 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, beq_iff_eq] at hcheck
    exact ⟨emptyAxiom, hcheck, Provable.axEmpty⟩
  | 9 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, beq_iff_eq] at hcheck
    exact ⟨univAxiom, hcheck, Provable.axUniv⟩
  | 10 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, beq_iff_eq] at hcheck
    exact ⟨adjAxiom, hcheck, Provable.axAdj⟩
  | 11 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨ha, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    refine ⟨leibnizAxiom α, ?_, Provable.axLeibniz α⟩
    rw [hf, ← hα, codeShiftForm_enc, codeShiftForm_enc]; rfl
  | 12 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨ha, hb⟩, hsub⟩, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨a, ha'⟩ := (exists_of_codeIsSyntax _).1 hb
    obtain ⟨ψ, hψ, hpψ⟩ := hmem_prev _ hsub
    rw [← hα, ← ha', codeSubst0Form_enc] at hψ
    have := encFormula_injective hψ; subst this
    exact ⟨Formula.mem a (Term.setAbs α), by rw [hf, ← hα, ← ha']; rfl,
      Provable.ruleMemIntro α a hpψ⟩
  | 13 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨ha, hb⟩, hmem⟩, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨a, ha'⟩ := (exists_of_codeIsSyntax _).1 hb
    obtain ⟨ψ, hψ, hpψ⟩ := hmem_prev _ hmem
    have hmem_eq : cMem (encTerm a) (cSetAbs (encFormula α)) =
        encFormula (Formula.mem a (Term.setAbs α)) := rfl
    rw [← hα, ← ha', hmem_eq] at hψ
    have := encFormula_injective hψ; subst this
    refine ⟨subst0 a α, ?_, Provable.ruleMemElim α a hpψ⟩
    rw [hf, ← hα, ← ha', codeSubst0Form_enc]
  | 14 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨ha, hb⟩, hsub⟩, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨a, ha'⟩ := (exists_of_codeIsSyntax _).1 hb
    obtain ⟨ψ, hψ, hpψ⟩ := hmem_prev _ hsub
    rw [← hα, ← ha', codeSubst0Form_enc] at hψ
    have := encFormula_injective hψ; subst this
    exact ⟨notMem a (Term.setAbs (neg α)), by rw [hf, ← hα, ← ha']; rfl,
      Provable.ruleNotMemIntro α a hpψ⟩
  | 15 =>
    simp only [htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨ha, hb⟩, hnmem⟩, hf⟩ := hcheck
    obtain ⟨α, hα⟩ := (exists_of_codeIsSyntax _).2 ha
    obtain ⟨a, ha'⟩ := (exists_of_codeIsSyntax _).1 hb
    obtain ⟨ψ, hψ, hpψ⟩ := hmem_prev _ hnmem
    have hnmem_eq : cNotMem (encTerm a) (cSetAbs (cNeg (encFormula α))) =
        encFormula (notMem a (Term.setAbs (neg α))) := rfl
    rw [← hα, ← ha', hnmem_eq] at hψ
    have := encFormula_injective hψ; subst this
    refine ⟨subst0 a α, ?_, Provable.ruleNotMemElim α a hpψ⟩
    rw [hf, ← hα, ← ha', codeSubst0Form_enc]
  | n + 16 =>
    simp only [htag] at hcheck
    have hne : ∀ k ≤ 15, ¬ (n + 16 = k) := fun k hk => by omega
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
      hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega),
      hne 12 (by omega), hne 13 (by omega), hne 14 (by omega), hne 15 (by omega),
      ite_false] at hcheck
    cases hcheck

private lemma checkLine_mono {prev₁ prev₂ : List ℕ} {entry : ℕ}
    (hsub : ∀ x ∈ prev₁, x ∈ prev₂) (h : checkLine prev₁ entry = true) :
    checkLine prev₂ entry = true := by
  have hm : ∀ c, inPrev prev₁ c = true → inPrev prev₂ c = true := by
    intro c hc
    obtain ⟨e, he, hce⟩ := (inPrev_eq_true prev₁ c).mp hc
    exact (inPrev_eq_true prev₂ c).mpr ⟨e, hsub e he, hce⟩
  match htag : (Nat.unpair (Nat.unpair entry).2).1 with
  | 0 => simp only [checkLine, htag, ite_true] at h ⊢; exact h
  | 1 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 2 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 3 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 4 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 5 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨hm _ h.1, hm _ h.2⟩
  | 6 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨hm _ h.1, h.2⟩
  | 7 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨hm _ h.1, h.2⟩
  | 8 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 9 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 10 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 11 => simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true] at h ⊢; exact h
  | 12 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hm _ h.1.2⟩, h.2⟩
  | 13 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hm _ h.1.2⟩, h.2⟩
  | 14 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hm _ h.1.2⟩, h.2⟩
  | 15 =>
    simp only [checkLine, htag, Nat.reduceEqDiff, ite_false, ite_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hm _ h.1.2⟩, h.2⟩
  | n + 16 =>
    have hne : ∀ k ≤ 15, ¬ (n + 16 = k) := fun k hk => by omega
    simp only [checkLine, htag, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega),
      hne 3 (by omega), hne 4 (by omega), hne 5 (by omega), hne 6 (by omega),
      hne 7 (by omega), hne 8 (by omega), hne 9 (by omega), hne 10 (by omega),
      hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega),
      hne 15 (by omega), ite_false] at h ⊢
    exact h

private def mkEntry (f tag args : ℕ) : ℕ := Nat.pair f (Nat.pair tag args)

private lemma valid_singleton (e : ℕ) (h : checkLine [] e = true) :
    checkAllLines [e] = true := by
  rw [checkAllLines_iff]
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0; simpa using h

private lemma valid_append {L₁ L₂ : List ℕ}
    (h1 : checkAllLines L₁ = true) (h2 : checkAllLines L₂ = true) :
    checkAllLines (L₁ ++ L₂) = true := by
  rw [checkAllLines_iff] at h1 h2 ⊢
  intro i hi
  by_cases hlt : i < L₁.length
  · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem?_append_left hlt]
    exact h1 i hlt
  · have hge : L₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi2 : i - L₁.length < L₂.length := by simp at hi; omega
    rw [List.getElem?_append_right hge]
    have hsub : ∀ x ∈ L₂.take (i - L₁.length), x ∈ (L₁ ++ L₂).take i := by
      intro x hx
      rw [List.take_append]
      exact List.mem_append_right _ hx
    exact checkLine_mono hsub (h2 (i - L₁.length) hi2)

private lemma valid_snoc {L : List ℕ} {e : ℕ}
    (hL : checkAllLines L = true) (he : checkLine L e = true) :
    checkAllLines (L ++ [e]) = true := by
  rw [checkAllLines_iff] at hL ⊢
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < L.length
  · rw [List.take_append_of_le_length (le_of_lt hlt), List.getElem?_append_left hlt]
    exact hL i hlt
  · have hieq : i = L.length := by omega
    subst hieq
    rw [List.take_left, List.getElem?_append_right le_rfl, Nat.sub_self]
    simpa using he

private lemma last_snoc (L : List ℕ) (e : ℕ) :
    ((L ++ [e])[(L ++ [e]).length - 1]?.getD 0) = e := by
  simp

private lemma mem_last_of_ne_nil {L : List ℕ} (hne : L ≠ []) :
    L[L.length - 1]?.getD 0 ∈ L := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlt : L.length - 1 < L.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  simp

private lemma provable_to_list {φ : Formula} (h : Provable φ) :
    ∃ L : List ℕ, L ≠ [] ∧ checkAllLines L = true ∧
      (Nat.unpair (L[L.length - 1]?.getD 0)).1 = encFormula φ := by
  induction h with
  | propK φ ψ =>
    let e := mkEntry (encFormula (Formula.imp φ (Formula.imp ψ φ))) 0
      (Nat.pair (encFormula φ) (encFormula ψ))
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, cImp, encFormula]
  | propS φ ψ χ =>
    let e := mkEntry (encFormula (Formula.imp (Formula.imp φ (Formula.imp ψ χ))
        (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)))) 1
      (Nat.pair (encFormula φ) (Nat.pair (encFormula ψ) (encFormula χ)))
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, cImp, encFormula]
  | dne φ =>
    let e := mkEntry (encFormula (Formula.imp (neg (neg φ)) φ)) 2 (Nat.pair (encFormula φ) 0)
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, cImp, cNeg, cFalsum,
      neg, encFormula]
  | allElim α t =>
    let e := mkEntry (encFormula (Formula.imp (Formula.all α) (subst0 t α))) 3
      (Nat.pair (encFormula α) (encTerm t))
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, codeIsTerm_encTerm,
      codeSubst0Form_enc, cImp, cAll, encFormula]
  | allDist φ α =>
    let e := mkEntry (encFormula (Formula.imp (Formula.all (Formula.imp (shiftFormula 0 1 φ) α))
        (Formula.imp φ (Formula.all α)))) 4 (Nat.pair (encFormula φ) (encFormula α))
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, codeShiftForm_enc,
      cImp, cAll, encFormula]
  | @mp φ ψ _ _ ih1 ih2 =>
    obtain ⟨L1, hne1, hv1, hl1⟩ := ih1
    obtain ⟨L2, hne2, hv2, hl2⟩ := ih2
    let e := mkEntry (encFormula ψ) 5 (Nat.pair (encFormula φ) 0)
    refine ⟨(L1 ++ L2) ++ [e], by simp, valid_snoc (valid_append hv1 hv2) ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true]
    refine ⟨(inPrev_eq_true _ _).mpr ⟨L2[L2.length - 1]?.getD 0,
      List.mem_append_right _ (mem_last_of_ne_nil hne2), hl2⟩,
      (inPrev_eq_true _ _).mpr ⟨L1[L1.length - 1]?.getD 0,
        List.mem_append_left _ (mem_last_of_ne_nil hne1), hl1⟩⟩
  | @gen α _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (Formula.all α)) 6 (Nat.pair (encFormula α) 0)
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨(inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩, rfl⟩
  | @shift φ _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (shiftFormula 0 1 φ)) 7 (Nat.pair (encFormula φ) 0)
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, codeShiftForm_enc, and_true]
    exact (inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩
  | axEmpty =>
    let e := mkEntry (encFormula emptyAxiom) 8 0
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, cEmptyAx]
  | axUniv =>
    let e := mkEntry (encFormula univAxiom) 9 0
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, cUnivAx]
  | axAdj =>
    let e := mkEntry (encFormula adjAxiom) 10 0
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, cAdjAx]
  | axLeibniz α =>
    let e := mkEntry (encFormula (leibnizAxiom α)) 11 (Nat.pair (encFormula α) 0)
    refine ⟨[e], List.cons_ne_nil _ _, valid_singleton e ?_, by simp [e, mkEntry, Nat.unpair_pair]⟩
    simp [checkLine, e, mkEntry, Nat.unpair_pair, codeIsForm_encFormula, codeShiftForm_enc,
      cAll, cImp, cEq10, leibnizAxiom, encFormula]
  | ruleMemIntro α a _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (Formula.mem a (Term.setAbs α))) 12
      (Nat.pair (encFormula α) (encTerm a))
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, codeIsForm_encFormula,
      codeIsTerm_encTerm, codeSubst0Form_enc, true_and, and_true]
    exact ⟨(inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩, rfl⟩
  | ruleMemElim α a _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (subst0 a α)) 13 (Nat.pair (encFormula α) (encTerm a))
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, codeIsForm_encFormula,
      codeIsTerm_encTerm, codeSubst0Form_enc, true_and, and_true]
    exact (inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩
  | ruleNotMemIntro α a _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (notMem a (Term.setAbs (neg α)))) 14
      (Nat.pair (encFormula α) (encTerm a))
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, codeIsForm_encFormula,
      codeIsTerm_encTerm, codeSubst0Form_enc, true_and, and_true]
    exact ⟨(inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩, rfl⟩
  | ruleNotMemElim α a _ ih =>
    obtain ⟨L, hne, hv, hl⟩ := ih
    let e := mkEntry (encFormula (subst0 a α)) 15 (Nat.pair (encFormula α) (encTerm a))
    refine ⟨L ++ [e], by simp, valid_snoc hv ?_,
      by rw [last_snoc]; simp [e, mkEntry, Nat.unpair_pair]⟩
    simp only [checkLine, e, mkEntry, Nat.unpair_pair, Nat.reduceEqDiff,
      ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, codeIsForm_encFormula,
      codeIsTerm_encTerm, codeSubst0Form_enc, true_and, and_true]
    exact (inPrev_eq_true _ _).mpr ⟨L[L.length - 1]?.getD 0, mem_last_of_ne_nil hne, hl⟩

theorem checkProof_iff (φ : Formula) :
    Provable φ ↔ ∃ p : ℕ, checkProof p (encFormula φ) = true := by
  constructor
  · intro hp
    obtain ⟨L, hne, hv, hl⟩ := provable_to_list hp
    refine ⟨Encodable.encode L, ?_⟩
    simp only [checkProof, Encodable.encodek, Option.getD_some, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨List.length_pos_of_ne_nil hne, hl⟩, hv⟩
  · rintro ⟨p, hp⟩
    simp only [checkProof, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨hpos, hlast⟩, hall⟩ := hp
    let lines := (Encodable.decode (α := List ℕ) p).getD []
    have hlines : ∀ i < lines.length,
        ∃ ψ : Formula, (Nat.unpair (lines[i]?.getD 0)).1 = encFormula ψ ∧ Provable ψ := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        have hci := (checkAllLines_iff lines).mp hall i hi
        apply checkLine_sound _ hci
        intro e he
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
        have hjlt : j < i := by
          rw [List.length_take] at hj; omega
        have hjlen : j < lines.length := hjlt.trans hi
        have hget : lines[j]?.getD 0 = e := by
          rw [List.getElem?_eq_getElem hjlen, Option.getD_some]
          simpa [List.getElem_take] using hje
        rw [← hget]
        exact ih j hjlt hjlen
    have hpos' : 0 < lines.length := hpos
    obtain ⟨ψ, hψ, hpψ⟩ := hlines (lines.length - 1) (by omega)
    have heq : encFormula ψ = encFormula φ := hψ.symm.trans hlast
    rw [← encFormula_injective heq]
    exact hpψ

-- ============================================================================
-- 5. PRIMITIVE-RECURSIVE NUMERAL ENCODING AND DIAGONAL FUNCTION
-- ============================================================================

private def cEq01 : ℕ := encFormula (eqTerm (Term.var 0) (Term.var 1))

def codeNumeral : ℕ → ℕ
  | 0 => encFormula (numeral 0)
  | n + 1 => cEx (cConj (codeNumeral n) (cAll (cIff (cMem (cVar 0) (cVar 2)) cEq01)))

lemma codeNumeral_eq : ∀ n : ℕ, codeNumeral n = encFormula (numeral n)
  | 0 => rfl
  | n + 1 => by
    rw [codeNumeral, codeNumeral_eq n]
    rfl

lemma prim_codeNumeral : Primrec codeNumeral := by
  let step := cAll (cIff (cMem (cVar 0) (cVar 2)) cEq01)
  have hrec : Primrec₂ (fun (_ : Unit) (n : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) (encFormula (numeral 0))
        (fun _ ih => cEx (cConj ih step)) n) := by
    apply Primrec.nat_rec (f := fun _ => encFormula (numeral 0))
      (g := fun _ p => cEx (cConj p.2 step))
    · exact Primrec.const _
    · exact prim_cEx.comp (prim_cConj.comp (Primrec.snd.comp Primrec.snd) (Primrec.const _))
  refine Primrec.of_eq (hrec.comp (Primrec.const ()) Primrec.id) ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun k => cEx (cConj k step)) ih

def diagFn (c : ℕ) : ℕ := cEx (cConj (codeNumeral c) c)

lemma prim_diagFn : Primrec diagFn :=
  prim_cEx.comp (prim_cConj.comp prim_codeNumeral Primrec.id)

lemma diagFn_enc (χ : Formula) :
    diagFn (encFormula χ) = encFormula (ex (conj (numeral (encFormula χ)) χ)) := by
  rw [diagFn, codeNumeral_eq]; rfl

end MO233424Checker

namespace MO233424Finale

open OMA.S_mo_233424 MO233424Proof MO233424AST MO233424Primrec MO233424Checker

private lemma pure_shift01 (φ : Formula) (h : IsPureFormula φ) :
    IsPureFormula (shiftFormula 0 1 φ) := by
  rw [shiftFormula_eq_substEnv]
  exact renPure _ φ h

private lemma sat_shift01_numeral {M : Type} {mem : M → M → Prop} (hM : ASTModel M mem)
    (k : ℕ) (x y : M) (ρ : ℕ → M) :
    satPure mem (consVal x (consVal y ρ)) (shiftFormula 0 1 (numeral k)) ↔ IsNum mem k y := by
  rw [shiftFormula_eq_substEnv, satPure_ren (numeral k) (pure_numeral k)]
  have heq : (fun i => consVal x (consVal y ρ) (shiftRen 0 1 i)) = consVal y ρ := by
    funext i; simp [shiftRen, consVal]
  rw [heq, sat_numeral hM]
  rfl

private lemma prov_iff_mp {A B : Formula} (hiff : Provable (iff A B)) (hA : Provable A) :
    Provable B :=
  d_iffMp (L := []) (d_prov hiff) (d_prov hA)

private lemma prov_iff_neg_mp {A B : Formula} (hiff : Provable (iff A B))
    (hnegA : Provable (neg A)) : Provable (neg B) :=
  d_intro (d_mp (d_prov hnegA) (d_iffMpr (d_prov hiff) (d_head B [])))

private lemma bound_diag_sentence {A R ψ : Formula} (hA : formulaBound A ≤ 1)
    (hR : formulaBound R ≤ 2) (hψ : formulaBound ψ ≤ 1) :
    IsSentence (ex (conj A (ex (conj R ψ)))) := by
  have hb : formulaBound (ex (conj A (ex (conj R ψ)))) ≤ 0 :=
    bound_ex (bound_conj hA (bound_ex (bound_conj hR (hψ.trans (by omega)))))
  exact Nat.eq_zero_of_le_zero hb

private theorem full_diagonal_lemma :
    ∀ ψ : Formula, formulaBound ψ ≤ 1 →
      ∃ G : Formula, IsSentence G ∧
        Provable (iff G (ex (conj (numeral (encFormula G)) ψ))) := by
  obtain ⟨rDiag⟩ := nat_primrec_rep (Primrec.nat_iff.mp prim_diagFn)
  intro ψ hψ
  let χ : Formula := ex (conj rDiag.form ψ)
  let c : ℕ := encFormula χ
  let G : Formula := ex (conj (numeral c) χ)
  have hcodeG : encFormula G = diagFn c := (diagFn_enc χ).symm
  have hExA : Provable (ex (numeral c)) := by
    apply ast_complete (ex (numeral c)) (pure_ex (pure_numeral c))
    intro M mem hM ρ
    rw [satPure_ex]
    obtain ⟨x, hx⟩ := exists_isNum hM c
    exact ⟨x, (sat_numeral hM c (consVal x ρ)).mpr hx⟩
  have hRep : Provable (Formula.all (Formula.all
      (Formula.imp (shiftFormula 0 1 (numeral c))
        (iff rDiag.form (numeral (encFormula G)))))) := by
    refine ast_complete _ ?_ ?_
    · exact ⟨pure_shift01 (numeral c) (pure_numeral c),
        pure_iff rDiag.pure (pure_numeral (encFormula G))⟩
    intro M mem hM ρ x y hcx
    rw [sat_shift01_numeral hM] at hcx
    rw [satPure_iff, rDiag.spec M mem hM c x y ρ hcx, sat_numeral hM, hcodeG]
    rfl
  refine ⟨G, bound_diag_sentence (bound_numeral c) rDiag.bound hψ, ?_⟩
  exact diag_bridge (numeral c) (numeral (encFormula G)) rDiag.form ψ
    (bound_numeral c) (bound_numeral (encFormula G)) rDiag.bound hψ hExA hRep

private def checkNegProof (q c : ℕ) : Bool := checkProof q (cNeg c)

private lemma primrec_checkNegProof : Primrec₂ checkNegProof :=
  primrec_checkProof.comp Primrec.fst (prim_cNeg.comp Primrec.snd)

theorem su_godel_rosser :
    ∃ (code : Formula → ℕ) (checkProofFn : ℕ → ℕ → Bool) (prf : Formula),
      Function.Injective code ∧
      Primrec₂ checkProofFn ∧
      formulaBound prf ≤ 2 ∧
      (∀ φ : Formula, IsSentence φ → (Provable φ ↔ ∃ p : ℕ, checkProofFn p (code φ) = true)) ∧
      (∀ (p : ℕ) (φ : Formula), IsSentence φ → checkProofFn p (code φ) = true →
        Provable
          (Formula.all
            (Formula.all
              (Formula.imp (numeral p)
                (Formula.imp (shiftFormula 0 1 (numeral (code φ))) prf))))) ∧
      (∀ (p : ℕ) (φ : Formula), IsSentence φ → checkProofFn p (code φ) = false →
        Provable
          (Formula.all
            (Formula.all
              (Formula.imp (numeral p)
                (Formula.imp (shiftFormula 0 1 (numeral (code φ))) (neg prf)))))) ∧
      (∀ φ : Formula, IsSentence φ → Provable φ →
        Provable (Formula.all (Formula.imp (numeral (code φ)) (ex prf)))) ∧
      (∀ ψ : Formula, formulaBound ψ ≤ 1 →
        ∃ G : Formula, IsSentence G ∧
          Provable (iff G (ex (conj (numeral (code G)) ψ)))) ∧
      (∃ G : Formula, IsSentence G ∧
        Provable (iff G (ex (conj (numeral (code G)) (neg (ex prf))))) ∧
        ¬ Provable G) ∧
      (∃ R : Formula, IsSentence R ∧ ¬ Provable R ∧ ¬ Provable (neg R)) := by
  obtain ⟨prf, hprf_pure, hprf_bound, hprf_spec⟩ := primrec2_bool_rep primrec_checkProof
  obtain ⟨prfNeg, hprfNeg_pure, hprfNeg_bound, hprfNeg_spec⟩ :=
    primrec2_bool_rep primrec_checkNegProof
  have hrep_true : ∀ (p : ℕ) (φ : Formula), checkProof p (encFormula φ) = true →
      Provable (Formula.all (Formula.all
        (Formula.imp (numeral p)
          (Formula.imp (shiftFormula 0 1 (numeral (encFormula φ))) prf)))) := by
    intro p φ hcp
    refine ast_complete _ ?_ ?_
    · exact ⟨pure_numeral p, ⟨pure_shift01 _ (pure_numeral (encFormula φ)), hprf_pure⟩⟩
    intro M mem hM ρ yx px hpx hyx
    rw [sat_numeral hM] at hpx
    rw [sat_shift01_numeral hM] at hyx
    exact (hprf_spec M mem hM p (encFormula φ) px yx ρ hpx hyx).mpr hcp
  have hrep_false : ∀ (p : ℕ) (φ : Formula), checkProof p (encFormula φ) = false →
      Provable (Formula.all (Formula.all
        (Formula.imp (numeral p)
          (Formula.imp (shiftFormula 0 1 (numeral (encFormula φ))) (neg prf))))) := by
    intro p φ hcp
    refine ast_complete _ ?_ ?_
    · exact ⟨pure_numeral p, ⟨pure_shift01 _ (pure_numeral (encFormula φ)), pure_neg hprf_pure⟩⟩
    intro M mem hM ρ yx px hpx hyx hsat
    rw [sat_numeral hM] at hpx
    rw [sat_shift01_numeral hM] at hyx
    have ht := (hprf_spec M mem hM p (encFormula φ) px yx ρ hpx hyx).mp hsat
    rw [hcp] at ht; cases ht
  have hsigma1 : ∀ φ : Formula, Provable φ →
      Provable (Formula.all (Formula.imp (numeral (encFormula φ)) (ex prf))) := by
    intro φ hp
    obtain ⟨p, hcp⟩ := (checkProof_iff φ).mp hp
    refine ast_complete _ ?_ ?_
    · exact ⟨pure_numeral (encFormula φ), pure_ex hprf_pure⟩
    intro M mem hM ρ yx hyx
    rw [sat_numeral hM] at hyx
    rw [satPure_ex]
    obtain ⟨px, hpx⟩ := exists_isNum hM p
    exact ⟨px, (hprf_spec M mem hM p (encFormula φ) px yx ρ hpx hyx).mpr hcp⟩
  -- Gödel sentence G
  have hgodel : ∃ G : Formula, IsSentence G ∧
      Provable (iff G (ex (conj (numeral (encFormula G)) (neg (ex prf))))) ∧
      ¬ Provable G := by
    have hb_psi : formulaBound (neg (ex prf)) ≤ 1 := bound_neg (bound_ex hprf_bound)
    obtain ⟨G, hGsent, hGiff⟩ := full_diagonal_lemma (neg (ex prf)) hb_psi
    refine ⟨G, hGsent, hGiff, fun hpG => ?_⟩
    have h1 := hsigma1 G hpG
    have h2 := prov_iff_mp hGiff hpG
    have hcontra : Provable
        (Formula.imp (Formula.all (Formula.imp (numeral (encFormula G)) (ex prf)))
          (Formula.imp (ex (conj (numeral (encFormula G)) (neg (ex prf)))) Formula.falsum)) := by
      refine ast_complete _ ?_ ?_
      · exact ⟨⟨pure_numeral (encFormula G), pure_ex hprf_pure⟩,
          ⟨pure_ex (pure_conj (pure_numeral (encFormula G)) (pure_neg (pure_ex hprf_pure))),
           trivial⟩⟩
      intro M mem hM ρ hall hex
      rw [satPure_ex] at hex
      obtain ⟨yx, hyx⟩ := hex
      rw [satPure_conj] at hyx
      exact hyx.2 (hall yx hyx.1)
    exact su_consistent (Provable.mp (Provable.mp hcontra h1) h2)
  -- Rosser sentence R
  have hrosser : ∃ R : Formula, IsSentence R ∧ ¬ Provable R ∧ ¬ Provable (neg R) := by
    let rosserPsi : Formula :=
      neg (ex (conj (cutV 0)
        (conj prf
          (Formula.all (Formula.imp (leZV 0 1) (neg (applyRep prfNeg 2 0)))))))
    have hrosser_pure : IsPureFormula rosserPsi :=
      pure_neg (pure_ex (pure_conj (pure_cutV 0)
        (pure_conj hprf_pure ⟨pure_leZV 0 1, pure_neg (pure_applyRep hprfNeg_pure 2 0)⟩)))
    have hrosser_bound : formulaBound rosserPsi ≤ 1 :=
      bound_neg (bound_ex (bound_conj ((bound_cutV 0).trans (by omega))
        (bound_conj hprf_bound
          (bound_all (bound_imp ((bound_leZV 0 1).trans (by omega))
            (bound_neg ((bound_applyRep hprfNeg_bound 2 0).trans (by omega))))))))
    have hsat_prfNeg : ∀ {M : Type} {mem : M → M → Prop} (hM : ASTModel M mem)
        (qx px yx : M) (ρ : ℕ → M),
        satPure mem (consVal qx (consVal px (consVal yx ρ))) (applyRep prfNeg 2 0) ↔
          satPure mem (consVal qx (consVal yx ρ)) prfNeg := by
      intro M mem hM qx px yx ρ
      rw [applyRep, satPure_ren prfNeg hprfNeg_pure]
      exact satPure_congr (mem := mem) prfNeg 2
        (fun k => consVal qx (consVal px (consVal yx ρ)) (sub2Ren 0 2 k))
        (consVal qx (consVal yx ρ)) hprfNeg_pure hprfNeg_bound (by
          intro k hk; cases k with
          | zero => rfl
          | succ k' => cases k' with | zero => rfl | succ _ => omega)
    obtain ⟨R, hRsent, hRiff⟩ := full_diagonal_lemma rosserPsi hrosser_bound
    refine ⟨R, hRsent, ?_, ?_⟩
    · -- ¬ Provable R
      intro hpR
      obtain ⟨p₀, hp₀⟩ := (checkProof_iff R).mp hpR
      have hnoNeg : ∀ q : ℕ, checkNegProof q (encFormula R) = false := by
        intro q
        cases hq : checkNegProof q (encFormula R)
        · rfl
        · exfalso
          have hpnR : Provable (neg R) :=
            (checkProof_iff (neg R)).mpr ⟨q, by simpa [checkNegProof, cNeg_enc] using hq⟩
          exact su_consistent (Provable.mp hpnR hpR)
      have h1 : Provable (ex (conj (numeral (encFormula R)) rosserPsi)) :=
        prov_iff_mp hRiff hpR
      have h2 : Provable (neg (ex (conj (numeral (encFormula R)) rosserPsi))) := by
        apply ast_complete _ (pure_neg (pure_ex (pure_conj (pure_numeral _) hrosser_pure)))
        intro M mem hM ρ hex
        rw [satPure_ex] at hex
        obtain ⟨yx, hyx⟩ := hex
        rw [satPure_conj, sat_numeral hM] at hyx
        rcases hyx with ⟨hyx_num, hnot⟩
        apply hnot
        rw [satPure_ex]
        obtain ⟨px, hpx⟩ := exists_isNum hM p₀
        refine ⟨px, ?_⟩
        rw [satPure_conj, sat_cutV hM, satPure_conj]
        refine ⟨cut_of_isNum hM hpx,
          (hprf_spec M mem hM p₀ (encFormula R) px yx ρ hpx hyx_num).mpr hp₀, ?_⟩
        intro qx hle hsat_neg
        rw [sat_leZV hM] at hle
        obtain ⟨q, _, hqx⟩ := leZ_bound hpx hle
        rw [hsat_prfNeg hM] at hsat_neg
        have ht := (hprfNeg_spec M mem hM q (encFormula R) qx yx ρ hqx hyx_num).mp hsat_neg
        rw [hnoNeg q] at ht; cases ht
      exact su_consistent (Provable.mp h2 h1)
    · -- ¬ Provable (neg R)
      intro hpnR
      obtain ⟨q₀, hq₀⟩ := (checkProof_iff (neg R)).mp hpnR
      have hnoPos : ∀ p : ℕ, checkProof p (encFormula R) = false := by
        intro p
        cases hp : checkProof p (encFormula R)
        · rfl
        · exfalso
          have hpR : Provable R := (checkProof_iff R).mpr ⟨p, hp⟩
          exact su_consistent (Provable.mp hpnR hpR)
      have h1 : Provable (neg (ex (conj (numeral (encFormula R)) rosserPsi))) :=
        prov_iff_neg_mp hRiff hpnR
      have h2 : Provable (ex (conj (numeral (encFormula R)) rosserPsi)) := by
        apply ast_complete _ (pure_ex (pure_conj (pure_numeral _) hrosser_pure))
        intro M mem hM ρ
        rw [satPure_ex]
        obtain ⟨yx, hyx⟩ := exists_isNum hM (encFormula R)
        refine ⟨yx, ?_⟩
        rw [satPure_conj, sat_numeral hM]
        refine ⟨hyx, fun hex => ?_⟩
        rw [satPure_ex] at hex
        obtain ⟨px, hpx⟩ := hex
        rw [satPure_conj, sat_cutV hM, satPure_conj] at hpx
        rcases hpx with ⟨hcut, hprf_px, hno_q⟩
        obtain ⟨q₀x, hq₀x⟩ := exists_isNum hM q₀
        rcases cut_total hM hcut hq₀x with hlt | hle
        · obtain ⟨p, _, hp_num⟩ := ltZ_bound hq₀x hlt
          have ht := (hprf_spec M mem hM p (encFormula R) px yx ρ hp_num hyx).mp hprf_px
          rw [hnoPos p] at ht; cases ht
        · apply hno_q q₀x ((sat_leZV hM _ _ _).mpr hle)
          rw [hsat_prfNeg hM]
          exact (hprfNeg_spec M mem hM q₀ (encFormula R) q₀x yx ρ hq₀x hyx).mpr
            (by simpa [checkNegProof, cNeg_enc] using hq₀)
      exact su_consistent (Provable.mp h1 h2)
  exact ⟨encFormula, checkProof, prf, encFormula_injective, primrec_checkProof, hprf_bound,
    fun φ _ => checkProof_iff φ,
    fun p φ _ h => hrep_true p φ h,
    fun p φ _ h => hrep_false p φ h,
    fun φ _ h => hsigma1 φ h,
    full_diagonal_lemma, hgodel, hrosser⟩

end MO233424Finale

theorem OMA.solution : type_of% @OMA.S_mo_233424.main :=
  ⟨MO233424Proof.su_consistent, MO233424Proof.su_omega_consistent, MO233424Finale.su_godel_rosser⟩
