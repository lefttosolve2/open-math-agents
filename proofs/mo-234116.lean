import OMAStatements.S_mo_234116
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Mo234116Proof

open FirstOrder FirstOrder.Language OMA.S_mo_234116

/-! ## Section 1: Simultaneous substitution, soundness, and Hilbert calculus combinators -/

def mapTermFin {m n : ℕ} (g : Fin m → Fin n) (t : arithLang.Term (Empty ⊕ Fin m)) :
    arithLang.Term (Empty ⊕ Fin n) :=
  t.relabel (Sum.map id g)

def liftFin {m n : ℕ} (g : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (g i).castSucc)

def mapBFFin : ∀ {m n : ℕ}, (Fin m → Fin n) →
    arithLang.BoundedFormula Empty m → arithLang.BoundedFormula Empty n
  | _, _, _, .falsum => .falsum
  | _, _, g, .equal t₁ t₂ => .equal (mapTermFin g t₁) (mapTermFin g t₂)
  | _, _, _, .rel r _ => nomatch r
  | _, _, g, .imp φ ψ => .imp (mapBFFin g φ) (mapBFFin g ψ)
  | _, _, g, .all φ => .all (mapBFFin (liftFin g) φ)

def simTerm {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n))
    (t : arithLang.Term (Empty ⊕ Fin m)) : arithLang.Term (Empty ⊕ Fin n) :=
  t.subst (Sum.elim Empty.elim f)

def liftSim {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n)) :
    Fin (m + 1) → arithLang.Term (Empty ⊕ Fin (n + 1)) :=
  Fin.lastCases (bvar (Fin.last n)) (fun i => weakenTerm (f i))

def simBF : ∀ {m n : ℕ}, (Fin m → arithLang.Term (Empty ⊕ Fin n)) →
    arithLang.BoundedFormula Empty m → arithLang.BoundedFormula Empty n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (simTerm f t₁) (simTerm f t₂)
  | _, _, _, .rel r _ => nomatch r
  | _, _, f, .imp φ ψ => .imp (simBF f φ) (simBF f ψ)
  | _, _, f, .all φ => .all (simBF (liftSim f) φ)

lemma simBF_bdEqual {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n))
    (s t : arithLang.Term (Empty ⊕ Fin m)) :
    simBF f (s.bdEqual t) = (simTerm f s).bdEqual (simTerm f t) := rfl

lemma simTerm_bvar {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n)) (i : Fin m) :
    simTerm f (bvar i) = f i := rfl

def subAtFun {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n)) :
    Fin (n + 1) → arithLang.Term (Empty ⊕ Fin n) :=
  fun i =>
    if hlt : i.val < k.val then
      bvar ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k.isLt)⟩
    else if hgt : k.val < i.val then
      bvar ⟨i.val - 1,
        Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) i.isLt⟩
    else
      u

lemma substTermAt_eq_sim {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n))
    (t : arithLang.Term (Empty ⊕ Fin (n + 1))) :
    substTermAt k u t = simTerm (subAtFun k u) t := by
  unfold substTermAt simTerm subAtFun bvar
  congr 1; funext v; cases v with
  | inl e => exact nomatch e
  | inr _ => rfl

lemma liftSim_subAtFun {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n)) :
    liftSim (subAtFun k u) = subAtFun k.castSucc (weakenTerm u) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [liftSim, Fin.lastCases_last, subAtFun, Fin.val_last, Fin.val_castSucc]
    rw [dif_neg (by omega), dif_pos (by omega)]; rfl
  · simp only [liftSim, Fin.lastCases_castSucc, subAtFun, Fin.val_castSucc]
    by_cases hlt : j.val < k.val
    · rw [dif_pos hlt, dif_pos hlt]; rfl
    · rw [dif_neg hlt, dif_neg hlt]
      by_cases hgt : k.val < j.val
      · rw [dif_pos hgt, dif_pos hgt]; rfl
      · rw [dif_neg hgt, dif_neg hgt]

lemma substFormulaAt_eq_sim : ∀ {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)),
    substFormulaAt k u φ = simBF (subAtFun k u) φ
  | _, _, _, .falsum => by simp [substFormulaAt, simBF]
  | _, k, u, .equal t₁ t₂ => by simp [substFormulaAt, simBF, substTermAt_eq_sim]
  | _, _, _, .rel r _ => nomatch r
  | _, k, u, .imp φ ψ => by
    simp [substFormulaAt, simBF, substFormulaAt_eq_sim k u φ, substFormulaAt_eq_sim k u ψ]
  | _, k, u, .all φ => by
    simp [substFormulaAt, simBF, substFormulaAt_eq_sim k.castSucc (weakenTerm u) φ,
      liftSim_subAtFun]

lemma substLast_eq_sim {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1))
    (u : arithLang.Term (Empty ⊕ Fin n)) :
    substLast φ u = simBF (Fin.lastCases u bvar) φ := by
  unfold substLast
  rw [substFormulaAt_eq_sim]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [subAtFun]

lemma mapTermFin_eq_sim {m n : ℕ} (g : Fin m → Fin n) (t : arithLang.Term (Empty ⊕ Fin m)) :
    mapTermFin g t = simTerm (fun i => bvar (g i)) t := by
  induction t with
  | var v => cases v with | inl e => exact nomatch e | inr _ => rfl
  | func f _ ih => exact congrArg (Term.func f) (funext ih)

lemma mapBFFin_eq_sim {m n : ℕ} (g : Fin m → Fin n) (φ : arithLang.BoundedFormula Empty m) :
    mapBFFin g φ = simBF (fun i => bvar (g i)) φ := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ => simp [mapBFFin, simBF, mapTermFin_eq_sim]
  | rel r _ => exact nomatch r
  | imp φ ψ ihφ ihψ => simp [mapBFFin, simBF, ihφ, ihψ]
  | all φ ih =>
    simp only [mapBFFin, simBF, ih (liftFin g)]
    refine congrArg BoundedFormula.all (congrArg (simBF · φ) (funext fun i => ?_))
    exact Fin.lastCases (by simp [liftFin, liftSim]) (fun _ => by simp [liftFin, liftSim]; rfl) i

lemma weakenTerm_eq_sim {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    weakenTerm t = simTerm (fun i => bvar i.castSucc) t :=
  mapTermFin_eq_sim Fin.castSucc t

lemma simTerm_id {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) : simTerm bvar t = t := by
  induction t with
  | var v => cases v with | inl e => exact nomatch e | inr _ => rfl
  | func f _ ih => exact congrArg (Term.func f) (funext ih)

lemma simBF_id {n : ℕ} (φ : arithLang.BoundedFormula Empty n) : simBF bvar φ = φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [simBF, simTerm_id]
  | rel r _ => exact nomatch r
  | imp φ ψ ihφ ihψ => simp [simBF, ihφ, ihψ]
  | @all k φ ih =>
    have hl : liftSim (bvar (n := k)) = bvar (n := k + 1) :=
      funext fun i => Fin.lastCases (by simp [liftSim]) (fun _ => by simp [liftSim]; rfl) i
    simp [simBF, hl, ih]

lemma simTerm_comp {a b c : ℕ} (f₂ : Fin b → arithLang.Term (Empty ⊕ Fin c))
    (f₁ : Fin a → arithLang.Term (Empty ⊕ Fin b)) (t : arithLang.Term (Empty ⊕ Fin a)) :
    simTerm f₂ (simTerm f₁ t) = simTerm (fun i => simTerm f₂ (f₁ i)) t := by
  induction t with
  | var v => cases v with | inl e => exact nomatch e | inr _ => rfl
  | func f _ ih => exact congrArg (Term.func f) (funext ih)

lemma liftSim_comp {a b c : ℕ} (f₂ : Fin b → arithLang.Term (Empty ⊕ Fin c))
    (f₁ : Fin a → arithLang.Term (Empty ⊕ Fin b)) :
    (fun i => simTerm (liftSim f₂) (liftSim f₁ i)) =
      liftSim (fun i => simTerm f₂ (f₁ i)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftSim, simTerm_bvar]
  · simp only [liftSim, Fin.lastCases_castSucc, weakenTerm_eq_sim, simTerm_comp]
    refine congrArg (simTerm · (f₁ j)) (funext fun k => ?_)
    rw [simTerm_bvar, liftSim, Fin.lastCases_castSucc, weakenTerm_eq_sim]

lemma simBF_comp {a b c : ℕ} (f₂ : Fin b → arithLang.Term (Empty ⊕ Fin c))
    (f₁ : Fin a → arithLang.Term (Empty ⊕ Fin b)) (φ : arithLang.BoundedFormula Empty a) :
    simBF f₂ (simBF f₁ φ) = simBF (fun i => simTerm f₂ (f₁ i)) φ := by
  induction φ generalizing b c with
  | falsum => rfl
  | equal t₁ t₂ => simp [simBF, simTerm_comp]
  | rel r _ => exact nomatch r
  | imp φ ψ ihφ ihψ => simp [simBF, ihφ, ihψ]
  | all φ ih => simp [simBF, ih, liftSim_comp]

lemma liftFormulaAt_eq_sim : ∀ {n : ℕ} (k : ℕ), k ≤ n →
    ∀ (φ : arithLang.BoundedFormula Empty n),
    liftFormulaAt k φ = simBF (fun i => bvar (liftFinAt k i)) φ
  | _, _, _, .falsum => by simp [liftFormulaAt, simBF]
  | _, k, _, .equal t₁ t₂ => by
    simp only [liftFormulaAt, simBF]
    rw [← mapTermFin_eq_sim (liftFinAt k) t₁, ← mapTermFin_eq_sim (liftFinAt k) t₂]; rfl
  | _, _, _, .rel r _ => nomatch r
  | _, k, hk, .imp φ ψ => by
    simp [liftFormulaAt, simBF, liftFormulaAt_eq_sim k hk φ, liftFormulaAt_eq_sim k hk ψ]
  | n, k, hk, .all φ => by
    simp only [liftFormulaAt, simBF, liftFormulaAt_eq_sim k (Nat.le_succ_of_le hk) φ]
    refine congrArg BoundedFormula.all (congrArg (simBF · φ) (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [liftFinAt, Fin.val_last, show ¬ n < k by omega, ite_false, liftSim,
        Fin.lastCases_last]; rfl
    · simp only [liftFinAt, Fin.val_castSucc, liftSim, Fin.lastCases_castSucc]
      split_ifs <;> rfl

lemma weakenFormula_eq_sim {n : ℕ} (φ : arithLang.BoundedFormula Empty n) :
    weakenFormula φ = simBF (fun i => bvar i.castSucc) φ := by
  unfold weakenFormula
  rw [liftFormulaAt_eq_sim n le_rfl]
  exact congrArg (simBF · φ) (funext fun i => by simp [liftFinAt, i.isLt])

lemma embedSentence_eq_sim : ∀ (n : ℕ) (σ : arithLang.Sentence),
    embedSentence n σ = simBF Fin.elim0 σ
  | 0, σ => by
    have hf : (Fin.elim0 : Fin 0 → arithLang.Term (Empty ⊕ Fin 0)) = bvar :=
      funext fun i => Fin.elim0 i
    rw [embedSentence, hf, simBF_id]
  | n + 1, σ => by
    simp only [embedSentence, weakenFormula_eq_sim, embedSentence_eq_sim n σ, simBF_comp]
    congr 1; funext i; exact Fin.elim0 i

lemma simTerm_zero {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n)) :
    simTerm f zeroTerm = zeroTerm := by
  simp only [simTerm, zeroTerm, Term.subst]
  congr 1; funext i; exact Fin.elim0 i

lemma simTerm_numeral {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n)) :
    ∀ a : ℕ, simTerm f (numeral a) = numeral a
  | 0 => simTerm_zero f
  | a + 1 => congrArg succTerm (simTerm_numeral f a)

lemma weakenTerm_zero {n : ℕ} :
    weakenTerm (zeroTerm : arithLang.Term (Empty ⊕ Fin n)) = zeroTerm := by
  rw [weakenTerm_eq_sim, simTerm_zero]

lemma weakenTerm_numeral {n : ℕ} (a : ℕ) : weakenTerm (n := n) (numeral a) = numeral a := by
  rw [weakenTerm_eq_sim, simTerm_numeral]

lemma mapBFFin_substLast {m n : ℕ} (g : Fin m → Fin n)
    (φ : arithLang.BoundedFormula Empty (m + 1)) (u : arithLang.Term (Empty ⊕ Fin m)) :
    mapBFFin g (substLast φ u) = substLast (mapBFFin (liftFin g) φ) (mapTermFin g u) := by
  simp only [mapBFFin_eq_sim, substLast_eq_sim, mapTermFin_eq_sim, simBF_comp]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [liftFin, simTerm_bvar]

lemma Provable_mapFin {T : arithLang.Theory} {m : ℕ}
    {φ : arithLang.BoundedFormula Empty m} (hp : Provable T φ) :
    ∀ {n : ℕ} (g : Fin m → Fin n), Provable T (mapBFFin g φ) := by
  induction hp with
  | @hyp k σ hmem =>
    intro n g
    have heq : mapBFFin g (embedSentence k σ) = embedSentence n σ := by
      simp only [mapBFFin_eq_sim, embedSentence_eq_sim, simBF_comp]
      congr 1; funext i; exact Fin.elim0 i
    rw [heq]; exact .hyp hmem
  | ax1 φ ψ => intro _ g; exact .ax1 (mapBFFin g φ) (mapBFFin g ψ)
  | ax2 φ ψ χ => intro _ g; exact .ax2 (mapBFFin g φ) (mapBFFin g ψ) (mapBFFin g χ)
  | ax3 φ => intro _ g; exact .ax3 (mapBFFin g φ)
  | ax4 φ u =>
    intro _ g; simp only [mapBFFin, mapBFFin_substLast]
    exact .ax4 (mapBFFin (liftFin g) φ) (mapTermFin g u)
  | ax5 φ ψ => intro _ g; exact .ax5 (mapBFFin (liftFin g) φ) (mapBFFin (liftFin g) ψ)
  | ax6 φ =>
    intro n g
    have heq : mapBFFin (liftFin g) (weakenFormula φ) = weakenFormula (mapBFFin g φ) := by
      simp only [mapBFFin_eq_sim, weakenFormula_eq_sim, simBF_comp]
      congr 1; funext i
      change bvar (liftFin g i.castSucc) = bvar (g i).castSucc
      rw [liftFin, Fin.lastCases_castSucc]
    simp only [mapBFFin, heq]; exact .ax6 (mapBFFin g φ)
  | eqRefl t => intro _ g; exact .eqRefl (mapTermFin g t)
  | eqSubst φ t₁ t₂ =>
    intro _ g; simp only [mapBFFin, mapBFFin_substLast]
    exact .eqSubst (mapBFFin (liftFin g) φ) (mapTermFin g t₁) (mapTermFin g t₂)
  | mp _ _ ih1 ih2 => intro _ g; exact .mp (ih1 g) (ih2 g)
  | gen _ ih => intro _ g; exact .gen (ih (liftFin g))

lemma Provable_weaken {T : arithLang.Theory} {n : ℕ}
    {φ : arithLang.BoundedFormula Empty n} (hp : Provable T φ) :
    Provable T (weakenFormula φ) := by
  have heq : weakenFormula φ = mapBFFin Fin.castSucc φ := by
    rw [weakenFormula_eq_sim, mapBFFin_eq_sim]
  rw [heq]; exact Provable_mapFin hp Fin.castSucc

lemma realize_simTerm {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n))
    (t : arithLang.Term (Empty ⊕ Fin m)) (xs : Fin n → ℕ) :
    (simTerm f t).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (fun i => (f i).realize (Sum.elim Empty.elim xs))) := by
  unfold simTerm
  rw [Term.realize_subst]
  congr 1; funext v; cases v with | inl e => exact nomatch e | inr _ => rfl

lemma realize_weakenTerm {n : ℕ} (u : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) (a : ℕ) :
    (weakenTerm u).realize (Sum.elim Empty.elim (Fin.snoc xs a)) =
      u.realize (Sum.elim Empty.elim xs) := by
  rw [weakenTerm_eq_sim, realize_simTerm]
  congr 1; funext v; cases v with | inl e => exact nomatch e | inr _ => simp [bvar, Fin.snoc]

lemma realize_simBF {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty m) (xs : Fin n → ℕ) :
    (simBF f φ).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (fun i => (f i).realize (Sum.elim Empty.elim xs)) := by
  induction φ generalizing n with
  | falsum => exact iff_of_false id id
  | equal t₁ t₂ =>
    change (simTerm f t₁).realize _ = (simTerm f t₂).realize _ ↔ t₁.realize _ = t₂.realize _
    rw [realize_simTerm, realize_simTerm]
  | rel r _ => exact nomatch r
  | imp φ ψ ihφ ihψ => simp [simBF, ihφ, ihψ]
  | all φ ih =>
    simp only [simBF, BoundedFormula.realize_all]
    refine forall_congr' fun a => ?_
    rw [ih (liftSim f) (Fin.snoc xs a)]
    have hf : (fun i => (liftSim f i).realize (Sum.elim Empty.elim (Fin.snoc xs a))) =
        Fin.snoc (fun i => (f i).realize (Sum.elim Empty.elim xs)) a := by
      funext i; refine Fin.lastCases ?_ (fun _ => ?_) i
      · simp [liftSim, bvar, Fin.snoc]
      · simp [liftSim, realize_weakenTerm, Fin.snoc]
    rw [hf]

lemma realize_substLast {n : ℕ} (φ : arithLang.BoundedFormula Empty (n + 1))
    (u : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (substLast φ u).Realize Empty.elim xs ↔
      φ.Realize Empty.elim (Fin.snoc xs (u.realize (Sum.elim Empty.elim xs))) := by
  rw [substLast_eq_sim, realize_simBF]
  have hf : (fun i : Fin (n + 1) =>
      (Fin.lastCases (motive := fun _ => arithLang.Term (Empty ⊕ Fin n)) u bvar i).realize
        (Sum.elim Empty.elim xs)) =
      Fin.snoc xs (u.realize (Sum.elim Empty.elim xs)) := by
    funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [bvar, Fin.snoc]
  rw [hf]

lemma provable_sound {T : arithLang.Theory} (hT : ∀ σ ∈ T, Sentence.Realize ℕ σ)
    {n : ℕ} {φ : arithLang.BoundedFormula Empty n} (hp : Provable T φ) :
    ∀ xs : Fin n → ℕ, φ.Realize Empty.elim xs := by
  induction hp with
  | hyp hmem =>
    intro xs
    rw [embedSentence_eq_sim, realize_simBF]
    have h0 := hT _ hmem
    rw [Sentence.Realize, Formula.Realize] at h0
    convert h0
  | ax1 _ _ => intro _ h1 _; exact h1
  | ax2 _ _ _ => intro _ h1 h2 h3; exact (h1 h3) (h2 h3)
  | ax3 _ => intro _ h; by_contra hna; exact h hna
  | ax4 _ _ => intro xs hall; rw [realize_substLast]; exact hall _
  | ax5 _ _ => intro _ h1 h2 a; exact h1 a (h2 a)
  | ax6 _ =>
    intro xs hφ a
    rw [weakenFormula_eq_sim, realize_simBF]
    convert hφ using 1
    funext i; simp [bvar, Fin.snoc]
  | eqRefl _ => intro _; rfl
  | eqSubst _ t₁ t₂ =>
    intro xs heq h1
    have heq' : t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := heq
    rw [realize_substLast] at h1 ⊢; rwa [← heq']
  | mp _ _ ih1 ih2 => intro xs; exact ih1 xs (ih2 xs)
  | gen _ ih => intro xs a; exact ih (Fin.snoc xs a)

lemma consistent_of_models {T : arithLang.Theory} (hT : ∀ σ ∈ T, Sentence.Realize ℕ σ) :
    IsConsistent T :=
  fun hbot => provable_sound hT hbot default

lemma Provable_mono {T T' : arithLang.Theory} (hsub : T ⊆ T') {n : ℕ}
    {φ : arithLang.BoundedFormula Empty n} (hp : Provable T φ) : Provable T' φ := by
  induction hp with
  | hyp h => exact .hyp (hsub h)
  | ax1 φ ψ => exact .ax1 φ ψ
  | ax2 φ ψ χ => exact .ax2 φ ψ χ
  | ax3 φ => exact .ax3 φ
  | ax4 φ u => exact .ax4 φ u
  | ax5 φ ψ => exact .ax5 φ ψ
  | ax6 φ => exact .ax6 φ
  | eqRefl t => exact .eqRefl t
  | eqSubst φ t₁ t₂ => exact .eqSubst φ t₁ t₂
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

section PropCalc
variable {T : arithLang.Theory} {n : ℕ}

abbrev bnot (φ : arithLang.BoundedFormula Empty n) : arithLang.BoundedFormula Empty n :=
  φ.imp .falsum

lemma pId (φ : arithLang.BoundedFormula Empty n) : Provable T (φ.imp φ) :=
  .mp (.mp (.ax2 φ (φ.imp φ) φ) (.ax1 φ (φ.imp φ))) (.ax1 φ φ)

lemma pWeaken {φ : arithLang.BoundedFormula Empty n} (ψ : arithLang.BoundedFormula Empty n)
    (h : Provable T φ) : Provable T (ψ.imp φ) :=
  .mp (.ax1 φ ψ) h

lemma pTrans {φ ψ χ : arithLang.BoundedFormula Empty n}
    (h1 : Provable T (φ.imp ψ)) (h2 : Provable T (ψ.imp χ)) : Provable T (φ.imp χ) :=
  .mp (.mp (.ax2 φ ψ χ) (pWeaken φ h2)) h1

lemma pMp2 {φ ψ χ : arithLang.BoundedFormula Empty n}
    (h1 : Provable T (φ.imp (ψ.imp χ))) (h2 : Provable T (φ.imp ψ)) :
    Provable T (φ.imp χ) :=
  .mp (.mp (.ax2 φ ψ χ) h1) h2

lemma pSwap {φ ψ χ : arithLang.BoundedFormula Empty n}
    (h : Provable T (φ.imp (ψ.imp χ))) : Provable T (ψ.imp (φ.imp χ)) :=
  .mp (.mp (.ax2 ψ (φ.imp ψ) (φ.imp χ)) (pWeaken ψ (.mp (.ax2 φ ψ χ) h))) (.ax1 ψ φ)

lemma pImpRight {α φ ψ : arithLang.BoundedFormula Empty n}
    (h : Provable T (φ.imp ψ)) : Provable T ((α.imp φ).imp (α.imp ψ)) :=
  .mp (.ax2 α φ ψ) (pWeaken α h)

lemma pExfalso (φ : arithLang.BoundedFormula Empty n) :
    Provable T (BoundedFormula.falsum.imp φ) :=
  pTrans (.ax1 .falsum (bnot φ)) (.ax3 φ)

lemma pDni (φ : arithLang.BoundedFormula Empty n) : Provable T (φ.imp (bnot (bnot φ))) :=
  pSwap (pId (bnot φ))

lemma pContrapos {φ ψ : arithLang.BoundedFormula Empty n}
    (h : Provable T (φ.imp ψ)) : Provable T ((bnot ψ).imp (bnot φ)) :=
  pSwap (pTrans h (pDni ψ))

lemma pCases {φ ψ : arithLang.BoundedFormula Empty n}
    (ht : Provable T (φ.imp ψ)) (hf : Provable T ((bnot φ).imp ψ)) : Provable T ψ :=
  .mp (.ax3 ψ) (pMp2 (pContrapos hf) (pContrapos ht))

lemma pAllImp {φ ψ : arithLang.BoundedFormula Empty (n + 1)}
    (h : Provable T (φ.imp ψ)) : Provable T (φ.all.imp ψ.all) :=
  .mp (.ax5 φ ψ) (.gen h)

lemma pAllElim {φ : arithLang.BoundedFormula Empty (n + 1)}
    (u : arithLang.Term (Empty ⊕ Fin n)) (h : Provable T φ.all) :
    Provable T (substLast φ u) :=
  .mp (.ax4 φ u) h

lemma pAllBody {φ : arithLang.BoundedFormula Empty (n + 1)} (h : Provable T φ.all) :
    Provable T φ := by
  have hm : Provable T (mapBFFin (liftFin (Fin.castSucc : Fin n → Fin (n + 1))) φ).all :=
    Provable_mapFin h Fin.castSucc
  have ha := pAllElim (bvar (Fin.last n)) hm
  have heq : substLast (mapBFFin (liftFin (Fin.castSucc : Fin n → Fin (n + 1))) φ)
      (bvar (Fin.last n)) = φ := by
    rw [substLast_eq_sim, mapBFFin_eq_sim, simBF_comp]
    have hf : (fun i : Fin (n + 1) =>
        simTerm (Fin.lastCases (bvar (Fin.last n)) bvar)
          (bvar (liftFin (Fin.castSucc : Fin n → Fin (n + 1)) i))) = bvar := by
      funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [liftFin, simTerm_bvar]
    rw [hf, simBF_id]
  exact heq ▸ ha

lemma pExIntro (φ : arithLang.BoundedFormula Empty (n + 1))
    (u : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((substLast φ u).imp (bdEx φ)) := by
  have h4 := Provable.ax4 (T := T) (bnot φ) u
  have hs : substLast (bnot φ) u = bnot (substLast φ u) := by
    simp only [substLast_eq_sim, bnot, simBF]
  rw [hs] at h4
  exact pTrans (pDni (substLast φ u)) (pContrapos h4)

lemma pExElim {φ : arithLang.BoundedFormula Empty (n + 1)}
    {ψ : arithLang.BoundedFormula Empty n}
    (h : Provable T (φ.imp (weakenFormula ψ))) :
    Provable T ((bdEx φ).imp ψ) := by
  have hw : weakenFormula (bnot ψ) = bnot (weakenFormula ψ) := by
    simp only [weakenFormula_eq_sim, bnot, simBF]
  exact pTrans (pContrapos (pTrans (.ax6 (bnot ψ)) (pAllImp (hw ▸ pContrapos h)))) (.ax3 ψ)

lemma simTerm_weaken {m k : ℕ} (u : arithLang.Term (Empty ⊕ Fin m))
    (t : arithLang.Term (Empty ⊕ Fin k)) (f : Fin k → arithLang.Term (Empty ⊕ Fin m)) :
    simTerm (Fin.lastCases u f) (weakenTerm t) = simTerm f t := by
  rw [weakenTerm_eq_sim, simTerm_comp]
  congr 1; funext i; simp [simTerm_bvar]

lemma simTerm_weaken_id {m : ℕ} (u t : arithLang.Term (Empty ⊕ Fin m)) :
    simTerm (Fin.lastCases u bvar) (weakenTerm t) = t := by
  rw [simTerm_weaken, simTerm_id]

lemma simTerm_succ {m k : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin k))
    (t : arithLang.Term (Empty ⊕ Fin m)) :
    simTerm f (succTerm t) = succTerm (simTerm f t) := rfl

lemma simTerm_add {m k : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin k))
    (s t : arithLang.Term (Empty ⊕ Fin m)) :
    simTerm f (addTerm s t) = addTerm (simTerm f s) (simTerm f t) := by
  simp only [simTerm, addTerm, Term.subst]
  congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j

lemma simTerm_mul {m k : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin k))
    (s t : arithLang.Term (Empty ⊕ Fin m)) :
    simTerm f (mulTerm s t) = mulTerm (simTerm f s) (simTerm f t) := by
  simp only [simTerm, mulTerm, Term.subst]
  congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j

lemma pEqSymm (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((t₁.bdEqual t₂).imp (t₂.bdEqual t₁)) := by
  let φ : arithLang.BoundedFormula Empty (n + 1) :=
    (bvar (Fin.last n)).bdEqual (weakenTerm t₁)
  have hax := Provable.eqSubst (T := T) φ t₁ t₂
  simp only [φ, substLast_eq_sim, simBF_bdEqual, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hax
  exact .mp (pSwap hax) (.eqRefl t₁)

lemma pEqTransImp (t₁ t₂ t₃ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((t₁.bdEqual t₂).imp ((t₂.bdEqual t₃).imp (t₁.bdEqual t₃))) := by
  let φ : arithLang.BoundedFormula Empty (n + 1) :=
    (weakenTerm t₁).bdEqual (bvar (Fin.last n))
  have hax := Provable.eqSubst (T := T) φ t₂ t₃
  simp only [φ, substLast_eq_sim, simBF_bdEqual, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hax
  exact pSwap hax

lemma pEqTrans {t₁ t₂ t₃ : arithLang.Term (Empty ⊕ Fin n)}
    (h1 : Provable T (t₁.bdEqual t₂)) (h2 : Provable T (t₂.bdEqual t₃)) :
    Provable T (t₁.bdEqual t₃) :=
  .mp (.mp (pEqTransImp t₁ t₂ t₃) h1) h2

lemma pCongSucc {t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)}
    (h : Provable T (t₁.bdEqual t₂)) : Provable T ((succTerm t₁).bdEqual (succTerm t₂)) := by
  let φ : arithLang.BoundedFormula Empty (n + 1) :=
    (succTerm (weakenTerm t₁)).bdEqual (succTerm (bvar (Fin.last n)))
  have hax := Provable.eqSubst (T := T) φ t₁ t₂
  simp only [φ, substLast_eq_sim, simBF_bdEqual, simTerm_succ, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hax
  exact .mp (.mp hax h) (.eqRefl (succTerm t₁))

lemma pCongAddRightImp (s t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((t₁.bdEqual t₂).imp ((addTerm s t₁).bdEqual (addTerm s t₂))) := by
  let φ : arithLang.BoundedFormula Empty (n + 1) :=
    (addTerm (weakenTerm s) (weakenTerm t₁)).bdEqual (addTerm (weakenTerm s) (bvar (Fin.last n)))
  have hax := Provable.eqSubst (T := T) φ t₁ t₂
  simp only [φ, substLast_eq_sim, simBF_bdEqual, simTerm_add, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hax
  exact .mp (pSwap hax) (.eqRefl (addTerm s t₁))

lemma pCongAddLeftImp (t₁ t₂ s : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((t₁.bdEqual t₂).imp ((addTerm t₁ s).bdEqual (addTerm t₂ s))) := by
  let φ : arithLang.BoundedFormula Empty (n + 1) :=
    (addTerm (weakenTerm t₁) (weakenTerm s)).bdEqual (addTerm (bvar (Fin.last n)) (weakenTerm s))
  have hax := Provable.eqSubst (T := T) φ t₁ t₂
  simp only [φ, substLast_eq_sim, simBF_bdEqual, simTerm_add, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hax
  exact .mp (pSwap hax) (.eqRefl (addTerm t₁ s))

lemma pCongAdd {s₁ s₂ t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)}
    (hs : Provable T (s₁.bdEqual s₂)) (ht : Provable T (t₁.bdEqual t₂)) :
    Provable T ((addTerm s₁ t₁).bdEqual (addTerm s₂ t₂)) :=
  pEqTrans (.mp (pCongAddLeftImp s₁ s₂ t₁) hs) (.mp (pCongAddRightImp s₂ t₁ t₂) ht)

lemma pCongMul {s₁ s₂ t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)}
    (hs : Provable T (s₁.bdEqual s₂)) (ht : Provable T (t₁.bdEqual t₂)) :
    Provable T ((mulTerm s₁ t₁).bdEqual (mulTerm s₂ t₂)) := by
  let φL : arithLang.BoundedFormula Empty (n + 1) :=
    (mulTerm (weakenTerm s₁) (weakenTerm t₁)).bdEqual (mulTerm (bvar (Fin.last n)) (weakenTerm t₁))
  have hL := Provable.eqSubst (T := T) φL s₁ s₂
  simp only [φL, substLast_eq_sim, simBF_bdEqual, simTerm_mul, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hL
  let φR : arithLang.BoundedFormula Empty (n + 1) :=
    (mulTerm (weakenTerm s₂) (weakenTerm t₁)).bdEqual (mulTerm (weakenTerm s₂) (bvar (Fin.last n)))
  have hR := Provable.eqSubst (T := T) φR t₁ t₂
  simp only [φR, substLast_eq_sim, simBF_bdEqual, simTerm_mul, simTerm_bvar, Fin.lastCases_last,
    simTerm_weaken_id] at hR
  exact pEqTrans (.mp (.mp hL hs) (.eqRefl _)) (.mp (.mp hR ht) (.eqRefl _))

end PropCalc

/-! ## Section 2: Robinson arithmetic `Q` and `Δ₀`-completeness -/

lemma models_robinsonQ : ∀ σ ∈ robinsonQ, Sentence.Realize ℕ σ := by
  intro σ hσ
  simp only [robinsonQ, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro x h; change x + 1 = 0 at h; omega
  · intro _ _ h; exact Nat.succ.inj h
  · intro x hx hall
    have hne : x ≠ 0 := fun h0 => hx h0
    exact hall (x - 1) (show x = (x - 1) + 1 by omega)
  · intro x; change x + 0 = x; omega
  · intro x y; change x + (y + 1) = (x + y) + 1; omega
  · intro x; change x * 0 = 0; omega
  · intro x y; exact Nat.mul_succ x y

lemma realize_numeral {α : Type} (v : α → ℕ) :
    ∀ a : ℕ, (numeral a : arithLang.Term α).realize v = a
  | 0 => rfl
  | a + 1 => congrArg (· + 1) (realize_numeral v a)

lemma pHyp {T : arithLang.Theory} {σ : arithLang.Sentence} (h : σ ∈ T) : Derives T σ :=
  Provable.hyp (n := 0) h

lemma pAllElim1 {T : arithLang.Theory} {n : ℕ} {φ : arithLang.BoundedFormula Empty 1}
    (h : Provable T φ.all) (t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T (simBF (fun _ => t) φ) := by
  have hm : Provable T (mapBFFin (liftFin (Fin.elim0 : Fin 0 → Fin n)) φ).all :=
    Provable_mapFin h Fin.elim0
  have ha := pAllElim t hm
  have heq : substLast (mapBFFin (liftFin (Fin.elim0 : Fin 0 → Fin n)) φ) t =
      simBF (fun _ => t) φ := by
    rw [substLast_eq_sim, mapBFFin_eq_sim, simBF_comp]
    congr 1; funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
    change Fin.lastCases t bvar (Fin.last n) = t; rw [Fin.lastCases_last]
  exact heq ▸ ha

lemma pAllElim2 {T : arithLang.Theory} {n : ℕ} {φ : arithLang.BoundedFormula Empty 2}
    (h : Provable T φ.all.all) (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T (simBF (Fin.cases t₁ (fun _ => t₂)) φ) := by
  have h1 := pAllElim1 h t₁
  change Provable T (simBF (liftSim (fun _ => t₁)) φ).all at h1
  have h2 := pAllElim t₂ h1
  rw [substLast_eq_sim, simBF_comp] at h2
  convert h2 using 1
  congr 1; funext i
  rcases i with ⟨_ | _, hi⟩
  · exact (simTerm_weaken_id t₂ t₁).symm
  · have hi1 : (⟨_, hi⟩ : Fin 2) = Fin.last 1 := Fin.ext (by simp; omega)
    rw [hi1]
    have hc : Fin.cases (motive := fun _ => arithLang.Term (Empty ⊕ Fin n))
        t₁ (fun _ => t₂) (Fin.last 1) = t₂ := rfl
    rw [hc, liftSim, Fin.lastCases_last, simTerm_bvar, Fin.lastCases_last]

lemma q1Inst {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ (bnot ((succTerm t).bdEqual zeroTerm)) := by
  have h := pAllElim1 (pHyp (T := robinsonQ) (σ := qAx1) (by simp [robinsonQ])) t
  simpa [simBF, simBF_bdEqual, simTerm_succ, simTerm_zero, simTerm_bvar] using h

lemma q2Inst {n : ℕ} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ (((succTerm t₁).bdEqual (succTerm t₂)).imp (t₁.bdEqual t₂)) := by
  have h := pAllElim2 (pHyp (T := robinsonQ) (σ := qAx2) (by simp [robinsonQ])) t₁ t₂
  have h1 : Fin.cases (motive := fun _ => arithLang.Term (Empty ⊕ Fin n))
      t₁ (fun _ => t₂) (1 : Fin 2) = t₂ := rfl
  simpa [simBF, simBF_bdEqual, simTerm_succ, simTerm_bvar, h1] using h

lemma q3Inst {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ
      ((bnot (t.bdEqual zeroTerm)).imp
        (bdEx ((weakenTerm t).bdEqual (succTerm (bvar (Fin.last n)))))) := by
  have h := pAllElim1 (pHyp (T := robinsonQ) (σ := qAx3) (by simp [robinsonQ])) t
  have h0 : liftSim (fun _ : Fin 1 => t) (0 : Fin 2) = weakenTerm t := rfl
  have h1 : liftSim (fun _ : Fin 1 => t) (1 : Fin 2) = bvar (Fin.last n) := rfl
  simpa [simBF, simBF_bdEqual, bdEx, simTerm_succ, simTerm_zero, simTerm_bvar, h0, h1] using h

lemma q4Inst {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ ((addTerm t zeroTerm).bdEqual t) := by
  have h := pAllElim1 (pHyp (T := robinsonQ) (σ := qAx4) (by simp [robinsonQ])) t
  simpa [simBF, simBF_bdEqual, simTerm_add, simTerm_zero, simTerm_bvar] using h

lemma q5Inst {n : ℕ} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ ((addTerm t₁ (succTerm t₂)).bdEqual (succTerm (addTerm t₁ t₂))) := by
  have h := pAllElim2 (pHyp (T := robinsonQ) (σ := qAx5) (by simp [robinsonQ])) t₁ t₂
  have h1 : Fin.cases (motive := fun _ => arithLang.Term (Empty ⊕ Fin n))
      t₁ (fun _ => t₂) (1 : Fin 2) = t₂ := rfl
  simpa [simBF, simBF_bdEqual, simTerm_add, simTerm_succ, simTerm_bvar, h1] using h

lemma q6Inst {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ ((mulTerm t zeroTerm).bdEqual zeroTerm) := by
  have h := pAllElim1 (pHyp (T := robinsonQ) (σ := qAx6) (by simp [robinsonQ])) t
  simpa [simBF, simBF_bdEqual, simTerm_mul, simTerm_zero, simTerm_bvar] using h

lemma q7Inst {n : ℕ} (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable robinsonQ ((mulTerm t₁ (succTerm t₂)).bdEqual (addTerm (mulTerm t₁ t₂) t₁)) := by
  have h := pAllElim2 (pHyp (T := robinsonQ) (σ := qAx7) (by simp [robinsonQ])) t₁ t₂
  have h1 : Fin.cases (motive := fun _ => arithLang.Term (Empty ⊕ Fin n))
      t₁ (fun _ => t₂) (1 : Fin 2) = t₂ := rfl
  simpa [simBF, simBF_bdEqual, simTerm_mul, simTerm_add, simTerm_succ, simTerm_bvar, h1] using h

lemma qNumAdd {n : ℕ} (a : ℕ) : ∀ b : ℕ,
    Provable robinsonQ
      ((addTerm (numeral (α := Empty ⊕ Fin n) a) (numeral b)).bdEqual (numeral (a + b)))
  | 0 => q4Inst (numeral a)
  | b + 1 => pEqTrans (q5Inst (numeral a) (numeral b)) (pCongSucc (qNumAdd a b))

lemma qNumMul {n : ℕ} (a : ℕ) : ∀ b : ℕ,
    Provable robinsonQ
      ((mulTerm (numeral (α := Empty ⊕ Fin n) a) (numeral b)).bdEqual (numeral (a * b)))
  | 0 => q6Inst (numeral a)
  | b + 1 =>
    pEqTrans (q7Inst (numeral a) (numeral b))
      (pEqTrans (pCongAdd (qNumMul a b) (.eqRefl (numeral a))) (qNumAdd (a * b) a))

lemma qNumNe {n : ℕ} : ∀ {a b : ℕ}, a ≠ b →
    Provable robinsonQ (bnot ((numeral (α := Empty ⊕ Fin n) a).bdEqual (numeral b)))
  | 0, 0, h => absurd rfl h
  | a + 1, 0, _ => q1Inst (numeral a)
  | 0, b + 1, _ => pTrans (pEqSymm zeroTerm (numeral (b + 1))) (q1Inst (numeral b))
  | a + 1, b + 1, h => pTrans (q2Inst (numeral a) (numeral b)) (qNumNe (by omega))

/-- Bounded inequality `s ≤ t`, formalized as `∃ z, z + s = t`. -/
def leBF {n : ℕ} (s t : arithLang.Term (Empty ⊕ Fin n)) :
    arithLang.BoundedFormula Empty n :=
  bdEx ((addTerm (bvar (Fin.last n)) (weakenTerm s)).bdEqual (weakenTerm t))

lemma simBF_leBF {m n : ℕ} (f : Fin m → arithLang.Term (Empty ⊕ Fin n))
    (s t : arithLang.Term (Empty ⊕ Fin m)) :
    simBF f (leBF s t) = leBF (simTerm f s) (simTerm f t) := by
  have hw : ∀ w, simTerm (liftSim f) (weakenTerm w) = weakenTerm (simTerm f w) := fun w => by
    simp only [weakenTerm_eq_sim, simTerm_comp]
    refine congrArg (simTerm · w) (funext fun i => ?_)
    rw [simTerm_bvar, liftSim, Fin.lastCases_castSucc, weakenTerm_eq_sim]
  simp only [leBF, bdEx, simBF, simBF_bdEqual, simTerm_add, hw, simTerm_bvar, liftSim,
    Fin.lastCases_last]

lemma weakenFormula_leBF {n : ℕ} (s t : arithLang.Term (Empty ⊕ Fin n)) :
    weakenFormula (leBF s t) = leBF (weakenTerm s) (weakenTerm t) := by
  rw [weakenFormula_eq_sim, simBF_leBF, ← weakenTerm_eq_sim, ← weakenTerm_eq_sim]

lemma realize_leBF {n : ℕ} (s t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    (leBF s t).Realize Empty.elim xs ↔
      s.realize (Sum.elim Empty.elim xs) ≤ t.realize (Sum.elim Empty.elim xs) := by
  have hbot : ∀ {k : ℕ} (ys : Fin k → ℕ),
      (BoundedFormula.falsum : arithLang.BoundedFormula Empty k).Realize Empty.elim ys ↔ False :=
    fun _ => iff_of_false id False.elim
  simp only [leBF, bdEx, BoundedFormula.realize_imp, hbot,
    BoundedFormula.realize_all, imp_false, not_forall, not_not, BoundedFormula.realize_bdEqual]
  have hadd : ∀ a : ℕ,
      (addTerm (bvar (Fin.last n)) (weakenTerm s)).realize
        (Sum.elim Empty.elim (Fin.snoc xs a)) =
      a + s.realize (Sum.elim Empty.elim xs) := fun a => by
    change (Fin.snoc (α := fun _ => ℕ) xs a) (Fin.last n) +
      (weakenTerm s).realize (Sum.elim Empty.elim (Fin.snoc xs a)) = _
    rw [Fin.snoc_last, realize_weakenTerm]
  simp only [hadd, realize_weakenTerm]
  exact ⟨fun ⟨_, hz⟩ => by omega,
    fun _ => ⟨t.realize (Sum.elim Empty.elim xs) - s.realize (Sum.elim Empty.elim xs), by omega⟩⟩

lemma pLeIntro {T : arithLang.Theory} {n : ℕ} (z s t : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T (((addTerm z s).bdEqual t).imp (leBF s t)) := by
  let body : arithLang.BoundedFormula Empty (n + 1) :=
    (addTerm (bvar (Fin.last n)) (weakenTerm s)).bdEqual (weakenTerm t)
  have hi := pExIntro (T := T) body z
  have hs : substLast body z = (addTerm z s).bdEqual t := by
    simp only [body, substLast_eq_sim, simBF_bdEqual, simTerm_add, simTerm_bvar,
      Fin.lastCases_last, simTerm_weaken_id]
  rwa [hs] at hi

lemma qNumLe {a b : ℕ} (h : a ≤ b) :
    Derives robinsonQ (leBF (numeral a) (numeral b)) := by
  have hadd := qNumAdd (n := 0) (b - a) a
  rw [Nat.sub_add_cancel h] at hadd
  exact .mp (pLeIntro (numeral (b - a)) (numeral a) (numeral b)) hadd

lemma pEqSubst1 {T : arithLang.Theory} {n : ℕ} (ψ : arithLang.BoundedFormula Empty 1)
    (t₁ t₂ : arithLang.Term (Empty ⊕ Fin n)) :
    Provable T ((t₁.bdEqual t₂).imp ((simBF (fun _ => t₁) ψ).imp (simBF (fun _ => t₂) ψ))) := by
  let ψ' : arithLang.BoundedFormula Empty (n + 1) := simBF (fun _ => bvar (Fin.last n)) ψ
  have hax := Provable.eqSubst (T := T) ψ' t₁ t₂
  have hs : ∀ u, substLast ψ' u = simBF (fun _ => u) ψ := fun u => by
    simp only [ψ', substLast_eq_sim, simBF_comp]
    congr 1; funext i; simp [simTerm_bvar]
  rwa [hs t₁, hs t₂] at hax

lemma qBAll : ∀ (b : ℕ) (ψ : arithLang.BoundedFormula Empty 1),
    (∀ a ≤ b, Derives robinsonQ (simBF (fun _ => numeral a) ψ)) →
    Provable robinsonQ (((leBF (bvar 0) (numeral b)).imp ψ).all)
  | 0, ψ, h => by
    apply Provable.gen
    let x : arithLang.Term (Empty ⊕ Fin 1) := bvar 0
    have h0 : Provable robinsonQ
        (simBF (fun _ => (zeroTerm : arithLang.Term (Empty ⊕ Fin 1))) ψ) := by
      have hc := Provable_weaken (h 0 le_rfl)
      rw [weakenFormula_eq_sim, simBF_comp] at hc
      simpa [numeral, simTerm_zero] using hc
    have hpsi_x : simBF (fun _ => x) ψ = ψ := by
      have hf : (fun _ : Fin 1 => x) = bvar := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hf, simBF_id]
    have hcase0 : Provable robinsonQ ((x.bdEqual zeroTerm).imp ((leBF x zeroTerm).imp ψ)) := by
      have he := pEqSubst1 (T := robinsonQ) ψ zeroTerm x
      rw [hpsi_x] at he
      exact pTrans (pTrans (pEqSymm x zeroTerm) (.mp (pSwap he) h0)) (.ax1 ψ _)
    have hin3 : Provable robinsonQ
        (((bvar (0 : Fin 3)).bdEqual (succTerm (bvar 1))).imp
          (((addTerm (bvar 2) (bvar 0)).bdEqual zeroTerm).imp .falsum)) := by
      let x3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 0
      let y3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 1
      let z3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 2
      have h1 := pTrans (pCongAddRightImp (T := robinsonQ) z3 x3 (succTerm y3)) (pEqSymm _ _)
      have h2 := Provable.mp (pEqSymm _ _) (q5Inst z3 y3)
      have h3 := pTrans h1 (.mp (pEqTransImp _ _ _) h2)
      exact pTrans (pTrans h3 (pEqTransImp _ _ zeroTerm)) (pImpRight (q1Inst (addTerm z3 y3)))
    have hin2 : Provable robinsonQ
        (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
          (weakenFormula ((leBF x zeroTerm).imp ψ))) := by
      have hin3' : Provable robinsonQ
          (((addTerm (bvar (Fin.last 2)) (weakenTerm (bvar (0 : Fin 2)))).bdEqual
            (weakenTerm zeroTerm)).imp
            (weakenFormula (bnot ((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1)))))) := by
        rw [weakenFormula_eq_sim, weakenTerm_zero]
        exact pSwap (by simpa [weakenTerm_eq_sim, simBF, simBF_bdEqual, simTerm_succ,
          simTerm_bvar] using hin3)
      have h2 : Provable robinsonQ
          (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
            ((leBF (bvar (0 : Fin 2)) zeroTerm).imp (weakenFormula ψ))) :=
        pTrans (pSwap (pExElim hin3')) (pImpRight (pExfalso _))
      have hcl : weakenFormula ((leBF x zeroTerm).imp ψ) =
          (leBF (bvar (0 : Fin 2)) zeroTerm).imp (weakenFormula ψ) := by
        change (weakenFormula (leBF x zeroTerm)).imp (weakenFormula ψ) = _
        rw [weakenFormula_leBF, weakenTerm_zero]; rfl
      rwa [hcl]
    exact pCases hcase0 (pTrans (q3Inst x) (pExElim hin2))
  | b + 1, ψ, h => by
    apply Provable.gen
    let x : arithLang.Term (Empty ⊕ Fin 1) := bvar 0
    have h0 : Provable robinsonQ
        (simBF (fun _ => (zeroTerm : arithLang.Term (Empty ⊕ Fin 1))) ψ) := by
      have hc := Provable_weaken (h 0 (Nat.zero_le _))
      rw [weakenFormula_eq_sim, simBF_comp] at hc
      simpa [numeral, simTerm_zero] using hc
    have hpsi_x : simBF (fun _ => x) ψ = ψ := by
      have hf : (fun _ : Fin 1 => x) = bvar := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hf, simBF_id]
    have hcase0 : Provable robinsonQ
        ((x.bdEqual zeroTerm).imp ((leBF x (numeral (b + 1))).imp ψ)) := by
      have he := pEqSubst1 (T := robinsonQ) ψ zeroTerm x
      rw [hpsi_x] at he
      exact pTrans (pTrans (pEqSymm x zeroTerm) (.mp (pSwap he) h0)) (.ax1 ψ _)
    let ψS : arithLang.BoundedFormula Empty 1 := simBF (fun _ => succTerm (bvar 0)) ψ
    have hih := qBAll b ψS fun a ha => by
      simp only [ψS, simBF_comp, simTerm_succ]
      exact h (a + 1) (Nat.succ_le_succ ha)
    have hin3 : Provable robinsonQ
        (((bvar (0 : Fin 3)).bdEqual (succTerm (bvar 1))).imp
          (((addTerm (bvar 2) (bvar 0)).bdEqual (numeral (b + 1))).imp
            (weakenFormula (leBF (bvar (1 : Fin 2)) (numeral b))))) := by
      let x3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 0
      let y3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 1
      let z3 : arithLang.Term (Empty ⊕ Fin 3) := bvar 2
      have h1 := pTrans (pCongAddRightImp (T := robinsonQ) z3 x3 (succTerm y3)) (pEqSymm _ _)
      have h2 := Provable.mp (pEqSymm _ _) (q5Inst z3 y3)
      have h3 := pTrans h1 (.mp (pEqTransImp _ _ _) h2)
      have h4 := pTrans (pTrans h3 (pEqTransImp _ _ (succTerm (numeral b))))
        (pImpRight (pTrans (q2Inst (addTerm z3 y3) (numeral b)) (pLeIntro z3 y3 (numeral b))))
      have hcl : weakenFormula (leBF (bvar (1 : Fin 2)) (numeral b)) = leBF y3 (numeral b) := by
        rw [weakenFormula_leBF, weakenTerm_numeral]; rfl
      rwa [hcl]
    have hle_imp : Provable robinsonQ
        (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
          ((leBF (bvar (0 : Fin 2)) (numeral (b + 1))).imp (leBF (bvar 1) (numeral b)))) := by
      have hin3' : Provable robinsonQ
          (((addTerm (bvar (2 : Fin 3)) (bvar 0)).bdEqual (numeral (b + 1))).imp
            (weakenFormula (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
              (leBF (bvar 1) (numeral b))))) := by
        have hw : weakenFormula (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
            (leBF (bvar 1) (numeral b))) =
            ((bvar (0 : Fin 3)).bdEqual (succTerm (bvar 1))).imp
              (weakenFormula (leBF (bvar (1 : Fin 2)) (numeral b))) := rfl
        rw [hw]; exact pSwap hin3
      have he := pSwap (pExElim hin3')
      have hbd : leBF (bvar (0 : Fin 2)) (numeral (b + 1)) =
          bdEx ((addTerm (bvar (2 : Fin 3)) (bvar 0)).bdEqual (numeral (b + 1))) := by
        simp only [leBF, weakenTerm_numeral]; rfl
      rwa [hbd]
    have hih2 : Provable robinsonQ
        ((leBF (bvar (1 : Fin 2)) (numeral b)).imp (simBF (fun _ => succTerm (bvar 1)) ψ)) := by
      have ha := pAllElim1 hih (bvar (1 : Fin 2))
      simpa [ψS, simBF, simBF_leBF, simTerm_numeral, simBF_comp, simTerm_succ, simTerm_bvar]
        using ha
    have heqψ : Provable robinsonQ
        (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
          ((simBF (fun _ => succTerm (bvar 1)) ψ).imp (weakenFormula ψ))) := by
      have he := pTrans (T := robinsonQ) (pEqSymm (bvar (0 : Fin 2)) (succTerm (bvar 1)))
        (pEqSubst1 ψ (succTerm (bvar 1)) (bvar 0))
      have hc : weakenFormula ψ = simBF (fun _ => bvar (0 : Fin 2)) ψ := by
        rw [weakenFormula_eq_sim]; congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
      rwa [hc]
    have hstep : Provable robinsonQ
        (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
          (weakenFormula ((leBF x (numeral (b + 1))).imp ψ))) := by
      have h1 := pTrans hle_imp (pImpRight hih2)
      have h2 := pMp2 (pTrans heqψ (pTrans (.ax1 _ _) (.ax2 _ _ _))) h1
      have hcl : weakenFormula ((leBF x (numeral (b + 1))).imp ψ) =
          (leBF (bvar (0 : Fin 2)) (numeral (b + 1))).imp (weakenFormula ψ) := by
        change (weakenFormula (leBF x (numeral (b + 1)))).imp (weakenFormula ψ) = _
        rw [weakenFormula_leBF, weakenTerm_numeral]; rfl
      rwa [hcl]
    exact pCases hcase0 (pTrans (q3Inst x) (pExElim hstep))

/-! ### `Δ₀` terms and formulas and their exact `ℕ`-semantics and `Q`-completeness -/

inductive DTerm : ℕ → Type
  | var {n : ℕ} : Fin n → DTerm n
  | const {n : ℕ} : ℕ → DTerm n
  | succ {n : ℕ} : DTerm n → DTerm n
  | add {n : ℕ} : DTerm n → DTerm n → DTerm n
  | mul {n : ℕ} : DTerm n → DTerm n → DTerm n

def DTerm.eval {n : ℕ} : DTerm n → (Fin n → ℕ) → ℕ
  | .var i, env => env i
  | .const k, _ => k
  | .succ t, env => t.eval env + 1
  | .add t₁ t₂, env => t₁.eval env + t₂.eval env
  | .mul t₁ t₂, env => t₁.eval env * t₂.eval env

def DTerm.toTerm {n : ℕ} : DTerm n → arithLang.Term (Empty ⊕ Fin n)
  | .var i => bvar i
  | .const k => numeral k
  | .succ t => succTerm t.toTerm
  | .add t₁ t₂ => addTerm t₁.toTerm t₂.toTerm
  | .mul t₁ t₂ => mulTerm t₁.toTerm t₂.toTerm

lemma DTerm.realize_toTerm {n : ℕ} (t : DTerm n) (env : Fin n → ℕ) :
    t.toTerm.realize (Sum.elim Empty.elim env) = t.eval env := by
  induction t with
  | var _ => rfl
  | const k => exact realize_numeral _ k
  | succ _ ih => exact congrArg (· + 1) ih
  | add s t ih1 ih2 =>
    change s.toTerm.realize _ + t.toTerm.realize _ = s.eval env + t.eval env; rw [ih1, ih2]
  | mul s t ih1 ih2 =>
    change s.toTerm.realize _ * t.toTerm.realize _ = s.eval env * t.eval env; rw [ih1, ih2]

def numEnv {n : ℕ} (env : Fin n → ℕ) : Fin n → arithLang.Term (Empty ⊕ Fin 0) :=
  fun i => numeral (env i)

lemma qDTermEval {n : ℕ} (t : DTerm n) (env : Fin n → ℕ) :
    Derives robinsonQ ((simTerm (numEnv env) t.toTerm).bdEqual (numeral (t.eval env))) := by
  induction t with
  | var i => exact .eqRefl (numeral (env i))
  | const k => rw [DTerm.toTerm, simTerm_numeral]; exact .eqRefl (numeral k)
  | succ _ ih => exact pCongSucc ih
  | add _ _ ihs iht =>
    rw [DTerm.toTerm, simTerm_add]; exact pEqTrans (pCongAdd ihs iht) (qNumAdd _ _)
  | mul _ _ ihs iht =>
    rw [DTerm.toTerm, simTerm_mul]; exact pEqTrans (pCongMul ihs iht) (qNumMul _ _)

inductive D0 : ℕ → Type
  | falsum {n : ℕ} : D0 n
  | eq {n : ℕ} : DTerm n → DTerm n → D0 n
  | imp {n : ℕ} : D0 n → D0 n → D0 n
  | bAll {n : ℕ} : DTerm n → D0 (n + 1) → D0 n

def D0.eval : ∀ {n : ℕ}, D0 n → (Fin n → ℕ) → Bool
  | _, .falsum, _ => false
  | _, .eq s t, env => decide (s.eval env = t.eval env)
  | _, .imp φ ψ, env => (!φ.eval env) || ψ.eval env
  | _, .bAll b φ, env =>
    (List.range (b.eval env + 1)).all (fun a => φ.eval (Fin.snoc env a))

def D0.toBF : ∀ {n : ℕ}, D0 n → arithLang.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .eq s t => s.toTerm.bdEqual t.toTerm
  | _, .imp φ ψ => φ.toBF.imp ψ.toBF
  | n, .bAll b φ => ((leBF (bvar (Fin.last n)) (weakenTerm b.toTerm)).imp φ.toBF).all

lemma D0.realize_toBF {n : ℕ} (φ : D0 n) (env : Fin n → ℕ) :
    φ.toBF.Realize Empty.elim env ↔ φ.eval env = true := by
  induction φ with
  | falsum => exact iff_of_false id (by simp [D0.eval])
  | eq s t => simp [D0.toBF, D0.eval, DTerm.realize_toTerm]
  | imp φ ψ ihφ ihψ =>
    simp only [D0.toBF, D0.eval, BoundedFormula.realize_imp, ihφ, ihψ]
    cases φ.eval env <;> cases ψ.eval env <;> simp
  | bAll b φ ih =>
    simp only [D0.toBF, D0.eval, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_leBF, bvar, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_weakenTerm,
      DTerm.realize_toTerm, List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
    exact forall_congr' fun a => imp_congr_right fun _ => ih (Fin.snoc env a)

lemma D0.qComplete : ∀ {n : ℕ} (φ : D0 n) (env : Fin n → ℕ),
    (φ.eval env = true → Derives robinsonQ (simBF (numEnv env) φ.toBF)) ∧
    (φ.eval env = false → Derives robinsonQ (bnot (simBF (numEnv env) φ.toBF)))
  | _, .falsum, _ => by
    refine ⟨fun h => ?_, fun _ => pId .falsum⟩; simp [D0.eval] at h
  | _, .eq s t, env => by
    simp only [D0.eval, D0.toBF, decide_eq_true_eq, decide_eq_false_iff_not]
    have hs := qDTermEval s env
    have ht := qDTermEval t env
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · rw [heq] at hs; exact pEqTrans hs (.mp (pEqSymm _ _) ht)
    · have h1 := pTrans (.mp (pEqTransImp _ _ _) (.mp (pEqSymm _ _) hs))
        (.mp (pSwap (pEqTransImp _ _ _)) ht)
      exact pTrans h1 (qNumNe hne)
  | _, .imp φ ψ, env => by
    simp only [D0.eval, D0.toBF, simBF]
    obtain ⟨ihφt, ihφf⟩ := φ.qComplete env
    obtain ⟨ihψt, ihψf⟩ := ψ.qComplete env
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hφ : φ.eval env
      · exact pTrans (ihφf hφ) (pExfalso _)
      · rw [hφ] at h; exact pWeaken _ (ihψt (by simpa using h))
    · have hφ : φ.eval env = true := by cases hx : φ.eval env <;> simp_all
      have hψ : ψ.eval env = false := by cases hx : ψ.eval env <;> simp_all
      exact pTrans (.mp (pSwap (pId _)) (ihφt hφ)) (ihψf hψ)
  | _, .bAll b φ, env => by
    simp only [D0.eval, D0.toBF, simBF, simBF_leBF]
    have hbw : simTerm (liftSim (numEnv env)) (weakenTerm b.toTerm) =
        weakenTerm (simTerm (numEnv env) b.toTerm) := by
      simp only [weakenTerm_eq_sim, simTerm_comp]
      congr 1; funext i; simp [liftSim, weakenTerm_eq_sim, simTerm_bvar]
    have hbl : simTerm (liftSim (numEnv env)) (bvar (Fin.last _)) = bvar (0 : Fin 1) := by
      simp [simTerm_bvar, liftSim]
    rw [hbw, hbl]
    let ψ1 : arithLang.BoundedFormula Empty 1 := simBF (liftSim (numEnv env)) φ.toBF
    have hsub1 : ∀ a : ℕ, simBF (fun _ => numeral a) ψ1 =
        simBF (numEnv (Fin.snoc env a)) φ.toBF := fun a => by
      simp only [ψ1, simBF_comp]
      congr 1; funext i; refine Fin.lastCases ?_ (fun _ => ?_) i
      · simp [liftSim, numEnv, simTerm_bvar, Fin.snoc]
      · simp [liftSim, numEnv, weakenTerm_numeral, simTerm_numeral, Fin.snoc]
    have hb := qDTermEval b env
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
      have hall := qBAll (b.eval env) ψ1 fun a ha => by
        rw [hsub1 a]; exact (φ.qComplete (Fin.snoc env a)).1 (h a ha)
      let tr : arithLang.BoundedFormula Empty 2 := leBF (bvar 0) (bvar 1)
      have hax := Provable.eqSubst (T := robinsonQ) tr
        (weakenTerm (simTerm (numEnv env) b.toTerm)) (numeral (b.eval env))
      have hs1 : substLast tr (weakenTerm (simTerm (numEnv env) b.toTerm)) =
          leBF (bvar 0) (weakenTerm (simTerm (numEnv env) b.toTerm)) := by
        rw [substLast_eq_sim, simBF_leBF]; rfl
      have hs2 : substLast tr (numeral (b.eval env)) = leBF (bvar 0) (numeral (b.eval env)) := by
        rw [substLast_eq_sim, simBF_leBF]; rfl
      rw [hs1, hs2] at hax
      have hb1 : Provable robinsonQ
          ((weakenTerm (simTerm (numEnv env) b.toTerm)).bdEqual (numeral (b.eval env))) := by
        have hc := Provable_weaken hb
        simpa [weakenFormula_eq_sim, simBF_bdEqual, weakenTerm_eq_sim, simTerm_numeral] using hc
      exact .gen (pTrans (.mp hax hb1) (pAllBody hall))
    · simp only [List.all_eq_false, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true] at h
      obtain ⟨a, ha, hfa⟩ := h
      have hna : Derives robinsonQ (bnot (simBF (fun _ => numeral a) ψ1)) := by
        rw [hsub1 a]; exact (φ.qComplete (Fin.snoc env a)).2 hfa
      have hlea : Derives robinsonQ (leBF (numeral a) (simTerm (numEnv env) b.toTerm)) := by
        have he := pEqSubst1 (T := robinsonQ) (leBF (numeral a) (bvar 0))
          (numeral (b.eval env)) (simTerm (numEnv env) b.toTerm)
        simp only [simBF_leBF, simTerm_numeral] at he
        exact .mp (.mp he (.mp (pEqSymm _ _) hb)) (qNumLe ha)
      have hinst : Provable robinsonQ
          ((((leBF (bvar 0) (weakenTerm (simTerm (numEnv env) b.toTerm))).imp ψ1).all).imp
            ((leBF (numeral a) (simTerm (numEnv env) b.toTerm)).imp
              (simBF (fun _ => numeral a) ψ1))) := by
        have h4' : Provable robinsonQ
            ((((leBF (bvar 0) (weakenTerm (simTerm (numEnv env) b.toTerm))).imp ψ1).all).imp
              ((leBF (simTerm (Fin.lastCases (numeral a) bvar) (bvar 0))
                (simTerm (Fin.lastCases (numeral a) bvar)
                  (weakenTerm (simTerm (numEnv env) b.toTerm)))).imp
                (simBF (Fin.lastCases (numeral a) bvar) ψ1))) := by
          simpa [substLast_eq_sim, simBF, simBF_leBF] using
            Provable.ax4 (T := robinsonQ)
              ((leBF (bvar 0) (weakenTerm (simTerm (numEnv env) b.toTerm))).imp ψ1) (numeral a)
        rw [simTerm_weaken_id] at h4'
        have hf1 : (Fin.lastCases (numeral (α := Empty ⊕ Fin 0) a) bvar :
            Fin 1 → arithLang.Term (Empty ⊕ Fin 0)) = fun _ => numeral a :=
          funext fun i => by
            have hi : i = Fin.last 0 := Fin.ext (by omega)
            rw [hi, Fin.lastCases_last]
        simpa [hf1, simTerm_bvar] using h4'
      exact pTrans (pTrans hinst (.mp (pSwap (pId _)) hlea)) hna

/-! ## Section 3: Gödel's `β`-function and `Σ₁`-representability of `Nat.Partrec.Code` -/

def DTerm.mapVar {m n : ℕ} (g : Fin m → Fin n) : DTerm m → DTerm n
  | .var i => .var (g i)
  | .const k => .const k
  | .succ t => .succ (t.mapVar g)
  | .add s t => .add (s.mapVar g) (t.mapVar g)
  | .mul s t => .mul (s.mapVar g) (t.mapVar g)

lemma DTerm.eval_mapVar {m n : ℕ} (g : Fin m → Fin n) (t : DTerm m) (env : Fin n → ℕ) :
    (t.mapVar g).eval env = t.eval (env ∘ g) := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | succ _ ih => simp [DTerm.mapVar, DTerm.eval, ih]
  | add _ _ ih1 ih2 => simp [DTerm.mapVar, DTerm.eval, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [DTerm.mapVar, DTerm.eval, ih1, ih2]

def DTerm.wk {n : ℕ} (t : DTerm n) : DTerm (n + 1) := t.mapVar Fin.castSucc

lemma DTerm.eval_wk {n : ℕ} (t : DTerm n) (env : Fin n → ℕ) (a : ℕ) :
    t.wk.eval (Fin.snoc env a) = t.eval env := by
  rw [DTerm.wk, DTerm.eval_mapVar]
  congr 1; funext i; simp [Fin.snoc]

def D0.not {n : ℕ} (φ : D0 n) : D0 n := .imp φ .falsum
def D0.and {n : ℕ} (φ ψ : D0 n) : D0 n := .not (.imp φ (.not ψ))
def D0.or {n : ℕ} (φ ψ : D0 n) : D0 n := .imp (.not φ) ψ
def D0.bEx {n : ℕ} (b : DTerm n) (φ : D0 (n + 1)) : D0 n := .not (.bAll b (.not φ))
def D0.le {n : ℕ} (s t : DTerm n) : D0 n :=
  .bEx t (.eq (.add (.var (Fin.last n)) s.wk) t.wk)
def D0.lt {n : ℕ} (s t : DTerm n) : D0 n := D0.le (.succ s) t

lemma D0.eval_not {n : ℕ} (φ : D0 n) (env : Fin n → ℕ) :
    (D0.not φ).eval env = !φ.eval env := by
  cases h : φ.eval env <;> simp [D0.not, D0.eval, h]

lemma D0.eval_eq_iff {n : ℕ} (s t : DTerm n) (env : Fin n → ℕ) :
    (D0.eq s t).eval env = true ↔ s.eval env = t.eval env := by
  simp [D0.eval]

lemma D0.eval_not_iff {n : ℕ} (φ : D0 n) (env : Fin n → ℕ) :
    (D0.not φ).eval env = true ↔ ¬ φ.eval env = true := by
  simp [D0.eval_not]

lemma D0.eval_imp_iff {n : ℕ} (φ ψ : D0 n) (env : Fin n → ℕ) :
    (D0.imp φ ψ).eval env = true ↔ (φ.eval env = true → ψ.eval env = true) := by
  cases h1 : φ.eval env <;> cases h2 : ψ.eval env <;> simp [D0.eval, h1, h2]

lemma D0.eval_and_iff {n : ℕ} (φ ψ : D0 n) (env : Fin n → ℕ) :
    (D0.and φ ψ).eval env = true ↔ φ.eval env = true ∧ ψ.eval env = true := by
  cases h1 : φ.eval env <;> cases h2 : ψ.eval env <;> simp [D0.and, D0.not, D0.eval, h1, h2]

lemma D0.eval_or_iff {n : ℕ} (φ ψ : D0 n) (env : Fin n → ℕ) :
    (D0.or φ ψ).eval env = true ↔ φ.eval env = true ∨ ψ.eval env = true := by
  cases h1 : φ.eval env <;> cases h2 : ψ.eval env <;> simp [D0.or, D0.not, D0.eval, h1, h2]

lemma D0.eval_bAll_iff {n : ℕ} (b : DTerm n) (φ : D0 (n + 1)) (env : Fin n → ℕ) :
    (D0.bAll b φ).eval env = true ↔
      ∀ a ≤ b.eval env, φ.eval (Fin.snoc env a) = true := by
  simp [D0.eval, Nat.lt_succ_iff]

lemma D0.eval_bEx_iff {n : ℕ} (b : DTerm n) (φ : D0 (n + 1)) (env : Fin n → ℕ) :
    (D0.bEx b φ).eval env = true ↔
      ∃ a ≤ b.eval env, φ.eval (Fin.snoc env a) = true := by
  simp [D0.bEx, D0.eval_not, D0.eval, Nat.lt_succ_iff]

lemma D0.eval_le_iff {n : ℕ} (s t : DTerm n) (env : Fin n → ℕ) :
    (D0.le s t).eval env = true ↔ s.eval env ≤ t.eval env := by
  simp only [D0.le, D0.eval_bEx_iff, D0.eval_eq_iff, DTerm.eval, Fin.snoc_last, DTerm.eval_wk]
  exact ⟨fun ⟨_, _, h⟩ => by omega, fun h => ⟨t.eval env - s.eval env, by omega, by omega⟩⟩

lemma D0.eval_lt_iff {n : ℕ} (s t : DTerm n) (env : Fin n → ℕ) :
    (D0.lt s t).eval env = true ↔ s.eval env < t.eval env := by
  simp only [D0.lt, D0.eval_le_iff, DTerm.eval]; omega

/-- Gödel's `β`-function `β(M, D, i) = M mod (1 + (i + 1) · D)` as a `Δ₀` relation. -/
def d0BetaEq {n : ℕ} (tM tD ti tr : DTerm n) : D0 n :=
  let modT : DTerm n := .succ (.mul (.succ ti) tD)
  .and (.lt tr modT)
    (.bEx tM (.eq tM.wk (.add (.mul (.var (Fin.last n)) modT.wk) tr.wk)))

lemma eval_d0BetaEq {n : ℕ} (tM tD ti tr : DTerm n) (env : Fin n → ℕ) :
    (d0BetaEq tM tD ti tr).eval env = true ↔
      tM.eval env % (1 + (ti.eval env + 1) * tD.eval env) = tr.eval env := by
  set M := tM.eval env
  set d := 1 + (ti.eval env + 1) * tD.eval env
  set r := tr.eval env
  simp only [d0BetaEq, D0.eval_and_iff, D0.eval_lt_iff, D0.eval_bEx_iff, D0.eval_eq_iff,
    DTerm.eval, DTerm.eval_wk, Fin.snoc_last]
  have hd : (ti.eval env + 1) * tD.eval env + 1 = d := by omega
  rw [hd]
  constructor
  · rintro ⟨hr, q, _, hM⟩
    have heq : r + d * q = M := by linarith
    rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro hmod
    have hr : tr.eval env = M % d := hmod.symm
    rw [hr]
    refine ⟨Nat.mod_lt M (by positivity), M / d, Nat.div_le_self M d, ?_⟩
    have := Nat.div_add_mod M d
    linarith

/-- Chinese remainder theorem for finite lists of pairwise coprime moduli. -/
lemma crt_fin : ∀ (k : ℕ) (r m : ℕ → ℕ),
    (∀ i < k, ∀ j < k, i ≠ j → Nat.Coprime (m i) (m j)) →
    ∃ M : ℕ, ∀ i < k, M ≡ r i [MOD m i]
  | 0, _, _, _ => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, r, m, hcop => by
    obtain ⟨M₀, hM₀⟩ := crt_fin k r m (fun i hi j hj hij =>
      hcop i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
    let P : ℕ := (List.range k).foldr (fun i acc => m i * acc) 1
    have hcopP : Nat.Coprime P (m k) := by
      have : ∀ l : List ℕ, (∀ i ∈ l, i < k) →
          Nat.Coprime (l.foldr (fun i acc => m i * acc) 1) (m k) := by
        intro l hl
        induction l with
        | nil => exact Nat.coprime_one_left _
        | cons a tl ih =>
          have ha : a < k := hl a List.mem_cons_self
          exact (hcop a (Nat.lt_succ_of_lt ha) k (Nat.lt_succ_self k) (by omega)).mul_left
            (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
      exact this (List.range k) (fun _ hi => List.mem_range.mp hi)
    have hdvdP : ∀ i < k, m i ∣ P := by
      have haux : ∀ (l : List ℕ) (i : ℕ), i ∈ l →
          m i ∣ l.foldr (fun j acc => m j * acc) 1 := by
        intro l i hmem
        induction l with
        | nil => cases hmem
        | cons a tl ih =>
          rcases List.mem_cons.mp hmem with heq | htl
          · rw [heq]; exact dvd_mul_right (m a) _
          · exact dvd_mul_of_dvd_right (ih htl) (m a)
      exact fun i hi => haux (List.range k) i (List.mem_range.mpr hi)
    let sol := Nat.chineseRemainder hcopP M₀ (r k)
    refine ⟨sol.val, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (sol.property.1.of_dvd (hdvdP i hlt)).trans (hM₀ i hlt)
    · exact sol.property.2

/-- Gödel's `β`-function sequencing lemma: every finite list of natural numbers is encoded by some
pair `(M, D)`. -/
lemma exists_godelBeta (l : List ℕ) :
    ∃ M D : ℕ, ∀ (i : ℕ) (hi : i < l.length), M % (1 + (i + 1) * D) = l[i] := by
  let K : ℕ := l.foldr max l.length + 1
  let D : ℕ := Nat.factorial K
  have hle_max : ∀ (a : ℕ), a ∈ l → a ≤ l.foldr max l.length := by
    have haux : ∀ (xs : List ℕ) (N a : ℕ), a ∈ xs → a ≤ xs.foldr max N := by
      intro xs N a ha
      induction xs with
      | nil => cases ha
      | cons b tl ih =>
        rcases List.mem_cons.mp ha with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact haux l l.length
  have hlen_lt : l.length < K := by
    have haux : ∀ (xs : List ℕ) (N : ℕ), N ≤ xs.foldr max N := by
      intro xs N
      induction xs with
      | nil => exact le_rfl
      | cons c cs ihc => exact ihc.trans (le_max_right c _)
    exact Nat.lt_succ_of_le (haux l l.length)
  let m : ℕ → ℕ := fun i => 1 + (i + 1) * D
  have hcop : ∀ i < l.length, ∀ j < l.length, i ≠ j → Nat.Coprime (m i) (m j) := by
    have hlt : ∀ i j, i < j → j < l.length → Nat.Coprime (m i) (m j) := by
      intro i j hij hj
      by_contra hnc
      have hg1 : Nat.gcd (m i) (m j) ≠ 1 := hnc
      let q := (Nat.gcd (m i) (m j)).minFac
      have hqp : q.Prime := Nat.minFac_prime hg1
      have hqi : q ∣ m i := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hqj : q ∣ m j := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hdiff : m j = m i + (j - i) * D := by
        simp only [m]
        have : j + 1 = (i + 1) + (j - i) := by omega
        rw [this, add_mul]; omega
      rw [hdiff] at hqj
      have hqd : q ∣ (j - i) * D := (Nat.dvd_add_right hqi).mp hqj
      have hqD : q ∣ D := by
        rcases hqp.dvd_mul.mp hqd with hqji | hqD
        · have hqle : q ≤ K := (Nat.le_of_dvd (by omega) hqji).trans (by omega)
          exact Nat.dvd_factorial hqp.pos hqle
        · exact hqD
      have hq1 : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqD (i + 1))).mp hqi
      exact hqp.not_dvd_one hq1
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h1 | h2
    · exact hlt i j h1 hj
    · exact (hlt j i h2 hi).symm
  let r : ℕ → ℕ := fun i => if hi : i < l.length then l[i] else 0
  obtain ⟨M, hM⟩ := crt_fin l.length r m hcop
  refine ⟨M, D, fun i hi => ?_⟩
  have hcong := hM i hi
  simp only [r, dif_pos hi, Nat.ModEq] at hcong
  have hri_lt : l[i] < m i := by
    have h1 : l[i] < K := Nat.lt_succ_of_le (hle_max l[i] (List.getElem_mem hi))
    have h2 : K ≤ D := Nat.self_le_factorial K
    have h3 : D ≤ (i + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos i)
    dsimp [m]; omega
  rw [hcong, Nat.mod_eq_of_lt hri_lt]

/-- Cantor-like pairing `Nat.pair x y = p` as a `Δ₀` relation. -/
def d0PairEq {n : ℕ} (tx ty tp : DTerm n) : D0 n :=
  .or (.and (.lt tx ty) (.eq tp (.add (.mul ty ty) tx)))
      (.and (.le ty tx) (.eq tp (.add (.add (.mul tx tx) tx) ty)))

lemma eval_d0PairEq {n : ℕ} (tx ty tp : DTerm n) (env : Fin n → ℕ) :
    (d0PairEq tx ty tp).eval env = true ↔
      Nat.pair (tx.eval env) (ty.eval env) = tp.eval env := by
  simp only [d0PairEq, D0.eval_or_iff, D0.eval_and_iff, D0.eval_lt_iff, D0.eval_le_iff,
    D0.eval_eq_iff, DTerm.eval, Nat.pair]
  by_cases h : tx.eval env < ty.eval env
  · simp [h, show ¬ ty.eval env ≤ tx.eval env by omega, eq_comm]
  · simp [h, show ty.eval env ≤ tx.eval env by omega, eq_comm]

/-- Nested pair `Nat.pair x (Nat.pair y z) = p` as a `Δ₀` relation. -/
def d0TripleEq {n : ℕ} (tx ty tz tp : DTerm n) : D0 n :=
  .bEx tp (.and (d0PairEq ty.wk tz.wk (.var (Fin.last n)))
                (d0PairEq tx.wk (.var (Fin.last n)) tp.wk))

lemma eval_d0TripleEq {n : ℕ} (tx ty tz tp : DTerm n) (env : Fin n → ℕ) :
    (d0TripleEq tx ty tz tp).eval env = true ↔
      Nat.pair (tx.eval env) (Nat.pair (ty.eval env) (tz.eval env)) = tp.eval env := by
  simp only [d0TripleEq, D0.eval_bEx_iff, D0.eval_and_iff, eval_d0PairEq,
    DTerm.eval_wk, DTerm.eval, Fin.snoc_last]
  constructor
  · rintro ⟨yz, _, rfl, hp⟩; exact hp
  · intro hp
    exact ⟨Nat.pair (ty.eval env) (tz.eval env),
      hp ▸ Nat.right_le_pair (tx.eval env) _, rfl, hp⟩

/-- Canonical Gödel encoding of `Nat.Partrec.Code`. -/
def codeNat : Nat.Partrec.Code → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .pair cf cg => 4 * Nat.pair (codeNat cf) (codeNat cg) + 4
  | .comp cf cg => 4 * Nat.pair (codeNat cf) (codeNat cg) + 6
  | .prec cf cg => 4 * Nat.pair (codeNat cf) (codeNat cg) + 5
  | .rfind' cf => 4 * codeNat cf + 7

lemma codeNat_injective : Function.Injective codeNat := by
  intro c₁
  induction c₁ with
  | zero => intro c₂ h; cases c₂ <;> simp [codeNat] at h; rfl
  | succ => intro c₂ h; cases c₂ <;> simp [codeNat] at h; rfl
  | left => intro c₂ h; cases c₂ <;> simp [codeNat] at h; rfl
  | right => intro c₂ h; cases c₂ <;> simp [codeNat] at h; rfl
  | pair cf cg ihf ihg =>
    intro c₂ h; cases c₂ <;> simp [codeNat] at h <;> try omega
    rw [ihf h.1, ihg h.2]
  | comp cf cg ihf ihg =>
    intro c₂ h; cases c₂ <;> simp [codeNat] at h <;> try omega
    rw [ihf h.1, ihg h.2]
  | prec cf cg ihf ihg =>
    intro c₂ h; cases c₂ <;> simp [codeNat] at h <;> try omega
    rw [ihf h.1, ihg h.2]
  | rfind' cf ihf =>
    intro c₂ h; cases c₂ <;> simp [codeNat] at h <;> try omega
    rw [ihf h]

/-- Inductive big-step evaluation relation for `Nat.Partrec.Code`. -/
inductive EvalRel : Nat.Partrec.Code → ℕ → ℕ → Prop
  | zero (k : ℕ) : EvalRel .zero k 0
  | succ (k : ℕ) : EvalRel .succ k (k + 1)
  | left (k : ℕ) : EvalRel .left k k.unpair.1
  | right (k : ℕ) : EvalRel .right k k.unpair.2
  | pair {cf cg k a b} : EvalRel cf k a → EvalRel cg k b →
      EvalRel (.pair cf cg) k (Nat.pair a b)
  | comp {cf cg k a b} : EvalRel cg k a → EvalRel cf a b →
      EvalRel (.comp cf cg) k b
  | precZero {cf cg a y} : EvalRel cf a y →
      EvalRel (.prec cf cg) (Nat.pair a 0) y
  | precSucc {cf cg a m z y} :
      EvalRel (.prec cf cg) (Nat.pair a m) z →
      EvalRel cg (Nat.pair a (Nat.pair m z)) y →
      EvalRel (.prec cf cg) (Nat.pair a (m + 1)) y
  | rfindZero {cf a m} : EvalRel cf (Nat.pair a m) 0 →
      EvalRel (.rfind' cf) (Nat.pair a m) m
  | rfindSucc {cf a m v r} :
      EvalRel cf (Nat.pair a m) (v + 1) →
      EvalRel (.rfind' cf) (Nat.pair a (m + 1)) r →
      EvalRel (.rfind' cf) (Nat.pair a m) r

lemma evalRel_iff {c : Nat.Partrec.Code} {k x : ℕ} :
    EvalRel c k x ↔ x ∈ c.eval k := by
  constructor
  · intro h
    induction h with
    | zero => exact Part.mem_some 0
    | succ => exact Part.mem_some _
    | left => exact Part.mem_some _
    | right => exact Part.mem_some _
    | pair _ _ ihf ihg =>
      change Nat.pair _ _ ∈ (Part.map Nat.pair _).bind fun f => Part.map f _
      exact Part.mem_bind_iff.mpr ⟨_, Part.mem_map _ ihf, Part.mem_map _ ihg⟩
    | comp _ _ ihg ihf =>
      change _ ∈ Part.bind _ _
      exact Part.mem_bind_iff.mpr ⟨_, ihg, ihf⟩
    | precZero _ ih =>
      simpa [Nat.Partrec.Code.eval, Nat.unpaired] using ih
    | precSucc _ _ ih1 ih2 =>
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair] at ih1 ⊢
      exact Part.mem_bind_iff.mpr ⟨_, ih1, ih2⟩
    | rfindZero _ ih =>
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair]
      refine (Part.mem_map_iff _).mpr ⟨0, Nat.mem_rfind.mpr ⟨?_, fun hj => by omega⟩, by omega⟩
      simpa using ih
    | @rfindSucc cf a m v r _ _ ih1 ih2 =>
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff] at ih2 ⊢
      obtain ⟨d, hd, rfl⟩ := ih2
      obtain ⟨hd0, hdlt⟩ := Nat.mem_rfind.mp hd
      refine ⟨d + 1, Nat.mem_rfind.mpr ⟨?_, ?_⟩, by omega⟩
      · simpa [show d + 1 + m = d + (m + 1) by omega] using hd0
      · intro j hj
        cases j with
        | zero =>
          simp only [zero_add]
          exact (Part.mem_map_iff _).mpr ⟨v + 1, ih1, by simp⟩
        | succ j' =>
          simpa [show j' + 1 + m = j' + (m + 1) by omega] using hdlt (m := j') (by omega)
  · induction c generalizing k x with
    | zero =>
      intro h; have hx : x = 0 := Part.mem_some_iff.mp h; subst hx; exact .zero k
    | succ =>
      intro h; have hx : x = k + 1 := Part.mem_some_iff.mp h; subst hx; exact .succ k
    | left =>
      intro h; have hx : x = k.unpair.1 := Part.mem_some_iff.mp h; subst hx; exact .left k
    | right =>
      intro h; have hx : x = k.unpair.2 := Part.mem_some_iff.mp h; subst hx; exact .right k
    | pair cf cg ihf ihg =>
      intro h
      change x ∈ (Part.map Nat.pair (cf.eval k)).bind (fun f => Part.map f (cg.eval k)) at h
      obtain ⟨_, h1, h2⟩ := Part.mem_bind_iff.mp h
      obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).mp h1
      obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp h2
      exact .pair (ihf ha) (ihg hb)
    | comp cf cg ihf ihg =>
      intro h
      change x ∈ (cg.eval k).bind cf.eval at h
      obtain ⟨a, ha, hb⟩ := Part.mem_bind_iff.mp h
      exact .comp (ihg ha) (ihf hb)
    | prec cf cg ihf ihg =>
      intro h
      obtain ⟨a, m, rfl⟩ : ∃ a m, k = Nat.pair a m :=
        ⟨k.unpair.1, k.unpair.2, (Nat.pair_unpair k).symm⟩
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair] at h
      induction m generalizing x with
      | zero => exact .precZero (ihf h)
      | succ m' ihm =>
        obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.mp h
        exact .precSucc (ihm hz) (ihg hy)
    | rfind' cf ihf =>
      intro h
      obtain ⟨a, m, rfl⟩ : ∃ a m, k = Nat.pair a m :=
        ⟨k.unpair.1, k.unpair.2, (Nat.pair_unpair k).symm⟩
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair] at h
      obtain ⟨d, hd, rfl⟩ := (Part.mem_map_iff _).mp h
      obtain ⟨hd0, hdlt⟩ := Nat.mem_rfind.mp hd
      induction d generalizing m with
      | zero =>
        rw [zero_add] at hd0 ⊢
        obtain ⟨v, hv, hv0⟩ := (Part.mem_map_iff _).mp hd0
        have hvz : v = 0 := of_decide_eq_true hv0
        subst hvz; exact .rfindZero (ihf hv)
      | succ d' ihd =>
        have h0 := hdlt (m := 0) (Nat.succ_pos d')
        rw [zero_add] at h0
        obtain ⟨v, hv, hvn⟩ := (Part.mem_map_iff _).mp h0
        have hne : v ≠ 0 := of_decide_eq_false hvn
        obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hd0' : true ∈ Part.map (fun z => decide (z = 0))
            (cf.eval (Nat.pair a (d' + (m + 1)))) := by
          simpa [show d' + (m + 1) = d' + 1 + m by omega] using hd0
        have hdlt' : ∀ {j : ℕ}, j < d' → false ∈ Part.map (fun z => decide (z = 0))
            (cf.eval (Nat.pair a (j + (m + 1)))) := fun {j} hj => by
          simpa [show j + (m + 1) = j + 1 + m by omega] using hdlt (m := j + 1) (by omega)
        have hmem' : d' ∈ Nat.rfind fun n =>
            Part.map (fun z => decide (z = 0)) (cf.eval (Nat.pair a (n + (m + 1)))) :=
          Nat.mem_rfind.mpr ⟨hd0', hdlt'⟩
        have hrec := ihd (m := m + 1) hmem'
          ((Part.mem_map_iff fun z => z + (m + 1)).mpr ⟨d', hmem', rfl⟩) hd0' hdlt'
        rw [show d' + 1 + m = d' + (m + 1) by omega]
        exact .rfindSucc (ihf hv) hrec

/-- Helper linking `(M, D)` entry at `j < i` to triple `(tc, tk, tx)` inside `D0`. -/
def d0HasEntry {n : ℕ} (tM tD ti tc tk tx : DTerm n) : D0 n :=
  .bEx ti (.and (.lt (.var (Fin.last n)) ti.wk)
    (.bEx tM.wk (.and (d0BetaEq tM.wk.wk tD.wk.wk (.var (Fin.last n).castSucc)
                        (.var (Fin.last (n + 1))))
                      (d0TripleEq tc.wk.wk tk.wk.wk tx.wk.wk (.var (Fin.last (n + 1)))))))

lemma eval_d0HasEntry {n : ℕ} (tM tD ti tc tk tx : DTerm n) (env : Fin n → ℕ) :
    (d0HasEntry tM tD ti tc tk tx).eval env = true ↔
      ∃ j < ti.eval env,
        tM.eval env % (1 + (j + 1) * tD.eval env) =
          Nat.pair (tc.eval env) (Nat.pair (tk.eval env) (tx.eval env)) := by
  simp only [d0HasEntry, D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_lt_iff,
    eval_d0BetaEq, eval_d0TripleEq, DTerm.eval_wk, DTerm.eval, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨j, _, hj, e, _, hmod, htrip⟩; exact ⟨j, hj, hmod.trans htrip.symm⟩
  · rintro ⟨j, hj, hmod⟩
    exact ⟨j, Nat.le_of_lt hj, hj, _, hmod ▸ Nat.mod_le _ _, hmod, rfl⟩

/-- Helper encoding `4 · Nat.pair cf cg + r = c` in `D0`. -/
def d0CodeBin {n : ℕ} (tcf tcg tc : DTerm n) (rem : ℕ) : D0 n :=
  .bEx tc (.and (d0PairEq tcf.wk tcg.wk (.var (Fin.last n)))
                (.eq tc.wk (.add (.mul (.const 4) (.var (Fin.last n))) (.const rem))))

lemma eval_d0CodeBin {n : ℕ} (tcf tcg tc : DTerm n) (rem : ℕ) (env : Fin n → ℕ) :
    (d0CodeBin tcf tcg tc rem).eval env = true ↔
      tc.eval env = 4 * Nat.pair (tcf.eval env) (tcg.eval env) + rem := by
  simp only [d0CodeBin, D0.eval_bEx_iff, D0.eval_and_iff, eval_d0PairEq, D0.eval_eq_iff,
    DTerm.eval_wk, DTerm.eval, Fin.snoc_last]
  constructor
  · rintro ⟨_, _, rfl, hc⟩; exact hc
  · intro hc; exact ⟨_, by omega, rfl, hc⟩

/-- `Δ₀` formula `d0Step : D0 6` expressing valid justification of `(c, k, x)` at index `i` in
`(M, D)` (variables: `0 = M, 1 = D, 2 = i, 3 = c, 4 = k, 5 = x`). -/
def d0Step : D0 6 :=
  let vc : DTerm 6 := .var 3
  let vk : DTerm 6 := .var 4
  let vx : DTerm 6 := .var 5
  let c0 : D0 6 := .and (.eq vc (.const 0)) (.eq vx (.const 0))
  let c1 : D0 6 := .and (.eq vc (.const 1)) (.eq vx (.succ vk))
  let c2 : D0 6 := .and (.eq vc (.const 2))
    (.bEx vk (d0PairEq vx.wk (.var 6) vk.wk))
  let c3 : D0 6 := .and (.eq vc (.const 3))
    (.bEx vk (d0PairEq (.var 6) vx.wk vk.wk))
  -- pair: ∃ cf ≤ c, ∃ cg ≤ c, code = 4*pair(cf,cg)+4 ∧ ∃ a ≤ x, ∃ b ≤ x, pair(a,b)=x ∧ hasEntry..
  let c4 : D0 6 :=
    .bEx vc (.bEx vc.wk (.and (d0CodeBin (.var 6) (.var 7) vc.wk.wk 4)
      (.bEx vx.wk.wk (.bEx vx.wk.wk.wk (.and (d0PairEq (.var 8) (.var 9) vx.wk.wk.wk.wk)
        (.and (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 6) (.var 4) (.var 8))
              (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 7) (.var 4) (.var 9))))))))
  -- comp: ∃ cf ≤ c, ∃ cg ≤ c, code = 4*pair(cf,cg)+5 ∧ ∃ a ≤ M, hasEntry(cg,k,a) ∧ hasEntry(cf,a,x)
  let c5 : D0 6 :=
    .bEx vc (.bEx vc.wk (.and (d0CodeBin (.var 6) (.var 7) vc.wk.wk 6)
      (.bEx (.var 0) (.and (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 7) (.var 4) (.var 8))
                           (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 6) (.var 8) (.var 5))))))
  -- prec: ∃ cf ≤ c, ∃ cg ≤ c, code = 4*pair(cf,cg)+6 ∧ (prec0 ∨ precS)
  let prec0 : D0 8 :=
    .bEx (.var 4) (.and (d0PairEq (.var 8) (.const 0) (.var 4))
                        (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 6) (.var 8) (.var 5)))
  let precS : D0 8 :=
    -- 8=a ≤ k, 9=m ≤ k, 10=z ≤ M, 11=km ≤ k, 12=amz ≤ M
    .bEx (.var 4) (.bEx (.var 4) (.and (d0PairEq (.var 8) (.succ (.var 9)) (.var 4))
      (.bEx (.var 0) (.bEx (.var 4) (.bEx (.var 0)
        (.and (d0PairEq (.var 8) (.var 9) (.var 11))
          (.and (d0TripleEq (.var 8) (.var 9) (.var 10) (.var 12))
            (.and (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 3) (.var 11) (.var 10))
                  (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 7) (.var 12) (.var 5))))))))))
  let c6 : D0 6 :=
    .bEx vc (.bEx vc.wk (.and (d0CodeBin (.var 6) (.var 7) vc.wk.wk 5) (.or prec0 precS)))
  -- rfind': ∃ cf ≤ c, c = 4*cf+7 ∧ (rf0 ∨ rfS)
  let rf0 : D0 7 :=
    .bEx (.var 4) (.and (d0PairEq (.var 7) (.var 5) (.var 4))
                        (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 6) (.var 4) (.const 0)))
  let rfS : D0 7 :=
    -- 7=a ≤ k, 8=m ≤ k, 9=v ≤ M, 10=km1 ≤ M
    .bEx (.var 4) (.bEx (.var 4) (.and (d0PairEq (.var 7) (.var 8) (.var 4))
      (.bEx (.var 0) (.bEx (.var 0)
        (.and (d0PairEq (.var 7) (.succ (.var 8)) (.var 10))
          (.and (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 6) (.var 4) (.succ (.var 9)))
                (d0HasEntry (.var 0) (.var 1) (.var 2) (.var 3) (.var 10) (.var 5))))))))
  let c7 : D0 6 :=
    .bEx vc (.and (.eq vc.wk (.add (.mul (.const 4) (.var 6)) (.const 7))) (.or rf0 rfS))
  .or c0 (.or c1 (.or c2 (.or c3 (.or c4 (.or c5 (.or c6 c7))))))

def D0.mapVar : ∀ {a b : ℕ}, (Fin a → Fin b) → D0 a → D0 b
  | _, _, _, .falsum => .falsum
  | _, _, g, .eq s t => .eq (s.mapVar g) (t.mapVar g)
  | _, _, g, .imp φ ψ => .imp (φ.mapVar g) (ψ.mapVar g)
  | _, _, g, .bAll bd φ => .bAll (bd.mapVar g) (φ.mapVar (liftFin g))

lemma D0.eval_mapVar {a b : ℕ} (g : Fin a → Fin b) (φ : D0 a) (env : Fin b → ℕ) :
    (φ.mapVar g).eval env = φ.eval (env ∘ g) := by
  induction φ generalizing b with
  | falsum => rfl
  | eq s t => simp [D0.mapVar, D0.eval, DTerm.eval_mapVar]
  | imp φ ψ ihφ ihψ => simp [D0.mapVar, D0.eval, ihφ, ihψ]
  | bAll bd φ ih =>
    simp only [D0.mapVar, D0.eval, DTerm.eval_mapVar]
    refine List.all_eq_true.trans (Iff.trans ?_ List.all_eq_true.symm) |> fun hiff =>
      Bool.eq_iff_iff.mpr hiff
    refine forall₂_congr fun x _ => ?_
    rw [ih (liftFin g) (Fin.snoc env x)]
    have heq : Fin.snoc env x ∘ liftFin g = Fin.snoc (env ∘ g) x := by
      funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [liftFin, Fin.snoc]
    rw [heq]

/-- `Δ₀` transcript formula `d0Transcript : D0 6` (variables: `0 = cNat, 1 = k, 2 = x, 3 = L,
4 = M, 5 = D`): `L ≥ 1`, the entry at `L - 1` encodes `(cNat, k, x)`, and every entry at `i < L`
encodes a valid step `(c', k', x')` satisfying `d0Step`. -/
def d0Transcript : D0 6 :=
  let lastOk : D0 6 :=
    .bEx (.var 3) (.and (.eq (.var 3) (.succ (.var 6)))
      (.bEx (.var 4) (.and (d0BetaEq (.var 4) (.var 5) (.var 6) (.var 7))
                           (d0TripleEq (.var 0) (.var 1) (.var 2) (.var 7)))))
  let stepMapped : D0 11 := D0.mapVar ![4, 5, 6, 8, 9, 10] d0Step
  let allOk : D0 6 :=
    .bAll (.var 3) (.imp (.lt (.var 6) (.var 3))
      (.bEx (.var 4) (.and (d0BetaEq (.var 4) (.var 5) (.var 6) (.var 7))
        (.bEx (.var 7) (.bEx (.var 7) (.bEx (.var 7)
          (.and (d0TripleEq (.var 8) (.var 9) (.var 10) (.var 7)) stepMapped)))))))
  .and lastOk allOk

lemma pair_triple_le_left (a b c : ℕ) : a ≤ Nat.pair a (Nat.pair b c) :=
  Nat.left_le_pair a _

lemma pair_triple_le_mid (a b c : ℕ) : b ≤ Nat.pair a (Nat.pair b c) :=
  (Nat.left_le_pair b c).trans (Nat.right_le_pair a _)

lemma pair_triple_le_right (a b c : ℕ) : c ≤ Nat.pair a (Nat.pair b c) :=
  (Nat.right_le_pair b c).trans (Nat.right_le_pair a _)

lemma triple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : Nat.pair a₁ (Nat.pair b₁ c₁) = Nat.pair a₂ (Nat.pair b₂ c₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 : a₁ = a₂ := by simpa using congrArg (fun z => (Nat.unpair z).1) h
  have h23 : Nat.pair b₁ c₁ = Nat.pair b₂ c₂ := by
    simpa using congrArg (fun z => (Nat.unpair z).2) h
  exact ⟨h1, by simpa using congrArg (fun z => (Nat.unpair z).1) h23,
    by simpa using congrArg (fun z => (Nat.unpair z).2) h23⟩

lemma snoc_ofNat {n : ℕ} (env : Fin n → ℕ) (a : ℕ) (i : Fin (n + 1)) :
    (Fin.snoc env a : Fin (n + 1) → ℕ) i =
      if h : i.val < n then env ⟨i.val, h⟩ else a := by
  simp [Fin.snoc, Fin.castLT]

lemma codeNat_surjective : Function.Surjective codeNat := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    match n with
    | 0 => exact ⟨.zero, rfl⟩
    | 1 => exact ⟨.succ, rfl⟩
    | 2 => exact ⟨.left, rfl⟩
    | 3 => exact ⟨.right, rfl⟩
    | q + 4 =>
      let p := q / 4
      have hp : p < q + 4 := by omega
      have hp1 : p.unpair.1 < q + 4 := lt_of_le_of_lt (Nat.unpair_left_le p) hp
      have hp2 : p.unpair.2 < q + 4 := lt_of_le_of_lt (Nat.unpair_right_le p) hp
      obtain ⟨c1, hc1⟩ := ihn _ hp1
      obtain ⟨c2, hc2⟩ := ihn _ hp2
      obtain ⟨c0, hc0⟩ := ihn p hp
      have hr : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · exact ⟨.pair c1 c2, by simp [codeNat, hc1, hc2, Nat.pair_unpair]; omega⟩
      · exact ⟨.prec c1 c2, by simp [codeNat, hc1, hc2, Nat.pair_unpair]; omega⟩
      · exact ⟨.comp c1 c2, by simp [codeNat, hc1, hc2, Nat.pair_unpair]; omega⟩
      · exact ⟨.rfind' c0, by simp [codeNat, hc0]; omega⟩

lemma d0Step_sound {M D i cNat k x : ℕ}
    (hih : ∀ j < i, ∀ c' k' x',
      M % (1 + (j + 1) * D) = Nat.pair c' (Nat.pair k' x') →
      ∃ cd, codeNat cd = c' ∧ EvalRel cd k' x')
    (hs : d0Step.eval ![M, D, i, cNat, k, x] = true) :
    ∃ cd, codeNat cd = cNat ∧ EvalRel cd k x := by
  simp only [d0Step, D0.eval_or_iff] at hs
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp only [D0.eval_and_iff, D0.eval_eq_iff, DTerm.eval] at h0
    dsimp at h0; rcases h0 with ⟨rfl, rfl⟩; exact ⟨.zero, rfl, .zero k⟩
  · simp only [D0.eval_and_iff, D0.eval_eq_iff, DTerm.eval] at h1
    dsimp at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨.succ, rfl, .succ k⟩
  · simp only [D0.eval_and_iff, D0.eval_eq_iff, D0.eval_bEx_iff, eval_d0PairEq,
      DTerm.eval, DTerm.eval_wk, snoc_ofNat] at h2
    dsimp at h2; rcases h2 with ⟨rfl, b, _, hpair⟩
    refine ⟨.left, rfl, ?_⟩
    have hl := EvalRel.left (Nat.pair x b)
    rwa [Nat.unpair_pair, hpair] at hl
  · simp only [D0.eval_and_iff, D0.eval_eq_iff, D0.eval_bEx_iff, eval_d0PairEq,
      DTerm.eval, DTerm.eval_wk, snoc_ofNat] at h3
    dsimp at h3; rcases h3 with ⟨rfl, a, _, hpair⟩
    refine ⟨.right, rfl, ?_⟩
    have hr := EvalRel.right (Nat.pair a x)
    rwa [Nat.unpair_pair, hpair] at hr
  · simp only [D0.eval_bEx_iff, D0.eval_and_iff, eval_d0CodeBin, eval_d0PairEq,
      eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat] at h4
    dsimp at h4
    obtain ⟨cf, _, cg, _, hc, a, _, b, _, hab, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩ := h4
    obtain ⟨cdf, rfl, hef⟩ := hih j₁ hj₁ cf k a hm₁
    obtain ⟨cdg, rfl, heg⟩ := hih j₂ hj₂ cg k b hm₂
    exact ⟨.pair cdf cdg, hc.symm, hab ▸ .pair hef heg⟩
  · simp only [D0.eval_bEx_iff, D0.eval_and_iff, eval_d0CodeBin, eval_d0HasEntry,
      DTerm.eval_wk, DTerm.eval, snoc_ofNat] at h5
    dsimp at h5
    obtain ⟨cf, _, cg, _, hc, a, _, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩ := h5
    obtain ⟨cdg, rfl, heg⟩ := hih j₁ hj₁ cg k a hm₁
    obtain ⟨cdf, rfl, hef⟩ := hih j₂ hj₂ cf a x hm₂
    exact ⟨.comp cdf cdg, hc.symm, .comp heg hef⟩
  · simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_or_iff, eval_d0CodeBin,
      eval_d0PairEq, eval_d0TripleEq, eval_d0HasEntry, DTerm.eval_wk, DTerm.eval,
      snoc_ofNat] at h6
    dsimp at h6
    obtain ⟨cf, _, cg, _, hc, hbr⟩ := h6
    rcases hbr with ⟨a, _, hk, j₁, hj₁, hm₁⟩ |
      ⟨a, _, m, _, hk, z, _, km, _, amz, _, hkm, hamz, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩
    · obtain ⟨cdf, rfl, hef⟩ := hih j₁ hj₁ cf a x hm₁
      obtain ⟨cdg, rfl⟩ := codeNat_surjective cg
      exact ⟨.prec cdf cdg, hc.symm, hk ▸ .precZero hef⟩
    · obtain ⟨cdp, hcp, hep⟩ := hih j₁ hj₁ cNat km z hm₁
      obtain ⟨cdg, rfl, heg⟩ := hih j₂ hj₂ cg amz x hm₂
      have hcdf : ∃ cdf, cdp = .prec cdf cdg := by
        cases cdp <;> simp [codeNat] at hcp <;> try (exfalso; omega)
        rename_i f1 g1
        have hp : Nat.pair (codeNat f1) (codeNat g1) = Nat.pair cf (codeNat cdg) := by omega
        have hg : codeNat g1 = codeNat cdg := by
          simpa using congrArg (fun w => (Nat.unpair w).2) hp
        exact ⟨f1, by rw [codeNat_injective hg]⟩
      obtain ⟨cdf, rfl⟩ := hcdf
      rw [← hkm] at hep; rw [← hamz] at heg; rw [← hk]
      exact ⟨.prec cdf cdg, hcp, .precSucc hep heg⟩
  · simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_or_iff, D0.eval_eq_iff,
      eval_d0PairEq, eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat] at h7
    dsimp at h7
    obtain ⟨cf, _, hc, hbr⟩ := h7
    rcases hbr with ⟨a, _, hk, j₁, hj₁, hm₁⟩ |
      ⟨a, _, m, _, hk, v, _, km1, _, hkm1, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩
    · obtain ⟨cdf, rfl, hef⟩ := hih j₁ hj₁ cf k 0 hm₁
      rw [← hk] at hef ⊢
      exact ⟨.rfind' cdf, hc.symm, .rfindZero hef⟩
    · obtain ⟨cdf, rfl, hef⟩ := hih j₁ hj₁ cf k (v + 1) hm₁
      obtain ⟨cdr, hcr, her⟩ := hih j₂ hj₂ cNat km1 x hm₂
      have heqr : cdr = .rfind' cdf := codeNat_injective (by simp [codeNat, hcr, hc])
      subst heqr; rw [← hk] at hef ⊢; rw [← hkm1] at her
      exact ⟨.rfind' cdf, hc.symm, .rfindSucc hef her⟩

lemma d0Step_complete {M D i : ℕ} {cd : Nat.Partrec.Code} {k x : ℕ}
    (hstep :
      (cd = .zero ∧ x = 0) ∨
      (cd = .succ ∧ x = k + 1) ∨
      (cd = .left ∧ x = k.unpair.1) ∨
      (cd = .right ∧ x = k.unpair.2) ∨
      (∃ cf cg a b j₁ j₂, cd = .pair cf cg ∧ x = Nat.pair a b ∧ j₁ < i ∧ j₂ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cf) (Nat.pair k a) ∧
        M % (1 + (j₂ + 1) * D) = Nat.pair (codeNat cg) (Nat.pair k b)) ∨
      (∃ cf cg a j₁ j₂, cd = .comp cf cg ∧ j₁ < i ∧ j₂ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cg) (Nat.pair k a) ∧
        M % (1 + (j₂ + 1) * D) = Nat.pair (codeNat cf) (Nat.pair a x)) ∨
      (∃ cf cg a j₁, cd = .prec cf cg ∧ k = Nat.pair a 0 ∧ j₁ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cf) (Nat.pair a x)) ∨
      (∃ cf cg a m z j₁ j₂, cd = .prec cf cg ∧ k = Nat.pair a (m + 1) ∧ j₁ < i ∧ j₂ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cd) (Nat.pair (Nat.pair a m) z) ∧
        M % (1 + (j₂ + 1) * D) = Nat.pair (codeNat cg) (Nat.pair (Nat.pair a (Nat.pair m z)) x)) ∨
      (∃ cf a m j₁, cd = .rfind' cf ∧ k = Nat.pair a m ∧ x = m ∧ j₁ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cf) (Nat.pair k 0)) ∨
      (∃ cf a m v j₁ j₂, cd = .rfind' cf ∧ k = Nat.pair a m ∧ j₁ < i ∧ j₂ < i ∧
        M % (1 + (j₁ + 1) * D) = Nat.pair (codeNat cf) (Nat.pair k (v + 1)) ∧
        M % (1 + (j₂ + 1) * D) = Nat.pair (codeNat cd) (Nat.pair (Nat.pair a (m + 1)) x))) :
    d0Step.eval ![M, D, i, codeNat cd, k, x] = true := by
  simp only [d0Step, D0.eval_or_iff]
  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨cf, cg, a, b, j₁, j₂, rfl, rfl, hj₁, hj₂, hm₁, hm₂⟩ |
    ⟨cf, cg, a, j₁, j₂, rfl, hj₁, hj₂, hm₁, hm₂⟩ |
    ⟨cf, cg, a, j₁, rfl, rfl, hj₁, hm₁⟩ |
    ⟨cf, cg, a, m, z, j₁, j₂, rfl, rfl, hj₁, hj₂, hm₁, hm₂⟩ |
    ⟨cf, a, m, j₁, rfl, rfl, rfl, hj₁, hm₁⟩ |
    ⟨cf, a, m, v, j₁, j₂, rfl, rfl, hj₁, hj₂, hm₁, hm₂⟩
  · left; simp [D0.eval_and_iff, D0.eval_eq_iff, DTerm.eval, codeNat]
  · right; left; simp [D0.eval_and_iff, D0.eval_eq_iff, DTerm.eval, codeNat]
  · right; right; left
    simp only [D0.eval_and_iff, D0.eval_eq_iff, D0.eval_bEx_iff, eval_d0PairEq,
      DTerm.eval, DTerm.eval_wk, snoc_ofNat, codeNat]; dsimp
    exact ⟨rfl, k.unpair.2, Nat.unpair_right_le k, Nat.pair_unpair k⟩
  · right; right; right; left
    simp only [D0.eval_and_iff, D0.eval_eq_iff, D0.eval_bEx_iff, eval_d0PairEq,
      DTerm.eval, DTerm.eval_wk, snoc_ofNat, codeNat]; dsimp
    exact ⟨rfl, k.unpair.1, Nat.unpair_left_le k, Nat.pair_unpair k⟩
  · right; right; right; right; left
    simp only [D0.eval_bEx_iff, D0.eval_and_iff, eval_d0CodeBin, eval_d0PairEq,
      eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat]; dsimp
    have hcf : codeNat cf ≤ codeNat (.pair cf cg) := by
      have := Nat.left_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have hcg : codeNat cg ≤ codeNat (.pair cf cg) := by
      have := Nat.right_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    exact ⟨codeNat cf, hcf, codeNat cg, hcg, rfl, a, Nat.left_le_pair a b,
      b, Nat.right_le_pair a b, rfl, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩
  · right; right; right; right; right; left
    simp only [D0.eval_bEx_iff, D0.eval_and_iff, eval_d0CodeBin, eval_d0HasEntry,
      DTerm.eval_wk, DTerm.eval, snoc_ofNat]; dsimp
    have hcf : codeNat cf ≤ codeNat (.comp cf cg) := by
      have := Nat.left_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have hcg : codeNat cg ≤ codeNat (.comp cf cg) := by
      have := Nat.right_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have haM : a ≤ M := (pair_triple_le_right (codeNat cg) k a).trans (hm₁ ▸ Nat.mod_le _ _)
    exact ⟨codeNat cf, hcf, codeNat cg, hcg, rfl, a, haM, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩
  · right; right; right; right; right; right; left
    simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_or_iff, eval_d0CodeBin,
      eval_d0PairEq, eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat]; dsimp
    have hcf : codeNat cf ≤ codeNat (.prec cf cg) := by
      have := Nat.left_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have hcg : codeNat cg ≤ codeNat (.prec cf cg) := by
      have := Nat.right_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    exact ⟨codeNat cf, hcf, codeNat cg, hcg, rfl,
      Or.inl ⟨a, Nat.left_le_pair a 0, rfl, j₁, hj₁, hm₁⟩⟩
  · right; right; right; right; right; right; left
    have hcf : codeNat cf ≤ codeNat (.prec cf cg) := by
      have := Nat.left_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have hcg : codeNat cg ≤ codeNat (.prec cf cg) := by
      have := Nat.right_le_pair (codeNat cf) (codeNat cg); dsimp [codeNat]; omega
    have hzM : z ≤ M := (pair_triple_le_right _ _ z).trans (hm₁ ▸ Nat.mod_le _ _)
    have hamzM : Nat.pair a (Nat.pair m z) ≤ M :=
      (pair_triple_le_mid _ _ x).trans (hm₂ ▸ Nat.mod_le _ _)
    have hkm : Nat.pair a m ≤ Nat.pair a (m + 1) := by
      simp only [Nat.pair]; split_ifs <;> nlinarith
    rw [D0.eval_bEx_iff]; refine ⟨codeNat cf, hcf, ?_⟩
    rw [D0.eval_bEx_iff]; refine ⟨codeNat cg, hcg, ?_⟩
    rw [D0.eval_and_iff, eval_d0CodeBin, D0.eval_or_iff]
    refine ⟨by dsimp [DTerm.wk, DTerm.mapVar, DTerm.eval]; simp [snoc_ofNat, codeNat], Or.inr ?_⟩
    rw [D0.eval_bEx_iff]; refine ⟨a, by simp [DTerm.eval, snoc_ofNat, Nat.left_le_pair], ?_⟩
    rw [D0.eval_bEx_iff]
    refine ⟨m, by
      simp only [DTerm.eval, snoc_ofNat]; dsimp
      exact (Nat.le_succ m).trans (Nat.right_le_pair a _), ?_⟩
    rw [D0.eval_and_iff, eval_d0PairEq]
    refine ⟨by simp [DTerm.eval, snoc_ofNat], ?_⟩
    rw [D0.eval_bEx_iff]; refine ⟨z, by simpa [DTerm.eval, snoc_ofNat] using hzM, ?_⟩
    rw [D0.eval_bEx_iff]; refine ⟨Nat.pair a m, by simpa [DTerm.eval, snoc_ofNat] using hkm, ?_⟩
    rw [D0.eval_bEx_iff]
    refine ⟨Nat.pair a (Nat.pair m z), by simpa [DTerm.eval, snoc_ofNat] using hamzM, ?_⟩
    simp only [D0.eval_and_iff, eval_d0PairEq, eval_d0TripleEq, eval_d0HasEntry,
      DTerm.eval, snoc_ofNat]; dsimp
    exact ⟨rfl, rfl, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩
  · right; right; right; right; right; right; right
    simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_or_iff, D0.eval_eq_iff,
      eval_d0PairEq, eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat]; dsimp
    have hcf : codeNat cf ≤ codeNat (.rfind' cf) := by dsimp [codeNat]; omega
    exact ⟨codeNat cf, hcf, rfl, Or.inl ⟨a, Nat.left_le_pair a x, rfl, j₁, hj₁, hm₁⟩⟩
  · right; right; right; right; right; right; right
    simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_or_iff, D0.eval_eq_iff,
      eval_d0PairEq, eval_d0HasEntry, DTerm.eval_wk, DTerm.eval, snoc_ofNat]; dsimp
    have hcf : codeNat cf ≤ codeNat (.rfind' cf) := by dsimp [codeNat]; omega
    have hvM : v ≤ M :=
      (Nat.le_succ v).trans ((pair_triple_le_right _ _ (v + 1)).trans (hm₁ ▸ Nat.mod_le _ _))
    have hkm1M : Nat.pair a (m + 1) ≤ M :=
      (pair_triple_le_mid _ _ x).trans (hm₂ ▸ Nat.mod_le _ _)
    exact ⟨codeNat cf, hcf, rfl, Or.inr ⟨a, Nat.left_le_pair a m, m, Nat.right_le_pair a m, rfl,
      v, hvM, Nat.pair a (m + 1), hkm1M, rfl, ⟨j₁, hj₁, hm₁⟩, ⟨j₂, hj₂, hm₂⟩⟩⟩

/-- Single-step validity of record `e` against an indexing function `get : (j : ℕ) → j < bound →
Nat.Partrec.Code × ℕ × ℕ`. -/
def TraceStep (bound : ℕ) (get : (j : ℕ) → j < bound → Nat.Partrec.Code × ℕ × ℕ)
    (e : Nat.Partrec.Code × ℕ × ℕ) : Prop :=
  let (cd, k, x) := e
  (cd = .zero ∧ x = 0) ∨
  (cd = .succ ∧ x = k + 1) ∨
  (cd = .left ∧ x = k.unpair.1) ∨
  (cd = .right ∧ x = k.unpair.2) ∨
  (∃ cf cg a b j₁ j₂, ∃ (h₁ : j₁ < bound) (h₂ : j₂ < bound),
    cd = .pair cf cg ∧ x = Nat.pair a b ∧ get j₁ h₁ = (cf, k, a) ∧ get j₂ h₂ = (cg, k, b)) ∨
  (∃ cf cg a j₁ j₂, ∃ (h₁ : j₁ < bound) (h₂ : j₂ < bound),
    cd = .comp cf cg ∧ get j₁ h₁ = (cg, k, a) ∧ get j₂ h₂ = (cf, a, x)) ∨
  (∃ cf cg a j₁, ∃ (h₁ : j₁ < bound),
    cd = .prec cf cg ∧ k = Nat.pair a 0 ∧ get j₁ h₁ = (cf, a, x)) ∨
  (∃ cf cg a m z j₁ j₂, ∃ (h₁ : j₁ < bound) (h₂ : j₂ < bound),
    cd = .prec cf cg ∧ k = Nat.pair a (m + 1) ∧
    get j₁ h₁ = (cd, Nat.pair a m, z) ∧
    get j₂ h₂ = (cg, Nat.pair a (Nat.pair m z), x)) ∨
  (∃ cf a m j₁, ∃ (h₁ : j₁ < bound),
    cd = .rfind' cf ∧ k = Nat.pair a m ∧ x = m ∧ get j₁ h₁ = (cf, k, 0)) ∨
  (∃ cf a m v j₁ j₂, ∃ (h₁ : j₁ < bound) (h₂ : j₂ < bound),
    cd = .rfind' cf ∧ k = Nat.pair a m ∧
    get j₁ h₁ = (cf, k, v + 1) ∧ get j₂ h₂ = (cd, Nat.pair a (m + 1), x))

lemma traceStep_map {b₁ b₂ : ℕ} {g₁ : (j : ℕ) → j < b₁ → Nat.Partrec.Code × ℕ × ℕ}
    {g₂ : (j : ℕ) → j < b₂ → Nat.Partrec.Code × ℕ × ℕ}
    (sh : ℕ → ℕ) (hsh : ∀ j < b₁, sh j < b₂)
    (heq : ∀ (j : ℕ) (hj : j < b₁), g₂ (sh j) (hsh j hj) = g₁ j hj)
    {e : Nat.Partrec.Code × ℕ × ℕ} (hs : TraceStep b₁ g₁ e) :
    TraceStep b₂ g₂ e := by
  rcases e with ⟨cd, k, x⟩
  rcases hs with h | h | h | h |
    ⟨cf, cg, a, b, j₁, j₂, h₁, h₂, r1, r2, e1, e2⟩ |
    ⟨cf, cg, a, j₁, j₂, h₁, h₂, r1, e1, e2⟩ |
    ⟨cf, cg, a, j₁, h₁, r1, r2, e1⟩ |
    ⟨cf, cg, a, m, z, j₁, j₂, h₁, h₂, r1, r2, e1, e2⟩ |
    ⟨cf, a, m, j₁, h₁, r1, r2, r3, e1⟩ |
    ⟨cf, a, m, v, j₁, j₂, h₁, h₂, r1, r2, e1, e2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cf, cg, a, b, sh j₁, sh j₂, hsh j₁ h₁, hsh j₂ h₂, r1, r2,
        (heq j₁ h₁).trans e1, (heq j₂ h₂).trans e2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cf, cg, a, sh j₁, sh j₂, hsh j₁ h₁, hsh j₂ h₂, r1,
        (heq j₁ h₁).trans e1, (heq j₂ h₂).trans e2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cf, cg, a, sh j₁, hsh j₁ h₁, r1, r2, (heq j₁ h₁).trans e1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cf, cg, a, m, z, sh j₁, sh j₂, hsh j₁ h₁, hsh j₂ h₂, r1, r2,
        (heq j₁ h₁).trans e1, (heq j₂ h₂).trans e2⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cf, a, m, sh j₁, hsh j₁ h₁, r1, r2, r3, (heq j₁ h₁).trans e1⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨cf, a, m, v, sh j₁, sh j₂, hsh j₁ h₁, hsh j₂ h₂, r1, r2,
        (heq j₁ h₁).trans e1, (heq j₂ h₂).trans e2⟩))))))))

def ValidTrace (l : List (Nat.Partrec.Code × ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < l.length), TraceStep i (fun j hj => l[j]'(lt_trans hj hi)) l[i]

lemma validTrace_append {l₁ l₂ : List (Nat.Partrec.Code × ℕ × ℕ)}
    (h₁ : ValidTrace l₁) (h₂ : ValidTrace l₂) : ValidTrace (l₁ ++ l₂) := by
  intro i hi
  by_cases hlt : i < l₁.length
  · rw [List.getElem_append_left hlt]
    exact traceStep_map id (fun _ h => h)
      (fun _ hj => List.getElem_append_left (lt_trans hj hlt)) (h₁ i hlt)
  · obtain ⟨s, rfl⟩ : ∃ s, i = l₁.length + s := ⟨i - l₁.length, by omega⟩
    have hs : s < l₂.length := by simp [List.length_append] at hi; omega
    have hget : (l₁ ++ l₂)[l₁.length + s]'hi = l₂[s] := by
      simp [List.getElem_append_right]
    rw [hget]
    exact traceStep_map (fun j => l₁.length + j) (fun _ hj => by omega)
      (fun _ _ => by simp [List.getElem_append_right]) (h₂ s hs)

lemma validTrace_snoc {l : List (Nat.Partrec.Code × ℕ × ℕ)} (hl : ValidTrace l)
    (e : Nat.Partrec.Code × ℕ × ℕ)
    (he : TraceStep l.length (fun j hj => l[j]) e) :
    ValidTrace (l ++ [e]) := by
  intro i hi
  by_cases hlt : i < l.length
  · rw [List.getElem_append_left hlt]
    exact traceStep_map id (fun _ h => h)
      (fun _ hj => List.getElem_append_left (lt_trans hj hlt)) (hl i hlt)
  · have hi_eq : i = l.length := by simp at hi; omega
    subst hi_eq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    exact traceStep_map id (fun _ h => h)
      (fun _ hj => List.getElem_append_left hj) he

lemma evalRel_to_trace {cd : Nat.Partrec.Code} {k x : ℕ} (h : EvalRel cd k x) :
    ∃ (l : List (Nat.Partrec.Code × ℕ × ℕ)) (hlen : 0 < l.length),
      ValidTrace l ∧ l[l.length - 1] = (cd, k, x) := by
  induction h with
  | zero k =>
    exact ⟨[(.zero, k, 0)], by simp,
      validTrace_snoc (l := []) (by simp [ValidTrace]) _ (Or.inl ⟨rfl, rfl⟩), rfl⟩
  | succ k =>
    exact ⟨[(.succ, k, k + 1)], by simp,
      validTrace_snoc (l := []) (by simp [ValidTrace]) _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
  | left k =>
    exact ⟨[(.left, k, k.unpair.1)], by simp,
      validTrace_snoc (l := []) (by simp [ValidTrace]) _
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
  | right k =>
    exact ⟨[(.right, k, k.unpair.2)], by simp,
      validTrace_snoc (l := []) (by simp [ValidTrace]) _
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl⟩
  | @pair cf cg k a b _ _ ih1 ih2 =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih1
    obtain ⟨l₂, hl₂, hv₂, he₂⟩ := ih2
    refine ⟨(l₁ ++ l₂) ++ [(.pair cf cg, k, Nat.pair a b)], by simp,
      validTrace_snoc (validTrace_append hv₁ hv₂) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, b, l₁.length - 1, l₁.length + (l₂.length - 1),
            by simp; omega, by simp; omega, rfl, rfl,
            by dsimp only; rw [List.getElem_append_left (by omega), he₁],
            by dsimp only; rw [List.getElem_append_right (by omega)]; simpa using he₂⟩))))),
      by simp⟩
  | @comp cf cg k a b _ _ ih1 ih2 =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih1
    obtain ⟨l₂, hl₂, hv₂, he₂⟩ := ih2
    refine ⟨(l₁ ++ l₂) ++ [(.comp cf cg, k, b)], by simp,
      validTrace_snoc (validTrace_append hv₁ hv₂) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, l₁.length - 1, l₁.length + (l₂.length - 1),
            by simp; omega, by simp; omega, rfl,
            by dsimp only; rw [List.getElem_append_left (by omega), he₁],
            by dsimp only; rw [List.getElem_append_right (by omega)]; simpa using he₂⟩)))))),
      by simp⟩
  | @precZero cf cg a y _ ih =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih
    refine ⟨l₁ ++ [(.prec cf cg, Nat.pair a 0, y)], by simp,
      validTrace_snoc hv₁ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cf, cg, a, l₁.length - 1, by omega, rfl, rfl, he₁⟩))))))),
      by simp⟩
  | @precSucc cf cg a m z y _ _ ih1 ih2 =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih1
    obtain ⟨l₂, hl₂, hv₂, he₂⟩ := ih2
    refine ⟨(l₁ ++ l₂) ++ [(.prec cf cg, Nat.pair a (m + 1), y)], by simp,
      validTrace_snoc (validTrace_append hv₁ hv₂) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, m, z, l₁.length - 1, l₁.length + (l₂.length - 1),
            by simp; omega, by simp; omega, rfl, rfl,
            by dsimp only; rw [List.getElem_append_left (by omega), he₁],
            by dsimp only; rw [List.getElem_append_right (by omega)]; simpa using he₂⟩)))))))),
      by simp⟩
  | @rfindZero cf a m _ ih =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih
    refine ⟨l₁ ++ [(.rfind' cf, Nat.pair a m, m)], by simp,
      validTrace_snoc hv₁ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cf, a, m, l₁.length - 1, by omega, rfl, rfl, rfl, he₁⟩))))))))),
      by simp⟩
  | @rfindSucc cf a m v r _ _ ih1 ih2 =>
    obtain ⟨l₁, hl₁, hv₁, he₁⟩ := ih1
    obtain ⟨l₂, hl₂, hv₂, he₂⟩ := ih2
    refine ⟨(l₁ ++ l₂) ++ [(.rfind' cf, Nat.pair a m, r)], by simp,
      validTrace_snoc (validTrace_append hv₁ hv₂) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨cf, a, m, v, l₁.length - 1, l₁.length + (l₂.length - 1),
            by simp; omega, by simp; omega, rfl, rfl,
            by dsimp only; rw [List.getElem_append_left (by omega), he₁],
            by dsimp only; rw [List.getElem_append_right (by omega)]; simpa using he₂⟩))))))))),
      by simp⟩

lemma eval_d0Transcript_iff (cd : Nat.Partrec.Code) (k x : ℕ) :
    (∃ L M D : ℕ, d0Transcript.eval ![codeNat cd, k, x, L, M, D] = true) ↔
      x ∈ cd.eval k := by
  rw [← evalRel_iff]
  have hmap_eq : ∀ (env : Fin 11 → ℕ),
      (D0.mapVar ![4, 5, 6, 8, 9, 10] d0Step).eval env =
        d0Step.eval ![env 4, env 5, env 6, env 8, env 9, env 10] := by
    intro env
    rw [D0.eval_mapVar]
    congr 1; funext t; fin_cases t <;> rfl
  constructor
  · rintro ⟨L, M, D, ht⟩
    change (D0.and _ _).eval _ = true at ht
    rw [D0.eval_and_iff] at ht
    obtain ⟨hlast, hall⟩ := ht
    simp only [D0.eval_bEx_iff, D0.eval_bAll_iff, D0.eval_imp_iff, D0.eval_and_iff,
      D0.eval_eq_iff, D0.eval_lt_iff, eval_d0BetaEq, eval_d0TripleEq, DTerm.eval,
      snoc_ofNat] at hlast hall
    dsimp at hlast hall
    obtain ⟨iLast, _, rfl, eLast, _, hmLast, htLast⟩ := hlast
    have hall' : ∀ i < iLast + 1, ∀ c' k' x',
        M % (1 + (i + 1) * D) = Nat.pair c' (Nat.pair k' x') →
        ∃ cd', codeNat cd' = c' ∧ EvalRel cd' k' x' := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro c' k' x' hmi
        obtain ⟨e, _, hme, c1, _, k1, _, x1, _, ht1, hst⟩ := hall i (Nat.le_of_lt hi) hi
        have hstep_ev : d0Step.eval ![M, D, i, c1, k1, x1] = true := by
          have h0 : D0.eval (D0.mapVar ![4, 5, 6, 8, 9, 10] d0Step) _ = true := hst
          rw [hmap_eq] at h0
          simpa [snoc_ofNat] using h0
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj (ht1.trans (hme.symm.trans hmi))
        exact d0Step_sound (fun j hj => ih j hj (lt_trans hj hi)) hstep_ev
    obtain ⟨cd', hcd', hev⟩ := hall' iLast (Nat.lt_succ_self _) (codeNat cd) k x
      (hmLast.trans htLast.symm)
    rwa [codeNat_injective hcd'] at hev
  · intro hev
    obtain ⟨l, hlen, hv, hlast⟩ := evalRel_to_trace hev
    let enc : List ℕ := l.map fun r => Nat.pair (codeNat r.1) (Nat.pair r.2.1 r.2.2)
    obtain ⟨M, D, hMD⟩ := exists_godelBeta enc
    have hMD' : ∀ (i : ℕ) (hi : i < l.length),
        M % (1 + (i + 1) * D) = Nat.pair (codeNat l[i].1) (Nat.pair l[i].2.1 l[i].2.2) := by
      intro i hi
      have h0 := hMD i (by simpa [enc] using hi)
      simpa [enc, List.getElem_map] using h0
    refine ⟨l.length, M, D, ?_⟩
    rw [d0Transcript, D0.eval_and_iff]
    refine ⟨?_, ?_⟩
    · simp only [D0.eval_bEx_iff, D0.eval_and_iff, D0.eval_eq_iff, eval_d0BetaEq,
        eval_d0TripleEq, DTerm.eval, snoc_ofNat]; dsimp
      have hm := hMD' (l.length - 1) (by omega)
      rw [hlast] at hm
      exact ⟨l.length - 1, by omega, by omega, _, hm ▸ Nat.mod_le _ _, hm, rfl⟩
    · simp only [D0.eval_bAll_iff, D0.eval_imp_iff, D0.eval_lt_iff, D0.eval_bEx_iff,
        D0.eval_and_iff, eval_d0BetaEq, eval_d0TripleEq, DTerm.eval, snoc_ofNat]; dsimp
      intro i _ hi
      have hvi := hv i hi
      rcases hli : l[i] with ⟨cd', k', x'⟩
      rw [hli] at hvi
      have hmi : M % (1 + (i + 1) * D) = Nat.pair (codeNat cd') (Nat.pair k' x') := by
        simpa [hli] using hMD' i hi
      refine ⟨_, hmi ▸ Nat.mod_le _ _, hmi, codeNat cd', pair_triple_le_left _ _ _,
        k', pair_triple_le_mid _ _ _, x', pair_triple_le_right _ _ _, rfl, ?_⟩
      change (D0.mapVar ![4, 5, 6, 8, 9, 10] d0Step).eval _ = true
      rw [hmap_eq]
      simp only [snoc_ofNat]; dsimp
      apply d0Step_complete
      rcases hvi with h | h | h | h |
        ⟨cf, cg, a, b, j₁, j₂, hj₁, hj₂, r1, r2, e1, e2⟩ |
        ⟨cf, cg, a, j₁, j₂, hj₁, hj₂, r1, e1, e2⟩ |
        ⟨cf, cg, a, j₁, hj₁, r1, r2, e1⟩ |
        ⟨cf, cg, a, m, z, j₁, j₂, hj₁, hj₂, r1, r2, e1, e2⟩ |
        ⟨cf, a, m, j₁, hj₁, r1, r2, r3, e1⟩ |
        ⟨cf, a, m, v, j₁, j₂, hj₁, hj₂, r1, r2, e1, e2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, b, j₁, j₂, r1, r2, hj₁, hj₂,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi),
            by simpa [e2] using hMD' j₂ (lt_trans hj₂ hi)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, j₁, j₂, r1, hj₁, hj₂,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi),
            by simpa [e2] using hMD' j₂ (lt_trans hj₂ hi)⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, j₁, r1, r2, hj₁,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi)⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, cg, a, m, z, j₁, j₂, r1, r2, hj₁, hj₂,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi),
            by simpa [e2] using hMD' j₂ (lt_trans hj₂ hi)⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨cf, a, m, j₁, r1, r2, r3, hj₁,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi)⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨cf, a, m, v, j₁, j₂, r1, r2, hj₁, hj₂,
            by simpa [e1] using hMD' j₁ (lt_trans hj₁ hi),
            by simpa [e2] using hMD' j₂ (lt_trans hj₂ hi)⟩))))))))

/-- `Δ₀` formula `d0IsPow2 : D0 4` (variables: `0 = m, 1 = B, 2 = M', 3 = D'`) characterizing
`B = 2 ^ m` via Gödel's `β`-function. -/
def d0IsPow2 : D0 4 :=
  .and (d0BetaEq (.var 2) (.var 3) (.const 0) (.const 1))
    (.and (d0BetaEq (.var 2) (.var 3) (.var 0) (.var 1))
      (.bAll (.var 0) (.imp (.lt (.var 4) (.var 0))
        (.bEx (.var 1) (.bEx (.var 1)
          (.and (d0BetaEq (.var 2) (.var 3) (.var 4) (.var 5))
            (.and (d0BetaEq (.var 2) (.var 3) (.succ (.var 4)) (.var 6))
                  (.eq (.var 6) (.add (.var 5) (.var 5))))))))))

lemma eval_d0IsPow2_iff (m B : ℕ) :
    (∃ M' D' : ℕ, d0IsPow2.eval ![m, B, M', D'] = true) ↔ B = 2 ^ m := by
  constructor
  · rintro ⟨M', D', h⟩
    simp only [d0IsPow2, D0.eval_and_iff, D0.eval_bAll_iff, D0.eval_imp_iff, D0.eval_lt_iff,
      D0.eval_bEx_iff, D0.eval_eq_iff, eval_d0BetaEq, DTerm.eval, snoc_ofNat] at h
    dsimp at h
    obtain ⟨h0, hm, hstep⟩ := h
    have hind : ∀ i ≤ m, M' % (1 + (i + 1) * D') = 2 ^ i := by
      intro i hi
      induction i with
      | zero => simpa using h0
      | succ j ih =>
        obtain ⟨u, _, v, _, hu, hv, rfl⟩ := hstep j (by omega) (by omega)
        rw [ih (by omega)] at hu; subst hu
        rw [hv, Nat.pow_succ]; omega
    rw [← hm, hind m le_rfl]
  · rintro rfl
    let l : List ℕ := (List.range (m + 1)).map (fun i => 2 ^ i)
    obtain ⟨M', D', hMD⟩ := exists_godelBeta l
    have hget : ∀ i ≤ m, M' % (1 + (i + 1) * D') = 2 ^ i := fun i hi => by
      have h0 := hMD i (by simp [l]; omega)
      simpa [l, List.getElem_map, List.getElem_range] using h0
    refine ⟨M', D', ?_⟩
    simp only [d0IsPow2, D0.eval_and_iff, D0.eval_bAll_iff, D0.eval_imp_iff, D0.eval_lt_iff,
      D0.eval_bEx_iff, D0.eval_eq_iff, eval_d0BetaEq, DTerm.eval, snoc_ofNat]; dsimp
    refine ⟨hget 0 (Nat.zero_le m), hget m le_rfl, fun i _ hi => ?_⟩
    refine ⟨2 ^ i, Nat.pow_le_pow_right (by omega) (by omega),
      2 ^ (i + 1), Nat.pow_le_pow_right (by omega) (by omega),
      hget i (by omega), hget (i + 1) (by omega), by rw [Nat.pow_succ]; omega⟩

/-- Bijection `posCode : List Bool → ℕ` onto `{ k : ℕ | 1 ≤ k }` with
`posCode w < 2 ^ m ↔ w.length < m`. -/
def posCode : List Bool → ℕ
  | [] => 1
  | false :: w => 2 * posCode w
  | true :: w => 2 * posCode w + 1

def ofPosCode : ℕ → List Bool
  | 0 => []
  | 1 => []
  | k + 2 => (if (k + 2) % 2 = 1 then true else false) :: ofPosCode ((k + 2) / 2)

lemma posCode_bounds : ∀ w : List Bool, 2 ^ w.length ≤ posCode w ∧ posCode w < 2 ^ (w.length + 1)
  | [] => by simp [posCode]
  | false :: w => by
    obtain ⟨h1, h2⟩ := posCode_bounds w
    simp only [posCode, List.length_cons, Nat.pow_succ]; omega
  | true :: w => by
    obtain ⟨h1, h2⟩ := posCode_bounds w
    simp only [posCode, List.length_cons, Nat.pow_succ]; omega

lemma posCode_pos (w : List Bool) : 1 ≤ posCode w :=
  (Nat.one_le_two_pow).trans (posCode_bounds w).1

lemma posCode_lt_pow_iff (w : List Bool) (m : ℕ) : posCode w < 2 ^ m ↔ w.length < m := by
  obtain ⟨h1, h2⟩ := posCode_bounds w
  constructor
  · intro h
    by_contra hge
    have : 2 ^ m ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro h
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))

lemma ofPosCode_posCode : ∀ w : List Bool, ofPosCode (posCode w) = w
  | [] => by simp [posCode, ofPosCode]
  | false :: w => by
    have hp := posCode_pos w
    obtain ⟨t, ht⟩ : ∃ t, 2 * posCode w = t + 2 := ⟨2 * posCode w - 2, by omega⟩
    rw [posCode, ht, ofPosCode]
    have h0 : (t + 2) % 2 = 0 := by omega
    have h1 : (t + 2) / 2 = posCode w := by omega
    simp [h0, h1, ofPosCode_posCode w]
  | true :: w => by
    have hp := posCode_pos w
    obtain ⟨t, ht⟩ : ∃ t, 2 * posCode w + 1 = t + 2 := ⟨2 * posCode w - 1, by omega⟩
    rw [posCode, ht, ofPosCode]
    have h0 : (t + 2) % 2 = 1 := by omega
    have h1 : (t + 2) / 2 = posCode w := by omega
    simp [h0, h1, ofPosCode_posCode w]

lemma posCode_ofPosCode : ∀ k : ℕ, 1 ≤ k → posCode (ofPosCode k) = k
  | 0, h => by omega
  | 1, _ => by simp [ofPosCode, posCode]
  | k + 2, _ => by
    rw [ofPosCode]
    have ih : posCode (ofPosCode ((k + 2) / 2)) = (k + 2) / 2 :=
      posCode_ofPosCode ((k + 2) / 2) (by omega)
    split_ifs with h <;> (rw [posCode, ih]; omega)

/-- Convert `BoundedFormula Empty (2 + n)` (where vars `0, 1` are `x, m`) into
`BoundedFormula (Fin 2) n`. -/
def split2Term {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin (2 + n))) :
    arithLang.Term (Fin 2 ⊕ Fin n) :=
  t.relabel fun v =>
    match v with
    | Sum.inl e => nomatch e
    | Sum.inr i =>
      if h : i.val < 2 then Sum.inl ⟨i.val, h⟩
      else Sum.inr ⟨i.val - 2, by omega⟩

def split2BF : ∀ {n : ℕ}, arithLang.BoundedFormula Empty (2 + n) →
    arithLang.BoundedFormula (Fin 2) n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (split2Term s) (split2Term t)
  | _, .rel r _ => nomatch r
  | _, .imp φ ψ => .imp (split2BF φ) (split2BF ψ)
  | _, .all φ => .all (split2BF φ)

def sub2Fun (n x m : ℕ) : Fin (2 + n) → arithLang.Term (Empty ⊕ Fin n) :=
  fun i =>
    if h0 : i.val = 0 then numeral x
    else if h1 : i.val = 1 then numeral m
    else bvar ⟨i.val - 2, by omega⟩

def fin2Subst (x m : ℕ) : Fin 2 → arithLang.Term Empty :=
  Fin.cases (motive := fun _ => arithLang.Term Empty) (numeral x) (fun _ => numeral m)

lemma relabel_inl_numeral {n : ℕ} : ∀ k : ℕ,
    Term.relabel (Sum.inl : Empty → Empty ⊕ Fin n) (numeral k) = numeral k
  | 0 => by
    simp only [numeral, zeroTerm, Term.relabel]
    exact congrArg (@Term.func arithLang _ 0 ArithFunc.zero) (funext fun i => Fin.elim0 i)
  | k + 1 => congrArg succTerm (relabel_inl_numeral k)

lemma subst_split2Term {n : ℕ} (x m : ℕ) (t : arithLang.Term (Empty ⊕ Fin (2 + n))) :
    (split2Term t).subst (Sum.elim (Term.relabel Sum.inl ∘ fin2Subst x m)
      (Term.var ∘ Sum.inr)) =
      simTerm (sub2Fun n x m) t := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr i =>
      simp only [split2Term, Term.relabel, Term.subst, simTerm, Sum.elim_inr, sub2Fun]
      by_cases h0 : i.val = 0
      · have hlt : i.val < 2 := by omega
        have hi : (⟨i.val, hlt⟩ : Fin 2) = 0 := Fin.ext h0
        rw [dif_pos hlt, dif_pos h0, hi]
        exact relabel_inl_numeral x
      · by_cases h1 : i.val = 1
        · have hlt : i.val < 2 := by omega
          have hi : (⟨i.val, hlt⟩ : Fin 2) = 1 := Fin.ext h1
          rw [dif_pos hlt, dif_neg h0, dif_pos h1, hi]
          exact relabel_inl_numeral m
        · have hlt : ¬ i.val < 2 := by omega
          simp [hlt, h0, h1, bvar]
  | func f _ ih => exact congrArg (Term.func f) (funext ih)

lemma liftSim_sub2Fun (n x m : ℕ) : liftSim (sub2Fun n x m) = sub2Fun (n + 1) x m := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [liftSim, Fin.lastCases_last, sub2Fun, Fin.val_last,
      show ¬ 2 + n = 0 by omega, show ¬ 2 + n = 1 by omega, dite_false]
    congr 1; ext; simp
  · simp only [liftSim, Fin.lastCases_castSucc, sub2Fun, Fin.val_castSucc]
    by_cases h0 : j.val = 0
    · simp [h0, weakenTerm_numeral]
    · by_cases h1 : j.val = 1
      · simp [h1, weakenTerm_numeral]
      · simp [h0, h1]; rfl

lemma subst_split2BF : ∀ {n : ℕ} (x m : ℕ) (φ : arithLang.BoundedFormula Empty (2 + n)),
    (split2BF φ).subst (fin2Subst x m) = simBF (sub2Fun n x m) φ
  | _, _, _, .falsum => by simp [split2BF, BoundedFormula.subst, BoundedFormula.mapTermRel, simBF]
  | n, x, m, .equal s t => by
    simp only [split2BF, BoundedFormula.subst, BoundedFormula.mapTermRel, simBF]
    rw [subst_split2Term (n := n) x m s, subst_split2Term (n := n) x m t]
  | _, _, _, .rel r _ => nomatch r
  | _, x, m, .imp φ ψ => by
    have h1 := subst_split2BF x m φ
    have h2 := subst_split2BF x m ψ
    simp only [BoundedFormula.subst] at h1 h2 ⊢
    simp only [split2BF, BoundedFormula.mapTermRel, simBF, h1, h2]
  | n, x, m, .all φ => by
    have h1 := subst_split2BF (n := n + 1) x m φ
    simp only [BoundedFormula.subst] at h1 ⊢
    simp only [split2BF, BoundedFormula.mapTermRel, id_eq, simBF, h1, liftSim_sub2Fun]

/-- Raw 9-variable inner matrix of `K_U(x) ≥ m`
(`0 = x, 1 = m, 2 = B, 3 = M', 4 = D', 5 = k, 6 = L, 7 = M, 8 = D`). -/
def kgeMatrix (cNat : ℕ) : arithLang.BoundedFormula Empty (2 + 7) :=
  let xRefl : arithLang.BoundedFormula Empty 9 := (bvar 0).bdEqual (bvar 0)
  let zeroImp : arithLang.BoundedFormula Empty 9 :=
    ((bvar 1).bdEqual zeroTerm).imp ((bvar 2).bdEqual (numeral 1))
  let pow2BF : arithLang.BoundedFormula Empty 9 :=
    simBF ![bvar 1, bvar 2, bvar 3, bvar 4] d0IsPow2.toBF
  let kGe1 : arithLang.BoundedFormula Empty 9 := leBF (numeral 1) (bvar 5)
  let kLtB : arithLang.BoundedFormula Empty 9 := leBF (succTerm (bvar 5)) (bvar 2)
  let trBF : arithLang.BoundedFormula Empty 9 :=
    simBF ![numeral cNat, bvar 5, bvar 0, bvar 6, bvar 7, bvar 8] d0Transcript.toBF
  xRefl.imp (zeroImp.imp (pow2BF.imp (kGe1.imp (kLtB.imp (bnot trBF)))))

/-- Canonical `Π₁` two-variable arithmetic formula representing `K_U(x) ≥ m`. -/
def kgeRaw (cNat : ℕ) : arithLang.BoundedFormula Empty (2 + 0) :=
  (kgeMatrix cNat).all.all.all.all.all.all.all

def kgeFormula (cNat : ℕ) : arithLang.Formula (Fin 2) :=
  split2BF (kgeRaw cNat)

lemma subst2_kgeFormula (cNat x m : ℕ) :
    subst2 (kgeFormula cNat) x m = simBF (sub2Fun 0 x m) (kgeRaw cNat) :=
  subst_split2BF x m (kgeRaw cNat)

lemma numeral_inj {n : ℕ} : ∀ {a b : ℕ},
    (numeral a : arithLang.Term (Empty ⊕ Fin n)) = numeral b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    let unSucc : arithLang.Term (Empty ⊕ Fin n) → arithLang.Term (Empty ⊕ Fin n) := fun u =>
      match u with
      | Term.func ArithFunc.succ ts => ts 0
      | other => other
    exact congrArg Nat.succ (numeral_inj (congrArg unSucc h))

lemma subst2_kgeFormula_inj {cNat x₁ m₁ x₂ m₂ : ℕ}
    (h : subst2 (kgeFormula cNat) x₁ m₁ = subst2 (kgeFormula cNat) x₂ m₂) :
    x₁ = x₂ ∧ m₁ = m₂ := by
  rw [subst2_kgeFormula, subst2_kgeFormula] at h
  simp only [kgeRaw, simBF, BoundedFormula.all.injEq, liftSim_sub2Fun] at h
  simp only [kgeMatrix, simBF, simBF_bdEqual, BoundedFormula.imp.injEq] at h
  have hx : x₁ = x₂ := by
    have h0 := h.1
    simp only [Term.bdEqual, BoundedFormula.equal.injEq, simTerm_bvar, sub2Fun,
      Fin.val_zero, ↓reduceDIte] at h0
    exact numeral_inj h0.1
  have hm : m₁ = m₂ := by
    have h1 := h.2.1.1
    simp only [Term.bdEqual, BoundedFormula.equal.injEq, simTerm_bvar, sub2Fun,
      Fin.val_one, one_ne_zero, ↓reduceDIte] at h1
    exact numeral_inj h1.1
  exact ⟨hx, hm⟩

lemma representsComplexity_kge (cd : Nat.Partrec.Code) (U : List Bool →. ℕ)
    (hU : ∀ w : List Bool, U w = cd.eval (posCode w))
    (hsurj : ∀ x : ℕ, ∃ w : List Bool, x ∈ U w) :
    RepresentsComplexity U (kgeFormula (codeNat cd)) := by
  have hkc_lt : ∀ x m : ℕ, kolmogorovComplexity U x < m ↔
      ∃ w : List Bool, w.length < m ∧ x ∈ U w := by
    intro x m
    unfold kolmogorovComplexity
    have hne : Set.Nonempty { l : ℕ | ∃ p : List Bool, p.length = l ∧ x ∈ U p } := by
      obtain ⟨w, hw⟩ := hsurj x; exact ⟨w.length, w, rfl, hw⟩
    constructor
    · intro hlt
      obtain ⟨w, hwlen, hxw⟩ := Nat.sInf_mem hne
      exact ⟨w, hwlen.symm ▸ hlt, hxw⟩
    · rintro ⟨w, hlt, hw⟩
      exact lt_of_le_of_lt (Nat.sInf_le ⟨w, rfl, hw⟩) hlt
  have hkc_ge : ∀ x m : ℕ, m ≤ kolmogorovComplexity U x ↔
      ∀ w : List Bool, w.length < m → x ∉ U w := by
    intro x m
    rw [← not_lt, hkc_lt]
    exact ⟨fun h w hw hx => h ⟨w, hw, hx⟩, fun h ⟨w, hw, hx⟩ => h w hw hx⟩
  refine ⟨?_, ?_⟩
  · intro x m
    rw [subst2_kgeFormula, hkc_ge, Sentence.Realize, Formula.Realize]
    have hpeel : ∀ {r : ℕ} (θ : arithLang.BoundedFormula Empty (r + 1)) (v : Empty → ℕ)
        (ys : Fin r → ℕ),
        θ.all.Realize v ys ↔ ∀ a : ℕ, θ.Realize v (Fin.snoc ys a) :=
      fun _ _ _ => BoundedFormula.realize_all
    have hraw : simBF (sub2Fun 0 x m) (kgeRaw (codeNat cd)) =
        (simBF (sub2Fun 7 x m) (kgeMatrix (codeNat cd))).all.all.all.all.all.all.all := by
      simp only [kgeRaw, simBF, liftSim_sub2Fun]
    rw [hraw]
    simp only [hpeel]
    have hmat : ∀ (v : Empty → ℕ) (ys0 : Fin 0 → ℕ) (B M' D' k L M D : ℕ),
        let xs : Fin 7 → ℕ :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc ys0 B) M') D') k) L) M) D
        (simBF (sub2Fun 7 x m) (kgeMatrix (codeNat cd))).Realize v xs ↔
          ((m = 0 → B = 1) → d0IsPow2.eval ![m, B, M', D'] = true →
            1 ≤ k → k + 1 ≤ B →
            ¬ d0Transcript.eval ![codeNat cd, k, x, L, M, D] = true) := by
      intro v ys0 B M' D' k L M D xs
      have hv : v = Empty.elim := funext fun e => nomatch e
      subst hv
      have hval : (fun i : Fin 9 => (sub2Fun 7 x m i).realize (Sum.elim Empty.elim xs)) =
          ![x, m, B, M', D', k, L, M, D] := by
        funext i; fin_cases i <;> simp [sub2Fun, realize_numeral, bvar, xs, Fin.snoc]
      rw [realize_simBF, hval]
      have hbot : (BoundedFormula.falsum : arithLang.BoundedFormula Empty 9).Realize
          Empty.elim ![x, m, B, M', D', k, L, M, D] ↔ False := iff_of_false id False.elim
      simp only [kgeMatrix, BoundedFormula.realize_imp, hbot, imp_false,
        BoundedFormula.realize_bdEqual, realize_leBF, realize_simBF, D0.realize_toBF,
        realize_numeral]
      have he1 : (fun i : Fin 4 =>
          ((![bvar 1, bvar 2, bvar 3, bvar 4] : Fin 4 → _) i).realize
            (Sum.elim Empty.elim ![x, m, B, M', D', k, L, M, D])) = ![m, B, M', D'] := by
        funext i; fin_cases i <;> rfl
      have he2 : (fun i : Fin 6 =>
          ((![numeral (codeNat cd), bvar 5, bvar 0, bvar 6, bvar 7, bvar 8] : Fin 6 → _) i).realize
            (Sum.elim Empty.elim ![x, m, B, M', D', k, L, M, D])) =
          ![codeNat cd, k, x, L, M, D] := by
        funext i; fin_cases i <;> simp [realize_numeral, bvar]
      rw [he1, he2]
      exact ⟨fun h => h trivial, fun h _ => h⟩
    simp only [hmat]
    constructor
    · intro hall w hwm hxw
      obtain ⟨M', D', hpow⟩ := (eval_d0IsPow2_iff m (2 ^ m)).mpr rfl
      rw [hU] at hxw
      obtain ⟨L, M, D, htr⟩ := (eval_d0Transcript_iff cd (posCode w) x).mpr hxw
      exact hall (2 ^ m) M' D' (posCode w) L M D
        (fun hm0 => by simp [hm0]) hpow (posCode_pos w)
        ((posCode_lt_pow_iff w m).mpr hwm) htr
    · intro hno B M' D' k L M D _ hpow hk1 hkB htr
      have hB : B = 2 ^ m := (eval_d0IsPow2_iff m B).mp ⟨M', D', hpow⟩
      subst hB
      let w := ofPosCode k
      have hpw : posCode w = k := posCode_ofPosCode k hk1
      have hwm : w.length < m := (posCode_lt_pow_iff w m).mp (by omega)
      have hxw : x ∈ U w := by
        rw [hU, hpw]
        exact (eval_d0Transcript_iff cd k x).mp ⟨L, M, D, htr⟩
      exact hno w hwm hxw
  · intro x m hlt
    obtain ⟨w, hwm, hxw⟩ := (hkc_lt x m).mp hlt
    rw [hU] at hxw
    set B := 2 ^ m
    set k := posCode w
    obtain ⟨M', D', hpow⟩ := (eval_d0IsPow2_iff m B).mpr rfl
    obtain ⟨L, M, D, htr⟩ := (eval_d0Transcript_iff cd k x).mpr hxw
    -- Prove each premise in robinsonQ:
    have hp_zero : Derives robinsonQ
        (((numeral m).bdEqual zeroTerm).imp ((numeral B).bdEqual (numeral 1))) := by
      have hm_pos : m ≠ 0 := by omega
      exact pTrans (qNumNe hm_pos) (pExfalso _)
    have hp_pow : Derives robinsonQ (simBF (numEnv ![m, B, M', D']) d0IsPow2.toBF) :=
      (d0IsPow2.qComplete ![m, B, M', D']).1 hpow
    have hp_k1 : Derives robinsonQ (leBF (numeral 1) (numeral k)) :=
      qNumLe (posCode_pos w)
    have hp_kB : Derives robinsonQ (leBF (numeral (k + 1)) (numeral B)) :=
      qNumLe ((posCode_lt_pow_iff w m).mpr hwm)
    have hp_tr : Derives robinsonQ
        (simBF (numEnv ![codeNat cd, k, x, L, M, D]) d0Transcript.toBF) :=
      (d0Transcript.qComplete ![codeNat cd, k, x, L, M, D]).1 htr
    -- Show `subst2 (kgeFormula (codeNat cd)) x m ⊢ ⊥` by instantiating the 7 `∀`s!
    let σ := subst2 (kgeFormula (codeNat cd)) x m
    have hinst : Derives robinsonQ
        (σ.imp (simBF (numEnv ![B, M', D', k, L, M, D])
          (simBF (sub2Fun 7 x m) (kgeMatrix (codeNat cd))))) := by
      -- Chain 7 `ax4` instantiations:
      let ψ7 := simBF (sub2Fun 7 x m) (kgeMatrix (codeNat cd))
      have hσ : σ = ψ7.all.all.all.all.all.all.all := by
        simp [σ, subst2_kgeFormula, kgeRaw, simBF, liftSim_sub2Fun, ψ7]
      rw [hσ]
      have inst1 : ∀ {r : ℕ} (θ : arithLang.BoundedFormula Empty (r + 1)) (a : ℕ),
          Provable robinsonQ (θ.all.imp (simBF (Fin.lastCases (numeral a) bvar) θ)) :=
        fun θ a => substLast_eq_sim θ (numeral a) ▸ Provable.ax4 θ (numeral a)
      have liftAt : ∀ (r : ℕ) (a : ℕ) (i : Fin (1 + r)),
          (Nat.rec (motive := fun k => Fin (1 + k) → arithLang.Term (Empty ⊕ Fin k))
            (Fin.lastCases (numeral a) bvar) (fun _ g => liftSim g) r) i =
            if h : i.val = 0 then numeral a else bvar ⟨i.val - 1, by omega⟩ := by
        intro r a; induction r with
        | zero => intro i; fin_cases i; rfl
        | succ r ih =>
          intro i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [liftSim, Fin.lastCases_last, Fin.val_last]
            change bvar (Fin.last r) = if h : 1 + r = 0 then numeral a else bvar ⟨1 + r - 1, _⟩
            rw [dif_neg (by omega)]
            exact congrArg bvar (Fin.ext (by simp))
          · simp only [liftSim, Fin.lastCases_castSucc, ih j, Fin.val_castSucc]
            by_cases h0 : j.val = 0
            · simp [h0, weakenTerm_numeral]
            · simp [h0]; rfl
      let sh (r a : ℕ) : Fin (1 + r) → arithLang.Term (Empty ⊕ Fin r) :=
        fun i => if h : i.val = 0 then numeral a else bvar ⟨i.val - 1, by omega⟩
      have c1 := inst1 ψ7.all.all.all.all.all.all B
      simp only [simBF, show liftSim (liftSim (liftSim (liftSim (liftSim (liftSim
        (Fin.lastCases (numeral B) bvar)))))) = sh 6 B from funext (liftAt 6 B)] at c1
      have c2 := pTrans c1 (inst1 _ M')
      simp only [simBF, show liftSim (liftSim (liftSim (liftSim (liftSim
        (Fin.lastCases (numeral M') bvar))))) = sh 5 M' from funext (liftAt 5 M')] at c2
      have c3 := pTrans c2 (inst1 _ D')
      simp only [simBF, show liftSim (liftSim (liftSim (liftSim
        (Fin.lastCases (numeral D') bvar)))) = sh 4 D' from funext (liftAt 4 D')] at c3
      have c4 := pTrans c3 (inst1 _ k)
      simp only [simBF, show liftSim (liftSim (liftSim
        (Fin.lastCases (numeral k) bvar))) = sh 3 k from funext (liftAt 3 k)] at c4
      have c5 := pTrans c4 (inst1 _ L)
      simp only [simBF, show liftSim (liftSim
        (Fin.lastCases (numeral L) bvar)) = sh 2 L from funext (liftAt 2 L)] at c5
      have c6 := pTrans c5 (inst1 _ M)
      simp only [simBF, show liftSim (Fin.lastCases (numeral M) bvar) = sh 1 M
        from funext (liftAt 1 M)] at c6
      have c7 := pTrans c6 (inst1 _ D)
      simp only [show (Fin.lastCases (numeral D) bvar : Fin 1 → arithLang.Term (Empty ⊕ Fin 0)) =
        sh 0 D from funext (liftAt 0 D), simBF_comp] at c7
      have heq7 : simBF (fun i => simTerm (sh 0 D) (simTerm (sh 1 M) (simTerm (sh 2 L)
          (simTerm (sh 3 k) (simTerm (sh 4 D') (simTerm (sh 5 M') (sh 6 B i))))))) ψ7 =
          simBF (numEnv ![B, M', D', k, L, M, D]) ψ7 := by
        congr 1; funext i
        fin_cases i <;> simp [sh, numEnv, simTerm_bvar, simTerm_numeral]
      exact heq7 ▸ c7
    have hsimp : simBF (numEnv ![B, M', D', k, L, M, D])
        (simBF (sub2Fun 7 x m) (kgeMatrix (codeNat cd))) =
        ((numeral x).bdEqual (numeral x)).imp
          ((((numeral m).bdEqual zeroTerm).imp ((numeral B).bdEqual (numeral 1))).imp
            ((simBF (numEnv ![m, B, M', D']) d0IsPow2.toBF).imp
              ((leBF (numeral 1) (numeral k)).imp
                ((leBF (numeral (k + 1)) (numeral B)).imp
                  (bnot (simBF (numEnv ![codeNat cd, k, x, L, M, D]) d0Transcript.toBF)))))) := by
      simp only [kgeMatrix, simBF, simBF_comp, simBF_bdEqual, simBF_leBF, simTerm_succ,
        simTerm_zero, simTerm_numeral, simTerm_bvar]
      have hg : ∀ (i : Fin 9),
          simTerm (numEnv ![B, M', D', k, L, M, D]) (sub2Fun 7 x m i) =
            numeral (![x, m, B, M', D', k, L, M, D] i) := by
        intro i; fin_cases i <;> simp [sub2Fun, numEnv, simTerm_numeral, simTerm_bvar]
      have hf1 : (fun i : Fin 4 =>
          simTerm (numEnv ![B, M', D', k, L, M, D])
            (simTerm (sub2Fun 7 x m) ((![bvar 1, bvar 2, bvar 3, bvar 4] : Fin 4 → _) i))) =
          numEnv ![m, B, M', D'] := by
        funext i; fin_cases i <;> simp [simTerm_bvar, hg, numEnv]
      have hf2 : (fun i : Fin 6 =>
          simTerm (numEnv ![B, M', D', k, L, M, D])
            (simTerm (sub2Fun 7 x m)
              ((![numeral (codeNat cd), bvar 5, bvar 0, bvar 6, bvar 7, bvar 8] : Fin 6 → _) i))) =
          numEnv ![codeNat cd, k, x, L, M, D] := by
        funext i; fin_cases i <;> simp [simTerm_bvar, simTerm_numeral, hg, numEnv]
      rw [hg 0, hg 1, hg 2, hg 5, hf1, hf2]
      rfl
    rw [hsimp] at hinst
    have app : ∀ {α β : arithLang.Sentence},
        Derives robinsonQ (σ.imp (α.imp β)) → Derives robinsonQ α →
        Derives robinsonQ (σ.imp β) :=
      fun hf ha => pMp2 hf (pWeaken σ ha)
    exact app (app (app (app (app (app hinst (.eqRefl (numeral x))) hp_zero)
      hp_pow) hp_k1) hp_kB) hp_tr

lemma derives_kge_zero (cNat : ℕ) : Derives robinsonQ (subst2 (kgeFormula cNat) 0 0) := by
  have lc0 : ∀ {α : Type} (a : α) (f : Fin 1 → α), Fin.lastCases a f (0 : Fin 2) = f 0 :=
    fun _ _ => rfl
  have lc1 : ∀ {α : Type} (a : α) (f : Fin 1 → α), Fin.lastCases a f (1 : Fin 2) = a :=
    fun _ _ => rfl
  have h1not0 : Derives robinsonQ (bnot (leBF (numeral 1) (numeral 0))) := by
    have hall := qBAll 0 (bnot ((bvar 0).bdEqual (numeral 1))) fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0
      simpa [Derives, bnot, simBF, simBF_bdEqual, simTerm_bvar, simTerm_numeral] using
        qNumNe (n := 0) (show 0 ≠ 1 by omega)
    have hi := pAllElim1 hall (numeral (α := Empty ⊕ Fin 0) 1)
    simp only [simBF, simBF_bdEqual, simBF_leBF, simTerm_numeral, simTerm_bvar] at hi
    exact .mp (pSwap hi) (.eqRefl (numeral 1))
  have hno_k : Provable robinsonQ
      ((leBF (succTerm (bvar (0 : Fin 1))) (numeral 1)).imp
        (bnot (leBF (numeral 1) (bvar 0)))).all := by
    let ψ : arithLang.BoundedFormula Empty 1 :=
      (((bvar (0 : Fin 2)).bdEqual (succTerm (bvar 1))).imp
        (bnot (leBF (numeral 1) (bvar 1)))).all
    have hall := qBAll 1 ψ fun a ha => by
      have ha0 : a = 0 ∨ a = 1 := by omega
      rcases ha0 with rfl | rfl
      · have hg : Provable robinsonQ
            (((zeroTerm : arithLang.Term (Empty ⊕ Fin 1)).bdEqual (succTerm (bvar 0))).imp
              (bnot (leBF (numeral 1) (bvar 0)))) :=
          pTrans (pTrans (pEqSymm _ _) (q1Inst (bvar 0))) (pExfalso _)
        have hgoal : simBF (fun _ : Fin 1 => numeral (α := Empty ⊕ Fin 0) 0) ψ =
            (((zeroTerm : arithLang.Term (Empty ⊕ Fin 1)).bdEqual (succTerm (bvar 0))).imp
              (bnot (leBF (numeral 1) (bvar 0)))).all := by
          simp [ψ, simBF, simBF_bdEqual, simBF_leBF, simTerm_succ, simTerm_numeral,
            simTerm_bvar, liftSim, lc0, lc1, weakenTerm_numeral]; rfl
        rw [Derives, hgoal]; exact Provable.gen hg
      · have heq := pEqSubst1 (T := robinsonQ) (n := 1)
          (bnot (leBF (numeral 1) (bvar 0))) (numeral 0) (bvar 0)
        simp only [simBF, simBF_leBF, simTerm_numeral, simTerm_bvar] at heq
        have h1' : Provable robinsonQ
            (bnot (leBF (numeral (α := Empty ⊕ Fin 1) 1) (numeral 0))) := by
          simpa [weakenFormula_eq_sim, simBF, simBF_leBF, simTerm_numeral] using
            Provable_weaken h1not0
        have hg : Provable robinsonQ
            (((numeral (α := Empty ⊕ Fin 1) 1).bdEqual (succTerm (bvar 0))).imp
              (bnot (leBF (numeral 1) (bvar 0)))) :=
          pTrans (q2Inst (numeral 0) (bvar 0)) (.mp (pSwap heq) h1')
        have hgoal : simBF (fun _ : Fin 1 => numeral (α := Empty ⊕ Fin 0) 1) ψ =
            (((numeral (α := Empty ⊕ Fin 1) 1).bdEqual (succTerm (bvar 0))).imp
              (bnot (leBF (numeral 1) (bvar 0)))).all := by
          simp [ψ, simBF, simBF_bdEqual, simBF_leBF, simTerm_succ, simTerm_numeral,
            simTerm_bvar, liftSim, lc0, lc1, weakenTerm_numeral]
        rw [Derives, hgoal]; exact Provable.gen hg
    apply Provable.gen
    have hi := pAllElim1 hall (succTerm (bvar (0 : Fin 1)))
    have hpsi : simBF (fun _ : Fin 1 => succTerm (bvar (0 : Fin 1))) ψ =
        (((weakenTerm (succTerm (bvar (0 : Fin 1)))).bdEqual (succTerm (bvar 1))).imp
          (bnot (leBF (numeral 1) (bvar 1)))).all := by
      simp [ψ, simBF, simBF_bdEqual, simBF_leBF, simTerm_succ, simTerm_numeral,
        simTerm_bvar, liftSim, lc0, lc1]
    rw [simBF, simBF_leBF, simTerm_numeral, simTerm_bvar, hpsi] at hi
    have h4 := Provable.ax4 (T := robinsonQ)
      (((weakenTerm (succTerm (bvar (0 : Fin 1)))).bdEqual (succTerm (bvar 1))).imp
        (bnot (leBF (numeral 1) (bvar 1)))) (bvar 0)
    simp only [substLast_eq_sim, simBF, simBF_bdEqual, simBF_leBF, simTerm_succ,
      simTerm_numeral, simTerm_bvar, lc1, simTerm_weaken_id] at h4
    exact pTrans (pTrans hi h4) (.mp (pSwap (pId _)) (.eqRefl (succTerm (bvar 0))))
  rw [subst2_kgeFormula]
  simp only [kgeRaw, simBF, liftSim_sub2Fun]
  iterate 7 apply Provable.gen
  let vB : arithLang.Term (Empty ⊕ Fin 7) := bvar 0
  let vk : arithLang.Term (Empty ⊕ Fin 7) := bvar 3
  have hnok7 : Provable robinsonQ
      ((leBF (numeral 1) vk).imp ((leBF (succTerm vk) (numeral 1)).imp .falsum)) := by
    have ha := pAllElim1 hno_k vk
    simp only [simBF, simBF_leBF, simTerm_succ, simTerm_numeral, simTerm_bvar] at ha
    exact pSwap ha
  have hBtr : Provable robinsonQ
      ((vB.bdEqual (numeral 1)).imp
        ((leBF (succTerm vk) vB).imp (leBF (succTerm vk) (numeral 1)))) := by
    let tr : arithLang.BoundedFormula Empty 8 := leBF (weakenTerm (succTerm vk)) (bvar (Fin.last 7))
    have hax := Provable.eqSubst (T := robinsonQ) tr vB (numeral 1)
    have hs1 : substLast tr vB = leBF (succTerm vk) vB := by
      simp only [tr, substLast_eq_sim, simBF_leBF, simTerm_weaken_id, simTerm_bvar]
      rw [Fin.lastCases_last]
    have hs2 : substLast tr (numeral 1) = leBF (succTerm vk) (numeral 1) := by
      simp only [tr, substLast_eq_sim, simBF_leBF, simTerm_weaken_id, simTerm_bvar]
      rw [Fin.lastCases_last]
    rwa [hs1, hs2] at hax
  let zImp : arithLang.BoundedFormula Empty 7 :=
    ((zeroTerm : arithLang.Term (Empty ⊕ Fin 7)).bdEqual zeroTerm).imp (vB.bdEqual (numeral 1))
  have hzB : Provable robinsonQ (zImp.imp (vB.bdEqual (numeral 1))) :=
    .mp (pSwap (pId zImp)) (.eqRefl zeroTerm)
  have h1 : Provable robinsonQ
      (zImp.imp ((leBF (succTerm vk) vB).imp (bnot (leBF (numeral 1) vk)))) :=
    pTrans (pTrans hzB hBtr) (pImpRight (pSwap hnok7))
  have h2 : Provable robinsonQ
      (zImp.imp ((leBF (numeral 1) vk).imp ((leBF (succTerm vk) vB).imp .falsum))) := by
    let A := leBF (succTerm vk) vB
    let B := leBF (numeral 1) vk
    have hba : Provable robinsonQ (((A.imp B).imp (A.imp .falsum)).imp (B.imp (A.imp .falsum))) :=
      pSwap (pTrans (.ax1 B A) (pSwap (pId _)))
    exact pTrans h1 (pTrans (.ax2 A B .falsum) hba)
  simp only [kgeMatrix, simBF, simBF_bdEqual, simBF_leBF, simTerm_succ, simTerm_zero,
    simTerm_numeral, simTerm_bvar, sub2Fun]
  apply pWeaken
  refine pTrans h2 ?_
  exact pTrans (pImpRight (pImpRight (pExfalso _))) (.ax1 _ _)

/-! ## Section 4: Computable Gödel arithmetic, Hilbert proof checker, and enumerators -/

/-- Course-of-values primitive recursion table `[f p 0, ..., f p (k - 1)]`. -/
def covTable {α : Type} (step : α → ℕ → List ℕ → ℕ) (p : α) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let tbl := covTable step p k
    tbl ++ [step p k tbl]

/-- Course-of-values primitive recursion `f p c = step p c [f p 0, ..., f p (c - 1)]`. -/
def covRec {α : Type} (step : α → ℕ → List ℕ → ℕ) (p : α) (c : ℕ) : ℕ :=
  step p c (covTable step p c)

lemma covTable_length {α : Type} (step : α → ℕ → List ℕ → ℕ) (p : α) :
    ∀ k : ℕ, (covTable step p k).length = k
  | 0 => rfl
  | k + 1 => by simp [covTable, covTable_length step p k]

lemma covTable_getD {α : Type} (step : α → ℕ → List ℕ → ℕ) (p : α) :
    ∀ {k j : ℕ}, j < k → (covTable step p k).getD j 0 = covRec step p j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j, h => by
    simp only [covTable, List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · have hlen : j < (covTable step p k).length := by rwa [covTable_length]
      rw [List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact covTable_getD step p hlt
    · have hlen : (covTable step p j).length = j := covTable_length step p j
      rw [List.getElem?_append_right (by omega)]
      simp [hlen, covRec]

lemma primrec_covRec {α : Type} [Primcodable α] {step : α → ℕ → List ℕ → ℕ}
    (hs : Primrec fun q : α × ℕ × List ℕ => step q.1 q.2.1 q.2.2) :
    Primrec₂ (covRec step) := by
  have htbl : Primrec fun p : α × ℕ => covTable step p.1 p.2 := by
    have hstep2 : Primrec₂ fun (q : α × ℕ) (r : ℕ × List ℕ) =>
        r.2 ++ [step q.1 r.1 r.2] := by
      have hp : Primrec fun s : (α × ℕ) × ℕ × List ℕ => s.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hk : Primrec fun s : (α × ℕ) × ℕ × List ℕ => s.2.1 :=
        Primrec.fst.comp Primrec.snd
      have hl : Primrec fun s : (α × ℕ) × ℕ × List ℕ => s.2.2 :=
        Primrec.snd.comp Primrec.snd
      have hval : Primrec fun s : (α × ℕ) × ℕ × List ℕ => step s.1.1 s.2.1 s.2.2 :=
        hs.comp (Primrec.pair hp (Primrec.pair hk hl))
      exact (Primrec.list_append.comp hl (Primrec.list_cons.comp hval (Primrec.const []))).to₂
    refine (Primrec.nat_rec' (f := fun p : α × ℕ => p.2) Primrec.snd
      (Primrec.const ([] : List ℕ)) hstep2).of_eq fun ⟨p, k⟩ => ?_
    dsimp only
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [covTable] at ih ⊢; rw [ih]
  exact (hs.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd htbl))).to₂

lemma primrec_listGetD0 : Primrec₂ fun (l : List ℕ) (i : ℕ) => l.getD i 0 := by
  have h : (fun p : List ℕ × ℕ => p.1.getD p.2 0) = fun p => p.1[p.2]?.getD 0 := by
    funext p; exact List.getD_eq_getElem?_getD
  change Primrec fun p : List ℕ × ℕ => p.1.getD p.2 0
  rw [h]
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0)

lemma primrec_unpair1 : Primrec fun n : ℕ => n.unpair.1 :=
  Primrec.fst.comp Primrec.unpair

lemma primrec_unpair2 : Primrec fun n : ℕ => n.unpair.2 :=
  Primrec.snd.comp Primrec.unpair

lemma primrec_natPair : Primrec₂ Nat.pair :=
  Primrec₂.natPair

/-- Canonical partial decoder for `encodeTerm`. -/
def decodeTerm (n : ℕ) : ℕ → Option (arithLang.Term (Empty ⊕ Fin n))
  | c =>
    if c = 1 then some zeroTerm
    else if c % 5 = 0 then
      if h : c / 5 < n then some (bvar ⟨c / 5, h⟩) else none
    else if h2 : c % 5 = 2 then
      have : c / 5 < c := by omega
      (decodeTerm n (c / 5)).map succTerm
    else if h3 : c % 5 = 3 then
      have hp1 : (c / 5).unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hp2 : (c / 5).unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      match decodeTerm n (c / 5).unpair.1, decodeTerm n (c / 5).unpair.2 with
      | some t₁, some t₂ => some (addTerm t₁ t₂)
      | _, _ => none
    else if h4 : c % 5 = 4 then
      have hp1 : (c / 5).unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hp2 : (c / 5).unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      match decodeTerm n (c / 5).unpair.1, decodeTerm n (c / 5).unpair.2 with
      | some t₁, some t₂ => some (mulTerm t₁ t₂)
      | _, _ => none
    else none
termination_by c => c

lemma fun1_ext {α : Type} (f : Fin 1 → α) : (fun _ : Fin 1 => f 0) = f := by
  funext i; fin_cases i; rfl

lemma fun2_ext {α : Type} (f : Fin 2 → α) :
    (fun i : Fin 2 => Fin.cases (f 0) (fun _ => f 1) i) = f := by
  funext i; fin_cases i <;> rfl

lemma decodeTerm_encodeTerm {n : ℕ} (t : arithLang.Term (Empty ⊕ Fin n)) :
    decodeTerm n (encodeTerm t) = some t := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr i =>
      rw [encodeTerm, decodeTerm]
      have h1 : 5 * i.val ≠ 1 := by omega
      have h0 : 5 * i.val % 5 = 0 := by omega
      have hd : 5 * i.val / 5 = i.val := by omega
      simp [h1, h0, hd, i.isLt, bvar]
  | func f ts ih =>
    cases f with
    | zero =>
      rw [encodeTerm, decodeTerm]; simp only [↓reduceIte, zeroTerm]
      exact congrArg (fun g => some (Term.func (L := arithLang) ArithFunc.zero g))
        (funext fun i => Fin.elim0 i)
    | succ =>
      rw [encodeTerm, decodeTerm]
      set a := encodeTerm (ts 0)
      rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
      simp only [show (5 * a + 2) / 5 = a by omega, a, ih 0, Option.map_some, succTerm]
      exact congrArg (fun g => some (Term.func (L := arithLang) ArithFunc.succ g)) (fun1_ext ts)
    | add =>
      rw [encodeTerm, decodeTerm]
      set p := Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1))
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      simp only [show (5 * p + 3) / 5 = p by omega, p, Nat.unpair_pair, ih 0, ih 1, addTerm]
      exact congrArg (fun g => some (Term.func (L := arithLang) ArithFunc.add g)) (fun2_ext ts)
    | mul =>
      rw [encodeTerm, decodeTerm]
      set p := Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1))
      rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_pos (by omega)]
      simp only [show (5 * p + 4) / 5 = p by omega, p, Nat.unpair_pair, ih 0, ih 1, mulTerm]
      exact congrArg (fun g => some (Term.func (L := arithLang) ArithFunc.mul g)) (fun2_ext ts)

lemma encodeTerm_of_decodeTerm {n : ℕ} :
    ∀ {c : ℕ} {t : arithLang.Term (Empty ⊕ Fin n)}, decodeTerm n c = some t → encodeTerm t = c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro t h
    rw [decodeTerm] at h
    by_cases h1 : c = 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; rw [← h, h1]; rfl
    · simp only [h1, ↓reduceIte] at h
      by_cases h0 : c % 5 = 0
      · simp only [h0, ↓reduceIte] at h
        split_ifs at h with hlt
        simp only [Option.some.injEq] at h; rw [← h]
        simp [bvar, encodeTerm]; omega
      · simp only [h0, ↓reduceIte] at h
        by_cases h2 : c % 5 = 2
        · simp only [h2, ↓reduceDIte, Option.map_eq_some_iff] at h
          obtain ⟨u, hu, rfl⟩ := h
          have hu' := ih (c / 5) (by omega) hu
          simp [succTerm, encodeTerm, hu']; omega
        · simp only [h2, ↓reduceDIte] at h
          by_cases h3 : c % 5 = 3
          · simp only [h3, ↓reduceDIte] at h
            cases hd1 : decodeTerm n (c / 5).unpair.1 <;>
              cases hd2 : decodeTerm n (c / 5).unpair.2 <;>
              simp [hd1, hd2] at h
            rename_i t₁ t₂; rw [← h]
            have e1 := ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)) hd1
            have e2 := ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)) hd2
            change 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 3 = c
            rw [e1, e2, Nat.pair_unpair]; omega
          · simp only [h3, ↓reduceDIte] at h
            by_cases h4 : c % 5 = 4
            · simp only [h4, ↓reduceDIte] at h
              cases hd1 : decodeTerm n (c / 5).unpair.1 <;>
                cases hd2 : decodeTerm n (c / 5).unpair.2 <;>
                simp [hd1, hd2] at h
              rename_i t₁ t₂; rw [← h]
              have e1 := ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)) hd1
              have e2 := ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)) hd2
              change 5 * Nat.pair (encodeTerm t₁) (encodeTerm t₂) + 4 = c
              rw [e1, e2, Nat.pair_unpair]; omega
            · simp [h4] at h

/-- Canonical partial decoder for `encodeBoundedFormula`. -/
def decodeBF : (n c : ℕ) → Option (arithLang.BoundedFormula Empty n)
  | _, 0 => some .falsum
  | n, c + 1 =>
    let k := c + 1
    if k % 4 = 1 then
      match decodeTerm n (k / 4).unpair.1, decodeTerm n (k / 4).unpair.2 with
      | some t₁, some t₂ => some (.equal t₁ t₂)
      | _, _ => none
    else if h2 : k % 4 = 2 then
      have hp1 : (k / 4).unpair.1 < c + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hp2 : (k / 4).unpair.2 < c + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      match decodeBF n (k / 4).unpair.1, decodeBF n (k / 4).unpair.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    else if h3 : k % 4 = 3 then
      have hp : k / 4 < c + 1 := by omega
      (decodeBF (n + 1) (k / 4)).map .all
    else none
termination_by _ c => c

lemma decodeBF_encodeBF : ∀ {n : ℕ} (φ : arithLang.BoundedFormula Empty n),
    decodeBF n (encodeBoundedFormula φ) = some φ
  | _, .falsum => by simp [encodeBoundedFormula, decodeBF]
  | _, .rel r _ => nomatch r
  | n, .equal t₁ t₂ => by
    set p := Nat.pair (encodeTerm t₁) (encodeTerm t₂)
    change decodeBF n ((4 * p) + 1) = some (.equal t₁ t₂)
    rw [decodeBF, if_pos (by omega)]
    simp [show (4 * p + 1) / 4 = p by omega, p, Nat.unpair_pair, decodeTerm_encodeTerm]
  | n, .imp φ ψ => by
    set p := Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)
    change decodeBF n ((4 * p + 1) + 1) = some (.imp φ ψ)
    rw [decodeBF, if_neg (by omega), dif_pos (by omega)]
    simp [show (4 * p + 1 + 1) / 4 = p by omega, p, Nat.unpair_pair,
      decodeBF_encodeBF φ, decodeBF_encodeBF ψ]
  | n, .all φ => by
    set a := encodeBoundedFormula φ
    change decodeBF n ((4 * a + 2) + 1) = some (.all φ)
    rw [decodeBF, if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp [show (4 * a + 2 + 1) / 4 = a by omega, a, decodeBF_encodeBF φ]

lemma encodeBF_of_decodeBF :
    ∀ {c n : ℕ} {φ : arithLang.BoundedFormula Empty n},
      decodeBF n c = some φ → encodeBoundedFormula φ = c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro n φ h
    cases c with
    | zero => simp [decodeBF] at h; subst h; rfl
    | succ c' =>
      rw [decodeBF] at h
      by_cases h1 : (c' + 1) % 4 = 1
      · rw [if_pos h1] at h
        cases hd1 : decodeTerm n ((c' + 1) / 4).unpair.1 with
        | none => rw [hd1] at h; cases h
        | some t₁ =>
          cases hd2 : decodeTerm n ((c' + 1) / 4).unpair.2 with
          | none => rw [hd1, hd2] at h; cases h
          | some t₂ =>
            rw [hd1, hd2, Option.some.injEq] at h; rw [← h]
            simp [encodeBoundedFormula, encodeTerm_of_decodeTerm hd1,
              encodeTerm_of_decodeTerm hd2, Nat.pair_unpair]; omega
      · rw [if_neg h1] at h
        by_cases h2 : (c' + 1) % 4 = 2
        · rw [dif_pos h2] at h
          cases hd1 : decodeBF n ((c' + 1) / 4).unpair.1 with
          | none => rw [hd1] at h; cases h
          | some φ₁ =>
            cases hd2 : decodeBF n ((c' + 1) / 4).unpair.2 with
            | none => rw [hd1, hd2] at h; cases h
            | some φ₂ =>
              rw [hd1, hd2, Option.some.injEq] at h; rw [← h]
              have e1 := ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)) hd1
              have e2 := ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)) hd2
              simp [encodeBoundedFormula, e1, e2, Nat.pair_unpair]; omega
        · rw [dif_neg h2] at h
          by_cases h3 : (c' + 1) % 4 = 3
          · rw [dif_pos h3, Option.map_eq_some_iff] at h
            obtain ⟨ψ, hψ, rfl⟩ := h
            have e1 := ih ((c' + 1) / 4) (by omega) hψ
            simp [encodeBoundedFormula, e1]; omega
          · rw [dif_neg h3] at h; cases h

lemma encodeBF_inj {n : ℕ} {φ ψ : arithLang.BoundedFormula Empty n}
    (h : encodeBoundedFormula φ = encodeBoundedFormula ψ) : φ = ψ := by
  have h1 := decodeBF_encodeBF φ
  rw [h, decodeBF_encodeBF ψ] at h1
  exact (Option.some.inj h1).symm

lemma encodeSentence_inj {σ τ : arithLang.Sentence}
    (h : encodeSentence σ = encodeSentence τ) : σ = τ :=
  encodeBF_inj h

def decodeSentence : ℕ → Option arithLang.Sentence := decodeBF 0

lemma decodeSentence_encodeSentence (σ : arithLang.Sentence) :
    decodeSentence (encodeSentence σ) = some σ :=
  decodeBF_encodeBF σ

lemma encodeSentence_of_decodeSentence {c : ℕ} {σ : arithLang.Sentence}
    (h : decodeSentence c = some σ) : encodeSentence σ = c :=
  encodeBF_of_decodeBF h

/-- Primitive recursive minimum-context validator for term codes (`0` = invalid,
`r > 0` = valid in context `n` iff `r ≤ n + 1`). -/
def minBoundTermStep (_ : Unit) (c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 1 then 1
  else if c % 5 = 0 then c / 5 + 2
  else if c % 5 = 2 then tbl.getD (c / 5) 0
  else if c % 5 = 3 ∨ c % 5 = 4 then
    let r₁ := tbl.getD (c / 5).unpair.1 0
    let r₂ := tbl.getD (c / 5).unpair.2 0
    if r₁ = 0 ∨ r₂ = 0 then 0 else max r₁ r₂
  else 0

def minBoundTerm (c : ℕ) : ℕ := covRec minBoundTermStep () c

lemma primrec_minBoundTerm : Primrec minBoundTerm := by
  have hstep : Primrec fun q : Unit × ℕ × List ℕ => minBoundTermStep q.1 q.2.1 q.2.2 := by
    have hc : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : Unit × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
    have hd : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 / 5 :=
      Primrec.nat_div.comp hc (Primrec.const 5)
    have hm : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 % 5 :=
      Primrec.nat_mod.comp hc (Primrec.const 5)
    have hr1 : Primrec fun q : Unit × ℕ × List ℕ => q.2.2.getD (q.2.1 / 5).unpair.1 0 :=
      primrec_listGetD0.comp hl (primrec_unpair1.comp hd)
    have hr2 : Primrec fun q : Unit × ℕ × List ℕ => q.2.2.getD (q.2.1 / 5).unpair.2 0 :=
      primrec_listGetD0.comp hl (primrec_unpair2.comp hd)
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 1)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
      (Primrec.nat_add.comp hd (Primrec.const 2)) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
      (primrec_listGetD0.comp hl hd) ?_
    refine Primrec.ite
      ((Primrec.eq.comp hm (Primrec.const 3)).or (Primrec.eq.comp hm (Primrec.const 4)))
      (Primrec.ite
        ((Primrec.eq.comp hr1 (Primrec.const 0)).or (Primrec.eq.comp hr2 (Primrec.const 0)))
        (Primrec.const 0) (Primrec.nat_max.comp hr1 hr2))
      (Primrec.const 0)
  exact (primrec_covRec hstep).comp (Primrec.const ()) Primrec.id

def isTermCode (n c : ℕ) : Bool :=
  decide (minBoundTerm c ≠ 0 ∧ minBoundTerm c ≤ n + 1)

lemma primrec_isTermCode : Primrec₂ isTermCode := by
  have hm : Primrec fun p : ℕ × ℕ => minBoundTerm p.2 := primrec_minBoundTerm.comp Primrec.snd
  have hp1 : PrimrecPred fun p : ℕ × ℕ => minBoundTerm p.2 ≠ 0 :=
    (Primrec.eq.comp hm (Primrec.const 0)).not
  have hp2 : PrimrecPred fun p : ℕ × ℕ => minBoundTerm p.2 ≤ p.1 + 1 :=
    Primrec.nat_le.comp hm (Primrec.succ.comp Primrec.fst)
  exact (hp1.and hp2).decide

lemma maxBound_iff {r₁ r₂ B : ℕ} :
    ((if r₁ = 0 ∨ r₂ = 0 then 0 else max r₁ r₂) ≠ 0 ∧
      (if r₁ = 0 ∨ r₂ = 0 then 0 else max r₁ r₂) ≤ B) ↔
      (r₁ ≠ 0 ∧ r₁ ≤ B) ∧ (r₂ ≠ 0 ∧ r₂ ≤ B) := by
  by_cases hz : r₁ = 0 ∨ r₂ = 0
  · rw [if_pos hz]; rcases hz with rfl | rfl <;> simp
  · rw [if_neg hz, Nat.max_le]; omega

lemma isTermCode_iff (n c : ℕ) :
    isTermCode n c = true ↔ (decodeTerm n c).isSome = true := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    simp only [isTermCode, decide_eq_true_eq, minBoundTerm, covRec, minBoundTermStep]
    rw [decodeTerm]
    by_cases h1 : c = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h0 : c % 5 = 0
      · simp only [h0, ↓reduceIte]
        by_cases hlt : c / 5 < n <;> simp [hlt] <;> omega
      · simp only [h0, ↓reduceIte]
        by_cases h2 : c % 5 = 2
        · have hlt : c / 5 < c := by omega
          have hi := ih (c / 5) hlt
          simp only [isTermCode, decide_eq_true_eq] at hi
          simp only [h2, ↓reduceIte, ↓reduceDIte, covTable_getD _ _ hlt, Option.isSome_map]
          exact hi
        · simp only [h2, ↓reduceIte, ↓reduceDIte]
          by_cases h3 : c % 5 = 3
          · have hp1 : (c / 5).unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
            have hp2 : (c / 5).unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
            have i1 := ih _ hp1; have i2 := ih _ hp2
            simp only [isTermCode, decide_eq_true_eq] at i1 i2
            simp only [h3, true_or, ↓reduceIte, ↓reduceDIte,
              covTable_getD _ _ hp1, covTable_getD _ _ hp2]
            change (if minBoundTerm (c / 5).unpair.1 = 0 ∨ minBoundTerm (c / 5).unpair.2 = 0
              then 0 else max (minBoundTerm (c / 5).unpair.1) (minBoundTerm (c / 5).unpair.2)) ≠ 0 ∧
              _ ↔ _
            have hrhs : (match decodeTerm n (c / 5).unpair.1, decodeTerm n (c / 5).unpair.2 with
                | some t₁, some t₂ => some (addTerm t₁ t₂) | _, _ => none).isSome = true ↔
                (decodeTerm n (c / 5).unpair.1).isSome = true ∧
                  (decodeTerm n (c / 5).unpair.2).isSome = true := by
              cases decodeTerm n (c / 5).unpair.1 <;>
                cases decodeTerm n (c / 5).unpair.2 <;> simp
            rw [hrhs, ← i1, ← i2]; exact maxBound_iff
          · simp only [h3, false_or, ↓reduceDIte]
            by_cases h4 : c % 5 = 4
            · have hp1 : (c / 5).unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
              have hp2 : (c / 5).unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
              have i1 := ih _ hp1; have i2 := ih _ hp2
              simp only [isTermCode, decide_eq_true_eq] at i1 i2
              simp only [h4, ↓reduceIte, ↓reduceDIte,
                covTable_getD _ _ hp1, covTable_getD _ _ hp2]
              have hrhs : (match decodeTerm n (c / 5).unpair.1, decodeTerm n (c / 5).unpair.2 with
                  | some t₁, some t₂ => some (mulTerm t₁ t₂) | _, _ => none).isSome = true ↔
                  (decodeTerm n (c / 5).unpair.1).isSome = true ∧
                    (decodeTerm n (c / 5).unpair.2).isSome = true := by
                cases decodeTerm n (c / 5).unpair.1 <;>
                  cases decodeTerm n (c / 5).unpair.2 <;> simp
              rw [hrhs, ← i1, ← i2]; exact maxBound_iff
            · simp [h4]

lemma isTermCode_exists (n c : ℕ) :
    isTermCode n c = true ↔ ∃ t : arithLang.Term (Empty ⊕ Fin n), encodeTerm t = c := by
  rw [isTermCode_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, encodeTerm_of_decodeTerm ht⟩,
    fun ⟨t, ht⟩ => ⟨t, ht ▸ decodeTerm_encodeTerm t⟩⟩

/-- Primitive recursive minimum-context validator for formula codes (`0` = invalid,
`r > 0` = valid in context `n` iff `r ≤ n + 1`). -/
def minBoundBFStep (_ : Unit) (c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 0 then 1
  else if c % 4 = 1 then
    let r₁ := minBoundTerm (c / 4).unpair.1
    let r₂ := minBoundTerm (c / 4).unpair.2
    if r₁ = 0 ∨ r₂ = 0 then 0 else max r₁ r₂
  else if c % 4 = 2 then
    let r₁ := tbl.getD (c / 4).unpair.1 0
    let r₂ := tbl.getD (c / 4).unpair.2 0
    if r₁ = 0 ∨ r₂ = 0 then 0 else max r₁ r₂
  else if c % 4 = 3 then
    let r := tbl.getD (c / 4) 0
    if r = 0 then 0 else max 1 (r - 1)
  else 0

def minBoundBF (c : ℕ) : ℕ := covRec minBoundBFStep () c

lemma primrec_minBoundBF : Primrec minBoundBF := by
  have hstep : Primrec fun q : Unit × ℕ × List ℕ => minBoundBFStep q.1 q.2.1 q.2.2 := by
    have hc : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : Unit × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
    have hd : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 / 4 :=
      Primrec.nat_div.comp hc (Primrec.const 4)
    have hm : Primrec fun q : Unit × ℕ × List ℕ => q.2.1 % 4 :=
      Primrec.nat_mod.comp hc (Primrec.const 4)
    have ht1 := primrec_minBoundTerm.comp (primrec_unpair1.comp hd)
    have ht2 := primrec_minBoundTerm.comp (primrec_unpair2.comp hd)
    have hr1 := primrec_listGetD0.comp hl (primrec_unpair1.comp hd)
    have hr2 := primrec_listGetD0.comp hl (primrec_unpair2.comp hd)
    have hr := primrec_listGetD0.comp hl hd
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 1))
      (Primrec.ite
        ((Primrec.eq.comp ht1 (Primrec.const 0)).or (Primrec.eq.comp ht2 (Primrec.const 0)))
        (Primrec.const 0) (Primrec.nat_max.comp ht1 ht2)) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
      (Primrec.ite
        ((Primrec.eq.comp hr1 (Primrec.const 0)).or (Primrec.eq.comp hr2 (Primrec.const 0)))
        (Primrec.const 0) (Primrec.nat_max.comp hr1 hr2)) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3))
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_max.comp (Primrec.const 1) (Primrec.pred.comp hr)))
      (Primrec.const 0)
  exact (primrec_covRec hstep).comp (Primrec.const ()) Primrec.id

def isBFCode (n c : ℕ) : Bool :=
  decide (minBoundBF c ≠ 0 ∧ minBoundBF c ≤ n + 1)

lemma primrec_isBFCode : Primrec₂ isBFCode := by
  have hm : Primrec fun p : ℕ × ℕ => minBoundBF p.2 := primrec_minBoundBF.comp Primrec.snd
  exact (((Primrec.eq.comp hm (Primrec.const 0)).not).and
    (Primrec.nat_le.comp hm (Primrec.succ.comp Primrec.fst))).decide

lemma isBFCode_iff : ∀ (c n : ℕ),
    isBFCode n c = true ↔ (decodeBF n c).isSome = true := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro n
    simp only [isBFCode, decide_eq_true_eq, minBoundBF, covRec, minBoundBFStep]
    cases c with
    | zero => simp [decodeBF]
    | succ c' =>
      rw [decodeBF, if_neg (Nat.succ_ne_zero c')]
      by_cases h1 : (c' + 1) % 4 = 1
      · rw [if_pos h1, if_pos h1]
        have hrhs : (match decodeTerm n ((c' + 1) / 4).unpair.1,
              decodeTerm n ((c' + 1) / 4).unpair.2 with
            | some t₁, some t₂ => some (BoundedFormula.equal t₁ t₂)
            | _, _ => none).isSome = true ↔
            (decodeTerm n ((c' + 1) / 4).unpair.1).isSome = true ∧
              (decodeTerm n ((c' + 1) / 4).unpair.2).isSome = true := by
          cases decodeTerm n ((c' + 1) / 4).unpair.1 <;>
            cases decodeTerm n ((c' + 1) / 4).unpair.2 <;> simp
        rw [hrhs, ← isTermCode_iff, ← isTermCode_iff]
        simp only [isTermCode, decide_eq_true_eq]
        exact maxBound_iff
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : (c' + 1) % 4 = 2
        · have hp1 : ((c' + 1) / 4).unpair.1 < c' + 1 :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hp2 : ((c' + 1) / 4).unpair.2 < c' + 1 :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          have i1 := ih _ hp1 n; have i2 := ih _ hp2 n
          simp only [isBFCode, decide_eq_true_eq] at i1 i2
          rw [if_pos h2, dif_pos h2]
          simp only [covTable_getD _ _ hp1, covTable_getD _ _ hp2]
          have hrhs : (match decodeBF n ((c' + 1) / 4).unpair.1,
                decodeBF n ((c' + 1) / 4).unpair.2 with
              | some φ, some ψ => some (φ.imp ψ) | _, _ => none).isSome = true ↔
              (decodeBF n ((c' + 1) / 4).unpair.1).isSome = true ∧
                (decodeBF n ((c' + 1) / 4).unpair.2).isSome = true := by
            cases decodeBF n ((c' + 1) / 4).unpair.1 <;>
              cases decodeBF n ((c' + 1) / 4).unpair.2 <;> simp
          rw [hrhs, ← i1, ← i2]; exact maxBound_iff
        · rw [if_neg h2, dif_neg h2]
          by_cases h3 : (c' + 1) % 4 = 3
          · have hp : (c' + 1) / 4 < c' + 1 := by omega
            have i1 := ih ((c' + 1) / 4) hp (n + 1)
            simp only [isBFCode, decide_eq_true_eq] at i1
            rw [if_pos h3, dif_pos h3]
            simp only [covTable_getD _ _ hp, Option.isSome_map, ← i1]
            set r := covRec minBoundBFStep () ((c' + 1) / 4)
            have hr : minBoundBF ((c' + 1) / 4) = r := rfl
            rw [hr]
            by_cases hz : r = 0
            · rw [if_pos hz]; simp [hz]
            · rw [if_neg hz, Nat.max_le]; omega
          · rw [if_neg h3, dif_neg h3]; simp

lemma isBFCode_exists (n c : ℕ) :
    isBFCode n c = true ↔ ∃ φ : arithLang.BoundedFormula Empty n, encodeBoundedFormula φ = c := by
  rw [isBFCode_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨φ, hφ⟩ => ⟨φ, encodeBF_of_decodeBF hφ⟩,
    fun ⟨φ, hφ⟩ => ⟨φ, hφ ▸ decodeBF_encodeBF φ⟩⟩

/-- Code-level variable lifting `liftFinAt k` on terms and formulas. -/
def liftTermCodeStep (k c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 1 then 1
  else if c % 5 = 0 then
    let i := c / 5
    if i < k then 5 * i else 5 * (i + 1)
  else if c % 5 = 2 then 5 * tbl.getD (c / 5) 0 + 2
  else if c % 5 = 3 then
    5 * Nat.pair (tbl.getD (c / 5).unpair.1 0) (tbl.getD (c / 5).unpair.2 0) + 3
  else if c % 5 = 4 then
    5 * Nat.pair (tbl.getD (c / 5).unpair.1 0) (tbl.getD (c / 5).unpair.2 0) + 4
  else 0

def liftTermCode : ℕ → ℕ → ℕ := covRec liftTermCodeStep

lemma primrec_liftTermCode : Primrec₂ liftTermCode := by
  refine primrec_covRec ?_
  have hk : Primrec fun q : ℕ × ℕ × List ℕ => q.1 := Primrec.fst
  have hc : Primrec fun q : ℕ × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun q : ℕ × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hd := Primrec.nat_div.comp hc (Primrec.const 5)
  have hm := Primrec.nat_mod.comp hc (Primrec.const 5)
  have hp := primrec_natPair.comp
    (primrec_listGetD0.comp hl (primrec_unpair1.comp hd))
    (primrec_listGetD0.comp hl (primrec_unpair2.comp hd))
  refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 1)) (Primrec.const 1) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
    (Primrec.ite (Primrec.nat_lt.comp hd hk)
      (Primrec.nat_mul.comp (Primrec.const 5) hd)
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.succ.comp hd))) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (primrec_listGetD0.comp hl hd))
      (Primrec.const 2)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hp) (Primrec.const 3)) ?_
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 4))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hp) (Primrec.const 4))
    (Primrec.const 0)

lemma liftTermCode_eq {n : ℕ} (k : ℕ) (t : arithLang.Term (Empty ⊕ Fin n)) :
    encodeTerm (t.relabel (Sum.map id (liftFinAt k))) = liftTermCode k (encodeTerm t) := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr i =>
      change 5 * (liftFinAt k i).val = liftTermCode k (5 * i.val)
      conv_rhs =>
        rw [liftTermCode, covRec, liftTermCodeStep,
          if_neg (by omega), if_pos (by omega)]
      dsimp only [liftFinAt]
      rw [show 5 * i.val / 5 = i.val by omega]
      by_cases hlt : i.val < k <;> simp [hlt]
  | func f ts ih =>
    cases f with
    | zero => rfl
    | succ =>
      set a := encodeTerm (ts 0)
      change 5 * encodeTerm ((ts 0).relabel _) + 2 = liftTermCode k (5 * a + 2)
      rw [ih 0]
      conv_rhs =>
        rw [liftTermCode, covRec, liftTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (5 * a + 2) / 5 = a by omega, covTable_getD _ _ (by omega)]; rfl
    | add =>
      set a := encodeTerm (ts 0); set b := encodeTerm (ts 1); set p := Nat.pair a b
      have hpa : a < 5 * p + 3 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
      have hpb : b < 5 * p + 3 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
      change 5 * Nat.pair (encodeTerm ((ts 0).relabel _)) (encodeTerm ((ts 1).relabel _)) + 3 =
        liftTermCode k (5 * p + 3)
      rw [ih 0, ih 1]
      conv_rhs =>
        rw [liftTermCode, covRec, liftTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (5 * p + 3) / 5 = p by omega]
      simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl
    | mul =>
      set a := encodeTerm (ts 0); set b := encodeTerm (ts 1); set p := Nat.pair a b
      have hpa : a < 5 * p + 4 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
      have hpb : b < 5 * p + 4 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
      change 5 * Nat.pair (encodeTerm ((ts 0).relabel _)) (encodeTerm ((ts 1).relabel _)) + 4 =
        liftTermCode k (5 * p + 4)
      rw [ih 0, ih 1]
      conv_rhs =>
        rw [liftTermCode, covRec, liftTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      rw [show (5 * p + 4) / 5 = p by omega]
      simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl

lemma encodeTerm_weakenTerm {n : ℕ} (u : arithLang.Term (Empty ⊕ Fin n)) :
    encodeTerm (weakenTerm u) = encodeTerm u := by
  induction u with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr _ => rfl
  | func f ts ih =>
    cases f with
    | zero => rfl
    | succ => exact congrArg (fun z => 5 * z + 2) (ih 0)
    | add => exact congrArg (fun p => 5 * p + 3) (congrArg₂ Nat.pair (ih 0) (ih 1))
    | mul => exact congrArg (fun p => 5 * p + 4) (congrArg₂ Nat.pair (ih 0) (ih 1))

def liftBFCodeStep (k c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 0 then 0
  else if c % 4 = 1 then
    4 * Nat.pair (liftTermCode k (c / 4).unpair.1) (liftTermCode k (c / 4).unpair.2) + 1
  else if c % 4 = 2 then
    4 * Nat.pair (tbl.getD (c / 4).unpair.1 0) (tbl.getD (c / 4).unpair.2 0) + 2
  else if c % 4 = 3 then
    4 * tbl.getD (c / 4) 0 + 3
  else 0

def liftBFCode : ℕ → ℕ → ℕ := covRec liftBFCodeStep

lemma primrec_liftBFCode : Primrec₂ liftBFCode := by
  refine primrec_covRec ?_
  have hk : Primrec fun q : ℕ × ℕ × List ℕ => q.1 := Primrec.fst
  have hc : Primrec fun q : ℕ × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun q : ℕ × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hd := Primrec.nat_div.comp hc (Primrec.const 4)
  have hm := Primrec.nat_mod.comp hc (Primrec.const 4)
  refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 0) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_natPair.comp
        (primrec_liftTermCode.comp hk (primrec_unpair1.comp hd))
        (primrec_liftTermCode.comp hk (primrec_unpair2.comp hd)))) (Primrec.const 1)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_natPair.comp
        (primrec_listGetD0.comp hl (primrec_unpair1.comp hd))
        (primrec_listGetD0.comp hl (primrec_unpair2.comp hd)))) (Primrec.const 2)) ?_
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 3))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrec_listGetD0.comp hl hd))
      (Primrec.const 3))
    (Primrec.const 0)

lemma liftBFCode_eq : ∀ {n : ℕ} (k : ℕ) (φ : arithLang.BoundedFormula Empty n),
    encodeBoundedFormula (liftFormulaAt k φ) = liftBFCode k (encodeBoundedFormula φ)
  | _, _, .falsum => rfl
  | _, _, .rel r _ => nomatch r
  | _, k, .equal t₁ t₂ => by
    set p := Nat.pair (encodeTerm t₁) (encodeTerm t₂)
    change 4 * Nat.pair (encodeTerm (t₁.relabel _)) (encodeTerm (t₂.relabel _)) + 1 =
      liftBFCode k (4 * p + 1)
    rw [liftTermCode_eq, liftTermCode_eq]
    conv_rhs => rw [liftBFCode, covRec, liftBFCodeStep, if_neg (by omega), if_pos (by omega)]
    rw [show (4 * p + 1) / 4 = p by omega]; simp [p]
  | _, k, .imp φ ψ => by
    set a := encodeBoundedFormula φ; set b := encodeBoundedFormula ψ; set p := Nat.pair a b
    have hpa : a < 4 * p + 2 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
    have hpb : b < 4 * p + 2 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
    change 4 * Nat.pair (encodeBoundedFormula (liftFormulaAt k φ))
        (encodeBoundedFormula (liftFormulaAt k ψ)) + 2 = liftBFCode k (4 * p + 2)
    rw [liftBFCode_eq k φ, liftBFCode_eq k ψ]
    conv_rhs =>
      rw [liftBFCode, covRec, liftBFCodeStep,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show (4 * p + 2) / 4 = p by omega]
    simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl
  | _, k, .all φ => by
    set a := encodeBoundedFormula φ
    change 4 * encodeBoundedFormula (liftFormulaAt k φ) + 3 = liftBFCode k (4 * a + 3)
    rw [liftBFCode_eq k φ]
    conv_rhs =>
      rw [liftBFCode, covRec, liftBFCodeStep,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show (4 * a + 3) / 4 = a by omega, covTable_getD _ _ (by omega)]; rfl

def embedSentCode : ℕ → ℕ → ℕ
  | 0, sc => sc
  | n + 1, sc => liftBFCode n (embedSentCode n sc)

lemma primrec_embedSentCode : Primrec₂ embedSentCode := by
  have h : Primrec fun p : ℕ × ℕ => embedSentCode p.1 p.2 :=
    (Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.1) Primrec.fst Primrec.snd
      (primrec_liftBFCode.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ⟨n, sc⟩ => by
          dsimp only
          induction n with
          | zero => rfl
          | succ n ih => dsimp only [embedSentCode] at ih ⊢; rw [ih]
  exact h.to₂

lemma embedSentCode_eq : ∀ (n : ℕ) (σ : arithLang.Sentence),
    encodeBoundedFormula (embedSentence n σ) = embedSentCode n (encodeSentence σ)
  | 0, _ => rfl
  | n + 1, σ => by
    simp [embedSentence, weakenFormula, liftBFCode_eq, embedSentCode, embedSentCode_eq n σ]

/-- Code-level capture-avoiding substitution `substFormulaAt k u` on terms and formulas. -/
def substTermCodeStep (p : ℕ × ℕ) (c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 1 then 1
  else if c % 5 = 0 then
    let i := c / 5
    if i < p.1 then 5 * i else if p.1 < i then 5 * (i - 1) else p.2
  else if c % 5 = 2 then 5 * tbl.getD (c / 5) 0 + 2
  else if c % 5 = 3 then
    5 * Nat.pair (tbl.getD (c / 5).unpair.1 0) (tbl.getD (c / 5).unpair.2 0) + 3
  else if c % 5 = 4 then
    5 * Nat.pair (tbl.getD (c / 5).unpair.1 0) (tbl.getD (c / 5).unpair.2 0) + 4
  else 0

def substTermCode : ℕ × ℕ → ℕ → ℕ := covRec substTermCodeStep

lemma primrec_substTermCode : Primrec₂ substTermCode := by
  refine primrec_covRec ?_
  have hk : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hu : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hc : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hd := Primrec.nat_div.comp hc (Primrec.const 5)
  have hm := Primrec.nat_mod.comp hc (Primrec.const 5)
  have hp := primrec_natPair.comp
    (primrec_listGetD0.comp hl (primrec_unpair1.comp hd))
    (primrec_listGetD0.comp hl (primrec_unpair2.comp hd))
  refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 1)) (Primrec.const 1) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
    (Primrec.ite (Primrec.nat_lt.comp hd hk)
      (Primrec.nat_mul.comp (Primrec.const 5) hd)
      (Primrec.ite (Primrec.nat_lt.comp hk hd)
        (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.pred.comp hd)) hu)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (primrec_listGetD0.comp hl hd))
      (Primrec.const 2)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hp) (Primrec.const 3)) ?_
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 4))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hp) (Primrec.const 4))
    (Primrec.const 0)

lemma substTermCode_eq {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n))
    (t : arithLang.Term (Empty ⊕ Fin (n + 1))) :
    encodeTerm (substTermAt k u t) = substTermCode (k.val, encodeTerm u) (encodeTerm t) := by
  induction t with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr i =>
      simp only [substTermAt, Term.subst, encodeTerm, substTermCode, covRec, substTermCodeStep,
        show 5 * i.val ≠ 1 by omega, show 5 * i.val % 5 = 0 by omega,
        show 5 * i.val / 5 = i.val by omega, ↓reduceIte]
      by_cases h1 : i.val < k.val
      · simp [h1, encodeTerm]
      · by_cases h2 : k.val < i.val <;> simp [h1, h2, encodeTerm]
  | func f ts ih =>
    cases f with
    | zero => rfl
    | succ =>
      set a := encodeTerm (ts 0)
      change 5 * encodeTerm (substTermAt k u (ts 0)) + 2 =
        substTermCode (k.val, encodeTerm u) (5 * a + 2)
      rw [ih 0]
      conv_rhs =>
        rw [substTermCode, covRec, substTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (5 * a + 2) / 5 = a by omega, covTable_getD _ _ (by omega)]; rfl
    | add =>
      set a := encodeTerm (ts 0); set b := encodeTerm (ts 1); set p := Nat.pair a b
      have hpa : a < 5 * p + 3 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
      have hpb : b < 5 * p + 3 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
      change 5 * Nat.pair (encodeTerm (substTermAt k u (ts 0)))
          (encodeTerm (substTermAt k u (ts 1))) + 3 =
        substTermCode (k.val, encodeTerm u) (5 * p + 3)
      rw [ih 0, ih 1]
      conv_rhs =>
        rw [substTermCode, covRec, substTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (5 * p + 3) / 5 = p by omega]
      simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl
    | mul =>
      set a := encodeTerm (ts 0); set b := encodeTerm (ts 1); set p := Nat.pair a b
      have hpa : a < 5 * p + 4 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
      have hpb : b < 5 * p + 4 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
      change 5 * Nat.pair (encodeTerm (substTermAt k u (ts 0)))
          (encodeTerm (substTermAt k u (ts 1))) + 4 =
        substTermCode (k.val, encodeTerm u) (5 * p + 4)
      rw [ih 0, ih 1]
      conv_rhs =>
        rw [substTermCode, covRec, substTermCodeStep,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      rw [show (5 * p + 4) / 5 = p by omega]
      simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl

def substBFCodeStep (p : ℕ × ℕ) (c : ℕ) (tbl : List ℕ) : ℕ :=
  if c = 0 then 0
  else if c % 4 = 1 then
    4 * Nat.pair (substTermCode p (c / 4).unpair.1) (substTermCode p (c / 4).unpair.2) + 1
  else if c % 4 = 2 then
    4 * Nat.pair (tbl.getD (c / 4).unpair.1 0) (tbl.getD (c / 4).unpair.2 0) + 2
  else if c % 4 = 3 then
    4 * tbl.getD (c / 4) 0 + 3
  else 0

def substBFCode : ℕ × ℕ → ℕ → ℕ := covRec substBFCodeStep

lemma primrec_substBFCode : Primrec₂ substBFCode := by
  refine primrec_covRec ?_
  have hp : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.1 := Primrec.fst
  have hc : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun q : (ℕ × ℕ) × ℕ × List ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hd := Primrec.nat_div.comp hc (Primrec.const 4)
  have hm := Primrec.nat_mod.comp hc (Primrec.const 4)
  refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 0) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_natPair.comp
        (primrec_substTermCode.comp hp (primrec_unpair1.comp hd))
        (primrec_substTermCode.comp hp (primrec_unpair2.comp hd)))) (Primrec.const 1)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_natPair.comp
        (primrec_listGetD0.comp hl (primrec_unpair1.comp hd))
        (primrec_listGetD0.comp hl (primrec_unpair2.comp hd)))) (Primrec.const 2)) ?_
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 3))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrec_listGetD0.comp hl hd))
      (Primrec.const 3))
    (Primrec.const 0)

lemma substBFCode_eq : ∀ {n : ℕ} (k : Fin (n + 1)) (u : arithLang.Term (Empty ⊕ Fin n))
    (φ : arithLang.BoundedFormula Empty (n + 1)),
    encodeBoundedFormula (substFormulaAt k u φ) =
      substBFCode (k.val, encodeTerm u) (encodeBoundedFormula φ)
  | _, _, _, .falsum => by simp [substFormulaAt, encodeBoundedFormula, substBFCode, covRec,
      substBFCodeStep]
  | _, _, _, .rel r _ => nomatch r
  | _, k, u, .equal t₁ t₂ => by
    set p := Nat.pair (encodeTerm t₁) (encodeTerm t₂)
    rw [substFormulaAt, encodeBoundedFormula, encodeBoundedFormula,
      substTermCode_eq, substTermCode_eq]
    conv_rhs => rw [substBFCode, covRec, substBFCodeStep, if_neg (by omega), if_pos (by omega)]
    rw [show (4 * p + 1) / 4 = p by omega]; simp [p]
  | _, k, u, .imp φ ψ => by
    set a := encodeBoundedFormula φ; set b := encodeBoundedFormula ψ; set p := Nat.pair a b
    have hpa : a < 4 * p + 2 := lt_of_le_of_lt (Nat.left_le_pair a b) (by omega)
    have hpb : b < 4 * p + 2 := lt_of_le_of_lt (Nat.right_le_pair a b) (by omega)
    rw [substFormulaAt, encodeBoundedFormula, substBFCode_eq k u φ, substBFCode_eq k u ψ]
    change 4 * Nat.pair (substBFCode (k.val, encodeTerm u) a)
        (substBFCode (k.val, encodeTerm u) b) + 2 =
      substBFCode (k.val, encodeTerm u) (4 * p + 2)
    conv_rhs =>
      rw [substBFCode, covRec, substBFCodeStep,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show (4 * p + 2) / 4 = p by omega]
    simp only [p, Nat.unpair_pair, covTable_getD _ _ hpa, covTable_getD _ _ hpb]; rfl
  | _, k, u, .all φ => by
    set a := encodeBoundedFormula φ
    rw [substFormulaAt, encodeBoundedFormula,
      substBFCode_eq k.castSucc (weakenTerm u) φ, Fin.val_castSucc, encodeTerm_weakenTerm]
    change 4 * substBFCode (k.val, encodeTerm u) a + 3 =
      substBFCode (k.val, encodeTerm u) (4 * a + 3)
    conv_rhs =>
      rw [substBFCode, covRec, substBFCodeStep,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show (4 * a + 3) / 4 = a by omega, covTable_getD _ _ (by omega)]; rfl

def eqCode (a b : ℕ) : ℕ := 4 * Nat.pair a b + 1
def impCode (a b : ℕ) : ℕ := 4 * Nat.pair a b + 2
def allCode (a : ℕ) : ℕ := 4 * a + 3

lemma primrec_eqCode : Primrec₂ eqCode :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) primrec_natPair) (Primrec.const 1)

lemma primrec_impCode : Primrec₂ impCode :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) primrec_natPair) (Primrec.const 2)

lemma primrec_allCode : Primrec allCode :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 3)

/-- Primitive recursive Hilbert proof verifier: returns `Nat.pair n (encodeBoundedFormula φ) + 1`
if `prf` is a valid proof code of `φ` from `{ σ | encodeSentence σ ∈ axCodes }`, else `0`. -/
def checkProofStep (axCodes : List ℕ) (prf : ℕ) (tbl : List ℕ) : ℕ :=
  let tag := prf % 16
  let arg := prf / 16
  let n := arg.unpair.1
  let p := arg.unpair.2
  let a := p.unpair.1
  let b := p.unpair.2
  let c₁ := b.unpair.1
  let c₂ := b.unpair.2
  if tag = 1 then
    if decide (p ∈ axCodes) && isBFCode 0 p then Nat.pair n (embedSentCode n p) + 1 else 0
  else if tag = 2 then
    if isBFCode n a && isBFCode n b then Nat.pair n (impCode a (impCode b a)) + 1 else 0
  else if tag = 3 then
    if isBFCode n a && isBFCode n c₁ && isBFCode n c₂ then
      Nat.pair n (impCode (impCode a (impCode c₁ c₂)) (impCode (impCode a c₁) (impCode a c₂))) + 1
    else 0
  else if tag = 4 then
    if isBFCode n p then Nat.pair n (impCode (impCode (impCode p 0) 0) p) + 1 else 0
  else if tag = 5 then
    if isBFCode (n + 1) a && isTermCode n b then
      Nat.pair n (impCode (allCode a) (substBFCode (n, b) a)) + 1
    else 0
  else if tag = 6 then
    if isBFCode (n + 1) a && isBFCode (n + 1) b then
      Nat.pair n (impCode (allCode (impCode a b)) (impCode (allCode a) (allCode b))) + 1
    else 0
  else if tag = 7 then
    if isBFCode n p then Nat.pair n (impCode p (allCode (liftBFCode n p))) + 1 else 0
  else if tag = 8 then
    if isTermCode n p then Nat.pair n (eqCode p p) + 1 else 0
  else if tag = 9 then
    if isBFCode (n + 1) a && isTermCode n c₁ && isTermCode n c₂ then
      Nat.pair n (impCode (eqCode c₁ c₂)
        (impCode (substBFCode (n, c₁) a) (substBFCode (n, c₂) a))) + 1
    else 0
  else if tag = 10 then
    let r₁ := tbl.getD n 0
    let r₂ := tbl.getD p 0
    let n₁ := (r₁ - 1).unpair.1
    let f₁ := (r₁ - 1).unpair.2
    let n₂ := (r₂ - 1).unpair.1
    let f₂ := (r₂ - 1).unpair.2
    if r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ n₁ = n₂ ∧ f₁ % 4 = 2 ∧ (f₁ / 4).unpair.1 = f₂ then
      Nat.pair n₁ (f₁ / 4).unpair.2 + 1
    else 0
  else if tag = 11 then
    let r₁ := tbl.getD arg 0
    let n₁ := (r₁ - 1).unpair.1
    let f₁ := (r₁ - 1).unpair.2
    if r₁ ≠ 0 ∧ 1 ≤ n₁ then Nat.pair (n₁ - 1) (allCode f₁) + 1 else 0
  else 0

def checkProofRaw : List ℕ → ℕ → ℕ := covRec checkProofStep

lemma primrec_checkProofRaw : Primrec₂ checkProofRaw := by
  refine primrec_covRec ?_
  let Q := List ℕ × ℕ × List ℕ
  have hax : Primrec fun q : Q => q.1 := Primrec.fst
  have hprf : Primrec fun q : Q => q.2.1 := Primrec.fst.comp Primrec.snd
  have htbl : Primrec fun q : Q => q.2.2 := Primrec.snd.comp Primrec.snd
  have htag := Primrec.nat_mod.comp hprf (Primrec.const 16)
  have harg := Primrec.nat_div.comp hprf (Primrec.const 16)
  have hn := primrec_unpair1.comp harg
  have hn1 := Primrec.succ.comp hn
  have hp := primrec_unpair2.comp harg
  have ha := primrec_unpair1.comp hp
  have hb := primrec_unpair2.comp hp
  have hc1 := primrec_unpair1.comp hb
  have hc2 := primrec_unpair2.comp hb
  let mkRes (fn ff : Q → ℕ) (hfn : Primrec fn) (hff : Primrec ff) :
      Primrec fun q : Q => Nat.pair (fn q) (ff q) + 1 :=
    Primrec.succ.comp (primrec_natPair.comp hfn hff)
  let mkBool (fb : Q → Bool) (hfb : Primrec fb) (ft : Q → ℕ) (hft : Primrec ft) :
      Primrec fun q : Q => if fb q = true then ft q else 0 :=
    Primrec.ite (Primrec.eq.comp hfb (Primrec.const true)) hft (Primrec.const 0)
  have hand : ∀ {f g : Q → Bool}, Primrec f → Primrec g → Primrec fun q => f q && g q :=
    fun hf hg => Primrec.and.comp hf hg
  have hmem : Primrec fun q : Q => decide ((q.2.1 / 16).unpair.2 ∈ q.1) := by
    have hmem2 : Primrec fun p : ℕ × List ℕ => decide (p.1 ∈ p.2) := by
      have heq : (fun p : ℕ × List ℕ => decide (p.1 ∈ p.2)) =
          fun p => p.2.foldr (fun x acc => decide (p.1 = x) || acc) false := by
        funext ⟨a, l⟩; induction l with
        | nil => rfl
        | cons x tl ih => simp [← ih]
      rw [heq]
      exact Primrec.list_foldr Primrec.snd (Primrec.const false)
        (Primrec.or.comp
          ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).decide)
          (Primrec.snd.comp Primrec.snd)).to₂
    exact hmem2.comp (Primrec.pair hp hax)
  have hsub : ∀ {g : Q → ℕ}, Primrec g →
      Primrec fun q : Q =>
        substBFCode ((q.2.1 / 16).unpair.1, g q) (q.2.1 / 16).unpair.2.unpair.1 :=
    fun hg => primrec_substBFCode.comp (Primrec.pair hn hg) ha
  have hb1 := mkBool _ (hand hmem (primrec_isBFCode.comp (Primrec.const 0) hp)) _
    (mkRes _ _ hn (primrec_embedSentCode.comp hn hp))
  have hb2 := mkBool _ (hand (primrec_isBFCode.comp hn ha) (primrec_isBFCode.comp hn hb)) _
    (mkRes _ _ hn (primrec_impCode.comp ha (primrec_impCode.comp hb ha)))
  have hb3 := mkBool _ (hand (hand (primrec_isBFCode.comp hn ha) (primrec_isBFCode.comp hn hc1))
      (primrec_isBFCode.comp hn hc2)) _
    (mkRes _ _ hn (primrec_impCode.comp
      (primrec_impCode.comp ha (primrec_impCode.comp hc1 hc2))
      (primrec_impCode.comp (primrec_impCode.comp ha hc1) (primrec_impCode.comp ha hc2))))
  have hb4 := mkBool _ (primrec_isBFCode.comp hn hp) _
    (mkRes _ _ hn (primrec_impCode.comp
      (primrec_impCode.comp (primrec_impCode.comp hp (Primrec.const 0)) (Primrec.const 0)) hp))
  have hb5 := mkBool _ (hand (primrec_isBFCode.comp hn1 ha) (primrec_isTermCode.comp hn hb)) _
    (mkRes _ _ hn (primrec_impCode.comp (primrec_allCode.comp ha) (hsub hb)))
  have hb6 := mkBool _ (hand (primrec_isBFCode.comp hn1 ha) (primrec_isBFCode.comp hn1 hb)) _
    (mkRes _ _ hn (primrec_impCode.comp (primrec_allCode.comp (primrec_impCode.comp ha hb))
      (primrec_impCode.comp (primrec_allCode.comp ha) (primrec_allCode.comp hb))))
  have hb7 := mkBool _ (primrec_isBFCode.comp hn hp) _
    (mkRes _ _ hn (primrec_impCode.comp hp (primrec_allCode.comp (primrec_liftBFCode.comp hn hp))))
  have hb8 := mkBool _ (primrec_isTermCode.comp hn hp) _
    (mkRes _ _ hn (primrec_eqCode.comp hp hp))
  have hb9 := mkBool _ (hand (hand (primrec_isBFCode.comp hn1 ha) (primrec_isTermCode.comp hn hc1))
      (primrec_isTermCode.comp hn hc2)) _
    (mkRes _ _ hn (primrec_impCode.comp (primrec_eqCode.comp hc1 hc2)
      (primrec_impCode.comp (hsub hc1) (hsub hc2))))
  have hr1 := primrec_listGetD0.comp htbl hn
  have hr2 := primrec_listGetD0.comp htbl hp
  have hn1' := primrec_unpair1.comp (Primrec.pred.comp hr1)
  have hf1' := primrec_unpair2.comp (Primrec.pred.comp hr1)
  have hn2' := primrec_unpair1.comp (Primrec.pred.comp hr2)
  have hf2' := primrec_unpair2.comp (Primrec.pred.comp hr2)
  have hf1d := Primrec.nat_div.comp hf1' (Primrec.const 4)
  have hcond10 := (Primrec.eq.comp hr1 (Primrec.const 0)).not.and
    ((Primrec.eq.comp hr2 (Primrec.const 0)).not.and
      ((Primrec.eq.comp hn1' hn2').and
        ((Primrec.eq.comp (Primrec.nat_mod.comp hf1' (Primrec.const 4)) (Primrec.const 2)).and
          (Primrec.eq.comp (primrec_unpair1.comp hf1d) hf2'))))
  have hb10 := Primrec.ite hcond10
    (mkRes _ _ hn1' (primrec_unpair2.comp hf1d)) (Primrec.const 0)
  have hrg := primrec_listGetD0.comp htbl harg
  have hng := primrec_unpair1.comp (Primrec.pred.comp hrg)
  have hfg := primrec_unpair2.comp (Primrec.pred.comp hrg)
  have hb11 := Primrec.ite
    ((Primrec.eq.comp hrg (Primrec.const 0)).not.and (Primrec.nat_le.comp (Primrec.const 1) hng))
    (mkRes _ _ (Primrec.pred.comp hng) (primrec_allCode.comp hfg)) (Primrec.const 0)
  let tagIf (k : ℕ) {ft fe : Q → ℕ} (hft : Primrec ft) (hfe : Primrec fe) :
      Primrec fun q : Q => if q.2.1 % 16 = k then ft q else fe q :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const k)) hft hfe
  exact tagIf 1 hb1 (tagIf 2 hb2 (tagIf 3 hb3 (tagIf 4 hb4 (tagIf 5 hb5 (tagIf 6 hb6
    (tagIf 7 hb7 (tagIf 8 hb8 (tagIf 9 hb9 (tagIf 10 hb10 (tagIf 11 hb11 (Primrec.const 0)))))))))))

lemma checkProofRaw_sound (axCodes : List ℕ) :
    ∀ {prf n fc : ℕ}, checkProofRaw axCodes prf = Nat.pair n fc + 1 →
      ∃ φ : arithLang.BoundedFormula Empty n,
        encodeBoundedFormula φ = fc ∧
        Provable { σ : arithLang.Sentence | encodeSentence σ ∈ axCodes } φ := by
  intro prf
  induction prf using Nat.strongRecOn with
  | ind prf ih =>
    intro n fc h
    rw [checkProofRaw, covRec, checkProofStep] at h
    have pairInj : ∀ {n₁ f₁ n₂ f₂ : ℕ},
        Nat.pair n₁ f₁ + 1 = Nat.pair n₂ f₂ + 1 → n₁ = n₂ ∧ f₁ = f₂ := by
      intro n₁ f₁ n₂ f₂ he
      have hp : Nat.pair n₁ f₁ = Nat.pair n₂ f₂ := by omega
      exact ⟨by simpa using congrArg (fun z => z.unpair.1) hp,
        by simpa using congrArg (fun z => z.unpair.2) hp⟩
    by_cases ht1 : prf % 16 = 1
    · simp only [ht1, ↓reduceIte] at h; split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, isBFCode_exists] at hc
      obtain ⟨hn, hfc⟩ := pairInj h; subst hn
      obtain ⟨σ, hσ⟩ := hc.2; rw [← hσ] at hc hfc
      exact ⟨embedSentence _ σ, (embedSentCode_eq _ σ).trans hfc, .hyp hc.1⟩
    · simp only [ht1, ↓reduceIte] at h
      by_cases ht2 : prf % 16 = 2
      · simp only [ht2, ↓reduceIte] at h; split_ifs at h with hc
        simp only [Bool.and_eq_true, isBFCode_exists] at hc
        obtain ⟨hn, hfc⟩ := pairInj h; subst hn
        obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := hc
        exact ⟨φ.imp (ψ.imp φ), by simp [← hfc, ← hφ, ← hψ, impCode, encodeBoundedFormula],
          .ax1 φ ψ⟩
      · simp only [ht2, ↓reduceIte] at h
        by_cases ht3 : prf % 16 = 3
        · simp only [ht3, ↓reduceIte] at h; split_ifs at h with hc
          simp only [Bool.and_eq_true, isBFCode_exists] at hc
          obtain ⟨hn, hfc⟩ := pairInj h; subst hn
          obtain ⟨⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩, ⟨χ, hχ⟩⟩ := hc
          exact ⟨(φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)),
            by simp [← hfc, ← hφ, ← hψ, ← hχ, impCode, encodeBoundedFormula], .ax2 φ ψ χ⟩
        · simp only [ht3, ↓reduceIte] at h
          by_cases ht4 : prf % 16 = 4
          · simp only [ht4, ↓reduceIte] at h; split_ifs at h with hc
            obtain ⟨hn, hfc⟩ := pairInj h; subst hn
            obtain ⟨φ, hφ⟩ := (isBFCode_exists _ _).mp hc
            exact ⟨((φ.imp .falsum).imp .falsum).imp φ,
              by simp [← hfc, ← hφ, impCode, encodeBoundedFormula], .ax3 φ⟩
          · simp only [ht4, ↓reduceIte] at h
            by_cases ht5 : prf % 16 = 5
            · simp only [ht5, ↓reduceIte] at h; split_ifs at h with hc
              simp only [Bool.and_eq_true, isBFCode_exists, isTermCode_exists] at hc
              obtain ⟨hn, hfc⟩ := pairInj h; subst hn
              obtain ⟨⟨φ, hφ⟩, ⟨u, hu⟩⟩ := hc
              exact ⟨φ.all.imp (substLast φ u), by
                simp [← hfc, ← hφ, ← hu, impCode, allCode, encodeBoundedFormula,
                  substLast, substBFCode_eq], .ax4 φ u⟩
            · simp only [ht5, ↓reduceIte] at h
              by_cases ht6 : prf % 16 = 6
              · simp only [ht6, ↓reduceIte] at h; split_ifs at h with hc
                simp only [Bool.and_eq_true, isBFCode_exists] at hc
                obtain ⟨hn, hfc⟩ := pairInj h; subst hn
                obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := hc
                exact ⟨(φ.imp ψ).all.imp (φ.all.imp ψ.all),
                  by simp [← hfc, ← hφ, ← hψ, impCode, allCode, encodeBoundedFormula], .ax5 φ ψ⟩
              · simp only [ht6, ↓reduceIte] at h
                by_cases ht7 : prf % 16 = 7
                · simp only [ht7, ↓reduceIte] at h; split_ifs at h with hc
                  obtain ⟨hn, hfc⟩ := pairInj h; subst hn
                  obtain ⟨φ, hφ⟩ := (isBFCode_exists _ _).mp hc
                  exact ⟨φ.imp (weakenFormula φ).all, by
                    simp [← hfc, ← hφ, impCode, allCode, encodeBoundedFormula,
                      weakenFormula, liftBFCode_eq], .ax6 φ⟩
                · simp only [ht7, ↓reduceIte] at h
                  by_cases ht8 : prf % 16 = 8
                  · simp only [ht8, ↓reduceIte] at h; split_ifs at h with hc
                    obtain ⟨hn, hfc⟩ := pairInj h; subst hn
                    obtain ⟨t, ht⟩ := (isTermCode_exists _ _).mp hc
                    exact ⟨t.bdEqual t,
                      by simp [← hfc, ← ht, eqCode, Term.bdEqual, encodeBoundedFormula],
                      .eqRefl t⟩
                  · simp only [ht8, ↓reduceIte] at h
                    by_cases ht9 : prf % 16 = 9
                    · simp only [ht9, ↓reduceIte] at h; split_ifs at h with hc
                      simp only [Bool.and_eq_true, isBFCode_exists, isTermCode_exists] at hc
                      obtain ⟨hn, hfc⟩ := pairInj h; subst hn
                      obtain ⟨⟨⟨φ, hφ⟩, ⟨t₁, ht₁⟩⟩, ⟨t₂, ht₂⟩⟩ := hc
                      refine ⟨(t₁.bdEqual t₂).imp ((substLast φ t₁).imp (substLast φ t₂)), ?_,
                        .eqSubst φ t₁ t₂⟩
                      simp [← hfc, ← hφ, ← ht₁, ← ht₂, impCode, eqCode, encodeBoundedFormula,
                        Term.bdEqual, substLast, substBFCode_eq]
                    · simp only [ht9, ↓reduceIte] at h
                      by_cases ht10 : prf % 16 = 10
                      · simp only [ht10, ↓reduceIte] at h; split_ifs at h with hc
                        have harg_lt : prf / 16 < prf := by omega
                        have hp1 : (prf / 16).unpair.1 < prf :=
                          lt_of_le_of_lt (Nat.unpair_left_le _) harg_lt
                        have hp2 : (prf / 16).unpair.2 < prf :=
                          lt_of_le_of_lt (Nat.unpair_right_le _) harg_lt
                        have hg1 := covTable_getD checkProofStep axCodes hp1
                        have hg2 := covTable_getD checkProofStep axCodes hp2
                        change _ = checkProofRaw axCodes (prf / 16).unpair.1 at hg1
                        change _ = checkProofRaw axCodes (prf / 16).unpair.2 at hg2
                        obtain ⟨hr1, hr2, hn12, hf1m, hf1l⟩ := hc
                        obtain ⟨hn, hfc⟩ := pairInj h
                        rw [hg1] at hr1 hn12 hf1m hf1l hn hfc
                        rw [hg2] at hr2 hn12 hf1l
                        subst hn
                        set r₁ := checkProofRaw axCodes (prf / 16).unpair.1
                        set r₂ := checkProofRaw axCodes (prf / 16).unpair.2
                        have e1 : r₁ = Nat.pair (r₁ - 1).unpair.1 (r₁ - 1).unpair.2 + 1 := by
                          rw [Nat.pair_unpair]; omega
                        have e2 : r₂ = Nat.pair (r₁ - 1).unpair.1 (r₂ - 1).unpair.2 + 1 := by
                          rw [hn12, Nat.pair_unpair]; omega
                        obtain ⟨θ, hθ, hpθ⟩ := ih _ hp1 e1
                        obtain ⟨φ, hφ, hpφ⟩ := ih _ hp2 e2
                        cases θ with
                        | falsum => simp [encodeBoundedFormula] at hθ; omega
                        | equal _ _ => simp [encodeBoundedFormula] at hθ; omega
                        | rel r _ => exact nomatch r
                        | all _ => simp [encodeBoundedFormula] at hθ; omega
                        | imp α β =>
                          simp only [encodeBoundedFormula] at hθ
                          have hd : (r₁ - 1).unpair.2 / 4 =
                              Nat.pair (encodeBoundedFormula α) (encodeBoundedFormula β) := by
                            omega
                          rw [hd, Nat.unpair_pair] at hf1l hfc
                          have hα : α = φ := encodeBF_inj (hf1l.trans hφ.symm)
                          subst hα
                          exact ⟨β, hfc, .mp hpθ hpφ⟩
                      · simp only [ht10, ↓reduceIte] at h
                        by_cases ht11 : prf % 16 = 11
                        · simp only [ht11, ↓reduceIte] at h; split_ifs at h with hc
                          have harg_lt : prf / 16 < prf := by omega
                          have hg1 := covTable_getD checkProofStep axCodes harg_lt
                          change _ = checkProofRaw axCodes (prf / 16) at hg1
                          obtain ⟨hr1, hn1⟩ := hc
                          obtain ⟨hn, hfc⟩ := pairInj h
                          rw [hg1] at hr1 hn1 hn hfc
                          subst hn
                          set r₁ := checkProofRaw axCodes (prf / 16)
                          set m := (r₁ - 1).unpair.1 - 1
                          have e1 : r₁ = Nat.pair (m + 1) (r₁ - 1).unpair.2 + 1 := by
                            have : m + 1 = (r₁ - 1).unpair.1 := by omega
                            rw [this, Nat.pair_unpair]; omega
                          obtain ⟨φ, hφ, hpφ⟩ := ih _ harg_lt e1
                          exact ⟨φ.all, by simp [← hfc, encodeBoundedFormula, allCode, hφ],
                            .gen hpφ⟩
                        · simp [ht11] at h

lemma checkProofRaw_complete (axCodes : List ℕ) {n : ℕ} {φ : arithLang.BoundedFormula Empty n}
    (hp : Provable { σ : arithLang.Sentence | encodeSentence σ ∈ axCodes } φ) :
    ∃ prf : ℕ, checkProofRaw axCodes prf = Nat.pair n (encodeBoundedFormula φ) + 1 := by
  have mkPrf : ∀ (t a : ℕ), t < 16 → (16 * a + t) % 16 = t ∧ (16 * a + t) / 16 = a :=
    fun t a ht => ⟨by omega, by omega⟩
  induction hp with
  | @hyp n σ hσ =>
    let arg := Nat.pair n (encodeSentence σ)
    refine ⟨16 * arg + 1, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 1 arg (by omega)
    have hbf : isBFCode 0 (encodeSentence σ) = true := (isBFCode_exists 0 _).mpr ⟨σ, rfl⟩
    have hmem : encodeSentence σ ∈ axCodes := hσ
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, hmem, hbf, embedSentCode_eq]
  | @ax1 n φ ψ =>
    let arg := Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ))
    refine ⟨16 * arg + 2, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 2 arg (by omega)
    have h1 : isBFCode n (encodeBoundedFormula φ) = true := (isBFCode_exists n _).mpr ⟨φ, rfl⟩
    have h2 : isBFCode n (encodeBoundedFormula ψ) = true := (isBFCode_exists n _).mpr ⟨ψ, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, h2, impCode,
      encodeBoundedFormula]
  | @ax2 n φ ψ χ =>
    let arg := Nat.pair n (Nat.pair (encodeBoundedFormula φ)
      (Nat.pair (encodeBoundedFormula ψ) (encodeBoundedFormula χ)))
    refine ⟨16 * arg + 3, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 3 arg (by omega)
    have h1 : isBFCode n (encodeBoundedFormula φ) = true := (isBFCode_exists n _).mpr ⟨φ, rfl⟩
    have h2 : isBFCode n (encodeBoundedFormula ψ) = true := (isBFCode_exists n _).mpr ⟨ψ, rfl⟩
    have h3 : isBFCode n (encodeBoundedFormula χ) = true := (isBFCode_exists n _).mpr ⟨χ, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, h2, h3, impCode,
      encodeBoundedFormula]
  | @ax3 n φ =>
    let arg := Nat.pair n (encodeBoundedFormula φ)
    refine ⟨16 * arg + 4, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 4 arg (by omega)
    have h1 : isBFCode n (encodeBoundedFormula φ) = true := (isBFCode_exists n _).mpr ⟨φ, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, impCode, encodeBoundedFormula]
  | @ax4 n φ u =>
    let arg := Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeTerm u))
    refine ⟨16 * arg + 5, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 5 arg (by omega)
    have h1 : isBFCode (n + 1) (encodeBoundedFormula φ) = true :=
      (isBFCode_exists (n + 1) _).mpr ⟨φ, rfl⟩
    have h2 : isTermCode n (encodeTerm u) = true := (isTermCode_exists n _).mpr ⟨u, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, h2, impCode, allCode,
      encodeBoundedFormula, substLast, substBFCode_eq]
  | @ax5 n φ ψ =>
    let arg := Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ))
    refine ⟨16 * arg + 6, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 6 arg (by omega)
    have h1 : isBFCode (n + 1) (encodeBoundedFormula φ) = true :=
      (isBFCode_exists (n + 1) _).mpr ⟨φ, rfl⟩
    have h2 : isBFCode (n + 1) (encodeBoundedFormula ψ) = true :=
      (isBFCode_exists (n + 1) _).mpr ⟨ψ, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, h2, impCode,
      allCode, encodeBoundedFormula]
  | @ax6 n φ =>
    let arg := Nat.pair n (encodeBoundedFormula φ)
    refine ⟨16 * arg + 7, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 7 arg (by omega)
    have h1 : isBFCode n (encodeBoundedFormula φ) = true := (isBFCode_exists n _).mpr ⟨φ, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, impCode, allCode,
      encodeBoundedFormula, weakenFormula, liftBFCode_eq]
  | @eqRefl n t =>
    let arg := Nat.pair n (encodeTerm t)
    refine ⟨16 * arg + 8, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 8 arg (by omega)
    have h1 : isTermCode n (encodeTerm t) = true := (isTermCode_exists n _).mpr ⟨t, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, eqCode,
      encodeBoundedFormula, Term.bdEqual]
  | @eqSubst n φ t₁ t₂ =>
    let arg := Nat.pair n (Nat.pair (encodeBoundedFormula φ)
      (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))
    refine ⟨16 * arg + 9, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 9 arg (by omega)
    have h1 : isBFCode (n + 1) (encodeBoundedFormula φ) = true :=
      (isBFCode_exists (n + 1) _).mpr ⟨φ, rfl⟩
    have h2 : isTermCode n (encodeTerm t₁) = true := (isTermCode_exists n _).mpr ⟨t₁, rfl⟩
    have h3 : isTermCode n (encodeTerm t₂) = true := (isTermCode_exists n _).mpr ⟨t₂, rfl⟩
    simp [checkProofRaw, covRec, checkProofStep, hm, hd, arg, h1, h2, h3, impCode, eqCode,
      encodeBoundedFormula, Term.bdEqual, substLast, substBFCode_eq]
  | @mp n φ ψ _ _ ih1 ih2 =>
    obtain ⟨p₁, hp₁⟩ := ih1
    obtain ⟨p₂, hp₂⟩ := ih2
    let arg := Nat.pair p₁ p₂
    refine ⟨16 * arg + 10, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 10 arg (by omega)
    have hlt1 : p₁ < 16 * arg + 10 := lt_of_le_of_lt (Nat.left_le_pair p₁ p₂) (by omega)
    have hlt2 : p₂ < 16 * arg + 10 := lt_of_le_of_lt (Nat.right_le_pair p₁ p₂) (by omega)
    conv_lhs => rw [checkProofRaw, covRec, checkProofStep]
    dsimp only
    rw [hm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
    simp only [hd, arg, Nat.unpair_pair]
    have hg1 : (covTable checkProofStep axCodes (16 * arg + 10)).getD p₁ 0 =
        checkProofRaw axCodes p₁ := covTable_getD _ _ hlt1
    have hg2 : (covTable checkProofStep axCodes (16 * arg + 10)).getD p₂ 0 =
        checkProofRaw axCodes p₂ := covTable_getD _ _ hlt2
    rw [hg1, hg2, hp₁, hp₂]
    set q := Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)
    have henc : encodeBoundedFormula (φ.imp ψ) = 4 * q + 2 := rfl
    rw [henc]
    simp [show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 2) / 4 = q by omega, q]
  | @gen n φ _ ih =>
    obtain ⟨p₁, hp₁⟩ := ih
    refine ⟨16 * p₁ + 11, ?_⟩
    obtain ⟨hm, hd⟩ := mkPrf 11 p₁ (by omega)
    have hlt : p₁ < 16 * p₁ + 11 := by omega
    conv_lhs => rw [checkProofRaw, covRec, checkProofStep]
    dsimp only
    rw [hm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl, hd]
    have hg1 : (covTable checkProofStep axCodes (16 * p₁ + 11)).getD p₁ 0 =
        checkProofRaw axCodes p₁ := covTable_getD _ _ hlt
    rw [hg1, hp₁]; simp [allCode, encodeBoundedFormula]

def checkSentProof (axCodes : List ℕ) (prf : ℕ) : ℕ :=
  let r := checkProofRaw axCodes prf
  if r ≠ 0 ∧ (r - 1).unpair.1 = 0 then (r - 1).unpair.2 + 1 else 0

lemma primrec_checkSentProof : Primrec₂ checkSentProof := by
  have hr := primrec_checkProofRaw
  have hp := Primrec.pred.comp hr
  exact Primrec.ite
    ((Primrec.eq.comp hr (Primrec.const 0)).not.and
      (Primrec.eq.comp (primrec_unpair1.comp hp) (Primrec.const 0)))
    (Primrec.succ.comp (primrec_unpair2.comp hp)) (Primrec.const 0)

/-- Primitive recursive Gödel encoding of standard numerals and `subst2 (kgeFormula cNat) x m`. -/
def encodeNumeral : ℕ → ℕ
  | 0 => 1
  | k + 1 => 5 * encodeNumeral k + 2

lemma primrec_encodeNumeral : Primrec encodeNumeral :=
  (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.snd.comp Primrec.snd))
      (Primrec.const 2)).to₂).of_eq fun k => by
        dsimp only [id]
        induction k with
        | zero => rfl
        | succ k ih => dsimp only [encodeNumeral] at ih ⊢; rw [ih]

lemma encodeNumeral_eq {n : ℕ} : ∀ k : ℕ,
    encodeTerm (numeral k : arithLang.Term (Empty ⊕ Fin n)) = encodeNumeral k
  | 0 => rfl
  | k + 1 => by simp [numeral, succTerm, encodeTerm, encodeNumeral, encodeNumeral_eq k]

lemma le_encodeNumeral : ∀ k : ℕ, k ≤ encodeNumeral k
  | 0 => by simp [encodeNumeral]
  | k + 1 => by have := le_encodeNumeral k; simp [encodeNumeral]; omega

/-- Closed-template 3-variable version of `kgeRaw` (vars `0 = x, 1 = m, 2 = cNat`) so
`encodeKge cNat x m` is an explicit primitive recursive closed form. -/
def kgeTpl3 : arithLang.BoundedFormula Empty 3 :=
  let mat : arithLang.BoundedFormula Empty 10 :=
    let xRefl : arithLang.BoundedFormula Empty 10 := (bvar 0).bdEqual (bvar 0)
    let zeroImp : arithLang.BoundedFormula Empty 10 :=
      ((bvar 1).bdEqual zeroTerm).imp ((bvar 3).bdEqual (numeral 1))
    let pow2BF : arithLang.BoundedFormula Empty 10 :=
      simBF ![bvar 1, bvar 3, bvar 4, bvar 5] d0IsPow2.toBF
    let kGe1 : arithLang.BoundedFormula Empty 10 := leBF (numeral 1) (bvar 6)
    let kLtB : arithLang.BoundedFormula Empty 10 := leBF (succTerm (bvar 6)) (bvar 3)
    let trBF : arithLang.BoundedFormula Empty 10 :=
      simBF ![bvar 2, bvar 6, bvar 0, bvar 7, bvar 8, bvar 9] d0Transcript.toBF
    xRefl.imp (zeroImp.imp (pow2BF.imp (kGe1.imp (kLtB.imp (bnot trBF)))))
  mat.all.all.all.all.all.all.all

lemma subst_kgeTpl3 (cNat x m : ℕ) :
    substLast (substLast (substLast kgeTpl3 (numeral cNat)) (numeral m)) (numeral x) =
      subst2 (kgeFormula cNat) x m := by
  rw [subst2_kgeFormula]
  simp only [substLast_eq_sim, simBF_comp]
  let f : Fin 3 → arithLang.Term (Empty ⊕ Fin 0) := ![numeral x, numeral m, numeral cNat]
  have hf : ∀ (d : ℕ),
      (kgeTpl3 : arithLang.BoundedFormula Empty 3) = kgeTpl3 → True := fun _ _ => trivial
  clear hf
  have htop : simBF f kgeTpl3 = simBF (sub2Fun 0 x m) (kgeRaw cNat) := by
    have hlift : ∀ (d : ℕ) (i : Fin (3 + d)),
        (Nat.rec (motive := fun d => Fin (3 + d) → arithLang.Term (Empty ⊕ Fin d))
          f (fun _ g => liftSim g) d) i =
          if h0 : i.val = 0 then numeral x
          else if h1 : i.val = 1 then numeral m
          else if h2 : i.val = 2 then numeral cNat
          else bvar ⟨i.val - 3, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro i; fin_cases i <;> rfl
      | succ d ih =>
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [liftSim, Fin.lastCases_last, Fin.val_last]
          change bvar (Fin.last d) =
            if h0 : 3 + d = 0 then numeral x
            else if h1 : 3 + d = 1 then numeral m
            else if h2 : 3 + d = 2 then numeral cNat
            else bvar ⟨3 + d - 3, _⟩
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          exact congrArg bvar (Fin.ext (by simp))
        · simp only [liftSim, Fin.lastCases_castSucc, ih j, Fin.val_castSucc]
          by_cases h0 : j.val = 0
          · simp [h0, weakenTerm_numeral]
          · by_cases h1 : j.val = 1
            · simp [h1, weakenTerm_numeral]
            · by_cases h2 : j.val = 2
              · simp [h2, weakenTerm_numeral]
              · simp [h0, h1, h2]; rfl
    let f7 := Nat.rec (motive := fun d => Fin (3 + d) → arithLang.Term (Empty ⊕ Fin d))
      f (fun _ g => liftSim g) 7
    change (simBF f7 _).all.all.all.all.all.all.all = _
    simp only [kgeRaw, simBF, liftSim_sub2Fun]
    iterate 7 apply congrArg BoundedFormula.all
    simp only [kgeMatrix, simBF, simBF_comp, simBF_bdEqual, simBF_leBF,
      simTerm_succ, simTerm_zero, simTerm_numeral, simTerm_bvar]
    have h0 : f7 0 = sub2Fun 7 x m 0 := by simp [f7, hlift 7, sub2Fun]
    have h1 : f7 1 = sub2Fun 7 x m 1 := by simp [f7, hlift 7, sub2Fun]
    have h3 : f7 3 = sub2Fun 7 x m 2 := by simp [f7, hlift 7, sub2Fun]
    have h6 : f7 6 = sub2Fun 7 x m 5 := by simp [f7, hlift 7, sub2Fun]
    have hp : (fun i : Fin 4 => simTerm f7 ((![bvar 1, bvar 3, bvar 4, bvar 5] : Fin 4 → _) i)) =
        (fun i : Fin 4 => simTerm (sub2Fun 7 x m)
          ((![bvar 1, bvar 2, bvar 3, bvar 4] : Fin 4 → _) i)) := by
      funext i; fin_cases i <;> simp [f7, hlift 7, sub2Fun, simTerm_bvar]
    have ht : (fun i : Fin 6 =>
          simTerm f7 ((![bvar 2, bvar 6, bvar 0, bvar 7, bvar 8, bvar 9] : Fin 6 → _) i)) =
        (fun i : Fin 6 => simTerm (sub2Fun 7 x m)
          ((![numeral cNat, bvar 5, bvar 0, bvar 6, bvar 7, bvar 8] : Fin 6 → _) i)) := by
      funext i; fin_cases i <;> simp [f7, hlift 7, sub2Fun, simTerm_bvar, simTerm_numeral]
    rw [h0, h1, h3, h6, hp, ht]
  rw [← htop]
  refine congrArg (fun g => simBF g kgeTpl3) (funext fun i => ?_)
  fin_cases i
  · change simTerm _ (simTerm _ (bvar 0)) = numeral x
    rw [simTerm_bvar]; change simTerm _ (bvar 0) = numeral x
    rw [simTerm_bvar]; rfl
  · change simTerm _ (simTerm _ (bvar 1)) = numeral m
    rw [simTerm_bvar]; change simTerm _ (numeral m) = numeral m
    exact simTerm_numeral _ m
  · change simTerm _ (simTerm _ (numeral cNat)) = numeral cNat
    rw [simTerm_numeral, simTerm_numeral]

def encodeKge (cNat x m : ℕ) : ℕ :=
  encodeSentence (subst2 (kgeFormula cNat) x m)

lemma encodeKge_closed (cNat x m : ℕ) :
    encodeKge cNat x m =
      substBFCode (0, encodeNumeral x)
        (substBFCode (1, encodeNumeral m)
          (substBFCode (2, encodeNumeral cNat) (encodeBoundedFormula kgeTpl3))) := by
  simp only [encodeKge, encodeSentence, ← subst_kgeTpl3, substLast, substBFCode_eq,
    Fin.val_last, encodeNumeral_eq]

lemma primrec_encodeKge : Primrec fun q : ℕ × ℕ × ℕ => encodeKge q.1 q.2.1 q.2.2 := by
  have heq : (fun q : ℕ × ℕ × ℕ => encodeKge q.1 q.2.1 q.2.2) = fun q =>
      substBFCode (0, encodeNumeral q.2.1)
        (substBFCode (1, encodeNumeral q.2.2)
          (substBFCode (2, encodeNumeral q.1) (encodeBoundedFormula kgeTpl3))) := by
    funext q; exact encodeKge_closed q.1 q.2.1 q.2.2
  rw [heq]
  let Q := ℕ × ℕ × ℕ
  have hc : Primrec fun q : Q => encodeNumeral q.1 := primrec_encodeNumeral.comp Primrec.fst
  have hx : Primrec fun q : Q => encodeNumeral q.2.1 :=
    primrec_encodeNumeral.comp (Primrec.fst.comp Primrec.snd)
  have hm : Primrec fun q : Q => encodeNumeral q.2.2 :=
    primrec_encodeNumeral.comp (Primrec.snd.comp Primrec.snd)
  have s1 := primrec_substBFCode.comp (Primrec.pair (Primrec.const 2) hc)
    (Primrec.const (encodeBoundedFormula kgeTpl3))
  have s2 := primrec_substBFCode.comp (Primrec.pair (Primrec.const 1) hm) s1
  exact primrec_substBFCode.comp (Primrec.pair (Primrec.const 0) hx) s2

lemma lt_encodeKge (cNat x m : ℕ) : x < encodeKge cNat x m := by
  simp only [encodeKge, encodeSentence, subst2_kgeFormula, kgeRaw, simBF, liftSim_sub2Fun]
  have hall : ∀ {r : ℕ} (θ : arithLang.BoundedFormula Empty (r + 1)),
      encodeBoundedFormula θ < encodeBoundedFormula θ.all := fun θ => by
    simp [encodeBoundedFormula]; omega
  refine lt_trans ?_ (hall _)
  iterate 6 refine lt_trans ?_ (hall _)
  have himp : ∀ {r : ℕ} (α β : arithLang.BoundedFormula Empty r),
      encodeBoundedFormula α < encodeBoundedFormula (α.imp β) := fun α β => by
    have := Nat.left_le_pair (encodeBoundedFormula α) (encodeBoundedFormula β)
    simp only [encodeBoundedFormula]; omega
  refine lt_of_le_of_lt ?_ (himp _ _)
  have heq0 : encodeBoundedFormula (simBF (sub2Fun 7 x m) ((bvar 0).bdEqual (bvar 0))) =
      4 * Nat.pair (encodeNumeral x) (encodeNumeral x) + 1 := by
    rw [simBF_bdEqual, simTerm_bvar]
    have hs0 : sub2Fun 7 x m 0 = numeral x := rfl
    rw [hs0, Term.bdEqual, encodeBoundedFormula, encodeNumeral_eq]
  rw [heq0]
  have hx := le_encodeNumeral x
  have hp := Nat.left_le_pair (encodeNumeral x) (encodeNumeral x)
  omega

/-- Primitive recursive recognizer extracting `x` from `encodeSentence σ` iff
`σ = subst2 (kgeFormula cNat) x m`. -/
def matchKge (cNat m sc : ℕ) : Option ℕ :=
  (List.range sc).foldr (fun x acc => if encodeKge cNat x m = sc then some x else acc) none

lemma primrec_matchKge : Primrec fun q : ℕ × ℕ × ℕ => matchKge q.1 q.2.1 q.2.2 := by
  have hgen : ∀ (ek : ℕ → ℕ → ℕ → ℕ),
      (Primrec fun q : ℕ × ℕ × ℕ => ek q.1 q.2.1 q.2.2) →
      Primrec fun q : ℕ × ℕ × ℕ =>
        (List.range q.2.2).foldr (fun x acc => if ek q.1 x q.2.1 = q.2.2 then some x else acc)
          none := by
    intro ek hek
    let P := (ℕ × ℕ × ℕ) × ℕ × Option ℕ
    have hq : Primrec fun p : P => p.1 := Primrec.fst
    have hx : Primrec fun p : P => p.2.1 := Primrec.fst.comp Primrec.snd
    have hacc : Primrec fun p : P => p.2.2 := Primrec.snd.comp Primrec.snd
    have he : Primrec fun p : P => ek p.1.1 p.2.1 p.1.2.1 :=
      hek.comp (Primrec.pair (Primrec.fst.comp hq)
        (Primrec.pair hx (Primrec.fst.comp (Primrec.snd.comp hq))))
    have hsc : Primrec fun p : P => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hq)
    exact Primrec.list_foldr
      (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (none : Option ℕ))
      (Primrec.ite (Primrec.eq.comp he hsc) (Primrec.option_some.comp hx) hacc).to₂
  exact hgen encodeKge primrec_encodeKge

lemma foldr_find_some {l : List ℕ} (p : ℕ → Prop) [DecidablePred p] {x : ℕ}
    (h : l.foldr (fun y acc => if p y then some y else acc) none = some x) : p x := by
  induction l with
  | nil => cases h
  | cons y tl ih =>
    simp only [List.foldr_cons] at h
    by_cases hy : p y
    · rw [if_pos hy, Option.some.injEq] at h; rwa [← h]
    · rw [if_neg hy] at h; exact ih h

lemma foldr_find_unique {l : List ℕ} (p : ℕ → Prop) [DecidablePred p] {x : ℕ}
    (hmem : x ∈ l) (hpx : p x) (huniq : ∀ y, p y → y = x) :
    l.foldr (fun y acc => if p y then some y else acc) none = some x := by
  induction l with
  | nil => cases hmem
  | cons y tl ih =>
    simp only [List.foldr_cons]
    by_cases hy : p y
    · rw [if_pos hy, huniq y hy]
    · rw [if_neg hy]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd hpx hy
      · exact ih htl

lemma matchKge_eq_some_iff (cNat m : ℕ) (σ : arithLang.Sentence) (x : ℕ) :
    matchKge cNat m (encodeSentence σ) = some x ↔ σ = subst2 (kgeFormula cNat) x m := by
  constructor
  · intro h
    have heq := foldr_find_some (fun y => encodeKge cNat y m = encodeSentence σ) h
    exact (encodeSentence_inj heq).symm
  · rintro rfl
    exact foldr_find_unique (fun y => encodeKge cNat y m = encodeKge cNat x m)
      (List.mem_range.mpr (lt_encodeKge cNat x m)) rfl
      (fun y hy => (subst2_kgeFormula_inj (encodeSentence_inj hy)).1)

lemma matchKge_eq_none_iff (cNat m : ℕ) (σ : arithLang.Sentence) :
    matchKge cNat m (encodeSentence σ) = none ↔ ∀ x : ℕ, σ ≠ subst2 (kgeFormula cNat) x m := by
  constructor
  · intro hn x hx
    have hs := (matchKge_eq_some_iff cNat m σ x).mpr hx
    rw [hn] at hs; cases hs
  · intro hall
    cases hm : matchKge cNat m (encodeSentence σ) with
    | none => rfl
    | some x => exact absurd ((matchKge_eq_some_iff cNat m σ x).mp hm) (hall x)

/-- Primitive recursive theorem enumerator for `T(cNat, xs) = Q ∪ { K(xs j) ≥ j + 1 | j < 5 }`. -/
def robinsonQCodes : List ℕ :=
  [qAx1, qAx2, qAx3, qAx4, qAx5, qAx6, qAx7].map encodeSentence

def axCodes (xs : Fin 5 → ℕ) (cNat : ℕ) : List ℕ :=
  robinsonQCodes ++
    [encodeKge cNat (xs 0) 1, encodeKge cNat (xs 1) 2, encodeKge cNat (xs 2) 3,
     encodeKge cNat (xs 3) 4, encodeKge cNat (xs 4) 5]

def theoryOf (xs : Fin 5 → ℕ) (cNat : ℕ) : arithLang.Theory :=
  robinsonQ ∪ { σ | ∃ j : Fin 5, σ = subst2 (kgeFormula cNat) (xs j) (j.val + 1) }

lemma mem_axCodes_iff (xs : Fin 5 → ℕ) (cNat : ℕ) (σ : arithLang.Sentence) :
    encodeSentence σ ∈ axCodes xs cNat ↔ σ ∈ theoryOf xs cNat := by
  have h5 : encodeSentence σ ∈
      [encodeKge cNat (xs 0) 1, encodeKge cNat (xs 1) 2, encodeKge cNat (xs 2) 3,
       encodeKge cNat (xs 3) 4, encodeKge cNat (xs 4) 5] ↔
      ∃ j : Fin 5, σ = subst2 (kgeFormula cNat) (xs j) (j.val + 1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h | h)
      · exact ⟨0, encodeSentence_inj h⟩
      · exact ⟨1, encodeSentence_inj h⟩
      · exact ⟨2, encodeSentence_inj h⟩
      · exact ⟨3, encodeSentence_inj h⟩
      · exact ⟨4, encodeSentence_inj h⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rw [axCodes, List.mem_append, h5]
  change (encodeSentence σ ∈ robinsonQCodes ∨ _) ↔ (σ ∈ robinsonQ ∨ _)
  refine or_congr ?_ Iff.rfl
  simp only [robinsonQCodes, List.mem_map, robinsonQ, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    have hστ : σ = τ := (encodeSentence_inj heq).symm
    subst hστ
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hτ
  · intro hQ; exact ⟨σ, by simp [hQ], rfl⟩

lemma primrec_axCodes (xs : Fin 5 → ℕ) : Primrec (axCodes xs) := by
  have hgen : ∀ (ek : ℕ → ℕ → ℕ → ℕ) (rc : List ℕ),
      (Primrec fun q : ℕ × ℕ × ℕ => ek q.1 q.2.1 q.2.2) →
      Primrec fun cNat : ℕ =>
        rc ++ [ek cNat (xs 0) 1, ek cNat (xs 1) 2, ek cNat (xs 2) 3,
          ek cNat (xs 3) 4, ek cNat (xs 4) 5] := by
    intro ek rc hek
    have hk : ∀ j : Fin 5, Primrec fun cNat : ℕ => ek cNat (xs j) (j.val + 1) :=
      fun j => hek.comp
        (Primrec.pair Primrec.id (Primrec.pair (Primrec.const (xs j)) (Primrec.const (j.val + 1))))
    exact Primrec.list_append.comp (Primrec.const rc)
      (Primrec.list_cons.comp (hk 0) (Primrec.list_cons.comp (hk 1)
        (Primrec.list_cons.comp (hk 2) (Primrec.list_cons.comp (hk 3)
          (Primrec.list_cons.comp (hk 4) (Primrec.const ([] : List ℕ)))))))
  exact hgen encodeKge robinsonQCodes primrec_encodeKge

def thmStepCode (xs : Fin 5 → ℕ) (cNat t : ℕ) : ℕ :=
  if h : t < 5 then encodeKge cNat (xs ⟨t, h⟩) (t + 1) + 1
  else checkSentProof (axCodes xs cNat) (t - 5)

lemma primrec_thmStepCode (xs : Fin 5 → ℕ) : Primrec₂ (thmStepCode xs) := by
  have hgen : ∀ (ek : ℕ → ℕ → ℕ → ℕ) (ac : ℕ → List ℕ),
      (Primrec fun q : ℕ × ℕ × ℕ => ek q.1 q.2.1 q.2.2) → Primrec ac →
      Primrec₂ (fun cNat t : ℕ =>
        if h : t < 5 then ek cNat (xs ⟨t, h⟩) (t + 1) + 1
        else checkSentProof (ac cNat) (t - 5)) := by
    intro ek ac hek hac
    have hk : ∀ j : Fin 5, Primrec fun p : ℕ × ℕ => ek p.1 (xs j) (j.val + 1) + 1 :=
      fun j => Primrec.succ.comp (hek.comp
        (Primrec.pair Primrec.fst
          (Primrec.pair (Primrec.const (xs j)) (Primrec.const (j.val + 1)))))
    have hchk : Primrec fun p : ℕ × ℕ => checkSentProof (ac p.1) (p.2 - 5) :=
      primrec_checkSentProof.comp (hac.comp Primrec.fst)
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 5))
    let tIf (k : ℕ) {ft fe : ℕ × ℕ → ℕ} (hft : Primrec ft) (hfe : Primrec fe) :
        Primrec fun p : ℕ × ℕ => if p.2 = k then ft p else fe p :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const k)) hft hfe
    have h : Primrec fun p : ℕ × ℕ =>
        if h : p.2 < 5 then ek p.1 (xs ⟨p.2, h⟩) (p.2 + 1) + 1
        else checkSentProof (ac p.1) (p.2 - 5) :=
      (tIf 0 (hk 0) (tIf 1 (hk 1) (tIf 2 (hk 2) (tIf 3 (hk 3) (tIf 4 (hk 4) hchk))))).of_eq
        fun ⟨_, t⟩ => by rcases t with _ | _ | _ | _ | _ | t <;> simp
    exact h.to₂
  exact hgen encodeKge (axCodes xs) primrec_encodeKge (primrec_axCodes xs)

def thmStep (xs : Fin 5 → ℕ) (cNat t : ℕ) : Option arithLang.Sentence :=
  match thmStepCode xs cNat t with
  | 0 => none
  | sc + 1 => decodeSentence sc

lemma thmStep_lt5 (xs : Fin 5 → ℕ) (cNat t : ℕ) (ht : t < 5) :
    thmStep xs cNat t = some (subst2 (kgeFormula cNat) (xs ⟨t, ht⟩) (t + 1)) := by
  simp [thmStep, thmStepCode, ht, encodeKge, decodeSentence_encodeSentence]

lemma encodeOpt_thmStep (xs : Fin 5 → ℕ) (cNat t : ℕ) :
    encodeOptSentence (thmStep xs cNat t) = thmStepCode xs cNat t := by
  by_cases ht : t < 5
  · rw [thmStep_lt5 xs cNat t ht, thmStepCode, dif_pos ht, encodeOptSentence, encodeKge]
  · simp only [thmStep, thmStepCode, dif_neg ht, checkSentProof]
    set r := checkProofRaw (axCodes xs cNat) (t - 5)
    by_cases hc : r ≠ 0 ∧ (r - 1).unpair.1 = 0
    · rw [if_pos hc]; dsimp only
      have er : r = Nat.pair 0 (r - 1).unpair.2 + 1 := by
        rw [← hc.2, Nat.pair_unpair]; omega
      obtain ⟨σ, hσ, _⟩ := checkProofRaw_sound (axCodes xs cNat) er
      rw [← hσ, show encodeBoundedFormula σ = encodeSentence σ from rfl,
        decodeSentence_encodeSentence, encodeOptSentence]
    · rw [if_neg hc]; rfl

lemma thmStep_iff_derives (xs : Fin 5 → ℕ) (cNat : ℕ) (σ : arithLang.Sentence) :
    (∃ t : ℕ, thmStep xs cNat t = some σ) ↔ Derives (theoryOf xs cNat) σ := by
  have hset : { τ : arithLang.Sentence | encodeSentence τ ∈ axCodes xs cNat } =
      theoryOf xs cNat := Set.ext (mem_axCodes_iff xs cNat)
  constructor
  · rintro ⟨t, ht⟩
    by_cases hlt : t < 5
    · rw [thmStep_lt5 xs cNat t hlt, Option.some.injEq] at ht
      rw [← ht]
      exact Provable.hyp (n := 0) (Or.inr ⟨⟨t, hlt⟩, rfl⟩)
    · simp only [thmStep, thmStepCode, dif_neg hlt, checkSentProof] at ht
      set r := checkProofRaw (axCodes xs cNat) (t - 5)
      by_cases hc : r ≠ 0 ∧ (r - 1).unpair.1 = 0
      · rw [if_pos hc] at ht; dsimp only at ht
        have hsc := encodeSentence_of_decodeSentence ht
        have er : r = Nat.pair 0 (encodeBoundedFormula σ) + 1 := by
          rw [show encodeBoundedFormula σ = encodeSentence σ from rfl, hsc, ← hc.2,
            Nat.pair_unpair]; omega
        obtain ⟨τ, hτ, hpτ⟩ := checkProofRaw_sound (axCodes xs cNat) er
        rw [encodeBF_inj hτ] at hpτ
        rwa [hset] at hpτ
      · rw [if_neg hc] at ht; cases ht
  · intro hd
    rw [Derives, ← hset] at hd
    obtain ⟨prf, hprf⟩ := checkProofRaw_complete (axCodes xs cNat) hd
    refine ⟨prf + 5, ?_⟩
    have hlt : ¬ prf + 5 < 5 := by omega
    have hcode : thmStepCode xs cNat (prf + 5) = encodeSentence σ + 1 := by
      rw [thmStepCode, dif_neg hlt, Nat.add_sub_cancel, checkSentProof, hprf,
        if_pos ⟨Nat.succ_ne_zero _, by simp⟩]
      simp [encodeSentence]
    rw [thmStep, hcode]; exact decodeSentence_encodeSentence σ

/-- Computable inverse `decodeCode` of `codeNat` and universal r.e. sentence enumerator. -/
def decodeCode : ℕ → Nat.Partrec.Code
  | 0 => .zero
  | 1 => .succ
  | 2 => .left
  | 3 => .right
  | q + 4 =>
    have hp : q / 4 < q + 4 := by omega
    have hp1 : (q / 4).unpair.1 < q + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) hp
    have hp2 : (q / 4).unpair.2 < q + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) hp
    if q % 4 = 0 then .pair (decodeCode (q / 4).unpair.1) (decodeCode (q / 4).unpair.2)
    else if q % 4 = 1 then .prec (decodeCode (q / 4).unpair.1) (decodeCode (q / 4).unpair.2)
    else if q % 4 = 2 then .comp (decodeCode (q / 4).unpair.1) (decodeCode (q / 4).unpair.2)
    else .rfind' (decodeCode (q / 4))
termination_by n => n

lemma codeNat_decodeCode : ∀ n : ℕ, codeNat (decodeCode n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [decodeCode, codeNat]
    | 1 => simp [decodeCode, codeNat]
    | 2 => simp [decodeCode, codeNat]
    | 3 => simp [decodeCode, codeNat]
    | q + 4 =>
      rw [decodeCode]
      have hp : q / 4 < q + 4 := by omega
      have hp1 : (q / 4).unpair.1 < q + 4 := lt_of_le_of_lt (Nat.unpair_left_le _) hp
      have hp2 : (q / 4).unpair.2 < q + 4 := lt_of_le_of_lt (Nat.unpair_right_le _) hp
      have hr : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases hr with h | h | h | h <;>
        simp [h, codeNat, ih _ hp, ih _ hp1, ih _ hp2, Nat.pair_unpair] <;> omega

lemma decodeCode_codeNat (c : Nat.Partrec.Code) : decodeCode (codeNat c) = c :=
  codeNat_injective (codeNat_decodeCode (codeNat c))

lemma encodeCode_eq_codeNat : ∀ c : Nat.Partrec.Code, Encodable.encode c = codeNat c
  | .zero => rfl
  | .succ => rfl
  | .left => rfl
  | .right => rfl
  | .pair cf cg => by
    have h1 := encodeCode_eq_codeNat cf; have h2 := encodeCode_eq_codeNat cg
    change 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 4 =
      4 * Nat.pair (codeNat cf) (codeNat cg) + 4
    rw [h1, h2]; omega
  | .comp cf cg => by
    have h1 := encodeCode_eq_codeNat cf; have h2 := encodeCode_eq_codeNat cg
    change 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg) + 1) + 4 =
      4 * Nat.pair (codeNat cf) (codeNat cg) + 6
    rw [h1, h2]; omega
  | .prec cf cg => by
    have h1 := encodeCode_eq_codeNat cf; have h2 := encodeCode_eq_codeNat cg
    change 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 1 + 4 =
      4 * Nat.pair (codeNat cf) (codeNat cg) + 5
    rw [h1, h2]; omega
  | .rfind' cf => by
    have h1 := encodeCode_eq_codeNat cf
    change 2 * (2 * Encodable.encode cf + 1) + 1 + 4 = 4 * codeNat cf + 7
    rw [h1]; omega

lemma primrec_codeNat : Primrec codeNat := by
  have hfun : codeNat = Encodable.encode := funext fun c => (encodeCode_eq_codeNat c).symm
  rw [hfun]
  exact Primrec.encode

lemma primrec_decodeCode : Primrec decodeCode := by
  have hdec : ∀ n : ℕ, (Encodable.decode (α := Nat.Partrec.Code) n).getD .zero = decodeCode n := by
    intro n
    conv_lhs => rw [← codeNat_decodeCode n, ← encodeCode_eq_codeNat (decodeCode n),
      Encodable.encodek]
    rfl
  have hfun : decodeCode = fun n => (Encodable.decode (α := Nat.Partrec.Code) n).getD .zero :=
    funext fun n => (hdec n).symm
  rw [hfun]
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const Nat.Partrec.Code.zero)

def genStepCode (i t : ℕ) : ℕ :=
  match Nat.Partrec.Code.evaln t.unpair.2 (decodeCode i) t.unpair.1 with
  | none => 0
  | some sc => if isBFCode 0 sc then sc + 1 else 0

lemma primrec_genStepCode : Primrec₂ genStepCode := by
  have hev : Primrec fun p : ℕ × ℕ =>
      Nat.Partrec.Code.evaln p.2.unpair.2 (decodeCode p.1) p.2.unpair.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair
        (Primrec.pair (primrec_unpair2.comp Primrec.snd) (primrec_decodeCode.comp Primrec.fst))
        (primrec_unpair1.comp Primrec.snd))
  have h : Primrec fun p : ℕ × ℕ => genStepCode p.1 p.2 :=
    (Primrec.option_casesOn hev (Primrec.const 0)
      (Primrec.ite
        (Primrec.eq.comp (primrec_isBFCode.comp (Primrec.const 0) Primrec.snd) (Primrec.const true))
        (Primrec.succ.comp Primrec.snd) (Primrec.const 0)).to₂).of_eq fun ⟨i, t⟩ => by
          dsimp only [genStepCode]
          cases Nat.Partrec.Code.evaln t.unpair.2 (decodeCode i) t.unpair.1 <;> rfl
  exact h.to₂

def genStep (i t : ℕ) : Option arithLang.Sentence :=
  match genStepCode i t with
  | 0 => none
  | sc + 1 => decodeSentence sc

lemma encodeOpt_genStep (i t : ℕ) : encodeOptSentence (genStep i t) = genStepCode i t := by
  simp only [genStep, genStepCode]
  cases Nat.Partrec.Code.evaln t.unpair.2 (decodeCode i) t.unpair.1 with
  | none => rfl
  | some sc =>
    by_cases hb : isBFCode 0 sc = true
    · simp only [hb, ↓reduceIte]
      obtain ⟨σ, rfl⟩ := (isBFCode_exists 0 sc).mp hb
      change encodeOptSentence (decodeSentence (encodeSentence σ)) = encodeSentence σ + 1
      rw [decodeSentence_encodeSentence, encodeOptSentence]
    · simp [hb, encodeOptSentence]

lemma exists_genStep_of_re {S : Set arithLang.Sentence} (hS : IsRESentenceSet S) :
    ∃ i : ℕ, { σ : arithLang.Sentence | ∃ t : ℕ, genStep i t = some σ } = S := by
  obtain ⟨f, hf, hmem⟩ := hS
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨codeNat cf, Set.ext fun σ => ?_⟩
  change (∃ t : ℕ, genStep (codeNat cf) t = some σ) ↔ σ ∈ S
  rw [hmem, ← hcf]
  constructor
  · rintro ⟨t, ht⟩
    simp only [genStep, genStepCode, decodeCode_codeNat] at ht
    cases hev : Nat.Partrec.Code.evaln t.unpair.2 cf t.unpair.1 with
    | none => simp [hev] at ht
    | some sc =>
      simp only [hev] at ht
      by_cases hb : isBFCode 0 sc = true
      · simp only [hb, ↓reduceIte] at ht
        rw [encodeSentence_of_decodeSentence ht]
        exact ⟨t.unpair.1, Nat.Partrec.Code.evaln_sound hev⟩
      · simp [hb] at ht
  · rintro ⟨n, hn⟩
    obtain ⟨steps, hst⟩ := Nat.Partrec.Code.evaln_complete.mp hn
    refine ⟨Nat.pair n steps, ?_⟩
    have hb : isBFCode 0 (encodeSentence σ) = true := (isBFCode_exists 0 _).mpr ⟨σ, rfl⟩
    have hcode : genStepCode (codeNat cf) (Nat.pair n steps) = encodeSentence σ + 1 := by
      rw [genStepCode, Nat.unpair_pair, decodeCode_codeNat]
      dsimp only; rw [hst]; dsimp only; rw [if_pos hb]
    rw [genStep, hcode]; exact decodeSentence_encodeSentence σ

/-! ## Section 5: Prefix-free codes, Kleene fixed-point decompressor, and `c_T = d_T = 6` -/

lemma primrec_posCode : Primrec posCode := by
  have heq : posCode = fun l : List Bool =>
      l.foldr (fun b acc => if b then 2 * acc + 1 else 2 * acc) 1 := by
    funext l
    induction l with
    | nil => rfl
    | cons b tl ih => cases b <;> simp [posCode, ← ih]
  rw [heq]
  have h2 : Primrec fun p : List Bool × Bool × ℕ => 2 * p.2.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.succ.comp h2) h2).to₂

lemma primrec_ofPosCode : Primrec ofPosCode := by
  let tbl : ℕ → List (List Bool) := fun n =>
    Nat.rec ([] : List (List Bool)) (fun k acc =>
      acc ++ [if k ≤ 1 then ([] : List Bool) else decide (k % 2 = 1) :: acc[k / 2]?.getD [] ]) n
  have hlen : ∀ n, (tbl n).length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [tbl, ih]
  have hget : ∀ n j, j < n → (tbl n)[j]? = some (ofPosCode j) := by
    intro n; induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · change (tbl n ++ [_])[j]? = _
        rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
        exact ih j hlt
      · subst hjeq
        change (tbl j ++ [_])[j]? = _
        rw [List.getElem?_append_right (by rw [hlen])]
        simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
        match j with
        | 0 => simp [ofPosCode]
        | 1 => simp [ofPosCode]
        | m + 2 =>
          rw [if_neg (by omega), ih ((m + 2) / 2) (by omega), Option.getD_some, ofPosCode]
          by_cases hm : (m + 2) % 2 = 1 <;> simp [hm]
  have htbl : Primrec tbl := by
    have hst : Primrec₂ fun (_ : ℕ) (r : ℕ × List (List Bool)) =>
        r.2 ++ [if r.1 ≤ 1 then ([] : List Bool)
          else decide (r.1 % 2 = 1) :: r.2[r.1 / 2]?.getD [] ] := by
      have hk : Primrec fun q : ℕ × ℕ × List (List Bool) => q.2.1 :=
        Primrec.fst.comp Primrec.snd
      have hl : Primrec fun q : ℕ × ℕ × List (List Bool) => q.2.2 :=
        Primrec.snd.comp Primrec.snd
      have hbit := (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2))
        (Primrec.const 1)).decide
      have hsub := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hl (Primrec.nat_div.comp hk (Primrec.const 2)))
        (Primrec.const ([] : List Bool))
      have hv := Primrec.ite (Primrec.nat_le.comp hk (Primrec.const 1))
        (Primrec.const ([] : List Bool)) (Primrec.list_cons.comp hbit hsub)
      exact (Primrec.list_append.comp hl
        (Primrec.list_cons.comp hv (Primrec.const ([] : List (List Bool))))).to₂
    exact (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List (List Bool))) hst).of_eq
      fun _ => rfl
  have heq : ofPosCode = fun k => (tbl (k + 1))[k]?.getD [] := by
    funext k; rw [hget (k + 1) k (Nat.lt_succ_self k), Option.getD_some]
  rw [heq]
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (htbl.comp Primrec.succ) Primrec.id) (Primrec.const [])

/-- Prefix-free self-delimiting binary encoding `gammaCode : ℕ → List Bool`. -/
def gammaCode (i : ℕ) : List Bool :=
  let w := ofPosCode (i + 1)
  List.replicate w.length false ++ (true :: w)

def countFalse : List Bool → ℕ
  | [] => 0
  | false :: tl => countFalse tl + 1
  | true :: _ => 0

lemma primrec_countFalse : Primrec countFalse := by
  have heq : countFalse = fun l : List Bool =>
      l.foldr (fun b acc => if b then 0 else acc + 1) 0 := by
    funext l; induction l with
    | nil => rfl
    | cons b tl ih => cases b <;> simp [countFalse, ih]
  rw [heq]
  exact Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.const 0) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂

lemma primrec_listReplicateFalse : Primrec fun n : ℕ => List.replicate n false :=
  (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
    (Primrec.list_cons.comp (Primrec.const false) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun n => by
        dsimp only [id]
        induction n with
        | zero => rfl
        | succ n ih => dsimp only at ih ⊢; rw [ih, List.replicate_succ]

lemma primrec_gammaCode : Primrec gammaCode := by
  have hw : Primrec fun i : ℕ => ofPosCode (i + 1) := primrec_ofPosCode.comp Primrec.succ
  exact Primrec.list_append.comp
    (primrec_listReplicateFalse.comp (Primrec.list_length.comp hw))
    (Primrec.list_cons.comp (Primrec.const true) hw)

def decodeGamma (l : List Bool) : Option (ℕ × List Bool) :=
  let k := countFalse l
  match l.drop k with
  | true :: rest =>
    if k ≤ rest.length then some (posCode (rest.take k) - 1, rest.drop k) else none
  | _ => none

lemma primrec_listDropBool : Primrec₂ fun (n : ℕ) (l : List Bool) => l.drop n := by
  have tailDrop : ∀ (n : ℕ) (l : List Bool), (l.drop n).tail = l.drop (n + 1) := by
    intro n; induction n with
    | zero => intro l; cases l <;> rfl
    | succ n ih => intro l; cases l with | nil => rfl | cons _ tl => exact ih tl
  have h : Primrec fun p : ℕ × List Bool => p.2.drop p.1 :=
    (Primrec.nat_rec' (f := fun p : ℕ × List Bool => p.1) Primrec.fst Primrec.snd
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ⟨n, l⟩ => by
        dsimp only
        induction n with
        | zero => rfl
        | succ n ih => dsimp only at ih ⊢; rw [ih, tailDrop]
  exact h.to₂

lemma primrec_listTakeBool : Primrec₂ fun (n : ℕ) (l : List Bool) => l.take n := by
  have h : Primrec fun p : ℕ × List Bool => p.2.take p.1 :=
    (Primrec.list_reverse.comp (primrec_listDropBool.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (Primrec.list_reverse.comp Primrec.snd))).of_eq fun ⟨n, l⟩ => by
        dsimp only
        rw [List.drop_reverse, List.reverse_reverse]
        by_cases hle : n ≤ l.length
        · exact congrArg (fun k => l.take k) (by omega)
        · have h0 : l.length - n = 0 := by omega
          rw [h0, Nat.sub_zero, List.take_of_length_le le_rfl, List.take_of_length_le (by omega)]
  exact h.to₂

lemma primrec_decodeGamma : Primrec decodeGamma := by
  have hk := primrec_countFalse
  have hd := primrec_listDropBool.comp hk Primrec.id
  have hbr : Primrec₂ fun (l : List Bool) (br : Bool × List Bool) =>
      if br.1 = true ∧ countFalse l ≤ br.2.length then
        some (posCode (br.2.take (countFalse l)) - 1, br.2.drop (countFalse l))
      else none := by
    have hk' : Primrec fun q : List Bool × Bool × List Bool => countFalse q.1 :=
      primrec_countFalse.comp Primrec.fst
    have hhd : Primrec fun q : List Bool × Bool × List Bool => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hrest : Primrec fun q : List Bool × Bool × List Bool => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hval := Primrec.pred.comp (primrec_posCode.comp (primrec_listTakeBool.comp hk' hrest))
    have hrem := primrec_listDropBool.comp hk' hrest
    exact (Primrec.ite
      ((Primrec.eq.comp hhd (Primrec.const true)).and
        (Primrec.nat_le.comp hk' (Primrec.list_length.comp hrest)))
      (Primrec.option_some.comp (Primrec.pair hval hrem))
      (Primrec.const none)).to₂
  refine (Primrec.list_casesOn hd (Primrec.const (none : Option (ℕ × List Bool))) hbr).of_eq
    fun l => ?_
  dsimp only [decodeGamma, id]
  rcases l.drop (countFalse l) with _ | ⟨_ | _, rest⟩ <;> simp

lemma countFalse_replicate_true : ∀ (k : ℕ) (r : List Bool),
    countFalse (List.replicate k false ++ true :: r) = k
  | 0, _ => rfl
  | k + 1, r => by
    simp [List.replicate_succ, countFalse, countFalse_replicate_true k r]

lemma split_countFalse : ∀ l : List Bool,
    l = List.replicate (countFalse l) false ++ l.drop (countFalse l)
  | [] => rfl
  | true :: _ => rfl
  | false :: tl => by
    simp only [countFalse, List.replicate_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (List.cons false) (split_countFalse tl)

lemma decodeGamma_append (i : ℕ) (tail : List Bool) :
    decodeGamma (gammaCode i ++ tail) = some (i, tail) := by
  set w := ofPosCode (i + 1)
  have hcf : countFalse (gammaCode i ++ tail) = w.length := by
    simpa [gammaCode, w, List.append_assoc] using countFalse_replicate_true w.length (w ++ tail)
  have hdrop : (gammaCode i ++ tail).drop w.length = true :: (w ++ tail) := by
    simp [gammaCode, w, List.append_assoc]
  simp only [decodeGamma, hcf, hdrop, List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left, Option.some.injEq, Prod.mk.injEq, and_true]
  rw [posCode_ofPosCode (i + 1) (by omega)]; omega

lemma decodeGamma_sound {l : List Bool} {i : ℕ} {tail : List Bool}
    (h : decodeGamma l = some (i, tail)) : l = gammaCode i ++ tail := by
  have hsp := split_countFalse l
  simp only [decodeGamma] at h
  set k := countFalse l
  cases hd : l.drop k with
  | nil => simp [hd] at h
  | cons b rest =>
    cases b with
    | false => simp [hd] at h
    | true =>
      simp only [hd] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hi, rfl⟩ := h
      set u := rest.take k
      have hulen : u.length = k := List.length_take_of_le hle
      have hpu : i + 1 = posCode u := by have := posCode_pos u; omega
      have hof : ofPosCode (i + 1) = u := by rw [hpu, ofPosCode_posCode]
      simp only [gammaCode, hof, hulen, List.append_assoc, List.cons_append]
      have hrest : u ++ rest.drop k = rest := List.take_append_drop k rest
      rw [hrest, ← hd]
      exact hsp

lemma gammaCode_prefix_inj {i j : ℕ} (h : gammaCode i <+: gammaCode j) : i = j := by
  obtain ⟨s, hs⟩ := h
  have h1 := decodeGamma_append i s
  rw [hs, ← List.append_nil (gammaCode j), decodeGamma_append j ([] : List Bool)] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- Exact `⌈log₂ m⌉`-bit binary encoding `binPred m` for all `m ≥ 1`. -/
def binPred (m : ℕ) : List Bool :=
  if m ≤ 1 then [] else true :: ofPosCode (m - 1)

def decodeBinPred : List Bool → Option ℕ
  | [] => some 1
  | false :: _ => none
  | true :: w => some (posCode w + 1)

lemma primrec_binPred : Primrec binPred :=
  Primrec.ite (Primrec.nat_le.comp Primrec.id (Primrec.const 1)) (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const true) (primrec_ofPosCode.comp Primrec.pred))

lemma primrec_decodeBinPred : Primrec decodeBinPred :=
  (Primrec.list_casesOn Primrec.id (Primrec.const (some 1))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.option_some.comp (Primrec.succ.comp (primrec_posCode.comp
        (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)).to₂).of_eq fun l => by
        rcases l with _ | ⟨_ | _, w⟩ <;> rfl

lemma decodeBinPred_binPred {m : ℕ} (hm : 1 ≤ m) : decodeBinPred (binPred m) = some m := by
  by_cases h1 : m ≤ 1
  · have : m = 1 := by omega
    subst this; rfl
  · simp only [binPred, h1, ↓reduceIte, decodeBinPred, Option.some.injEq]
    rw [posCode_ofPosCode (m - 1) (by omega)]; omega

lemma decodeBinPred_sound {r : List Bool} {m : ℕ} (h : decodeBinPred r = some m) :
    1 ≤ m ∧ binPred m = r := by
  cases r with
  | nil => simp [decodeBinPred] at h; subst h; exact ⟨le_rfl, rfl⟩
  | cons b w =>
    cases b with
    | false => simp [decodeBinPred] at h
    | true =>
      simp only [decodeBinPred, Option.some.injEq] at h; subst h
      have hp := posCode_pos w
      refine ⟨by omega, ?_⟩
      simp [binPred, show ¬ posCode w + 1 ≤ 1 by omega, ofPosCode_posCode]

lemma binPred_length {m : ℕ} (hm : 1 ≤ m) : (binPred m).length = Nat.clog 2 m := by
  by_cases h1 : m ≤ 1
  · have : m = 1 := by omega
    subst this; simp [binPred]
  · simp only [binPred, h1, ↓reduceIte, List.length_cons]
    set w := ofPosCode (m - 1)
    have hpw : posCode w = m - 1 := posCode_ofPosCode (m - 1) (by omega)
    obtain ⟨hb1, hb2⟩ := posCode_bounds w
    rw [hpw] at hb1 hb2
    apply le_antisymm
    · by_contra hgt
      have hle : Nat.clog 2 m ≤ w.length := by omega
      have hmpow : m ≤ 2 ^ w.length := (Nat.clog_le_iff_le_pow (by omega)).mp hle
      omega
    · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)

/-- Additively optimal base decompressor `univBase : List Bool →. ℕ`. -/
def univBase (q : List Bool) : Part ℕ :=
  (Part.ofOption (decodeGamma q)).bind fun ir => (decodeCode ir.1).eval (posCode ir.2)

lemma partrec_univBase : Partrec univBase := by
  have h2 : Partrec fun q : List Bool × (ℕ × List Bool) =>
      (decodeCode q.2.1).eval (posCode q.2.2) :=
    Nat.Partrec.Code.eval_part.comp
      (primrec_decodeCode.to_comp.comp (Computable.fst.comp Computable.snd))
      (primrec_posCode.to_comp.comp (Computable.snd.comp Computable.snd))
  exact Partrec.bind (Computable.ofOption primrec_decodeGamma.to_comp) h2.to₂

lemma univBase_optimal :
    ∀ V : List Bool →. ℕ, Partrec V →
      ∃ c : ℕ, ∀ p : List Bool, ∀ x : ℕ, x ∈ V p →
        ∃ q : List Bool, q.length ≤ p.length + c ∧ x ∈ univBase q := by
  intro V hV
  have hg : Nat.Partrec (fun k : ℕ => V (ofPosCode k)) :=
    Partrec.nat_iff.mp (hV.comp primrec_ofPosCode.to_comp)
  obtain ⟨cV, hcV⟩ := Nat.Partrec.Code.exists_code.mp hg
  let pref := gammaCode (codeNat cV)
  refine ⟨pref.length, fun p x hx => ⟨pref ++ p, by simp [Nat.add_comm], ?_⟩⟩
  rw [univBase, show decodeGamma (pref ++ p) = some (codeNat cV, p) from
    decodeGamma_append (codeNat cV) p]
  simp only [Part.coe_some, Part.bind_some, decodeCode_codeNat, hcV, ofPosCode_posCode]
  exact hx

lemma univBase_surj (x : ℕ) : ∃ q : List Bool, x ∈ univBase q := by
  have hV : Partrec (fun p : List Bool => Part.some (posCode p - 1)) :=
    Computable.partrec (Primrec.pred.comp primrec_posCode).to_comp
  obtain ⟨_, hc⟩ := univBase_optimal _ hV
  obtain ⟨q, _, hq⟩ := hc (ofPosCode (x + 1)) x (by
    simp [posCode_ofPosCode (x + 1) (by omega)])
  exact ⟨q, hq⟩

/-- Finite enumeration of all binary words of length `≤ 3`, yielding a classical upper bound `N₀`
on all outputs of `univBase q` for `q.length ≤ 3`. -/
def wordsOfLen : ℕ → List (List Bool)
  | 0 => [ [] ]
  | k + 1 => (wordsOfLen k).map (List.cons false) ++ (wordsOfLen k).map (List.cons true)

lemma mem_wordsOfLen : ∀ (k : ℕ) (q : List Bool), q ∈ wordsOfLen k ↔ q.length = k
  | 0, [] => by simp [wordsOfLen]
  | 0, _ :: _ => by simp [wordsOfLen]
  | k + 1, [] => by simp [wordsOfLen]
  | k + 1, false :: tl => by simp [wordsOfLen, mem_wordsOfLen k tl]
  | k + 1, true :: tl => by simp [wordsOfLen, mem_wordsOfLen k tl]

lemma exists_univBase_le3_bound :
    ∃ N₀ : ℕ, ∀ q : List Bool, q.length ≤ 3 → ∀ y ∈ univBase q, y ≤ N₀ := by
  classical
  let shortWords : List (List Bool) :=
    wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2 ++ wordsOfLen 3
  let valOrZero : List Bool → ℕ := fun q =>
    if h : (univBase q).Dom then (univBase q).get h else 0
  let maxList : List ℕ → ℕ := fun l => l.foldr max 0
  have hle_max : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons b tl ih =>
      rcases List.mem_cons.mp ha with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  refine ⟨maxList (shortWords.map valOrZero), fun q hq y hy => ?_⟩
  have hmem : q ∈ shortWords := by
    simp only [shortWords, List.mem_append, mem_wordsOfLen]; omega
  obtain ⟨hd, rfl⟩ := hy
  have hv : valOrZero q = (univBase q).get hd := dif_pos hd
  rw [← hv]
  exact hle_max _ _ (List.mem_map_of_mem hmem)

/-- Partial recursive unbounded search returning the payload of the least `t` with `f a t = some x`
(and diverging if no such `t` exists). -/
def firstSome {α : Type} (f : α → ℕ → Option ℕ) (a : α) : Part ℕ :=
  (Nat.rfind fun t => Part.some (f a t).isSome).bind fun t => Part.ofOption (f a t)

lemma partrec_firstSome {α : Type} [Primcodable α] {f : α → ℕ → Option ℕ}
    (hf : Primrec₂ f) : Partrec (firstSome f) := by
  have hfind : Partrec (fun a : α => Nat.rfind fun t => Part.some (f a t).isSome) :=
    Partrec.rfind (Computable.partrec (Primrec.option_isSome.comp hf).to_comp).to₂
  exact Partrec.bind hfind (Computable.ofOption hf.to_comp).to₂

lemma mem_firstSome_iff {α : Type} (f : α → ℕ → Option ℕ) (a : α) (x : ℕ) :
    x ∈ firstSome f a ↔ ∃ t : ℕ, f a t = some x ∧ ∀ t' < t, f a t' = none := by
  rw [firstSome, Part.mem_bind_iff]
  constructor
  · rintro ⟨t, ht, hft⟩
    obtain ⟨_, hlt⟩ := Nat.mem_rfind.mp ht
    have hfx : f a t = some x := Part.mem_ofOption.mp hft
    refine ⟨t, hfx, fun t' ht' => ?_⟩
    have hf' : (f a t').isSome = false := (Part.mem_some_iff.mp (hlt ht')).symm
    cases h : f a t' <;> simp [h] at hf' ⊢
  · rintro ⟨t, hft, hlt⟩
    refine ⟨t, Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (by simp [hft]), fun {t'} ht' =>
      Part.mem_some_iff.mpr (by simp [hlt t' ht'])⟩, Part.mem_ofOption.mpr hft⟩

lemma firstSome_eq_none {α : Type} (f : α → ℕ → Option ℕ) (a : α)
    (h : ∀ t : ℕ, f a t = none) : firstSome f a = Part.none := by
  refine Part.eq_none_iff.mpr fun x hx => ?_
  obtain ⟨t, hft, _⟩ := (mem_firstSome_iff f a x).mp hx
  rw [h t] at hft; cases hft

/-- Step-level matchers for the privileged theory `[false]` and the universal branch. -/
def stepMatch (xs : Fin 5 → ℕ) (p : ℕ × ℕ) (t : ℕ) : Option ℕ :=
  let o := thmStepCode xs p.1 t
  if o = 0 then none else matchKge p.1 p.2 (o - 1)

def genMatch (p : ℕ × ℕ × ℕ) (t : ℕ) : Option ℕ :=
  let o := genStepCode p.1 t
  if o = 0 then none else matchKge p.2.1 p.2.2 (o - 1)

lemma primrec_stepMatch (xs : Fin 5 → ℕ) : Primrec₂ (stepMatch xs) := by
  have hgen : ∀ (sc : ℕ → ℕ → ℕ) (mk : ℕ → ℕ → ℕ → Option ℕ),
      Primrec₂ sc → (Primrec fun q : ℕ × ℕ × ℕ => mk q.1 q.2.1 q.2.2) →
      Primrec₂ (fun (p : ℕ × ℕ) (t : ℕ) =>
        if sc p.1 t = 0 then none else mk p.1 p.2 (sc p.1 t - 1)) := by
    intro sc mk hsc hmk
    have ho : Primrec fun q : (ℕ × ℕ) × ℕ => sc q.1.1 q.2 :=
      hsc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hm : Primrec fun q : (ℕ × ℕ) × ℕ => mk q.1.1 q.1.2 (sc q.1.1 q.2 - 1) :=
      hmk.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pred.comp ho)))
    exact (Primrec.ite (Primrec.eq.comp ho (Primrec.const 0)) (Primrec.const none) hm).to₂
  exact hgen (thmStepCode xs) matchKge (primrec_thmStepCode xs) primrec_matchKge

lemma primrec_genMatch : Primrec₂ genMatch := by
  have hgen : ∀ (gc : ℕ → ℕ → ℕ) (mk : ℕ → ℕ → ℕ → Option ℕ),
      Primrec₂ gc → (Primrec fun q : ℕ × ℕ × ℕ => mk q.1 q.2.1 q.2.2) →
      Primrec₂ (fun (p : ℕ × ℕ × ℕ) (t : ℕ) =>
        if gc p.1 t = 0 then none else mk p.2.1 p.2.2 (gc p.1 t - 1)) := by
    intro gc mk hgc hmk
    have ho : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => gc q.1.1 q.2 :=
      hgc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hm : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => mk q.1.2.1 q.1.2.2 (gc q.1.1 q.2 - 1) :=
      hmk.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.pred.comp ho)))
    exact (Primrec.ite (Primrec.eq.comp ho (Primrec.const 0)) (Primrec.const none) hm).to₂
  exact hgen genStepCode matchKge primrec_genStepCode primrec_matchKge

lemma optMatch_eq_some_iff (cNat m : ℕ) (o : Option arithLang.Sentence) (x : ℕ) :
    (if encodeOptSentence o = 0 then none else matchKge cNat m (encodeOptSentence o - 1)) =
      some x ↔ o = some (subst2 (kgeFormula cNat) x m) := by
  cases o with
  | none => simp [encodeOptSentence]
  | some σ =>
    rw [encodeOptSentence, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      matchKge_eq_some_iff, Option.some.injEq]

lemma optMatch_eq_none_iff (cNat m : ℕ) (o : Option arithLang.Sentence) :
    (if encodeOptSentence o = 0 then none else matchKge cNat m (encodeOptSentence o - 1)) =
      none ↔ ∀ y : ℕ, o ≠ some (subst2 (kgeFormula cNat) y m) := by
  cases o with
  | none => simp [encodeOptSentence]
  | some σ =>
    rw [encodeOptSentence, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      matchKge_eq_none_iff]
    exact ⟨fun h y hy => h y (Option.some.inj hy), fun h y hy => h y (congrArg some hy)⟩

/-- Parameterized decompressor body `decompBody xs w cNat` to which Kleene's recursion theorem
`Nat.Partrec.Code.fixed_point₂` is applied. -/
def decompWord (xs : Fin 5 → ℕ) (cNat : ℕ) (w : List Bool) : Part ℕ :=
  match w with
  | false :: q => univBase q
  | true :: false :: r =>
    (Part.ofOption (decodeBinPred r)).bind fun m => firstSome (stepMatch xs) (cNat, m)
  | true :: true :: true :: true :: rest =>
    (Part.ofOption (decodeGamma rest)).bind fun ir =>
      (Part.ofOption (decodeBinPred ir.2)).bind fun m => firstSome genMatch (ir.1, cNat, m)
  | _ => Part.none

/-- Branch classifier of `decompWord`: returns `Sum`-free tag `0` (none), `1` (univBase `q`),
`2` (privileged search `r`), or `3` (general search `rest`). -/
def classifyWord : List Bool → ℕ × List Bool
  | false :: q => (1, q)
  | true :: false :: r => (2, r)
  | true :: true :: true :: true :: rest => (3, rest)
  | _ => (0, [])

lemma primrec_classifyWord : Primrec classifyWord := by
  have hb : ∀ k : ℕ, Primrec fun l : List Bool => l[k]? :=
    fun k => Primrec.list_getElem?.comp Primrec.id (Primrec.const k)
  have isB : ∀ (k : ℕ) (v : Bool), PrimrecPred fun l : List Bool => l[k]? = some v :=
    fun k v => Primrec.eq.comp (hb k) (Primrec.const (some v))
  have dr : ∀ k : ℕ, Primrec fun l : List Bool => l.drop k :=
    fun k => primrec_listDropBool.comp (Primrec.const k) Primrec.id
  have heq : classifyWord = fun l : List Bool =>
      if l[0]? = some false then (1, l.drop 1)
      else if l[0]? = some true ∧ l[1]? = some false then (2, l.drop 2)
      else if l[0]? = some true ∧ l[1]? = some true ∧
          l[2]? = some true ∧ l[3]? = some true then (3, l.drop 4)
      else (0, []) := by
    funext l
    rcases l with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, rest⟩⟩⟩⟩ <;> rfl
  rw [heq]
  exact Primrec.ite (isB 0 false) (Primrec.pair (Primrec.const 1) (dr 1))
    (Primrec.ite ((isB 0 true).and (isB 1 false)) (Primrec.pair (Primrec.const 2) (dr 2))
      (Primrec.ite ((isB 0 true).and ((isB 1 true).and ((isB 2 true).and (isB 3 true))))
        (Primrec.pair (Primrec.const 3) (dr 4))
        (Primrec.const (0, []))))

def decompF (xs : Fin 5 → ℕ) (c : Nat.Partrec.Code) (k : ℕ) : Part ℕ :=
  if k = 0 then Part.none else decompWord xs (codeNat c) (ofPosCode k)

lemma partrec_decompF (xs : Fin 5 → ℕ) : Partrec₂ (decompF xs) := by
  let P := Nat.Partrec.Code × ℕ
  have hpart_ite : ∀ {condP : P → Prop} [DecidablePred condP] {f g : P →. ℕ},
      PrimrecPred condP → Partrec f → Partrec g →
      Partrec (fun p : P => if condP p then f p else g p) := by
    intro condP _ f g hc hf hg
    have hfN : Nat.Partrec fun n : ℕ =>
        (Part.ofOption (Encodable.decode (α := P) n)).bind f :=
      Partrec.nat_iff.mp (Partrec.bind (Computable.ofOption Primrec.decode.to_comp)
        (hf.comp Computable.snd).to₂)
    have hgN : Nat.Partrec fun n : ℕ =>
        (Part.ofOption (Encodable.decode (α := P) n)).bind g :=
      Partrec.nat_iff.mp (Partrec.bind (Computable.ofOption Primrec.decode.to_comp)
        (hg.comp Computable.snd).to₂)
    obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hfN
    obtain ⟨cg, hcg⟩ := Nat.Partrec.Code.exists_code.mp hgN
    have hsel : Computable (fun p : P => if condP p then cf else cg) :=
      (Primrec.ite hc (Primrec.const cf) (Primrec.const cg)).to_comp
    refine (Nat.Partrec.Code.eval_part.comp hsel Primrec.encode.to_comp).of_eq fun p => ?_
    have hbind : ∀ (hfn : P →. ℕ), (Part.some p).bind hfn = hfn p := fun hfn =>
      Part.ext fun _ => ⟨fun hx => by
          obtain ⟨_, hq, h2⟩ := Part.mem_bind_iff.mp hx
          rwa [Part.mem_some_iff.mp hq] at h2,
        fun hx => Part.mem_bind_iff.mpr ⟨p, Part.mem_some p, hx⟩⟩
    by_cases h : condP p <;>
      (simp only [h, ↓reduceIte, hcf, hcg, Encodable.encodek, Part.coe_some]; apply hbind)
  have hcl : Primrec fun p : P => classifyWord (ofPosCode p.2) :=
    primrec_classifyWord.comp (primrec_ofPosCode.comp Primrec.snd)
  have htag : Primrec fun p : P => (classifyWord (ofPosCode p.2)).1 := Primrec.fst.comp hcl
  have hpay : Primrec fun p : P => (classifyWord (ofPosCode p.2)).2 := Primrec.snd.comp hcl
  have hcNat : Primrec fun p : P => codeNat p.1 := primrec_codeNat.comp Primrec.fst
  have hbr1 : Partrec fun p : P => univBase (classifyWord (ofPosCode p.2)).2 :=
    partrec_univBase.comp hpay.to_comp
  have hbr2 : Partrec fun p : P =>
      (Part.ofOption (decodeBinPred (classifyWord (ofPosCode p.2)).2)).bind fun m =>
        firstSome (stepMatch xs) (codeNat p.1, m) := by
    have hk2 : Partrec fun q : P × ℕ => firstSome (stepMatch xs) (codeNat q.1.1, q.2) :=
      (partrec_firstSome (primrec_stepMatch xs)).comp
        (Computable.pair (hcNat.to_comp.comp Computable.fst) Computable.snd)
    exact Partrec.bind (Computable.ofOption (primrec_decodeBinPred.comp hpay).to_comp) hk2.to₂
  have hbr3 : Partrec fun p : P =>
      (Part.ofOption (decodeGamma (classifyWord (ofPosCode p.2)).2)).bind fun ir =>
        (Part.ofOption (decodeBinPred ir.2)).bind fun m =>
          firstSome genMatch (ir.1, codeNat p.1, m) := by
    have hk3b : Partrec fun r : (P × (ℕ × List Bool)) × ℕ =>
        firstSome genMatch (r.1.2.1, codeNat r.1.1.1, r.2) :=
      (partrec_firstSome primrec_genMatch).comp
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.pair
            (hcNat.to_comp.comp (Computable.fst.comp Computable.fst)) Computable.snd))
    have hk3a : Partrec fun q : P × (ℕ × List Bool) =>
        (Part.ofOption (decodeBinPred q.2.2)).bind fun m =>
          firstSome genMatch (q.2.1, codeNat q.1.1, m) :=
      Partrec.bind
        (Computable.ofOption (primrec_decodeBinPred.to_comp.comp
          (Computable.snd.comp Computable.snd))) hk3b.to₂
    exact Partrec.bind (Computable.ofOption (primrec_decodeGamma.comp hpay).to_comp) hk3a.to₂
  have hnone : Partrec (fun _ : P => (Part.none : Part ℕ)) := Partrec.const' Part.none
  have hcomb := hpart_ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) hnone
    (hpart_ite (Primrec.eq.comp htag (Primrec.const 1)) hbr1
      (hpart_ite (Primrec.eq.comp htag (Primrec.const 2)) hbr2
        (hpart_ite (Primrec.eq.comp htag (Primrec.const 3)) hbr3 hnone)))
  refine hcomb.of_eq fun ⟨c, k⟩ => ?_
  by_cases hk : k = 0
  · simp [decompF, hk]
  · simp only [decompF, hk, ↓reduceIte]
    rcases ofPosCode k with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, rest⟩⟩⟩⟩ <;>
      simp [classifyWord, decompWord]

/-- Theory-enumerating self-delimiting machine system `(theoryDom, theoryM xs cNat)`. -/
def theoryDom : Set (List Bool) :=
  { p | p = [false] ∨ ∃ i : ℕ, p = [true, true, true] ++ gammaCode i }

def decTheoryDom (p : List Bool) : Bool :=
  if p = [false] then true
  else if p.take 3 = [true, true, true] then
    match decodeGamma (p.drop 3) with
    | some (_, []) => true
    | _ => false
  else false

lemma primrec_decTheoryDom : Primrec decTheoryDom := by
  have ht3 := primrec_listTakeBool.comp (Primrec.const 3) Primrec.id
  have hd3 := primrec_listDropBool.comp (Primrec.const 3) Primrec.id
  have hdg : Primrec fun p : List Bool =>
      match decodeGamma (p.drop 3) with | some (_, []) => true | _ => false :=
    (Primrec.option_casesOn (primrec_decodeGamma.comp hd3) (Primrec.const false)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List Bool)))
        (Primrec.const true) (Primrec.const false)).to₂).of_eq fun p => by
          dsimp only [id]
          rcases decodeGamma (p.drop 3) with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [false])) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp ht3 (Primrec.const [true, true, true]))
      hdg (Primrec.const false))

lemma mem_theoryDom_iff (p : List Bool) : p ∈ theoryDom ↔ decTheoryDom p = true := by
  change (p = [false] ∨ ∃ i : ℕ, p = [true, true, true] ++ gammaCode i) ↔ _
  simp only [decTheoryDom]
  by_cases hf : p = [false]
  · simp [hf]
  · simp only [hf, ↓reduceIte, false_or]
    constructor
    · rintro ⟨i, rfl⟩
      have hdg : decodeGamma (gammaCode i) = some (i, []) := by
        simpa using decodeGamma_append i []
      simp [hdg]
    · intro h
      split_ifs at h with ht
      cases hdg : decodeGamma (p.drop 3) with
      | none => simp [hdg] at h
      | some ir =>
        rcases ir with ⟨i, rem⟩
        cases rem with
        | cons _ _ => simp [hdg] at h
        | nil =>
          have hdr := decodeGamma_sound hdg
          rw [List.append_nil] at hdr
          exact ⟨i, by rw [← List.take_append_drop 3 p, ht, hdr]⟩

def theoryM (xs : Fin 5 → ℕ) (cNat : ℕ) (p : List Bool) (t : ℕ) : Option arithLang.Sentence :=
  if p = [false] then thmStep xs cNat t
  else if p.take 3 = [true, true, true] then
    match decodeGamma (p.drop 3) with
    | some (i, []) => genStep i t
    | _ => none
  else none

lemma theoryM_false (xs : Fin 5 → ℕ) (cNat t : ℕ) :
    theoryM xs cNat [false] t = thmStep xs cNat t := rfl

lemma theoryM_gen (xs : Fin 5 → ℕ) (cNat i t : ℕ) :
    theoryM xs cNat ([true, true, true] ++ gammaCode i) t = genStep i t := by
  have hdg : decodeGamma (gammaCode i) = some (i, []) := by
    simpa using decodeGamma_append i []
  simp [theoryM, hdg]

lemma isTheoryMachineSystem_theoryM (xs : Fin 5 → ℕ) (cNat : ℕ) :
    IsTheoryMachineSystem theoryDom (theoryM xs cNat) := by
  refine ⟨?_, ?_, ⟨decTheoryDom, primrec_decTheoryDom.to_comp, mem_theoryDom_iff⟩, ?_, ?_⟩
  · rintro p (rfl | ⟨i, rfl⟩)
    · simp
    · simp
  · rintro p (rfl | ⟨i, rfl⟩) q (rfl | ⟨j, rfl⟩) hpref
    · rfl
    · obtain ⟨_, hs⟩ := hpref; simp at hs
    · obtain ⟨_, hs⟩ := hpref; simp at hs
    · simp only [List.cons_append, List.prefix_cons_inj] at hpref
      rw [gammaCode_prefix_inj hpref]
  · let stepTot : List Bool × ℕ → ℕ := fun q => encodeOptSentence (theoryM xs cNat q.1 q.2)
    have hprim : Primrec stepTot := by
      have heq : stepTot = fun q : List Bool × ℕ =>
          if q.1 = [false] then thmStepCode xs cNat q.2
          else if q.1.take 3 = [true, true, true] then
            match decodeGamma (q.1.drop 3) with
            | some (i, []) => genStepCode i q.2
            | _ => 0
          else 0 := by
        funext ⟨p, t⟩
        simp only [stepTot, theoryM]
        by_cases hf : p = [false]
        · simp [hf, encodeOpt_thmStep]
        · simp only [hf, ↓reduceIte]
          by_cases ht : p.take 3 = [true, true, true]
          · simp only [ht, ↓reduceIte]
            cases decodeGamma (p.drop 3) with
            | none => rfl
            | some ir =>
              rcases ir with ⟨i, _ | ⟨_, _⟩⟩
              · exact encodeOpt_genStep i t
              · rfl
          · simp [ht, encodeOptSentence]
      rw [heq]
      have hp : Primrec fun q : List Bool × ℕ => q.1 := Primrec.fst
      have ht : Primrec fun q : List Bool × ℕ => q.2 := Primrec.snd
      have ht3 := primrec_listTakeBool.comp (Primrec.const 3) hp
      have hd3 := primrec_listDropBool.comp (Primrec.const 3) hp
      have hbr1 := (primrec_thmStepCode xs).comp (Primrec.const cNat) ht
      have hbr2 : Primrec fun q : List Bool × ℕ =>
          match decodeGamma (q.1.drop 3) with
          | some (i, []) => genStepCode i q.2 | _ => 0 :=
        (Primrec.option_casesOn (primrec_decodeGamma.comp hd3) (Primrec.const 0)
          (Primrec.ite
            (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List Bool)))
            (primrec_genStepCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
            (Primrec.const 0)).to₂).of_eq fun q => by
              rcases decodeGamma (q.1.drop 3) with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
      exact Primrec.ite (Primrec.eq.comp hp (Primrec.const [false])) hbr1
        (Primrec.ite (Primrec.eq.comp ht3 (Primrec.const [true, true, true]))
          hbr2 (Primrec.const 0))
    exact ⟨fun q => Part.some (stepTot q), Computable.partrec hprim.to_comp,
      fun _ _ _ => Part.mem_some _⟩
  · intro S hS
    obtain ⟨i, hi⟩ := exists_genStep_of_re hS
    refine ⟨[true, true, true] ++ gammaCode i, Or.inr ⟨i, rfl⟩, ?_⟩
    simp only [theoryM_gen]; exact hi

/-- Exact values of `Nat.clog 2 m` for `1 ≤ m ≤ 6`. -/
lemma clog2_small :
    Nat.clog 2 1 = 0 ∧ Nat.clog 2 2 = 1 ∧ Nat.clog 2 3 = 2 ∧
    Nat.clog 2 4 = 2 ∧ Nat.clog 2 5 = 3 ∧ Nat.clog 2 6 = 3 := by
  have c1 : Nat.clog 2 1 = 0 := by simp
  have step : ∀ n : ℕ, 1 < n → Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
    fun n hn => Nat.clog_of_one_lt (by omega) hn
  have c2 : Nat.clog 2 2 = 1 := by rw [step 2 (by omega)]; simp [c1]
  have c3 : Nat.clog 2 3 = 2 := by rw [step 3 (by omega)]; simp [c2]
  have c4 : Nat.clog 2 4 = 2 := by rw [step 4 (by omega)]; simp [c2]
  have c5 : Nat.clog 2 5 = 3 := by rw [step 5 (by omega)]; simp [c3]
  have c6 : Nat.clog 2 6 = 3 := by rw [step 6 (by omega)]; simp [c3]
  exact ⟨c1, c2, c3, c4, c5, c6⟩

lemma chaitinBound_one_one : chaitinBound 1 1 = 6 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clog2_small
  unfold chaitinBound
  have h6 : 6 ∈ { m : ℕ | 1 ≤ m ∧ 1 + Nat.clog 2 m + 1 < m } := by
    change 1 ≤ 6 ∧ 1 + Nat.clog 2 6 + 1 < 6; omega
  apply le_antisymm (Nat.sInf_le h6)
  have hmem : 1 ≤ sInf { m : ℕ | 1 ≤ m ∧ 1 + Nat.clog 2 m + 1 < m } ∧
      1 + Nat.clog 2 (sInf { m : ℕ | 1 ≤ m ∧ 1 + Nat.clog 2 m + 1 < m }) + 1 <
        sInf { m : ℕ | 1 ≤ m ∧ 1 + Nat.clog 2 m + 1 < m } :=
    Nat.sInf_mem (⟨6, h6⟩ : Set.Nonempty _)
  by_contra hlt
  set m := sInf { m : ℕ | 1 ≤ m ∧ 1 + Nat.clog 2 m + 1 < m }
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with h | h | h | h | h <;>
    (rw [h] at hmem; simp only [c1, c2, c3, c4, c5] at hmem; omega)

lemma isRESentenceSet_of_list (T : arithLang.Theory) (L : List ℕ)
    (hL : ∀ σ : arithLang.Sentence, encodeSentence σ ∈ L ↔ σ ∈ T) :
    IsRESentenceSet T := by
  let f : ℕ →. ℕ := fun n => Part.ofOption L[n]?
  have hf : Nat.Partrec f :=
    Partrec.nat_iff.mp
      (Computable.ofOption (Primrec.list_getElem?.comp (Primrec.const L) Primrec.id).to_comp)
  refine ⟨f, hf, fun σ => ?_⟩
  rw [← hL σ, List.mem_iff_getElem?]
  simp [f]

/-- Main assembly proving `c_T = d_T = 6` with `|p| = 1` and sharp overhead `e = 1`. -/
theorem main_proof :
    ∃ (U : List Bool →. ℕ) (φ : arithLang.Formula (Fin 2))
      (dom : Set (List Bool)) (M : List Bool → ℕ → Option arithLang.Sentence)
      (e : ℕ) (T : arithLang.Theory) (p : List Bool),
      IsOptimalDecompressor U ∧
      RepresentsComplexity U φ ∧
      IsTheoryMachineSystem dom M ∧
      IsLeastChaitinOverhead U φ dom M e ∧
      robinsonQ ⊆ T ∧
      IsConsistent T ∧
      IsRESentenceSet T ∧
      EnumeratesTheorems dom M p T ∧
      (∀ q : List Bool, EnumeratesTheorems dom M q T → p.length ≤ q.length) ∧
      chaitinConstant φ T = chaitinBound p.length e := by
  obtain ⟨N₀, hN₀⟩ := exists_univBase_le3_bound
  let xs : Fin 5 → ℕ := fun j => N₀ + 1 + j.val
  obtain ⟨cU, hcU⟩ := Nat.Partrec.Code.fixed_point₂ (partrec_decompF xs)
  let cNat : ℕ := codeNat cU
  let U : List Bool →. ℕ := fun w => cU.eval (posCode w)
  let φ : arithLang.Formula (Fin 2) := kgeFormula cNat
  let M : List Bool → ℕ → Option arithLang.Sentence := theoryM xs cNat
  let T : arithLang.Theory := theoryOf xs cNat
  have hUw : ∀ w : List Bool, U w = decompWord xs cNat w := fun w => by
    have hpos : posCode w ≠ 0 := by have := posCode_pos w; omega
    change cU.eval (posCode w) = _
    rw [hcU]
    simp [decompF, hpos, ofPosCode_posCode, cNat]
  -- 1. `IsOptimalDecompressor U` and surjectivity of `U`.
  have hU_part : Partrec U :=
    Nat.Partrec.Code.eval_part.comp (Computable.const cU) primrec_posCode.to_comp
  have hU_opt : IsOptimalDecompressor U := by
    refine ⟨hU_part, fun V hV => ?_⟩
    obtain ⟨c, hc⟩ := univBase_optimal V hV
    refine ⟨c + 1, fun p x hx => ?_⟩
    obtain ⟨q, hqlen, hxq⟩ := hc p x hx
    refine ⟨false :: q, by simp; omega, ?_⟩
    rw [hUw]; exact hxq
  have hU_surj : ∀ x : ℕ, ∃ w : List Bool, x ∈ U w := fun x => by
    obtain ⟨q, hq⟩ := univBase_surj x
    exact ⟨false :: q, by rw [hUw]; exact hq⟩
  -- 2. `RepresentsComplexity U φ`.
  have hRep : RepresentsComplexity U φ :=
    representsComplexity_kge cU U (fun _ => rfl) hU_surj
  -- 3. `IsTheoryMachineSystem theoryDom M`.
  have hSys : IsTheoryMachineSystem theoryDom M := isTheoryMachineSystem_theoryM xs cNat
  -- 4. Exact complexity lower bounds `j.val + 1 ≤ K_U(xs j)` for all `j : Fin 5`.
  have hxs_first : ∀ (m' : ℕ) (hm1 : 1 ≤ m') (hm5 : m' ≤ 5),
      xs ⟨m' - 1, by omega⟩ ∈ firstSome (stepMatch xs) (cNat, m') := by
    intro m' hm1 hm5
    rw [mem_firstSome_iff]
    refine ⟨m' - 1, ?_, fun t' ht' => ?_⟩
    · simp only [stepMatch, ← encodeOpt_thmStep]
      rw [optMatch_eq_some_iff, thmStep_lt5 xs cNat (m' - 1) (by omega)]
      congr 2; omega
    · simp only [stepMatch, ← encodeOpt_thmStep]
      rw [optMatch_eq_none_iff]
      intro y hy
      rw [thmStep_lt5 xs cNat t' (by omega), Option.some.injEq] at hy
      have := (subst2_kgeFormula_inj hy).2
      omega
  have hxs_kc : ∀ j : Fin 5, j.val + 1 ≤ kolmogorovComplexity U (xs j) := by
    intro j
    have hne : Set.Nonempty { l : ℕ | ∃ w : List Bool, w.length = l ∧ xs j ∈ U w } := by
      obtain ⟨w, hw⟩ := hU_surj (xs j); exact ⟨w.length, w, rfl, hw⟩
    obtain ⟨w, hwlen, hxw⟩ := Nat.sInf_mem hne
    change sInf { l : ℕ | ∃ w : List Bool, w.length = l ∧ xs j ∈ U w } ≥ j.val + 1
    rw [← hwlen]
    by_contra hlt
    have hj5 : j.val < 5 := j.isLt
    have hw4 : w.length ≤ 4 := by omega
    rw [hUw] at hxw
    rcases w with _ | ⟨_ | _, w₁⟩
    · exact Part.notMem_none _ hxw
    · -- `w = false :: w₁` with `w₁.length ≤ 3`
      simp only [List.length_cons] at hlt hw4
      have hle := hN₀ w₁ (by omega) (xs j) hxw
      dsimp [xs] at hle; omega
    · rcases w₁ with _ | ⟨_ | _, w₂⟩
      · exact Part.notMem_none _ hxw
      · -- `w = true :: false :: w₂` with `w₂.length + 2 < j.val + 1`
        simp only [List.length_cons] at hlt hw4
        simp only [decompWord, Part.mem_bind_iff, Part.mem_ofOption] at hxw
        obtain ⟨m', hm', hmem⟩ := hxw
        obtain ⟨hm1, hbin⟩ := decodeBinPred_sound hm'
        have hclog : Nat.clog 2 m' = w₂.length := by rw [← binPred_length hm1, hbin]
        have hmpow : m' ≤ 2 ^ w₂.length :=
          (Nat.clog_le_iff_le_pow (by omega)).mp (le_of_eq hclog)
        have hmj : m' - 1 < j.val := by
          have hcases : w₂.length = 0 ∨ w₂.length = 1 ∨ w₂.length = 2 := by omega
          rcases hcases with h | h | h <;> (rw [h] at hmpow hlt; norm_num at hmpow; omega)
        have huniq := Part.mem_unique hmem (hxs_first m' hm1 (by omega))
        dsimp [xs] at huniq; omega
      · rcases w₂ with _ | ⟨_ | _, rest⟩
        · exact Part.notMem_none _ hxw
        · exact Part.notMem_none _ hxw
        · rcases rest with _ | ⟨_ | _, tail⟩
          · exact Part.notMem_none _ hxw
          · exact Part.notMem_none _ hxw
          · simp only [List.length_cons] at hw4
            have ht0 : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst ht0
            have hdn : decodeGamma [] = none := rfl
            simp [decompWord, hdn] at hxw
  -- 5. `IsLeastChaitinOverhead U φ theoryDom M 1`.
  have hOver1 : IsChaitinSearchOverhead U φ theoryDom M 1 := by
    let sp : List Bool → ℕ → List Bool := fun p m => true :: (p ++ binPred m)
    have hsp : Computable₂ sp :=
      (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_append.comp Primrec.fst (primrec_binPred.comp Primrec.snd))).to_comp
    refine ⟨sp, hsp, fun p hp m hm => ?_⟩
    have hlen : (sp p m).length ≤ p.length + Nat.clog 2 m + 1 := by
      simp only [sp, List.length_cons, List.length_append, binPred_length hm]; omega
    rcases hp with rfl | ⟨i, rfl⟩
    · have heval : U (sp [false] m) = firstSome (stepMatch xs) (cNat, m) := by
        simp [sp, hUw, decompWord, decodeBinPred_binPred hm]
      refine ⟨hlen, fun t x ht hlt => ?_, fun hno => ?_⟩
      · rw [heval, mem_firstSome_iff]
        refine ⟨t, ?_, fun t' ht' => ?_⟩
        · simp only [stepMatch, ← encodeOpt_thmStep, optMatch_eq_some_iff]
          exact ht
        · simp only [stepMatch, ← encodeOpt_thmStep, optMatch_eq_none_iff]
          exact hlt t' ht'
      · rw [heval]
        refine firstSome_eq_none _ _ fun t => ?_
        simp only [stepMatch, ← encodeOpt_thmStep, optMatch_eq_none_iff]
        exact hno t
    · have heval : U (sp ([true, true, true] ++ gammaCode i) m) =
          firstSome genMatch (i, cNat, m) := by
        simp [sp, hUw, decompWord, decodeGamma_append, decodeBinPred_binPred hm]
      have hmgen : ∀ s : ℕ, M ([true, true, true] ++ gammaCode i) s = genStep i s :=
        fun s => theoryM_gen xs cNat i s
      refine ⟨hlen, fun t x ht hlt => ?_, fun hno => ?_⟩
      · rw [heval, mem_firstSome_iff]
        refine ⟨t, ?_, fun t' ht' => ?_⟩
        · simp only [genMatch, ← encodeOpt_genStep, optMatch_eq_some_iff]
          rwa [hmgen t] at ht
        · simp only [genMatch, ← encodeOpt_genStep, optMatch_eq_none_iff]
          intro y; rw [← hmgen t']; exact hlt t' ht' y
      · rw [heval]
        refine firstSome_eq_none _ _ fun t => ?_
        simp only [genMatch, ← encodeOpt_genStep, optMatch_eq_none_iff]
        intro y; rw [← hmgen t]; exact hno t y
  have hLeast : IsLeastChaitinOverhead U φ theoryDom M 1 := by
    refine ⟨hOver1, fun e' he' => ?_⟩
    by_contra hlt
    have he0 : e' = 0 := by omega
    subst he0
    obtain ⟨sp, _, hsp⟩ := he'
    obtain ⟨hlen, hfirst, _⟩ := hsp [false] (Or.inl rfl) 5 (by omega)
    have hc5 : Nat.clog 2 5 = 3 := clog2_small.2.2.2.2.1
    have hlen4 : (sp [false] 5).length ≤ 4 := by
      simp only [List.length_cons, List.length_nil, hc5] at hlen; omega
    have hmem : xs 4 ∈ U (sp [false] 5) := by
      refine hfirst 4 (xs 4) (thmStep_lt5 xs cNat 4 (by omega)) fun t' ht' y hy => ?_
      change thmStep xs cNat t' = _ at hy
      rw [thmStep_lt5 xs cNat t' (by omega), Option.some.injEq] at hy
      have := (subst2_kgeFormula_inj hy).2
      omega
    have hsinf : (sp [false] 5).length ∈
        { k : ℕ | ∃ p : List Bool, p.length = k ∧ xs 4 ∈ U p } := ⟨sp [false] 5, rfl, hmem⟩
    have hkc_le : kolmogorovComplexity U (xs 4) ≤ 4 := (Nat.sInf_le hsinf).trans hlen4
    have hkc_ge : 5 ≤ kolmogorovComplexity U (xs 4) := hxs_kc 4
    omega
  -- 6. Theory properties: `Q ⊆ T`, `IsConsistent T`, `IsRESentenceSet T`, `EnumeratesTheorems`,
  --    and shortest machine `p = [false]`.
  have hQT : robinsonQ ⊆ T := Set.subset_union_left
  have hCons : IsConsistent T := by
    refine consistent_of_models fun σ hσ => ?_
    rcases hσ with hQ | ⟨j, rfl⟩
    · exact models_robinsonQ σ hQ
    · exact (hRep.1 (xs j) (j.val + 1)).mpr (hxs_kc j)
  have hRE : IsRESentenceSet T :=
    isRESentenceSet_of_list T (axCodes xs cNat) (mem_axCodes_iff xs cNat)
  have hEnum : EnumeratesTheorems theoryDom M [false] T :=
    ⟨Or.inl rfl, fun σ => thmStep_iff_derives xs cNat σ⟩
  have hMin : ∀ q : List Bool, EnumeratesTheorems theoryDom M q T → [false].length ≤ q.length :=
    fun q hq => hSys.1 q hq.1
  -- 7. Sharp equality `chaitinConstant φ T = chaitinBound ([false].length) 1 = 6`.
  have hNo6 : ∀ x : ℕ, ¬ Derives T (subst2 φ x 6) := by
    classical
    intro x hdx
    have hex : ∃ t : ℕ, ∃ y : ℕ, M [false] t = some (subst2 φ y 6) := by
      obtain ⟨t, ht⟩ := (hEnum.2 (subst2 φ x 6)).mpr hdx
      exact ⟨t, x, ht⟩
    let t₀ := Nat.find hex
    obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex
    have hmin : ∀ t' < t₀, ∀ y : ℕ, M [false] t' ≠ some (subst2 φ y 6) :=
      fun t' ht' y hy => Nat.find_min hex ht' ⟨y, hy⟩
    obtain ⟨sp, _, hsp⟩ := hOver1
    obtain ⟨hlen, hfirst, _⟩ := hsp [false] (Or.inl rfl) 6 (by omega)
    have hmem : x₀ ∈ U (sp [false] 6) := hfirst t₀ x₀ hx₀ hmin
    have hc6 : Nat.clog 2 6 = 3 := clog2_small.2.2.2.2.2
    have hlen5 : (sp [false] 6).length ≤ 5 := by
      simp only [List.length_cons, List.length_nil, hc6] at hlen; omega
    have hkc_lt : kolmogorovComplexity U x₀ < 6 := by
      have hsinf : (sp [false] 6).length ∈
          { k : ℕ | ∃ p : List Bool, p.length = k ∧ x₀ ∈ U p } := ⟨sp [false] 6, rfl, hmem⟩
      have hle : kolmogorovComplexity U x₀ ≤ 5 := (Nat.sInf_le hsinf).trans hlen5
      omega
    have href : Derives T ((subst2 φ x₀ 6).imp BoundedFormula.falsum) :=
      Provable_mono hQT (hRep.2 x₀ 6 hkc_lt)
    have hprv : Derives T (subst2 φ x₀ 6) := (hEnum.2 _).mp ⟨t₀, hx₀⟩
    exact hCons (Provable.mp href hprv)
  have hProvLt6 : ∀ m < 6, ∃ x : ℕ, Derives T (subst2 φ x m) := by
    intro m hm
    rcases m with _ | m'
    · exact ⟨0, Provable_mono hQT (derives_kge_zero cNat)⟩
    · have hj : m' < 5 := by omega
      exact ⟨xs ⟨m', hj⟩, Provable.hyp (n := 0) (Or.inr ⟨⟨m', hj⟩, rfl⟩)⟩
  have hConst6 : chaitinConstant φ T = 6 := by
    unfold chaitinConstant
    have h6 : 6 ∈ { m : ℕ | ∀ x : ℕ, ¬ Derives T (subst2 φ x m) } := hNo6
    apply le_antisymm (Nat.sInf_le h6)
    have hmem : ∀ x : ℕ,
        ¬ Derives T (subst2 φ x (sInf { m : ℕ | ∀ x : ℕ, ¬ Derives T (subst2 φ x m) })) :=
      Nat.sInf_mem (⟨6, h6⟩ : Set.Nonempty _)
    by_contra hlt
    obtain ⟨x, hx⟩ := hProvLt6 _ (Nat.lt_of_not_ge hlt)
    exact hmem x hx
  refine ⟨U, φ, theoryDom, M, 1, T, [false],
    hU_opt, hRep, hSys, hLeast, hQT, hCons, hRE, hEnum, hMin, ?_⟩
  rw [hConst6, show ([false] : List Bool).length = 1 from rfl, chaitinBound_one_one]

end Mo234116Proof

theorem OMA.solution : type_of% @OMA.S_mo_234116.main :=
  Mo234116Proof.main_proof
