import OMAStatements.S_mo_420301
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

namespace MO420301Proof

open scoped Classical

private noncomputable def g (r : ℕ) : ℝ :=
  if r = 0 then 0 else Real.log (r.factorial : ℝ) / (r : ℝ)

private lemma mul_g_eq_log_factorial (r : ℕ) :
    (r : ℝ) * g r = Real.log (r.factorial : ℝ) := by
  by_cases hr : r = 0
  · subst hr
    simp [g]
  · simp only [g, hr, ↓reduceIte]
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    exact mul_div_cancel₀ _ hr'

private lemma g_recurrence {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((r - 1 : ℕ) : ℝ) * g (r - 1) + ((n - r : ℕ) : ℝ) * g r =
      (n : ℝ) * g r - Real.log (r : ℝ) := by
  rw [mul_g_eq_log_factorial (r - 1)]
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_ne : ((r - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
  have hlog : Real.log (r.factorial : ℝ) =
      Real.log (r : ℝ) + Real.log ((r - 1).factorial : ℝ) := by
    rw [hfac, Real.log_mul hr_ne hf_ne]
  have hrg : (r : ℝ) * g r = Real.log (r.factorial : ℝ) := mul_g_eq_log_factorial r
  have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  rw [hsub]
  linarith

private lemma exp_g_eq_rowFactor (r : ℕ) :
    Real.exp (g r) = OMA.S_mo_420301.rowFactor r := by
  unfold OMA.S_mo_420301.rowFactor g
  by_cases hr : r = 0
  · subst hr
    simp
  · simp only [hr, ↓reduceIte]
    have hpos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [Real.rpow_def_of_pos hpos, div_eq_mul_inv]

private lemma rowFactor_nonneg (r : ℕ) :
    0 ≤ OMA.S_mo_420301.rowFactor r := by
  rw [← exp_g_eq_rowFactor]
  exact (Real.exp_pos _).le

private lemma jensen_log_bound {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hm : 0 < ∑ j ∈ s, p j) (hr : 0 < s.card) :
    ((∑ j ∈ s, p j : ℕ) : ℝ) * Real.log ((∑ j ∈ s, p j : ℕ) : ℝ) -
      ((∑ j ∈ s, p j : ℕ) : ℝ) * Real.log (s.card : ℝ) ≤
      ∑ j ∈ s, (p j : ℝ) * Real.log (p j : ℝ) := by
  set m : ℕ := ∑ j ∈ s, p j
  set r : ℕ := s.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hterm : ∀ j ∈ s,
      (p j : ℝ) * (Real.log (m : ℝ) - Real.log (r : ℝ)) - (p j : ℝ) * Real.log (p j : ℝ) ≤
        (m : ℝ) / (r : ℝ) - (p j : ℝ) := by
    intro j _
    by_cases hp : p j = 0
    · simp only [hp, Nat.cast_zero, zero_mul, sub_zero]
      exact div_nonneg hm_pos.le hr_pos.le
    · have hp_pos : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      have hu_pos : (0 : ℝ) < ((m : ℝ) / (r : ℝ)) / (p j : ℝ) :=
        div_pos (div_pos hm_pos hr_pos) hp_pos
      have hlog_le : Real.log (((m : ℝ) / (r : ℝ)) / (p j : ℝ)) ≤
          ((m : ℝ) / (r : ℝ)) / (p j : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hu_pos
      have hlog_eq : Real.log (((m : ℝ) / (r : ℝ)) / (p j : ℝ)) =
          Real.log (m : ℝ) - Real.log (r : ℝ) - Real.log (p j : ℝ) := by
        rw [Real.log_div (div_pos hm_pos hr_pos).ne' hp_pos.ne',
            Real.log_div hm_pos.ne' hr_pos.ne']
      rw [hlog_eq] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hp_pos.le
      have hsimp : (p j : ℝ) * (((m : ℝ) / (r : ℝ)) / (p j : ℝ) - 1) =
          (m : ℝ) / (r : ℝ) - (p j : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one]
      rw [hsimp] at hmul
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hsum_p : (∑ j ∈ s, (p j : ℝ)) = (m : ℝ) := by
    exact_mod_cast rfl
  have hlhs :
      ∑ j ∈ s, ((p j : ℝ) * (Real.log (m : ℝ) - Real.log (r : ℝ)) -
        (p j : ℝ) * Real.log (p j : ℝ)) =
      (m : ℝ) * (Real.log (m : ℝ) - Real.log (r : ℝ)) -
        ∑ j ∈ s, (p j : ℝ) * Real.log (p j : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p]
  have hrhs :
      ∑ j ∈ s, ((m : ℝ) / (r : ℝ) - (p j : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_p]
    rw [mul_div_cancel₀ _ hr_pos.ne', sub_self]
  rw [hlhs, hrhs] at hsum
  linarith

private noncomputable def validPerms {α β : Type} [Fintype α] [Fintype β]
    (A : α → β → Prop) : Finset (α ≃ β) :=
  Finset.univ.filter (fun σ => ∀ a, A a (σ a))

private lemma mem_validPerms {α β : Type} [Fintype α] [Fintype β]
    {A : α → β → Prop} {σ : α ≃ β} :
    σ ∈ validPerms A ↔ ∀ a, A a (σ a) := by
  simp [validPerms]

private noncomputable def rowSum {α β : Type} [Fintype β]
    (A : α → β → Prop) (a : α) : ℕ :=
  (Finset.univ.filter (fun b => A a b)).card

private lemma card_validPerms_filter_eq {α β : Type} [Fintype α] [Fintype β]
    (A : α → β → Prop) (i : α) (j : β) (hij : A i j) :
    ((validPerms A).filter (fun σ => σ i = j)).card =
      (validPerms (fun (a : {a : α // a ≠ i}) (b : {b : β // b ≠ j}) => A a.1 b.1)).card := by
  let A' : {a : α // a ≠ i} → {b : β // b ≠ j} → Prop := fun a b => A a.1 b.1
  refine Finset.card_bij
    (fun σ (hσ : σ ∈ (validPerms A).filter (fun σ => σ i = j)) =>
      { toFun := fun a => ⟨σ a.1, fun h => a.2 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.symm))⟩
        invFun := fun b => ⟨σ.symm b.1, fun h => b.2 (by
          have h1 : σ i = j := (Finset.mem_filter.mp hσ).2
          exact (σ.apply_symm_apply b.1).symm.trans ((congrArg σ h).trans h1))⟩
        left_inv := fun a => Subtype.ext (σ.symm_apply_apply a.1)
        right_inv := fun b => Subtype.ext (σ.apply_symm_apply b.1) })
    ?_ ?_ ?_
  · intro σ hσ
    have hσP : ∀ a, A a (σ a) := mem_validPerms.mp (Finset.mem_filter.mp hσ).1
    exact mem_validPerms.mpr fun a => hσP a.1
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 : σ₁ i = j := (Finset.mem_filter.mp hσ₁).2
    have h2 : σ₂ i = j := (Finset.mem_filter.mp hσ₂).2
    ext x
    by_cases hx : x = i
    · subst hx; exact h1.trans h2.symm
    · have := congrArg (fun (e : {a : α // a ≠ i} ≃ {b : β // b ≠ j}) => (e ⟨x, hx⟩).1) heq
      exact this
  · intro τ hτ
    have hτP : ∀ a : {a : α // a ≠ i}, A a.1 (τ a).1 := mem_validPerms.mp hτ
    let σ : α ≃ β :=
      { toFun := fun x => if hx : x = i then j else (τ ⟨x, hx⟩).1
        invFun := fun y => if hy : y = j then i else (τ.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x = i
          · simp [hx]
          · have hne : (τ ⟨x, hx⟩).1 ≠ j := (τ ⟨x, hx⟩).2
            simp [hx, hne]
        right_inv := fun y => by
          by_cases hy : y = j
          · simp [hy]
          · have hne : (τ.symm ⟨y, hy⟩).1 ≠ i := (τ.symm ⟨y, hy⟩).2
            simp [hy, hne] }
    have hσ_mem : σ ∈ (validPerms A).filter (fun σ => σ i = j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩, ?_⟩
      · by_cases hx : x = i
        · subst hx; simp [σ, hij]
        · simp only [σ, Equiv.coe_fn_mk, dif_neg hx]
          exact hτP ⟨x, hx⟩
      · simp [σ]
    refine ⟨σ, hσ_mem, ?_⟩
    ext a
    simp [σ, a.2]

private lemma rowSum_minor {α β : Type} [Fintype β]
    (A : α → β → Prop) (i : α) (j : β) (a : {a : α // a ≠ i}) :
    rowSum (fun (x : {x : α // x ≠ i}) (y : {y : β // y ≠ j}) => A x.1 y.1) a =
      if A a.1 j then rowSum A a.1 - 1 else rowSum A a.1 := by
  unfold rowSum
  have hbij : (Finset.univ.filter (fun y : {y : β // y ≠ j} => A a.1 y.1)).card =
      ((Finset.univ.filter (fun y : β => A a.1 y)).erase j).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hne, hmem⟩
      exact ⟨⟨y, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
  rw [hbij]
  by_cases haj : A a.1 j
  · simp only [haj, ↓reduceIte]
    exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
  · simp only [haj, ↓reduceIte]
    have hnot : j ∉ Finset.univ.filter (fun y : β => A a.1 y) := by
      simp [haj]
    rw [Finset.erase_eq_of_notMem hnot]

private lemma sum_erase_comm {α : Type} [Fintype α] (f : α → α → ℝ) :
    ∑ i : α, ∑ k ∈ Finset.univ.erase i, f i k =
      ∑ k : α, ∑ i ∈ Finset.univ.erase k, f i k := by
  have h1 : ∀ i : α, ∑ k ∈ Finset.univ.erase i, f i k =
      ∑ k : α, if k = i then 0 else f i k := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext k; simp
  have h2 : ∀ k : α, ∑ i ∈ Finset.univ.erase k, f i k =
      ∑ i : α, if k = i then 0 else f i k := by
    intro k
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext i; simp [eq_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma bregman_log : ∀ (n : ℕ) (α β : Type) [Fintype α] [Fintype β],
    Fintype.card α = n → Fintype.card β = n →
    ∀ (A : α → β → Prop),
      0 < (validPerms A).card →
      Real.log ((validPerms A).card : ℝ) ≤ ∑ a : α, g (rowSum A a) := by
  intro n
  induction n with
  | zero =>
    intro α β _ _ hα hβ A hm
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hβ
    have hle : (validPerms A).card ≤ 1 := by
      calc (validPerms A).card ≤ Fintype.card (α ≃ β) := Finset.card_le_univ _
        _ = 1 := by rw [Fintype.card_equiv (Equiv.equivOfIsEmpty α β), hα, Nat.factorial_zero]
    have heq : (validPerms A).card = 1 := by omega
    rw [heq]
    simp
  | succ n ih =>
    intro α β _ _ hα hβ A hm
    set P := validPerms A
    set m := P.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    -- For every valid σ, sum of log minor sizes over i is bounded by the row-sum formula
    have hsigma_bound : ∀ σ ∈ P,
        ∑ i : α, Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * (∑ k : α, g (rowSum A k)) -
            ∑ k : α, Real.log (rowSum A k : ℝ) := by
      intro σ hσ
      have hσA : ∀ a, A a (σ a) := (Finset.mem_filter.mp hσ).2
      have hi_bound : ∀ i : α,
          Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ) ≤
            ∑ k ∈ Finset.univ.erase i,
              g (if A k (σ i) then rowSum A k - 1 else rowSum A k) := by
        intro i
        let α' := {a : α // a ≠ i}
        let β' := {b : β // b ≠ σ i}
        let A' : α' → β' → Prop := fun a b => A a.1 b.1
        have hcard_α' : Fintype.card α' = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα]; omega
        have hcard_β' : Fintype.card β' = n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hβ]; omega
        have hcard_eq : (P.filter (fun τ => τ i = σ i)).card = (validPerms A').card :=
          card_validPerms_filter_eq A i (σ i) (hσA i)
        have hpos_minor : 0 < (validPerms A').card := by
          rw [← hcard_eq]
          exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
        rw [hcard_eq]
        have hih := ih α' β' hcard_α' hcard_β' A' hpos_minor
        have hsum_eq : ∑ a : α', g (rowSum A' a) =
            ∑ k ∈ Finset.univ.erase i, g (if A k (σ i) then rowSum A k - 1 else rowSum A k) := by
          refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro k hk; exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩
          · intro a _; exact congrArg g (rowSum_minor A i (σ i) a)
        rw [← hsum_eq]
        exact hih
      calc ∑ i : α, Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ)
          ≤ ∑ i : α, ∑ k ∈ Finset.univ.erase i,
              g (if A k (σ i) then rowSum A k - 1 else rowSum A k) :=
            Finset.sum_le_sum fun i _ => hi_bound i
        _ = ∑ k : α, ∑ i ∈ Finset.univ.erase k,
              g (if A k (σ i) then rowSum A k - 1 else rowSum A k) :=
            sum_erase_comm _
        _ = ∑ k : α, (((n + 1 : ℕ) : ℝ) * g (rowSum A k) - Real.log (rowSum A k : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hrk_pos : 1 ≤ rowSum A k := by
              unfold rowSum
              exact Finset.card_pos.mpr ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσA k⟩⟩
            have hrk_le : rowSum A k ≤ n + 1 := by
              unfold rowSum
              calc (Finset.univ.filter (fun b : β => A k b)).card ≤ Fintype.card β :=
                    Finset.card_le_univ _
                _ = n + 1 := hβ
            have hsplit : ∑ i ∈ Finset.univ.erase k,
                g (if A k (σ i) then rowSum A k - 1 else rowSum A k) =
              ∑ i ∈ (Finset.univ.erase k).filter (fun i => A k (σ i)), g (rowSum A k - 1) +
              ∑ i ∈ (Finset.univ.erase k).filter (fun i => ¬ A k (σ i)), g (rowSum A k) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k) (fun i => A k (σ i))]
              congr 1
              · refine Finset.sum_congr rfl fun i hi => ?_
                simp [(Finset.mem_filter.mp hi).2]
              · refine Finset.sum_congr rfl fun i hi => ?_
                simp [(Finset.mem_filter.mp hi).2]
            rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have hcard_yes : ((Finset.univ.erase k).filter (fun i => A k (σ i))).card =
                rowSum A k - 1 := by
              have hbij : ((Finset.univ.erase k).filter (fun i => A k (σ i))).card =
                  ((Finset.univ.filter (fun b : β => A k b)).erase (σ k)).card := by
                refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
                · intro i hi
                  rcases Finset.mem_filter.mp hi with ⟨hie, hAi⟩
                  have hne : σ i ≠ σ k := fun h => (Finset.mem_erase.mp hie).1 (σ.injective h)
                  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi⟩⟩
                · intro i₁ _ i₂ _ h; exact σ.injective h
                · intro b hb
                  rcases Finset.mem_erase.mp hb with ⟨hbne, hbf⟩
                  have hne : σ.symm b ≠ k := fun h => hbne (by rw [← h, σ.apply_symm_apply])
                  refine ⟨σ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩, σ.apply_symm_apply b⟩
                  rw [σ.apply_symm_apply]
                  exact (Finset.mem_filter.mp hbf).2
              rw [hbij]
              exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσA k⟩)
            have hcard_no : ((Finset.univ.erase k).filter (fun i => ¬ A k (σ i))).card =
                (n + 1) - rowSum A k := by
              have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase k) (p := fun i => A k (σ i))
              have herase : (Finset.univ.erase k).card = n := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, hα]; omega
              omega
            rw [hcard_yes, hcard_no]
            exact g_recurrence hrk_pos hrk_le
        _ = ((n + 1 : ℕ) : ℝ) * (∑ k : α, g (rowSum A k)) -
              ∑ k : α, Real.log (rowSum A k : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Lower bound for each row i via Jensen's inequality
    have hrow_lower : ∀ i : α,
        (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) * Real.log (rowSum A i : ℝ) ≤
          ∑ σ ∈ P, Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ) := by
      intro i
      let J := Finset.univ.filter (fun b : β => A i b)
      let p : β → ℕ := fun b => (P.filter (fun τ => τ i = b)).card
      have hmaps : ∀ σ ∈ P, σ i ∈ J := fun σ hσ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 i⟩
      have hsum_p : ∑ b ∈ J, p b = m := by
        have h := Finset.sum_card_fiberwise_eq_card_filter (s := P) (t := J) (g := fun σ => σ i)
        have hfilt : P.filter (fun σ => σ i ∈ J) = P :=
          Finset.filter_true_of_mem hmaps
        rw [hfilt] at h
        exact h
      have hJ_pos : 0 < J.card := by
        rcases Finset.card_pos.mp hm with ⟨σ₀, hσ₀⟩
        exact Finset.card_pos.mpr ⟨σ₀ i, hmaps σ₀ hσ₀⟩
      have hjensen := jensen_log_bound J p (by rw [hsum_p]; exact hm) hJ_pos
      rw [hsum_p] at hjensen
      have hfiber_log : ∑ σ ∈ P, Real.log ((p (σ i) : ℕ) : ℝ) =
          ∑ b ∈ J, (p b : ℝ) * Real.log (p b : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun σ => Real.log ((p (σ i) : ℕ) : ℝ))]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ σ ∈ P.filter (fun σ => σ i = b), Real.log ((p (σ i) : ℕ) : ℝ)
            = ∑ _σ ∈ P.filter (fun σ => σ i = b), Real.log ((p b : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [(Finset.mem_filter.mp hσ).2]
          _ = (p b : ℝ) * Real.log (p b : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hJ_card : J.card = rowSum A i := rfl
      rw [hJ_card] at hjensen
      rw [← hfiber_log] at hjensen
      exact hjensen
    -- Combine row lower bounds and sigma upper bounds
    have hlow_sum :
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.log (m : ℝ)) -
          (m : ℝ) * ∑ i : α, Real.log (rowSum A i : ℝ) ≤
        ∑ i : α, ∑ σ ∈ P, Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun i _ => hrow_lower i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hα, nsmul_eq_mul,
          ← Finset.mul_sum] at h
      exact h
    have hup_sum :
        ∑ σ ∈ P, ∑ i : α, Real.log ((P.filter (fun τ => τ i = σ i)).card : ℝ) ≤
        (m : ℝ) * (((n + 1 : ℕ) : ℝ) * (∑ k : α, g (rowSum A k)) -
          ∑ k : α, Real.log (rowSum A k : ℝ)) := by
      have h := Finset.sum_le_sum hsigma_bound
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    rw [Finset.sum_comm] at hlow_sum
    have hcomb : ((n + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.log (m : ℝ)) ≤
        (m : ℝ) * (((n + 1 : ℕ) : ℝ) * (∑ k : α, g (rowSum A k))) := by
      linarith
    have hprod_pos : (0 : ℝ) < (m : ℝ) * ((n + 1 : ℕ) : ℝ) := mul_pos hm_pos hn1_pos
    nlinarith

private lemma bregman_perm {α : Type} [Fintype α] (A : α → α → Prop) :
    ((validPerms A).card : ℝ) ≤ ∏ a : α, OMA.S_mo_420301.rowFactor (rowSum A a) := by
  by_cases hm : (validPerms A).card = 0
  · rw [hm, Nat.cast_zero]
    exact Finset.prod_nonneg fun a _ => rowFactor_nonneg _
  · have hm_pos : 0 < (validPerms A).card := Nat.pos_of_ne_zero hm
    have hlog := bregman_log (Fintype.card α) α α rfl rfl A hm_pos
    calc ((validPerms A).card : ℝ)
        = Real.exp (Real.log ((validPerms A).card : ℝ)) :=
          (Real.exp_log (Nat.cast_pos.mpr hm_pos)).symm
      _ ≤ Real.exp (∑ a : α, g (rowSum A a)) := Real.exp_le_exp.mpr hlog
      _ = ∏ a : α, Real.exp (g (rowSum A a)) := Real.exp_sum _ _
      _ = ∏ a : α, OMA.S_mo_420301.rowFactor (rowSum A a) := by
          refine Finset.prod_congr rfl fun a _ => exp_g_eq_rowFactor _

private lemma card_powersetCard_superset {n L k : ℕ} (U : Finset (Fin n))
    (hU : U.card = k) (hL1 : n - k ≤ L) (_hL2 : L ≤ n) :
    (((Finset.univ : Finset (Fin n)).powersetCard L).filter (fun S => Uᶜ ⊆ S)).card =
      k.choose (L - (n - k)) := by
  have hUc : Uᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hU]
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard L).filter (fun S => Uᶜ ⊆ S)).card =
      (U.powersetCard (L - (n - k))).card := by
    refine Finset.card_bij (fun S _ => S \ Uᶜ) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hsub⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨_, hScard⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨_, hxnc⟩
        simpa using hxnc
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hScard, hUc]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hsub1 : Uᶜ ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      have hsub2 : Uᶜ ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      calc S₁ = (S₁ \ Uᶜ) ∪ Uᶜ := (Finset.sdiff_union_of_subset hsub1).symm
        _ = (S₂ \ Uᶜ) ∪ Uᶜ := by rw [heq]
        _ = S₂ := Finset.sdiff_union_of_subset hsub2
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTcard⟩
      have hdisj : Disjoint T Uᶜ := Disjoint.mono_left hTU disjoint_compl_right
      refine ⟨T ∪ Uᶜ, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hTcard, hUc]
        omega
      · exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, hU]

private lemma rowSum_loopMask {n d : ℕ} (G : SimpleGraph (Fin n))
    (hreg : OMA.S_mo_420301.regular G d) (S : Finset (Fin n)) (v : Fin n) :
    rowSum (fun x y => G.Adj x y ∨ (x = y ∧ x ∈ S)) v =
      if v ∈ S then d + 1 else d := by
  unfold rowSum
  dsimp only
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    trans (insert v (Finset.univ.filter (G.Adj v))).card
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hv, and_true]
      tauto
    · rw [Finset.card_insert_of_notMem]
      · exact congrArg (· + 1) (hreg v)
      · simp [G.irrefl]
  · rw [if_neg hv]
    trans (Finset.univ.filter (G.Adj v)).card
    · congr 1
      ext y
      simp [hv]
    · exact hreg v

end MO420301Proof

theorem OMA.solution : type_of% @OMA.S_mo_420301.main := by
  open scoped Classical in
  intro n d k L G hreg _hk3 _hkn hnkL hLn
  let masks : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard L
  let A : Finset (Fin n) → Fin n → Fin n → Prop :=
    fun S x y => G.Adj x y ∨ (x = y ∧ x ∈ S)
  -- Step 1: Double counting in Nat
  have hdouble_nat :
      (OMA.S_mo_420301.cycles G k).card * k.choose (L - (n - k)) ≤
        ∑ S ∈ masks, (MO420301Proof.validPerms (A S)).card := by
    have hlhs : (OMA.S_mo_420301.cycles G k).card * k.choose (L - (n - k)) =
        ∑ π ∈ OMA.S_mo_420301.cycles G k, (masks.filter (fun S => π.supportᶜ ⊆ S)).card := by
      calc (OMA.S_mo_420301.cycles G k).card * k.choose (L - (n - k))
          = ∑ _π ∈ OMA.S_mo_420301.cycles G k, k.choose (L - (n - k)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ π ∈ OMA.S_mo_420301.cycles G k, (masks.filter (fun S => π.supportᶜ ⊆ S)).card := by
            refine Finset.sum_congr rfl fun π hπ => ?_
            have hcard : π.support.card = k := (Finset.mem_filter.mp hπ).2.2.1
            exact (MO420301Proof.card_powersetCard_superset π.support hcard hnkL hLn).symm
    have hswap :
        ∑ π ∈ OMA.S_mo_420301.cycles G k, (masks.filter (fun S => π.supportᶜ ⊆ S)).card =
        ∑ S ∈ masks, ((OMA.S_mo_420301.cycles G k).filter (fun π => π.supportᶜ ⊆ S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hlhs, hswap]
    refine Finset.sum_le_sum fun S _ => ?_
    refine Finset.card_le_card ?_
    intro π hπ
    rcases Finset.mem_filter.mp hπ with ⟨hπc, hsub⟩
    have hπadj : ∀ v ∈ π.support, G.Adj v (π v) := (Finset.mem_filter.mp hπc).2.2.2
    refine MO420301Proof.mem_validPerms.mpr fun v => ?_
    by_cases hv : v ∈ π.support
    · exact Or.inl (hπadj v hv)
    · right
      refine ⟨(Equiv.Perm.notMem_support.mp hv).symm, hsub ?_⟩
      simpa using hv
  -- Step 2: Bound each permanent by Bregman's theorem
  have hperm_bound : ∀ S ∈ masks,
      ((MO420301Proof.validPerms (A S)).card : ℝ) ≤
        OMA.S_mo_420301.rowFactor d ^ (n - L) * OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
    intro S hS
    have hScard : S.card = L := (Finset.mem_powersetCard.mp hS).2
    have hSccard : Sᶜ.card = n - L := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    calc ((MO420301Proof.validPerms (A S)).card : ℝ)
        ≤ ∏ v : Fin n, OMA.S_mo_420301.rowFactor (MO420301Proof.rowSum (A S) v) :=
          MO420301Proof.bregman_perm (A S)
      _ = ∏ v : Fin n, OMA.S_mo_420301.rowFactor (if v ∈ S then d + 1 else d) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [MO420301Proof.rowSum_loopMask G hreg S v]
      _ = (∏ v ∈ Sᶜ, OMA.S_mo_420301.rowFactor d) *
            (∏ v ∈ S, OMA.S_mo_420301.rowFactor (d + 1)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (· ∈ S)]
          rw [mul_comm]
          congr 1
          · have h1 : Finset.univ.filter (fun v : Fin n => v ∉ S) = Sᶜ := by
              ext v; simp
            rw [h1]
            refine Finset.prod_congr rfl fun v hv => ?_
            have hvn : v ∉ S := by simpa using hv
            simp [hvn]
          · have h2 : Finset.univ.filter (fun v : Fin n => v ∈ S) = S := by
              ext v; simp
            rw [h2]
            refine Finset.prod_congr rfl fun v hv => by simp [hv]
      _ = OMA.S_mo_420301.rowFactor d ^ (n - L) * OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
          rw [Finset.prod_const, Finset.prod_const, hSccard, hScard]
  -- Step 3: Combine double counting and permanent sum bound
  have hdouble_real :
      ((OMA.S_mo_420301.cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ) ≤
        ∑ S ∈ masks, ((MO420301Proof.validPerms (A S)).card : ℝ) := by
    exact_mod_cast hdouble_nat
  calc ((OMA.S_mo_420301.cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ)
      ≤ ∑ S ∈ masks, ((MO420301Proof.validPerms (A S)).card : ℝ) := hdouble_real
    _ ≤ ∑ _S ∈ masks, (OMA.S_mo_420301.rowFactor d ^ (n - L) *
          OMA.S_mo_420301.rowFactor (d + 1) ^ L) :=
        Finset.sum_le_sum hperm_bound
    _ = (n.choose L : ℝ) * OMA.S_mo_420301.rowFactor d ^ (n - L) *
          OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
        ring
