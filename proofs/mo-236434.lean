import OMAStatements.S_mo_236434
import Mathlib

namespace P236434
open OMA.S_mo_236434

lemma countAt_eq_card {P n : ℕ} (x : Fin n → Fin P) (p : Fin P) :
    countAt x p = Fintype.card {i // x i = p} := by
  rw [Fintype.card_subtype]; rfl

lemma countAt_comp {P n : ℕ} (x : Fin n → Fin P) (σ : Equiv.Perm (Fin n)) (p : Fin P) :
    countAt (x ∘ σ) p = countAt x p := by
  rw [countAt_eq_card, countAt_eq_card]
  exact Fintype.card_congr (σ.subtypeEquiv (fun i => by simp))

lemma trans_exists {P n : ℕ} (y y0 : Fin n → Fin P) (h : ∀ p, countAt y p = countAt y0 p) :
    ∃ σ : Equiv.Perm (Fin n), y0 ∘ σ = y := by
  have e : ∀ p, {i // y i = p} ≃ {i // y0 i = p} := fun p =>
    Fintype.equivOfCardEq (by rw [← countAt_eq_card, ← countAt_eq_card, h p])
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv y0)), ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact (e (y i) _).2

lemma word_count {m P : ℕ} (y0 : Fin m → Fin P) :
    m.factorial = (Finset.univ.filter (fun y : Fin m → Fin P =>
      ∀ p, countAt y p = countAt y0 p)).card * ∏ p, (countAt y0 p).factorial := by
  classical
  have h1 : m.factorial = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin m) => y0 ∘ ⇑σ)
    (t := Finset.univ.filter (fun y : Fin m → Fin P => ∀ p, countAt y p = countAt y0 p))]
  · rw [Finset.sum_const_nat]
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    obtain ⟨τ, hτ⟩ := trans_exists y y0 hy'
    have hstab := DomMulAct.stabilizer_card y0
    simp only [← countAt_eq_card] at hstab
    rw [← hstab, ← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun σ => ⟨σ.1 * τ⁻¹, ?_⟩
        invFun := fun g => ⟨g.1 * τ, ?_⟩
        left_inv := fun σ => by ext; simp
        right_inv := fun g => by ext; simp }
    · have := (Finset.mem_filter.1 σ.2).2
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, this, ← hτ, Function.comp_assoc]
      simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, g.2, hτ]
  · intro σ _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro p
    exact countAt_comp y0 σ p

lemma exists_word {m P : ℕ} (h : Fin P → ℕ) (hs : ∑ p, h p = m) :
    ∃ y0 : Fin m → Fin P, ∀ p, countAt y0 p = h p := by
  classical
  have hc : Fintype.card (Σ p, Fin (h p)) = m := by
    rw [Fintype.card_sigma]; simpa using hs
  let e : Fin m ≃ Σ p, Fin (h p) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).1, fun p => ?_⟩
  unfold countAt
  rw [Finset.card_filter]
  rw [Equiv.sum_comp e (fun s => if s.1 = p then 1 else 0)]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma countAt_append {P m k : ℕ} (y : Fin m → Fin P) (last : Fin k → Fin P) (p : Fin P) :
    countAt (Fin.append y last) p = countAt y p + countAt last p := by
  unfold countAt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma countAt_le {P m : ℕ} (y : Fin m → Fin P) (p : Fin P) : countAt y p ≤ m := by
  unfold countAt
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => y i = p)

end P236434

open OMA.S_mo_236434 P236434 in
theorem OMA.solution : type_of% @OMA.S_mo_236434.main := by
  classical
  intro P m k hP last top
  congr 1
  norm_cast
  let S := Finset.univ.filter (fun y : Fin m → Fin P =>
    HasTop (m := m) (fun p => countAt y p + countAt last p) top)
  have hA : jointCount (m := m) last top = S.card := by
    unfold jointCount
    apply Finset.card_nbij' (fun x i => x (Fin.castAdd k i)) (fun y => Fin.append y last)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hx ⊢
      have e : Fin.append (fun i => x (Fin.castAdd k i)) last = x := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp
        · simp [hx.1 j]
      have := hx.2
      rw [← e, funext (countAt_append _ last)] at this
      exact this
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hy ⊢
      refine ⟨fun j => Fin.append_right _ _ _, ?_⟩
      rw [funext (countAt_append _ last)]
      exact hy
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simp [hx.1 j]
    · intro y _
      funext i
      simp
  rw [hA]
  let f : (Fin m → Fin P) → (Fin P → Fin (m + 1)) := fun y p => ⟨countAt y p, Nat.lt_succ_of_le (countAt_le y p)⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := possibleHistograms m last top)]
  · apply Finset.sum_congr rfl
    intro h hh
    unfold possibleHistograms at hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    obtain ⟨y0, hy0⟩ := exists_word (fun p => (h p).val) hh.1
    have hw := word_count y0
    simp only [hy0] at hw
    rw [hw, Nat.mul_div_cancel _ (Finset.prod_pos (fun p _ => Nat.factorial_pos _))]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, f]
    constructor
    · rintro ⟨_, rfl⟩ p
      rfl
    · intro hy
      have hf : f y = h := funext fun p => Fin.ext (hy p)
      refine ⟨?_, hf⟩
      have := hh.2
      simpa only [hy] using this
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hy
    unfold possibleHistograms
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f]
    refine ⟨?_, hy⟩
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := y)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
