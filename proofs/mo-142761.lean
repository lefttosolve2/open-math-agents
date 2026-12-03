import OMAStatements.S_mo_142761
import Mathlib

namespace OMA.S_mo_142761.Proof

open FirstOrder FirstOrder.Language OMA.S_mo_142761

private def paZeroTerm {α : Type*} : L_PA.Term α :=
  Constants.term PAFunc.zero

private def paSuccTerm {α : Type*} (t : L_PA.Term α) : L_PA.Term α :=
  Functions.apply₁ PAFunc.succ t

private def paAddTerm {α : Type*} (t₁ t₂ : L_PA.Term α) : L_PA.Term α :=
  Functions.apply₂ PAFunc.add t₁ t₂

@[simp]
private lemma realize_paZeroTerm {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M) :
    Term.realize v (paZeroTerm : L_PA.Term α) = paZero M := by
  change Structure.funMap (L := L_PA) PAFunc.zero _ = Structure.funMap (L := L_PA) PAFunc.zero ![]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp]
private lemma realize_paSuccTerm {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M)
    (t : L_PA.Term α) :
    Term.realize v (paSuccTerm t) = paSucc (Term.realize v t) := by
  change Structure.funMap (L := L_PA) PAFunc.succ _ =
    Structure.funMap (L := L_PA) PAFunc.succ ![Term.realize v t]
  congr 1
  funext i
  fin_cases i
  rfl

@[simp]
private lemma realize_paAddTerm {M : Type*} [L_PA.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L_PA.Term α) :
    Term.realize v (paAddTerm t₁ t₂) = paAdd (Term.realize v t₁) (Term.realize v t₂) := by
  change Structure.funMap (L := L_PA) PAFunc.add _ =
    Structure.funMap (L := L_PA) PAFunc.add ![Term.realize v t₁, Term.realize v t₂]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma pa_zero_add {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M, paAdd (paZero M) x = x := by
  let vInd : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) := (paAddTerm paZeroTerm vInd).bdEqual vInd
  have hreal : ∀ x : M,
      φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔ paAdd (paZero M) x = x := by
    intro x
    simp [φ, vInd, Formula.Realize, BoundedFormula.realize_bdEqual]
  intro x
  rw [← hreal x]
  refine hPA.ind_schema 0 φ Fin.elim0 ?_ ?_ x
  · rw [hreal]
    exact hPA.add_zero (paZero M)
  · intro y hy
    rw [hreal] at hy ⊢
    rw [hPA.add_succ, hy]

private lemma pa_succ_add {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ a x : M, paAdd (paSucc a) x = paSucc (paAdd a x) := by
  intro a
  let vA : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl 0))
  let vInd : L_PA.Term ((Fin 1 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let φ : L_PA.Formula (Fin 1 ⊕ Unit) :=
    (paAddTerm (paSuccTerm vA) vInd).bdEqual (paSuccTerm (paAddTerm vA vInd))
  have hreal : ∀ x : M,
      φ.Realize (Sum.elim ![a] (fun _ => x)) ↔ paAdd (paSucc a) x = paSucc (paAdd a x) := by
    intro x
    simp [φ, vA, vInd, Formula.Realize, BoundedFormula.realize_bdEqual]
  intro x
  rw [← hreal x]
  refine hPA.ind_schema 1 φ ![a] ?_ ?_ x
  · rw [hreal]
    rw [hPA.add_zero, hPA.add_zero]
  · intro y hy
    rw [hreal] at hy ⊢
    rw [hPA.add_succ, hPA.add_succ, hy]

private lemma pa_zero_or_succ {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M, x = paZero M ∨ ∃ k : M, x = paSucc k := by
  let vInd0 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  let vInd1 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let vB0 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    (vInd0.bdEqual paZeroTerm) ⊔ (vInd1.bdEqual (paSuccTerm vB0)).ex
  have hreal : ∀ x : M,
      φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔ x = paZero M ∨ ∃ k : M, x = paSucc k := by
    intro x
    simp [φ, vInd0, vInd1, vB0, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Fin.snoc]
  intro x
  rw [← hreal x]
  refine hPA.ind_schema 0 φ Fin.elim0 ?_ ?_ x
  · rw [hreal]
    exact Or.inl rfl
  · intro y _
    rw [hreal]
    exact Or.inr ⟨y, rfl⟩

private lemma pa_even_or_odd {M : Type*} [L_PA.Structure M] (hPA : IsPAModel M) :
    ∀ x : M,
      (∃ y : M, paAdd y y = x) ∨
      (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
  let vInd1 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr ()))
  let vB0 : L_PA.Term ((Fin 0 ⊕ Unit) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : L_PA.Formula (Fin 0 ⊕ Unit) :=
    ((paAddTerm vB0 vB0).bdEqual vInd1).ex ⊔
    ((paAddTerm (paAddTerm vB0 vB0) (paSuccTerm paZeroTerm)).bdEqual vInd1).ex
  have hreal : ∀ x : M,
      φ.Realize (Sum.elim Fin.elim0 (fun _ => x)) ↔
        (∃ y : M, paAdd y y = x) ∨
        (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x) := by
    intro x
    simp [φ, vInd1, vB0, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Fin.snoc]
  intro x
  rw [← hreal x]
  refine hPA.ind_schema 0 φ Fin.elim0 ?_ ?_ x
  · rw [hreal]
    exact Or.inl ⟨paZero M, hPA.add_zero (paZero M)⟩
  · intro y hy
    rw [hreal] at hy ⊢
    rcases hy with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inr ⟨k, ?_⟩
      rw [hPA.add_succ, hPA.add_zero, hk]
    · refine Or.inl ⟨paSucc k, ?_⟩
      rw [pa_succ_add hPA, hPA.add_succ]
      have h1 : paSucc (paAdd k k) = y := by
        rw [hPA.add_succ, hPA.add_zero] at hk
        exact hk
      rw [h1]

private lemma padicInt_two_no_torsion (x : @PadicInt 2 ⟨Nat.prime_two⟩) (hx : x + x = 0) :
    x = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2x : (2 : ℤ_[2]) * x = 0 := by rw [two_mul]; exact hx
  rcases mul_eq_zero.mp h2x with h2 | hx0
  · exfalso
    exact (by norm_num : (2 : ℤ_[2]) ≠ 0) h2
  · exact hx0

private lemma padicInt_two_not_half (x : @PadicInt 2 ⟨Nat.prime_two⟩) : x + x ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hx
  have h2x : (2 : ℤ_[2]) * x = 1 := by rw [two_mul]; exact hx
  have hu : IsUnit (2 : ℤ_[2]) := isUnit_iff_exists_inv.mpr ⟨x, h2x⟩
  have hnorm1 : ‖(2 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp hu
  have hnorm2 : ‖(2 : ℤ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := PadicInt.norm_p
  norm_num at hnorm2
  linarith

end OMA.S_mo_142761.Proof

theorem OMA.solution : type_of% @OMA.S_mo_142761.main := by
  open OMA.S_mo_142761 OMA.S_mo_142761.Proof in
  intro M _ hPA
  refine ⟨pa_even_or_odd hPA, ?_⟩
  rintro ⟨m, e, he0, hem, hadd⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0_mem : ∃ z : M, paAdd (paZero M) z = m := ⟨m, pa_zero_add hPA m⟩
  have hm_mem : ∃ z : M, paAdd m z = m := ⟨paZero M, hPA.add_zero m⟩
  have hm_ne_zero : m ≠ paZero M := by
    intro hm0
    have h01 : (0 : ℤ_[2]) ≠ 1 := zero_ne_one
    obtain ⟨⟨a, ha⟩, hfa⟩ : ∃ x : {x : M // ∃ z : M, paAdd x z = m}, e x = 1 :=
      ⟨e.symm 1, e.apply_symm_apply 1⟩
    rcases ha with ⟨z, hz⟩
    rw [hm0] at hz
    have ha0 : a = paZero M := by
      rcases pa_zero_or_succ hPA a with rfl | ⟨k, rfl⟩
      · rfl
      · exfalso
        rw [pa_succ_add hPA] at hz
        exact hPA.succ_ne_zero _ hz
    have heq : (⟨a, ⟨z, hm0 ▸ hz⟩⟩ : {x : M // ∃ z : M, paAdd x z = m}) = ⟨paZero M, h0_mem⟩ :=
      Subtype.ext ha0
    have h1 : e ⟨a, ⟨z, hm0 ▸ hz⟩⟩ = 0 := by rw [heq]; exact he0 h0_mem
    exact h01 (h1.symm.trans hfa)
  rcases pa_zero_or_succ hPA m with hm0 | ⟨k₀, hk₀⟩
  · exact hm_ne_zero hm0
  have h1_mem : ∃ z : M, paAdd (paSucc (paZero M)) z = m := by
    refine ⟨k₀, ?_⟩
    rw [pa_succ_add hPA, pa_zero_add hPA, hk₀]
  have he1 : e ⟨paSucc (paZero M), h1_mem⟩ = 1 := by
    have hsum : paAdd m (paSucc (paZero M)) = paAdd (paSucc m) (paZero M) := by
      rw [hPA.add_succ, hPA.add_zero, hPA.add_zero]
    have h := hadd ⟨m, hm_mem⟩ ⟨paSucc (paZero M), h1_mem⟩ ⟨paZero M, h0_mem⟩ (Or.inr hsum)
    rw [hem hm_mem, he0 h0_mem] at h
    have : (-1 : ℤ_[2]) + e ⟨paSucc (paZero M), h1_mem⟩ = 0 := h
    calc e ⟨paSucc (paZero M), h1_mem⟩
        = 1 + ((-1 : ℤ_[2]) + e ⟨paSucc (paZero M), h1_mem⟩) := by ring
      _ = 1 + 0 := by rw [this]
      _ = 1 := add_zero 1
  rcases pa_even_or_odd hPA (paSucc m) with ⟨y, hy⟩ | ⟨y, hy⟩
  · have hy_ne0 : y ≠ paZero M := by
      intro hy0
      rw [hy0, hPA.add_zero] at hy
      exact hPA.succ_ne_zero m hy.symm
    rcases pa_zero_or_succ hPA y with hy0 | ⟨k, rfl⟩
    · exact hy_ne0 hy0
    have hy_mem : ∃ z : M, paAdd (paSucc k) z = m := by
      refine ⟨k, ?_⟩
      rw [hPA.add_succ] at hy
      exact hPA.succ_inj _ _ hy
    have hsum : paAdd (paSucc k) (paSucc k) = paAdd (paSucc m) (paZero M) := by
      rw [hPA.add_zero]; exact hy
    have h2 : e ⟨paSucc k, hy_mem⟩ + e ⟨paSucc k, hy_mem⟩ = 0 := by
      have := hadd ⟨paSucc k, hy_mem⟩ ⟨paSucc k, hy_mem⟩ ⟨paZero M, h0_mem⟩ (Or.inr hsum)
      rwa [he0 h0_mem] at this
    have hez : e ⟨paSucc k, hy_mem⟩ = 0 := padicInt_two_no_torsion _ h2
    have hsub : (⟨paSucc k, hy_mem⟩ : {x : M // ∃ z : M, paAdd x z = m}) = ⟨paZero M, h0_mem⟩ :=
      e.injective (hez.trans (he0 h0_mem).symm)
    exact hPA.succ_ne_zero k (congr_arg Subtype.val hsub)
  · have hym : paAdd y y = m := by
      rw [hPA.add_succ, hPA.add_zero] at hy
      exact hPA.succ_inj _ _ hy
    have hy_ne0 : y ≠ paZero M := by
      intro hy0
      rw [hy0, hPA.add_zero] at hym
      exact hm_ne_zero hym.symm
    rcases pa_zero_or_succ hPA y with hy0 | ⟨k, rfl⟩
    · exact hy_ne0 hy0
    have hsy_mem : ∃ z : M, paAdd (paSucc (paSucc k)) z = m := by
      refine ⟨k, ?_⟩
      rw [pa_succ_add hPA, ← hPA.add_succ]
      exact hym
    have hsum : paAdd (paSucc (paSucc k)) (paSucc (paSucc k)) =
        paAdd (paSucc m) (paSucc (paZero M)) := by
      rw [pa_succ_add hPA, hPA.add_succ, hym, hPA.add_succ, hPA.add_zero]
    have h2 : e ⟨paSucc (paSucc k), hsy_mem⟩ + e ⟨paSucc (paSucc k), hsy_mem⟩ = 1 := by
      have := hadd ⟨paSucc (paSucc k), hsy_mem⟩ ⟨paSucc (paSucc k), hsy_mem⟩
        ⟨paSucc (paZero M), h1_mem⟩ (Or.inr hsum)
      rwa [he1] at this
    exact padicInt_two_not_half _ h2
