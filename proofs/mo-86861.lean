import OMAStatements.S_mo_86861
import Mathlib
noncomputable section
open OMA.S_mo_86861 MvPolynomial
private theorem renameVal {A B : Type} (f : A → B) (p : RPoly A) (x : B → ℚ) : val (rename f p) x = val p (x ∘ f) := by
 change eval₂ _ _ _ = eval₂ _ _ _
 rw [eval₂_rename]
private theorem squares (a b : ℚ) : a^2+b^2=0 ↔ a=0 ∧ b=0 := by
 constructor
 · intro h
   have ha : a*a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
   have hb : b*b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
   exact ⟨(mul_eq_zero.mp ha).elim id id, (mul_eq_zero.mp hb).elim id id⟩
 · rintro ⟨rfl,rfl⟩; norm_num
private theorem encode {V : Type} (c : Cond V) : ∃ (W : Type) (_ : Fintype W) (p : RPoly (V ⊕ W)), ∀ x, holds c x ↔ ∃ w, val p (Sum.elim x w) = 0 := by
 classical
 induction c with
 | zero p =>
   refine ⟨Empty, inferInstance, rename Sum.inl p, ?_⟩
   intro x
   change val p x = 0 ↔ _
   simp only [renameVal, Sum.elim_comp_inl]
   exact ⟨fun h => ⟨Empty.elim,h⟩, fun ⟨_,h⟩ => h⟩
 | nonzero p =>
   refine ⟨Unit, inferInstance, rename Sum.inl p * X (Sum.inr ()) - 1, ?_⟩
   intro x
   change val p x ≠ 0 ↔ _
   have E (w : Unit → ℚ) : val (rename Sum.inl p * X (Sum.inr ()) - 1) (Sum.elim x w) = val p x * w () - 1 := by
     change eval₂ _ _ _ = _
     simp only [eval₂_sub,eval₂_mul,eval₂_one,eval₂_X,Sum.elim_inr,eval₂_rename,Sum.elim_comp_inl]
     rfl
   simp only [E]
   constructor
   · intro h
     exact ⟨fun _ => (val p x)⁻¹, sub_eq_zero.mpr (mul_inv_cancel₀ h)⟩
   · rintro ⟨w,h⟩ hz
     rw [hz] at h
     norm_num at h
 | conj a b ia ib | disj a b ia ib =>
   obtain ⟨A,iA,p,hp⟩ := ia
   obtain ⟨B,iB,q,hq⟩ := ib
   let f : V ⊕ A → V ⊕ (A ⊕ B) := Sum.map id Sum.inl
   let g : V ⊕ B → V ⊕ (A ⊕ B) := Sum.map id Sum.inr
   have L (x : V → ℚ) (w : A ⊕ B → ℚ) : val (rename f p) (Sum.elim x w) = val p (Sum.elim x (w ∘ Sum.inl)) := by rw [renameVal]; congr 1; funext i; cases i <;> rfl
   have R (x : V → ℚ) (w : A ⊕ B → ℚ) : val (rename g q) (Sum.elim x w) = val q (Sum.elim x (w ∘ Sum.inr)) := by rw [renameVal]; congr 1; funext i; cases i <;> rfl
   first
   | refine ⟨A ⊕ B, inferInstance, (rename f p)^2 + (rename g q)^2, ?_⟩
     intro x
     change (holds a x ∧ holds b x) ↔ _
     rw [hp,hq]
     have E (w : A ⊕ B → ℚ) : val ((rename f p)^2 + (rename g q)^2) (Sum.elim x w) = val p (Sum.elim x (w ∘ Sum.inl))^2 + val q (Sum.elim x (w ∘ Sum.inr))^2 := by rw [← L, ← R]; simp [val]
     simp only [E, squares]
     constructor
     · rintro ⟨⟨u,hu⟩,v,hv⟩; exact ⟨Sum.elim u v,hu,hv⟩
     · rintro ⟨w,hu,hv⟩; exact ⟨⟨_,hu⟩,_,hv⟩
   | refine ⟨A ⊕ B, inferInstance, rename f p * rename g q, ?_⟩
     intro x
     change (holds a x ∨ holds b x) ↔ _
     rw [hp,hq]
     have E (w : A ⊕ B → ℚ) : val (rename f p * rename g q) (Sum.elim x w) = val p (Sum.elim x (w ∘ Sum.inl)) * val q (Sum.elim x (w ∘ Sum.inr)) := by rw [← L, ← R]; simp [val]
     simp only [E,mul_eq_zero]
     constructor
     · rintro (⟨u,h⟩|⟨v,h⟩)
       · exact ⟨Sum.elim u 0, Or.inl h⟩
       · exact ⟨Sum.elim 0 v, Or.inr h⟩
     · rintro ⟨w,h|h⟩
       · exact Or.inl ⟨_,h⟩
       · exact Or.inr ⟨_,h⟩
theorem OMA.solution : type_of% @OMA.S_mo_86861.main := by
 classical
 constructor
 · intro n c H
   obtain ⟨W,i,p,h⟩ := encode c
   exact ⟨W,i,p, fun t => by simp only [H,not_not,h]⟩
 · intro n m c H
   obtain ⟨W,i,p,h⟩ := encode c
   exact ⟨W,i,p, fun t => by simp only [H,h]⟩
