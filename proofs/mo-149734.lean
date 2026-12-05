import OMAStatements.S_mo_149734
import Mathlib
open OMA.S_mo_149734
open LaurentPolynomial
noncomputable section
private def Z : L := T 1
private def W : L := T (-1)
private lemma sh (n : ℤ) (a : L) (k : ℤ) : (T n * a).coeff k = a.coeff (k-n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, sub_eq_add_neg, add_comm]
private lemma zw (a : L) : Z * (W * a) = a := by
 apply AddMonoidAlgebra.ext
 ext k
 simp [Z,W]
private def inc : Sec 1 →ₗ[L] Sec 2 where
 toFun a := ![-(Z*a 0), a 0]
 map_add' a b := by funext j; fin_cases j <;> simp [mul_add, add_comm]
 map_smul' c a := by funext j; fin_cases j <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
private def proj : Sec 2 →ₗ[L] Sec 1 where
 toFun b := fun _ => b 0 + Z*b 1
 map_add' a b := by funext j; simp [mul_add]; abel
 map_smul' c a := by funext j; simp [Pi.smul_apply,smul_eq_mul]; ring
private lemma ses : SES (fun _ => -2) (fun _ => -1) (fun _ => 0) inc proj := by
 intro t v
 refine ⟨?_,?_,?_,?_,?_⟩
 · intro a h j k hk
   fin_cases j
   · change (-(Z*a 0)).coeff k = 0
     rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Z, sh, neg_eq_zero]
     apply h
     cases v <;> simp_all <;> omega
   · change (a 0).coeff k = 0
     apply h
     cases v <;> simp_all <;> omega
 · intro b h j k hk
   change (b 0 + Z*b 1).coeff k = 0
   rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Z, sh]
   cases v <;> simp at hk <;> rw [h 0 k (by simp; omega), h 1 (k-1) (by simp; omega),add_zero]
 · intro a b h; funext j; fin_cases j; exact congrFun h 1
 · intro b h; constructor
   · intro hb
     have eq : b 0 = -(Z*b 1) := eq_neg_of_add_eq_zero_left (congrFun hb 0)
     refine ⟨fun _ => b 1, ?_, ?_⟩
     · intro j k hk; cases v
       · exact h 1 k hk
       · have hz := h 0 (k+1) (by simp at hk ⊢; omega)
         rw [eq, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero, Z, sh] at hz
         rw [show k+1-1 = k by omega] at hz
         exact hz
     · funext j; fin_cases j; exact eq.symm; rfl
   · rintro ⟨a,_,rfl⟩; funext j; change -(Z*a 0) + Z*a 0 = 0; exact neg_add_cancel _
 · intro c h; cases v
   · refine ⟨![c 0,0], ?_, ?_⟩
     · intro j k hk; fin_cases j; exact h 0 k hk; rfl
     · funext j; fin_cases j; simp [proj]
   · refine ⟨![0,W*c 0], ?_, ?_⟩
     · intro j k hk; fin_cases j; rfl; change (T (-1)*c 0).coeff k = 0; rw [sh]; apply h; simp at hk ⊢; omega
     · funext j; fin_cases j; simp [proj,zw]
private lemma good {r} (d : ℤ) : reg (r:=r) (fun _ => d) (-d) := by
 intro a
 refine ⟨fun j => ⟨(a j).coeff.filter (0 ≤ ·)⟩, fun j => ⟨(a j).coeff.filter (fun k => ¬0 ≤ k)⟩, ?_, ?_, ?_⟩
 · intro j k hk
   change ((a j).coeff.filter (0 ≤ ·)) k = 0
   rw [Finsupp.filter_apply, if_neg]
   simpa using hk
 · intro j k hk
   change ((a j).coeff.filter (fun k => ¬0 ≤ k)) k = 0
   rw [Finsupp.filter_apply, if_neg]
   simp at hk ⊢
   omega
 · funext j
   apply AddMonoidAlgebra.ext
   rw [Pi.add_apply, AddMonoidAlgebra.coeff_add]
   exact (Finsupp.filter_add_filter_not ..).symm
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
 intro H
 have h := H _ _ _ inc proj 1 ses (by simpa using good (r:=1) 0) (by simpa using good (r:=2) (-1))
 obtain ⟨b,c,hb,hc,eq⟩ := h (fun _ => T (-1))
 have E := congrArg (fun a : Sec 1 => (a 0).coeff (-1)) eq
 change (T (-1):L).coeff (-1) = (b 0 + c 0).coeff (-1) at E
 rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb 0 (-1) (by decide),hc 0 (-1) (by decide)] at E
 change (Finsupp.single (-1 : ℤ) (1 : ℚ)) (-1) = 0+0 at E
 rw [Finsupp.single_eq_same, add_zero] at E
 exact one_ne_zero E
