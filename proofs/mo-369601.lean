import OMAStatements.S_mo_369601
import Mathlib

namespace OMA.S_mo_369601
abbrev P := Equiv.Perm (Fin 4)
def a : Fin 4 → Fin 4 := ![0,0,1,1]
def b : Fin 4 → Fin 4 := ![0,1,1,2]
def s : P := Equiv.swap 0 1
def t : P := Equiv.swap 2 3
def u : P := Equiv.swap 1 2
def w : P := Equiv.swap 0 2 * Equiv.swap 1 3
lemma transverse : ∀ i j, a i = a j → b i = b j → i = j := by decide
lemma expand : young a b = (MonoidAlgebra.single 1 (1:ℚ) + MonoidAlgebra.single s 1 + MonoidAlgebra.single t 1 + MonoidAlgebra.single (s*t) 1) * (MonoidAlgebra.single 1 1 + MonoidAlgebra.single u (-1)) := by
 have ha : Finset.univ.filter (fun g : P => ∀ i, a (g i) = a i) = {1,s,t,s*t} := by
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (by decide : ∀ g : P, (∀ i, a (g i) = a i) ↔ g ∈ ({1,s,t,s*t} : Finset P)) g
 have hb : Finset.univ.filter (fun g : P => ∀ i, b (g i) = b i) = {1,u} := by
  ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (by decide : ∀ g : P, (∀ i, b (g i) = b i) ↔ g ∈ ({1,u} : Finset P)) g
 unfold young
 rw [ha,hb]
 have hs : Equiv.Perm.sign u = -1 := Equiv.Perm.sign_swap (by decide)
 simp [Finset.sum_insert, show (1:P) ≠ s by decide, show (1:P) ≠ t by decide, show (1:P) ≠ s*t by decide, show s ≠ t by decide, show s ≠ s*t by decide, show t ≠ s*t by decide, show (1:P) ≠ u by decide, hs, add_assoc]
lemma coeff_zero : (young a b).coeff w = 0 := by
 rw [expand]
 simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
 simp (disch := decide) only [if_neg, add_zero]
lemma coeff_square : (young a b * young a b).coeff w ≠ 0 := by
 rw [expand]
 simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
 simp (disch := decide) only [if_pos, if_neg]
 norm_num
end OMA.S_mo_369601

open OMA.S_mo_369601 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 (by decide) a b transverse
  have he := congrArg (fun z => z.coeff w) hc
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_zero, mul_zero] at he
  exact coeff_square he
