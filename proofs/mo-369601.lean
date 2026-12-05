import OMAStatements.S_mo_369601
import Mathlib

namespace G5aux369601

open MonoidAlgebra

variable {G : Type} [Group G] [DecidableEq G]

lemma coeff2 (S T : Finset G) (v : G → ℤ) (g : G) :
    ((∑ x ∈ S, MonoidAlgebra.single x (1 : ℚ)) *
      (∑ x ∈ T, MonoidAlgebra.single x ((v x : ℤ) : ℚ))).coeff g =
    ((∑ r ∈ S, ∑ c ∈ T, if r * c = g then v c else 0 : ℤ) : ℚ) := by
  push_cast
  rw [Finset.sum_mul_sum]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

lemma coeff4 (S T : Finset G) (v : G → ℤ) (g : G) :
    (((∑ x ∈ S, MonoidAlgebra.single x (1 : ℚ)) *
      (∑ x ∈ T, MonoidAlgebra.single x ((v x : ℤ) : ℚ))) *
     ((∑ x ∈ S, MonoidAlgebra.single x (1 : ℚ)) *
      (∑ x ∈ T, MonoidAlgebra.single x ((v x : ℤ) : ℚ)))).coeff g =
    ((∑ r' ∈ S, ∑ c' ∈ T, ∑ r ∈ S, ∑ c ∈ T,
        if r * c * (r' * c') = g then v c * v c' else 0 : ℤ) : ℚ) := by
  push_cast
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finset_sum, Finset.sum_apply, MonoidAlgebra.coeff_single]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finsupp.single_apply]
  split_ifs <;> simp

def a0 : Fin 4 → Fin 4 := ![0, 0, 1, 1]
def b0 : Fin 4 → Fin 4 := ![0, 1, 0, 2]

abbrev SA : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ i, a0 (g i) = a0 i)
abbrev SB : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ i, b0 (g i) = b0 i)

def sg (g : Equiv.Perm (Fin 4)) : ℤ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

lemma K4 : (∑ r' ∈ SA, ∑ c' ∈ SB, ∑ r ∈ SA, ∑ c ∈ SB,
    if r * c * (r' * c') = Equiv.swap (1 : Fin 4) 3 then sg c * sg c' else 0 : ℤ) = -1 := by
  decide +kernel

lemma K2 : (∑ r ∈ SA, ∑ c ∈ SB,
    if r * c = Equiv.swap (1 : Fin 4) 3 then sg c else 0 : ℤ) = 0 := by
  decide +kernel

theorem contra : ¬ (type_of% @OMA.S_mo_369601.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 (by norm_num) a0 b0 (by decide)
  have h1 := congrArg (fun z => z.coeff (Equiv.swap (1 : Fin 4) 3)) hc
  simp only [MonoidAlgebra.coeff_smul_apply] at h1
  have L : (OMA.S_mo_369601.young a0 b0 * OMA.S_mo_369601.young a0 b0).coeff
      (Equiv.swap (1 : Fin 4) 3) = ((-1 : ℤ) : ℚ) := by
    rw [← K4]
    exact coeff4 SA SB sg _
  have R : (OMA.S_mo_369601.young a0 b0).coeff (Equiv.swap (1 : Fin 4) 3) = ((0 : ℤ) : ℚ) := by
    rw [← K2]
    exact coeff2 SA SB sg _
  rw [L, R] at h1
  norm_num at h1

end G5aux369601

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := G5aux369601.contra
