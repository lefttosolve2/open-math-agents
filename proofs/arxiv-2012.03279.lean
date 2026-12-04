import OMAStatements.S_arxiv_2012_03279
import Mathlib

/-! Disproof: the presentation is the Coxeter group of a non-affine diagram, so the finite-index
kernel of the monodromy is not abelian. Two kernel elements whose images in a 72-point
permutation representation (an orbit of the mod-3 geometric representation) do not commute. -/

namespace OMA.S_arxiv_2012_03279.Disproof

open OMA.S_arxiv_2012_03279

def g0 : Fin 72 → Fin 72 := ![0, 1, 2, 3, 4, 5, 30, 31, 32, 33, 34, 35, 66, 67, 68, 69, 70, 71, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 6, 7, 8, 9, 10, 11, 36, 37, 38, 39, 40, 41, 42, 43, 44, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 12, 13, 14, 15, 16, 17]
def g1 : Fin 72 → Fin 72 := ![9, 10, 2, 15, 16, 5, 12, 13, 8, 0, 1, 11, 6, 7, 14, 3, 4, 17, 30, 31, 36, 37, 22, 23, 39, 25, 26, 27, 43, 44, 18, 19, 38, 33, 34, 40, 20, 21, 32, 24, 35, 41, 42, 28, 29, 66, 67, 47, 48, 58, 59, 51, 60, 61, 63, 55, 56, 68, 49, 50, 52, 53, 62, 54, 64, 71, 45, 46, 57, 69, 70, 65]
def g2 : Fin 72 → Fin 72 := ![3, 4, 2, 0, 1, 5, 9, 10, 8, 6, 7, 11, 15, 16, 14, 12, 13, 17, 18, 19, 25, 26, 28, 29, 27, 20, 21, 24, 22, 23, 33, 34, 32, 30, 31, 35, 36, 37, 41, 39, 42, 38, 40, 43, 44, 45, 46, 52, 53, 55, 56, 54, 47, 48, 51, 49, 50, 64, 58, 59, 60, 61, 65, 63, 57, 62, 69, 70, 68, 66, 67, 71]
def g3 : Fin 72 → Fin 72 := ![2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 11, 10, 12, 14, 13, 17, 16, 15, 21, 23, 22, 18, 20, 19, 25, 24, 26, 28, 27, 29, 32, 31, 30, 33, 35, 34, 36, 38, 37, 39, 40, 41, 44, 43, 42, 48, 50, 49, 45, 47, 46, 52, 51, 53, 55, 54, 56, 59, 58, 57, 60, 62, 61, 63, 64, 65, 66, 68, 67, 71, 70, 69]
def g4 : Fin 72 → Fin 72 := ![1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 17, 19, 18, 21, 20, 23, 22, 24, 26, 25, 27, 29, 28, 31, 30, 32, 34, 33, 35, 37, 36, 38, 39, 40, 41, 42, 44, 43, 46, 45, 48, 47, 50, 49, 51, 53, 52, 54, 56, 55, 57, 59, 58, 61, 60, 62, 63, 64, 65, 67, 66, 68, 70, 69, 71]

def p0 : Equiv.Perm (Fin 72) := ⟨g0, g0, by decide +kernel, by decide +kernel⟩
def p1 : Equiv.Perm (Fin 72) := ⟨g1, g1, by decide +kernel, by decide +kernel⟩
def p2 : Equiv.Perm (Fin 72) := ⟨g2, g2, by decide +kernel, by decide +kernel⟩
def p3 : Equiv.Perm (Fin 72) := ⟨g3, g3, by decide +kernel, by decide +kernel⟩
def p4 : Equiv.Perm (Fin 72) := ⟨g4, g4, by decide +kernel, by decide +kernel⟩

def gen : Fin 5 → Equiv.Perm (Fin 72) := ![p0, p1, p2, p3, p4]

def psi : CoverPresentation →* Equiv.Perm (Fin 72) :=
  PresentedGroup.toGroup (f := gen) (by
    intro r hr
    rcases hr with (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · simp only [map_pow, FreeGroup.lift_apply_of]
      fin_cases i <;> decide +kernel
    · rcases p with ⟨i, j⟩
      simp only [Finset.mem_coe, edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> decide +kernel
    · rcases p with ⟨i, j⟩
      simp only [Finset.mem_coe, nonedges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      rcases hp with h | h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := h <;> decide +kernel)

abbrev o (i : Fin 5) : CoverPresentation := PresentedGroup.of i

def ea : CoverPresentation := (o 1 * o 3 * o 2 * o 3 * o 0 * o 4) ^ 3
def eb : CoverPresentation := (o 1 * o 3 * o 2 * o 3) ^ 2

theorem mono_a : monodromy ea = 1 := by
  simp only [ea, o, map_pow, map_mul, monodromy, PresentedGroup.toGroup.of]
  decide +kernel

theorem mono_b : monodromy eb = 1 := by
  simp only [eb, o, map_pow, map_mul, monodromy, PresentedGroup.toGroup.of]
  decide +kernel

theorem noncomm : psi (ea * eb) ≠ psi (eb * ea) := by
  simp only [ea, eb, o, map_pow, map_mul, psi, PresentedGroup.toGroup.of]
  decide +kernel

end OMA.S_arxiv_2012_03279.Disproof

open OMA.S_arxiv_2012_03279 OMA.S_arxiv_2012_03279.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_03279.main) := by
  rintro ⟨ι, ⟨e⟩⟩
  have ha : ea ∈ monodromy.ker := MonoidHom.mem_ker.mpr mono_a
  have hb : eb ∈ monodromy.ker := MonoidHom.mem_ker.mpr mono_b
  have hab : (⟨ea, ha⟩ : monodromy.ker) * ⟨eb, hb⟩ = ⟨eb, hb⟩ * ⟨ea, ha⟩ := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have h2 : ea * eb = eb * ea := by
    simpa using congrArg Subtype.val hab
  exact noncomm (by rw [h2])
