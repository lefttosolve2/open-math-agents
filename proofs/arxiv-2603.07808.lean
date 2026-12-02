import OMAStatements.S_arxiv_2603_07808
import Mathlib

namespace OMA.X2_2603_07808
open OMA.S_arxiv_2603_07808

def Z : Fin 48 → Fin 6 → ℤ := ![
  ![0, 5, 3, 4, 0, 0],
  ![3, 0, 0, -5, -4, 0],
  ![4, 5, -3, 0, 0, 0],
  ![-4, 5, -3, 0, 0, 0],
  ![-5, 0, 0, -3, -4, 0],
  ![0, 0, 4, 0, 3, -5],
  ![0, 0, 4, 0, -5, -3],
  ![-5, 0, 0, -3, 4, 0],
  ![0, 4, 0, 0, -3, -5],
  ![0, -5, -3, 4, 0, 0],
  ![0, -4, 0, 0, 5, -3],
  ![0, -4, 0, 0, -5, 3],
  ![-5, 0, 0, 3, 0, 4],
  ![-5, 0, 0, 3, 0, -4],
  ![0, 0, 4, 0, -3, 5],
  ![3, 0, 0, 5, 0, 4],
  ![0, 3, -5, 4, 0, 0],
  ![3, 0, 0, -5, 4, 0],
  ![4, -3, -5, 0, 0, 0],
  ![0, 4, 0, 0, 3, 5],
  ![0, 0, 4, 0, 5, 3],
  ![4, 3, 5, 0, 0, 0],
  ![3, 0, 0, 5, 0, -4],
  ![0, 3, -5, -4, 0, 0],
  ![0, -5, -3, -4, 0, 0],
  ![-3, 0, 0, 5, 4, 0],
  ![-4, -5, 3, 0, 0, 0],
  ![4, -5, 3, 0, 0, 0],
  ![5, 0, 0, 3, 4, 0],
  ![0, 0, -4, 0, -3, 5],
  ![0, 0, -4, 0, 5, 3],
  ![5, 0, 0, 3, -4, 0],
  ![0, -4, 0, 0, 3, 5],
  ![0, 5, 3, -4, 0, 0],
  ![0, 4, 0, 0, -5, 3],
  ![0, 4, 0, 0, 5, -3],
  ![5, 0, 0, -3, 0, -4],
  ![5, 0, 0, -3, 0, 4],
  ![0, 0, -4, 0, 3, -5],
  ![-3, 0, 0, -5, 0, -4],
  ![0, -3, 5, -4, 0, 0],
  ![-3, 0, 0, 5, -4, 0],
  ![-4, 3, 5, 0, 0, 0],
  ![0, -4, 0, 0, -3, -5],
  ![0, 0, -4, 0, -5, -3],
  ![-4, -3, -5, 0, 0, 0],
  ![-3, 0, 0, -5, 0, 4],
  ![0, -3, 5, 4, 0, 0]]

def fb : Fin 48 → Fin 48 := ![0, 39, 3, 2, 36, 20, 5, 37, 35, 9, 32, 43, 31, 28, 6, 41, 16, 46, 45, 34, 14, 42, 25, 23, 24, 15, 27, 26, 12, 44, 29, 13, 11, 33, 8, 19, 7, 4, 30, 17, 40, 22, 21, 10, 38, 18, 1, 47]
def fc : Fin 48 → Fin 48 := ![1, 10, 39, 46, 32, 21, 27, 19, 40, 41, 0, 9, 29, 14, 18, 44, 4, 35, 13, 23, 2, 36, 6, 7, 25, 34, 15, 22, 8, 45, 3, 43, 16, 17, 24, 33, 5, 38, 42, 20, 28, 11, 37, 47, 26, 12, 30, 31]

def bz : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0]

def cz : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1;
     0, -1, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     -1, 0, 0, 0, 0, 0]

def gz (i j : Fin 48) : ℤ :=
  Z i 0 * Z j 0 + Z i 1 * Z j 1 + Z i 2 * Z j 2 + Z i 3 * Z j 3 + Z i 4 * Z j 4 + Z i 5 * Z j 5

theorem hP : ∀ i k, P i k = (Z i k : ℚ) / 7 := by decide +kernel

theorem hb : ∀ k l : Fin 6, (OMA.S_arxiv_2603_07808.b k l : ℚ) = (bz k l : ℚ) := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [OMA.S_arxiv_2603_07808.b, bz]
theorem hc : ∀ k l : Fin 6, (OMA.S_arxiv_2603_07808.c k l : ℚ) = (cz k l : ℚ) := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [OMA.S_arxiv_2603_07808.c, cz]

theorem hdot (i j : Fin 48) : P i ⬝ᵥ P j = (gz i j : ℚ) / 49 := by
  simp only [dotProduct, Fin.sum_univ_six, hP, gz]
  push_cast
  ring

theorem hmv (M : Matrix (Fin 6) (Fin 6) ℚ) (N : Matrix (Fin 6) (Fin 6) ℤ)
    (hM : ∀ k l, M k l = (N k l : ℚ)) (i : Fin 48) (k : Fin 6) :
    Matrix.mulVec M (P i) k = ((Matrix.mulVec N (Z i) k : ℤ) : ℚ) / 7 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hP, hM]
  push_cast
  ring

theorem zb : ∀ i k, Matrix.mulVec bz (Z i) k = Z (fb i) k := by decide +kernel
theorem zc : ∀ i k, Matrix.mulVec cz (Z i) k = Z (fc i) k := by decide +kernel

theorem zanti : ∀ i k, Z (i + 24) k = - Z i k := by decide +kernel
theorem znorm : ∀ i, gz i i = 50 := by decide +kernel
theorem zsupp : ∀ i j, ∃ k, Z i k ≠ 0 ∧ Z j k ≠ 0 := by decide +kernel
theorem znz : ∀ i j, i ≠ j → gz i j ≠ 0 := by decide +kernel

theorem deg_eq (T : ℤ) (v : Fin 48) :
    (G ((T : ℚ) / 49)).degree v = (Finset.univ.filter (fun j => v ≠ j ∧ T < gz v j)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 1
  apply Finset.filter_congr
  intro j _
  show (v ≠ j ∧ (T : ℚ) / 49 < P v ⬝ᵥ P j) ↔ _
  rw [hdot]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (T : ℚ) < gz v j := by linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (T : ℚ) < gz v j := by exact_mod_cast h2
    linarith

theorem reg (T : ℤ) (d : ℕ)
    (h : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ T < gz v j)).card = d) :
    (G ((T : ℚ) / 49)).IsRegularOfDegree d ∧ 2 * (G ((T : ℚ) / 49)).edgeFinset.card = 48 * d := by
  have hr : (G ((T : ℚ) / 49)).IsRegularOfDegree d := fun v => by rw [deg_eq]; exact h v
  refine ⟨hr, ?_⟩
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp [hr.degree_eq]

theorem d0 : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ (0:ℤ) < gz v j)).card = 23 := by decide +kernel
theorem d19 : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ (19:ℤ) < gz v j)).card = 10 := by decide +kernel
theorem d17 : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ (17:ℤ) < gz v j)).card = 11 := by decide +kernel
theorem d15 : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ (15:ℤ) < gz v j)).card = 15 := by decide +kernel
theorem d11 : ∀ v, (Finset.univ.filter (fun j => v ≠ j ∧ (11:ℤ) < gz v j)).card = 23 := by decide +kernel

end OMA.X2_2603_07808

open OMA.S_arxiv_2603_07808 OMA.X2_2603_07808 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main := by
  have e0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / 49 := by norm_num
  have e19 : (19 / 49 : ℚ) = ((19 : ℤ) : ℚ) / 49 := by norm_num
  have e17 : (17 / 49 : ℚ) = ((17 : ℤ) : ℚ) / 49 := by norm_num
  have e15 : (15 / 49 : ℚ) = ((15 : ℤ) : ℚ) / 49 := by norm_num
  have e11 : (11 / 49 : ℚ) = ((11 : ℤ) : ℚ) / 49 := by norm_num
  have hanti : ∀ i, P (i + 24) = -P i := by
    intro i; funext k
    rw [Pi.neg_apply, hP, hP, zanti]; push_cast; ring
  obtain ⟨r0, -⟩ := reg 0 23 d0
  obtain ⟨r19, c19⟩ := reg 19 10 d19
  obtain ⟨r17, c17⟩ := reg 17 11 d17
  obtain ⟨r15, c15⟩ := reg 15 15 d15
  obtain ⟨r11, c11⟩ := reg 11 23 d11
  rw [← e0] at r0
  rw [← e19] at r19 c19
  rw [← e17] at r17 c17
  rw [← e15] at r15 c15
  rw [← e11] at r11 c11
  refine ⟨?_, hanti, ?_, ?_, ⟨r0, ?_⟩, ⟨r19, by omega⟩, ⟨r17, by omega⟩, ⟨r15, by omega⟩,
    ⟨r11, by omega⟩, ?_, ?_⟩
  · intro i; rw [hdot, znorm]; norm_num
  · intro i j
    obtain ⟨k, h1, h2⟩ := zsupp i j
    refine ⟨k, ?_, ?_⟩ <;> rw [hP] <;> simp [h1, h2]
  · intro i j hij
    rw [hdot]
    have := znz i j hij
    intro h
    apply this
    have : ((gz i j : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast this
  · rintro i j ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    rw [hanti, neg_dotProduct] at h2
    linarith
  · intro i; refine ⟨fb i, ?_⟩; funext k; rw [hmv _ bz hb, zb, hP]
  · intro i; refine ⟨fc i, ?_⟩; funext k; rw [hmv _ cz hc, zc, hP]
