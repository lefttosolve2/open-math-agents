import OMAStatements.S_mo_418953
import Mathlib
def tblS : List ℕ := [30, 25, 6, 27, 28, 1, 2, 3, 38, 13, 40, 5, 16, 19, 8, 35, 20, 11, 24, 23, 46, 47, 42, 49, 48, 55, 50, 33, 4, 9, 0, 51, 26, 7, 14, 15, 66, 17, 34, 69, 10, 21, 12, 67, 18, 41, 22, 71, 68, 73, 76, 57, 78, 29, 84, 75, 60, 63, 62, 39, 36, 31, 32, 43, 58, 61, 70, 37, 72, 89, 96, 45, 98, 99, 44, 105, 102, 81, 54, 103, 100, 101, 52, 53, 64, 115, 56, 83, 82, 59, 110, 65, 122, 113, 74, 121, 120, 117, 124, 119, 80, 107, 106, 109, 108, 111, 112, 77, 104, 79, 116, 85, 86, 87, 88, 91, 92, 97, 114, 123, 90, 95, 118, 93, 94]
def tblI : List ℕ := [30, 5, 6, 7, 28, 11, 2, 33, 14, 29, 40, 17, 42, 9, 34, 35, 12, 37, 44, 13, 16, 41, 46, 19, 18, 1, 32, 3, 4, 53, 0, 61, 62, 27, 38, 15, 60, 67, 8, 59, 10, 45, 22, 63, 74, 71, 20, 21, 24, 23, 26, 31, 82, 83, 78, 25, 86, 51, 64, 89, 56, 65, 58, 57, 84, 91, 36, 43, 48, 39, 66, 47, 68, 49, 94, 55, 50, 107, 52, 109, 100, 77, 88, 87, 54, 111, 112, 113, 114, 69, 120, 115, 116, 123, 124, 121, 70, 117, 72, 73, 80, 81, 76, 79, 108, 75, 102, 101, 104, 103, 90, 105, 106, 93, 118, 85, 110, 97, 122, 99, 96, 95, 92, 119, 98]

abbrev C2 := OMA.S_mo_418953.Cube 2

def enc (c : C2) : ℕ := c.1.val * 25 + c.2.1.val * 5 + c.2.2.val
def dec (n : ℕ) : C2 := (⟨n / 25 % 5, Nat.mod_lt _ (by norm_num)⟩, ⟨n / 5 % 5, Nat.mod_lt _ (by norm_num)⟩,
  ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩)

def sg (c : C2) : C2 := dec (tblS.getD (enc c) 0)
def sgi (c : C2) : C2 := dec (tblI.getD (enc c) 0)

lemma sg_left : ∀ c : C2, sgi (sg c) = c := by decide +kernel
lemma sg_right : ∀ c : C2, sg (sgi c) = c := by decide +kernel
lemma sg_dist : ∀ c : C2, OMA.S_mo_418953.squaredDistance c (sg c) = 2 := by decide +kernel

def sgE : Equiv.Perm C2 := ⟨sg, sgi, sg_left, sg_right⟩

noncomputable def UU : Matrix C2 C2 ℂ := fun i j => if sgE i = j then 1 else 0

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  refine ⟨2, 2, by norm_num, by norm_num, UU, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    simp only [UU, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
    simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (sgE k)]
    simp only [Finset.mem_univ, if_true]
    by_cases h : i = k
    · subst h; simp
    · have : sgE i ≠ sgE k := fun e => h (sgE.injective e)
      simp [this, h]
  · intro i j hd
    simp only [UU]
    rw [if_neg]
    rintro rfl
    exact hd (by exact_mod_cast sg_dist i)
