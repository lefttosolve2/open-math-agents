import OMAStatements.S_mo_163454
import Mathlib

open OMA.S_mo_163454

namespace OMA.P_mo_163454

theorem natSmul_eq {A : Type} [AddCommGroup A] (n : Nat) (a : A) :
    natSmul n a = n • a := by
  induction n with
  | zero => simp [natSmul]
  | succ n ih => rw [natSmul, AddMonoid.nsmul_succ, ih]

end OMA.P_mo_163454

open OMA.P_mo_163454

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    all_goals
      intro h
      have hh := congrArg Mat2Z.a h
      norm_num [matPow, matS, matT, matU, matOne, matMul] at hh
  · intro A inst
    simp only [IsSL2AbHom, natSmul_eq]
    constructor
    · intro s u ⟨h4, h6, h23⟩
      refine ⟨?_, ?_, ?_⟩
      · calc
          12 • (u - s) = 2 • (6 • u) - 3 • (4 • s) := by abel
          _ = 0 := by simp [h4, h6]
      · calc
          s = 3 • s - 2 • s := by abel
          _ = 3 • s - 3 • u := by rw [h23]
          _ = -(3 • (u - s)) := by abel
      · calc
          u = 3 • u - 2 • u := by abel
          _ = 2 • s - 2 • u := by rw [← h23]
          _ = -(2 • (u - s)) := by abel
    · intro g hg
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · calc
          4 • -(3 • g : A) = -(12 • g : A) := by abel
          _ = 0 := by simp [hg]
      · calc
          6 • -(2 • g : A) = -(12 • g : A) := by abel
          _ = 0 := by simp [hg]
      · abel
      · abel
  · intro s u h
    omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Prod.exists]
      decide +kernel
    · decide +kernel
    · decide +kernel
    · simp only [Prod.forall]
      decide +kernel
  · intro A inst t
    simp only [natSmul_eq, and_iff_right_iff_imp]
    intro h
    calc
      30 • t = 3 • (10 • t) := by abel
      _ = 0 := by simp [h]
  · intro m hm
    have hmz : 0 < (m : Int) := by omega
    constructor
    · intro x hx
      exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hmz)
    · intro x
      have hn := Int.emod_nonneg x (ne_of_gt hmz)
      have hlt := Int.emod_lt_of_pos x hmz
      let r : Fin m := ⟨(x % (m : Int)).toNat, by omega⟩
      have hr : (r.val : Int) = x % (m : Int) := Int.toNat_of_nonneg hn
      refine ⟨r, ⟨x / (m : Int), ?_⟩, ?_⟩
      · rw [hr]
        exact (Int.mul_ediv_add_emod x (m : Int)).symm
      · intro r' ⟨q, hq⟩
        have he : x % (m : Int) = (r'.val : Int) := by
          have hb : (r'.val : Int) < (m : Int) := by exact_mod_cast r'.isLt
          rw [hq, add_comm, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) hb
        apply Fin.ext
        omega
