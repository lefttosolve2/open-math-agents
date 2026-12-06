import OMAStatements.S_mo_438502
import Mathlib

open OMA.S_mo_438502

namespace OMA.S_mo_438502.Aux

abbrev G8 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 8)
abbrev T4 := ZMod 8 × ZMod 8 × ZMod 8 × ZMod 8

def S1' : G8 := ⟨!![1, 1; 0, 1], by decide⟩
def S2' : G8 := ⟨!![1, 0; -1, 1], by decide⟩

def toT (M : G8) : T4 := (M 0 0, M 0 1, M 1 0, M 1 1)

def tmul (A B : T4) : T4 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)
def tinv (A : T4) : T4 := (A.2.2.2, -A.2.1, -A.2.2.1, A.1)
def tconj (g a : T4) : T4 := tmul (tmul g a) (tinv g)

lemma toT_mul (A B : G8) : toT (A * B) = tmul (toT A) (toT B) := by
  simp [toT, tmul, Matrix.mul_apply, Fin.sum_univ_two]

lemma toT_inv (A : G8) : toT A⁻¹ = tinv (toT A) := by
  simp [toT, tinv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma toT_one : toT (1 : G8) = (1, 0, 0, 1) := by
  simp [toT]


def Ls : List (ZMod 8 × ZMod 8 × ZMod 8 × ZMod 8) := [(1, 0, 0, 1), (1, 1, 0, 1), (1, 7, 0, 1), (0, 1, 7, 1), (0, 7, 1, 1), (2, 1, 1, 1), (2, 1, 7, 0), (0, 1, 7, 2), (0, 7, 1, 2), (2, 7, 1, 0), (7, 3, 7, 2), (1, 1, 7, 0), (7, 1, 5, 2), (1, 7, 1, 0), (7, 5, 1, 2), (7, 7, 3, 2), (3, 7, 1, 0), (1, 1, 1, 2), (3, 1, 7, 0), (1, 0, 7, 1), (3, 4, 7, 7), (3, 1, 4, 7), (7, 4, 7, 3), (7, 1, 4, 3), (1, 0, 1, 1), (7, 4, 1, 3), (7, 7, 4, 3), (3, 4, 1, 7), (3, 7, 4, 7), (6, 7, 7, 3), (2, 3, 7, 7), (4, 3, 1, 5), (2, 1, 5, 7), (4, 7, 5, 5), (6, 1, 1, 3), (2, 5, 1, 7), (2, 7, 3, 7), (4, 5, 7, 5), (4, 1, 3, 5), (4, 3, 1, 7), (2, 7, 7, 1), (4, 7, 5, 7), (0, 7, 1, 3), (0, 1, 7, 3), (4, 5, 7, 7), (4, 1, 3, 7), (4, 1, 7, 6), (6, 1, 7, 4), (6, 7, 1, 4), (4, 7, 1, 6), (5, 5, 7, 4), (5, 7, 5, 4), (3, 7, 7, 6), (5, 3, 1, 4), (3, 1, 1, 6), (1, 3, 5, 0), (5, 1, 3, 4), (1, 5, 3, 0), (5, 5, 1, 6), (7, 3, 1, 4), (1, 3, 3, 2), (1, 7, 7, 2), (1, 5, 5, 2), (7, 7, 5, 4), (5, 7, 3, 6), (7, 5, 7, 4), (7, 1, 3, 4), (5, 3, 7, 6), (5, 1, 5, 6), (5, 0, 7, 5), (5, 1, 0, 5), (5, 0, 1, 5), (5, 7, 0, 5), (0, 5, 3, 1), (0, 3, 5, 1), (6, 5, 5, 3), (6, 3, 3, 3), (6, 5, 1, 5), (2, 5, 5, 1), (0, 5, 3, 3), (2, 3, 3, 1), (6, 7, 3, 5), (6, 3, 7, 5), (6, 1, 5, 5), (0, 3, 5, 3), (3, 3, 3, 6), (3, 5, 5, 6), (3, 5, 3, 0), (3, 3, 5, 0)]

def B8 : G8 := S1' * S2'⁻¹ * S1' * S2'⁻¹ * S1'

lemma tS1 : toT S1' = (1, 1, 0, 1) := by
  simp [toT, S1']

lemma tS2 : toT S2' = (1, 0, 7, 1) := by
  simp [toT, S2']
  decide

lemma tB : toT B8 = (5, 0, 3, 5) := by
  rw [B8, toT_mul, toT_mul, toT_mul, toT_mul, toT_inv, tS1, tS2]
  decide +kernel

lemma clos_s1 : Ls.all (fun a => decide (tconj (1, 1, 0, 1) a ∈ Ls)) = true := by decide +kernel
lemma clos_s1i : Ls.all (fun a => decide (tconj (1, 7, 0, 1) a ∈ Ls)) = true := by decide +kernel
lemma clos_s2 : Ls.all (fun a => decide (tconj (1, 0, 7, 1) a ∈ Ls)) = true := by decide +kernel
lemma clos_s2i : Ls.all (fun a => decide (tconj (1, 0, 1, 1) a ∈ Ls)) = true := by decide +kernel
lemma noB : Ls.all (fun a => !decide (tmul a (5, 0, 3, 5) ∈ Ls)) = true := by decide +kernel

def Cl (h : G8) : Prop := ∀ a : G8, toT a ∈ Ls → toT (h * a * h⁻¹) ∈ Ls

lemma Cl_of (h : G8) (H : Ls.all (fun a => decide (tconj (toT h) a ∈ Ls)) = true) : Cl h := by
  intro a ha
  rw [List.all_eq_true] at H
  have := H _ ha
  rw [decide_eq_true_eq] at this
  rw [toT_mul, toT_mul, toT_inv]
  exact this

def Q (h : G8) : Prop := ∀ a : G8, toT a ∈ Ls ↔ toT (h * a * h⁻¹) ∈ Ls

lemma Q_of (h : G8) (h1 : Cl h) (h2 : Cl h⁻¹) : Q h := by
  intro a
  refine ⟨h1 a, fun ha => ?_⟩
  have := h2 _ ha
  simpa [mul_assoc] using this

lemma Q_one : Q 1 := by intro a; simp

lemma Q_mul {x y : G8} (hx : Q x) (hy : Q y) : Q (x * y) := by
  intro a
  rw [hy a, hx (y * a * y⁻¹)]
  simp [mul_assoc]

lemma Q_inv {x : G8} (hx : Q x) : Q x⁻¹ := by
  intro a
  rw [hx (x⁻¹ * a * x⁻¹⁻¹)]
  simp [mul_assoc]

lemma Q_S1 : Q S1' := Q_of _ (Cl_of _ (by rw [tS1]; exact clos_s1))
  (Cl_of _ (by rw [toT_inv, tS1]; exact clos_s1i))
lemma Q_S2 : Q S2' := Q_of _ (Cl_of _ (by rw [tS2]; exact clos_s2))
  (Cl_of _ (by rw [toT_inv, tS2]; exact clos_s2i))

lemma rel_ok : ∀ r ∈ rels, FreeGroup.lift ![S1', S2'] r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have : S1' * S2' * S1' = S2' * S1' * S2' := by
    apply Matrix.SpecialLinearGroup.ext
    decide
  rw [this]
  group

def rho : B3 →* G8 := PresentedGroup.toGroup rel_ok

lemma rho_s1 : rho s1 = S1' := by
  simp [rho, s1, PresentedGroup.toGroup.of]

lemma rho_s2 : rho s2 = S2' := by
  simp [rho, s2, PresentedGroup.toGroup.of]

lemma Q_free (w : FreeGroup (Fin 2)) : Q (rho (PresentedGroup.mk rels w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one]; exact Q_one
  | of i =>
    fin_cases i
    · exact (show rho (PresentedGroup.of 0) = S1' from rho_s1) ▸ Q_S1
    · exact (show rho (PresentedGroup.of 1) = S2' from rho_s2) ▸ Q_S2
  | inv_of i =>
    rw [map_inv, map_inv]
    exact Q_inv (by
      fin_cases i
      · exact (show rho (PresentedGroup.of 0) = S1' from rho_s1) ▸ Q_S1
      · exact (show rho (PresentedGroup.of 1) = S2' from rho_s2) ▸ Q_S2)
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    exact Q_mul hx hy

lemma Q_rho (g : B3) : Q (rho g) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective g
  rw [← hw]
  exact Q_free w

lemma rho_b : rho (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) = B8 := by
  simp [map_mul, map_inv, rho_s1, rho_s2, B8]

lemma mem_reps (a : B3) (ha : a = 1 ∨ a = s1 ∨ a = s1⁻¹ ∨ a = s1 * s2 ∨ a = s1⁻¹ * s2⁻¹ ∨ a = s1 * s2⁻¹) :
    toT (rho a) ∈ Ls := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [map_one, toT_one]; decide +kernel
  · rw [rho_s1, tS1]; decide +kernel
  · rw [map_inv, rho_s1, toT_inv, tS1]; decide +kernel
  · rw [map_mul, rho_s1, rho_s2, toT_mul, tS1, tS2]; decide +kernel
  · rw [map_mul, map_inv, map_inv, rho_s1, rho_s2, toT_mul, toT_inv, toT_inv, tS1, tS2]; decide +kernel
  · rw [map_mul, map_inv, rho_s1, rho_s2, toT_mul, toT_inv, tS1, tS2]; decide +kernel

lemma triv_mem (x : B3) (hx : TrivialClosure x) : toT (rho x) ∈ Ls := by
  obtain ⟨g, a, ha, rfl⟩ := hx
  rw [map_mul, map_mul, map_inv]
  exact (Q_rho g _).1 (mem_reps a ha)

end OMA.S_mo_438502.Aux

open OMA.S_mo_438502.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_438502.main := by
  rintro ⟨c, h1, h2⟩
  have a1 := triv_mem _ h1
  have a2 := triv_mem _ h2
  rw [map_mul, rho_b, toT_mul, tB] at a2
  have := List.all_eq_true.1 noB _ a1
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this a2
