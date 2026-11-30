import OMAStatements.S_arxiv_2308_00226
import Mathlib

open OMA.S_arxiv_2308_00226

namespace OMA.P_arxiv_2308_00226

def F {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g h : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, T j i k * f j i * g j k * h i k

theorem swap_ik {n : ℕ} (X : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, X i j k = ∑ i, ∑ j, ∑ k, X k j i := by
  calc ∑ i, ∑ j, ∑ k, X i j k = ∑ j, ∑ i, ∑ k, X i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, X i j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, X i j k := Finset.sum_comm

theorem swap_jk {n : ℕ} (X : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, X i j k = ∑ i, ∑ j, ∑ k, X i k j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem swap_ij {n : ℕ} (X : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, X i j k = ∑ i, ∑ j, ∑ k, X j i k :=
  Finset.sum_comm

theorem sum_act {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (f g h : Fin n → Fin n → ℝ) (hh : ∀ i j, h i j = h j i) :
    ∑ i, ∑ k, act2 T f g i k * h i k = F T f g h := by
  have e1 : ∑ i, ∑ k, act2 T f g i k * h i k =
      (1 / 2) * (∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k) +
      (1 / 2) * (∑ i, ∑ k, ∑ j, T j k i * f j k * g j i * h i k) := by
    simp only [act2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i, ∑ k, ∑ j, T j k i * f j k * g j i * h i k =
      ∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hh k i]
  have e3 : F T f g h = ∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k := by
    unfold F
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e1, e2, e3]; ring

theorem F_swap12 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ a b c, T a b c = T a c b) (f g h : Fin n → Fin n → ℝ) (hh : ∀ i j, h i j = h j i) :
    F T g f h = F T f g h := by
  unfold F
  rw [swap_ik]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hT j k i, hh k i]; ring

theorem F_swap13 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ a b c, T a b c = T c b a) (f g h : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) (hg : ∀ i j, g i j = g j i) (hh : ∀ i j, h i j = h j i) :
    F T h g f = F T f g h := by
  unfold F
  rw [swap_jk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hT k i j, hh k i, hg k j, hf i j]; ring

theorem F_swap23 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ a b c, T a b c = T b a c) (f g h : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    F T f h g = F T f g h := by
  unfold F
  rw [swap_ij]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hT i j k, hf i j]; ring

end OMA.P_arxiv_2308_00226

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := by
  intro n T hT v hv π
  have t01 : ∀ a b c, T a b c = T b a c := fun a b c => by
    have := hT (Equiv.swap 0 1) ![a, b, c]
    simpa [Equiv.swap_apply_def] using this.symm
  have t12 : ∀ a b c, T a b c = T a c b := fun a b c => by
    have := hT (Equiv.swap 1 2) ![a, b, c]
    simpa [Equiv.swap_apply_def] using this.symm
  have t02 : ∀ a b c, T a b c = T c b a := fun a b c => by
    have := hT (Equiv.swap 0 2) ![a, b, c]
    simpa [Equiv.swap_apply_def] using this.symm
  have s12 := fun f g h hh => OMA.P_arxiv_2308_00226.F_swap12 T t12 f g h hh
  have s13 := fun f g h hf hg hh => OMA.P_arxiv_2308_00226.F_swap13 T t02 f g h hf hg hh
  have s23 := fun f g h hf => OMA.P_arxiv_2308_00226.F_swap23 T t01 f g h hf
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      OMA.P_arxiv_2308_00226.F T (v 0) (v 1) (v 2) = OMA.P_arxiv_2308_00226.F T (v a) (v b) (v c) := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢ <;>
    first
    | exact (s23 (v 0) (v 1) (v 2) (hv 0)).symm
    | exact (s12 (v 0) (v 1) (v 2) (hv 2)).symm
    | exact (s13 (v 0) (v 1) (v 2) (hv 0) (hv 1) (hv 2)).symm
    | exact ((s12 (v 2) (v 1) (v 0) (hv 0)).trans (s13 (v 0) (v 1) (v 2) (hv 0) (hv 1) (hv 2))).symm
    | exact ((s12 (v 0) (v 2) (v 1) (hv 1)).trans (s23 (v 0) (v 1) (v 2) (hv 0))).symm
  unfold expect
  rw [OMA.P_arxiv_2308_00226.sum_act T _ _ _ (hv 2), OMA.P_arxiv_2308_00226.sum_act T _ _ _ (hv (π 2)),
    key (π 0) (π 1) (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide))]
