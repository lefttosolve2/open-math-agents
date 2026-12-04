import OMAStatements.S_arxiv_2606_28689
import Mathlib

namespace OMA.P_arxiv_2606_28689

open OMA.S_arxiv_2606_28689

theorem mink_add_left (n : ℕ) (x x' y : Fin (n + 1) → ℝ) :
    mink n (x + x') y = mink n x y + mink n x' y := by
  simp only [mink, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem mink_smul_left (n : ℕ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    mink n (c • x) y = c * mink n x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
  ring

theorem mink_comm (n : ℕ) (x y : Fin (n + 1) → ℝ) : mink n x y = mink n y x := by
  unfold mink
  congr 1
  · ring
  · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The Minkowski form packaged as a bilinear map. -/
noncomputable def minkB (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => mink n x y)
    (fun x x' y => mink_add_left n x x' y)
    (fun c x y => by
      show mink n (c • x) y = c • mink n x y
      rw [mink_smul_left, smul_eq_mul])
    (fun x y y' => by
      show mink n x (y + y') = mink n x y + mink n x y'
      rw [mink_comm n x (y + y'), mink_add_left, mink_comm n y x, mink_comm n y' x])
    (fun c x y => by
      show mink n x (c • y) = c • mink n x y
      rw [mink_comm n x (c • y), mink_smul_left, mink_comm n y x, smul_eq_mul])

theorem minkB_apply (n : ℕ) (x y : Fin (n + 1) → ℝ) : minkB n x y = mink n x y := rfl

theorem mink_00 (n : ℕ) (a b : ℝ) :
    mink n (Pi.single 0 a) (Pi.single 0 b) = -(a * b) := by
  simp [mink, Pi.single_apply, Fin.succ_ne_zero]

theorem mink_0s (n : ℕ) (i : Fin n) (a b : ℝ) :
    mink n (Pi.single 0 a) (Pi.single i.succ b) = 0 := by
  simp [mink, Pi.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]

theorem mink_s0 (n : ℕ) (i : Fin n) (a b : ℝ) :
    mink n (Pi.single i.succ a) (Pi.single 0 b) = 0 := by
  rw [mink_comm, mink_0s]

theorem mink_ss (n : ℕ) (i j : Fin n) (a b : ℝ) :
    mink n (Pi.single i.succ a) (Pi.single j.succ b) = if i = j then a * b else 0 := by
  have h0 : (Pi.single i.succ a : Fin (n + 1) → ℝ) 0 = 0 := by
    simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
  unfold mink
  rw [h0, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp
    · simp [Pi.single_apply, h]
  · intro m _ hm
    simp [Pi.single_apply, hm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end OMA.P_arxiv_2606_28689

open OMA.S_arxiv_2606_28689 OMA.P_arxiv_2606_28689 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n _ T hsym hnull
  have hmB : ∀ x y : Fin (n + 1) → ℝ, mink n x y = minkB n x y := fun x y => rfl
  -- Step 1
  have h1 : ∀ i : Fin n,
      T (Pi.single 0 1) (Pi.single i.succ 1) = 0 ∧
      T (Pi.single i.succ 1) (Pi.single i.succ 1) = -T (Pi.single 0 1) (Pi.single 0 1) := by
    intro i
    have hp := hnull (Pi.single 0 1 + Pi.single i.succ 1)
      (by simp [Pi.single_apply, (Fin.succ_ne_zero i).symm])
      (by
        rw [hmB]
        simp only [map_add, LinearMap.add_apply, minkB_apply, mink_00, mink_0s, mink_s0, mink_ss]
        simp)
    have hm := hnull (Pi.single 0 1 - Pi.single i.succ 1)
      (by simp [Pi.single_apply, (Fin.succ_ne_zero i).symm])
      (by
        rw [hmB]
        simp only [map_sub, LinearMap.sub_apply, minkB_apply, mink_00, mink_0s, mink_s0, mink_ss]
        simp)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
    have hs := hsym (Pi.single 0 1) (Pi.single i.succ 1)
    constructor <;> linarith
  -- Step 2
  have h2 : ∀ i j : Fin n, i ≠ j → T (Pi.single i.succ 1) (Pi.single j.succ 1) = 0 := by
    intro i j hij
    have hji : ¬ j = i := fun h => hij h.symm
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hl := hnull (Real.sqrt 2 • Pi.single 0 1 + Pi.single i.succ 1 + Pi.single j.succ 1)
      (by simpa [Pi.single_apply, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm] using hpos)
      (by
        rw [hmB]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          minkB_apply, mink_00, mink_0s, mink_s0, mink_ss]
        simp only [hij, hji, if_true, if_false]
        linarith)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hl
    have hs0i := hsym (Pi.single 0 1) (Pi.single i.succ 1)
    have hs0j := hsym (Pi.single 0 1) (Pi.single j.succ 1)
    have hsij := hsym (Pi.single i.succ 1) (Pi.single j.succ 1)
    have hi := h1 i
    have hj := h1 j
    rw [← hs0i, ← hs0j, ← hsij, hi.1, hj.1, hi.2, hj.2] at hl
    linear_combination (1 / 2 : ℝ) * hl
      - (1 / 2 : ℝ) * T (Pi.single 0 1) (Pi.single 0 1) * hsq
  -- basis evaluation
  have hb : ∀ j k : Fin (n + 1), T (Pi.single j 1) (Pi.single k 1) =
      -T (Pi.single 0 1) (Pi.single 0 1) * mink n (Pi.single j 1) (Pi.single k 1) := by
    intro j k
    induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rw [mink_00]; ring
      | succ k => rw [mink_0s, (h1 k).1]; ring
    | succ j =>
      induction k using Fin.cases with
      | zero => rw [mink_s0, hsym, (h1 j).1]; ring
      | succ k =>
        rw [mink_ss]
        by_cases h : j = k
        · subst h
          rw [(h1 j).2]
          simp
        · rw [h2 j k h]
          simp [h]
  refine ⟨-T (Pi.single 0 1) (Pi.single 0 1), ?_⟩
  have key : T = (-T (Pi.single 0 1) (Pi.single 0 1)) • minkB n := by
    apply LinearMap.pi_ext
    intro j a
    apply LinearMap.pi_ext
    intro k b
    have ha : (Pi.single j a : Fin (n + 1) → ℝ) = a • Pi.single j 1 := by
      ext m
      simp [Pi.single_apply]
    have hbb : (Pi.single k b : Fin (n + 1) → ℝ) = b • Pi.single k 1 := by
      ext m
      simp [Pi.single_apply]
    rw [ha, hbb]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, minkB_apply]
    rw [hb j k]
  intro x y
  have hxy : T x y = ((-T (Pi.single 0 1) (Pi.single 0 1)) • minkB n) x y :=
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  rw [hxy]
  simp only [LinearMap.smul_apply, smul_eq_mul, minkB_apply]
