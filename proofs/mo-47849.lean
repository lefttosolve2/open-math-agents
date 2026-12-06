import OMAStatements.S_mo_47849

/-!
# Counterexample to 1x1 cycles for discrete gradient ascent

We disprove `OMA.S_mo_47849.main` by exhibiting a strictly concave quadratic
function `f(x, y) = -((x - 2y + 1/4)^2 + (y - 1/4)^2)` on `[0, 2]^2` with
unique interior global maximum `m = (1/4, 1/4)` and nonvanishing gradient away
from `m`. Its discrete gradient ascent walk enters a strict 6-step periodic
cycle around the 2x1 rectangle `(0,0) -> (0,1) -> (1,1) -> (2,1) -> (2,0) -> (1,0)`,
which visits 6 distinct lattice points and cannot be a 1x1 square cell.
-/

open Set OMA.S_mo_47849

namespace OMA.P_mo_47849

private noncomputable def f (q : ℝ × ℝ) : ℝ :=
  -((q.1 - 2 * q.2 + 1 / 4) ^ 2 + (q.2 - 1 / 4) ^ 2)

private noncomputable def m : ℝ × ℝ := (1 / 4, 1 / 4)

private lemma f_strictMax (q : ℝ × ℝ) (hq : q ≠ m) : f q < f m := by
  have hm0 : f m = 0 := by norm_num [f, m]
  rw [hm0]
  have hpos : 0 < (q.1 - 2 * q.2 + 1 / 4) ^ 2 + (q.2 - 1 / 4) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : (q.1 - 2 * q.2 + 1 / 4) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (q.2 - 1 / 4)]
    have h2 : (q.2 - 1 / 4) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (q.1 - 2 * q.2 + 1 / 4)]
    have h1' : q.1 - 2 * q.2 + 1 / 4 = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    have h2' : q.2 - 1 / 4 = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    apply hq
    ext <;> dsimp [m] <;> linarith
  dsimp [f]
  linarith

private lemma f_diff : Differentiable ℝ f := by
  have h1 : Differentiable ℝ (fun q : ℝ × ℝ => q.1 - 2 * q.2 + 1 / 4) :=
    ((differentiable_fst.sub (differentiable_snd.const_mul 2)).add (differentiable_const _))
  have h2 : Differentiable ℝ (fun q : ℝ × ℝ => q.2 - 1 / 4) :=
    differentiable_snd.sub (differentiable_const _)
  exact ((h1.pow 2).add (h2.pow 2)).neg

private lemma f_nonvanish (q : ℝ × ℝ) (hq : q ≠ m) : fderiv ℝ f q ≠ 0 := by
  intro hf0
  have hc : HasFDerivAt (fun _ : ℝ × ℝ => (1 / 4 : ℝ)) 0 q := hasFDerivAt_const (𝕜 := ℝ) _ _
  have hu : HasFDerivAt (fun x : ℝ × ℝ => x.1 - 2 * x.2 + 1 / 4)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa using (hasFDerivAt_fst.fun_sub (hasFDerivAt_snd.const_mul (2 : ℝ))).fun_add hc
  have hv : HasFDerivAt (fun x : ℝ × ℝ => x.2 - 1 / 4)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa using hasFDerivAt_snd.fun_sub hc
  have hf_deriv := ((hu.fun_mul hu).fun_add (hv.fun_mul hv)).fun_neg
  have hf_eq : f = fun x : ℝ × ℝ =>
      -((x.1 - 2 * x.2 + 1 / 4) * (x.1 - 2 * x.2 + 1 / 4) +
        (x.2 - 1 / 4) * (x.2 - 1 / 4)) := by
    ext x; dsimp [f]; ring
  rw [← hf_eq] at hf_deriv
  have heq := (f_diff q).hasFDerivAt.unique hf_deriv
  have h10 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hf0.symm.trans heq)
  have h01 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hf0.symm.trans heq)
  simp at h10 h01
  apply hq
  ext <;> dsimp [m] <;> linarith

private lemma f_strictConvex (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ f q} := by
  intro x hx y hy hxy a b ha hb hab
  let u1 : ℝ := x.1 - 2 * x.2 + 1 / 4
  let v1 : ℝ := x.2 - 1 / 4
  let u2 : ℝ := y.1 - 2 * y.2 + 1 / 4
  let v2 : ℝ := y.2 - 1 / 4
  have hid : f (a • x + b • y) - (a * f x + b * f y) =
      a * b * ((u1 - u2) ^ 2 + (v1 - v2) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    dsimp [f, u1, v1, u2, v2]
    simp
    ring
  have hdiff_pos : 0 < (u1 - u2) ^ 2 + (v1 - v2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : (u1 - u2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v1 - v2)]
    have h2 : (v1 - v2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u1 - u2)]
    have h1' : u1 - u2 = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    have h2' : v1 - v2 = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    apply hxy
    ext <;> dsimp [u1, v1, u2, v2] at h1' h2' <;> linarith
  have hab_pos : 0 < a * b * ((u1 - u2) ^ 2 + (v1 - v2) ^ 2) := by positivity
  have hmem_x : c ≤ f x := hx
  have hmem_y : c ≤ f y := hy
  have hc_le : c ≤ a * f x + b * f y := by
    have hax : a * c ≤ a * f x := mul_le_mul_of_nonneg_left hmem_x ha.le
    have hby : b * c ≤ b * f y := mul_le_mul_of_nonneg_left hmem_y hb.le
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ ≤ a * f x + b * f y := add_le_add hax hby
  have hlt : c < f (a • x + b • y) := by linarith
  have hopen : IsOpen {q : ℝ × ℝ | c < f q} := isOpen_lt continuous_const f_diff.continuous
  have hsub : {q : ℝ × ℝ | c < f q} ⊆ {q : ℝ × ℝ | c ≤ f q} :=
    fun _ (hq : c < f _) => show c ≤ f _ from le_of_lt hq
  exact interior_maximal hsub hopen hlt

private def fZ (p : ℤ × ℤ) : ℤ :=
  -((4 * p.1 - 8 * p.2 + 1) ^ 2 + (4 * p.2 - 1) ^ 2)

private lemma fZ_lt_iff (a b : ℤ × ℤ) (h : fZ a < fZ b) : f (toR a) < f (toR b) := by
  have hscale : ∀ p : ℤ × ℤ, 16 * f (toR p) = (fZ p : ℝ) := by
    intro p
    dsimp [f, toR, fZ]
    push_cast
    ring
  have hlt : (fZ a : ℝ) < (fZ b : ℝ) := Int.cast_lt.mpr h
  linarith [hscale a, hscale b]

private def pts6 : Fin 6 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (1, 0)

private def walk (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (pts6 ⟨(k + 5) % 6, Nat.mod_lt _ (by decide)⟩,
   pts6 ⟨k % 6, Nat.mod_lt _ (by decide)⟩)

private lemma walk_step6 (r : Fin 6) :
    IsStep 2 f (pts6 (r + 5), pts6 r) (pts6 r, pts6 (r + 1)) := by
  fin_cases r <;> refine ⟨rfl, by decide, by decide, by simp [inBox, pts6], fun d hd h1 h2 hbox => ?_⟩
  all_goals
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (h1 (by decide))
      | exact False.elim (h2 (by decide))
      | (exfalso; simp [inBox, pts6] at hbox; done)
      | exact Or.inl (fZ_lt_iff _ _ (by decide))

private lemma walk_isStep (k : ℕ) : IsStep 2 f (walk k) (walk (k + 1)) := by
  let r : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
  have hwk : walk k = (pts6 (r + 5), pts6 r) := by
    refine Prod.ext (congrArg pts6 (Fin.ext ?_)) rfl
    dsimp [r]
    simp only [Fin.val_add]
    omega
  have hwk1 : walk (k + 1) = (pts6 r, pts6 (r + 1)) := by
    refine Prod.ext (congrArg pts6 (Fin.ext ?_)) (congrArg pts6 (Fin.ext ?_))
    · dsimp [r]; omega
    · dsimp [r]; simp only [Fin.val_add]; omega
  rw [hwk, hwk1]
  exact walk_step6 r

end OMA.P_mo_47849

/-- Disproof of `OMA.S_mo_47849.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro hmain
  rcases hmain 2 OMA.P_mo_47849.f OMA.P_mo_47849.m
    (by norm_num [OMA.P_mo_47849.m])
    OMA.P_mo_47849.f_strictMax
    OMA.P_mo_47849.f_diff
    OMA.P_mo_47849.f_nonvanish
    OMA.P_mo_47849.f_strictConvex
    OMA.P_mo_47849.walk
    (by decide)
    OMA.P_mo_47849.walk_isStep
    0 6 (by decide)
    (by decide) with ⟨i, j, hset, _⟩
  have h00 : (0, 0) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨0, le_refl 0, by decide⟩
  have h21 : (2, 1) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) := by
    rw [← hset]
    exact ⟨3, Nat.zero_le 3, by decide⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h00 h21
  omega
