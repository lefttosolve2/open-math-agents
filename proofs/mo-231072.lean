import OMAStatements.S_mo_231072
import Mathlib

open Complex Matrix
open OMA.S_mo_231072

namespace OMA.P_mo_231072
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem fwd_FE (x₁ x₂ x₃ : A) (c : ℂ)
    (h12 : x₁ * x₂ - x₂ * x₁ = (2 * I) • x₃)
    (hC : x₁ * x₁ + x₂ * x₂ + x₃ * x₃ = c • 1) :
    (x₁ - I • x₂) * (x₁ + I • x₂) = c • 1 - x₃ * x₃ - (2:ℂ) • x₃ := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
    I_mul_I]
  linear_combination (norm := skip) hC + I • h12
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf

theorem fwd_EF (x₁ x₂ x₃ : A) (c : ℂ)
    (h12 : x₁ * x₂ - x₂ * x₁ = (2 * I) • x₃)
    (hC : x₁ * x₁ + x₂ * x₂ + x₃ * x₃ = c • 1) :
    (x₁ + I • x₂) * (x₁ - I • x₂) = c • 1 - x₃ * x₃ + (2:ℂ) • x₃ := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
    I_mul_I]
  linear_combination (norm := skip) hC - I • h12
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf

theorem fwd_3E (x₁ x₂ x₃ : A)
    (h23 : x₂ * x₃ - x₃ * x₂ = (2 * I) • x₁)
    (h31 : x₃ * x₁ - x₁ * x₃ = (2 * I) • x₂) :
    x₃ * (x₁ + I • x₂) - (x₁ + I • x₂) * x₃ = (2:ℂ) • (x₁ + I • x₂) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
    I_mul_I]
  linear_combination (norm := skip) h31 - I • h23
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf

theorem fwd_3F (x₁ x₂ x₃ : A)
    (h23 : x₂ * x₃ - x₃ * x₂ = (2 * I) • x₁)
    (h31 : x₃ * x₁ - x₁ * x₃ = (2 * I) • x₂) :
    x₃ * (x₁ - I • x₂) - (x₁ - I • x₂) * x₃ = (-2:ℂ) • (x₁ - I • x₂) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
    I_mul_I]
  linear_combination (norm := skip) h31 + I • h23
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf

/-- backward: from E F X3 relations to x relations -/
theorem bwd (E F X : A) (c : ℂ)
    (hE : X * E - E * X = (2:ℂ) • E) (hF : X * F - F * X = (-2:ℂ) • F)
    (hEF : E * F - F * E = (4:ℂ) • X)
    (hC : (1/2:ℂ) • (E * F + F * E) + X * X = c • 1) :
    let x₁ := (1/2:ℂ) • (E + F)
    let x₂ := (-I/2) • (E - F)
    x₁ * x₂ - x₂ * x₁ = (2 * I) • X ∧
    x₂ * X - X * x₂ = (2 * I) • x₁ ∧
    X * x₁ - x₁ * X = (2 * I) • x₂ ∧
    x₁ * x₁ + x₂ * x₂ + X * X = c • 1 := by
  intro x₁ x₂
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [x₁, x₂, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      smul_smul, smul_add, smul_sub]
  · linear_combination (norm := module) (I/2) • hEF
  · linear_combination (norm := skip) (I/2) • hE - (I/2) • hF
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf
  · linear_combination (norm := skip) (1/2:ℂ) • hE + (1/2:ℂ) • hF
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf
  · linear_combination (norm := skip) hC
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf


/-- The coefficient `2 sqrt (j (n - j))`. -/
noncomputable def cc (n : ℕ) (j : ℕ) : ℝ := 2 * Real.sqrt ((j:ℝ) * ((n:ℝ) - j))

theorem cc_sq (n j : ℕ) (h : j ≤ n) : cc n j * cc n j = 4 * ((j:ℝ) * ((n:ℝ) - j)) := by
  have h' : (0:ℝ) ≤ (j:ℝ) * ((n:ℝ) - j) := by
    have : (j:ℝ) ≤ n := by exact_mod_cast h
    positivity
  unfold cc
  have := Real.mul_self_sqrt h'
  nlinarith

noncomputable def Em (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => if (k:ℕ) + 1 = l then ((cc n l : ℝ) : ℂ) else 0

noncomputable def Fm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => if (l:ℕ) + 1 = k then ((cc n k : ℝ) : ℂ) else 0

noncomputable def Xm (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k => (((n:ℝ) - 1 - 2 * (k:ℕ) : ℝ) : ℂ)

theorem sum_L1 (n a : ℕ) (g : ℕ → ℂ) :
    ∑ j : Fin n, (if (j:ℕ) = a then g j else 0) = if a < n then g a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = a then g j else 0) n, Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem Fm_eq (n : ℕ) : Fm n = (Em n)ᴴ := by
  ext k l
  simp only [Fm, Em, conjTranspose_apply, of_apply]
  split_ifs <;> simp

theorem Xm_herm (n : ℕ) : (Xm n)ᴴ = Xm n := by
  ext k l
  simp only [Xm, conjTranspose_apply, diagonal_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem EF_apply (n : ℕ) (k l : Fin n) :
    (Em n * Fm n) k l = if k = l then (((4 * (((k:ℕ):ℝ) + 1) * ((n:ℝ) - ((k:ℕ) + 1))) : ℝ) : ℂ)
      else 0 := by
  rw [mul_apply]
  have : ∀ j : Fin n, Em n k j * Fm n j l =
      if (j:ℕ) = (k:ℕ) + 1 then (if (l:ℕ) + 1 = j then ((cc n j * cc n j : ℝ) : ℂ) else 0)
      else 0 := by
    intro j
    simp only [Em, Fm, of_apply]
    split_ifs <;> first | simp_all | omega
  rw [Finset.sum_congr rfl (fun j _ => this j), sum_L1 n ((k:ℕ)+1)
    (fun j => if (l:ℕ) + 1 = j then ((cc n j * cc n j : ℝ) : ℂ) else 0)]
  have hk := k.isLt
  by_cases hkn : (k:ℕ) + 1 < n
  · rw [if_pos hkn]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, if_pos rfl, cc_sq n _ hkn.le]
      push_cast; ring
    · rw [if_neg, if_neg hkl]
      intro h; apply hkl; ext; omega
  · rw [if_neg hkn]
    have : (k:ℕ) + 1 = n := by omega
    have hn : (n:ℝ) = ((k:ℕ):ℝ) + 1 := by exact_mod_cast this.symm
    split_ifs
    · rw [hn]; push_cast; ring
    · rfl

theorem FE_apply (n : ℕ) (k l : Fin n) :
    (Fm n * Em n) k l = if k = l then (((4 * ((k:ℕ):ℝ) * ((n:ℝ) - (k:ℕ))) : ℝ) : ℂ)
      else 0 := by
  rw [mul_apply]
  rcases Nat.eq_zero_or_eq_succ_pred (k:ℕ) with hk0 | hk0
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> simp [hk0]
    · intro j _
      simp only [Em, Fm, of_apply]
      rw [if_neg (by omega), zero_mul]
  · set p := (k:ℕ).pred
    have : ∀ j : Fin n, Fm n k j * Em n j l =
        if (j:ℕ) = p then (if (l:ℕ) = (k:ℕ) then ((cc n k * cc n k : ℝ) : ℂ) else 0)
        else 0 := by
      intro j
      simp only [Em, Fm, of_apply]
      split_ifs with h1 h2 h3 h4 h5 h6 <;> first | simp_all | omega
    rw [Finset.sum_congr rfl (fun j _ => this j), sum_L1 n p
      (fun _ => if (l:ℕ) = (k:ℕ) then ((cc n k * cc n k : ℝ) : ℂ) else 0)]
    have hk := k.isLt
    rw [if_pos (by omega)]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, if_pos rfl, cc_sq n _ hk.le]
      push_cast; ring
    · rw [if_neg, if_neg hkl]
      intro h; apply hkl; ext; omega

theorem XE (n : ℕ) : Xm n * Em n - Em n * Xm n = (2:ℂ) • Em n := by
  ext k l
  simp only [Xm, Em, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs with h
  · push_cast
    have : ((l:ℕ):ℂ) = (k:ℕ) + 1 := by rw [← h]; push_cast; ring
    rw [this]; ring
  · simp

theorem XF (n : ℕ) : Xm n * Fm n - Fm n * Xm n = (-2:ℂ) • Fm n := by
  ext k l
  simp only [Xm, Fm, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs with h
  · push_cast
    have : ((k:ℕ):ℂ) = (l:ℕ) + 1 := by rw [← h]; push_cast; ring
    rw [this]; ring
  · simp

theorem EFc (n : ℕ) : Em n * Fm n - Fm n * Em n = (4:ℂ) • Xm n := by
  ext k l
  rw [Matrix.sub_apply, EF_apply, FE_apply, Matrix.smul_apply, Xm, diagonal_apply]
  split_ifs <;> simp; push_cast; ring

theorem Cas (n : ℕ) : (1/2:ℂ) • (Em n * Fm n + Fm n * Em n) + Xm n * Xm n
    = (((n:ℝ)^2 - 1 : ℝ) : ℂ) • 1 := by
  ext k l
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, EF_apply, FE_apply, Xm, diagonal_mul_diagonal,
    diagonal_apply, Matrix.smul_apply, one_apply]
  split_ifs <;> simp; push_cast; ring


/-- A commutator relation `[x, y] = t y` with `‖t‖ > 2 ‖x‖` forces `y = 0`. -/
theorem comm_zero {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (x y : B) (t : ℂ)
    (h : x * y - y * x = t • y) (ht : 2 * ‖x‖ < ‖t‖) : y = 0 := by
  by_contra hy
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : ‖t‖ * ‖y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
    rw [← norm_smul, ← h]
    calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖x‖ * ‖y‖ := by ring
  nlinarith

/-- Powers of an eigen-shift element. -/
theorem pow_comm (x y : A) (t : ℂ) (h : x * y - y * x = t • y) (k : ℕ) :
    x * y ^ k - y ^ k * x = ((k:ℂ) * t) • y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x * y ^ (k+1) - y ^ (k+1) * x = (x * y ^ k - y ^ k * x) * y + y ^ k * (x * y - y * x) := by
      rw [pow_succ]; noncomm_ring
    rw [e, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1; push_cast; ring

/-- A bounded shift element is nilpotent. -/
theorem eventually_zero {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (x y : B) (t : ℂ)
    (ht : t ≠ 0) (h : x * y - y * x = t • y) : ∃ k : ℕ, y ^ k = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖x‖ / ‖t‖)
  refine ⟨k, comm_zero x (y ^ k) _ (pow_comm x y t h k) ?_⟩
  have := norm_pos_iff.mpr ht
  rw [div_lt_iff₀ this] at hk
  rw [norm_mul, Complex.norm_natCast]
  linarith

/-- Forward direction: a representation on a nonzero Hilbert space forces `R` to be a
natural number. -/
theorem fwd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (R : ℝ) (hR : 0 < R) (x₁ x₂ x₃ : H →L[ℂ] H)
    (h : SphereRelations R x₁ x₂ x₃) : ∃ n : ℕ, R = n := by
  classical
  obtain ⟨_, _, _, h12, h23, h31, hC⟩ := h
  have hC' : x₁ * x₁ + x₂ * x₂ + x₃ * x₃ = ((R ^ 2 - 1 : ℝ) : ℂ) • 1 := by
    simpa [sq] using hC
  have hFE := fwd_FE x₁ x₂ x₃ _ h12 hC'
  have hEF := fwd_EF x₁ x₂ x₃ _ h12 hC'
  have h3E := fwd_3E x₁ x₂ x₃ h23 h31
  have h3F := fwd_3F x₁ x₂ x₃ h23 h31
  set E := x₁ + I • x₂ with hEdef
  set F := x₁ - I • x₂ with hFdef
  set c : ℂ := ((R ^ 2 - 1 : ℝ) : ℂ) with hcdef
  -- E is nilpotent
  have hex : ∃ k : ℕ, E ^ k = 0 := eventually_zero x₃ E 2 two_ne_zero h3E
  have hm : E ^ (Nat.find hex) = 0 := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hm; exact one_ne_zero hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hEj : E ^ j ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨v, hv⟩ : ∃ v, (E ^ j) v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hEj (ContinuousLinearMap.ext hc)
  have hEw0 : E ((E ^ j) v) = 0 := by
    have : (E ^ (j+1)) v = 0 := by rw [hj] at hm; rw [hm]; rfl
    rw [pow_succ'] at this; exact this
  set w0 := (E ^ j) v
  have hFEw0 : (F * E) w0 = 0 := by rw [mul_apply_eq_comp, hEw0, map_zero]
  rw [hFE] at hFEw0
  simp only [_root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, mul_apply_eq_comp] at hFEw0
  have hEx3 : E (x₃ w0) = 0 := by
    have := congrArg (fun T => T w0) h3E
    simp only [_root_.sub_apply, _root_.smul_apply,
      mul_apply_eq_comp, hEw0, map_zero, smul_zero, zero_sub, neg_eq_zero] at this
    exact this
  -- an eigenvector of x₃ in the kernel of E
  have key : ∃ w : H, w ≠ 0 ∧ E w = 0 ∧ ∃ a : ℂ, x₃ w = a • w := by
    by_cases hw1 : x₃ w0 + ((1 + R : ℝ) : ℂ) • w0 = 0
    · refine ⟨w0, hv, hEw0, -((1 + R : ℝ) : ℂ), ?_⟩
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hw1
    · refine ⟨_, hw1, ?_, ((R - 1 : ℝ) : ℂ), ?_⟩
      · rw [map_add, map_smul, hEw0, hEx3, smul_zero, add_zero]
      · rw [map_add, map_smul]
        rw [hcdef] at hFEw0
        linear_combination (norm := skip) (-1 : ℂ) • hFEw0
        match_scalars <;> push_cast <;> ring
  obtain ⟨w, hw, hEw, a, haw⟩ := key
  have hca : c = a ^ 2 + 2 * a := by
    have h1 : (F * E) w = 0 := by rw [mul_apply_eq_comp, hEw, map_zero]
    rw [hFE] at h1
    simp only [_root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, mul_apply_eq_comp, haw, map_smul] at h1
    have h2 : (c - a ^ 2 - 2 * a) • w = 0 := by
      rw [← h1]; simp only [smul_smul]; module
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hw
  -- F chain
  obtain ⟨k', hk'⟩ := eventually_zero x₃ F (-2) (by norm_num) h3F
  have hex' : ∃ k : ℕ, (F ^ k) w = 0 := ⟨k', by rw [hk']; rfl⟩
  have hm' : (F ^ (Nat.find hex')) w = 0 := Nat.find_spec hex'
  have hm0' : Nat.find hex' ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hm'; exact hw hm'
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0'
  have hu : (F ^ i) w ≠ 0 := Nat.find_min hex' (by omega)
  have hFu : F ((F ^ i) w) = 0 := by
    have : (F ^ (i+1)) w = 0 := by rw [hi] at hm'; exact hm'
    rw [pow_succ'] at this; exact this
  have hxu : x₃ ((F ^ i) w) = (a - 2 * i) • (F ^ i) w := by
    have := congrArg (fun T => T w) (pow_comm x₃ F (-2) h3F i)
    simp only [_root_.sub_apply, _root_.smul_apply,
      mul_apply_eq_comp, haw, map_smul] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this]; module
  set u := (F ^ i) w
  have hcb : c = (a - 2 * i) ^ 2 - 2 * (a - 2 * i) := by
    have h1 : (E * F) u = 0 := by rw [mul_apply_eq_comp, hFu, map_zero]
    rw [hEF] at h1
    simp only [_root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, one_apply_eq_self,
      mul_apply_eq_comp, hxu, map_smul] at h1
    have h2 : (c - (a - 2 * i) ^ 2 + 2 * (a - 2 * i)) • u = 0 := by
      rw [← h1]; simp only [smul_smul]; module
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 hu
  have hai : a = i := by
    have h4 : (4 * ((i:ℂ) + 1)) * (a - i) = 0 := by linear_combination hcb - hca
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exfalso
      have : (4 * ((i:ℝ) + 1)) = 0 := by exact_mod_cast h5
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    · linear_combination h5
  rw [hai, hcdef] at hca
  have hR2 : R ^ 2 - 1 = (i:ℝ) ^ 2 + 2 * i := by exact_mod_cast hca
  refine ⟨i + 1, ?_⟩
  push_cast
  have : (0:ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith [sq_nonneg (R - (i + 1)), sq_nonneg (R + (i + 1))]

/-- Backward direction: the spin representation of dimension `n`. -/
theorem bwd_rep (n : ℕ) (hn : 0 < n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (x₁ x₂ x₃ : H →L[ℂ] H),
      SphereRelations (n : ℝ) x₁ x₂ x₃ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hE' : φ (Xm n) * φ (Em n) - φ (Em n) * φ (Xm n) = (2:ℂ) • φ (Em n) := by
    rw [← map_mul, ← map_mul, ← map_sub, XE, map_smul]
  have hF' : φ (Xm n) * φ (Fm n) - φ (Fm n) * φ (Xm n) = (-2:ℂ) • φ (Fm n) := by
    rw [← map_mul, ← map_mul, ← map_sub, XF, map_smul]
  have hEF' : φ (Em n) * φ (Fm n) - φ (Fm n) * φ (Em n) = (4:ℂ) • φ (Xm n) := by
    rw [← map_mul, ← map_mul, ← map_sub, EFc, map_smul]
  have hC' : (1/2:ℂ) • (φ (Em n) * φ (Fm n) + φ (Fm n) * φ (Em n)) + φ (Xm n) * φ (Xm n)
      = (((n:ℝ) ^ 2 - 1 : ℝ) : ℂ) • 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_smul, ← map_add, Cas, map_smul,
      map_one]
  obtain ⟨r1, r2, r3, r4⟩ := bwd _ _ _ _ hE' hF' hEF' hC'
  have hsE : star (φ (Em n)) = φ (Fm n) := by
    rw [← map_star, Matrix.star_eq_conjTranspose, Fm_eq]
  have hsF : star (φ (Fm n)) = φ (Em n) := by
    rw [← hsE, star_star]
  have hsX : star (φ (Xm n)) = φ (Xm n) := by
    rw [← map_star, Matrix.star_eq_conjTranspose, Xm_herm]
  refine ⟨EuclideanSpace ℂ (Fin n), inferInstance, inferInstance, inferInstance, inferInstance,
    (1/2:ℂ) • (φ (Em n) + φ (Fm n)), (-I/2) • (φ (Em n) - φ (Fm n)), φ (Xm n),
    ?_, ?_, hsX, r1, r2, r3, ?_⟩
  · show star _ = _
    rw [star_smul, star_add, hsE, hsF, add_comm]
    congr 1
    simp
  · show star _ = _
    rw [star_smul, star_sub, hsE, hsF]
    have : star (-I/2) = I/2 := by simp
    rw [this]
    module
  · rw [sq, sq, sq]; exact r4

end OMA.P_mo_231072

theorem OMA.solution : type_of% @OMA.S_mo_231072.main := by
  intro R hR
  constructor
  · rintro ⟨H, _, _, _, _, x₁, x₂, x₃, h⟩
    exact OMA.P_mo_231072.fwd R hR x₁ x₂ x₃ h
  · rintro ⟨n, rfl⟩
    have : 0 < n := by exact_mod_cast hR
    exact OMA.P_mo_231072.bwd_rep n this
