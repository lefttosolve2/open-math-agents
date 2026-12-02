import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Perturbed conic square core with `2a - 1` independent normal lines

Perturbing a single entry `y (0, inr 0) (some 1) := 1` of the `LastSliceTwo` conic construction
yields `2a - 1` marked points with pairwise non-collinear row factors and linearly independent
normal lines for every `a ≥ 4`.
-/

namespace OMA.PerturbedConicH3

/-- A real lacunary polynomial with strictly increasing exponents that vanishes at
`n` strictly increasing positive real numbers must have all coefficients zero. -/
private lemma q12 :
    ∀ (n : ℕ) (d : Fin n → ℕ) (_hd : StrictMono d)
      (xs : Fin n → ℝ) (_hxs : StrictMono xs) (_hpos : ∀ i, 0 < xs i)
      (c : Fin n → ℝ),
      (∀ i : Fin n, (∑ j : Fin n, c j * (xs i) ^ (d j)) = 0) →
      c = 0
  | 0, _, _, _, _, _, _, _ => by
      funext j; exact j.elim0
  | n + 1, d, hd, xs, hxs, q55, c, hvan => by
      let f : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), c j * t ^ (d j - d 0)
      have q34 : ∀ i : Fin (n + 1), f (xs i) = 0 := by
        intro i
        have q73 : (xs i) ^ (d 0) * f (xs i) = 0 := by
          dsimp only [f]
          rw [Finset.mul_sum]
          have q37 : ∀ j : Fin (n + 1),
              (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) = c j * (xs i) ^ (d j) := by
            intro j
            have hle : d 0 ≤ d j := hd.monotone (Fin.zero_le j)
            rw [show (xs i) ^ (d 0) * (c j * (xs i) ^ (d j - d 0)) =
              c j * ((xs i) ^ (d 0) * (xs i) ^ (d j - d 0)) by ring, ← pow_add,
              Nat.add_sub_of_le hle]
          simp_rw [q37]
          exact hvan i
        exact (mul_eq_zero.mp q73).resolve_left (pow_ne_zero _ (ne_of_gt (q55 i)))
      let df : ℝ → ℝ := fun t =>
        ∑ k : Fin n, ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ * t ^ (d k.succ - d 0 - 1)
      have q46 : ∀ t : ℝ, HasDerivAt f (df t) t := by
        intro t
        have q44 : HasDerivAt f
            (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) t := by
          dsimp only [f]
          simpa using HasDerivAt.fun_sum (u := Finset.univ)
            (fun j _ => (hasDerivAt_pow (d j - d 0) t).const_mul (c j))
        have hEq : (∑ j : Fin (n + 1), c j * (((d j - d 0 : ℕ) : ℝ) * t ^ (d j - d 0 - 1))) = df t := by
          rw [Fin.sum_univ_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add, df]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rwa [hEq] at q44
      have q64 : ∀ i : Fin n, ∃ y : ℝ, xs i.castSucc < y ∧ y < xs i.succ ∧ df y = 0 := by
        intro i
        have hlt : xs i.castSucc < xs i.succ := hxs Fin.castSucc_lt_succ
        have q86 : ContinuousOn f (Set.Icc (xs i.castSucc) (xs i.succ)) :=
          (fun t _ => (q46 t).continuousAt.continuousWithinAt)
        have q53 : ∀ t ∈ Set.Ioo (xs i.castSucc) (xs i.succ), HasDerivAt f (df t) t :=
          fun t _ => q46 t
        obtain ⟨y, hy_mem, hy_zero⟩ :=
          exists_hasDerivAt_eq_zero hlt q86 ((q34 i.castSucc).trans (q34 i.succ).symm) q53
        exact ⟨y, hy_mem.1, hy_mem.2, hy_zero⟩
      choose ys hys_lo hys_hi hys_zero using q64
      let d' : Fin n → ℕ := fun k => d k.succ - d 0 - 1
      have hd' : StrictMono d' := by
        intro a b hab
        dsimp only [d']
        have h0a : d 0 < d a.succ := hd (Fin.succ_pos a)
        have hab' : d a.succ < d b.succ := hd (Fin.succ_lt_succ_iff.mpr hab)
        omega
      have q41 : StrictMono ys := by
        intro a b hab
        have hle : xs a.succ ≤ xs b.castSucc :=
          hxs.monotone (Fin.succ_le_castSucc_iff.mpr hab)
        linarith [hys_hi a, hys_lo b]
      have q50 : ∀ i : Fin n, 0 < ys i := fun i => lt_trans (q55 i.castSucc) (hys_lo i)
      let c' : Fin n → ℝ := fun k => ((d k.succ - d 0 : ℕ) : ℝ) * c k.succ
      have hc' : c' = 0 := q12 n d' hd' ys q41 q50 c' hys_zero
      have q58 : ∀ k : Fin n, c k.succ = 0 := by
        intro k
        have hk := congrFun hc' k
        dsimp only [c', Pi.zero_apply] at hk
        have q66 : (0 : ℝ) < ((d k.succ - d 0 : ℕ) : ℝ) := by
          have h0k : d 0 < d k.succ := hd (Fin.succ_pos k)
          exact_mod_cast (show 0 < d k.succ - d 0 by omega)
        exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt q66)
      have hc0 : c 0 = 0 := by
        have h0 := q34 0
        dsimp only [f] at h0
        rw [Fin.sum_univ_succ] at h0
        simp only [Nat.sub_self, pow_zero, mul_one, q58, zero_mul, Finset.sum_const_zero,
          add_zero] at h0
        exact h0
      funext j
      refine Fin.cases hc0 q58 j

/-- Column-space version over `ℂ` for any real generalized Vandermonde matrix with
strictly increasing exponents and strictly increasing positive real nodes. -/
private lemma q13 {n : ℕ} (d : Fin n → ℕ) (hd : StrictMono d)
    (xs : Fin n → ℝ) (hxs : StrictMono xs) (q55 : ∀ i, 0 < xs i)
    (q : Fin n → ℂ)
    (hvan : ∀ r : Fin n, (∑ k : Fin n, q k * (xs k : ℂ) ^ (d r)) = 0) :
    q = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun r k => (xs k) ^ (d r))
  have q97 : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    apply q12 n d hd xs hxs q55 c
    intro i
    have hi := congrFun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hi
    simpa only [mul_comm] using hi
  have q68 : M.transpose.det ≠ 0 := by
    intro h0
    have q96 : ¬ LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
      intro hbot
      have q98 : Function.Injective (Matrix.mulVecLin M.transpose) :=
        LinearMap.ker_eq_bot.mp hbot
      have q77 : IsUnit M.transpose := Matrix.mulVec_injective_iff_isUnit.mp q98
      exact (Matrix.isUnit_iff_isUnit_det M.transpose).mp q77 |>.ne_zero h0
    exact q96 q97
  have hdet : M.det ≠ 0 := by rwa [Matrix.det_transpose] at q68
  let MC : Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix M
  have q85 : MC.det ≠ 0 := by
    dsimp only [MC]
    rw [← RingHom.map_det Complex.ofRealHom M]
    exact Complex.ofReal_ne_zero.mpr hdet
  have q73 : MC.mulVec q = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, MC, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Pi.zero_apply]
    simpa only [mul_comm] using hvan r
  have q61 : IsUnit MC := (Matrix.isUnit_iff_isUnit_det MC).mpr (isUnit_iff_ne_zero.mpr q85)
  have q83 : Function.Injective MC.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr q61
  exact q83 (q73.trans (Matrix.mulVec_zero MC).symm)

section Model

private abbrev B (A : ℕ) : ℕ := A + 2
private abbrev Row (A : ℕ) := Fin 3 ⊕ Fin A
private abbrev Col (A : ℕ) := Option (Fin (B A))
private abbrev Pts (A : ℕ) := Fin (B A) × (Fin 2 ⊕ Fin A)
private abbrev q60 (A : ℕ) := Fin (B A) ⊕ Fin (B A) ⊕ Unit

private def q1 (A : ℕ) : Fin (B A) := ⟨0, by unfold B; omega⟩
private def q14 (A : ℕ) : Fin (B A) := ⟨1, by unfold B; omega⟩
private def q2 {A : ℕ} (hA : 1 ≤ A) : Fin A := ⟨0, by omega⟩

private def lam (A : ℕ) : Fin 2 ⊕ Fin A → ℂ :=
  Sum.elim (fun v => if v = 0 then 1 else 0) (fun _ => 2)

private def q16 (A : ℕ) (p : Pts A) : Row A → ℂ :=
  match p.2 with
  | .inl v => Sum.elim (if v = 0 then ![1, (p.1.val : ℂ), (p.1.val : ℂ) ^ 2] else ![0, 1, 2 * (p.1.val : ℂ)]) 0
  | .inr l => Sum.elim ![0, 0, -((p.1.val : ℂ) ^ (l.val + 3))] (fun u => if u = l then 1 else 0)

private def q25 {A : ℕ} (hA : 1 ≤ A) (p : Pts A) : Col A → ℂ
  | none => lam A p.2
  | some j =>
      if j = p.1 then 1
      else if p = (q1 A, .inr (q2 hA)) ∧ j = q14 A then 1
      else 0

private def q7 {A : ℕ} (hA : 1 ≤ A) : q60 A ↪ Pts A where
  toFun
    | .inl i => (i, .inl 0)
    | .inr (.inl i) => (i, .inl 1)
    | .inr (.inr ()) => (q1 A, .inr (q2 hA))
  inj' := by
    rintro (i | i | u) (j | j | v) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact ((zero_ne_one : (0 : Fin 2) ≠ 1) (Sum.inl.inj (congrArg Prod.snd h))).elim
    · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
    · exact ((one_ne_zero : (1 : Fin 2) ≠ 0) (Sum.inl.inj (congrArg Prod.snd h))).elim
    · exact congrArg (fun k => Sum.inr (Sum.inl k)) (congrArg Prod.fst h)
    · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
    · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
    · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
    · cases u; cases v; rfl

private lemma q5 {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (q1 A, .inr (q2 hA))) (w : Col A → ℂ) :
    (∑ k, q25 hA p k * w k) = lam A p.2 * w none + w (some p.1) := by
  rw [Fintype.sum_option]
  simp only [q25, hp, false_and, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma q11 {A : ℕ} (hA : 1 ≤ A) (w : Col A → ℂ) :
    (∑ k, q25 hA (q1 A, .inr (q2 hA)) k * w k) =
      2 * w none + w (some (q1 A)) + w (some (q14 A)) := by
  rw [Fintype.sum_option]
  have hne : q14 A ≠ q1 A := by
    intro h; have := congrArg Fin.val h; simp [q14, q1] at this
  have q44 : (∑ j : Fin (B A), q25 hA (q1 A, .inr (q2 hA)) (some j) * w (some j)) =
      w (some (q1 A)) + w (some (q14 A)) := by
    have q38 : ∀ j : Fin (B A),
        q25 hA (q1 A, .inr (q2 hA)) (some j) * w (some j) =
          (if j = q1 A then w (some j) else 0) + (if j = q14 A then w (some j) else 0) := by
      intro j
      dsimp only [q25]
      by_cases h0 : j = q1 A
      · subst h0; simp [hne.symm]
      · by_cases h1 : j = q14 A
        · subst h1; simp [hne]
        · simp [h0, h1]
    simp_rw [q38]
    simp [Finset.sum_add_distrib]
  rw [q44]
  simp only [q25, lam, Sum.elim_inr]
  ring

private lemma q6 {A : ℕ} (hA : 1 ≤ A) (p : Pts A)
    (hp : p ≠ (q1 A, .inr (q2 hA))) (H : Row A × Col A → ℂ) :
    (∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij) =
      ∑ u, q16 A p u * (lam A p.2 * H (u, none) + H (u, some p.1)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← q5 hA p hp (fun k => H (u, k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma q19 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ) :
    (∑ ij, (q16 A (q1 A, .inr (q2 hA)) ij.1 *
        q25 hA (q1 A, .inr (q2 hA)) ij.2) * H ij) =
      2 * H (.inr (q2 hA), none) + H (.inr (q2 hA), some (q1 A)) +
        H (.inr (q2 hA), some (q14 A)) := by
  rw [Fintype.sum_prod_type]
  have q67 : ∀ u : Row A,
      (∑ k, (q16 A (q1 A, .inr (q2 hA)) u *
          q25 hA (q1 A, .inr (q2 hA)) k) * H (u, k)) =
        q16 A (q1 A, .inr (q2 hA)) u *
          (2 * H (u, none) + H (u, some (q1 A)) + H (u, some (q14 A))) := by
    intro u
    rw [← q11 hA (fun k => H (u, k)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [q67]
  rw [Fintype.sum_sum_type]
  have q80 : (∑ k : Fin 3, q16 A (q1 A, .inr (q2 hA)) (.inl k) *
      (2 * H (.inl k, none) + H (.inl k, some (q1 A)) + H (.inl k, some (q14 A)))) = 0 := by
    simp [Fin.sum_univ_three, q16, q1]
  have q65 : (∑ u : Fin A, q16 A (q1 A, .inr (q2 hA)) (.inr u) *
      (2 * H (.inr u, none) + H (.inr u, some (q1 A)) + H (.inr u, some (q14 A)))) =
      2 * H (.inr (q2 hA), none) + H (.inr (q2 hA), some (q1 A)) +
        H (.inr (q2 hA), some (q14 A)) := by
    simp [q16, ite_mul]
  rw [q80, zero_add, q65]

private lemma q23 {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, q16 A (j, .inl 0) u * w u) =
      w (.inl 0) + (j.val : ℂ) * w (.inl 1) + (j.val : ℂ) ^ 2 * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q16, Matrix.cons_val_two]

private lemma q17 {A : ℕ} (j : Fin (B A)) (w : Row A → ℂ) :
    (∑ u, q16 A (j, .inl 1) u * w u) =
      w (.inl 1) + 2 * (j.val : ℂ) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q16, Matrix.cons_val_two]

private lemma q24 {A : ℕ} (j : Fin (B A)) (l : Fin A) (w : Row A → ℂ) :
    (∑ u, q16 A (j, .inr l) u * w u) =
      w (.inr l) - (j.val : ℂ) ^ (l.val + 3) * w (.inl 2) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, q16, Matrix.cons_val_two, ite_mul,
    Finset.sum_ite_eq']
  ring

private lemma q15 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    (H (.inl 0, none) + H (.inl 0, some j)) +
      (j.val : ℂ) * (H (.inl 1, none) + H (.inl 1, some j)) +
      (j.val : ℂ) ^ 2 * (H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  apply (q23 j (fun u => H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inl, if_true, one_mul] using
    (q6 hA (j, .inl 0) hp H).symm.trans (prod (j, .inl 0))

private lemma q10 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0) (j : Fin (B A)) :
    H (.inl 1, some j) + 2 * (j.val : ℂ) * H (.inl 2, some j) = 0 := by
  have hp : (j, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  apply (q17 j (fun u => H (u, some j))).symm.trans
  simpa [lam] using (q6 hA (j, .inl 1) hp H).symm.trans (prod (j, .inl 1))

private lemma q8 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (j : Fin (B A)) (l : Fin A) (hne : ¬(j = q1 A ∧ l = q2 hA)) :
    (2 * H (.inr l, none) + H (.inr l, some j)) -
      (j.val : ℂ) ^ (l.val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
  have hp : (j, (.inr l : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h
    exact hne ⟨congrArg Prod.fst h, Sum.inr.inj (congrArg Prod.snd h)⟩
  apply (q24 j l (fun u => 2 * H (u, none) + H (u, some j))).symm.trans
  simpa only [lam, Sum.elim_inr] using
    (q6 hA (j, .inr l) hp H).symm.trans (prod (j, .inr l))

private lemma q21 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0) :
    2 * H (.inr (q2 hA), none) + H (.inr (q2 hA), some (q1 A)) +
      H (.inr (q2 hA), some (q14 A)) = 0 :=
  (q19 hA H).symm.trans (prod (q1 A, .inr (q2 hA)))

private lemma q4 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (q20 : ∀ u, H (u, none) = 0) (htwo : ∀ j, H (.inl 2, some j) = 0) :
    H = 0 := by
  have h1 (j : Fin (B A)) : H (.inl 1, some j) = 0 := by
    have hs := q10 hA H prod j
    rw [htwo j] at hs; linear_combination hs
  have h0 (j : Fin (B A)) : H (.inl 0, some j) = 0 := by
    have ha := q15 hA H prod j
    rw [q20 (.inl 0), q20 (.inl 1), q20 (.inl 2), h1 j, htwo j] at ha
    linear_combination ha
  have q26 : q14 A ≠ q1 A := by
    intro h; have := congrArg Fin.val h; simp [q14, q1] at this
  have q59 (j : Fin (B A)) (l : Fin A) (hne : ¬(j = q1 A ∧ l = q2 hA)) :
      H (.inr l, some j) = 0 := by
    have he := q8 hA H prod j l hne
    rw [q20 (.inr l), q20 (.inl 2), htwo j] at he
    linear_combination he
  have h00 : H (.inr (q2 hA), some (q1 A)) = 0 := by
    have he := q21 hA H prod
    have h10 := q59 (q14 A) (q2 hA) (fun h => q26 h.1)
    rw [q20 (.inr (q2 hA)), h10] at he
    linear_combination he
  funext ⟨u, k⟩
  cases k with
  | none => exact q20 u
  | some j =>
      rcases u with r | l
      · fin_cases r
        · exact h0 j
        · exact h1 j
        · exact htwo j
      · by_cases hjl : j = q1 A ∧ l = q2 hA
        · rcases hjl with ⟨rfl, rfl⟩; exact h00
        · exact q59 j l hjl

private lemma q33 {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q25 hA (i, .inl 0) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q16 A (i, .inl 0) u * H (u, k) = 0) :
    let s := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = if i = j then -s else s) ∧ (s = 0 → H = 0) := by
  intro s
  let I : ℂ := i.val
  have hp : (i, (.inl 0 : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have q3 (u : Row A) : H (u, none) + H (u, some i) = 0 := by
    have h := (q5 hA (i, .inl 0) hp (fun k => H (u, k))).symm.trans (row u)
    simpa only [lam, Sum.elim_inl, if_true, one_mul] using h
  have q91 (k : Col A) : H (.inl 0, k) + I * H (.inl 1, k) + I ^ 2 * H (.inl 2, k) = 0 :=
    (q23 i (fun u => H (u, k))).symm.trans (col k)
  have q30 : H (.inl 1, none) + 2 * I * s = 0 := by
    linear_combination q3 (.inl 1) + 2 * I * q3 (.inl 2) - q10 hA H prod i
  have q36 : H (.inl 1, none) = -2 * I * s := by linear_combination q30
  have q40 : H (.inl 0, none) = I ^ 2 * s := by
    linear_combination q91 none - I * q30
  have q92 (j : Fin (B A)) : H (.inl 1, some j) = -2 * (j.val : ℂ) * H (.inl 2, some j) := by
    linear_combination q10 hA H prod j
  have q93 (j : Fin (B A)) : H (.inl 0, some j) = (j.val : ℂ) ^ 2 * H (.inl 2, some j) -
      (H (.inl 0, none) + (j.val : ℂ) * H (.inl 1, none) + (j.val : ℂ) ^ 2 * s) := by
    linear_combination q15 hA H prod j - (j.val : ℂ) * q10 hA H prod j
  have q18 (j : Fin (B A)) : H (.inl 2, some j) = if i = j then -s else s := by
    by_cases h : i = j
    · subst j; rw [if_pos rfl]; linear_combination q3 (.inl 2)
    · rw [if_neg h]
      have q76 : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have q75 : ((j.val : ℂ) - I) ^ 2 * (s - H (.inl 2, some j)) = 0 := by
        have hy := q91 (some j)
        rw [q93, q92, q40, q36] at hy
        linear_combination -hy
      exact (sub_eq_zero.mp ((mul_eq_zero.mp q75).resolve_left
        (pow_ne_zero _ (sub_ne_zero.mpr q76)))).symm
  refine ⟨q18, fun hs => ?_⟩
  apply q4 hA H prod
  · intro u
    rcases u with r | l
    · fin_cases r
      · change H (.inl (0 : Fin 3), none) = 0; rw [q40, hs, mul_zero]
      · change H (.inl (1 : Fin 3), none) = 0; rw [q36, hs, mul_zero]
      · exact hs
    · by_cases hil : i = q1 A ∧ l = q2 hA
      · rcases hil with ⟨rfl, rfl⟩
        have q26 : q14 A ≠ q1 A := by
          intro h; have := congrArg Fin.val h; simp [q14, q1] at this
        have q95 := q3 (.inr (q2 hA))
        have he1 := q8 hA H prod (q14 A) (q2 hA) (fun h => q26 h.1)
        have he0 := q21 hA H prod
        have hs1 : H (.inl 2, some (q14 A)) = 0 := by
          rw [q18 (q14 A), if_neg q26.symm, hs]
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs', hs1] at he1
        linear_combination he1 - he0 + q95
      · have he := q8 hA H prod i l hil
        have q63 := q3 (.inr l)
        have q45 := q3 (.inl 2)
        have hs' : H (.inl 2, none) = 0 := hs
        rw [hs'] at he q45
        linear_combination he - q63 + (i.val : ℂ) ^ (l.val + 3) * q45
  · intro j
    rw [q18 j, hs, neg_zero, ite_self]

private lemma q28 {A : ℕ} (hA : 1 ≤ A) (i : Fin (B A)) (hi : i ≠ q1 A)
    (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q25 hA (i, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q16 A (i, .inl 1) u * H (u, k) = 0) :
    let q := H (.inl 2, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (H (.inl 1, none) = -2 * (i.val : ℂ) * q) ∧
    (H (.inl 2, none) = q) ∧
    (∀ l : Fin A, H (.inr l, none) = (i.val : ℂ) ^ (l.val + 3) * q) ∧
    (q = 0 → H = 0) := by
  intro q
  let I : ℂ := i.val
  have hp : (i, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have q3 (u : Row A) : H (u, some i) = 0 := by
    have h := (q5 hA (i, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have q56 (k : Col A) : H (.inl 1, k) + 2 * I * H (.inl 2, k) = 0 :=
    (q17 i (fun u => H (u, k))).symm.trans (col k)
  have q36 : H (.inl 1, none) = -2 * I * q := by linear_combination q56 none
  have q40 : H (.inl 0, none) = I ^ 2 * q := by
    have ha := q15 hA H prod i
    rw [q3 (.inl 0), q3 (.inl 1), q3 (.inl 2)] at ha
    linear_combination ha - I * q56 none
  have q18 (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : i = j
    · subst j; exact q3 (.inl 2)
    · have q76 : (j.val : ℂ) ≠ I := by
        intro eq; apply h; apply Fin.ext; dsimp only [I] at eq; exact_mod_cast eq.symm
      have q75 : (2 * (I - (j.val : ℂ))) * H (.inl 2, some j) = 0 := by
        linear_combination q56 (some j) - q10 hA H prod j
      exact (mul_eq_zero.mp q75).resolve_left
        (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm q76)))
  have q31 (l : Fin A) : H (.inr l, none) = I ^ (l.val + 3) * q := by
    have he := q8 hA H prod i l (fun h => hi h.1)
    rw [q3 (.inr l), q3 (.inl 2)] at he
    linear_combination he / 2
  refine ⟨q18, q36, rfl, q31, fun hq => ?_⟩
  apply q4 hA H prod _ q18
  intro u
  rcases u with r | l
  · fin_cases r
    · change H (.inl (0 : Fin 3), none) = 0; rw [q40, hq, mul_zero]
    · change H (.inl (1 : Fin 3), none) = 0; rw [q36, hq, mul_zero]
    · exact hq
  · rw [q31 l, hq, mul_zero]

private lemma q22 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q25 hA (q1 A, .inl 1) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q16 A (q1 A, .inl 1) u * H (u, k) = 0) :
    let q0 := H (.inr (q2 hA), none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inr (q2 hA) then q0 else 0) ∧
    (q0 = 0 → H = 0) := by
  intro q0
  have hp : (q1 A, (.inl 1 : Fin 2 ⊕ Fin A)) ≠ (q1 A, .inr (q2 hA)) := by
    intro h; exact Sum.inl_ne_inr (congrArg Prod.snd h)
  have q3 (u : Row A) : H (u, some (q1 A)) = 0 := by
    have h := (q5 hA (q1 A, .inl 1) hp (fun k => H (u, k))).symm.trans (row u)
    simpa [lam] using h
  have q56 (k : Col A) : H (.inl 1, k) = 0 := by
    have h := (q17 (q1 A) (fun u => H (u, k))).symm.trans (col k)
    simpa [q1] using h
  have q18 (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases h : j = q1 A
    · subst h; exact q3 (.inl 2)
    · have hne : (j.val : ℂ) ≠ 0 := by
        intro eq; apply h; apply Fin.ext
        have : j.val = 0 := by exact_mod_cast eq
        simpa [q1] using this
      have hs := q10 hA H prod j
      rw [q56 (some j), zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) hne)
  have q47 : H (.inl 2, none) = 0 := by
    have q26 : q14 A ≠ q1 A := by
      intro h; have := congrArg Fin.val h; simp [q14, q1] at this
    have he1 := q8 hA H prod (q14 A) (q2 hA) (fun h => q26 h.1)
    have he0 := q21 hA H prod
    rw [q3 (.inr (q2 hA))] at he0
    rw [q18 (q14 A)] at he1
    have h1v : ((q14 A).val : ℂ) = 1 := by simp [q14]
    rw [h1v, one_pow, one_mul, add_zero] at he1
    linear_combination (he0 - he1) / 2
  have q69 : H (.inl 0, none) = 0 := by
    have ha := q15 hA H prod (q1 A)
    rw [q3 (.inl 0)] at ha
    simpa [q1] using ha
  have q20 (u : Row A) : H (u, none) = if u = .inr (q2 hA) then q0 else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [q69]
      · simp [q56 none]
      · simp [q47]
    · by_cases hl : l = q2 hA
      · subst hl; simp [q0]
      · rw [if_neg (by intro h; exact hl (Sum.inr.inj h))]
        have he := q8 hA H prod (q1 A) l (fun h => hl h.2)
        rw [q3 (.inr l), q47, q18 (q1 A)] at he
        linear_combination he / 2
  refine ⟨q18, q20, fun hq => ?_⟩
  apply q4 hA H prod _ q18
  intro u; rw [q20 u, hq, ite_self]

private lemma q32 {A : ℕ} (hA : 1 ≤ A) (H : Row A × Col A → ℂ)
    (prod : ∀ p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H ij = 0)
    (row : ∀ u, ∑ k, q25 hA (q1 A, .inr (q2 hA)) k * H (u, k) = 0)
    (col : ∀ k, ∑ u, q16 A (q1 A, .inr (q2 hA)) u * H (u, k) = 0) :
    let c := H (.inl 0, none)
    (∀ j, H (.inl 2, some j) = 0) ∧
    (∀ u : Row A, H (u, none) = if u = .inl 0 then c else 0) ∧
    (c = 0 → H = 0) := by
  intro c
  have q26 : q14 A ≠ q1 A := by
    intro h; have := congrArg Fin.val h; simp [q14, q1] at this
  have q70 (u : Row A) :
      2 * H (u, none) + H (u, some (q1 A)) + H (u, some (q14 A)) = 0 :=
    (q11 hA (fun k => H (u, k))).symm.trans (row u)
  have q74 (k : Col A) : H (.inr (q2 hA), k) = 0 := by
    have h := (q24 (q1 A) (q2 hA) (fun u => H (u, k))).symm.trans (col k)
    simpa [q1] using h
  have q71 (j : Fin (B A)) (hj : j ≠ q1 A) : H (.inl 2, some j) = -2 * H (.inl 2, none) := by
    have he := q8 hA H prod j (q2 hA) (fun h => hj h.1)
    rw [q74 none, q74 (some j)] at he
    have q82 : (j.val : ℂ) ≠ 0 := by
      intro eq; apply hj; apply Fin.ext
      have : j.val = 0 := by exact_mod_cast eq
      simpa [q1] using this
    have q84 : (j.val : ℂ) ^ ((q2 hA).val + 3) * (2 * H (.inl 2, none) + H (.inl 2, some j)) = 0 := by
      linear_combination -he
    have q44 := (mul_eq_zero.mp q84).resolve_left (pow_ne_zero _ q82)
    linear_combination q44
  have h2_0 : H (.inl 2, some (q1 A)) = 0 := by
    have hr := q70 (.inl 2)
    rw [q71 (q14 A) q26] at hr
    linear_combination hr
  have h1_0 : H (.inl 1, some (q1 A)) = 0 := by
    have hs := q10 hA H prod (q1 A)
    simpa [q1] using hs
  have h0v : ((q1 A).val : ℂ) = 0 := by simp [q1]
  have h1v : ((q14 A).val : ℂ) = 1 := by simp [q14]
  have q90 : H (.inl 1, some (q14 A)) = 4 * H (.inl 2, none) := by
    have hs := q10 hA H prod (q14 A)
    rw [q71 (q14 A) q26, h1v] at hs
    linear_combination hs
  have q39 : H (.inl 1, none) = -2 * H (.inl 2, none) := by
    have hr := q70 (.inl 1)
    rw [h1_0, q90] at hr
    linear_combination hr / 2
  have h0_0 : H (.inl 0, some (q1 A)) = -H (.inl 0, none) := by
    have ha := q15 hA H prod (q1 A)
    rw [h0v] at ha
    linear_combination ha
  have h0_1 : H (.inl 0, some (q14 A)) = -H (.inl 0, none) - H (.inl 2, none) := by
    have ha := q15 hA H prod (q14 A)
    rw [q39, q90, q71 (q14 A) q26, h1v] at ha
    linear_combination ha
  have q27 : H (.inl 2, none) = 0 := by
    have hr := q70 (.inl 0)
    rw [h0_0, h0_1] at hr
    linear_combination -hr
  have q18 (j : Fin (B A)) : H (.inl 2, some j) = 0 := by
    by_cases hj : j = q1 A
    · subst hj; exact h2_0
    · rw [q71 j hj, q27, mul_zero]
  have q20 (u : Row A) : H (u, none) = if u = .inl 0 then c else 0 := by
    rcases u with r | l
    · fin_cases r
      · simp [c]
      · simp [q39, q27]
      · simp [q27]
    · rw [if_neg (by intro h; exact Sum.inr_ne_inl h)]
      by_cases hl : l = q2 hA
      · subst hl; exact q74 none
      · have hr := q70 (.inr l)
        have he0 := q8 hA H prod (q1 A) l (fun h => hl h.2)
        have he1 := q8 hA H prod (q14 A) l (fun h => q26 h.1)
        rw [q27, q18 (q1 A)] at he0
        rw [q27, q18 (q14 A)] at he1
        linear_combination (he0 + he1 - hr) / 2
  refine ⟨q18, q20, fun hc => ?_⟩
  apply q4 hA H prod _ q18
  intro u; rw [q20 u, hc, ite_self]

private lemma q35 {n : ℕ} (hn : n ≠ 2) (s : Fin n → ℂ)
    (h : ∀ j : Fin n, (∑ i : Fin n, if i = j then -s i else s i) = 0) :
    s = 0 := by
  have q88 (j : Fin n) : (∑ i : Fin n, s i) - 2 * s j = 0 := by
    have hj := h j
    have hpt (i : Fin n) : (if i = j then -s i else s i) = s i - (if i = j then 2 * s i else 0) := by
      by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [hpt] at hj
    simp [Finset.sum_sub_distrib] at hj
    exact hj
  have q94 : ((n : ℂ) - 2) * (∑ i : Fin n, s i) = 0 := by
    have q44 : (∑ j : Fin n, ((∑ i : Fin n, s i) - 2 * s j)) = 0 :=
      Finset.sum_eq_zero fun j _ => q88 j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at q44
    linear_combination q44
  have hne : ((n : ℂ) - 2) ≠ 0 := by
    intro eq
    have : (n : ℂ) = 2 := sub_eq_zero.mp eq
    exact hn (by exact_mod_cast this)
  have hS : (∑ i : Fin n, s i) = 0 := (mul_eq_zero.mp q94).resolve_left hne
  funext j
  have hj := q88 j
  rw [hS] at hj
  change s j = 0
  linear_combination -hj / 2

private theorem model_direct {A : ℕ} (hA : 1 ≤ A) :
    (∀ H : q60 A → Row A × Col A → ℂ,
      (∀ t p, ∑ ij, (q16 A p ij.1 * q25 hA p ij.2) * H t ij = 0) →
      (∀ t u, ∑ k, q25 hA (q7 hA t) k * H t (u, k) = 0) →
      (∀ t k, ∑ u, q16 A (q7 hA t) u * H t (u, k) = 0) →
      (∑ t, H t) = 0 → H = 0) ∧
    (∀ t, q16 A (q7 hA t) ≠ 0) ∧
    (∀ s t, s ≠ t → q16 A (q7 hA s) ∉ Submodule.span ℂ {q16 A (q7 hA t)}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H outer rows cols total
    let s : Fin (B A) → ℂ := fun i => H (.inl i) (.inl 2, none)
    have h0 (i : Fin (B A)) :=
      q33 hA i (H (.inl i)) (outer (.inl i)) (rows (.inl i)) (cols (.inl i))
    have q72 (i : Fin (B A)) (hi : i ≠ q1 A) :=
      q28 hA i hi (H (.inr (.inl i))) (outer (.inr (.inl i)))
        (rows (.inr (.inl i))) (cols (.inr (.inl i)))
    have h1z :=
      q22 hA (H (.inr (.inl (q1 A)))) (outer (.inr (.inl (q1 A))))
        (rows (.inr (.inl (q1 A)))) (cols (.inr (.inl (q1 A))))
    have hst :=
      q32 hA (H (.inr (.inr ()))) (outer (.inr (.inr ())))
        (rows (.inr (.inr ()))) (cols (.inr (.inr ())))
    have q43 (i : Fin (B A)) (j : Fin (B A)) : H (.inr (.inl i)) (.inl 2, some j) = 0 := by
      by_cases hi : i = q1 A
      · subst hi; exact h1z.1 j
      · exact (q72 i hi).1 j
    have q51 : ∀ j : Fin (B A), (∑ i : Fin (B A), if i = j then -s i else s i) = 0 := by
      intro j
      have he := congrFun total (.inl 2, some j)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique] at he
      have hL : ∀ i : Fin (B A), H (.inl i) (.inl 2, some j) = if i = j then -s i else s i :=
        fun i => (h0 i).1 j
      simp only [hL, q43, hst.1, Finset.sum_const_zero, add_zero] at he
      exact he
    have hs0 : s = 0 := q35 (by unfold B; omega) s q51
    have hH0 (i : Fin (B A)) : H (.inl i) = 0 := (h0 i).2 (congrFun hs0 i)
    -- Now solve for q_k (k : Fin (A + 1)), corresponding to i = k.succ != q1 A!
    let q : Fin (A + 1) → ℂ := fun k => H (.inr (.inl k.succ)) (.inl 2, none)
    have q29 (k : Fin (A + 1)) : (k.succ : Fin (B A)) ≠ q1 A := by
      intro h; have := congrArg Fin.val h; simp [q1] at this
    have q9 (u : Row A) :
        H (.inr (.inl (q1 A))) (u, none) +
          (∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none)) +
          H (.inr (.inr ())) (u, none) = 0 := by
      have he := congrFun total (u, none)
      simp only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        hH0, Finset.sum_const_zero, zero_add] at he
      have q38 : (∑ i : Fin (B A), H (.inr (.inl i)) (u, none)) =
          H (.inr (.inl (q1 A))) (u, none) +
            ∑ k : Fin (A + 1), H (.inr (.inl k.succ)) (u, none) := by
        simpa [B, q1] using Fin.sum_univ_succ (fun i : Fin (A + 2) => H (.inr (.inl i)) (u, none))
      rw [q38] at he
      exact he
    let d : Fin (A + 1) → ℕ := fun r =>
      if r.val = 0 then 0 else if r.val = 1 then 1 else r.val + 2
    have hd : StrictMono d := by
      intro r1 r2 hlt
      dsimp only [d]
      split_ifs <;> omega
    let xs : Fin (A + 1) → ℝ := fun k => (k.val + 1 : ℝ)
    have hxs : StrictMono xs := by
      intro k1 k2 hlt; dsimp only [xs]; exact_mod_cast (show k1.val + 1 < k2.val + 1 by omega)
    have q55 : ∀ k : Fin (A + 1), 0 < xs k := by
      intro k; dsimp only [xs]; positivity
    have q52 : q = 0 := by
      apply q13 d hd xs hxs q55 q
      intro r
      by_cases hr0 : r.val = 0
      · have hdr : d r = 0 := by dsimp only [d]; rw [if_pos hr0]
        rw [hdr]
        have he := q9 (.inl 2)
        have hz : H (.inr (.inl (q1 A))) (.inl 2, none) = 0 := by
          rw [h1z.2.1 (.inl 2)]; simp
        have q48 : H (.inr (.inr ())) (.inl 2, none) = 0 := by
          rw [hst.2.1 (.inl 2)]; simp
        rw [hz, q48, zero_add, add_zero] at he
        simpa [q] using he
      · by_cases hr1 : r.val = 1
        · have hdr : d r = 1 := by dsimp only [d]; rw [if_neg hr0, if_pos hr1]
          rw [hdr]
          have he := q9 (.inl 1)
          have hz : H (.inr (.inl (q1 A))) (.inl 1, none) = 0 := by
            rw [h1z.2.1 (.inl 1)]; simp
          have q48 : H (.inr (.inr ())) (.inl 1, none) = 0 := by
            rw [hst.2.1 (.inl 1)]; simp
          rw [hz, q48, zero_add, add_zero] at he
          have q37 : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inl 1, none) =
                (-2 : ℂ) * (q k * (xs k : ℂ) ^ 1) := by
            intro k
            rw [(q72 k.succ (q29 k)).2.1]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simp_rw [q37, ← Finset.mul_sum] at he
          exact (mul_eq_zero.mp he).resolve_left (by norm_num)
        · have hdr : d r = r.val + 2 := by dsimp only [d]; rw [if_neg hr0, if_neg hr1]
          rw [hdr]
          have hrl : r.val - 1 < A := by omega
          let l : Fin A := ⟨r.val - 1, hrl⟩
          have q81 : l ≠ q2 hA := by
            intro h; have := congrArg Fin.val h; simp [l, q2] at this; omega
          have he := q9 (.inr l)
          have hz : H (.inr (.inl (q1 A))) (.inr l, none) = 0 := by
            rw [h1z.2.1 (.inr l), if_neg (fun h => q81 (Sum.inr.inj h))]
          have q48 : H (.inr (.inr ())) (.inr l, none) = 0 := by
            rw [hst.2.1 (.inr l)]; simp
          rw [hz, q48, zero_add, add_zero] at he
          have q37 : ∀ k : Fin (A + 1),
              H (.inr (.inl k.succ)) (.inr l, none) = q k * (xs k : ℂ) ^ (r.val + 2) := by
            intro k
            rw [(q72 k.succ (q29 k)).2.2.2.1 l]
            have q99 : l.val + 3 = r.val + 2 := by dsimp only [l]; omega
            rw [q99]
            dsimp only [q, xs]; simp only [Fin.val_succ]; push_cast; ring
          simpa only [q37] using he
    have q49 (k : Fin (A + 1)) : H (.inr (.inl k.succ)) = 0 :=
      (q72 k.succ (q29 k)).2.2.2.2 (congrFun q52 k)
    have q42 : H (.inr (.inl (q1 A))) (.inr (q2 hA), none) = 0 := by
      have he := q9 (.inr (q2 hA))
      have q48 : H (.inr (.inr ())) (.inr (q2 hA), none) = 0 := by
        rw [hst.2.1 (.inr (q2 hA))]; simp
      simp only [q49, Pi.zero_apply, Finset.sum_const_zero, add_zero, q48] at he
      exact he
    have q89 : H (.inr (.inl (q1 A))) = 0 := h1z.2.2 q42
    have q54 : H (.inr (.inr ())) (.inl 0, none) = 0 := by
      have he := q9 (.inl 0)
      simp only [q89, q49, Pi.zero_apply, Finset.sum_const_zero, zero_add] at he
      exact he
    have hHst : H (.inr (.inr ())) = 0 := hst.2.2 q54
    funext t
    rcases t with i | i | u
    · exact hH0 i
    · refine Fin.cases q89 q49 i
    · cases u; exact hHst
  · rintro (i | i | u) he
    · exact one_ne_zero (congrFun he (.inl (0 : Fin 3)))
    · exact one_ne_zero (congrFun he (.inl (1 : Fin 3)))
    · cases u
      have h := congrFun he (.inr (q2 hA))
      change (if q2 hA = q2 hA then (1 : ℂ) else 0) = 0 at h
      simp at h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- hc : c • q16 A (q7 hA t) = q16 A (q7 hA s)
    have he : q16 A (q7 hA s) = c • q16 A (q7 hA t) := hc.symm
    rcases s with i | i | u <;> rcases t with j | j | v
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 1 at h0
      change (i.val : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, one_mul] at h1
      exact hne (congrArg Sum.inl (Fin.ext (by exact_mod_cast h1)))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · cases v
      have h0 := congrFun he (.inl (0 : Fin 3))
      change (1 : ℂ) = c * 0 at h0
      exact one_ne_zero (h0.trans (mul_zero c))
    · have h0 := congrFun he (.inl (0 : Fin 3))
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (0 : ℂ) = c * 1 at h0
      change (1 : ℂ) = c * (j.val : ℂ) at h1
      rw [mul_one] at h0; rw [← h0, zero_mul] at h1
      exact one_ne_zero h1
    · have h1 := congrFun he (.inl (1 : Fin 3))
      have h2 := congrFun he (.inl (2 : Fin 3))
      change (1 : ℂ) = c * 1 at h1
      change 2 * (i.val : ℂ) = c * (2 * (j.val : ℂ)) at h2
      rw [mul_one] at h1; rw [← h1, one_mul] at h2
      have h : (i.val : ℂ) = (j.val : ℂ) := by linear_combination h2 / 2
      exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) (Fin.ext (by exact_mod_cast h)))
    · cases v
      have h1 := congrFun he (.inl (1 : Fin 3))
      change (1 : ℂ) = c * 0 at h1
      exact one_ne_zero (h1.trans (mul_zero c))
    · cases u
      have h := congrFun he (.inr (q2 hA))
      change (if q2 hA = q2 hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u
      have h := congrFun he (.inr (q2 hA))
      change (if q2 hA = q2 hA then (1 : ℂ) else 0) = c * 0 at h
      simp at h
    · cases u; cases v; exact hne rfl

end Model

end OMA.PerturbedConicH3

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro a ha
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 3 := ⟨a - 3, by omega⟩
  have hA : 1 ≤ A := by omega
  let ea : OMA.PerturbedConicH3.Row A ≃ Fin (A + 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 3 A))
  let eb : OMA.PerturbedConicH3.Col A ≃ Fin (A + 3) :=
    (finSuccEquiv (A + 2)).symm
  have hP : Fintype.card (OMA.PerturbedConicH3.Pts A) = (A + 3 - 1) * (A + 3 - 1) := by
    simp [OMA.PerturbedConicH3.Pts, OMA.PerturbedConicH3.B]; omega
  have hQ : Fintype.card (OMA.PerturbedConicH3.q60 A) = 2 * (A + 3) - 1 := by
    simp [OMA.PerturbedConicH3.q60, OMA.PerturbedConicH3.B]; omega
  let ep : OMA.PerturbedConicH3.Pts A ≃ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (Fintype.equivFin _).trans (finCongr hP)
  let eq : OMA.PerturbedConicH3.q60 A ≃ Fin (2 * (A + 3) - 1) :=
    (Fintype.equivFin _).trans (finCongr hQ)
  obtain ⟨hdirect, hnz, hsep⟩ := OMA.PerturbedConicH3.model_direct hA
  let q57 : Fin (2 * (A + 3) - 1) ↪ Fin ((A + 3 - 1) * (A + 3 - 1)) :=
    (eq.symm.toEmbedding.trans (OMA.PerturbedConicH3.q7 hA)).trans ep.toEmbedding
  let X (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (i : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.q16 A (ep.symm s) (ea.symm i)
  let Y (s : Fin ((A + 3 - 1) * (A + 3 - 1))) (j : Fin (A + 3)) : ℂ :=
    OMA.PerturbedConicH3.q25 hA (ep.symm s) (eb.symm j)
  refine ⟨q57, X, Y, ?_, ?_, ?_⟩
  · intro t he
    apply hnz (eq.symm t)
    funext u
    have h := congrFun he (ea u)
    simpa [X, q57] using h
  · intro s t hne hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    apply hsep (eq.symm s) (eq.symm t) (fun h => hne (eq.symm.injective h))
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext u
    have h := congrFun hc (ea u)
    simpa [X, q57] using h
  · intro F prods rows cols total
    let G (t : OMA.PerturbedConicH3.q60 A)
        (ij : OMA.PerturbedConicH3.Row A × OMA.PerturbedConicH3.Col A) : ℂ :=
      F (eq t) (ea ij.1, eb ij.2)
    have q79 (t : OMA.PerturbedConicH3.q60 A) (p : OMA.PerturbedConicH3.Pts A) :
        ∑ ij, (OMA.PerturbedConicH3.q16 A p ij.1 * OMA.PerturbedConicH3.q25 hA p ij.2) * G t ij = 0 := by
      have h := prods (eq t) (ep p)
      rw [← (ea.prodCongr eb).sum_comp] at h
      simpa [X, Y, G, Equiv.prodCongr_apply, Prod.map] using h
    have q78 (t : OMA.PerturbedConicH3.q60 A) (u : OMA.PerturbedConicH3.Row A) :
        ∑ k, OMA.PerturbedConicH3.q25 hA (OMA.PerturbedConicH3.q7 hA t) k * G t (u, k) = 0 := by
      have h := rows (eq t) (ea u)
      rw [← eb.sum_comp] at h
      simpa [q57, Y, G] using h
    have q87 (t : OMA.PerturbedConicH3.q60 A) (k : OMA.PerturbedConicH3.Col A) :
        ∑ u, OMA.PerturbedConicH3.q16 A (OMA.PerturbedConicH3.q7 hA t) u * G t (u, k) = 0 := by
      have h := cols (eq t) (eb k)
      rw [← ea.sum_comp] at h
      simpa [q57, X, G] using h
    have q62 : (∑ t, G t) = 0 := by
      rw [← eq.sum_comp] at total
      funext ij
      simpa [G, Finset.sum_apply] using congrFun total (ea ij.1, eb ij.2)
    have hz := hdirect G q79 q78 q87 q62
    funext t ij
    simpa [G] using congrFun (congrFun hz (eq.symm t)) (ea.symm ij.1, eb.symm ij.2)
