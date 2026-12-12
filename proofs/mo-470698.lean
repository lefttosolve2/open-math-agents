import OMAStatements.S_mo_470698

namespace OMA.S_mo_470698
open MeasureTheory MvPolynomial

open UnitAddTorus
section

theorem coeff_perm {n : ℕ} (f : Torus n → ℂ)
    (hf : ∀ (e : Equiv.Perm (Fin n)) (t : Torus n), f (t ∘ e) = f t)
    (k : Fin n → ℤ) (e : Equiv.Perm (Fin n)) :
    mFourierCoeff f (k ∘ e) = mFourierCoeff f k := by
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let E : Torus n ≃ᵐ Torus n :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => AddCircle (1 : ℝ)) e.symm
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft _ e.symm
  let F : Torus n → ℂ := fun t =>
    mFourier (-(k ∘ e)) t • f t
  calc
    mFourierCoeff f (k ∘ e) = ∫ t : Torus n, F (E t) := (hE.integral_comp' F).symm
    _ = mFourierCoeff f k := by
      apply integral_congr_ae
      filter_upwards with t
      have ht : E t = t ∘ e := by
        funext i
        simp only [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
          Equiv.symm_symm, Function.comp_apply, cast_eq]
      simp only [F, ht, hf, mFourier, ContinuousMap.coe_mk, Pi.neg_apply, Function.comp_apply]
      rw [Equiv.prod_comp e (fun i => fourier (-k i) (t i))]

end

section
open Matrix
private theorem rename_diagonal_eq_zero_iff {n : ℕ} (i j : Fin n)
    (p : MvPolynomial (Fin n) ℂ) :
    rename (Function.update id j i) p = 0 ↔
      (X j - X i : MvPolynomial (Fin n) ℂ) ∣ p := by
  classical
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    rename (Function.update id j i)
  have hfactor : f (X j - X i) = 0 := by
    simp [f, Function.update_apply]
  change f p = 0 ↔ _
  constructor
  · intro hp
    let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span {X j - X i}
    let g := Ideal.Quotient.mkₐ ℂ I
    have hji : g (X j) = g (X i) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hgf : g.comp f = g := by
      apply MvPolynomial.algHom_ext
      intro k
      by_cases hk : k = j
      · subst k
        simpa [f] using hji.symm
      · simp [f, Function.update_of_ne hk]
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change g p = 0
    rw [← hgf, AlgHom.comp_apply, hp, map_zero]
  · rintro ⟨q, rfl⟩
    rw [map_mul, hfactor, zero_mul]

private theorem alt_rename_diagonal {n : ℕ} (b : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    rename (Function.update id j i) (alt b) = 0 := by
  classical
  rw [alt, AlgHom.map_det]
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [hij]

private theorem rename_diagonal_factor_ne_zero {n : ℕ} {i j a b : Fin n}
    (hij : i < j) (hab : a < b) (hne : ¬ (a = i ∧ b = j)) :
    rename (Function.update id j i) (X b - X a : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  classical
  rw [map_sub, rename_X, rename_X, sub_ne_zero]
  intro h
  have he := MvPolynomial.X_injective h
  by_cases hb : b = j
  · have ha : a ≠ j := fun h => hab.ne (h.trans hb.symm)
    simp [hb, ha] at he
    exact hne ⟨he.symm, hb⟩
  · by_cases ha : a = j
    · simp [hb, ha] at he
      have hjb : j < b := ha ▸ hab
      exact (hij.trans hjb).ne he.symm
    · simp [hb, ha] at he
      exact hab.ne he.symm

theorem alt_dvd {n : ℕ} (b : Fin n → ℕ) : alt (fun j : Fin n => j.val) ∣ alt b := by
  classical
  change (vandermonde (fun i : Fin n => X i : Fin n → MvPolynomial (Fin n) ℂ)).det ∣ alt b
  rw [Matrix.det_vandermonde, Finset.prod_sigma']
  let pairs := (Finset.univ : Finset (Fin n)).sigma Finset.Ioi
  let factor (p : Σ _ : Fin n, Fin n) : MvPolynomial (Fin n) ℂ := X p.2 - X p.1
  have hlt {p : Σ _ : Fin n, Fin n} (hp : p ∈ pairs) : p.1 < p.2 :=
    Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2
  suffices ∀ s ⊆ pairs, (∏ p ∈ s, factor p) ∣ alt b from this pairs Finset.Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro hsub
    obtain ⟨q, hq⟩ := ih (fun t ht => hsub (Finset.mem_insert_of_mem ht))
    have hpp := hlt (hsub (Finset.mem_insert_self _ _))
    let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      rename (Function.update id p.2 p.1)
    have hprod : f (∏ t ∈ s, factor t) ≠ 0 := by
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro t ht
      apply rename_diagonal_factor_ne_zero hpp (hlt (hsub (Finset.mem_insert_of_mem ht)))
      rintro ⟨h₁,h₂⟩
      apply hp
      have he : t = p := Sigma.ext h₁ (heq_of_eq h₂)
      exact he ▸ ht
    have hzero : f q = 0 := by
      have h := alt_rename_diagonal b hpp.ne
      change f (alt b) = 0 at h
      rw [hq, map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hprod
    obtain ⟨r, hr⟩ := (rename_diagonal_eq_zero_iff p.1 p.2 q).mp hzero
    change q = factor p * r at hr
    refine ⟨r, ?_⟩
    rw [Finset.prod_insert hp, hq, hr]
    ac_rfl

end

variable {n : ℕ}

lemma sortedInfo (b : Fin n → ℕ) (hb : Function.Injective b) :
    Monotone (shape b) ∧ ∀ i, shape b i + i.val = b (Tuple.sort b i) := by
  have hs : StrictMono (b ∘ Tuple.sort b) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hb.comp (Tuple.sort b).injective)
  cases n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n =>
    have step (i : Fin n) := Fin.strictMono_iff_lt_succ.mp hs i
    simp only [Function.comp_apply] at step
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hi := step i
      simp only [shape, Fin.val_succ, Fin.val_castSucc]
      omega
    · intro i
      apply Nat.sub_add_cancel
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hj := step j
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]
        omega

lemma straighten_spec {S : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ}
    (hS : SchurFamily S) (b : Fin n → ℕ) :
    alt (fun i : Fin n => i.val) * straighten S b = alt b := by
  classical
  by_cases hb : Function.Injective b
  · let σ := Tuple.sort b
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
      Matrix.of fun i j => X i ^ b j
    have perm : alt (fun i => shape b i + i.val) =
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℂ) * alt b := by
      simp_rw [(sortedInfo b hb).2]
      exact Matrix.det_permute' σ A
    rw [straighten, if_pos hb, mul_left_comm, hS _ (sortedInfo b hb).1, perm]
    change ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℂ) * _ = _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  · rw [straighten, if_neg hb, mul_zero]
    unfold Function.Injective at hb
    push Not at hb
    obtain ⟨i, j, hij, hne⟩ := hb
    symm
    apply Matrix.det_zero_of_column_eq hne
    intro k
    simp [hij]

lemma alt_nonzero (n : ℕ) : alt (fun i : Fin n => i.val) ≠ 0 := by
  change (Matrix.vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ))).det ≠ 0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective

/-- Reindexing the frequency box separately for each row permutation
absorbs its exponents in the alternant, with no multiplicity factor. -/
lemma expand_box {K : ℕ} (a : Box n K → ℂ)
    (ha : ∀ (w : Box n K) (σ : Equiv.Perm (Fin n)), a (w ∘ σ) = a w) :
    alt (fun i : Fin n => i.val) *
      (∑ w : Box n K, C (a w) * ∏ i, X i ^ (w i).val) =
      ∑ w : Box n K, C (a w) * alt (fun i => (w i).val + i.val) := by
  simp only [alt, Matrix.det_apply', Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  refine Finset.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin (2 * K + 1)))) (by simp) ?_
  intro w _
  change _ = C (a (w ∘ σ)) * (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℂ) *
      ∏ i, X (σ i) ^ ((w (σ i)).val + i.val))
  rw [ha, ← Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ (w i).val)]
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

lemma box_schur {K : ℕ} {S : (Fin n → ℕ) → MvPolynomial (Fin n) ℂ}
    (hS : SchurFamily S) (a : Box n K → ℂ)
    (ha : ∀ (w : Box n K) (σ : Equiv.Perm (Fin n)), a (w ∘ σ) = a w) :
    (∑ w : Box n K, C (a w) * ∏ i, X i ^ (w i).val) =
      ∑ w : Box n K, C (a w) * straighten S (fun i => (w i).val + i.val) := by
  apply mul_left_cancel₀ (alt_nonzero n)
  rw [expand_box a ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_left_comm _ (C (a w)), straighten_spec hS]

end OMA.S_mo_470698

open OMA.S_mo_470698 MvPolynomial UnitAddTorus

theorem OMA.solution : type_of% @OMA.S_mo_470698.main := by
  classical
  intro n
  have dex (p : Fin n → ℕ) := alt_dvd (fun i => p i + i.val)
  let S := fun p => Classical.choose (dex p)
  have hS : SchurFamily S := fun p _ => (Classical.choose_spec (dex p)).symm
  refine ⟨fun b hb => (sortedInfo b hb).1, S, hS, ?_⟩
  intro f _ hf K z hz
  let a := fun w : Box n K => mFourierCoeff f (freq w)
  have ha (w : Box n K) (σ : Equiv.Perm (Fin n)) : a (w ∘ σ) = a w :=
    coeff_perm f hf (freq w) σ
  have he := congrArg (MvPolynomial.eval z) (box_schur hS a ha)
  simp only [map_sum, map_mul, map_prod, map_pow, eval_C, eval_X, a] at he
  rw [← he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm : (∏ i, z i ^ freq w i) =
      (∏ i, z i ^ (w i).val) / (∏ i, z i ^ K) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [freq, zpow_sub₀ (hz i), zpow_natCast, zpow_natCast]
  rw [hm, div_eq_mul_inv]
  ac_rfl
