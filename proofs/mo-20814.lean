import OMAStatements.S_mo_20814
import Mathlib.Tactic.LinearCombination

namespace OMA.X_mo_20814

open Matrix

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ
private abbrev PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private abbrev proj : SL →* PSL := QuotientGroup.mk' (Subgroup.center SL)

private theorem det_entries (A : SL) :
    (A : Mat) 0 0 * (A : Mat) 1 1 - (A : Mat) 0 1 * (A : Mat) 1 0 = 1 := by
  exact Matrix.det_fin_two (A : Mat) ▸ A.property

private theorem central_eq (A : SL) (h : proj A = 1) :
    ∃ r : ℤ, (A : Mat) = r • (1 : Mat) := by
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff A).mp h)
  exact ⟨r, hr.symm.trans (by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero])⟩

private theorem no_scalar_multiple (A : SL) (hA : proj A ≠ 1) {u v : ℤ}
    (h : u • (A : Mat) = v • (1 : Mat)) : u = 0 := by
  by_contra hu
  have hentry (i j : Fin 2) := congrArg (fun M : Mat => M i j) h
  have h01 : (A : Mat) 0 1 = 0 := by
    have h := hentry 0 1
    simp at h
    exact h.resolve_left hu
  have h10 : (A : Mat) 1 0 = 0 := by
    have h := hentry 1 0
    simp at h
    exact h.resolve_left hu
  have hd : (A : Mat) 1 1 = (A : Mat) 0 0 := by
    have h1 := hentry 1 1
    have h0 := hentry 0 0
    simp at h1 h0
    exact mul_left_cancel₀ hu (h1.trans h0.symm)
  have hm : scalar (Fin 2) ((A : Mat) 0 0) = (A : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (scalar (Fin 2) ((A : Mat) 0 0)) 0 0 = (A : Mat) 0 0
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    · change (scalar (Fin 2) ((A : Mat) 0 0)) 0 1 = (A : Mat) 0 1
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide), h01]
    · change (scalar (Fin 2) ((A : Mat) 0 0)) 1 0 = (A : Mat) 1 0
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide), h10]
    · change (scalar (Fin 2) ((A : Mat) 0 0)) 1 1 = (A : Mat) 1 1
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, hd]
  have hs : ((A : Mat) 0 0) ^ Fintype.card (Fin 2) = 1 := by
    have hdet := det_entries A
    rw [h01, h10, hd] at hdet
    simpa [pow_two] using hdet
  exact hA ((QuotientGroup.eq_one_iff A).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨_, hs, hm⟩))

private theorem square_formula (A : SL) :
    (A : Mat) ^ 2 = ((A : Mat) 0 0 + (A : Mat) 1 1) • (A : Mat) - 1 := by
  have hd := det_entries A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    norm_num <;> first | linear_combination -hd | ring

private theorem cube_formula (A : SL) :
    let t := (A : Mat) 0 0 + (A : Mat) 1 1
    (A : Mat) ^ 3 = (t*t - 1) • (A : Mat) - t • (1 : Mat) := by
  intro t
  calc
    (A : Mat) ^ 3 = (t • (A : Mat) - 1) * (A : Mat) := by
      rw [pow_succ, square_formula]
    _ = t • ((A : Mat) ^ 2) - (A : Mat) := by
      rw [sub_mul, one_mul, smul_mul_assoc, pow_two]
    _ = _ := by
      rw [square_formula, smul_sub, smul_smul, sub_smul, one_smul]
      change (t * t) • (A : Mat) - t • (1 : Mat) - (A : Mat) = _
      abel

private theorem trace_of_two (A : SL) (hn : proj A ≠ 1) (h : proj A ^ 2 = 1) :
    (A : Mat) 0 0 + (A : Mat) 1 1 = 0 := by
  obtain ⟨r, hr⟩ := central_eq (A ^ 2) (by simpa using h)
  rw [Matrix.SpecialLinearGroup.coe_pow, square_formula] at hr
  apply no_scalar_multiple A hn (v := r+1)
  simpa [add_smul, one_smul] using sub_eq_iff_eq_add.mp hr

private theorem trace_of_three (A : SL) (hn : proj A ≠ 1) (h : proj A ^ 3 = 1) :
    let t := (A : Mat) 0 0 + (A : Mat) 1 1
    t*t = 1 := by
  intro t
  obtain ⟨r, hr⟩ := central_eq (A ^ 3) (by simpa using h)
  rw [Matrix.SpecialLinearGroup.coe_pow, cube_formula] at hr
  apply sub_eq_zero.mp
  apply no_scalar_multiple A hn (v := r+t)
  simpa [t, add_smul] using sub_eq_iff_eq_add.mp hr

private theorem incompatible (A B : SL)
    (ha : (A : Mat) 0 0 + (A : Mat) 1 1 = 0)
    (hb : (B : Mat) 0 0 + (B : Mat) 1 1 = 0)
    (hc : ((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1 = 1 ∨
      ((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1 = -1) : False := by
  let a := (A : Mat) 0 0
  let b := (A : Mat) 0 1
  let c := (A : Mat) 1 0
  let e := (B : Mat) 0 0
  let f := (B : Mat) 0 1
  let g := (B : Mat) 1 0
  have had : (A : Mat) 1 1 = -a := by dsimp [a]; linarith
  have hbd : (B : Mat) 1 1 = -e := by dsimp [e]; linarith
  have h1 : b*c = -(1+a*a) := by
    have h := det_entries A
    rw [had] at h
    change a * -a - b*c = 1 at h
    linarith
  have h2 : f*g = -(1+e*e) := by
    have h := det_entries B
    rw [hbd] at h
    change e * -e - f*g = 1 at h
    linarith
  have ht : (((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1) = 2*a*e+b*g+c*f := by
    change ((A : Mat)*(B : Mat)) 0 0 + ((A : Mat)*(B : Mat)) 1 1 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, had, hbd]
    change a*e+b*g+(c*f+(-a)*(-e)) = _
    ring
  have hp : (b*g)*(c*f) = (1+a*a)*(1+e*e) := by
    calc
      _ = (b*c)*(f*g) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [ht] at hc
  rcases hc with h|h
  · have hh : b*g+c*f = 1-2*a*e := by linarith
    have hsq : (b*g+c*f)^2 - 4*((b*g)*(c*f)) = (b*g-c*f)^2 := by ring
    rw [hh, hp] at hsq
    nlinarith [sq_nonneg (a+e), sq_nonneg a, sq_nonneg e, sq_nonneg (b*g-c*f)]
  · have hh : b*g+c*f = -1-2*a*e := by linarith
    have hsq : (b*g+c*f)^2 - 4*((b*g)*(c*f)) = (b*g-c*f)^2 := by ring
    rw [hh, hp] at hsq
    nlinarith [sq_nonneg (a-e), sq_nonneg a, sq_nonneg e, sq_nonneg (b*g-c*f)]

theorem result : type_of% @OMA.S_mo_20814.main := by
  intro ρ hinj
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s ≠ 1 := by decide
  have ht : t ≠ 1 := by decide
  have hst : s*t ≠ 1 := by decide
  have hs2 : s^2 = 1 := by decide
  have ht2 : t^2 = 1 := by decide
  have hst3 : (s*t)^3 = 1 := by decide
  obtain ⟨A, hA⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL) (ρ s)
  obtain ⟨B, hB⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL) (ρ t)
  change proj A = ρ s at hA
  change proj B = ρ t at hB
  have hAB : proj (A*B) = ρ (s*t) := by rw [map_mul, map_mul, hA, hB]
  have hne {p : Equiv.Perm (Fin 3)} (hp : p ≠ 1) : ρ p ≠ 1 :=
    fun h => hp (hinj (h.trans (map_one ρ).symm))
  have hor {p : Equiv.Perm (Fin 3)} {n : ℕ} (hp : p^n = 1) : (ρ p)^n = 1 := by
    rw [← map_pow, hp, map_one]
  have ha := trace_of_two A (hA.symm ▸ hne hs) (hA.symm ▸ hor hs2)
  have hb := trace_of_two B (hB.symm ▸ hne ht) (hB.symm ▸ hor ht2)
  have hc := trace_of_three (A*B) (hAB.symm ▸ hne hst) (hAB.symm ▸ hor hst3)
  change let T := (((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1); T*T = 1 at hc
  dsimp only at hc
  apply incompatible A B ha hb
  apply (mul_eq_zero.mp (show
    ((((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1) - 1) *
      ((((A*B : SL) : Mat) 0 0 + ((A*B : SL) : Mat) 1 1) + 1) = 0 by nlinarith [hc])).imp
  · intro h; linarith
  · intro h; linarith

end OMA.X_mo_20814

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := OMA.X_mo_20814.result
