import OMAStatements.S_mo_223780

namespace OMA.S_mo_223780

-- Reduce integer numerator products modulo five to recover their first letter.
def raw (k : ℕ) (w : List (Fin 3)) : Mat ℤ := (w.map (numerator k)).prod

def Cross (P Q : Mat ℤ) : Prop := ∀ a b d e, P a b * Q d e = Q a b * P d e

private theorem num_entry (k : ℕ) (i : Fin 3) (a b : Fin 2) : numerator k i a b = (5*(k:ℤ)) * C i a b + tag i a b := by
  unfold numerator
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private def modFive (P : Mat ℤ) : Mat (ZMod 5) := fun a b => (P a b : ZMod 5)

private def residueTag (i : Fin 3) : Mat (ZMod 5) := !![1, 0; (i.val : ZMod 5), 0]

private theorem modFive_mul (P Q : Mat ℤ) : modFive (P * Q) = modFive P * modFive Q := by
  ext a b
  simp [modFive, Matrix.mul_apply, Fin.sum_univ_two]

private theorem modFive_numerator (k : ℕ) (i : Fin 3) :
    modFive (numerator k i) = residueTag i := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [modFive, num_entry, tag, residueTag, h5]

private theorem residueTag_mul (i j : Fin 3) : residueTag i * residueTag j = residueTag i := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [residueTag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem firstTag (k : ℕ) (i : Fin 3) (u : List (Fin 3)) :
    modFive (raw k (i :: u)) = residueTag i := by
  induction u generalizing i with
  | nil => simpa [raw] using modFive_numerator k i
  | cons j v ih =>
    change modFive (numerator k i * raw k (j :: v)) = residueTag i
    rw [modFive_mul, modFive_numerator, ih, residueTag_mul]

private theorem cross5 {P Q : Mat ℤ} (h : Cross P Q) (a b d e : Fin 2) :
    modFive P a b * modFive Q d e = modFive Q a b * modFive P d e := by
  simpa only [modFive, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod 5)) (h a b d e)

theorem letter (k : ℕ) (i j : Fin 3) (u v : List (Fin 3))
    (h : Cross (raw k (i :: u)) (raw k (j :: v))) : i = j := by
  have hz := cross5 h 1 0 0 0
  rw [firstTag, firstTag] at hz
  have he : (i.val : ZMod 5) = (j.val : ZMod 5) := by simpa [residueTag] using hz
  revert he
  fin_cases i <;> fin_cases j <;> decide

theorem nonempty_not_scalar (k : ℕ) (i : Fin 3) (u : List (Fin 3)) :
    ¬ Cross (raw k (i :: u)) 1 := by
  intro h
  have hz := cross5 h 0 0 1 1
  rw [firstTag] at hz
  revert hz
  fin_cases i <;> decide

-- Clearing denominators carries rational proportionality to integral cross identities.
private lemma raw_entry_scale (k : ℕ) (hk : 0 < k) (w : List (Fin 3)) (a b : Fin 2) :
    ((raw k w a b : ℤ) : ℚ) = (500 * (k : ℚ)) ^ w.length *
      (w.map (approxMat k)).prod a b := by
  have hq : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  induction w generalizing a b with
  | nil =>
    by_cases h : a = b <;> simp [raw, Matrix.one_apply, h]
  | cons i w ih =>
    change (((numerator k i * raw k w) a b : ℤ) : ℚ) =
      (500 * (k : ℚ)) ^ (w.length + 1) *
        ((approxMat k i * (w.map (approxMat k)).prod) a b)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, ih,
      approxMat, pow_succ]
    field_simp [hq] <;> ring

theorem propRaw (k : ℕ) (hk : 0 < k) (u v : List (Fin 3)) (c : ℚ) (_hc : c ≠ 0)
    (h : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod) :
    Cross (raw k u) (raw k v) := by
  intro a b d e
  have h1 := congrArg (fun A : Mat ℚ => A a b) h
  have h2 := congrArg (fun A : Mat ℚ => A d e) h
  change (u.map (approxMat k)).prod a b = c * (v.map (approxMat k)).prod a b at h1
  change (u.map (approxMat k)).prod d e = c * (v.map (approxMat k)).prod d e at h2
  have hh : ((raw k u a b : ℤ) : ℚ) * (raw k v d e : ℚ) =
      (raw k v a b : ℚ) * (raw k u d e : ℚ) := by
    rw [raw_entry_scale k hk u a b, raw_entry_scale k hk v d e,
      raw_entry_scale k hk v a b, raw_entry_scale k hk u d e, h1, h2]
    ring
  exact_mod_cast hh

private theorem near (k : ℕ) (hk : 0 < k) (ε : ℚ) (hb : 2 < ε * (500 * (k : ℚ))) :
    ∀ i a b, |approxMat k i a b - fern i a b| < ε := by
  intro i a b
  have hp : (0:ℚ) < 500 * (k:ℚ) := by positivity
  have hh : approxMat k i a b - fern i a b = (tag i a b : ℚ)/(500*(k:ℚ)) := by
    simp [approxMat, fern, num_entry]
    field_simp <;> ring
  rw [hh, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have ht : |(tag i a b : ℚ)| ≤ 2 := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [tag]
  exact ht.trans_lt hb

private theorem det_ne (k : ℕ) (hk : 0 < k) (i : Fin 3) : (approxMat k i).det ≠ 0 := by
  have hk' : 0 < (k:ℚ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k:ℚ) := by exact_mod_cast hk
  fin_cases i <;> simp [Matrix.det_fin_two, approxMat, num_entry, C, tag] <;>
    field_simp <;> intro h <;> nlinarith [sq_nonneg ((k:ℚ)-1)]

private theorem projective_free (k : ℕ) (hk : 0<k) (u v : List (Fin 3)) (c : ℚ) (hc : c≠0)
    (h : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v =>
      have hx := propRaw k hk [] (j::v) c hc h
      exact False.elim (nonempty_not_scalar k j v (fun a b d e => (hx a b d e).symm))
  | cons i u ih =>
    cases v with
    | nil => exact False.elim (nonempty_not_scalar k i u (propRaw k hk _ _ c hc h))
    | cons j v =>
      have hij := letter k i j u v (propRaw k hk _ _ c hc h)
      subst j
      have hunit : IsUnit (approxMat k i) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_ne k hk i))
      simp only [List.map_cons, List.prod_cons] at h
      rw [← mul_smul_comm] at h
      have ht := hunit.mul_left_cancel h
      exact congrArg (List.cons i) (ih v ht)

end OMA.S_mo_223780

open OMA.S_mo_223780

theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  have hk : 0 < n+1 := by omega
  refine ⟨n+1,hk,near _ hk ε ?_,det_ne _ hk,projective_free _ hk⟩
  have hn' := (div_lt_iff₀ hε).1 hn
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (n:ℚ) by positivity) hε.le]
