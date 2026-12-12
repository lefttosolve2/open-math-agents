import FormalConjectures.OEIS.«368630»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/proofs/OeisA368630.a_2.lean (via LTS Wiki)
/-!
Reuse the integral generating-series construction from the cited proof of a_2.
The fixed-point identity follows from one subtraction of divisibility bounds;
the generating equation is proved by injectivity of substitution, avoiding
an explicit reverse-composition identity. Coefficient one then gives a_1.
The new construction is also shorter than the version in PR #153881.
-/
-- Credit: @hatoo

open PowerSeries Finset

namespace G368630
noncomputable section

lemma cs (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) = ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero' (by simp)), finsum_eq_sum_of_support_subset _
    (s := range (n + 1)) fun k hk => by
      contrapose! hk; simp_all [mul_pow, coeff_X_pow_mul']]
  exact sum_congr rfl fun k hk => by
    simp [mul_pow, coeff_X_pow_mul', show k ≤ n by simpa using hk]

def Hz (F : ℚ⟦X⟧) : Prop := ∀ n, ∃ z : ℤ, (n.factorial : ℚ) * coeff n F = z

lemma hm {F G : ℚ⟦X⟧} (hF : Hz F) (hG : Hz G) : Hz (F * G) := fun n => by
  choose f hf using hF
  choose g hg using hG
  refine ⟨∑ p ∈ antidiagonal n, n.choose p.1 * f p.1 * g p.2, ?_⟩
  rw [coeff_mul, mul_sum]
  push_cast
  refine sum_congr rfl fun ⟨i, j⟩ hp => ?_
  obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [← hf, ← hg, Nat.cast_add_choose]
  field_simp

lemma hp {F : ℚ⟦X⟧} (hF : Hz F) (k : ℕ) : Hz (F ^ k) := by
  induction k with
  | zero => intro n; cases n <;> simp [coeff_one] <;> norm_cast <;> simp
  | succ k ih => exact pow_succ F k ▸ hm ih hF

lemma hsub {F D : ℚ⟦X⟧} (hF : Hz F) (hD : Hz D) : Hz (F.subst (X * D)) := fun n => by
  choose f hf using hF
  choose g hg using fun k => hp hD k
  refine ⟨∑ k ∈ range (n + 1), n.choose k * f k * g k (n - k), ?_⟩
  rw [cs, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [← hf, ← hg, Nat.cast_choose ℚ (by simpa using hk)]
  field_simp

lemma he : Hz (exp ℚ) := fun n => ⟨1, by simp [coeff_exp, Nat.factorial_ne_zero]⟩


lemma hs (D : ℚ⟦X⟧) : HasSubst (X * D) := .of_constantCoeff_zero' (by simp)

lemma K (h : ℚ⟦X⟧) {a b : ℚ⟦X⟧} {e : ℕ} (ha : HasSubst a) (hb : HasSubst b)
    (H : X ^ e ∣ a - b) : X ^ e ∣ h.subst a - h.subst b := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  rw [map_sub, coeff_subst' ha, coeff_subst' hb, sub_eq_zero]
  refine finsum_congr fun k => ?_
  obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow a b k)
  rw [sub_eq_iff_eq_add.1 hq]
  simp [coeff_X_pow_mul', hn.not_ge]

lemma O {f D : ℚ⟦X⟧} {m : ℕ} (h : X ^ m ∣ f) : X ^ m ∣ f.subst (X * D) := by
  obtain ⟨q, rfl⟩ := h
  rw [subst_mul (hs D), subst_pow (hs D), subst_X (hs D), mul_pow, mul_assoc]
  exact dvd_mul_right _ _

def Φ (B : ℚ⟦X⟧) : ℚ⟦X⟧ := subst (X * B ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)

lemma ct {B C : ℚ⟦X⟧} {n : ℕ} (h : X ^ n ∣ B - C) : X ^ (n + 1) ∣ Φ B - Φ C := by
  have e (k : ℕ) : X ^ (n + 1) ∣ X * B ^ k - X * C ^ k := by
    rw [← mul_sub, pow_succ']; exact mul_dvd_mul_left X (h.trans (sub_dvd_pow_sub_pow _ _ _))
  rw [Φ, Φ, ← sub_add_sub_cancel _ (subst (X * C ^ 2) (subst (X * B ^ 3) (exp ℚ) : ℚ⟦X⟧)),
    ← subst_sub (hs _)]
  exact dvd_add (K _ (hs _) (hs _) (e 2)) (O (K _ (hs _) (hs _) (e 3)))

def it : ℕ → ℚ⟦X⟧
  | 0 => 1
  | k + 1 => Φ (it k)

lemma itd (k : ℕ) : X ^ k ∣ it (k + 1) - it k := by
  induction k with
  | zero => simp
  | succ k ih => exact ct ih

lemma stab {n m : ℕ} (h : n ≤ m) : X ^ n ∣ it m - it n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [← sub_add_sub_cancel _ (it m)]
    exact dvd_add ((pow_dvd_pow X (by omega)).trans (itd m)) ih

def L : ℚ⟦X⟧ := mk fun n => coeff n (it (n + 1))

lemma La (n : ℕ) : X ^ n ∣ L - it n := X_pow_dvd_iff.2 fun k hk => by
  have := X_pow_dvd_iff.1 (stab (show k + 1 ≤ n by omega)) k (by omega)
  simp [L] at this ⊢
  linarith

lemma Lf : Φ L = L := by
  ext n
  have := X_pow_dvd_iff.1 ((ct (La (n + 1))).sub (La (n + 2))) n (by omega)
  simpa [it, sub_eq_zero] using this

lemma Lz : Hz L := fun n => by
  have (k : ℕ) : Hz (it k) := by
    induction k with
    | zero => simpa [it] using hp he 0
    | succ k ih => exact hsub (hsub he (hp ih 3)) (hp ih 2)
  simpa [L] using this (n + 1) n

lemma L0 : constantCoeff L = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [L, it, Φ, cs, coeff_exp]


lemma sp : ∃ c, OeisA368630.IsGeneratingSequence c := by
  set F : ℚ⟦X⟧ := subst (X * L ^ 3) (exp ℚ) with hF
  choose c hc using hsub he (hp Lz 3)
  have hE : OeisA368630.egf c = F := by
    ext n; simp [OeisA368630.egf, ← hc, Nat.factorial_ne_zero, F]
  refine ⟨c, ?_⟩
  rw [OeisA368630.IsGeneratingSequence, hE]
  have hF0 : constantCoeff F = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hF, cs]; simp
  have hL : subst (X * L ^ 2) F = L := Lf
  have hiF : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F (by simp [hF0])
  have hi : subst (X * L ^ 2) F⁻¹ * L = 1 := by
    have := congrArg (subst (X * L ^ 2)) hiF
    rwa [subst_mul (hs _), hL, ← coe_substAlgHom (hs _), map_one, coe_substAlgHom] at this
  have hGH : subst (X * L ^ 2) (X * F⁻¹ ^ 2) = X := by
    rw [subst_mul (hs _), subst_X (hs _), subst_pow (hs _)]
    linear_combination X * (subst (X * L ^ 2) F⁻¹ * L + 1) * hi
  have hu : IsUnit (coeff 1 (X * L ^ 2)) := by simp [coeff_succ_X_mul, L0]
  have hJ := HasSubst.substInvOfIsUnit _ hu
  have hHJ := subst_substInvOfIsUnit_right (X * L ^ 2) (by simp) hu
  refine ⟨hF0, ?_⟩
  apply_fun fun Q : ℚ⟦X⟧ => Q.subst (X * L ^ 2)
  · dsimp only
    rw [subst_comp_subst_apply (hs _) (hs _) F, hGH, X_subst,
      subst_comp_subst_apply (hs _) (hs _), subst_mul (hs _), subst_X (hs _), hL]
    simpa only [mul_assoc, ← pow_succ] using hF
  · intro A B hab
    have := congrArg (subst ((X * L ^ 2).substInvOfIsUnit hu)) hab
    simpa only [subst_comp_subst_apply (hs _) hJ, hHJ, X_subst] using this

end
end G368630

open PowerSeries in
theorem OMA.solution : type_of% @OeisA368630.a_1 := by
  have hs : OeisA368630.IsGeneratingSequence OeisA368630.a :=
    Classical.epsilon_spec G368630.sp
  have h1 := congrArg (coeff 1) hs.2
  rw [G368630.cs, G368630.cs] at h1
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff,
    constantCoeff_inv, hs.1] at h1
  exact_mod_cast (show (OeisA368630.a 1 : ℚ) = 1 by simpa [OeisA368630.egf] using h1)
