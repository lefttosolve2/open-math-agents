import FormalConjectures.OEIS.«396843»

open PowerSeries

noncomputable section

def u (f : ℤ⟦X⟧) := X * f - 3 * X * f ^ 2

def o (f : ℤ⟦X⟧) : ℤ⟦X⟧ := f.subst (u f)

lemma hs (f : ℤ⟦X⟧) : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma K (h f g : ℤ⟦X⟧) (e : ℕ) (H : X ^ e ∣ u f - u g) : X ^ e ∣ h.subst (u f) - h.subst (u g) := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  simp only [map_sub, coeff_subst' (hs _), sub_eq_zero]
  refine finsum_congr fun k => ?_
  obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow _ _ k)
  simp [sub_eq_iff_eq_add.1 hq, coeff_X_pow_mul', hn.not_ge]

lemma L {f g : ℤ⟦X⟧} {k : ℕ} (hg : X ^ 2 ∣ g - X) (H : X ^ (k + 2) ∣ f - g) :
    X ^ (k + 4) ∣ o f - o g - X * (f - g) := by
  obtain ⟨q, hq⟩ := H
  obtain ⟨r, hr⟩ := hg
  obtain ⟨g, rfl⟩ : X ∣ g := ⟨X * r + 1, by linear_combination hr⟩
  obtain rfl := eq_add_of_sub_eq hq
  obtain ⟨E, hE⟩ := K r (X ^ (k + 2) * q + X * g) (X * g) (k + 3)
    ⟨q * (1 - 3 * (X ^ (k + 2) * q + 2 * X * g)), by unfold u; ring⟩
  have e1 := congrArg (subst (u (X ^ (k + 2) * q + X * g))) hr
  have e2 := congrArg (subst (u (X * g))) hr
  simp only [o, subst_mul (hs _), subst_sub (hs _), subst_pow (hs _), subst_X (hs _),
    subst_add (hs _)] at e1 e2 ⊢
  generalize subst (u (X ^ (k + 2) * q + X * g)) r = A at *
  generalize subst (u (X ^ (k + 2) * q + X * g)) q = Q at *
  have hp : u (X ^ (k + 2) * q + X * g) ^ (k + 2) = (X ^ 2) ^ (k + 2) *
      (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2) ^ (k + 2) := by
    rw [← mul_pow]; unfold u; ring
  unfold u at *
  exact ⟨X ^ k * (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2) ^ (k + 2) * Q -
      3 * q * (X ^ (k + 1) * q + 2 * g) + q * (1 - 3 * (X ^ (k + 2) * q + 2 * X * g)) * X *
        (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2 + g - 3 * X * g ^ 2) * A +
      X ^ 3 * (g - 3 * X * g ^ 2) ^ 2 * E,
    by linear_combination e1 - e2 + X ^ 4 * (g - 3 * X * g ^ 2) ^ 2 * hE + Q * hp⟩

def st : ℕ → ℤ⟦X⟧
  | 0 => X
  | n + 1 => st n - C (coeff (n + 3) (o (st n))) * X ^ (n + 2)

lemma stab {n m : ℕ} (h : n ≤ m) : X ^ (n + 2) ∣ st m - st n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [st, sub_right_comm]; exact dvd_sub ih ((pow_dvd_pow X (by omega)).mul_left _)

lemma stc (n : ℕ) : X ^ (n + 3) ∣ o (st n) - X ^ 2 := by
  induction n with
  | zero => exact ⟨-3, by rw [st, o, subst_X (hs _)]; unfold u; ring⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨W, hW⟩ := L (f := st (n + 1)) (stab n.zero_le)
      ⟨-C (coeff (n + 3) (o (st n))), by rw [st]; ring⟩
    have := congrArg (coeff (n + 3)) hq
    simp [coeff_X_pow, coeff_X_pow_mul'] at this
    exact ⟨W + mk fun p => coeff (p + 1) q, by
      rw [st] at *
      linear_combination hW + hq + X ^ (n + 3) * (eq_X_mul_shift_add_const q - congrArg C this)⟩

def se := mk fun n => coeff n (st n)

lemma sea (n : ℕ) : X ^ (n + 2) ∣ se - st n := X_pow_dvd_iff.2 fun k hk => by
  rw [map_sub, se, coeff_mk]
  rcases le_total k n with h | h <;> have := X_pow_dvd_iff.1 (stab h) k (by omega) <;>
    simp at this <;> linarith

lemma seo : o se = X ^ 2 := by
  ext n
  obtain ⟨W, hW⟩ := L (stab n.zero_le) (sea n)
  obtain ⟨q, hq⟩ := stc n
  obtain ⟨p, hp⟩ := sea n
  simpa [sub_eq_zero] using X_pow_dvd_iff.1
    (⟨X * W + p + q, by linear_combination hW + hq + X * hp⟩ : X ^ (n + 3) ∣ o se - X ^ 2) n (by omega)

lemma hS : OeisA396843.SourceEquation OeisA396843.series :=
  Classical.epsilon_spec ⟨se, by simp [se, st], by simp [se, st, coeff_mul_X_pow'], seo⟩

lemma U (g : ℤ⟦X⟧) (hg : X ^ 2 ∣ g - X) (k : ℕ) (h : X ^ (k + 3) ∣ X ^ 2 - o g) :
    X ^ (k + 2) ∣ OeisA396843.series - g := by
  induction k with
  | zero => simpa using dvd_sub (X_pow_dvd_iff.2 (fun n hn => by
      interval_cases n <;> simp [hS.1, hS.2.1]) : X ^ 2 ∣ OeisA396843.series - X) hg
  | succ k ih =>
    obtain ⟨W, hW⟩ := L hg (ih ((pow_dvd_pow X (by omega)).trans h))
    obtain ⟨V, hV⟩ := h
    exact (mul_dvd_mul_iff_left X_ne_zero).1 ⟨V - W, by
      have : o OeisA396843.series = X ^ 2 := hS.2.2
      linear_combination hV - hW + this⟩

@[simp] lemma cn {n : ℕ} (m : ℕ) [m.AtLeastTwo] (h : n ≠ 0) : coeff n (no_index (OfNat.ofNat m : ℤ⟦X⟧)) = 0 := by
  rw [← map_ofNat C m, coeff_C, if_neg h]

theorem OMA.solution : type_of% @OeisA396843.a_5 := by
  have h := U (X + 3 * X ^ 2 + 15 * X ^ 3 + 117 * X ^ 4 + 975 * X ^ 5)
    ⟨3 + 15 * X + 117 * X ^ 2 + 975 * X ^ 3, by ring⟩ 4 ?_
  · simpa [OeisA396843.a, coeff_X, coeff_mul_X_pow', sub_eq_zero, map_ofNat] using X_pow_dvd_iff.1 h 5 (by omega)
  rw [o, ← coe_substAlgHom (hs _)]
  simp only [map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X (hs _)]
  refine X_pow_dvd_iff.2 fun n hn => ?_
  unfold u
  ring_nf
  interval_cases n <;> simp [coeff_X_pow_mul', map_ofNat]
