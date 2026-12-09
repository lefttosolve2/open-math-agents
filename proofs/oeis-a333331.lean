import OMAStatements.S_oeis_a333331
import Mathlib

namespace OMA.Aux151

section PSsec
open PowerSeries Finset

namespace W151PS

def coeff_pow_of_lt (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) {m d : ℕ} (h : m < d) :
    coeff m (T ^ d) = 0 := by
  have hX : (X : ℚ⟦X⟧) ∣ T := X_dvd_iff.mpr hT0
  have : (X : ℚ⟦X⟧) ^ d ∣ T ^ d := pow_dvd_pow_of_dvd hX d
  exact X_pow_dvd_iff.mp this m h

def coeff_subst_fin (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) (f : ℚ⟦X⟧) (m : ℕ) :
    coeff m (subst T f) = ∑ d ∈ range (m + 1), coeff d f * coeff m (T ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hT0)]
  rw [finsum_eq_sum_of_support_subset _ (s := range (m + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    exact hd (by rw [coeff_pow_of_lt T hT0 (by omega), mul_zero])

/-- `[x^m] (e^T)^c = c (c+m)^(m-1) / m!` for `m ≥ 1`. -/
def eT_pow_coeff (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0)
    (hT : T = X * subst T (exp ℚ)) :
    ∀ m c : ℕ, coeff m ((subst T (exp ℚ)) ^ c) =
      if m = 0 then 1 else (c : ℚ) * ((c : ℚ) + m) ^ (m - 1) / (m.factorial : ℚ) := by
  have hS : HasSubst T := HasSubst.of_constantCoeff_zero' hT0
  set S : ℚ⟦X⟧ := subst T (exp ℚ) with hSdef
  -- general expansion
  have hexp : ∀ m c : ℕ, coeff m (S ^ c) =
      ∑ d ∈ range (m + 1), (c : ℚ) ^ d / (d.factorial : ℚ) * coeff (m - d) (S ^ d) := by
    intro m c
    rw [hSdef, ← subst_pow hS, exp_pow_eq_rescale_exp, coeff_subst_fin T hT0]
    apply sum_congr rfl
    intro d hd
    rw [coeff_rescale, coeff_exp]
    have hTd : T ^ d = X ^ d * S ^ d := by rw [← mul_pow, ← hT]
    rw [hTd]
    have hdm : d ≤ m := by simp at hd; omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + d := ⟨m - d, by omega⟩
    rw [coeff_X_pow_mul, show k + d - d = k by omega]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Algebra.algebraMap_self]
    ring
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hexp]; simp
  rw [hexp, if_neg (by omega)]
  rw [sum_range_succ', pow_zero, Nat.sub_zero, pow_zero]
  rw [coeff_one, if_neg (by omega), mul_zero, add_zero]
  have key : ∀ d ∈ range m, (c : ℚ) ^ (d + 1) / ((d + 1).factorial : ℚ) *
      coeff (m - (d + 1)) (S ^ (d + 1))
      = ((m - 1).choose d : ℚ) * (c : ℚ) ^ (d + 1) * (m : ℚ) ^ (m - 1 - d) / (m.factorial : ℚ) := by
    intro d hd
    simp only [mem_range] at hd
    rw [ih (m - (d + 1)) (by omega)]
    have hch : ((m - 1).choose d : ℚ) * (d.factorial : ℚ) * ((m - 1 - d).factorial : ℚ)
        = ((m - 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    have hmf : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
      rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring_nf
    have hdf : ((d + 1).factorial : ℚ) = ((d : ℚ) + 1) * (d.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hd0 : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have hk0 : ((m - 1 - d).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    by_cases hk : m - (d + 1) = 0
    · have hdm : d = m - 1 := by omega
      subst hdm
      rw [if_pos hk, show m - 1 - (m - 1) = 0 by omega, pow_zero, Nat.choose_self]
      rw [show m - 1 + 1 = m by omega]
      simp
    · rw [if_neg hk]
      have hk' : m - (d + 1) = (m - 1 - d - 1) + 1 := by omega
      have hmm : ((↑(d + 1) : ℚ) + ↑(m - (d + 1))) = (m : ℚ) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [hmm, show m - (d + 1) - 1 = m - 1 - d - 1 by omega, show m - (d + 1) = m - 1 - d by omega]
      have hpow : (m : ℚ) ^ (m - 1 - d) = (m : ℚ) * (m : ℚ) ^ (m - 1 - d - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow, hmf, ← hch, hdf]
      have hc0 : ((m - 1).choose d : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      push_cast
      field_simp
  rw [sum_congr rfl key, ← sum_div]
  congr 1
  rw [add_pow, mul_sum, show m - 1 + 1 = m by omega]
  apply sum_congr rfl
  intro i _
  ring

/-- coefficientwise-finite sum of a family with `order (F j) ≥ j` -/
noncomputable def ssum (F : ℕ → ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun m => ∑ j ∈ range (m + 1), coeff m (F j)

def ssum_mul (F : ℕ → ℚ⟦X⟧) (hF : ∀ j m, m < j → coeff m (F j) = 0) (P : ℚ⟦X⟧) (n : ℕ) :
    coeff n (P * ssum F) = ∑ j ∈ range (n + 1), coeff n (P * F j) := by
  simp only [coeff_mul, ssum, coeff_mk]
  have : ∀ p ∈ (antidiagonal n : Finset (ℕ × ℕ)), coeff p.1 P * ∑ j ∈ range (p.2 + 1), coeff p.2 (F j)
      = ∑ j ∈ range (n + 1), coeff p.1 P * coeff p.2 (F j) := by
    intro p hp
    rw [mul_sum]
    have hp2 : p.2 ≤ n := by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega
    apply sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j hj hj'
      simp only [mem_range] at hj hj'
      rw [hF j p.2 (by omega), mul_zero]
  rw [sum_congr rfl this, sum_comm]

def X_pow_mul_coeff_lt (k m : ℕ) (G : ℚ⟦X⟧) (h : m < k) : coeff m (X ^ k * G) = 0 := by
  rw [coeff_X_pow_mul']; simp; omega

/-- uniqueness for `F' = F * P` -/
def ode_unique (P F G : ℚ⟦X⟧) (hF : d⁄dX ℚ F = F * P) (hG : d⁄dX ℚ G = G * P)
    (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simpa using h0
  have h1 : coeff n (d⁄dX ℚ F) = coeff n (d⁄dX ℚ G) := by
    rw [hF, hG, coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1 (by omega)]
  rw [coeff_derivative, coeff_derivative] at h1
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  exact mul_right_cancel₀ this h1

/-- telescoping arithmetic -/
def tele (n c : ℕ) :
    ∑ k ∈ range (n + 1), (if n - k = 0 then (1 : ℚ) else
      ((c + k : ℕ) : ℚ) * (((c + k : ℕ) : ℚ) + ((n - k : ℕ) : ℚ)) ^ (n - k - 1) / ((n - k).factorial : ℚ))
      = ((n : ℚ) + c) ^ n / (n.factorial : ℚ) := by
  let a : ℕ → ℚ := fun k => ((n : ℚ) + c) ^ (n - k) / ((n - k).factorial : ℚ)
  have hstep : ∀ k ∈ range n, (if n - k = 0 then (1 : ℚ) else
      ((c + k : ℕ) : ℚ) * (((c + k : ℕ) : ℚ) + ((n - k : ℕ) : ℚ)) ^ (n - k - 1) / ((n - k).factorial : ℚ))
      = a k - a (k + 1) := by
    intro k hk
    simp only [mem_range] at hk
    rw [if_neg (by omega)]
    simp only [a]
    have e1 : (((c + k : ℕ) : ℚ) + ((n - k : ℕ) : ℚ)) = (n : ℚ) + c := by
      rw [← Nat.cast_add]; push_cast [show c + k + (n - k) = n + c by omega]; ring
    rw [e1]
    have hf : ((n - k).factorial : ℚ) = ((n - k : ℕ) : ℚ) * ((n - (k + 1)).factorial : ℚ) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hp : ((n : ℚ) + c) ^ (n - k) = ((n : ℚ) + c) * ((n : ℚ) + c) ^ (n - (k + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hf, hp, show n - k - 1 = n - (k + 1) by omega]
    have h0 : ((n - (k + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h1 : ((n - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
    have h2 : ((n - k : ℕ) : ℚ) = (n : ℚ) - k := by rw [Nat.cast_sub (by omega)]
    field_simp
    rw [h2]; push_cast; ring
  rw [sum_range_succ, sum_congr rfl hstep, sum_range_sub' a n]
  simp [a]

section TT

/-- `V c = e^{cT} / (1 - T)` -/
noncomputable def Vc (T : ℚ⟦X⟧) (c : ℕ) : ℚ⟦X⟧ := ssum fun k => X ^ k * (subst T (exp ℚ)) ^ (c + k)

def Vc_coeff (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) (hT : T = X * subst T (exp ℚ)) (c n : ℕ) : coeff n (Vc T c) = ((n : ℚ) + c) ^ n / (n.factorial : ℚ) := by
  rw [Vc, ssum, coeff_mk, ← tele n c]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [coeff_X_pow_mul, eT_pow_coeff T hT0 hT, show m + k - k = m by omega]

def Vc_mul (T : ℚ⟦X⟧) (hT : T = X * subst T (exp ℚ)) (c : ℕ) : (1 - T) * Vc T c = (subst T (exp ℚ)) ^ c := by
  ext n
  rw [Vc, ssum_mul _ (fun j m h => X_pow_mul_coeff_lt j m _ h)]
  set S := subst T (exp ℚ)
  have : ∀ k ∈ range (n + 1), coeff n ((1 - T) * (X ^ k * S ^ (c + k)))
      = coeff n (X ^ k * S ^ (c + k)) - coeff n (X ^ (k + 1) * S ^ (c + (k + 1))) := by
    intro k _
    rw [← map_sub]; congr 1
    conv_lhs => rw [hT]
    ring
  rw [sum_congr rfl this, sum_range_sub']
  rw [X_pow_mul_coeff_lt (n + 1) n _ (by omega)]
  simp

def Q_eq (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) : subst (-(C (1 / 2 : ℚ) * T ^ 2)) (exp ℚ) =
    ssum fun j => C ((-1 / 2 : ℚ) ^ j / (j.factorial : ℚ)) * T ^ (2 * j) := by
  have hq : constantCoeff (-(C (1 / 2 : ℚ) * T ^ 2)) = 0 := by simp [hT0]
  ext m
  rw [coeff_subst_fin _ hq, ssum, coeff_mk]
  apply sum_congr rfl
  intro d _
  rw [coeff_exp, show (-(C (1 / 2 : ℚ) * T ^ 2)) ^ d = C ((-1 / 2 : ℚ) ^ d) * T ^ (2 * d) by
    rw [neg_pow, mul_pow, ← pow_mul, ← map_pow,
      show ((-1 / 2 : ℚ)) ^ d = (-1) ^ d * (1 / 2) ^ d by rw [← mul_pow]; norm_num,
      map_mul, map_pow (C (R := ℚ)) (-1), map_neg, map_one]
    ring]
  rw [coeff_C_mul, coeff_C_mul]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Algebra.algebraMap_self, RingHom.id_apply]
  ring

def const_subst_exp (U : ℚ⟦X⟧) (hU : constantCoeff U = 0) :
    constantCoeff (subst U (exp ℚ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_fin U hU]
  simp

def R_eq (T : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) : subst (T - C (1 / 2 : ℚ) * T ^ 2) (exp ℚ) =
    subst T (exp ℚ) * subst (-(C (1 / 2 : ℚ) * T ^ 2)) (exp ℚ) := by
  have hU : constantCoeff (T - C (1 / 2 : ℚ) * T ^ 2) = 0 := by simp [hT0]
  have hq : constantCoeff (-(C (1 / 2 : ℚ) * T ^ 2)) = 0 := by simp [hT0]
  apply ode_unique (d⁄dX ℚ (T - C (1 / 2 : ℚ) * T ^ 2))
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hU), derivative_exp]
  · rw [Derivation.leibniz, derivative_subst (HasSubst.of_constantCoeff_zero' hq),
      derivative_subst (HasSubst.of_constantCoeff_zero' hT0), derivative_exp]
    simp only [smul_eq_mul, map_sub, map_neg, Derivation.leibniz, derivative_C, smul_zero, add_zero]
    ring
  · rw [map_mul, const_subst_exp _ hU, const_subst_exp _ hT0, const_subst_exp _ hq, mul_one]

end TT

noncomputable def zeta (n : ℕ) : ℚ := ∑ j ∈ range (n + 1),
  if 2 * j ≤ n then (-1 / 2 : ℚ) ^ j / (j.factorial : ℚ) * ((n : ℚ) + 1) ^ (n - 2 * j) /
    ((n - 2 * j).factorial : ℚ) else 0

def ps_final (ch : ℕ → ℕ) (h0 : ch 0 = 1)
    (hz : ∀ n, ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ch k * ch (n - k) = (n.factorial : ℚ) * zeta n)
    (T E : ℚ⟦X⟧) (hT0 : constantCoeff T = 0) (hT : T = X * subst T (exp ℚ))
    (hE0 : constantCoeff E = 1)
    (hE : E ^ 2 * (1 - T) = subst (T - C (1 / 2 : ℚ) * T ^ 2) (exp ℚ)) :
    ∀ n, (ch n : ℚ) = (n.factorial : ℚ) * coeff n E := by
  set A : ℚ⟦X⟧ := mk fun n => (ch n : ℚ) / (n.factorial : ℚ) with hA
  set S : ℚ⟦X⟧ := subst T (exp ℚ) with hS
  -- (a)
  have ha : ∀ n, coeff n (A * A) = zeta n := by
    intro n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [show zeta n = (n.factorial : ℚ) * zeta n / n.factorial by field_simp, ← hz n, sum_div]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    simp only [hA, coeff_mk]
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2 : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [← hch]
    field_simp
  -- (b)
  let G : ℕ → ℚ⟦X⟧ := fun j => C ((-1 / 2 : ℚ) ^ j / (j.factorial : ℚ)) * (X ^ (2 * j) * Vc T (2 * j + 1))
  have hGo : ∀ j m, m < j → coeff m (G j) = 0 := by
    intro j m h
    simp only [G, coeff_C_mul]
    rw [X_pow_mul_coeff_lt _ _ _ (by omega), mul_zero]
  have hb : A * A = ssum G := by
    ext m
    rw [ha, ssum, coeff_mk, zeta]
    apply sum_congr rfl
    intro j _
    simp only [G, coeff_C_mul]
    split_ifs with hj
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 2 * j := ⟨m - 2 * j, by omega⟩
      rw [hk, coeff_X_pow_mul, Vc_coeff T hT0 hT, show k + 2 * j - 2 * j = k by omega]
      push_cast
      ring
    · rw [X_pow_mul_coeff_lt _ _ _ (by omega), mul_zero]
  -- (c)
  have hc : (1 - T) * (A * A) = S * subst (-(C (1 / 2 : ℚ) * T ^ 2)) (exp ℚ) := by
    ext n
    rw [hb, Q_eq T hT0, ssum_mul _ hGo, ssum_mul]
    · apply sum_congr rfl
      intro j _
      congr 1
      simp only [G]
      have hV := Vc_mul T hT (2 * j + 1)
      calc (1 - T) * (C ((-1 / 2 : ℚ) ^ j / (j.factorial : ℚ)) * (X ^ (2 * j) * Vc T (2 * j + 1)))
          = C ((-1 / 2 : ℚ) ^ j / (j.factorial : ℚ)) * X ^ (2 * j) * ((1 - T) * Vc T (2 * j + 1)) := by ring
        _ = S * (C ((-1 / 2 : ℚ) ^ j / (j.factorial : ℚ)) * T ^ (2 * j)) := by
          rw [hV, ← hS]
          conv_rhs => rw [hT]
          ring
    · intro j m h
      rw [coeff_C_mul, coeff_pow_of_lt T hT0 (by omega), mul_zero]
  -- (d)
  have hd : E * E = A * A := by
    have h1 : (1 - T) * (E * E - A * A) = 0 := by
      rw [mul_sub, hc, ← R_eq T hT0, ← hE]; ring
    have h2 : (1 - T) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp [hT0] at this
    have := (mul_eq_zero.mp h1).resolve_left h2
    exact sub_eq_zero.mp this
  -- (e)
  have he : E = A := by
    have h1 : (E - A) * (E + A) = 0 := by
      rw [show (E - A) * (E + A) = E * E - A * A by ring, hd, sub_self]
    have h2 : E + A ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      rw [map_add, hE0, hA, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0] at this
      norm_num at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2)
  intro n
  rw [he, hA, coeff_mk]
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end W151PS

end PSsec

section C1sec
open Finset Classical

namespace W151

/-- number of elements of `I` whose ends meet `S` -/
noncomputable def rk {ι α : Type*} (I : Finset ι) (ends : ι → Sym2 α) (S : Finset α) : ℕ :=
  (I.filter fun i => ∃ v ∈ S, v ∈ ends i).card

/-- integer points `x ≥ 1` on `V` (zero off `V`) with `x(S) ≤ rk S` -/
noncomputable def P1 {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι)
    (ends : ι → Sym2 (Fin n)) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun v => if v ∈ V then Finset.Icc (1 : ℤ) I.card else {0}).filter
    fun x => ∀ S ⊆ V, ∑ v ∈ S, x v ≤ (rk I ends S : ℤ)

/-- `|V|`-subsets of `I` with a system of distinct representatives -/
noncomputable def Bases {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι)
    (ends : ι → Sym2 (Fin n)) : Finset (Finset ι) :=
  I.powerset.filter fun H => H.card = V.card ∧
    ∃ c : ι → Fin n, (∀ i ∈ H, c i ∈ ends i) ∧ Set.InjOn c (H : Set ι)

def Valid {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) :
    Prop := ∀ i ∈ I, ∀ v ∈ ends i, v ∈ V

/-- merge `w` into `u` -/
def contr {n : ℕ} (u w : Fin n) : Fin n → Fin n := fun x => if x = w then u else x

/-- remove vertex `v`: an edge `{v,a}` becomes the loop `{a,a}` -/
noncomputable def remv {n : ℕ} (v : Fin n) (e : Sym2 (Fin n)) : Sym2 (Fin n) :=
  if h : v ∈ e then s(Sym2.Mem.other h, Sym2.Mem.other h) else e

/-- elements left after removing vertex `v` via loop `l` -/
noncomputable def remI {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n))
    (v : Fin n) (l : ι) : Finset ι :=
  (I.erase l).filter fun i => ends i ≠ s(v, v)

/-- `g n s = n + (n-1) + ... + (n-s+1)` -/
def g (n s : ℕ) : ℕ := ∑ k ∈ range s, (n - k)

section P1DC

def rk_eq {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (S : Finset (Fin n)) :
    rk I ends S = (I.filter fun i => ∃ v ∈ S, v ∈ ends i).card := by
  unfold rk; congr

def mem_P1 {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I : Finset ι} {ends : ι → Sym2 (Fin n)} {x : Fin n → ℤ} :
    x ∈ P1 V I ends ↔ (∀ v, v ∉ V → x v = 0) ∧ (∀ v ∈ V, 1 ≤ x v) ∧
      ∀ S ⊆ V, ∑ v ∈ S, x v ≤ (rk I ends S : ℤ) := by
  unfold P1
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hb, hS⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, hS⟩
    · have := hb v; simp only [hv, if_false, Finset.mem_singleton] at this; exact this
    · have := hb v; simp only [hv, if_true, Finset.mem_Icc] at this; exact this.1
  · rintro ⟨h0, h1, hS⟩
    refine ⟨fun v => ?_, hS⟩
    by_cases hv : v ∈ V
    · simp only [hv, if_true, Finset.mem_Icc]
      refine ⟨h1 v hv, ?_⟩
      have := hS {v} (by simpa using hv)
      simp only [Finset.sum_singleton] at this
      have h2 : rk I ends {v} ≤ I.card := by rw [rk_eq]; exact card_filter_le _ _
      have h3 : ((rk I ends {v} : ℕ) : ℤ) ≤ (I.card : ℤ) := by exact_mod_cast h2
      linarith
    · simp [hv, h0 v hv]

def rk_le_card {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (S : Finset (Fin n)) :
    rk I ends S ≤ I.card := by rw [rk_eq]; exact card_filter_le _ _

def rk_mono {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) {S T : Finset (Fin n)} (h : S ⊆ T) :
    rk I ends S ≤ rk I ends T := by
  rw [rk_eq, rk_eq]
  apply card_le_card
  intro i
  simp only [mem_filter]
  rintro ⟨hi, y, hy, hy'⟩
  exact ⟨hi, y, h hy, hy'⟩

def rk_erase {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (S : Finset (Fin n)) {l : ι} (hl : l ∈ I) :
    rk (I.erase l) ends S + (if ∃ v ∈ S, v ∈ ends l then 1 else 0) = rk I ends S := by
  rw [rk_eq, rk_eq]
  rw [Finset.filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.2 ⟨hl, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

def rk_union_inter {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (X Y : Finset (Fin n)) :
    rk I ends (X ∪ Y) + rk I ends (X ∩ Y) ≤ rk I ends X + rk I ends Y := by
  rw [rk_eq, rk_eq, rk_eq, rk_eq]
  rw [← card_union_add_card_inter (I.filter fun i => ∃ v ∈ X, v ∈ ends i)]
  apply add_le_add
  · apply le_of_eq; congr 1; ext i; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hi, y, hy, hy'⟩
      rcases hy with hy | hy
      · exact Or.inl ⟨hi, y, hy, hy'⟩
      · exact Or.inr ⟨hi, y, hy, hy'⟩
    · rintro (⟨hi, y, hy, hy'⟩ | ⟨hi, y, hy, hy'⟩)
      · exact ⟨hi, y, Or.inl hy, hy'⟩
      · exact ⟨hi, y, Or.inr hy, hy'⟩
  · apply card_le_card; intro i; simp only [mem_filter, mem_inter]
    rintro ⟨hi, y, hy, hy'⟩
    exact ⟨⟨hi, y, hy.1, hy'⟩, ⟨hi, y, hy.2, hy'⟩⟩

def sum_upd {n : ℕ} (z : Fin n → ℤ) (v : Fin n) (t : ℤ) (S : Finset (Fin n)) :
    ∑ y ∈ S, Function.update z v t y = ∑ y ∈ S, z y + if v ∈ S then t - z v else 0 := by
  split_ifs with h
  · rw [← add_sum_erase S _ h, ← add_sum_erase S z h, Function.update_self,
      sum_congr rfl (fun y hy => Function.update_of_ne (ne_of_mem_erase hy) _ _)]
    ring
  · rw [add_zero]
    exact sum_congr rfl (fun y hy => Function.update_of_ne (by rintro rfl; exact h hy) _ _)

def meets_loop {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : (∃ y ∈ S, y ∈ s(v, v)) ↔ v ∈ S := by
  simp [Sym2.mem_iff]

def meets_remv {n : ℕ} {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) (e : Sym2 (Fin n)) :
    (∃ y ∈ S, y ∈ remv v e) ↔ ∃ y ∈ S, y ∈ e := by
  unfold remv
  split_ifs with h
  · have he := Sym2.other_spec h
    constructor
    · rintro ⟨y, hy, hy'⟩
      rw [Sym2.mem_iff] at hy'
      have : y = Sym2.Mem.other h := by rcases hy' with h' | h' <;> exact h'
      exact ⟨y, hy, this ▸ Sym2.other_mem h⟩
    · rintro ⟨y, hy, hye⟩
      rw [← he, Sym2.mem_iff] at hye
      rcases hye with rfl | rfl
      · exact absurd hy hv
      · exact ⟨_, hy, Sym2.mem_mk_left _ _⟩
  · rfl

def rk_remI {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) {l : ι} {v : Fin n} (hlv : ends l = s(v, v))
    {S : Finset (Fin n)} (hS : v ∉ S) :
    rk (remI I ends v l) (fun i => remv v (ends i)) S = rk I ends S := by
  rw [rk_eq, rk_eq]; unfold remI
  congr 1
  ext i
  simp only [mem_filter, mem_erase]
  rw [meets_remv hS]
  constructor
  · rintro ⟨⟨⟨_, hi⟩, _⟩, hm⟩
    exact ⟨hi, hm⟩
  · rintro ⟨hi, hm⟩
    refine ⟨⟨⟨?_, hi⟩, ?_⟩, hm⟩
    · rintro rfl; rw [hlv, meets_loop] at hm; exact hS hm
    · intro h; rw [h, meets_loop] at hm; exact hS hm

def rk_erase_loop {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) {l : ι} (hl : l ∈ I) {v : Fin n}
    (hlv : ends l = s(v, v)) (S : Finset (Fin n)) :
    (rk (I.erase l) ends S : ℤ) + (if v ∈ S then 1 else 0) = rk I ends S := by
  have := rk_erase I ends S hl
  simp only [hlv, meets_loop] at this
  split_ifs at this ⊢ <;> push_cast [← this] <;> ring

def rk_erase_v_lt {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) {l : ι} (hl : l ∈ I) {v : Fin n}
    (hlv : ends l = s(v, v)) {S : Finset (Fin n)} (hvS : v ∈ S) :
    rk I ends (S.erase v) + 1 ≤ rk I ends S := by
  rw [rk_eq, rk_eq]
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨l, ?_, ?_⟩
    · simp only [mem_filter]; exact ⟨hl, v, hvS, by rw [hlv]; exact Sym2.mem_mk_left _ _⟩
    · simp only [mem_filter, not_and, not_exists]
      intro _ y hy hy'
      rw [hlv, Sym2.mem_iff] at hy'
      have : y = v := by rcases hy' with h | h <;> exact h
      exact (Finset.notMem_erase v S) (this ▸ (mem_of_mem_erase hy) |> fun _ => this ▸ hy)
  · intro i; simp only [mem_filter]
    rintro ⟨hi, y, hy, hy'⟩; exact ⟨hi, y, mem_of_mem_erase hy, hy'⟩

def P1_loop {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (l : ι) (hl : l ∈ I) (v : Fin n) (hlv : ends l = s(v, v)) :
    (P1 V I ends).card = (P1 V (I.erase l) ends).card +
      (P1 (V.erase v) (remI I ends v l) (fun i => remv v (ends i))).card := by
  have hvV : v ∈ V := hV l hl v (by rw [hlv]; exact Sym2.mem_mk_left _ _)
  have hsub : P1 V (I.erase l) ends ⊆ P1 V I ends := by
    intro x hx
    rw [mem_P1] at hx ⊢
    refine ⟨hx.1, hx.2.1, fun S hS => ?_⟩
    have h1 := hx.2.2 S hS
    have h2 := rk_erase_loop I ends hl hlv S
    split_ifs at h2 <;> linarith
  rw [← card_sdiff_add_card_eq_card hsub, add_comm]
  congr 1
  -- characterisation of the difference
  have hdiff : ∀ x, x ∈ P1 V I ends \ P1 V (I.erase l) ends ↔
      x ∈ P1 V I ends ∧ ∃ S ⊆ V, v ∈ S ∧ ∑ y ∈ S, x y = rk I ends S := by
    intro x
    rw [mem_sdiff]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      rw [mem_P1] at hx hx'
      by_contra hc
      push Not at hc
      apply hx'
      refine ⟨hx.1, hx.2.1, fun S hS => ?_⟩
      have h1 := hx.2.2 S hS
      have h2 := rk_erase_loop I ends hl hlv S
      by_cases hvS : v ∈ S
      · have := hc S hS hvS
        rw [if_pos hvS] at h2
        have : ∑ y ∈ S, x y < rk I ends S := lt_of_le_of_ne h1 this
        linarith
      · rw [if_neg hvS] at h2; linarith
    · rintro ⟨hx, S, hS, hvS, heq⟩
      refine ⟨hx, fun hx' => ?_⟩
      rw [mem_P1] at hx'
      have h1 := hx'.2.2 S hS
      have h2 := rk_erase_loop I ends hl hlv S
      rw [if_pos hvS] at h2
      linarith
  apply card_nbij (fun x => Function.update x v 0)
  · intro x hx
    rw [mem_coe, hdiff] at hx
    obtain ⟨hx, -⟩ := hx
    rw [mem_P1] at hx
    rw [mem_coe, mem_P1]
    dsimp only
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun S hS => ?_⟩
    · by_cases hyv : y = v
      · subst hyv; simp
      · rw [Function.update_of_ne hyv]; exact hx.1 y (fun h => hy (mem_erase.2 ⟨hyv, h⟩))
    · rw [Function.update_of_ne (ne_of_mem_erase hy)]; exact hx.2.1 y (mem_of_mem_erase hy)
    · have hvS : v ∉ S := fun h => (Finset.notMem_erase v V) (hS h)
      rw [sum_upd, if_neg hvS, add_zero, rk_remI I ends hlv hvS]
      exact hx.2.2 S (hS.trans (erase_subset _ _))
  · intro x1 hx1 x2 hx2 heq
    simp only [mem_coe, hdiff] at hx1 hx2
    have hne : ∀ y, y ≠ v → x1 y = x2 y := by
      intro y hy
      have := congrFun heq y
      simpa [Function.update_of_ne hy] using this
    have key : ∀ a b : Fin n → ℤ, (∀ y, y ≠ v → a y = b y) →
        (a ∈ P1 V I ends ∧ ∃ S ⊆ V, v ∈ S ∧ ∑ y ∈ S, a y = rk I ends S) →
        b ∈ P1 V I ends → b v ≤ a v := by
      intro a b hab ⟨_, S, hS, hvS, heqS⟩ hb
      rw [mem_P1] at hb
      have h1 := hb.2.2 S hS
      rw [← add_sum_erase S _ hvS] at h1 heqS
      have : ∑ y ∈ S.erase v, a y = ∑ y ∈ S.erase v, b y :=
        sum_congr rfl (fun y hy => hab y (ne_of_mem_erase hy))
      linarith
    have e1 := key x1 x2 hne hx1 hx2.1
    have e2 := key x2 x1 (fun y hy => (hne y hy).symm) hx2 hx1.1
    funext y
    by_cases hy : y = v
    · subst hy; linarith
    · exact hne y hy
  · intro z hz
    rw [mem_coe, mem_P1] at hz
    have hzv : z v = 0 := hz.1 v (Finset.notMem_erase v V)
    have hrem : ∀ S ⊆ V, v ∉ S → ∑ y ∈ S, z y ≤ rk I ends S := by
      intro S hS hvS
      rw [← rk_remI I ends hlv hvS]
      exact hz.2.2 S (fun y hy => mem_erase.2 ⟨fun h => hvS (h ▸ hy), hS hy⟩)
    -- good t
    have hgood : ∀ t : ℤ, 1 ≤ t → (∀ S ⊆ V, v ∈ S → ∑ y ∈ S, z y + t ≤ rk I ends S) →
        Function.update z v t ∈ P1 V I ends := by
      intro t ht hS
      rw [mem_P1]
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun S hSV => ?_⟩
      · have hyv : y ≠ v := fun h => hy (h ▸ hvV)
        rw [Function.update_of_ne hyv]; exact hz.1 y (fun h => hy (mem_of_mem_erase h))
      · by_cases hyv : y = v
        · subst hyv; simp [ht]
        · rw [Function.update_of_ne hyv]; exact hz.2.1 y (mem_erase.2 ⟨hyv, hy⟩)
      · rw [sum_upd, hzv]
        by_cases hvS : v ∈ S
        · rw [if_pos hvS, sub_zero]; exact hS S hSV hvS
        · rw [if_neg hvS, add_zero]; exact hrem S hSV hvS
    have h1 : Function.update z v 1 ∈ P1 V I ends := by
      refine hgood 1 le_rfl (fun S hSV hvS => ?_)
      have := hrem (S.erase v) ((erase_subset _ _).trans hSV) (Finset.notMem_erase v S)
      rw [← add_sum_erase S z hvS, hzv, zero_add]
      have h2 := rk_erase_v_lt I ends hl hlv hvS
      have h3 : ((rk I ends (S.erase v) : ℕ) : ℤ) + 1 ≤ (rk I ends S : ℤ) := by exact_mod_cast h2
      linarith
    set T := (Finset.Icc (1 : ℤ) I.card).filter (fun t => Function.update z v t ∈ P1 V I ends)
    have hT1 : (1 : ℤ) ∈ T := by
      rw [mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, ?_⟩, h1⟩
      have := Finset.card_pos.2 ⟨l, hl⟩
      exact_mod_cast this
    set t := T.max' ⟨1, hT1⟩
    have htT : t ∈ T := T.max'_mem _
    rw [mem_filter, Finset.mem_Icc] at htT
    refine ⟨Function.update z v t, ?_, ?_⟩
    · rw [mem_coe, hdiff]
      refine ⟨htT.2, ?_⟩
      by_contra hc
      push Not at hc
      -- then t+1 also works
      have hup : Function.update z v (t + 1) ∈ P1 V I ends := by
        refine hgood (t + 1) (by linarith [htT.1.1]) (fun S hSV hvS => ?_)
        have hx := (mem_P1.1 htT.2).2.2 S hSV
        rw [sum_upd, if_pos hvS, hzv, sub_zero] at hx
        have hne := hc S hSV hvS
        rw [sum_upd, if_pos hvS, hzv, sub_zero] at hne
        have : ∑ y ∈ S, z y + t < rk I ends S := lt_of_le_of_ne hx hne
        linarith
      have hmem : t + 1 ∈ T := by
        rw [mem_filter, Finset.mem_Icc]
        refine ⟨⟨by linarith [htT.1.1], ?_⟩, hup⟩
        have := (mem_P1.1 hup).2.2 {v} (by simpa using hvV)
        rw [sum_singleton, Function.update_self] at this
        have h4 : ((rk I ends {v} : ℕ) : ℤ) ≤ I.card := by exact_mod_cast rk_le_card I ends {v}
        linarith
      have := T.le_max' _ hmem
      linarith
    · funext y
      by_cases hy : y = v
      · subst hy; simp [hzv]
      · simp [Function.update_of_ne hy]


/-! ## edge deletion-contraction -/

def char2 {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I0 : Finset ι} {ends0 : ι → Sym2 (Fin n)} {u w : Fin n}
    (hu : u ∈ V) (hw : w ∈ V) (huw : u ≠ w) (x : Fin n → ℤ) :
    x ∈ P1 V I0 ends0 ↔
      ((∀ v, v ∉ V → x v = 0) ∧ (∀ v ∈ (V.erase u).erase w, 1 ≤ x v) ∧
        ∀ S ⊆ (V.erase u).erase w, ∑ y ∈ S, x y ≤ (rk I0 ends0 S : ℤ)) ∧
      1 ≤ x u ∧ 1 ≤ x w ∧
      (∀ S ⊆ (V.erase u).erase w, x u + ∑ y ∈ S, x y ≤ (rk I0 ends0 (insert u S) : ℤ)) ∧
      (∀ S ⊆ (V.erase u).erase w, x w + ∑ y ∈ S, x y ≤ (rk I0 ends0 (insert w S) : ℤ)) ∧
      (∀ S ⊆ (V.erase u).erase w,
        x u + x w + ∑ y ∈ S, x y ≤ (rk I0 ends0 (insert u (insert w S)) : ℤ)) := by
  have hW : ∀ {S}, S ⊆ (V.erase u).erase w → u ∉ S ∧ w ∉ S ∧ S ⊆ V := by
    intro S hS
    refine ⟨fun h => ?_, fun h => ?_, fun y hy => mem_of_mem_erase (mem_of_mem_erase (hS hy))⟩
    · have := hS h; simp at this
    · have := hS h; simp at this
  rw [mem_P1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, fun v hv => h1 v ((hW (singleton_subset_iff.2 hv)).2.2 (mem_singleton_self v)),
      fun S hS => h2 S (hW hS).2.2⟩, h1 u hu, h1 w hw, fun S hS => ?_, fun S hS => ?_,
      fun S hS => ?_⟩
    · obtain ⟨hu', _, hSV⟩ := hW hS
      have := h2 (insert u S) (insert_subset hu hSV)
      rwa [sum_insert hu'] at this
    · obtain ⟨_, hw', hSV⟩ := hW hS
      have := h2 (insert w S) (insert_subset hw hSV)
      rwa [sum_insert hw'] at this
    · obtain ⟨hu', hw', hSV⟩ := hW hS
      have := h2 (insert u (insert w S)) (insert_subset hu (insert_subset hw hSV))
      rw [sum_insert (by simp [huw, hu']), sum_insert hw'] at this
      linarith
  · rintro ⟨⟨h0, h1, h2⟩, hxu, hxw, hA, hB, hC⟩
    refine ⟨h0, fun v hv => ?_, fun S hS => ?_⟩
    · by_cases hvu : v = u
      · subst hvu; exact hxu
      by_cases hvw : v = w
      · subst hvw; exact hxw
      exact h1 v (mem_erase.2 ⟨hvw, mem_erase.2 ⟨hvu, hv⟩⟩)
    · set S' := (S.erase u).erase w with hS'
      have hS'W : S' ⊆ (V.erase u).erase w := by
        intro y hy
        rw [hS', mem_erase, mem_erase] at hy
        exact mem_erase.2 ⟨hy.1, mem_erase.2 ⟨hy.2.1, hS hy.2.2⟩⟩
      have hwS' : w ∉ S' := by simp [hS']
      by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
      · have hE : insert u (insert w S') = S := by
          rw [hS', insert_erase (mem_erase.2 ⟨huw.symm, hwS⟩), insert_erase huS]
        have := hC S' hS'W
        rw [← hE, sum_insert (by simp [huw, hS']), sum_insert hwS']
        linarith
      · have hE : insert u S' = S := by
          rw [hS', erase_eq_of_notMem (by simp [hwS]), insert_erase huS]
        have := hA S' hS'W
        rw [← hE, sum_insert (by simp [hS'])]
        exact this
      · have hE : insert w S' = S := by
          rw [hS', erase_eq_of_notMem huS, insert_erase hwS]
        have := hB S' hS'W
        rw [← hE, sum_insert hwS']
        exact this
      · have hE : S' = S := by
          rw [hS', erase_eq_of_notMem huS, erase_eq_of_notMem hwS]
        rw [← hE]; exact h2 S' hS'W

def char1 {ι : Type*} {n : ℕ} {V0 : Finset (Fin n)} {I0 : Finset ι} {ends0 : ι → Sym2 (Fin n)} {u : Fin n}
    (hu : u ∈ V0) (x : Fin n → ℤ) :
    x ∈ P1 V0 I0 ends0 ↔
      ((∀ v, v ∉ V0 → x v = 0) ∧ (∀ v ∈ V0.erase u, 1 ≤ x v) ∧
        ∀ S ⊆ V0.erase u, ∑ y ∈ S, x y ≤ (rk I0 ends0 S : ℤ)) ∧
      1 ≤ x u ∧ (∀ S ⊆ V0.erase u, x u + ∑ y ∈ S, x y ≤ (rk I0 ends0 (insert u S) : ℤ)) := by
  rw [mem_P1]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, fun v hv => h1 v (mem_of_mem_erase hv),
      fun S hS => h2 S (hS.trans (erase_subset _ _))⟩, h1 u hu, fun S hS => ?_⟩
    have hu' : u ∉ S := fun h => by have := hS h; simp at this
    have := h2 (insert u S) (insert_subset hu (hS.trans (erase_subset _ _)))
    rwa [sum_insert hu'] at this
  · rintro ⟨⟨h0, h1, h2⟩, hxu, hA⟩
    refine ⟨h0, fun v hv => ?_, fun S hS => ?_⟩
    · by_cases hvu : v = u
      · subst hvu; exact hxu
      exact h1 v (mem_erase.2 ⟨hvu, hv⟩)
    · have hS'W : S.erase u ⊆ V0.erase u := fun y hy =>
        mem_erase.2 ⟨ne_of_mem_erase hy, hS (mem_of_mem_erase hy)⟩
      by_cases huS : u ∈ S
      · have := hA (S.erase u) hS'W
        rw [← insert_erase huS, sum_insert (notMem_erase u S)]
        exact this
      · rw [← erase_eq_of_notMem huS]; exact h2 _ hS'W

def meets_edge {n : ℕ} (S : Finset (Fin n)) (u w : Fin n) :
    (∃ y ∈ S, y ∈ s(u, w)) ↔ (u ∈ S ∨ w ∈ S) := by
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (h | h)
    · exact ⟨u, h, Or.inl rfl⟩
    · exact ⟨w, h, Or.inr rfl⟩

def rk_erase_edge {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) {e : ι} (he : e ∈ I) {u w : Fin n}
    (hew : ends e = s(u, w)) (S : Finset (Fin n)) :
    (rk (I.erase e) ends S : ℤ) + (if u ∈ S ∨ w ∈ S then 1 else 0) = rk I ends S := by
  have := rk_erase I ends S he
  simp only [hew, meets_edge] at this
  split_ifs at this ⊢ <;> push_cast [← this] <;> ring

def rk_map_congr {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (f : Fin n → Fin n)
    (X Y : Finset (Fin n)) (h : ∀ a, f a ∈ X ↔ a ∈ Y) :
    rk I (fun i => Sym2.map f (ends i)) X = rk I ends Y := by
  rw [rk_eq, rk_eq]
  congr 1
  apply filter_congr
  intro i _
  constructor
  · rintro ⟨y, hy, hy'⟩
    rw [Sym2.mem_map] at hy'
    obtain ⟨a, ha, rfl⟩ := hy'
    exact ⟨a, (h a).1 hy, ha⟩
  · rintro ⟨a, ha, ha'⟩
    exact ⟨f a, (h a).2 ha, Sym2.mem_map.2 ⟨a, ha', rfl⟩⟩

def P1_edge {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (e : ι) (he : e ∈ I) (u w : Fin n) (huw : u ≠ w) (hew : ends e = s(u, w)) :
    (P1 V I ends).card = (P1 V (I.erase e) ends).card +
      (P1 (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i))).card := by
  have hu : u ∈ V := hV e he u (by rw [hew]; exact Sym2.mem_mk_left _ _)
  have hw : w ∈ V := hV e he w (by rw [hew]; exact Sym2.mem_mk_right _ _)
  set W := (V.erase u).erase w with hWdef
  have hWp : ∀ {S}, S ⊆ W → u ∉ S ∧ w ∉ S := by
    intro S hS
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hS h; simp [hWdef] at this
    · have := hS h; simp [hWdef] at this
  have hne : W.powerset.Nonempty := ⟨∅, empty_mem_powerset _⟩
  -- rank identities
  have E1 : ∀ S ⊆ W, (rk (I.erase e) ends S : ℤ) = rk I ends S := by
    intro S hS
    have := rk_erase_edge I ends he hew S
    rw [if_neg (by rintro (h | h) <;> [exact (hWp hS).1 h; exact (hWp hS).2 h]), add_zero] at this
    exact this
  have E2 : ∀ X : Finset (Fin n), u ∈ X ∨ w ∈ X → (rk (I.erase e) ends X : ℤ) = rk I ends X - 1 := by
    intro X hX
    have := rk_erase_edge I ends he hew X
    rw [if_pos hX] at this
    linarith
  have E3 : ∀ S ⊆ W, rk (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) S = rk (I.erase e) ends S := by
    intro S hS
    apply rk_map_congr
    intro a
    unfold contr
    split_ifs with h
    · subst h; exact ⟨fun h' => absurd h' (hWp hS).1, fun h' => absurd h' (hWp hS).2⟩
    · rfl
  have E4 : ∀ S ⊆ W, rk (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) (insert u S) =
      rk (I.erase e) ends (insert u (insert w S)) := by
    intro S hS
    apply rk_map_congr
    intro a
    unfold contr
    split_ifs with h
    · subst h; simp
    · simp [h]
  -- zok and the bounds
  set zok : (Fin n → ℤ) → Prop := fun x => (∀ v, v ∉ V → x v = 0) ∧ (∀ v ∈ W, 1 ≤ x v) ∧
    ∀ S ⊆ W, ∑ y ∈ S, x y ≤ (rk I ends S : ℤ) with hzok
  set Av : (Fin n → ℤ) → ℤ := fun x => W.powerset.inf' hne
    (fun S => (rk I ends (insert u S) : ℤ) - ∑ y ∈ S, x y) with hAv
  set Bv : (Fin n → ℤ) → ℤ := fun x => W.powerset.inf' hne
    (fun S => (rk I ends (insert w S) : ℤ) - ∑ y ∈ S, x y) with hBv
  set Cv : (Fin n → ℤ) → ℤ := fun x => W.powerset.inf' hne
    (fun S => (rk I ends (insert u (insert w S)) : ℤ) - ∑ y ∈ S, x y) with hCv
  have leA : ∀ x (t : ℤ), t ≤ Av x ↔ ∀ S ⊆ W, t + ∑ y ∈ S, x y ≤ (rk I ends (insert u S) : ℤ) := by
    intro x t
    simp only [hAv, le_inf'_iff, mem_powerset]
    exact forall₂_congr fun S _ => by constructor <;> intro h <;> linarith
  have leB : ∀ x (t : ℤ), t ≤ Bv x ↔ ∀ S ⊆ W, t + ∑ y ∈ S, x y ≤ (rk I ends (insert w S) : ℤ) := by
    intro x t
    simp only [hBv, le_inf'_iff, mem_powerset]
    exact forall₂_congr fun S _ => by constructor <;> intro h <;> linarith
  have leC : ∀ x (t : ℤ), t ≤ Cv x ↔
      ∀ S ⊆ W, t + ∑ y ∈ S, x y ≤ (rk I ends (insert u (insert w S)) : ℤ) := by
    intro x t
    simp only [hCv, le_inf'_iff, mem_powerset]
    exact forall₂_congr fun S _ => by constructor <;> intro h <;> linarith
  have hA : ∀ x, x ∈ P1 V I ends ↔ zok x ∧ 1 ≤ x u ∧ 1 ≤ x w ∧ x u ≤ Av x ∧ x w ≤ Bv x ∧
      x u + x w ≤ Cv x := by
    intro x
    rw [char2 hu hw huw, leA, leB, leC]
  have hA' : ∀ x, x ∈ P1 V (I.erase e) ends ↔ zok x ∧ 1 ≤ x u ∧ 1 ≤ x w ∧ x u ≤ Av x - 1 ∧
      x w ≤ Bv x - 1 ∧ x u + x w ≤ Cv x - 1 := by
    intro x
    rw [char2 hu hw huw]
    have k1 : (∀ S ⊆ W, ∑ y ∈ S, x y ≤ (rk (I.erase e) ends S : ℤ)) ↔
        ∀ S ⊆ W, ∑ y ∈ S, x y ≤ (rk I ends S : ℤ) :=
      forall₂_congr fun S hS => by rw [E1 S hS]
    have k2 : (∀ S ⊆ W, x u + ∑ y ∈ S, x y ≤ (rk (I.erase e) ends (insert u S) : ℤ)) ↔
        x u + 1 ≤ Av x := by
      rw [leA]
      exact forall₂_congr fun S hS => by
        rw [E2 _ (Or.inl (mem_insert_self _ _))]; constructor <;> intro h <;> linarith
    have k3 : (∀ S ⊆ W, x w + ∑ y ∈ S, x y ≤ (rk (I.erase e) ends (insert w S) : ℤ)) ↔
        x w + 1 ≤ Bv x := by
      rw [leB]
      exact forall₂_congr fun S hS => by
        rw [E2 _ (Or.inr (mem_insert_self _ _))]; constructor <;> intro h <;> linarith
    have k4 : (∀ S ⊆ W, x u + x w + ∑ y ∈ S, x y ≤
          (rk (I.erase e) ends (insert u (insert w S)) : ℤ)) ↔ x u + x w + 1 ≤ Cv x := by
      rw [leC]
      exact forall₂_congr fun S hS => by
        rw [E2 _ (Or.inl (mem_insert_self _ _))]; constructor <;> intro h <;> linarith
    rw [k1, k2, k3, k4]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩
  have hWC : (V.erase w).erase u = W := by rw [hWdef, erase_right_comm]
  have huVw : u ∈ V.erase w := mem_erase.2 ⟨huw, hu⟩
  have hC : ∀ x, x ∈ P1 (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) ↔
      x w = 0 ∧ zok x ∧ 1 ≤ x u ∧ x u ≤ Cv x - 1 := by
    intro x
    rw [char1 huVw, hWC]
    have k0 : (∀ v, v ∉ V.erase w → x v = 0) ↔ x w = 0 ∧ ∀ v, v ∉ V → x v = 0 := by
      constructor
      · intro h; exact ⟨h w (notMem_erase w V), fun v hv => h v (fun h' => hv (mem_of_mem_erase h'))⟩
      · rintro ⟨h1, h2⟩ v hv
        by_cases hvw : v = w
        · subst hvw; exact h1
        · exact h2 v (fun h' => hv (mem_erase.2 ⟨hvw, h'⟩))
    have k1 : (∀ S ⊆ W, ∑ y ∈ S, x y ≤
          (rk (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) S : ℤ)) ↔
        ∀ S ⊆ W, ∑ y ∈ S, x y ≤ (rk I ends S : ℤ) :=
      forall₂_congr fun S hS => by rw [E3 S hS, E1 S hS]
    have k2 : (∀ S ⊆ W, x u + ∑ y ∈ S, x y ≤
          (rk (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) (insert u S) : ℤ)) ↔
        x u + 1 ≤ Cv x := by
      rw [leC]
      exact forall₂_congr fun S hS => by
        rw [E4 S hS, E2 _ (Or.inl (mem_insert_self _ _))]; constructor <;> intro h <;> linarith
    rw [k0, k1, k2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨h1, ⟨h2, h3, h4⟩, h5, by linarith⟩
    · rintro ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩; exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, by linarith⟩
  -- properties of the bounds
  have strict : ∀ {X Y : Finset (Fin n)}, Y ⊆ X → (u ∈ X ∨ w ∈ X) → ¬ (u ∈ Y ∨ w ∈ Y) →
      (rk I ends Y : ℤ) + 1 ≤ rk I ends X := by
    intro X Y hYX hX hY
    have h1 := rk_erase_edge I ends he hew X
    have h2 := rk_erase_edge I ends he hew Y
    rw [if_pos hX] at h1; rw [if_neg hY] at h2
    have h3 : ((rk (I.erase e) ends Y : ℕ) : ℤ) ≤ rk (I.erase e) ends X := by
      exact_mod_cast rk_mono _ _ hYX
    linarith
  have monoZ : ∀ {X Y : Finset (Fin n)}, Y ⊆ X → (rk I ends Y : ℤ) ≤ rk I ends X := by
    intro X Y h; exact_mod_cast rk_mono _ _ h
  have hprop : ∀ x, zok x → 1 ≤ Av x ∧ 1 ≤ Bv x ∧ Av x ≤ Cv x ∧ Bv x ≤ Cv x ∧
      Cv x ≤ Av x + Bv x := by
    intro x ⟨_, _, hz⟩
    obtain ⟨S0, hS0, hS0e⟩ := Finset.exists_mem_eq_inf' hne
      (fun S => (rk I ends (insert u (insert w S)) : ℤ) - ∑ y ∈ S, x y)
    obtain ⟨S1, hS1, hS1e⟩ := Finset.exists_mem_eq_inf' hne
      (fun S => (rk I ends (insert u S) : ℤ) - ∑ y ∈ S, x y)
    obtain ⟨S2, hS2, hS2e⟩ := Finset.exists_mem_eq_inf' hne
      (fun S => (rk I ends (insert w S) : ℤ) - ∑ y ∈ S, x y)
    rw [mem_powerset] at hS0 hS1 hS2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [leA]; intro S hS
      have := strict (subset_insert u S) (Or.inl (mem_insert_self _ _))
        (by rintro (h | h) <;> [exact (hWp hS).1 h; exact (hWp hS).2 h])
      linarith [hz S hS]
    · rw [leB]; intro S hS
      have := strict (subset_insert w S) (Or.inr (mem_insert_self _ _))
        (by rintro (h | h) <;> [exact (hWp hS).1 h; exact (hWp hS).2 h])
      linarith [hz S hS]
    · have hc : Cv x = _ := hS0e
      rw [hc]
      have := (leA x (Av x)).1 le_rfl S0 hS0
      have := monoZ (X := insert u (insert w S0)) (Y := insert u S0)
        (insert_subset_insert _ (subset_insert _ _))
      linarith
    · have hc : Cv x = _ := hS0e
      rw [hc]
      have := (leB x (Bv x)).1 le_rfl S0 hS0
      have := monoZ (X := insert u (insert w S0)) (Y := insert w S0)
        (subset_insert _ _)
      linarith
    · have ha : Av x = _ := hS1e
      have hb : Bv x = _ := hS2e
      rw [ha, hb]
      have hU : S1 ∪ S2 ⊆ W := union_subset hS1 hS2
      have h1 := (leC x (Cv x)).1 le_rfl (S1 ∪ S2) hU
      have hsub := rk_union_inter I ends (insert u S1) (insert w S2)
      have m1 : (rk I ends (insert u (insert w (S1 ∪ S2))) : ℤ) ≤
          rk I ends (insert u S1 ∪ insert w S2) := by
        apply monoZ
        intro y hy
        simp only [mem_insert, mem_union] at hy ⊢
        tauto
      have m2 : (rk I ends (S1 ∩ S2) : ℤ) ≤ rk I ends (insert u S1 ∩ insert w S2) := by
        apply monoZ
        intro y hy
        simp only [mem_insert, mem_inter] at hy ⊢
        tauto
      have hsub' : (rk I ends (insert u S1 ∪ insert w S2) : ℤ) +
          rk I ends (insert u S1 ∩ insert w S2) ≤ rk I ends (insert u S1) + rk I ends (insert w S2) := by
        exact_mod_cast hsub
      have hsum := sum_union_inter (s₁ := S1) (s₂ := S2) (f := x)
      have hzI := hz (S1 ∩ S2) (inter_subset_left.trans hS1)
      linarith
  -- invariance under changing the u,w coordinates
  have sumW : ∀ (x : Fin n → ℤ) a b, ∀ S ⊆ W,
      ∑ y ∈ S, Function.update (Function.update x u a) w b y = ∑ y ∈ S, x y := by
    intro x a b S hS
    apply sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (fun h => (hWp hS).2 (by rw [← h]; exact hy)),
      Function.update_of_ne (fun h => (hWp hS).1 (by rw [← h]; exact hy))]
  have inv : ∀ (x : Fin n → ℤ) a b, let x' := Function.update (Function.update x u a) w b;
      (zok x' ↔ zok x) ∧ Av x' = Av x ∧ Bv x' = Bv x ∧ Cv x' = Cv x ∧ x' u = a ∧ x' w = b := by
    intro x a b x'
    have offuw : ∀ v, v ≠ u → v ≠ w → x' v = x v := by
      intro v h1 h2
      simp only [x']; rw [Function.update_of_ne h2, Function.update_of_ne h1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hzok]
      have e1 : (∀ v, v ∉ V → x' v = 0) ↔ (∀ v, v ∉ V → x v = 0) :=
        forall_congr' fun v => imp_congr_right fun hv => by
          rw [offuw v (fun h => hv (by rw [h]; exact hu)) (fun h => hv (by rw [h]; exact hw))]
      have e2 : (∀ v ∈ W, 1 ≤ x' v) ↔ (∀ v ∈ W, 1 ≤ x v) :=
        forall₂_congr fun v hv => by
          rw [offuw v (fun h => (hWp (singleton_subset_iff.2 hv)).1 (by rw [← h]; exact mem_singleton_self _))
            (fun h => (hWp (singleton_subset_iff.2 hv)).2 (by rw [← h]; exact mem_singleton_self _))]
      have e3 : (∀ S ⊆ W, ∑ y ∈ S, x' y ≤ (rk I ends S : ℤ)) ↔
          (∀ S ⊆ W, ∑ y ∈ S, x y ≤ (rk I ends S : ℤ)) :=
        forall₂_congr fun S hS => by rw [sumW x a b S hS]
      rw [e1, e2, e3]
    · simp only [hAv]; exact inf'_congr hne rfl (fun S hS => by rw [sumW x a b S (mem_powerset.1 hS)])
    · simp only [hBv]; exact inf'_congr hne rfl (fun S hS => by rw [sumW x a b S (mem_powerset.1 hS)])
    · simp only [hCv]; exact inf'_congr hne rfl (fun S hS => by rw [sumW x a b S (mem_powerset.1 hS)])
    · simp only [x']; rw [Function.update_of_ne huw, Function.update_self]
    · simp only [x']; rw [Function.update_self]
  -- the subset and the bijection
  have hsub : P1 V (I.erase e) ends ⊆ P1 V I ends := by
    intro x hx
    rw [hA'] at hx; rw [hA]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    exact ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩
  rw [← card_sdiff_add_card_eq_card hsub, add_comm]
  congr 1
  have hD : ∀ x, x ∈ P1 V I ends \ P1 V (I.erase e) ends ↔ zok x ∧ 1 ≤ x u ∧ 1 ≤ x w ∧
      x u ≤ Av x ∧ x w ≤ Bv x ∧ x u + x w ≤ Cv x ∧
      (x u = Av x ∨ x w = Bv x ∨ x u + x w = Cv x) := by
    intro x
    rw [mem_sdiff, hA, hA']
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
      refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
      by_contra hc
      apply h7
      refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
      rintro ⟨-, -, -, h8, h9, h10⟩
      omega
  let φ : (Fin n → ℤ) → (Fin n → ℤ) := fun x =>
    Function.update (Function.update x u (if x u < Av x then x u else Cv x - x w)) w 0
  let ψ : (Fin n → ℤ) → (Fin n → ℤ) := fun x =>
    Function.update (Function.update x u (if x u < Av x then x u else Av x)) w
      (if x u < Av x then (if x u ≤ Cv x - Bv x then Bv x else Cv x - x u) else Cv x - x u)
  apply card_nbij' φ ψ
  · intro x hx
    rw [mem_coe, hD] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv x (if x u < Av x then x u else Cv x - x w) 0
    obtain ⟨p1, p2, p3, p4, p5⟩ := hprop x h1
    rw [mem_coe, hC]
    simp only [φ]
    rw [i6, i5, i4]
    refine ⟨rfl, i1.2 h1, ?_, ?_⟩ <;> split_ifs <;> omega
  · intro x hx
    rw [mem_coe, hC] at hx
    obtain ⟨h0, h1, h2, h3⟩ := hx
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv x (if x u < Av x then x u else Av x)
      (if x u < Av x then (if x u ≤ Cv x - Bv x then Bv x else Cv x - x u) else Cv x - x u)
    obtain ⟨p1, p2, p3, p4, p5⟩ := hprop x h1
    rw [mem_coe, hD]
    simp only [ψ]
    rw [i2, i3, i4, i5, i6]
    refine ⟨i1.2 h1, ?_⟩
    split_ifs <;> omega
  · intro x hx
    rw [mem_coe, hD] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv x (if x u < Av x then x u else Cv x - x w) 0
    obtain ⟨p1, p2, p3, p4, p5⟩ := hprop x h1
    simp only [φ, ψ]
    rw [i2, i3, i4, i5]
    funext y
    by_cases hyw : y = w
    · subst hyw; rw [Function.update_self]; split_ifs <;> omega
    by_cases hyu : y = u
    · subst hyu; rw [Function.update_of_ne hyw, Function.update_self]; split_ifs <;> omega
    rw [Function.update_of_ne hyw, Function.update_of_ne hyu, Function.update_of_ne hyw,
      Function.update_of_ne hyu]
  · intro x hx
    rw [mem_coe, hC] at hx
    obtain ⟨h0, h1, h2, h3⟩ := hx
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv x (if x u < Av x then x u else Av x)
      (if x u < Av x then (if x u ≤ Cv x - Bv x then Bv x else Cv x - x u) else Cv x - x u)
    obtain ⟨p1, p2, p3, p4, p5⟩ := hprop x h1
    simp only [φ, ψ]
    rw [i2, i4, i5, i6]
    funext y
    by_cases hyw : y = w
    · subst hyw; rw [Function.update_self, h0]
    by_cases hyu : y = u
    · subst hyu; rw [Function.update_of_ne hyw, Function.update_self]; split_ifs <;> omega
    rw [Function.update_of_ne hyw, Function.update_of_ne hyu, Function.update_of_ne hyw,
      Function.update_of_ne hyu]

end P1DC

section BDC

/-- split bases by whether they contain `l` -/
def bases_split {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (l : ι) :
    (Bases V I ends).card = (Bases V (I.erase l) ends).card +
      ((Bases V I ends).filter (fun H => l ∈ H)).card := by
  have hEq : (Bases V I ends).filter (fun H => ¬ l ∈ H) = Bases V (I.erase l) ends := by
    ext H
    simp only [Bases, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun x hx => mem_erase.2 ⟨fun hxl => h3 (hxl ▸ hx), h1 hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (erase_subset _ _), h2⟩, fun hlH => (mem_erase.1 (h1 hlH)).1 rfl⟩
  rw [← Finset.card_filter_add_card_filter_not (s := Bases V I ends) (fun H => l ∈ H), hEq,
    add_comm]

def B_loop {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (l : ι) (hl : l ∈ I) (v : Fin n) (hlv : ends l = s(v, v)) :
    (Bases V I ends).card = (Bases V (I.erase l) ends).card +
      (Bases (V.erase v) (remI I ends v l) (fun i => remv v (ends i))).card := by
  rw [bases_split V I ends l]
  congr 1
  have hvV : v ∈ V := hV l hl v (by rw [hlv]; exact Sym2.mem_mk_left v v)
  have hVc : (V.erase v).card + 1 = V.card := card_erase_add_one hvV
  refine Finset.card_bij' (fun H _ => H.erase l) (fun H _ => insert l H) ?_ ?_ ?_ ?_
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH ⊢
    obtain ⟨⟨hHI, hcard, c, hc, hinj⟩, hlH⟩ := hH
    have hcl : c l = v := by
      have := hc l hlH; rw [hlv] at this; simpa using this
    refine ⟨?_, ?_, c, ?_, ?_⟩
    · intro i hi
      obtain ⟨hil, hiH⟩ := mem_erase.1 hi
      simp only [remI, mem_filter, mem_erase]
      refine ⟨⟨hil, hHI hiH⟩, fun hiv => hil ?_⟩
      apply hinj hiH hlH
      have := hc i hiH; rw [hiv] at this; rw [hcl]; simpa using this
    · have := card_erase_add_one hlH; omega
    · intro i hi
      obtain ⟨hil, hiH⟩ := mem_erase.1 hi
      have hci := hc i hiH
      have hcv : c i ≠ v := fun h => hil (hinj hiH hlH (by rw [h, hcl]))
      unfold remv
      split_ifs with hv
      · have hs := Sym2.other_spec hv
        rw [← hs] at hci
        rcases Sym2.mem_iff.1 hci with h | h
        · exact absurd h hcv
        · rw [h]; exact Sym2.mem_mk_left _ _
      · exact hci
    · exact hinj.mono (by intro x hx; exact (mem_erase.1 hx).2)
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH ⊢
    obtain ⟨hHI, hcard, c, hc, hinj⟩ := hH
    have hlH : l ∉ H := fun h => by
      have := hHI h; simp [remI] at this
    have hsub : ∀ i ∈ H, i ∈ I ∧ i ≠ l ∧ ends i ≠ s(v, v) := by
      intro i hi; have := hHI hi; simp only [remI, mem_filter, mem_erase] at this
      exact ⟨this.1.2, this.1.1, this.2⟩
    -- c i ∈ ends i and c i ≠ v
    have key : ∀ i ∈ H, c i ∈ ends i ∧ c i ≠ v := by
      intro i hi
      obtain ⟨-, -, hne⟩ := hsub i hi
      have hci := hc i hi
      unfold remv at hci
      split_ifs at hci with hv
      · have hs := Sym2.other_spec hv
        have hco : c i = Sym2.Mem.other hv := by simpa using hci
        refine ⟨hco ▸ Sym2.other_mem hv, fun h => hne ?_⟩
        rw [← hs, ← hco, h]
      · exact ⟨hci, fun h => hv (h ▸ hci)⟩
    refine ⟨⟨?_, ?_, fun i => if i = l then v else c i, ?_, ?_⟩, mem_insert_self _ _⟩
    · intro i hi
      rcases mem_insert.1 hi with h | h
      · exact h ▸ hl
      · exact (hsub i h).1
    · rw [card_insert_of_notMem hlH]; omega
    · intro i hi
      rcases mem_insert.1 hi with h | h
      · subst h; simp [hlv]
      · have : i ≠ l := (hsub i h).2.1
        simp only [this, if_false]; exact (key i h).1
    · intro i hi j hj hij
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hi hj
      simp only at hij
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · rfl
      · have : j ≠ i := (hsub j hj).2.1
        simp only [this, if_false, if_true] at hij
        exact absurd hij.symm (key j hj).2
      · have : i ≠ j := (hsub i hi).2.1
        simp only [this, if_false, if_true] at hij
        exact absurd hij (key i hi).2
      · have h1 : i ≠ l := (hsub i hi).2.1
        have h2 : j ≠ l := (hsub j hj).2.1
        simp only [h1, h2, if_false] at hij
        exact hinj hi hj hij
  · intro H hH
    simp only [mem_filter] at hH
    exact insert_erase hH.2
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH
    have hlH : l ∉ H := fun h => by
      have := hH.1 h; simp [remI] at this
    exact erase_insert hlH

def B_edge {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (e : ι) (he : e ∈ I) (u w : Fin n) (huw : u ≠ w) (hew : ends e = s(u, w)) :
    (Bases V I ends).card = (Bases V (I.erase e) ends).card +
      (Bases (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i))).card := by
  rw [bases_split V I ends e]
  congr 1
  have hwV : w ∈ V := hV e he w (by rw [hew]; exact Sym2.mem_mk_right u w)
  have hVc : (V.erase w).card + 1 = V.card := card_erase_add_one hwV
  have contr_ne : ∀ x, contr u w x ≠ w := by
    intro x; unfold contr; split_ifs with h
    · exact huw
    · exact h
  have contr_eq : ∀ x, contr u w x ≠ u → contr u w x = x := by
    intro x hx; unfold contr at hx ⊢; split_ifs at hx ⊢ with h
    · exact absurd rfl hx
    · rfl
  have contr_u : ∀ x, contr u w x = u → x = u ∨ x = w := by
    intro x hx; unfold contr at hx; split_ifs at hx with h
    · exact Or.inr h
    · exact Or.inl hx
  refine Finset.card_bij' (fun H _ => H.erase e) (fun H _ => insert e H) ?_ ?_ ?_ ?_
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH ⊢
    obtain ⟨⟨hHI, hcard, c, hc, hinj⟩, heH⟩ := hH
    have hce : c e = u ∨ c e = w := by
      have := hc e heH; rw [hew] at this; exact Sym2.mem_iff.1 this
    refine ⟨erase_subset_erase _ hHI, ?_, fun i => contr u w (c i), ?_, ?_⟩
    · have := card_erase_add_one heH; omega
    · intro i hi
      exact Sym2.mem_map.2 ⟨c i, hc i (mem_erase.1 hi).2, rfl⟩
    · intro i hi j hj hij
      have hi' := mem_erase.1 (mem_coe.1 hi)
      have hj' := mem_erase.1 (mem_coe.1 hj)
      simp only at hij
      by_cases hu : contr u w (c i) = u
      · have hu' : contr u w (c j) = u := hij ▸ hu
        rcases contr_u _ hu with h1 | h1 <;> rcases contr_u _ hu' with h2 | h2 <;>
          rcases hce with h3 | h3 <;>
          first
          | exact hinj hi'.2 hj'.2 (h1.trans h2.symm)
          | exact absurd (hinj hi'.2 heH (h1.trans h3.symm)) hi'.1
          | exact absurd (hinj hj'.2 heH (h2.trans h3.symm)) hj'.1
      · have e1 := contr_eq _ hu
        have hu2 : contr u w (c j) ≠ u := hij ▸ hu
        have e2 := contr_eq _ hu2
        exact hinj hi'.2 hj'.2 (by rw [← e1, hij, e2])
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH ⊢
    obtain ⟨hHI, hcard, c', hc', hinj⟩ := hH
    have heH : e ∉ H := fun h => by have := hHI h; simp at this
    have key1 : ∀ i ∈ H, c' i ≠ u → c' i ∈ ends i := by
      intro i hi hne
      obtain ⟨a, ha, hca⟩ := Sym2.mem_map.1 (hc' i hi)
      have := contr_eq a (hca ▸ hne)
      rw [← hca, this]; exact ha
    have key2 : ∀ i ∈ H, c' i = u → u ∈ ends i ∨ w ∈ ends i := by
      intro i hi hne
      obtain ⟨a, ha, hca⟩ := Sym2.mem_map.1 (hc' i hi)
      rcases contr_u a (hca.trans hne) with h | h
      · exact Or.inl (h ▸ ha)
      · exact Or.inr (h ▸ ha)
    have key3 : ∀ i ∈ H, c' i ≠ w := by
      intro i hi h
      obtain ⟨a, ha, hca⟩ := Sym2.mem_map.1 (hc' i hi)
      exact contr_ne a (hca.trans h)
    let P : Prop := ∃ j ∈ H, c' j = u ∧ u ∈ ends j
    let d : ι → Fin n := fun i => if c' i = u then (if u ∈ ends i then u else w) else c' i
    have hd : ∀ i ∈ H, d i ∈ ends i := by
      intro i hi
      simp only [d]
      split_ifs with h1 h2
      · exact h2
      · exact (key2 i hi h1).resolve_left h2
      · exact key1 i hi h1
    have hdinj : ∀ i ∈ H, ∀ j ∈ H, d i = d j → i = j := by
      intro i hi j hj hij
      simp only [d] at hij
      by_cases h1 : c' i = u <;> by_cases h2 : c' j = u
      · exact hinj hi hj (h1.trans h2.symm)
      · exfalso; simp only [h1, h2, if_true, if_false] at hij
        split_ifs at hij
        · exact h2 hij.symm
        · exact key3 j hj hij.symm
      · exfalso; simp only [h1, h2, if_true, if_false] at hij
        split_ifs at hij
        · exact h1 hij
        · exact key3 i hi hij
      · simp only [h1, h2, if_false] at hij
        exact hinj hi hj hij
    refine ⟨⟨?_, ?_, fun i => if i = e then (if P then w else u) else d i, ?_, ?_⟩, mem_insert_self _ _⟩
    · intro i hi
      rcases mem_insert.1 hi with h | h
      · exact h ▸ he
      · exact (mem_erase.1 (hHI h)).2
    · rw [card_insert_of_notMem heH]; omega
    · intro i hi
      rcases mem_insert.1 hi with h | h
      · subst h; simp only [if_true, hew]; split_ifs
        · exact Sym2.mem_mk_right _ _
        · exact Sym2.mem_mk_left _ _
      · have : i ≠ e := fun h' => heH (h' ▸ h)
        simp only [this, if_false]; exact hd i h
    · have hce : ∀ i ∈ H, (if P then w else u) ≠ d i := by
        intro i hi heq
        by_cases h1 : c' i = u
        · by_cases h2 : u ∈ ends i
          · have hP : P := ⟨i, hi, h1, h2⟩
            simp only [hP, if_true, d, h1, h2] at heq
            exact huw heq.symm
          · have hP : ¬ P := by
              rintro ⟨j, hj, hj1, hj2⟩
              exact h2 (hinj hi hj (h1.trans hj1.symm) ▸ hj2)
            simp only [hP, if_false, d, h1, h2] at heq
            exact huw heq
        · simp only [d, h1, if_false] at heq
          split_ifs at heq
          · exact key3 i hi heq.symm
          · exact h1 heq.symm
      intro i hi j hj hij
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hi hj
      simp only at hij
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · rfl
      · have : j ≠ i := fun h' => heH (h' ▸ hj)
        simp only [this, if_false, if_true] at hij
        exact absurd hij (hce j hj)
      · have : i ≠ j := fun h' => heH (h' ▸ hi)
        simp only [this, if_false, if_true] at hij
        exact absurd hij.symm (hce i hi)
      · have h1 : i ≠ e := fun h' => heH (h' ▸ hi)
        have h2 : j ≠ e := fun h' => heH (h' ▸ hj)
        simp only [h1, h2, if_false] at hij
        exact hdinj i hi j hj hij
  · intro H hH
    simp only [mem_filter] at hH
    exact insert_erase hH.2
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH
    have heH : e ∉ H := fun h => by
      have := hH.1 h; simp at this
    exact erase_insert heH

def P1_empty {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (ends : ι → Sym2 (Fin n)) :
    (P1 V (∅ : Finset ι) ends).card = if V = ∅ then 1 else 0 := by
  split_ifs with hV
  · subst hV
    have : P1 (∅ : Finset (Fin n)) (∅ : Finset ι) ends =
        Fintype.piFinset fun v => if v ∈ (∅ : Finset (Fin n)) then Finset.Icc (1 : ℤ) 0 else {0} := by
      unfold P1
      apply Finset.filter_true_of_mem
      intro x _ S hS
      rw [Finset.subset_empty.1 hS]; simp
    rw [this, Fintype.card_piFinset]
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hV
    have : Fintype.piFinset (fun v => if v ∈ V then Finset.Icc (1 : ℤ) ((∅ : Finset ι).card)
        else {0}) = ∅ := by
      rw [Fintype.piFinset_eq_empty]
      exact ⟨v, by simp [hv]⟩
    unfold P1
    rw [this]; simp

def Bases_empty {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (ends : ι → Sym2 (Fin n)) :
    (Bases V (∅ : Finset ι) ends).card = if V = ∅ then 1 else 0 := by
  unfold Bases
  rw [Finset.powerset_empty]
  split_ifs with hV
  · subst hV
    rw [Finset.filter_true_of_mem]
    · simp
    · intro H hH
      rw [Finset.mem_singleton.1 hH]
      refine ⟨by simp, fun i => (Quot.out (ends i)).1, by simp, by simp⟩
  · rw [Finset.filter_false_of_mem]
    · simp
    · intro H hH h
      rw [Finset.mem_singleton.1 hH] at h
      exact hV (Finset.card_eq_zero.1 h.1.symm)

def valid_erase {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I : Finset ι} {ends : ι → Sym2 (Fin n)}
    (hV : Valid V I ends) (l : ι) : Valid V (I.erase l) ends :=
  fun i hi => hV i (Finset.mem_of_mem_erase hi)

def valid_remv {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I : Finset ι} {ends : ι → Sym2 (Fin n)}
    (hV : Valid V I ends) (l : ι) (v : Fin n) :
    Valid (V.erase v) (remI I ends v l) (fun i => remv v (ends i)) := by
  intro i hi x hx
  simp only [remI, mem_filter, mem_erase] at hi
  obtain ⟨⟨_, hiI⟩, hne⟩ := hi
  simp only at hx
  unfold remv at hx
  split_ifs at hx with hv
  · have hxo : x = Sym2.Mem.other hv := by simpa using hx
    refine mem_erase.2 ⟨fun h => hne ?_, hV i hiI x (hxo ▸ Sym2.other_mem hv)⟩
    rw [← Sym2.other_spec hv, ← hxo, h]
  · exact mem_erase.2 ⟨fun h => hv (h ▸ hx), hV i hiI x hx⟩

def valid_contr {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I : Finset ι} {ends : ι → Sym2 (Fin n)}
    (hV : Valid V I ends) (e : ι) (u w : Fin n) (huw : u ≠ w) (hu : u ∈ V) :
    Valid (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) := by
  intro i hi x hx
  obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
  have haV := hV i (Finset.mem_of_mem_erase hi) a ha
  unfold contr
  split_ifs with h
  · exact mem_erase.2 ⟨huw, hu⟩
  · exact mem_erase.2 ⟨h, haV⟩

def main_dc {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends) :
    (P1 V I ends).card = (Bases V I ends).card := by
  suffices H : ∀ k, ∀ (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)),
      I.card = k → Valid V I ends → (P1 V I ends).card = (Bases V I ends).card from
    H _ V I ends rfl hV
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V I ends hk hV
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [P1_empty, Bases_empty]
  · obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends i)
    have hei : ends i = s(a, b) := hab.symm
    have hlt : (I.erase i).card < k := hk ▸ Finset.card_erase_lt_of_mem hi
    by_cases hab' : a = b
    · subst hab'
      have hlt2 : (remI I ends a i).card < k :=
        lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hlt
      rw [P1_loop V I ends hV i hi a hei, B_loop V I ends hV i hi a hei,
        ih _ hlt V (I.erase i) ends rfl (valid_erase hV i),
        ih _ hlt2 _ _ _ rfl (valid_remv hV i a)]
    · have hu : a ∈ V := hV i hi a (by rw [hei]; exact Sym2.mem_mk_left a b)
      rw [P1_edge V I ends hV i hi a b hab' hei, B_edge V I ends hV i hi a b hab' hei,
        ih _ hlt V (I.erase i) ends rfl (valid_erase hV i),
        ih _ hlt _ _ _ rfl (valid_contr hV i a b hab' hu)]

def g_add (n s : ℕ) (h : s ≤ n) : g n s + (n - s + 1).choose 2 = (n + 1).choose 2 := by
  induction s with
  | zero => simp [g]
  | succ s ih =>
    have ih := ih (by omega)
    have e1 : g n (s + 1) = g n s + (n - s) := by simp [g, Finset.sum_range_succ]
    have e2 : n - s + 1 = (n - (s + 1) + 1) + 1 := by omega
    rw [e2, Nat.choose_succ_succ, Nat.choose_one_right] at ih
    have e3 : n - s = n - (s + 1) + 1 := by omega
    rw [e1]; lia

def rk_univ {n : ℕ} (S : Finset (Fin n)) : rk (Finset.univ : Finset (Sym2 (Fin n))) id S = g n S.card := by
  unfold rk
  have h1 : (Finset.univ.filter fun e : Sym2 (Fin n) => ∃ v ∈ S, v ∈ id e).card =
      ((Finset.univ : Finset (Fin n)).sym2 \ Sᶜ.sym2).card := by
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, id, mem_sdiff, Finset.mem_sym2_iff, mem_compl,
      not_forall, not_not]
    constructor
    · rintro ⟨v, hv, hve⟩; exact ⟨fun _ _ => trivial, v, hve, hv⟩
    · rintro ⟨-, v, hve, hv⟩; exact ⟨v, hv, hve⟩
  trans ((Finset.univ : Finset (Fin n)).sym2 \ Sᶜ.sym2).card
  · convert h1
  rw [Finset.card_sdiff_of_subset (fun e _ => by simp),
    Finset.card_sym2, Finset.card_sym2, Finset.card_univ, Fintype.card_fin, Finset.card_compl,
    Fintype.card_fin]
  have := g_add n S.card (by simpa using Finset.card_le_univ S)
  omega

end BDC

section HULL
def IsParking (n : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ i, 1 ≤ f i) ∧ ∀ j, 1 ≤ j → j ≤ n → j ≤ (Finset.univ.filter fun i => f i ≤ j).card

def g_succ (n s : ℕ) : g n (s+1) = g n s + (n - s) := by simp [g, sum_range_succ]

def g_one (n : ℕ) : g n 1 = n := by simp [g]

def g_two (N s : ℕ) (h : s ≤ N) : 2 * (g N s : ℤ) = s * (2 * N + 1 - s) := by
  induction s with
  | zero => simp [g]
  | succ s ih =>
    rw [g_succ, Nat.cast_add, Nat.cast_sub (by omega)]
    have := ih (by omega)
    push_cast
    linear_combination this

def g_shift (N s : ℕ) : g N (s+1) = N + g (N-1) s := by
  simp only [g, sum_range_succ']
  rw [Nat.sub_zero, add_comm]
  congr 1
  exact sum_congr rfl fun k _ => by omega

def g_mono (N s : ℕ) : g (N-1) s ≤ g N s :=
  sum_le_sum fun k _ => by omega

def g_quad (N a b p : ℕ) (h : a + b + p ≤ N) :
    2 * ((g N (a+p) : ℤ) + g N (b+p)) = 2 * ((g N (a+b+p) : ℤ) + g N p) + 2 * a * b := by
  have e1 := g_two N (a+p) (by omega)
  have e2 := g_two N (b+p) (by omega)
  have e3 := g_two N (a+b+p) h
  have e4 := g_two N p (by omega)
  push_cast at *
  linear_combination e1 + e2 - e3 - e4

/-! ### easy direction -/

def pf_sum {n : ℕ} {f : Fin n → ℕ} (hf : IsParking n f) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, f i ≤ g n S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [g]
    obtain ⟨m, hmS, hmin⟩ := S.exists_min_image f hne
    have hs1 : 1 ≤ S.card := hne.card_pos
    have hsn : S.card ≤ n := by simpa using card_le_univ S
    have hfm : f m ≤ n - S.card + 1 := by
      by_contra hc
      push Not at hc
      have hj := hf.2 (n - S.card + 1) (by omega) (by omega)
      have hsub : (univ.filter fun i => f i ≤ n - S.card + 1) ⊆ univ \ S := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [mem_sdiff, mem_univ, true_and]
        intro hiS
        have := hmin i hiS
        omega
      have := card_le_card hsub
      rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin] at this
      omega
    rw [← add_sum_erase S f hmS]
    have h2 := ih (S.erase m) (erase_ssubset hmS)
    rw [card_erase_of_mem hmS] at h2
    have : g n S.card = g n (S.card - 1) + (n - (S.card - 1)) := by
      rw [← g_succ]; congr 1; omega
    omega

/-! ### hard direction -/


def FeasV {n : ℕ} (V : Finset (Fin n)) (x : Fin n → ℤ) : Prop :=
  (∀ i ∈ V, 1 ≤ x i) ∧ ∀ S ⊆ V, ∑ i ∈ S, x i ≤ (g V.card S.card : ℤ)

def Tight {n : ℕ} (V : Finset (Fin n)) (x : Fin n → ℤ) (S : Finset (Fin n)) : Prop :=
  S ⊆ V ∧ ∑ i ∈ S, x i = (g V.card S.card : ℤ)

def IsMove {n : ℕ} (V : Finset (Fin n)) (d : Fin n → ℤ) : Prop :=
  (∃ a ∈ V, d = Pi.single a 1) ∨ (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ d = Pi.single a 1 - Pi.single b 1)

def StuckV {n : ℕ} (V : Finset (Fin n)) (x : Fin n → ℤ) : Prop :=
  ∀ d, IsMove V d → ¬ (FeasV V (x + d) ∧ FeasV V (x - d))

def PFV {n : ℕ} (V : Finset (Fin n)) (x : Fin n → ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ V.card → j ≤ (V.filter fun i => x i ≤ j).card

def single_le {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) {i : Fin n} (hi : i ∈ V) :
    x i ≤ V.card := by
  have := hx.2 {i} (singleton_subset_iff.2 hi)
  simpa [g_one] using this

def nested {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) {S T : Finset (Fin n)}
    (hS : Tight V x S) (hT : Tight V x T) : S ⊆ T ∨ T ⊆ S := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have hST : (S \ T).Nonempty := sdiff_nonempty.2 h1
  have hTS : (T \ S).Nonempty := sdiff_nonempty.2 h2
  have hu := hx.2 (S ∪ T) (union_subset hS.1 hT.1)
  have hi := hx.2 (S ∩ T) (inter_subset_left.trans hS.1)
  have hsum := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
  have c1 := card_sdiff_add_card_inter S T
  have c2 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at c2
  have c3 := card_union_add_card_inter S T
  have hV : (S ∪ T).card ≤ V.card := card_le_card (union_subset hS.1 hT.1)
  have hq := g_quad V.card (S \ T).card (T \ S).card (S ∩ T).card (by omega)
  have eS := hS.2
  have eT := hT.2
  rw [← c1] at eS
  rw [← c2] at eT
  have hU : (S ∪ T).card = (S \ T).card + (T \ S).card + (S ∩ T).card := by omega
  rw [hU] at hu
  have hab : (1 : ℤ) ≤ ((S \ T).card : ℤ) * (T \ S).card := by
    have := Nat.mul_pos hST.card_pos hTS.card_pos
    exact_mod_cast this
  linarith

def tight_of_stuck {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) (hst : StuckV V x)
    {a : Fin n} (ha : a ∈ V) (h2 : 2 ≤ x a) : ∃ S, Tight V x S ∧ a ∈ S := by
  by_contra hno
  push Not at hno
  apply hst (Pi.single a 1) (Or.inl ⟨a, ha, rfl⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi
    have := hx.1 i hi
    by_cases h : i = a
    · subst h; simp; linarith
    · simp [Pi.single_apply, h]; linarith
  · intro S hS
    rw [Pi.add_def, sum_add_distrib, sum_pi_single']
    have h0 := hx.2 S hS
    split_ifs with h
    · have : ∑ i ∈ S, x i ≠ g V.card S.card := fun he => hno S ⟨hS, he⟩ h
      have : ∑ i ∈ S, x i < g V.card S.card := lt_of_le_of_ne h0 this
      linarith
    · linarith
  · intro i hi
    have := hx.1 i hi
    by_cases h : i = a
    · subst h; simp; linarith
    · simp [Pi.single_apply, h]; linarith
  · intro S hS
    rw [Pi.sub_def, sum_sub_distrib, sum_pi_single']
    have h0 := hx.2 S hS
    split_ifs <;> linarith

def sep_of_stuck {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) (hst : StuckV V x)
    {a b : Fin n} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (ha2 : 2 ≤ x a) (hb2 : 2 ≤ x b) :
    ∃ S, Tight V x S ∧ ((a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)) := by
  by_contra hno
  push Not at hno
  apply hst (Pi.single a 1 - Pi.single b 1) (Or.inr ⟨a, ha, b, hb, hab, rfl⟩)
  have hlow : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ i ∈ V, 1 ≤ x i + s * (Pi.single a 1 - Pi.single b 1 : Fin n → ℤ) i := by
    intro s hs i hi
    have := hx.1 i hi
    by_cases h1 : i = a
    · subst h1; simp [Pi.single_apply, hab]; rcases hs with rfl | rfl <;> linarith
    · by_cases h2 : i = b
      · subst h2; simp [Pi.single_apply, h1]; rcases hs with rfl | rfl <;> linarith
      · simp [Pi.single_apply, h1, h2]; linarith
  have hsum : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ S ⊆ V,
      ∑ i ∈ S, (x i + s * (Pi.single a 1 - Pi.single b 1 : Fin n → ℤ) i) ≤ g V.card S.card := by
    intro s hs S hS
    rw [sum_add_distrib, ← mul_sum, Pi.sub_def, sum_sub_distrib, sum_pi_single', sum_pi_single']
    have h0 := hx.2 S hS
    by_cases ht : ∑ i ∈ S, x i = g V.card S.card
    · have := hno S ⟨hS, ht⟩
      by_cases haS : a ∈ S
      · have := this.1 haS; simp [haS, this]; linarith
      · have hbS : b ∉ S := fun h => haS (this.2 h)
        simp [haS, hbS]; linarith
    · have : ∑ i ∈ S, x i < g V.card S.card := lt_of_le_of_ne h0 ht
      split_ifs <;> rcases hs with rfl | rfl <;> linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi; have := hlow 1 (Or.inl rfl) i hi; simpa using this
  · intro S hS; have := hsum 1 (Or.inl rfl) S hS; simpa using this
  · intro i hi; have := hlow (-1) (Or.inr rfl) i hi; simpa [sub_eq_add_neg] using this
  · intro S hS; have := hsum (-1) (Or.inr rfl) S hS; simpa [sub_eq_add_neg] using this

def exists_top {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) (hst : StuckV V x)
    {a0 : Fin n} (ha0 : a0 ∈ V) (h0 : 2 ≤ x a0) : ∃ a ∈ V, x a = V.card := by
  obtain ⟨S0, hS0, haS0⟩ := tight_of_stuck hx hst ha0 h0
  set F := V.powerset.filter (fun S => S.Nonempty ∧ Tight V x S) with hFdef
  have hF : F.Nonempty := ⟨S0, by simp only [F, mem_filter, mem_powerset]; exact ⟨hS0.1, ⟨a0, haS0⟩, hS0⟩⟩
  obtain ⟨A, hAF, hAmin⟩ := F.exists_min_image card hF
  simp only [F, mem_filter, mem_powerset] at hAF
  obtain ⟨hAV, hAne, hAt⟩ := hAF
  have hNs : A.card ≤ V.card := card_le_card hAV
  have hg := g_two V.card A.card hNs
  have hA1 : 1 ≤ A.card := hAne.card_pos
  by_cases hL : ∃ a ∈ A, 2 ≤ x a
  · obtain ⟨a, haA, ha2⟩ := hL
    have hone : ∀ b ∈ A, b ≠ a → x b = 1 := by
      intro b hbA hba
      by_contra hb1
      have hb2 : 2 ≤ x b := by have := hx.1 b (hAV hbA); omega
      obtain ⟨B, hB, hsep⟩ := sep_of_stuck hx hst (hAV haA) (hAV hbA) (Ne.symm hba) ha2 hb2
      rcases nested hx hB hAt with hBA | hAB
      · have hBne : B.Nonempty := by
          rcases hsep with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ⟨_, h⟩
        have hBneA : B ≠ A := by
          rintro rfl
          rcases hsep with ⟨_, h⟩ | ⟨_, h⟩
          · exact h hbA
          · exact h haA
        have hlt : B.card < A.card := card_lt_card (ssubset_of_subset_of_ne hBA hBneA)
        have := hAmin B (by simp only [F, mem_filter, mem_powerset]; exact ⟨hB.1, hBne, hB⟩)
        omega
      · rcases hsep with ⟨_, h⟩ | ⟨_, h⟩
        · exact h (hAB hbA)
        · exact h (hAB haA)
    have hsum : ∑ i ∈ A, x i = x a + ((A.card : ℤ) - 1) := by
      rw [← add_sum_erase A x haA]
      congr 1
      rw [sum_congr rfl (fun b hb => hone b (mem_of_mem_erase hb) (ne_of_mem_erase hb))]
      simp [card_erase_of_mem haA, Nat.cast_sub hA1]
    have hxa := single_le hx (hAV haA)
    refine ⟨a, hAV haA, ?_⟩
    have ht := hAt.2
    rcases Nat.lt_or_ge A.card 2 with hs | hs
    · have hc1 : A.card = 1 := by omega
      rw [hsum, hc1, g_one] at ht
      push_cast at ht
      linarith
    · have h1 : (0 : ℤ) ≤ ((A.card : ℤ) - 1) * (2 * V.card - 2 - A.card) := by
        apply mul_nonneg <;> push_cast <;> omega
      nlinarith
  · push Not at hL
    exfalso
    have hsum : ∑ i ∈ A, x i = A.card := by
      rw [sum_congr rfl (fun b hb => (show x b = 1 by have := hx.1 b (hAV hb); have := hL b hb; omega))]
      simp
    have ht := hAt.2
    rw [hsum] at ht
    have hm : ((A.card : ℤ)) * (2 * V.card - 1 - A.card) = 0 := by linarith
    rcases mul_eq_zero.1 hm with h | h
    · omega
    · have hVc : V.card = 1 := by omega
      have hAc : A.card = V.card := by omega
      have := eq_of_subset_of_card_le hAV (by omega)
      subst this
      have := hL a0 ha0
      omega

def feas_erase {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) {a : Fin n} (ha : a ∈ V)
    (hxa : x a = V.card) : FeasV (V.erase a) x := by
  refine ⟨fun i hi => hx.1 i (mem_of_mem_erase hi), ?_⟩
  intro S hS
  have haS : a ∉ S := fun h => (mem_erase.1 (hS h)).1 rfl
  have := hx.2 (insert a S) (insert_subset ha (hS.trans (erase_subset _ _)))
  rw [sum_insert haS, card_insert_of_notMem haS, g_shift, hxa] at this
  rw [card_erase_of_mem ha]
  push_cast at this
  linarith

def lift_feas {n : ℕ} {V : Finset (Fin n)} {y : Fin n → ℤ} {a : Fin n} (ha : a ∈ V)
    (hy : FeasV (V.erase a) y) (hya : y a = V.card) : FeasV V y := by
  have hV1 : 1 ≤ V.card := card_pos.2 ⟨a, ha⟩
  have hVe : (V.erase a).card = V.card - 1 := card_erase_of_mem ha
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases h : i = a
    · subst h; rw [hya]; exact_mod_cast hV1
    · exact hy.1 i (mem_erase.2 ⟨h, hi⟩)
  · intro S hS
    by_cases haS : a ∈ S
    · rw [← add_sum_erase S y haS]
      have h1 := hy.2 (S.erase a) (erase_subset_erase a hS)
      have hS1 : 1 ≤ S.card := card_pos.2 ⟨a, haS⟩
      rw [hVe, card_erase_of_mem haS] at h1
      have : g V.card S.card = V.card + g (V.card - 1) (S.card - 1) := by
        rw [← g_shift]; congr 1; omega
      rw [this, hya]; push_cast; linarith
    · have hS' : S ⊆ V.erase a := fun i hi => mem_erase.2 ⟨fun h => haS (h ▸ hi), hS hi⟩
      have h1 := hy.2 S hS'
      rw [hVe] at h1
      have := g_mono V.card S.card
      have : (g (V.card - 1) S.card : ℤ) ≤ g V.card S.card := by exact_mod_cast this
      linarith

def move_erase {n : ℕ} {V : Finset (Fin n)} {a : Fin n} {d : Fin n → ℤ} (hd : IsMove (V.erase a) d) :
    IsMove V d ∧ d a = 0 := by
  rcases hd with ⟨b, hb, rfl⟩ | ⟨b, hb, c, hc, hbc, rfl⟩
  · have hba : b ≠ a := ne_of_mem_erase hb
    exact ⟨Or.inl ⟨b, mem_of_mem_erase hb, rfl⟩, by simp [Pi.single_apply, Ne.symm hba]⟩
  · have hba : b ≠ a := ne_of_mem_erase hb
    have hca : c ≠ a := ne_of_mem_erase hc
    exact ⟨Or.inr ⟨b, mem_of_mem_erase hb, c, mem_of_mem_erase hc, hbc, rfl⟩,
      by simp [Pi.single_apply, Ne.symm hba, Ne.symm hca]⟩

def stuck_erase {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hst : StuckV V x) {a : Fin n}
    (ha : a ∈ V) (hxa : x a = V.card) : StuckV (V.erase a) x := by
  intro d hd ⟨h1, h2⟩
  obtain ⟨hdV, hda⟩ := move_erase hd
  apply hst d hdV
  exact ⟨lift_feas ha h1 (by simp [hda, hxa]), lift_feas ha h2 (by simp [hda, hxa])⟩

def pf_lift {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) {a : Fin n} (ha : a ∈ V)
    (h : PFV (V.erase a) x) : PFV V x := by
  intro j hj hjV
  rcases Nat.lt_or_ge j V.card with hlt | hge
  · have := h j hj (by rw [card_erase_of_mem ha]; omega)
    exact this.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  · have : (V.filter fun i => x i ≤ j) = V := by
      apply filter_true_of_mem
      intro i hi
      have := single_le hx hi
      have : (V.card : ℤ) ≤ j := by exact_mod_cast hge
      linarith
    rw [this]; exact hjV

def pf_ones {n : ℕ} {V : Finset (Fin n)} {x : Fin n → ℤ} (hx : FeasV V x) (hL : ∀ a ∈ V, x a < 2) :
    PFV V x := by
  intro j hj hjV
  have : (V.filter fun i => x i ≤ j) = V := by
    apply filter_true_of_mem
    intro i hi
    have := hL i hi
    have : (1 : ℤ) ≤ j := by exact_mod_cast hj
    linarith
  rw [this]; exact hjV

def stuck_pf {n : ℕ} : ∀ (N : ℕ) (V : Finset (Fin n)) (x : Fin n → ℤ), V.card = N → FeasV V x →
    StuckV V x → PFV V x := by
  intro N
  induction N with
  | zero => intro V x hV _ _ j hj hjN; omega
  | succ N ih =>
    intro V x hV hx hst
    by_cases hL : ∃ a0 ∈ V, 2 ≤ x a0
    · obtain ⟨a0, ha0, h0⟩ := hL
      obtain ⟨a, haV, hxa⟩ := exists_top hx hst ha0 h0
      have hV' : (V.erase a).card = N := by rw [card_erase_of_mem haV]; omega
      exact pf_lift hx haV (ih _ x hV' (feas_erase hx haV hxa) (stuck_erase hst haV hxa))
    · push Not at hL
      exact pf_ones hx hL

/-! ### moves -/

def lin {n : ℕ} (c : Fin n ⊕ Finset (Fin n)) (x : Fin n → ℤ) : ℤ :=
  match c with
  | .inl i => -x i
  | .inr S => ∑ i ∈ S, x i

def bnd (n : ℕ) (c : Fin n ⊕ Finset (Fin n)) : ℤ :=
  match c with
  | .inl _ => -1
  | .inr S => (g n S.card : ℤ)

noncomputable def NT {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n ⊕ Finset (Fin n)) :=
  univ.filter fun c => lin c x ≠ bnd n c

def lin_add_smul {n : ℕ} (c : Fin n ⊕ Finset (Fin n)) (x d : Fin n → ℤ) (t : ℤ) :
    lin c (x + t • d) = lin c x + t * lin c d := by
  cases c with
  | inl i => simp [lin]; ring
  | inr S => simp [lin, sum_add_distrib, mul_sum]

def lin_neg {n : ℕ} (c : Fin n ⊕ Finset (Fin n)) (d : Fin n → ℤ) : lin c (-d) = - lin c d := by
  cases c with
  | inl i => simp [lin]
  | inr S => simp [lin, sum_neg_distrib]

def lin_add {n : ℕ} (c : Fin n ⊕ Finset (Fin n)) (x d : Fin n → ℤ) : lin c (x + d) = lin c x + lin c d := by
  have := lin_add_smul c x d 1; simpa using this

def feas_iff {n : ℕ} (x : Fin n → ℤ) : FeasV univ x ↔ ∀ c, lin c x ≤ bnd n c := by
  constructor
  · rintro ⟨h1, h2⟩ c
    cases c with
    | inl i => have := h1 i (mem_univ _); simp [lin, bnd]; linarith
    | inr S => have := h2 S (subset_univ _); simpa [lin, bnd, card_univ, Fintype.card_fin] using this
  · intro h
    refine ⟨fun i _ => ?_, fun S _ => ?_⟩
    · have := h (.inl i); simp [lin, bnd] at this; linarith
    · have := h (.inr S); simpa [lin, bnd, card_univ, Fintype.card_fin] using this

def extreme {n : ℕ} {x d : Fin n → ℤ} (hx : ∀ c, lin c x ≤ bnd n c) (hp : ∀ c, lin c (x + d) ≤ bnd n c)
    (hm : ∀ c, lin c (x + -d) ≤ bnd n c) (hd1 : ∀ c, lin c d ≤ 1)
    (hbd : ∃ T : ℕ, ¬ ∀ c, lin c (x + ((T : ℤ) + 1) • d) ≤ bnd n c) :
    ∃ t : ℕ, (∀ c, lin c (x + (t : ℤ) • d) ≤ bnd n c) ∧ NT (x + (t : ℤ) • d) ⊂ NT x := by
  classical
  let t0 := Nat.find hbd
  have hspec : ¬ ∀ c, lin c (x + ((t0 : ℤ) + 1) • d) ≤ bnd n c := Nat.find_spec hbd
  have ht0 : 1 ≤ t0 := by
    by_contra h0
    have : t0 = 0 := by omega
    apply hspec
    rw [this]; simpa using hp
  have hfeas : ∀ c, lin c (x + (t0 : ℤ) • d) ≤ bnd n c := by
    have := Nat.find_min hbd (m := t0 - 1) (by omega)
    push Not at this
    have e : ((t0 - 1 : ℕ) : ℤ) + 1 = t0 := by push_cast [Nat.cast_sub ht0]; ring
    rw [e] at this
    exact this
  refine ⟨t0, hfeas, ?_⟩
  have hsub : NT (x + (t0 : ℤ) • d) ⊆ NT x := by
    intro c hc
    simp only [NT, mem_filter, mem_univ, true_and] at hc ⊢
    intro he
    apply hc
    have a1 := hp c; have a2 := hm c
    rw [lin_add] at a1 a2
    rw [lin_neg] at a2
    have : lin c d = 0 := by linarith
    rw [lin_add_smul, this, he]; ring
  rw [ssubset_iff_of_subset hsub]
  push Not at hspec
  obtain ⟨c, hc⟩ := hspec
  refine ⟨c, ?_, ?_⟩
  · simp only [NT, mem_filter, mem_univ, true_and]
    intro he
    have hf := hfeas c
    rw [lin_add_smul] at hf hc
    have hd := hd1 c
    have h1 : (1 : ℤ) ≤ t0 := by exact_mod_cast ht0
    rcases le_or_gt (lin c d) 0 with h | h
    · have : ((t0 : ℤ) + 1) * lin c d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    · have : (0 : ℤ) ≤ ((t0 : ℤ) - 1) * (lin c d - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  · simp only [NT, mem_filter, mem_univ, true_and, not_not]
    have hf := hfeas c
    rw [lin_add_smul] at hf hc ⊢
    have hd := hd1 c
    have hpos : 0 < lin c d := by nlinarith
    have h1 : lin c d = 1 := by omega
    rw [h1] at hc hf ⊢
    linarith

def move_lin {n : ℕ} {d : Fin n → ℤ} (hd : IsMove univ d) (c : Fin n ⊕ Finset (Fin n)) :
    -1 ≤ lin c d ∧ lin c d ≤ 1 := by
  rcases hd with ⟨a, _, rfl⟩ | ⟨a, _, b, _, hab, rfl⟩
  · cases c with
    | inl i => simp only [lin, Pi.single_apply]; split_ifs <;> simp
    | inr S => simp only [lin, sum_pi_single']; split_ifs <;> simp
  · cases c with
    | inl i => simp only [lin, Pi.sub_apply, Pi.single_apply]; split_ifs <;> simp_all
    | inr S =>
      simp only [lin, Pi.sub_def, sum_sub_distrib, sum_pi_single']
      split_ifs <;> simp

def move_bound {n : ℕ} {x d : Fin n → ℤ} (hx : ∀ c, lin c x ≤ bnd n c) {a : Fin n}
    (hda : d a = 1 ∨ d a = -1) : ∃ T : ℕ, ¬ ∀ c, lin c (x + ((T : ℤ) + 1) • d) ≤ bnd n c := by
  refine ⟨n, fun h => ?_⟩
  have h1 := hx (.inl a)
  have h2 := hx (.inr {a})
  simp [lin, bnd, g_one] at h1 h2
  rcases hda with hd | hd
  · have := h (.inr {a}); simp [lin, bnd, g_one, hd] at this; linarith
  · have := h (.inl a); simp [lin, bnd, hd] at this; linarith

def move_coord {n : ℕ} {d : Fin n → ℤ} (hd : IsMove univ d) : ∃ a, d a = 1 := by
  rcases hd with ⟨a, _, rfl⟩ | ⟨a, _, b, _, hab, rfl⟩
  · exact ⟨a, by simp⟩
  · exact ⟨a, by simp [Pi.single_apply, hab]⟩

abbrev PFset (n : ℕ) : Set (Fin n → ℝ) := {y | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)}

def hard {n : ℕ} : ∀ m (x : Fin n → ℤ), (NT x).card = m → FeasV univ x →
    (fun i => (x i : ℝ)) ∈ convexHull ℝ (PFset n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hm hx
  by_cases hst : StuckV univ x
  · have hpf := stuck_pf _ univ x rfl hx hst
    apply subset_convexHull
    refine ⟨fun i => (x i).toNat, ⟨fun i => ?_, fun j hj hjn => ?_⟩, ?_⟩
    · have := hx.1 i (mem_univ _)
      show 1 ≤ (x i).toNat
      omega
    · have := hpf j hj (by simpa using hjn)
      convert this using 2
      ext i; simp [Int.toNat_le]
    · funext i
      have := hx.1 i (mem_univ _)
      show ((x i : ℤ) : ℝ) = (((x i).toNat : ℕ) : ℝ)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  · simp only [StuckV, not_forall, not_not] at hst
    obtain ⟨d, hd, hp, hmi⟩ := hst
    rw [feas_iff] at hx hp hmi
    have hmi' : ∀ c, lin c (x + -d) ≤ bnd n c := by simpa [sub_eq_add_neg] using hmi
    obtain ⟨a, ha⟩ := move_coord hd
    obtain ⟨t1, hf1, hs1⟩ := extreme hx hp hmi' (fun c => (move_lin hd c).2) (move_bound hx (Or.inl ha))
    obtain ⟨t2, hf2, hs2⟩ := extreme (d := -d) hx hmi' (by simpa using hp)
      (fun c => by rw [lin_neg]; linarith [(move_lin hd c).1])
      (move_bound hx (a := a) (Or.inr (by simp [ha])))
    have h1 := ih _ (hm ▸ card_lt_card hs1) _ rfl ((feas_iff _).2 hf1)
    have h2 := ih _ (hm ▸ card_lt_card hs2) _ rfl ((feas_iff _).2 hf2)
    have ht1 : (0 : ℝ) < t1 := by
      rcases Nat.eq_zero_or_pos t1 with h | h
      · subst h; simp at hs1
      · exact_mod_cast h
    have ht2 : (0 : ℝ) < t2 := by
      rcases Nat.eq_zero_or_pos t2 with h | h
      · subst h; simp at hs2
      · exact_mod_cast h
    have hs : (t1 : ℝ) + t2 ≠ 0 := by positivity
    apply (convex_convexHull ℝ _).segment_subset h1 h2
    refine ⟨t2 / (t1 + t2), t1 / (t1 + t2), by positivity, by positivity, by field_simp; ring, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_neg, Int.cast_natCast]
    field_simp
    ring

def hull_iff (x : Fin n → ℤ) :
    (fun i => (x i : ℝ)) ∈ convexHull ℝ {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)} ↔
      (∀ i, 1 ≤ x i) ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ (g n S.card : ℤ) := by
  constructor
  · intro hx
    let K : Set (Fin n → ℝ) := {y | (∀ i, 1 ≤ y i) ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ (g n S.card : ℝ)}
    have hK : Convex ℝ K := by
      intro y hy z hz a b ha hb hab
      refine ⟨fun i => ?_, fun S => ?_⟩
      · have := hy.1 i; have := hz.1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · have := hy.2 S; have := hz.2 S
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        nlinarith
    have hsub : {y : Fin n → ℝ | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)} ⊆ K := by
      rintro y ⟨f, hf, rfl⟩
      refine ⟨fun i => by simp only; exact_mod_cast hf.1 i, fun S => ?_⟩
      have := pf_sum hf S
      simp only
      exact_mod_cast this
    have := convexHull_min hsub hK hx
    refine ⟨fun i => by have h := this.1 i; simp only at h; exact_mod_cast h, fun S => ?_⟩
    have := this.2 S
    simp only at this
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    exact hard _ x rfl ⟨fun i _ => h1 i, fun S _ => by simpa [card_univ, Fintype.card_fin] using h2 S⟩

end HULL

end W151


namespace W151

section XYsec

def Bases_congr {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends ends' : ι → Sym2 (Fin n))
    (h : ∀ i ∈ I, ends i = ends' i) : Bases V I ends = Bases V I ends' := by
  unfold Bases
  apply Finset.filter_congr
  intro H hH
  rw [mem_powerset] at hH
  constructor
  · rintro ⟨h1, c, hc, hi⟩; exact ⟨h1, c, fun i hi' => h i (hH hi') ▸ hc i hi', hi⟩
  · rintro ⟨h1, c, hc, hi⟩; exact ⟨h1, c, fun i hi' => (h i (hH hi')).symm ▸ hc i hi', hi⟩

def diag_inj {n : ℕ} {a b : Fin n} (h : s(a, a) = s(b, b)) : a = b := by
  rcases Sym2.eq_iff.1 h with h | h <;> exact h.1

/-- number of loops at `v` -/
noncomputable def nl {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (v : Fin n) : ℕ :=
  (I.filter fun i => ends i = s(v, v)).card

def Bases_loops {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n))
    (hV : Valid V I ends) (hd : ∀ i ∈ I, (ends i).IsDiag) :
    (Bases V I ends).card = ∏ v ∈ V, nl I ends v := by
  suffices H : ∀ k, ∀ (V : Finset (Fin n)) (I : Finset ι),
      I.card = k → Valid V I ends → (∀ i ∈ I, (ends i).IsDiag) →
        (Bases V I ends).card = ∏ v ∈ V, nl I ends v from H _ V I rfl hV hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V I hk hV hd
  rcases I.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · rw [Bases_empty]
    split_ifs with h
    · subst h; simp
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 h
      exact (Finset.prod_eq_zero hv (by simp [nl])).symm
  · obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends l)
    have hei : ends l = s(a, b) := hab.symm
    have hab' : a = b := by have := hd l hl; rw [hei] at this; exact this
    subst hab'
    have hlt : (I.erase l).card < k := hk ▸ Finset.card_erase_lt_of_mem hl
    have haV : a ∈ V := hV l hl a (by rw [hei]; exact Sym2.mem_mk_left a a)
    have hlt2 : (remI I ends a l).card < k :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hlt
    have hrem : ∀ i ∈ remI I ends a l, remv a (ends i) = ends i := by
      intro i hi
      simp only [remI, mem_filter, mem_erase] at hi
      obtain ⟨⟨_, hiI⟩, hne⟩ := hi
      obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ends i)
      have hxy' : ends i = s(x, y) := hxy.symm
      have hx : x = y := by have := hd i hiI; rw [hxy'] at this; exact this
      subst hx
      have hxa : x ≠ a := fun h => hne (by rw [hxy', h])
      unfold remv
      rw [dif_neg]; rw [hxy']; simp [Ne.symm hxa]
    have hvalid2 : Valid (V.erase a) (remI I ends a l) ends := by
      intro i hi x hx
      have := valid_remv hV l a i hi x
      simp only [hrem i hi] at this; exact this hx
    rw [B_loop V I ends hV l hl a hei, Bases_congr _ _ _ ends hrem,
      ih _ hlt V (I.erase l) rfl (valid_erase hV l) (fun i hi => hd i (mem_of_mem_erase hi)),
      ih _ hlt2 _ _ rfl hvalid2 (fun i hi => by
        simp only [remI, mem_filter, mem_erase] at hi; exact hd i hi.1.2)]
    have e1 : ∀ x ∈ V.erase a, nl (I.erase l) ends x = nl I ends x := by
      intro x hx
      have hxa := (mem_erase.1 hx).1
      unfold nl; congr 1; ext i
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, h⟩, h2⟩; exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩; refine ⟨⟨fun hil => ?_, h⟩, h2⟩
        subst hil; rw [hei] at h2; exact hxa (diag_inj h2).symm
    have e2 : ∀ x ∈ V.erase a, nl (remI I ends a l) ends x = nl I ends x := by
      intro x hx
      have hxa := (mem_erase.1 hx).1
      unfold nl remI; congr 1; ext i
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨⟨_, h⟩, _⟩, h2⟩; exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩
        have hil : i ≠ l := fun hil => by
          subst hil; rw [hei] at h2; exact hxa (diag_inj h2).symm
        refine ⟨⟨⟨hil, h⟩, fun h3 => ?_⟩, h2⟩
        rw [h2] at h3; exact hxa (diag_inj h3)
    have e3 : nl (I.erase l) ends a + 1 = nl I ends a := by
      unfold nl
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one (mem_filter.2 ⟨hl, hei⟩)
    rw [← Finset.mul_prod_erase V _ haV, ← Finset.mul_prod_erase V _ haV,
      Finset.prod_congr rfl e1, Finset.prod_congr rfl e2, ← e3]
    ring


noncomputable def dg {ι : Type*} {n : ℕ} (ends : ι → Sym2 (Fin n)) (o : Option ι) : ℕ :=
  o.elim 1 (fun i => if (ends i).IsDiag then 2 else 1)

noncomputable def Ch {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) :
    Finset (Fin n → Option ι) :=
  (Fintype.piFinset fun v => if v ∈ V then (I.filter fun i => v ∈ ends i).image some
    else {none}).filter (fun φ => ∀ v ∈ V, ∀ w ∈ V, φ v = φ w → v = w)

noncomputable def Yc {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) : ℕ :=
  ∑ φ ∈ Ch V I ends, ∏ v ∈ V, dg ends (φ v)

def mem_Ch {ι : Type*} {n : ℕ} {V : Finset (Fin n)} {I : Finset ι} {ends : ι → Sym2 (Fin n)}
    {φ : Fin n → Option ι} : φ ∈ Ch V I ends ↔ (∀ v, v ∉ V → φ v = none) ∧
      (∀ v ∈ V, ∃ i ∈ I, v ∈ ends i ∧ φ v = some i) ∧
      (∀ v ∈ V, ∀ w ∈ V, φ v = φ w → v = w) := by
  unfold Ch
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_, h2⟩
    · have := h1 v; rw [if_neg hv] at this; simpa using this
    · have := h1 v; rw [if_pos hv] at this
      obtain ⟨i, hi, he⟩ := mem_image.1 this
      exact ⟨i, (mem_filter.1 hi).1, (mem_filter.1 hi).2, he.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v => ?_, h3⟩
    by_cases hv : v ∈ V
    · rw [if_pos hv]; obtain ⟨i, hi, hvi, he⟩ := h2 v hv
      exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, hvi⟩, he.symm⟩
    · rw [if_neg hv, h1 v hv]; exact mem_singleton_self _

def key_dg {n : ℕ} (a b u w : Fin n) (huw : u ≠ w) (h : contr u w a = u ∨ contr u w b = u) :
    (if (s(contr u w a, contr u w b)).IsDiag then 2 else 1) =
      (if w ∈ s(a, b) then (if s(a, b).IsDiag then 2 else 1) else 0) +
      (if u ∈ s(a, b) then (if s(a, b).IsDiag then 2 else 1) else 0) := by
  unfold contr at h ⊢
  simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff]
  by_cases ha : a = w <;> by_cases hb : b = w <;> simp only [ha, hb, if_true, if_false] at h ⊢ <;>
    split_ifs <;> simp_all <;> omega

def diag_map {n : ℕ} (v y u w : Fin n) (hvu : v ≠ u) (hvw : v ≠ w) :
    (s(contr u w v, contr u w y)).IsDiag ↔ (s(v, y)).IsDiag := by
  unfold contr
  simp only [Sym2.mk_isDiag_iff]
  split_ifs <;> simp_all

def Y_edge {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (e : ι) (he : e ∈ I) (u w : Fin n) (huw : u ≠ w) (hew : ends e = s(u, w)) :
    Yc V I ends = Yc V (I.erase e) ends +
      Yc (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) := by
  have huV : u ∈ V := hV e he u (by rw [hew]; exact Sym2.mem_mk_left u w)
  have hwV : w ∈ V := hV e he w (by rw [hew]; exact Sym2.mem_mk_right u w)
  have contr_eq : ∀ x, contr u w x ≠ u → contr u w x = x := by
    intro x hx; unfold contr at hx ⊢; split_ifs at hx ⊢ with h
    · exact absurd rfl hx
    · rfl
  have contr_u : ∀ x, contr u w x = u → x = u ∨ x = w := by
    intro x hx; unfold contr at hx; split_ifs at hx with h
    · exact Or.inr h
    · exact Or.inl hx
  have hee : ∀ v, v ∈ ends e → v = u ∨ v = w := fun v hv => by
    rw [hew] at hv; exact Sym2.mem_iff.1 hv
  set ends' := fun i => Sym2.map (contr u w) (ends i) with hends'
  -- split off choices using e
  have split : Yc V I ends = Yc V (I.erase e) ends +
      ((∑ φ ∈ (Ch V I ends).filter (fun φ => φ u = some e), ∏ v ∈ V, dg ends (φ v)) +
       (∑ φ ∈ (Ch V I ends).filter (fun φ => φ w = some e), ∏ v ∈ V, dg ends (φ v))) := by
    unfold Yc
    rw [← Finset.sum_filter_add_sum_filter_not (Ch V I ends) (fun φ => ∀ v, φ v ≠ some e)]
    congr 1
    · congr 1; ext φ
      simp only [mem_filter, mem_Ch, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, fun v hv => ?_, h3⟩
        obtain ⟨i, hi, hvi, hφ⟩ := h2 v hv
        exact ⟨i, ⟨fun hie => h4 v (hie ▸ hφ), hi⟩, hvi, hφ⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, fun v hv => ?_, h3⟩, fun v hv => ?_⟩
        · obtain ⟨i, hi, hvi, hφ⟩ := h2 v hv; exact ⟨i, hi.2, hvi, hφ⟩
        · by_cases hvV : v ∈ V
          · obtain ⟨i, hi, hvi, hφ⟩ := h2 v hvV
            rw [hφ] at hv; exact hi.1 (Option.some_injective _ hv)
          · rw [h1 v hvV] at hv; simp at hv
    · rw [← Finset.sum_union]
      · congr 1; ext φ
        simp only [mem_filter, mem_union, not_forall, not_not]
        constructor
        · rintro ⟨hφ, v, hv⟩
          have hvV : v ∈ V := by
            by_contra h; rw [(mem_Ch.1 hφ).1 v h] at hv; simp at hv
          obtain ⟨i, _, hvi, hφv⟩ := (mem_Ch.1 hφ).2.1 v hvV
          rw [hφv] at hv; cases Option.some_injective _ hv
          rcases hee v hvi with rfl | rfl
          · exact Or.inl ⟨hφ, hφv⟩
          · exact Or.inr ⟨hφ, hφv⟩
        · rintro (⟨hφ, h⟩ | ⟨hφ, h⟩)
          · exact ⟨hφ, u, h⟩
          · exact ⟨hφ, w, h⟩
      · rw [Finset.disjoint_filter]
        intro φ hφ h1 h2
        exact huw ((mem_Ch.1 hφ).2.2 u huV w hwV (h1.trans h2.symm))
  rw [split]
  congr 1
  set V' := V.erase w with hV'
  have huV' : u ∈ V' := mem_erase.2 ⟨huw, huV⟩
  let wG : (Fin n → Option ι) → ℕ := fun ψ => ∏ v ∈ V', dg ends (ψ v)
  let pw : (Fin n → Option ι) → Prop := fun ψ => ∃ f, ψ u = some f ∧ w ∈ ends f
  let pu : (Fin n → Option ι) → Prop := fun ψ => ∃ f, ψ u = some f ∧ u ∈ ends f
  have contr_pre : ∀ (v : Fin n) (i : ι), v ≠ u → v ∈ ends' i → v ∈ ends i := by
    intro v i hvu hv
    obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.1 hv
    have := contr_eq x (hxv ▸ hvu); rw [← hxv, this]; exact hx
  -- part A
  have hA : (∑ φ ∈ (Ch V I ends).filter (fun φ => φ u = some e), ∏ v ∈ V, dg ends (φ v)) =
      ∑ ψ ∈ (Ch V' (I.erase e) ends').filter pw, wG ψ := by
    refine Finset.sum_nbij' (fun φ => Function.update (Function.update φ w none) u (φ w))
      (fun ψ => Function.update (Function.update ψ u (some e)) w (ψ u)) ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [mem_filter, coe_filter, Set.mem_ofPred_eq, mem_coe] at hφ ⊢
      obtain ⟨hφ, hu⟩ := hφ
      obtain ⟨h1, h2, h3⟩ := mem_Ch.1 hφ
      obtain ⟨f, hfI, hwf, hφw⟩ := h2 w hwV
      have hfe : f ≠ e := fun h => huw (h3 u huV w hwV (by rw [hu, hφw, h]))
      refine ⟨mem_Ch.2 ⟨fun v hv => ?_, fun v hv => ?_, fun x hx y hy hxy => ?_⟩, f, ?_, hwf⟩
      · by_cases hvu : v = u
        · exact absurd (hvu ▸ huV') hv
        · rw [Function.update_of_ne hvu]
          by_cases hvw : v = w
          · rw [hvw, Function.update_self]
          · rw [Function.update_of_ne hvw]; exact h1 v (fun h => hv (mem_erase.2 ⟨hvw, h⟩))
      · have hvw := (mem_erase.1 hv).1
        by_cases hvu : v = u
        · subst hvu; rw [Function.update_self, hφw]
          exact ⟨f, mem_erase.2 ⟨hfe, hfI⟩, Sym2.mem_map.2 ⟨w, hwf, by simp [contr]⟩, rfl⟩
        · rw [Function.update_of_ne hvu, Function.update_of_ne hvw]
          obtain ⟨i, hiI, hvi, hφv⟩ := h2 v (mem_erase.1 hv).2
          have hie : i ≠ e := fun h => hvu (h3 v (mem_erase.1 hv).2 u huV (by rw [hφv, hu, h]))
          refine ⟨i, mem_erase.2 ⟨hie, hiI⟩, Sym2.mem_map.2 ⟨v, hvi, by simp [contr, hvw]⟩, hφv⟩
      · have hxw := (mem_erase.1 hx).1; have hyw := (mem_erase.1 hy).1
        have hxV := (mem_erase.1 hx).2; have hyV := (mem_erase.1 hy).2
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · rw [hxu, hyu]
        · subst hxu
          rw [Function.update_self, Function.update_of_ne hyu, Function.update_of_ne hyw] at hxy
          exact absurd (h3 w hwV y hyV hxy) (Ne.symm hyw)
        · subst hyu
          rw [Function.update_self, Function.update_of_ne hxu, Function.update_of_ne hxw] at hxy
          exact absurd (h3 x hxV w hwV hxy) hxw
        · rw [Function.update_of_ne hxu, Function.update_of_ne hxw, Function.update_of_ne hyu,
            Function.update_of_ne hyw] at hxy
          exact h3 x hxV y hyV hxy
      · rw [Function.update_self]; exact hφw
    · intro ψ hψ
      simp only [mem_filter, coe_filter, Set.mem_ofPred_eq, mem_coe] at hψ ⊢
      obtain ⟨hψ, f, hψu, hwf⟩ := hψ
      obtain ⟨h1, h2, h3⟩ := mem_Ch.1 hψ
      obtain ⟨f', hf'I, -, hψu'⟩ := h2 u huV'
      rw [hψu] at hψu'; cases Option.some_injective _ hψu'
      have hfe := (mem_erase.1 hf'I).1
      refine ⟨mem_Ch.2 ⟨fun v hv => ?_, fun v hv => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
      · have hvw : v ≠ w := fun h => hv (h ▸ hwV)
        have hvu : v ≠ u := fun h => hv (h ▸ huV)
        rw [Function.update_of_ne hvw, Function.update_of_ne hvu]
        exact h1 v (fun h => hv (mem_erase.1 h).2)
      · by_cases hvw : v = w
        · subst hvw; rw [Function.update_self, hψu]
          exact ⟨f, (mem_erase.1 hf'I).2, hwf, rfl⟩
        · rw [Function.update_of_ne hvw]
          by_cases hvu : v = u
          · subst hvu; rw [Function.update_self]; exact ⟨e, he, by rw [hew]; exact Sym2.mem_mk_left _ _, rfl⟩
          · rw [Function.update_of_ne hvu]
            obtain ⟨i, hiI, hvi, hψv⟩ := h2 v (mem_erase.2 ⟨hvw, hv⟩)
            exact ⟨i, (mem_erase.1 hiI).2, contr_pre v i hvu hvi, hψv⟩
      · -- values: u ↦ e, w ↦ ψ u, other v ↦ ψ v
        have val : ∀ v ∈ V, v ≠ u → v ≠ w → ψ v ≠ some e ∧ ψ v ≠ ψ u := by
          intro v hv hvu hvw
          obtain ⟨i, hiI, -, hψv⟩ := h2 v (mem_erase.2 ⟨hvw, hv⟩)
          refine ⟨fun h => (mem_erase.1 hiI).1 (Option.some_injective _ (hψv.symm.trans h)),
            fun h => hvu (h3 v (mem_erase.2 ⟨hvw, hv⟩) u huV' h)⟩
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · rw [hxw, hyw]
        · subst hxw; rw [Function.update_self, Function.update_of_ne hyw] at hxy
          by_cases hyu : y = u
          · subst hyu; rw [Function.update_self, hψu] at hxy
            exact absurd (Option.some_injective _ hxy) hfe
          · rw [Function.update_of_ne hyu] at hxy; exact absurd hxy.symm (val y hy hyu hyw).2
        · subst hyw; rw [Function.update_self, Function.update_of_ne hxw] at hxy
          by_cases hxu : x = u
          · subst hxu; rw [Function.update_self, hψu] at hxy
            exact absurd (Option.some_injective _ hxy).symm hfe
          · rw [Function.update_of_ne hxu] at hxy; exact absurd hxy (val x hx hxu hxw).2
        · rw [Function.update_of_ne hxw, Function.update_of_ne hyw] at hxy
          by_cases hxu : x = u <;> by_cases hyu : y = u
          · rw [hxu, hyu]
          · subst hxu; rw [Function.update_self, Function.update_of_ne hyu] at hxy
            exact absurd hxy.symm (val y hy hyu hyw).1
          · subst hyu; rw [Function.update_self, Function.update_of_ne hxu] at hxy
            exact absurd hxy (val x hx hxu hxw).1
          · rw [Function.update_of_ne hxu, Function.update_of_ne hyu] at hxy
            exact h3 x (mem_erase.2 ⟨hxw, hx⟩) y (mem_erase.2 ⟨hyw, hy⟩) hxy
      · rw [Function.update_of_ne huw, Function.update_self]
    · intro φ hφ
      simp only [mem_filter, coe_filter, Set.mem_ofPred_eq, mem_coe] at hφ
      funext v
      by_cases hvw : v = w
      · subst hvw; simp [Function.update_of_ne (Ne.symm huw)]
      · rw [Function.update_of_ne hvw]
        by_cases hvu : v = u
        · subst hvu; rw [Function.update_self, hφ.2]
        · rw [Function.update_of_ne hvu, Function.update_of_ne hvu, Function.update_of_ne hvw]
    · intro ψ hψ
      simp only [mem_filter, coe_filter, Set.mem_ofPred_eq, mem_coe] at hψ
      have hψw : ψ w = none := (mem_Ch.1 hψ.1).1 w (fun h => (mem_erase.1 h).1 rfl)
      funext v
      by_cases hvu : v = u
      · subst hvu; simp [Function.update_of_ne huw]
      · rw [Function.update_of_ne hvu]
        by_cases hvw : v = w
        · subst hvw; rw [Function.update_self, hψw]
        · rw [Function.update_of_ne hvw, Function.update_of_ne hvw, Function.update_of_ne hvu]
    · intro φ hφ
      simp only [mem_filter] at hφ
      simp only [wG]
      rw [← Finset.mul_prod_erase V _ hwV, ← Finset.mul_prod_erase V' _ huV',
        ← Finset.mul_prod_erase V' _ huV', Function.update_self]
      have : ∀ v ∈ V'.erase u, dg ends (φ v) =
          dg ends (Function.update (Function.update φ w none) u (φ w) v) := by
        intro v hv
        rw [Function.update_of_ne (mem_erase.1 hv).1,
          Function.update_of_ne (mem_erase.1 (mem_erase.1 hv).2).1]
      rw [Finset.prod_congr rfl this, hφ.2]
      simp [dg, hew, huw]
  have hB : (∑ φ ∈ (Ch V I ends).filter (fun φ => φ w = some e), ∏ v ∈ V, dg ends (φ v)) =
      ∑ ψ ∈ (Ch V' (I.erase e) ends').filter pu, wG ψ := by
    refine Finset.sum_nbij' (fun φ => Function.update φ w none)
      (fun ψ => Function.update ψ w (some e)) ?_ ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [mem_filter, mem_coe] at hφ ⊢
      obtain ⟨hφ, hw⟩ := hφ
      obtain ⟨h1, h2, h3⟩ := mem_Ch.1 hφ
      obtain ⟨f, hfI, huf, hφu⟩ := h2 u huV
      refine ⟨mem_Ch.2 ⟨fun v hv => ?_, fun v hv => ?_, fun x hx y hy hxy => ?_⟩, f, ?_, huf⟩
      · by_cases hvw : v = w
        · rw [hvw, Function.update_self]
        · rw [Function.update_of_ne hvw]; exact h1 v (fun h => hv (mem_erase.2 ⟨hvw, h⟩))
      · have hvw := (mem_erase.1 hv).1
        rw [Function.update_of_ne hvw]
        obtain ⟨i, hiI, hvi, hφv⟩ := h2 v (mem_erase.1 hv).2
        have hie : i ≠ e := fun h => hvw (h3 v (mem_erase.1 hv).2 w hwV (by rw [hφv, hw, h]))
        exact ⟨i, mem_erase.2 ⟨hie, hiI⟩, Sym2.mem_map.2 ⟨v, hvi, by simp [contr, hvw]⟩, hφv⟩
      · rw [Function.update_of_ne (mem_erase.1 hx).1, Function.update_of_ne (mem_erase.1 hy).1]
          at hxy
        exact h3 x (mem_erase.1 hx).2 y (mem_erase.1 hy).2 hxy
      · rw [Function.update_of_ne huw]; exact hφu
    · intro ψ hψ
      simp only [mem_filter, mem_coe] at hψ ⊢
      obtain ⟨hψ, f, hψu, huf⟩ := hψ
      obtain ⟨h1, h2, h3⟩ := mem_Ch.1 hψ
      refine ⟨mem_Ch.2 ⟨fun v hv => ?_, fun v hv => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
      · have hvw : v ≠ w := fun h => hv (h ▸ hwV)
        rw [Function.update_of_ne hvw]
        exact h1 v (fun h => hv (mem_erase.1 h).2)
      · by_cases hvw : v = w
        · subst hvw; rw [Function.update_self]
          exact ⟨e, he, by rw [hew]; exact Sym2.mem_mk_right _ _, rfl⟩
        · rw [Function.update_of_ne hvw]
          obtain ⟨i, hiI, hvi, hψv⟩ := h2 v (mem_erase.2 ⟨hvw, hv⟩)
          refine ⟨i, (mem_erase.1 hiI).2, ?_, hψv⟩
          by_cases hvu : v = u
          · subst hvu; rw [hψu] at hψv; cases Option.some_injective _ hψv; exact huf
          · exact contr_pre v i hvu hvi
      · have val : ∀ v ∈ V, v ≠ w → ψ v ≠ some e := by
          intro v hv hvw
          obtain ⟨i, hiI, -, hψv⟩ := h2 v (mem_erase.2 ⟨hvw, hv⟩)
          exact fun h => (mem_erase.1 hiI).1 (Option.some_injective _ (hψv.symm.trans h))
        by_cases hxw : x = w <;> by_cases hyw : y = w
        · rw [hxw, hyw]
        · subst hxw; rw [Function.update_self, Function.update_of_ne hyw] at hxy
          exact absurd hxy.symm (val y hy hyw)
        · subst hyw; rw [Function.update_self, Function.update_of_ne hxw] at hxy
          exact absurd hxy (val x hx hxw)
        · rw [Function.update_of_ne hxw, Function.update_of_ne hyw] at hxy
          exact h3 x (mem_erase.2 ⟨hxw, hx⟩) y (mem_erase.2 ⟨hyw, hy⟩) hxy
      · exact Function.update_self _ _ _
    · intro φ hφ
      simp only [mem_filter, mem_coe] at hφ
      funext v
      by_cases hvw : v = w
      · subst hvw; rw [Function.update_self, hφ.2]
      · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]
    · intro ψ hψ
      simp only [mem_filter, mem_coe] at hψ
      have hψw : ψ w = none := (mem_Ch.1 hψ.1).1 w (fun h => (mem_erase.1 h).1 rfl)
      funext v
      by_cases hvw : v = w
      · subst hvw; rw [Function.update_self, hψw]
      · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]
    · intro φ hφ
      simp only [mem_filter] at hφ
      simp only [wG]
      rw [← Finset.mul_prod_erase V _ hwV, hφ.2]
      have : ∀ v ∈ V', dg ends (φ v) = dg ends (Function.update φ w none v) := by
        intro v hv
        rw [Function.update_of_ne (mem_erase.1 hv).1]
      rw [Finset.prod_congr rfl this]
      simp [dg, hew, huw]
  rw [hA, hB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  unfold Yc
  refine Finset.sum_congr rfl (fun ψ hψ => ?_)
  obtain ⟨h1, h2, h3⟩ := mem_Ch.1 hψ
  obtain ⟨f, hfI, huf, hψu⟩ := h2 u huV'
  have rest : ∀ v ∈ V'.erase u, dg ends (ψ v) = dg ends' (ψ v) := by
    intro v hv
    have hvu := (mem_erase.1 hv).1
    have hvw := (mem_erase.1 (mem_erase.1 hv).2).1
    obtain ⟨g, -, hvg, hψv⟩ := h2 v (mem_erase.1 hv).2
    rw [hψv]
    have hvg' := contr_pre v g hvu hvg
    have hs := Sym2.other_spec hvg'
    simp only [dg, Option.elim, hends']
    rw [← hs, Sym2.map_mk]; simp only [diag_map v _ u w hvu hvw]
  simp only [wG]
  rw [← Finset.mul_prod_erase V' _ huV', ← Finset.mul_prod_erase V' _ huV',
    Finset.prod_congr rfl rest, hψu]
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends f)
  have hf : ends f = s(a, b) := hab.symm
  have hu2 : contr u w a = u ∨ contr u w b = u := by
    have : u ∈ Sym2.map (contr u w) (ends f) := huf
    rw [hf, Sym2.map_mk, Sym2.mem_iff] at this
    rcases this with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hk := key_dg a b u w huw hu2
  have epw : pw ψ ↔ w ∈ s(a, b) := by
    simp only [pw, hψu]; constructor
    · rintro ⟨g, hg, hwg⟩; cases Option.some_injective _ hg; rw [← hf]; exact hwg
    · intro h; exact ⟨f, rfl, hf ▸ h⟩
  have epu : pu ψ ↔ u ∈ s(a, b) := by
    simp only [pu, hψu]; constructor
    · rintro ⟨g, hg, hwg⟩; cases Option.some_injective _ hg; rw [← hf]; exact hwg
    · intro h; exact ⟨f, rfl, hf ▸ h⟩
  simp only [dg, Option.elim, hends', hf, Sym2.map_mk] at hk ⊢
  rw [hk]
  simp only [Option.some.injEq, exists_eq_left, exists_eq_left', hf]
  split_ifs <;> ring


def diag_rep {n : ℕ} {z : Sym2 (Fin n)} (h : z.IsDiag) : ∃ x, z = s(x, x) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep z
  have : a = b := by rw [← hab] at h; exact h
  subst this; exact ⟨a, hab.symm⟩

def Y_loops {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n))
    (hV : Valid V I ends) (hd : ∀ i ∈ I, (ends i).IsDiag) :
    Yc V I ends = 2 ^ V.card * ∏ v ∈ V, nl I ends v := by
  have hCh : Ch V I ends = Fintype.piFinset fun v => if v ∈ V then
      (I.filter fun i => v ∈ ends i).image some else {none} := by
    unfold Ch
    apply Finset.filter_true_of_mem
    intro φ hφ v hv w hw hvw
    rw [Fintype.mem_piFinset] at hφ
    have h1 := hφ v; rw [if_pos hv] at h1
    have h2 := hφ w; rw [if_pos hw] at h2
    obtain ⟨i, hi, hiv⟩ := mem_image.1 h1
    obtain ⟨j, hj, hjw⟩ := mem_image.1 h2
    rw [← hiv, ← hjw] at hvw
    cases Option.some_injective _ hvw
    obtain ⟨x, hx⟩ := diag_rep (hd i (mem_filter.1 hi).1)
    have a1 := (mem_filter.1 hi).2; have a2 := (mem_filter.1 hj).2
    rw [hx, Sym2.mem_iff] at a1 a2
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rfl
  unfold Yc
  have hw : ∀ φ ∈ Ch V I ends, ∏ v ∈ V, dg ends (φ v) = 2 ^ V.card := by
    intro φ hφ
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl (fun v hv => ?_)
    obtain ⟨i, hi, -, hφv⟩ := (mem_Ch.1 hφ).2.1 v hv
    simp [dg, hφv, hd i hi]
  rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_comm, hCh,
    Fintype.card_piFinset]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ V)]
  have e1 : Finset.univ.filter (fun v => v ∈ V) = V := by ext; simp
  rw [e1]
  have e2 : ∏ x ∈ Finset.univ.filter (fun v => v ∉ V), (if x ∈ V then
      ((I.filter fun i => x ∈ ends i).image some) else {none}).card = 1 := by
    apply Finset.prod_eq_one; intro x hx; rw [if_neg (mem_filter.1 hx).2]; rfl
  rw [e2, mul_one]
  refine Finset.prod_congr rfl (fun v hv => ?_)
  rw [if_pos hv, Finset.card_image_of_injective _ (Option.some_injective _)]
  unfold nl; congr 1
  apply Finset.filter_congr
  intro i hi
  obtain ⟨x, hx⟩ := diag_rep (hd i hi)
  rw [hx]; constructor
  · intro h; rw [Sym2.mem_iff] at h; rcases h with rfl | rfl <;> rfl
  · intro h; rw [diag_inj h]; exact Sym2.mem_mk_left _ _

/-- elements inside `S` -/
noncomputable def ins {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (S : Finset (Fin n)) : Finset ι :=
  I.filter fun i => ∀ v ∈ ends i, v ∈ S

noncomputable def Xc {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) : ℕ :=
  ∑ S ∈ V.powerset, (Bases S (ins I ends S) ends).card * (Bases (V \ S) (ins I ends (V \ S)) ends).card

def X_loops {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n))
    (hV : Valid V I ends) (hd : ∀ i ∈ I, (ends i).IsDiag) :
    Xc V I ends = 2 ^ V.card * ∏ v ∈ V, nl I ends v := by
  have key : ∀ S ⊆ V, (Bases S (ins I ends S) ends).card = ∏ v ∈ S, nl I ends v := by
    intro S hS
    rw [Bases_loops S (ins I ends S) ends (fun i hi => (mem_filter.1 hi).2)
      (fun i hi => hd i (mem_filter.1 hi).1)]
    refine Finset.prod_congr rfl (fun v hv => ?_)
    unfold nl ins; congr 1; ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, h2⟩; exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩
      refine ⟨⟨h, fun x hx => ?_⟩, h2⟩
      rw [h2, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> exact hv
  unfold Xc
  rw [Finset.sum_congr rfl (fun S hS => by
    rw [key S (mem_powerset.1 hS), key (V \ S) sdiff_subset,
      mul_comm, Finset.prod_sdiff (mem_powerset.1 hS)]),
    Finset.sum_const, Finset.card_powerset, smul_eq_mul]


def map_contr_id {n : ℕ} {u w : Fin n} {z : Sym2 (Fin n)} (h : w ∉ z) : Sym2.map (contr u w) z = z := by
  induction z using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk]
    have ha : a ≠ w := fun h' => h (h' ▸ Sym2.mem_mk_left _ _)
    have hb : b ≠ w := fun h' => h (h' ▸ Sym2.mem_mk_right _ _)
    simp [contr, ha, hb]

def ins_far {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (e : ι) (u w : Fin n)
    (hew : ends e = s(u, w)) (T : Finset (Fin n)) (hu : u ∉ T) (hw : w ∉ T) :
    ins (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) T = ins I ends T := by
  unfold ins; ext i
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hi⟩, h⟩
    have hwi : w ∉ ends i := fun hwi => hu (h u (Sym2.mem_map.2 ⟨w, hwi, by simp [contr]⟩))
    rw [map_contr_id hwi] at h; exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    have hwi : w ∉ ends i := fun hwi => hw (h w hwi)
    refine ⟨⟨fun hie => hu (h u (by rw [hie, hew]; exact Sym2.mem_mk_left _ _)), hi⟩, ?_⟩
    rw [map_contr_id hwi]; exact h

def ins_far_ends {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (u w : Fin n)
    (T : Finset (Fin n)) (hw : w ∉ T) :
    ∀ i ∈ ins I ends T, ends i = Sym2.map (contr u w) (ends i) := by
  intro i hi
  rw [map_contr_id (fun hwi => hw ((mem_filter.1 hi).2 w hwi))]

def ins_near {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (e : ι) (u w : Fin n) (huw : u ≠ w)
    (T : Finset (Fin n)) (hu : u ∈ T) (hw : w ∈ T) :
    (ins I ends T).erase e = ins (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) (T.erase w) := by
  unfold ins; ext i
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hie, hi, h⟩
    refine ⟨⟨hie, hi⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx
    unfold contr; split_ifs with h'
    · exact ⟨huw, hu⟩
    · exact ⟨h', h y hy⟩
  · rintro ⟨⟨hie, hi⟩, h⟩
    refine ⟨hie, hi, fun x hx => ?_⟩
    by_cases hxw : x = w
    · rw [hxw]; exact hw
    · have := h (contr u w x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
      simp only [contr, hxw, if_false] at this; exact this.2

def ins_cross {ι : Type*} {n : ℕ} (I : Finset ι) (ends : ι → Sym2 (Fin n)) (e : ι) (u w : Fin n)
    (hew : ends e = s(u, w)) (T : Finset (Fin n)) (h : u ∉ T ∨ w ∉ T) :
    ins (I.erase e) ends T = ins I ends T := by
  unfold ins; ext i
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hi⟩, h⟩; exact ⟨hi, h⟩
  · rintro ⟨hi, h'⟩
    refine ⟨⟨fun hie => ?_, hi⟩, h'⟩
    subst hie
    rcases h with h | h
    · exact h (h' u (by rw [hew]; exact Sym2.mem_mk_left _ _))
    · exact h (h' w (by rw [hew]; exact Sym2.mem_mk_right _ _))

def X_edge {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends)
    (e : ι) (he : e ∈ I) (u w : Fin n) (huw : u ≠ w) (hew : ends e = s(u, w)) :
    Xc V I ends = Xc V (I.erase e) ends +
      Xc (V.erase w) (I.erase e) (fun i => Sym2.map (contr u w) (ends i)) := by
  have huV : u ∈ V := hV e he u (by rw [hew]; exact Sym2.mem_mk_left u w)
  have hwV : w ∈ V := hV e he w (by rw [hew]; exact Sym2.mem_mk_right u w)
  set ends' := fun i => Sym2.map (contr u w) (ends i) with hends'
  let f : Finset (Fin n) → ℕ := fun S => (Bases S (ins I ends S) ends).card
  let f' : Finset (Fin n) → ℕ := fun S =>
    (Bases S (ins (I.erase e) ends' S) ends').card
  let c : Finset (Fin n) → ℕ := fun S =>
    if u ∈ S ∧ w ∈ S then f' (S.erase w) * f (V \ S)
    else if u ∉ S ∧ w ∉ S then f S * f' ((V \ S).erase w) else 0
  have hvalid : ∀ T, Valid T (ins I ends T) ends := fun T i hi => (mem_filter.1 hi).2
  -- edge DC on one part
  have bedge : ∀ T, u ∈ T → w ∈ T → f T = (Bases T (ins (I.erase e) ends T) ends).card +
      f' (T.erase w) := by
    intro T hu hw
    have heT : e ∈ ins I ends T := mem_filter.2 ⟨he, fun x hx => by
      rw [hew, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
    simp only [f, f']
    have h1 : (ins I ends T).erase e = ins (I.erase e) ends T := by
      unfold ins; rw [Finset.filter_erase]
    rw [B_edge T _ ends (hvalid T) e heT u w huw hew]
    congr 1
    · rw [h1]
    · rw [ins_near I ends e u w huw T hu hw]
  have term : ∀ S ∈ V.powerset, f S * f (V \ S) =
      (Bases S (ins (I.erase e) ends S) ends).card *
        (Bases (V \ S) (ins (I.erase e) ends (V \ S)) ends).card + c S := by
    intro S hS
    have hSV := mem_powerset.1 hS
    by_cases h1 : u ∈ S ∧ w ∈ S
    · have hc : c S = f' (S.erase w) * f (V \ S) := by simp only [c, if_pos h1]
      rw [hc, bedge S h1.1 h1.2, add_mul]
      congr 2
      simp only [f]; rw [ins_cross I ends e u w hew (V \ S) (Or.inl (fun h => (mem_sdiff.1 h).2 h1.1))]
    · by_cases h2 : u ∉ S ∧ w ∉ S
      · have hc : c S = f S * f' ((V \ S).erase w) := by simp only [c, if_neg h1, if_pos h2]
        rw [hc, bedge (V \ S) (mem_sdiff.2 ⟨huV, h2.1⟩) (mem_sdiff.2 ⟨hwV, h2.2⟩), mul_add]
        congr 2
        simp only [f]; rw [ins_cross I ends e u w hew S (Or.inl h2.1)]
      · have hc : c S = 0 := by simp only [c, if_neg h1, if_neg h2]
        rw [hc, add_zero]
        simp only [f]
        have hS1 : u ∉ S ∨ w ∉ S := by tauto
        have hS2 : u ∉ V \ S ∨ w ∉ V \ S := by
          simp only [mem_sdiff, not_and, not_not]; tauto
        rw [ins_cross I ends e u w hew S hS1, ins_cross I ends e u w hew (V \ S) hS2]
  unfold Xc
  rw [Finset.sum_congr rfl term, Finset.sum_add_distrib]
  congr 1
  have hff : ∀ T, u ∉ T → w ∉ T → f' T = f T := by
    intro T hu hw
    simp only [f, f']
    rw [ins_far I ends e u w hew T hu hw, Bases_congr _ _ ends' ends
      (fun i hi => (ins_far_ends I ends u w T hw i hi).symm)]
  have hc : ∀ S ∈ V.powerset, c S = (if u ∈ S ∧ w ∈ S then f' (S.erase w) * f (V \ S) else 0) +
      (if u ∉ S ∧ w ∉ S then f S * f' ((V \ S).erase w) else 0) := by
    intro S _
    simp only [c]
    by_cases h1 : u ∈ S ∧ w ∈ S
    · have h2 : ¬ (u ∉ S ∧ w ∉ S) := fun h => h.1 h1.1
      rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
    · rw [if_neg h1, if_neg h1, zero_add]
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not ((V.erase w).powerset) (fun S => u ∈ S)]
  congr 1
  · refine Finset.sum_nbij' (fun S => S.erase w) (fun S => insert w S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1, mem_erase.2 ⟨huw, hS.2.1⟩⟩
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS ⊢
      refine ⟨Finset.insert_subset hwV (hS.1.trans (erase_subset _ _)), mem_insert_of_mem hS.2,
        mem_insert_self _ _⟩
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS
      exact insert_erase hS.2.2
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS
      exact erase_insert (fun h => (mem_erase.1 (hS.1 h)).1 rfl)
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      have e1 : V.erase w \ S.erase w = V \ S := by
        ext x; simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, fun h => h2 ⟨fun h' => (h' ▸ ‹x ≠ w›) rfl, h⟩⟩
        · rintro ⟨h1, h2⟩
          have : x ≠ w := fun h => h2 (h ▸ hS.2.2)
          exact ⟨⟨this, h1⟩, fun h => h2 h.2⟩
      rw [e1, ← hff (V \ S) (fun h => (mem_sdiff.1 h).2 hS.2.1) (fun h => (mem_sdiff.1 h).2 hS.2.2)]
  · apply Finset.sum_congr
    · ext S
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun x hx => mem_erase.2 ⟨fun h => h3 (h ▸ hx), h1 hx⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans (erase_subset _ _), h2, fun h => (mem_erase.1 (h1 h)).1 rfl⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      have e1 : (V \ S).erase w = V.erase w \ S := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [e1, ← hff S hS.2 (fun h => (mem_erase.1 (hS.1 h)).1 rfl)]


def XY {ι : Type*} {n : ℕ} (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)) (hV : Valid V I ends) :
    Xc V I ends = Yc V I ends := by
  suffices H : ∀ k, ∀ (V : Finset (Fin n)) (I : Finset ι) (ends : ι → Sym2 (Fin n)),
      I.card = k → Valid V I ends → Xc V I ends = Yc V I ends from H _ V I ends rfl hV
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V I ends hk hV
  by_cases hd : ∀ i ∈ I, (ends i).IsDiag
  · rw [X_loops V I ends hV hd, Y_loops V I ends hV hd]
  · simp only [not_forall, exists_prop] at hd
    obtain ⟨i, hi, hnd⟩ := hd
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends i)
    have hei : ends i = s(a, b) := hab.symm
    have hab' : a ≠ b := fun h => hnd (by rw [hei, h]; rfl)
    have hlt : (I.erase i).card < k := hk ▸ Finset.card_erase_lt_of_mem hi
    have hu : a ∈ V := hV i hi a (by rw [hei]; exact Sym2.mem_mk_left a b)
    rw [X_edge V I ends hV i hi a b hab' hei, Y_edge V I ends hV i hi a b hab' hei,
      ih _ hlt V (I.erase i) ends rfl (valid_erase hV i),
      ih _ hlt _ _ _ rfl (valid_contr hV i a b hab' hu)]


/-- the statement's count of choosable loop-graphs -/
noncomputable def choosable (n : ℕ) : ℕ :=
  Set.ncard {E : Finset (Sym2 (Fin n)) | E.card = n ∧
    ∃ c : Sym2 (Fin n) → Fin n, (∀ e ∈ E, c e ∈ e) ∧ Set.InjOn c (E : Set (Sym2 (Fin n)))}

def choosable_eq (k : ℕ) : choosable k = (Finset.filter
    (fun E : Finset (Sym2 (Fin k)) => E.card = k ∧ ∃ c : Sym2 (Fin k) → Fin k, (∀ e ∈ E, c e ∈ e) ∧
      Set.InjOn c (E : Set (Sym2 (Fin k)))) Finset.univ).card := by
  unfold choosable
  rw [← Set.ncard_coe_finset]
  congr 1; ext E; simp

def bases_rename {n : ℕ} (S : Finset (Fin n)) :
    (Bases S (ins (Finset.univ : Finset (Sym2 (Fin n))) id S) id).card = choosable S.card := by
  rw [choosable_eq]
  set k := S.card
  let eo := S.orderIsoOfFin rfl
  let emb : Fin k → Fin n := fun j => (eo j).val
  have emb_inj : Function.Injective emb := fun a b h => eo.injective (Subtype.ext h)
  have emb_mem : ∀ j, emb j ∈ S := fun j => (eo j).2
  have emb_surj : ∀ x ∈ S, ∃ j, emb j = x := fun x hx =>
    ⟨eo.symm ⟨x, hx⟩, by simp [emb]⟩
  have pre : ∀ z : Sym2 (Fin n), (∀ v ∈ z, v ∈ S) → ∃ y, Sym2.map emb y = z := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨ja, hja⟩ := emb_surj a (hz a (Sym2.mem_mk_left _ _))
      obtain ⟨jb, hjb⟩ := emb_surj b (hz b (Sym2.mem_mk_right _ _))
      exact ⟨s(ja, jb), by rw [Sym2.map_mk, hja, hjb]⟩
  let se : Sym2 (Fin k) ↪ Sym2 (Fin n) := ⟨Sym2.map emb, Sym2.map.injective emb_inj⟩
  symm
  refine Finset.card_bij (fun E _ => E.map se) ?_ ?_ ?_
  · intro E hE
    simp only [mem_filter, Finset.mem_univ, true_and] at hE
    obtain ⟨hcard, c, hc, hinj⟩ := hE
    simp only [Bases, mem_filter, mem_powerset]
    refine ⟨fun z hz => ?_, by rw [Finset.card_map, hcard], ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
      simp only [ins, mem_filter, Finset.mem_univ, true_and, id]
      intro v hv
      obtain ⟨j, -, rfl⟩ := Sym2.mem_map.1 hv
      exact emb_mem j
    · refine ⟨fun z => if h : ∃ y, Sym2.map emb y = z then emb (c (Classical.choose h))
        else (Quot.out z).1, ?_, ?_⟩
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
        have h : ∃ y', Sym2.map emb y' = se y := ⟨y, rfl⟩
        simp only [dif_pos h, id]
        have hy' : Classical.choose h = y := Sym2.map.injective emb_inj (Classical.choose_spec h)
        rw [hy']
        exact Sym2.mem_map.2 ⟨c y, hc y hy, rfl⟩
      · intro z1 hz1 z2 hz2 heq
        obtain ⟨y1, hy1, rfl⟩ := Finset.mem_map.1 (mem_coe.1 hz1)
        obtain ⟨y2, hy2, rfl⟩ := Finset.mem_map.1 (mem_coe.1 hz2)
        have h1 : ∃ y', Sym2.map emb y' = se y1 := ⟨y1, rfl⟩
        have h2 : ∃ y', Sym2.map emb y' = se y2 := ⟨y2, rfl⟩
        simp only [dif_pos h1, dif_pos h2] at heq
        have e1 : Classical.choose h1 = y1 := Sym2.map.injective emb_inj (Classical.choose_spec h1)
        have e2 : Classical.choose h2 = y2 := Sym2.map.injective emb_inj (Classical.choose_spec h2)
        rw [e1, e2] at heq
        rw [hinj hy1 hy2 (emb_inj heq)]
  · intro E1 _ E2 _ h
    exact Finset.map_injective se h
  · intro H hH
    simp only [Bases, mem_filter, mem_powerset] at hH
    obtain ⟨hHsub, hcard, c, hc, hinj⟩ := hH
    have hin : ∀ z ∈ H, ∀ v ∈ z, v ∈ S := by
      intro z hz v hv
      have := hHsub hz; simp only [ins, mem_filter, id] at this; exact this.2 v hv
    refine ⟨Finset.filter (fun y : Sym2 (Fin k) => se y ∈ H) Finset.univ, ?_, ?_⟩
    · simp only [mem_filter, Finset.mem_univ, true_and]
      have hmap : (Finset.filter (fun y : Sym2 (Fin k) => se y ∈ H) Finset.univ).map se = H := by
        ext z; simp only [Finset.mem_map, mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hz; obtain ⟨y, hy⟩ := pre z (hin z hz); exact ⟨y, by show Sym2.map emb y ∈ H; rw [hy]; exact hz, hy⟩
      refine ⟨by rw [← Finset.card_map se, hmap, hcard], ?_⟩
      have cmem : ∀ y, se y ∈ H → ∃ j ∈ y, emb j = c (se y) := by
        intro y hy
        obtain ⟨j, hj, hje⟩ := Sym2.mem_map.1 (hc _ hy)
        exact ⟨j, hj, hje⟩
      refine ⟨fun y => if h : ∃ j ∈ y, emb j = c (se y) then Classical.choose h
        else (Quot.out y).1, ?_, ?_⟩
      · intro y hy
        have h := cmem y (by simpa using hy)
        simp only [dif_pos h]
        exact (Classical.choose_spec h).1
      · intro y1 hy1 y2 hy2 heq
        have hy1' : se y1 ∈ H := by simpa using hy1
        have hy2' : se y2 ∈ H := by simpa using hy2
        have h1 := cmem y1 hy1'
        have h2 := cmem y2 hy2'
        simp only [dif_pos h1, dif_pos h2] at heq
        have := (Classical.choose_spec h1).2
        rw [heq, (Classical.choose_spec h2).2] at this
        exact se.injective (hinj hy2' hy1' this).symm
    · ext z; simp only [Finset.mem_map, mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hz; obtain ⟨y, hy⟩ := pre z (hin z hz); exact ⟨y, by show Sym2.map emb y ∈ H; rw [hy]; exact hz, hy⟩

def X_Kn {n : ℕ} : Xc (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Sym2 (Fin n))) id =
    ∑ k ∈ range (n + 1), n.choose k * choosable k * choosable (n - k) := by
  unfold Xc
  have h : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (Bases S (ins Finset.univ id S) id).card *
        (Bases (Finset.univ \ S) (ins Finset.univ id (Finset.univ \ S)) id).card =
      (fun m => choosable m * choosable (n - m)) S.card := by
    intro S _
    rw [bases_rename, bases_rename, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl h,
    Finset.sum_powerset_apply_card (f := fun m => choosable m * choosable (n - m)), Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [smul_eq_mul, mul_assoc]


end XYsec

section FCsec
def M : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ + 1 => 0
  | m + 2, j + 1 => M (m + 1) (j + 1) + (m + 1) * M m j

def M_succ_succ (m j : ℕ) : M (m + 2) (j + 1) = M (m + 1) (j + 1) + (m + 1) * M m j := rfl

def M_zero {m j : ℕ} (h : m < 2 * j) : M m j = 0 := by
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    match m with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      rw [M_succ_succ, ih (m + 1) (by omega) (by omega), ih m (by omega) (by omega)]; ring

def M_prod {m j : ℕ} (h : 2 * j ≤ m) :
    (M m j : ℚ) * (2 ^ j * j.factorial * (m - 2 * j).factorial) = m.factorial := by
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    rcases j with _ | j
    · simp [M]
    match m, h with
    | m + 2, h =>
      rw [M_succ_succ]
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * j + k := ⟨m - 2 * j, by omega⟩
      have hB := ih m (by omega) (j := j) (by omega)
      rcases k with _ | k
      · obtain rfl : m = 2 * j := by omega
        rw [M_zero (m := 2 * j + 1) (j := j + 1) (by omega)]
        rw [show 2 * j + 2 - 2 * (j + 1) = 0 by omega]
        rw [show 2 * j - 2 * j = 0 by omega] at hB
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ (2 * j + 1),
          Nat.factorial_succ (2 * j), Nat.factorial_succ j]
        simp only [Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
          Nat.cast_zero] at hB ⊢
        linear_combination (2 * (j:ℚ) + 1) * (2 * j + 2) * hB
      · have hA := ih (m + 1) (by omega) (j := j + 1) (by omega)
        rw [show m + 2 - 2 * (j + 1) = k + 1 by omega]
        rw [show m + 1 - 2 * (j + 1) = k by omega] at hA
        rw [show m - 2 * j = k + 1 by omega] at hB
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hA hB ⊢
        have hm : (m : ℚ) = 2 * j + k + 1 := by exact_mod_cast (by omega : m = 2 * j + k + 1)
        rw [hm] at hA ⊢
        linear_combination ((k : ℚ) + 1) * hA + (2 * (j : ℚ) + k + 2) * 2 * (j + 1) * hB

def M_closed {m j : ℕ} (h : 2 * j ≤ m) :
    (M m j : ℚ) = (m.factorial : ℚ) / (2 ^ j * j.factorial * (m - 2 * j).factorial) := by
  rw [← M_prod h]
  have : (2 ^ j * j.factorial * (m - 2 * j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

def Zf (m : ℕ) (N : ℤ) : ℤ := ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (M m j : ℤ) * N ^ (m - 2 * j)

def zt (m : ℕ) (N : ℤ) (j : ℕ) : ℤ := (-1) ^ j * (M m j : ℤ) * N ^ (m - 2 * j)

def Zf_eq (m : ℕ) (N : ℤ) : Zf m N = ∑ j ∈ range (m + 1), zt m N j := rfl

def zt_big {m j : ℕ} (N : ℤ) (h : m < 2 * j) : zt m N j = 0 := by
  simp [zt, M_zero h]

def Zf_rec (m : ℕ) (N : ℤ) :
    Zf (m + 2) N = N * Zf (m + 1) N - (m + 1) * Zf m N := by
  have t0 : ∀ j, zt (m + 2) N (j + 1) = N * zt (m + 1) N (j + 1) - (m + 1) * zt m N j := by
    intro j
    simp only [zt]
    rw [M_succ_succ]; push_cast
    by_cases hj : 2 * (j + 1) ≤ m + 1
    · rw [show m + 2 - 2 * (j + 1) = m + 1 - 2 * (j + 1) + 1 by omega,
        show m - 2 * j = m + 1 - 2 * (j + 1) + 1 by omega]
      ring
    · rw [M_zero (m := m + 1) (j := j + 1) (by omega),
        show m + 2 - 2 * (j + 1) = m - 2 * j by omega]
      ring
  have L : Zf (m + 2) N = zt (m + 2) N 0 + ∑ j ∈ range (m + 2), zt (m + 2) N (j + 1) := by
    rw [Zf_eq, sum_range_succ', add_comm]
  have R1 : Zf (m + 1) N = zt (m + 1) N 0 + ∑ j ∈ range (m + 2), zt (m + 1) N (j + 1) := by
    rw [Zf_eq, sum_range_succ', add_comm]; congr 1
    rw [sum_range_succ _ (m + 1), zt_big (m := m + 1) (j := m + 1 + 1) N (by omega), add_zero]
  have R2 : Zf m N = ∑ j ∈ range (m + 2), zt m N j := by
    rw [Zf_eq, sum_range_succ _ (m + 1), zt_big (m := m) (j := m + 1) N (by omega), add_zero]
  rw [L, R1, R2, sum_congr rfl (fun j _ => t0 j), sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp [zt, M]
  ring


section funcount

noncomputable def fdom {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  Fintype.piFinset fun v => if v ∈ D then univ else {v}

def fok {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬(f u = v ∧ f v = u)

noncomputable def fwt {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) : ℤ :=
  2 ^ (D.filter fun v => f v = v).card

noncomputable def FF {n : ℕ} (D : Finset (Fin n)) : ℤ := ∑ f ∈ (fdom D).filter (fok D), fwt D f

def mem_fdom {n : ℕ} {D : Finset (Fin n)} {f : Fin n → Fin n} : f ∈ fdom D ↔ ∀ v ∉ D, f v = v := by
  simp only [fdom, Fintype.mem_piFinset]
  constructor
  · intro h v hv; have := h v; simpa [hv] using this
  · intro h v; by_cases hv : v ∈ D <;> simp [hv, h]

/-- removing an element `x` whose value is forced to `d ∉ D` -/
def FF_forced {n : ℕ} (D : Finset (Fin n)) (x d : Fin n) (hx : x ∈ D) (hd : d ∉ D) :
    ∑ g ∈ (fdom D).filter (fun g => fok D g ∧ g x = d), fwt D g = FF (D.erase x) := by
  have hxd : x ≠ d := fun h => hd (h ▸ hx)
  unfold FF
  apply Finset.sum_nbij' (fun g => Function.update g x x) (fun h => Function.update h x d)
  · intro g hg
    simp only [mem_filter, mem_fdom] at hg ⊢
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · by_cases hvx : v = x
      · subst hvx; simp
      · rw [Function.update_of_ne hvx]; exact hg.1 v (fun h => hv (mem_erase.2 ⟨hvx, h⟩))
    · have hux : u ≠ x := (mem_erase.1 hu).1
      have hvx : v ≠ x := (mem_erase.1 hv).1
      rw [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hg.2.1 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) huv
  · intro h hh
    simp only [mem_filter, mem_fdom] at hh ⊢
    refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_, by simp⟩
    · have hvx : v ≠ x := fun e => hv (e ▸ hx)
      rw [Function.update_of_ne hvx]; exact hh.1 v (fun h => hv (mem_of_mem_erase h))
    · rintro ⟨h1, h2⟩
      by_cases hux : u = x
      · subst hux; simp at h1; exact hd (h1 ▸ hv)
      by_cases hvx : v = x
      · subst hvx; simp at h2; exact hd (h2 ▸ hu)
      rw [Function.update_of_ne hux, Function.update_of_ne hvx] at *
      exact hh.2 u (mem_erase.2 ⟨hux, hu⟩) v (mem_erase.2 ⟨hvx, hv⟩) huv ⟨h1, h2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg
    ext v; by_cases hvx : v = x
    · subst hvx; simp [hg.2.2]
    · simp [Function.update_of_ne hvx]
  · intro h hh
    simp only [Finset.mem_filter, mem_fdom] at hh
    ext v; by_cases hvx : v = x
    · subst hvx; simp [hh.1 v (by simp)]
    · simp [Function.update_of_ne hvx]
  · intro g hg
    simp only [Finset.mem_filter] at hg
    unfold fwt; congr 1
    congr 1
    ext v
    simp only [mem_filter, mem_erase]
    by_cases hvx : v = x
    · subst hvx; simp [hg.2.2, hxd.symm]
    · simp [Function.update_of_ne hvx, hvx]

def fok_update {n : ℕ} (D : Finset (Fin n)) (d : Fin n) (hdD : d ∈ D) (g : Fin n → Fin n)
    (hg : g ∈ fdom (D.erase d)) (y : Fin n) :
    fok D (Function.update g d y) ↔ fok (D.erase d) g ∧ ¬(y ∈ D.erase d ∧ g y = d) := by
  rw [mem_fdom] at hg
  have hgd : g d = d := hg d (by simp)
  constructor
  · intro h
    refine ⟨fun u hu v hv huv => ?_, fun ⟨hy, hgy⟩ => ?_⟩
    · have hud : u ≠ d := (mem_erase.1 hu).1
      have hvd : v ≠ d := (mem_erase.1 hv).1
      have := h u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) huv
      rwa [Function.update_of_ne hud, Function.update_of_ne hvd] at this
    · have hyd : y ≠ d := (mem_erase.1 hy).1
      apply h d hdD y (mem_of_mem_erase hy) (Ne.symm hyd)
      simp [Function.update_of_ne hyd, hgy]
  · rintro ⟨h1, h2⟩ u hu v hv huv ⟨e1, e2⟩
    by_cases hud : u = d
    · subst hud
      have hvd : v ≠ u := Ne.symm huv
      simp [Function.update_of_ne hvd] at e1 e2
      exact h2 ⟨mem_erase.2 ⟨e1 ▸ hvd, e1 ▸ hv⟩, e1 ▸ e2⟩
    by_cases hvd : v = d
    · subst hvd
      simp [Function.update_of_ne hud] at e1 e2
      exact h2 ⟨mem_erase.2 ⟨e2 ▸ hud, e2 ▸ hu⟩, e2 ▸ e1⟩
    simp only [Function.update_of_ne hud, Function.update_of_ne hvd] at e1 e2
    exact h1 u (mem_erase.2 ⟨hud, hu⟩) v (mem_erase.2 ⟨hvd, hv⟩) huv ⟨e1, e2⟩

def fwt_update {n : ℕ} (D : Finset (Fin n)) (d : Fin n) (hdD : d ∈ D) (g : Fin n → Fin n) (y : Fin n) :
    fwt D (Function.update g d y) = fwt (D.erase d) g * (if y = d then 2 else 1) := by
  unfold fwt
  conv_lhs => rw [← insert_erase hdD]
  rw [filter_insert]
  have hf : (D.erase d).filter (fun v => Function.update g d y v = v) =
      (D.erase d).filter (fun v => g v = v) := by
    apply filter_congr; intro v hv
    rw [Function.update_of_ne (mem_erase.1 hv).1]
  simp only [Function.update_self]
  split_ifs with hy
  · rw [hf, card_insert_of_notMem (by simp), pow_succ]
  · rw [hf, mul_one]

def FF_step {n : ℕ} (D : Finset (Fin n)) (d : Fin n) (hdD : d ∈ D) :
    FF D = ∑ g ∈ (fdom (D.erase d)).filter (fok (D.erase d)),
      fwt (D.erase d) g * ((n : ℤ) + 1 - ((D.erase d).filter fun x => g x = d).card) := by
  have hbij : FF D = ∑ p ∈ fdom (D.erase d) ×ˢ (univ : Finset (Fin n)),
      (if fok D (Function.update p.1 d p.2) then fwt D (Function.update p.1 d p.2) else 0) := by
    unfold FF
    rw [sum_filter]
    symm
    apply Finset.sum_nbij' (fun p => Function.update p.1 d p.2) (fun f => (Function.update f d d, f d))
    · intro p hp
      simp only [mem_coe, mem_product, mem_fdom] at hp ⊢
      intro v hv
      have hvd : v ≠ d := fun e => hv (e ▸ hdD)
      rw [Function.update_of_ne hvd]; exact hp.1 v (fun h => hv (mem_of_mem_erase h))
    · intro f hf
      simp only [mem_coe, mem_product, mem_fdom, mem_univ, and_true] at hf ⊢
      intro v hv
      by_cases hvd : v = d
      · subst hvd; simp
      · rw [Function.update_of_ne hvd]; exact hf v (fun h => hv (mem_erase.2 ⟨hvd, h⟩))
    · intro p hp
      simp only [mem_coe, mem_product, mem_fdom] at hp
      have : p.1 d = d := hp.1 d (by simp)
      ext1
      · simp only [Function.update_idem]
        ext v; by_cases hvd : v = d
        · subst hvd; simp [this]
        · simp [Function.update_of_ne hvd]
      · simp
    · intro f _
      simp
    · intro p _; rfl
  rw [hbij, sum_product, sum_filter]
  apply sum_congr rfl
  intro g hg
  simp only [fok_update D d hdD g hg, fwt_update D d hdD]
  by_cases h1 : fok (D.erase d) g
  · simp only [h1, true_and, if_true]
    have hw : ∀ y : Fin n, (if ¬(y ∈ (D.erase d) ∧ g y = d) then fwt (D.erase d) g * (if y = d then 2 else 1) else 0)
        = fwt (D.erase d) g * (if y = d then 2 else 1) - fwt (D.erase d) g * (if y ∈ (D.erase d) ∧ g y = d then 1 else 0) := by
      intro y
      by_cases hP : y ∈ (D.erase d) ∧ g y = d
      · have hyd : y ≠ d := (mem_erase.1 hP.1).1
        rw [if_neg (not_not.2 hP), if_pos hP, if_neg hyd]; ring
      · rw [if_pos hP, if_neg hP]; ring
    rw [sum_congr rfl (fun y _ => hw y), sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sub]
    congr 1
    have e1 : ∑ y : Fin n, (if y = d then (2 : ℤ) else 1) = n + 1 := by
      have : ∀ y : Fin n, (if y = d then (2 : ℤ) else 1) = 1 + (if y = d then 1 else 0) := by
        intro y; split_ifs <;> ring
      rw [sum_congr rfl (fun y _ => this y), sum_add_distrib]
      simp
    have e2 : ∑ y : Fin n, (if y ∈ (D.erase d) ∧ g y = d then (1 : ℤ) else 0) =
        (((D.erase d).filter fun x => g x = d).card : ℤ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext y; simp
    rw [e1, e2]
  · simp [h1]

def FF_rec {n : ℕ} (D : Finset (Fin n)) (d : Fin n) (hdD : d ∈ D) :
    FF D = ((n : ℤ) + 1) * FF (D.erase d) - ∑ x ∈ D.erase d, FF ((D.erase d).erase x) := by
  rw [FF_step D d hdD]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · rw [FF, mul_sum]; apply sum_congr rfl; intro g _; ring
  · have hd' : d ∉ D.erase d := by simp
    rw [sum_congr rfl (fun x hx => (FF_forced (D.erase d) x d hx hd').symm)]
    rw [sum_comm' (t' := (fdom (D.erase d)).filter (fok (D.erase d)))
      (s' := fun g => (D.erase d).filter fun x => g x = d)]
    · apply sum_congr rfl; intro g _
      rw [sum_const, nsmul_eq_mul]; ring
    · intro x g
      simp only [mem_filter]
      tauto

def FF_empty {n : ℕ} : FF (∅ : Finset (Fin n)) = 1 := by
  have : (fdom (∅ : Finset (Fin n))).filter (fok ∅) = {id} := by
    ext f
    simp only [mem_filter, mem_fdom, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
    constructor
    · rintro ⟨h, _⟩; funext v; exact h v
    · rintro rfl; exact ⟨fun _ => rfl, by simp [fok]⟩
  rw [FF, this, sum_singleton]; simp [fwt]

def FF_card {n : ℕ} : ∀ D : Finset (Fin n), FF D = Zf D.card ((n : ℤ) + 1) := by
  intro D
  induction h : D.card using Nat.strong_induction_on generalizing D with
  | _ m ih =>
  rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · subst h; rw [FF_empty]; simp [Zf, M]
  rw [FF_rec D d hd]
  have hc : (D.erase d).card = m - 1 := by rw [card_erase_of_mem hd, h]
  have hm : 1 ≤ m := by rw [← h]; exact card_pos.2 ⟨d, hd⟩
  rw [ih (m - 1) (by omega) _ hc]
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have : D.erase d = ∅ := by rw [← card_eq_zero, hc]
    rw [this]; simp [Zf, M, sum_range_succ]
  · rw [sum_congr rfl (fun x hx => ih (m - 2) (by omega) _ (by rw [card_erase_of_mem hx, hc]; omega))]
    rw [sum_const, hc, nsmul_eq_mul]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, Zf_rec]
    push_cast; ring

end funcount

def funcount (n : ℕ) : (∑ f : Fin n → Fin n with (∀ u v, u ≠ v → ¬(f u = v ∧ f v = u)),
    (2 : ℤ) ^ (Finset.univ.filter fun v => f v = v).card) = Zf n (n + 1) := by
  have := FF_card (n := n) univ
  rw [card_univ, Fintype.card_fin] at this
  rw [← this, FF]
  have hdom : fdom (univ : Finset (Fin n)) = univ := by
    ext f; simp [mem_fdom]
  rw [hdom]
  apply sum_congr
  · ext f; simp [fok]
  · intro f _; rfl

section bridge


def mem_Ch_univ {n : ℕ} {φ : Fin n → Option (Sym2 (Fin n))} :
    φ ∈ Ch (univ : Finset (Fin n)) (univ : Finset (Sym2 (Fin n))) id ↔
      (∀ v, ∃ e : Sym2 (Fin n), v ∈ e ∧ φ v = some e) ∧ (∀ v w, φ v = φ w → v = w) := by
  unfold Ch
  simp only [mem_filter, Fintype.mem_piFinset, mem_univ, if_true, true_implies, mem_image,
    filter_true_of_mem, id]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, h2⟩
    obtain ⟨e, he, h⟩ := h1 v
    exact ⟨e, by simpa using he, h.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, h2⟩
    obtain ⟨e, he, h⟩ := h1 v
    exact ⟨e, by simpa using he, h.symm⟩

noncomputable def chToF {n : ℕ} (φ : Fin n → Option (Sym2 (Fin n))) (v : Fin n) : Fin n :=
  (φ v).elim v (fun e => if h : v ∈ e then Sym2.Mem.other h else v)

def Yc_Kn (n : ℕ) :
    (Yc (univ : Finset (Fin n)) (univ : Finset (Sym2 (Fin n))) id : ℤ) = Zf n (n + 1) := by
  rw [← funcount n, Yc]
  push_cast
  symm
  apply Finset.sum_nbij' (fun f v => some s(v, f v)) chToF
  · intro f hf
    simp only [mem_filter, mem_coe, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf
    rw [mem_Ch_univ]
    refine ⟨fun v => ⟨s(v, f v), Sym2.mem_mk_left _ _, rfl⟩, fun v w hvw => ?_⟩
    simp only [Option.some.injEq, Sym2.eq_iff] at hvw
    by_contra hne
    rcases hvw with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hne h1
    · exact hf v w hne ⟨h2, h1.symm⟩
  · intro φ hφ
    rw [mem_Ch_univ] at hφ
    simp only [mem_filter, mem_coe, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    intro u v huv ⟨e1, e2⟩
    obtain ⟨eu, hu, hφu⟩ := hφ.1 u
    obtain ⟨ev, hv, hφv⟩ := hφ.1 v
    have su : s(u, chToF φ u) = eu := by
      simp only [chToF, hφu, Option.elim, dif_pos hu]; exact Sym2.other_spec hu
    have sv : s(v, chToF φ v) = ev := by
      simp only [chToF, hφv, Option.elim, dif_pos hv]; exact Sym2.other_spec hv
    rw [e1] at su; rw [e2] at sv
    apply huv; apply hφ.2
    rw [hφu, hφv, ← su, ← sv, Sym2.eq_swap]
  · intro f _
    funext v
    simp only [chToF, Option.elim, dif_pos (Sym2.mem_mk_left v (f v))]
    have := Sym2.other_spec (Sym2.mem_mk_left v (f v))
    exact Sym2.congr_right.1 this
  · intro φ hφ
    rw [mem_Ch_univ] at hφ
    funext v
    obtain ⟨e, he, hφv⟩ := hφ.1 v
    simp only [chToF, hφv, Option.elim, dif_pos he]
    rw [Sym2.other_spec he]
  · intro f _
    simp only [dg, Option.elim, id, Sym2.mk_isDiag_iff]
    push_cast
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2
    ext v; simp [eq_comm]

end bridge
end FCsec

end W151

end C1sec

section TAIL
open OMA.S_oeis_a333331

def a_eq_P1 (n : ℕ) :
    a n = (W151.P1 (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Sym2 (Fin n))) id).card := by
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_coe]
  have h := W151.hull_iff (n := n) x
  refine (h.trans ?_)
  rw [W151.mem_P1]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => absurd (Finset.mem_univ v) hv, fun v _ => h1 v, fun S _ => ?_⟩
    rw [W151.rk_univ]; exact h2 S
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun v => h1 v (Finset.mem_univ v), fun S => ?_⟩
    have := h2 S (Finset.subset_univ S)
    rwa [W151.rk_univ] at this

def choosable_eq_Bases (n : ℕ) :
    choosable n = (W151.Bases (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Sym2 (Fin n))) id).card := by
  unfold choosable
  rw [← Set.ncard_coe_finset]
  congr 1
  ext E
  simp [W151.Bases]

def conj1_all (n : ℕ) : a n = choosable n := by
  rw [a_eq_P1, choosable_eq_Bases]
  exact W151.main_dc _ _ _ (fun i _ v _ => Finset.mem_univ v)

def choosable_zero : choosable 0 = 1 := by
  rw [choosable_eq_Bases]
  have h : (Finset.univ : Finset (Sym2 (Fin 0))) = ∅ := Finset.univ_eq_empty
  rw [h, W151.Bases_empty]
  simp

def sq_conv (n : ℕ) : ((∑ k ∈ Finset.range (n + 1), n.choose k * choosable k *
    choosable (n - k) : ℕ) : ℤ) = W151.Zf n (n + 1) := by
  have e : ∀ k, choosable k = W151.choosable k := fun k => rfl
  simp only [e]
  rw [← W151.X_Kn, W151.XY _ _ _ (fun i _ v _ => Finset.mem_univ v)]
  exact W151.Yc_Kn n

def Zf_zeta (n : ℕ) : ((W151.Zf n (n + 1) : ℤ) : ℚ) = (n.factorial : ℚ) * W151PS.zeta n := by
  rw [W151.Zf, W151PS.zeta, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rw [W151.M_closed hj]
    have h1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h2 : ((n - 2 * j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [div_pow]
    field_simp
  · rw [W151.M_zero (by omega)]; simp

open PowerSeries in
def final :
    (∀ n : ℕ, 1 ≤ n → a n = choosable n) ∧
      ∀ T E : PowerSeries ℚ, constantCoeff T = 0 → T = X * PowerSeries.subst T (exp ℚ) →
        constantCoeff E = 1 →
        E ^ 2 * (1 - T) = PowerSeries.subst (T - PowerSeries.C (1 / 2 : ℚ) * T ^ 2) (exp ℚ) →
        ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (Nat.factorial n : ℚ) * coeff n E := by
  refine ⟨fun n _ => conj1_all n, ?_⟩
  intro T E hT0 hT hE0 hE n _
  rw [conj1_all n]
  refine W151PS.ps_final choosable choosable_zero ?_ T E hT0 hT hE0 hE n
  intro m
  rw [← Zf_zeta, ← sq_conv m]
  push_cast
  rfl

end TAIL

end OMA.Aux151


theorem OMA.solution : type_of% @OMA.S_oeis_a333331.main := OMA.Aux151.final
