import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1

-- Step Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2.R1.H1`

Takes `K = max N M` and sets `g = f.comp (X + C (K : ℤ))`. Proves that composition with the
monic linear translation `X + C (K : ℤ)` is an invertible endomorphism of `ℤ[X]` (inverse
`X - C (K : ℤ)`), preserving `natDegree`, `leadingCoeff`, and `Irreducible`, upgrading eventual
positivity from `M` to global positivity on `ℕ` (including `0 < g.coeff 0 = f.eval K`), and
transporting local non-divisibility witnesses `r₀ < p` to `r = (r₀ + p - K % p) % p < p` via
`Polynomial.sub_dvd_eval_sub`.
-/

namespace OMA.BunyakovskyShiftH1

open Polynomial

private lemma comp_shift_cancel_right (p : ℤ[X]) (c : ℤ) :
    (p.comp (X + C c)).comp (X - C c) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X]

private lemma comp_shift_cancel_left (p : ℤ[X]) (c : ℤ) :
    (p.comp (X - C c)).comp (X + C c) = p := by
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    add_sub_cancel_right, Polynomial.comp_X]

private lemma isUnit_comp {a q : ℤ[X]} (ha : IsUnit a) : IsUnit (a.comp q) := by
  rw [isUnit_iff_exists_inv] at ha ⊢
  obtain ⟨b, hab⟩ := ha
  refine ⟨b.comp q, ?_⟩
  rw [← Polynomial.mul_comp, hab, Polynomial.one_comp]

private lemma irreducible_comp_add_C {f : ℤ[X]} (hf : Irreducible f) (c : ℤ) :
    Irreducible (f.comp (X + C c)) := by
  refine Irreducible.mk ?_ ?_
  · intro hu
    have h1 : IsUnit ((f.comp (X + C c)).comp (X - C c)) := isUnit_comp hu
    rw [comp_shift_cancel_right] at h1
    exact hf.not_isUnit h1
  · intro a b hab
    have hfac : f = a.comp (X - C c) * b.comp (X - C c) := by
      have h := congrArg (fun p : ℤ[X] => p.comp (X - C c)) hab
      rw [comp_shift_cancel_right, Polynomial.mul_comp] at h
      exact h
    rcases hf.isUnit_or_isUnit hfac with ha | hb
    · left
      have h1 := isUnit_comp (q := X + C c) ha
      rwa [comp_shift_cancel_left] at h1
    · right
      have h1 := isUnit_comp (q := X + C c) hb
      rwa [comp_shift_cancel_left] at h1

private lemma local_nondiv_comp_add_C {f : ℤ[X]} {p K : ℕ} (hp : p.Prime)
    (hloc : ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) :
    ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ (f.comp (X + C (K : ℤ))).eval (r : ℤ) := by
  obtain ⟨r₀, hr₀lt, hr₀⟩ := hloc
  let r : ℕ := (r₀ + p - K % p) % p
  have hrlt : r < p := Nat.mod_lt _ hp.pos
  have hKmod : K % p < p := Nat.mod_lt K hp.pos
  have hsum_mod : (r + K) % p = r₀ := by
    have h1 : (r + K) % p = ((r₀ + p - K % p) % p + K % p) % p := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod]
    have h2 : (r₀ + p - K % p + K % p) % p = ((r₀ + p - K % p) % p + K % p) % p := by
      rw [Nat.add_mod, Nat.mod_mod]
    rw [h1, ← h2]
    have hadd : r₀ + p - K % p + K % p = r₀ + p := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀lt]
  have hdvd_arg : (p : ℤ) ∣ ((r : ℤ) + (K : ℤ)) - (r₀ : ℤ) := by
    refine ⟨((r + K) / p : ℕ), ?_⟩
    have hdm : p * ((r + K) / p) + (r + K) % p = r + K := Nat.div_add_mod (r + K) p
    rw [hsum_mod] at hdm
    have hdm_z : (p : ℤ) * (((r + K) / p : ℕ) : ℤ) + (r₀ : ℤ) = (r : ℤ) + (K : ℤ) := by
      exact_mod_cast hdm
    linarith
  refine ⟨r, hrlt, ?_⟩
  intro hdvd_g
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hdvd_g
  have hdvd_diff : (p : ℤ) ∣ f.eval ((r : ℤ) + (K : ℤ)) - f.eval (r₀ : ℤ) :=
    dvd_trans hdvd_arg (Polynomial.sub_dvd_eval_sub ((r : ℤ) + (K : ℤ)) (r₀ : ℤ) f)
  have hdvd_r₀ : (p : ℤ) ∣ f.eval (r₀ : ℤ) := by
    have hsub := dvd_sub hdvd_g hdvd_diff
    have heq : f.eval ((r : ℤ) + (K : ℤ)) - (f.eval ((r : ℤ) + (K : ℤ)) - f.eval (r₀ : ℤ)) =
        f.eval (r₀ : ℤ) := by ring
    rwa [heq] at hsub
  exact hr₀ hdvd_r₀

end OMA.BunyakovskyShiftH1

open Polynomial OMA.BunyakovskyShiftH1 in
theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro f hdeg hirr hlc _ hloc hpos N
  obtain ⟨M, hM⟩ := hpos
  let K : ℕ := max N M
  refine ⟨K, le_max_left N M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    exact hdeg
  · exact irreducible_comp_add_C hirr (K : ℤ)
  · have hdeg1 : (X + C (K : ℤ)).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]
      decide
    rw [Polynomial.leadingCoeff_comp hdeg1, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
    exact hlc
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    exact hM K (le_max_right N M)
  · intro p hp
    exact local_nondiv_comp_add_C hp (hloc p hp)
  · intro n
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ← Nat.cast_add]
    exact hM (n + K) (le_trans (le_max_right N M) (Nat.le_add_left K n))
