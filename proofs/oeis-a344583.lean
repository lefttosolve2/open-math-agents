import OMAStatements.S_oeis_a344583
import Mathlib

open OMA.S_oeis_a344583

private lemma f0_iter_one (t : ℕ) : (f 0)^[t] 1 = 1 ∨ (f 0)^[t] 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

private lemma f_iter_even_pow (c : ℕ) : ∀ (e u : ℕ), (f c)^[e] (2 ^ e * u) = u
  | 0, u => by simp
  | e + 1, u => by
    rw [Function.iterate_succ_apply]
    have h1 : f c (2 ^ (e + 1) * u) = 2 ^ e * u := by
      unfold f
      have hev : (2 ^ (e + 1) * u) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [if_pos hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1]
    exact f_iter_even_pow c e u

private lemma exists_returns (n : ℕ) : ∃ c : ℕ, returns c n := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, 1, by omega, by simp [Function.IsPeriodicPt, Function.IsFixedPt, f]⟩
  · let e := n.factorization 2
    let u := n / 2 ^ e
    have hpow : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    have hmul : 2 ^ e * u = n := Nat.mul_div_cancel' hpow
    have hu_le : u ≤ n := Nat.div_le_self n _
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; exact hn hmul.symm
    have hu_odd : u % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
      have hdv : 2 ^ (e + 1) ∣ n := by
        rw [pow_succ]
        have := Nat.mul_dvd_mul_left (2 ^ e) h2
        rwa [hmul] at this
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hdv
      omega
    let c := 2 * n - (3 * u + 1) / 2
    refine ⟨c, e + 2, by omega, ?_⟩
    change (f c)^[e + 2] n = n
    rw [show e + 2 = 2 + e by omega, Function.iterate_add_apply, ← hmul, f_iter_even_pow]
    rw [Function.iterate_succ_apply, Function.iterate_one]
    have hfu : f c u = 2 * n := by
      unfold f
      rw [if_neg (by omega : u % 2 ≠ 0)]
      dsimp [c]
      omega
    rw [hfu]
    unfold f
    rw [if_pos (by omega : (2 * n) % 2 = 0)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a344583.main := by
  intro hcol n
  have ha0 : a n = 0 ↔ returns 0 n := by
    unfold a
    constructor
    · intro h
      have hmem : sInf {c : ℕ | returns c n} ∈ {c : ℕ | returns c n} :=
        Nat.sInf_mem (exists_returns n)
      rwa [h] at hmem
    · intro h
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)
  rw [ha0]
  constructor
  · rintro ⟨j, hj, hper⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨k, hk⟩ := hcol n (by omega)
      have hmul : ∀ m : ℕ, (f 0)^[m * j] n = n := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      have hle : k ≤ (k + 1) * j := by nlinarith
      have heq : n = (f 0)^[(k + 1) * j - k] 1 := by
        calc n = (f 0)^[(k + 1) * j] n := (hmul (k + 1)).symm
          _ = (f 0)^[(k + 1) * j - k + k] n := by rw [Nat.sub_add_cancel hle]
          _ = (f 0)^[(k + 1) * j - k] ((f 0)^[k] n) := Function.iterate_add_apply _ _ _ _
          _ = (f 0)^[(k + 1) * j - k] 1 := by rw [hk]
      rw [heq]
      exact f0_iter_one _
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
