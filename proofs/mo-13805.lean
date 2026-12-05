import OMAStatements.S_mo_13805
open OMA.S_mo_13805
namespace OMAAux_S_mo_13805

theorem main_aux :
    ∀ (R : Type) [CommRing R] (T : ℕ → R),
      (∀ m n : ℕ, 0 < m → 0 < n →
        T m * T n = ∑ d ∈ (Nat.gcd m n).divisors, T (m * n / d ^ 2)) →
      ∀ m n : ℕ, 0 < m → 0 < n →
        T (m * n) = ∑ d ∈ (Nat.gcd m n).divisors,
          (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d))  := by
  intro R _ T h m n hm hn
  set g := Nat.gcd m n with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have inner : ∀ d ∈ g.divisors, T (m / d) * T (n / d) =
      ∑ e ∈ (g / d).divisors, T (m * n / (d * e) ^ 2) := by
    intro d hd
    have dg := Nat.dvd_of_mem_divisors hd
    have d0 : 0 < d := Nat.pos_of_mem_divisors hd
    have dm : d ∣ m := dg.trans (Nat.gcd_dvd_left m n)
    have dn : d ∣ n := dg.trans (Nat.gcd_dvd_right m n)
    rw [h _ _ (Nat.div_pos (Nat.le_of_dvd hm dm) d0) (Nat.div_pos (Nat.le_of_dvd hn dn) d0),
      Nat.gcd_div dm dn, ← hg]
    refine Finset.sum_congr rfl fun e _ => congrArg T ?_
    rw [Nat.div_mul_div_comm dm dn, Nat.div_div_eq_div_mul]
    congr 1
    ring
  have step : ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) =
      ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) :=
    Finset.sum_congr rfl fun d hd => by rw [inner d hd, Finset.mul_sum]
  have regroup : ∑ d ∈ g.divisors, ∑ e ∈ (g / d).divisors, (ArithmeticFunction.moebius d : R) * T (m * n / (d * e) ^ 2) =
      ∑ k ∈ g.divisors, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.1 * x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 / y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, e⟩ hx
      rw [Finset.mem_sigma] at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      have dg := Nat.dvd_of_mem_divisors h1
      have eg := Nat.dvd_of_mem_divisors h2
      have de : d * e ∣ g := (Nat.dvd_div_iff_mul_dvd dg).mp eg
      have e0 : 0 < e := Nat.pos_of_mem_divisors h2
      have d0 : 0 < d := Nat.pos_of_mem_divisors h1
      exact ⟨Nat.mem_divisors.mpr ⟨de, g0.ne'⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right d e, (Nat.mul_pos d0 e0).ne'⟩⟩
    · rintro ⟨k, d⟩ hy
      rw [Finset.mem_sigma] at hy ⊢
      obtain ⟨h1, h2⟩ := hy
      have kg := Nat.dvd_of_mem_divisors h1
      have dk := Nat.dvd_of_mem_divisors h2
      have dg := dk.trans kg
      have d0 : 0 < d := Nat.pos_of_mem_divisors h2
      refine ⟨Nat.mem_divisors.mpr ⟨dg, g0.ne'⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
      · exact (Nat.dvd_div_iff_mul_dvd dg).mpr (by
          show d * (k / d) ∣ g
          rw [Nat.mul_div_cancel' dk]
          exact kg)
      · exact (Nat.div_pos (Nat.le_of_dvd g0 dg) d0).ne'
    · rintro ⟨d, e⟩ hx
      rw [Finset.mem_sigma] at hx
      have d0 : 0 < d := Nat.pos_of_mem_divisors hx.1
      show (⟨d, d * e / d⟩ : Σ _ : ℕ, ℕ) = ⟨d, e⟩
      rw [Nat.mul_div_cancel_left e d0]
    · rintro ⟨k, d⟩ hy
      rw [Finset.mem_sigma] at hy
      have dk := Nat.dvd_of_mem_divisors hy.2
      show (⟨d * (k / d), d⟩ : Σ _ : ℕ, ℕ) = ⟨k, d⟩
      rw [Nat.mul_div_cancel' dk]
    · rintro ⟨d, e⟩ _
      rfl
  have mu : ∀ k : ℕ, 0 < k → ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R) = if k = 1 then 1 else 0 := by
    intro k _
    have := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
    rw [← Int.cast_sum, this]
    split_ifs <;> simp
  rw [step, regroup]
  have last : ∀ k ∈ g.divisors, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : R) * T (m * n / k ^ 2) =
      if k = 1 then T (m * n) else 0 := by
    intro k hk
    rw [← Finset.sum_mul, mu k (Nat.pos_of_mem_divisors hk)]
    split_ifs with e
    · rw [e, one_pow, Nat.div_one, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl last, Finset.sum_ite_eq' g.divisors 1 (fun _ => T (m * n)),
    if_pos (Nat.one_mem_divisors.mpr g0.ne')]
end OMAAux_S_mo_13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by exact @OMAAux_S_mo_13805.main_aux
