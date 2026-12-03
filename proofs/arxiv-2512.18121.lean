import OMAStatements.S_arxiv_2512_18121
open Complex Filter Topology
namespace OMA.Apery251218121
noncomputable def c (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n
lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  positivity
lemma c_rec (n : ℕ) : c (n+1) = c n * (2*(n:ℝ)+1)/(2*((n:ℝ)+1)) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hb : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
      2 * (2*(n:ℝ)+1) * (n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hb' : ((n+1).centralBinom:ℝ) =
      (2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ))/((n:ℝ)+1) :=
    (eq_div_iff hn).2 (by nlinarith [hb])
  simp only [c, pow_succ, hb']
  field_simp
  <;> ring
lemma c_difference (n : ℕ) : c n / ((n:ℝ)+1) = 2*(c n-c (n+1)) := by
  rw [c_rec]
  field_simp
  <;> ring
lemma c_summable : Summable (fun n : ℕ => c n / ((n:ℝ)+1)) := by
  apply summable_of_sum_range_le (c := 2)
  · intro n
    exact div_nonneg (c_nonneg n) (by positivity)
  · intro N
    have htel : (∑ n ∈ Finset.range N, c n / ((n:ℝ)+1)) = 2*(1-c N) := by
      induction N with
      | zero => simp [c]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, c_difference]
        ring
    rw [htel]
    linarith [c_nonneg N]
noncomputable def b (a : ℂ) (q n : ℕ) : ℂ :=
  (n.centralBinom : ℂ) / ((n+a)^q * 4^n)
lemma coeff (a : ℂ) (q n : ℕ) (ha : ∀ n : ℕ, a ≠ -(n:ℂ)) :
    Gamma a ^ q * regularizedHGFunCoeff
      ((1/2:ℂ) ::ₘ Multiset.replicate q a)
      (Multiset.replicate q (a+1)) n = b a q n := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hg0 : Gamma a ≠ 0 := Gamma_ne_zero ha
  have hgn : Gamma (a+1) = a * Gamma a := Gamma_add_one a ha0
  induction n with
  | zero =>
    simp [regularizedHGFunCoeff, b, hgn, mul_pow]
    field_simp
  | succ n ih =>
    have han : a + n ≠ 0 := by
      intro hh
      apply ha n
      linear_combination hh
    have han1 : a + 1 + n ≠ 0 := by
      have := ha (n+1)
      push_cast at this
      intro hh
      apply this
      linear_combination hh
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have hrec := regularizedHGFunCoeff_add_one (a := (1/2:ℂ) ::ₘ Multiset.replicate q a)
      (b := Multiset.replicate q (a+1)) (n := n) (by
        intro z hz
        have hz' : z = a+1 := (Multiset.mem_replicate.mp hz).2
        subst z
        intro hz0
        apply han1
        linear_combination hz0)
    rw [hrec, ← mul_assoc, ih]
    simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
      Multiset.prod_replicate]
    have hb : ((n:ℂ)+1) * ((n+1).centralBinom:ℂ) =
      2 * (2*(n:ℂ)+1) * (n.centralBinom:ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have heq : (n:ℂ)+a = a+n := by ring
    have heq1 : (n:ℂ)+1+a = a+1+n := by ring
    simp only [b, Nat.cast_add, Nat.cast_one, pow_succ, heq, heq1]
    field_simp [han, han1, hn]
    linear_combination -2 * hb
lemma summable_terms (a x : ℂ) (q : ℕ) (hq : 0 < q) (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ => b a q n * x^n) := by
  apply Summable.of_norm_bounded_eventually_nat (c_summable.mul_left 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (2*‖a‖+2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlarge : 2*‖a‖+2 ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
  have htri : (n:ℝ) ≤ ‖(n:ℂ)+a‖ + ‖a‖ := by
    have ht := norm_sub_le ((n:ℂ)+a) a
    simpa only [add_sub_cancel_right, norm_natCast] using ht
  have ht : 1 ≤ ‖(n:ℂ)+a‖ := by linarith
  have htpos : 0 < ‖(n:ℂ)+a‖ := by linarith
  have hp : ‖(n:ℂ)+a‖ ≤ ‖(n:ℂ)+a‖^q := le_self_pow₀ ht (by omega)
  have hpn : ((n:ℝ)+1)/2 ≤ ‖(n:ℂ)+a‖^q := by linarith
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have hxpow : ‖x^n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  calc
    ‖b a q n*x^n‖ = ‖b a q n‖ * ‖x^n‖ := norm_mul _ _
    _ ≤ ‖b a q n‖ := mul_le_of_le_one_right (norm_nonneg _) hxpow
    _ = c n / ‖(n:ℂ)+a‖^q := by
      simp only [b, norm_div, norm_mul, norm_pow, norm_natCast, Complex.norm_ofNat,
        c]
      ring
    _ ≤ c n / (((n:ℝ)+1)/2) :=
      div_le_div_of_nonneg_left (c_nonneg n) (by positivity) hpn
    _ = 2*(c n / ((n:ℝ)+1)) := by field_simp
lemma whole :
    ∀ (a x : ℂ) (q : ℕ), (∀ n : ℕ, a ≠ -(n:ℂ)) → 0 < q → ‖x‖ ≤ 1 →
      HasSum (fun n : ℕ => b a q n * x^n)
        (Gamma a^q * regularizedHGFun
          ((1/2:ℂ) ::ₘ Multiset.replicate q a)
          (Multiset.replicate q (a+1)) x) := by
  intro a x q ha hq hx
  have hvalue : Gamma a^q * regularizedHGFun
      ((1/2:ℂ) ::ₘ Multiset.replicate q a)
      (Multiset.replicate q (a+1)) x = ∑' n : ℕ, b a q n*x^n := by
    unfold regularizedHGFun regularizedHGFunSeries FormalMultilinearSeries.sum
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← mul_assoc, coeff a q n ha]
  rw [hvalue]
  exact (summable_terms a x q hq hx).hasSum
end OMA.Apery251218121

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18121.main := by
  exact OMA.Apery251218121.whole
