import OMAStatements.S_oeis_a397051

-- Reduction oeis-a397051.R1 of A397051: a(n) is the number of n-digit terms in A397050.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a397051_R1

open Filter OMA.S_oeis_a397051

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab47da9483e122a089f0cecc6fafd1566dbedaf/proofs/mo-409074.lean#L8-L11 (via LTS Wiki)
private theorem sum_le_ofDigits (L : List ℕ) : L.sum ≤ Nat.ofDigits 10 L := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.ofDigits_cons]; omega

private theorem digit_sum_pos {m : ℕ} (hm : m ≠ 0) : 0 < (Nat.digits 10 m).sum := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hlast := Nat.getLast_digit_ne_zero 10 hm
  rw [← List.dropLast_append_getLast hne, List.sum_append, List.sum_singleton]
  omega

private theorem digit_sum_lt {m : ℕ} (hm : 10 ≤ m) : (Nat.digits 10 m).sum < m := by
  have htail := sum_le_ofDigits (Nat.digits 10 (m / 10))
  rw [Nat.ofDigits_digits] at htail
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : m ≠ 0), List.sum_cons]
  have h := Nat.mod_add_div m 10
  omega

private theorem sieve_iff_digit_sum {T : Set ℕ} (hT : IsSieve T) {m : ℕ} (hm : 10 ≤ m) :
    m ∈ T ↔ ∀ d ∈ T, ¬ d ∣ (Nat.digits 10 m).sum := by
  constructor
  · intro h d hd hdiv
    have hle := Nat.le_of_dvd (digit_sum_pos (by omega : m ≠ 0)) hdiv
    exact ((hT m).mp h).2 d hd (hle.trans_lt (digit_sum_lt hm)) hdiv
  · intro h
    exact (hT m).mpr ⟨by omega, fun d hd _ => h d hd⟩

private theorem count_eq {T : Set ℕ} (hT : IsSieve T) {n : ℕ} (hn : 2 ≤ n) :
    cnt T n = {p : ℕ | p.Prime ∧ (Nat.digits 10 p).length = n ∧ p.Coprime 10 ∧
      ∀ d ∈ T, ¬ d ∣ (Nat.digits 10 p).sum}.ncard := by
  unfold cnt
  congr 1
  ext p
  change (p ∈ T ∧ p.Prime ∧ (Nat.digits 10 p).length = n) ↔ _
  have hp10 (hlen : (Nat.digits 10 p).length = n) : 10 ≤ p := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := 1) (by decide) p).mp (by omega)
    simpa using h
  constructor
  · rintro ⟨hTp, hp, hlen⟩
    refine ⟨hp, hlen, hp.coprime_iff_not_dvd.mpr ?_, (sieve_iff_digit_sum hT (hp10 hlen)).mp hTp⟩
    intro hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 10) hdiv
    have heq : p = 10 := le_antisymm hle (hp10 hlen)
    subst p
    norm_num at hp
  · rintro ⟨hp, hlen, _, h⟩
    exact ⟨(sieve_iff_digit_sum hT (hp10 hlen)).mpr h, hp, hlen⟩

private theorem ratio_of_normalized_limit (P A : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * P n / A n) atTop (nhds c))
    (hA : Tendsto (fun n => A (n + 1) / A n) atTop (nhds 10)) :
    Tendsto (fun n => P (n + 1) / P n) atTop (nhds 10) := by
  let D (n : ℕ) : ℝ := (n : ℝ) * P n / A n
  change Tendsto D atTop (nhds c) at hD
  have hDnext : Tendsto (fun n => D (n + 1)) atTop (nhds c) :=
    hD.comp (tendsto_add_atTop_nat 1)
  have hDquot : Tendsto (fun n => D (n + 1) / D n) atTop (nhds 1) := by
    simpa only [Pi.div_def, div_self hc.ne'] using hDnext.div hD hc.ne'
  have htotal : Tendsto
      (fun n => D (n + 1) / D n * (A (n + 1) / A n) * ((n : ℝ) / ((n : ℝ) + 1)))
      atTop (nhds 10) := by
    simpa only [Pi.mul_def, one_mul, mul_one] using
      (hDquot.mul hA).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  refine htotal.congr' ?_
  filter_upwards [hD.eventually_const_lt hc, hDnext.eventually_const_lt hc, eventually_ge_atTop 1]
    with n hdn hdnext hn
  have hP0 : P n ≠ 0 := by
    intro h
    simp [D, h] at hdn
  have hA0 : A n ≠ 0 := by
    intro h
    simp [D, h] at hdn
  have hA1 : A (n + 1) ≠ 0 := by
    intro h
    simp [D, h] at hdnext
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  change D (n + 1) / D n * (A (n + 1) / A n) * ((n : ℝ) / ((n : ℝ) + 1)) =
    P (n + 1) / P n
  simp only [D, Nat.cast_add, Nat.cast_one]
  field_simp [hP0, hA0, hA1, hn0, hn1] <;> ring

/-- The fraction of admissible integers that are prime is asymptotic to a positive constant
divided by the digit length. Admissibility is a condition on the digit sum and final digit. -/
def H1 : Prop :=
  ∀ T : Set ℕ, IsSieve T →
    let admissible (x : ℕ) := x.Coprime 10 ∧ ∀ d ∈ T, ¬ d ∣ (Nat.digits 10 x).sum
    let A (n : ℕ) := {x : ℕ | (Nat.digits 10 x).length = n ∧ admissible x}.ncard
    let P (n : ℕ) := {x : ℕ | x.Prime ∧ (Nat.digits 10 x).length = n ∧ admissible x}.ncard
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (n : ℝ) * (P n : ℝ) / A n) atTop (nhds c)

/-- The count of admissible decimal integers grows by a factor tending to ten. -/
def H2 : Prop :=
  ∀ T : Set ℕ, IsSieve T →
    let admissible (x : ℕ) := x.Coprime 10 ∧ ∀ d ∈ T, ¬ d ∣ (Nat.digits 10 x).sum
    let A (n : ℕ) := {x : ℕ | (Nat.digits 10 x).length = n ∧ admissible x}.ncard
    Tendsto (fun n => (A (n + 1) : ℝ) / A n) atTop (nhds 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397051.main := by
  intro h1 h2 T hT
  let admissible (x : ℕ) := x.Coprime 10 ∧ ∀ d ∈ T, ¬ d ∣ (Nat.digits 10 x).sum
  let A (n : ℕ) : ℝ := {x : ℕ | (Nat.digits 10 x).length = n ∧ admissible x}.ncard
  let P (n : ℕ) : ℝ := {x : ℕ | x.Prime ∧ (Nat.digits 10 x).length = n ∧ admissible x}.ncard
  obtain ⟨c, hc, hD⟩ := h1 T hT
  have h := ratio_of_normalized_limit P A hc hD (h2 T hT)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [count_eq hT hn, count_eq hT (n := n + 1) (by omega)]

end OMA.R_oeis_a397051_R1
