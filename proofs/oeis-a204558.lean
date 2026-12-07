import OMAStatements.S_oeis_a204558

/-! Proof. Row `m` is an arithmetic progression (for `m = 2t+1`: `(2t+1)(2t²+1) + 2(2t+1)i`; for
`m = 2t+2`: `(2t+2)(t+1)(2t+1) + (2t+2)i`), because the previous row ends just below its first
term; `Nat.nth` of such a set is computed from `Set.range` and strict monotonicity. By induction this
gives the last entries, hence `a(2t+1) = (2t+1)²(2t²+2t+1)` and `a(2t+2) = 2(t+1)²(2t+1)(2t+3)`,
which is the closed form. The generating function follows coefficientwise from these values. -/

namespace OMA.S_oeis_a204558

lemma nth_ap {p : ℕ → Prop} (x0 D : ℕ) (hD : 0 < D) (h : ∀ x, p x ↔ ∃ i, x = x0 + D * i) (i : ℕ) :
    Nat.nth p i = x0 + D * i := by
  have hf : StrictMono (fun i => x0 + D * i) := by
    intro u v huv; simp only; nlinarith
  have hr : Set.range (fun i => x0 + D * i) = Set.ofPred p := by grind
  have hinf : (Set.ofPred p).Infinite := by
    rw [← hr]; exact Set.infinite_range_of_injective hf.injective
  have := (StrictMono.range_inj (Nat.nth_strictMono hinf) hf).mp (by rw [Nat.range_nth_of_infinite hinf, hr])
  exact congrFun this i

def Fe : ℕ → ℕ
  | 0 => 0
  | u + 1 => (2*u+2)*(2*u+1)*(u+2)

def Fo (t : ℕ) : ℕ := (2*t+1)*(2*t^2+4*t+1)

lemma Fe_le (t : ℕ) : (2*t+1)*(2*t^2+1) ≤ Fe t + 2*(2*t+1) ∧ Fe t < (2*t+1)*(2*t^2+1) := by
  rcases t with _ | u
  · simp [Fe]
  · simp only [Fe]; constructor <;> nlinarith

lemma rowO (t : ℕ) (i : ℕ) : Nat.nth (P (2*t+1) (Fe t)) i = (2*t+1)*(2*t^2+1) + (2*(2*t+1)) * i := by
  apply nth_ap _ _ (by omega)
  intro x
  obtain ⟨h1, h2⟩ := Fe_le t
  constructor
  · rintro ⟨hL, ⟨j, rfl⟩, hp⟩
    have hj : j % 2 = 1 := by grind
    have hs : (2*t^2+1) ≤ j := by
      by_contra hc
      have : j + 2 ≤ 2*t^2+1 := by omega
      nlinarith
    obtain ⟨i, hi⟩ : ∃ i, j = 2*t^2+1 + 2*i := ⟨(j - (2*t^2+1))/2, by omega⟩
    exact ⟨i, by subst hi; ring⟩
  · rintro ⟨i, rfl⟩
    refine ⟨by nlinarith, ⟨2*t^2+1+2*i, by ring⟩, ?_⟩
    have : (2*t+1)*(2*t^2+1) + 2*(2*t+1)*i = 2*(2*t^3+t^2+t+(2*t+1)*i) + 1 := by grind
    rw [this]; omega

lemma rowE (t : ℕ) (i : ℕ) : Nat.nth (P (2*t+2) (Fo t)) i = (2*t+2)*((t+1)*(2*t+1)) + (2*t+2) * i := by
  apply nth_ap _ _ (by omega)
  intro x
  have h1 : (2*t+2)*((t+1)*(2*t+1)) ≤ Fo t + (2*t+2) := by simp only [Fo]; nlinarith
  have h2 : Fo t < (2*t+2)*((t+1)*(2*t+1)) := by simp only [Fo]; nlinarith
  constructor
  · rintro ⟨hL, ⟨j, rfl⟩, hp⟩
    have hs : (t+1)*(2*t+1) ≤ j := by
      by_contra hc
      have : j + 1 ≤ (t+1)*(2*t+1) := by omega
      nlinarith
    obtain ⟨i, hi⟩ : ∃ i, j = (t+1)*(2*t+1) + i := ⟨j - (t+1)*(2*t+1), by omega⟩
    exact ⟨i, by subst hi; ring⟩
  · rintro ⟨i, rfl⟩
    refine ⟨by nlinarith, ⟨(t+1)*(2*t+1)+i, by ring⟩, ?_⟩
    have : (2*t+2)*((t+1)*(2*t+1)) + (2*t+2)*i = 2*((t+1)*((t+1)*(2*t+1)) + (t+1)*i) := by grind
    rw [this]; omega

lemma last_eq : ∀ t, last (2*t) = Fe t ∧ last (2*t+1) = Fo t
  | 0 => by
    refine ⟨rfl, ?_⟩
    show Nat.nth (P (2*0+1) (last (2*0))) (2*0) = Fo 0
    rw [show last (2*0) = Fe 0 from rfl, rowO]; simp [Fo]
  | t + 1 => by
    obtain ⟨_, ho⟩ := last_eq t
    have he : last (2*(t+1)) = Fe (t+1) := by
      show Nat.nth (P (2*t+1+1) (last (2*t+1))) (2*t+1) = Fe (t+1)
      rw [ho, show 2*t+1+1 = 2*t+2 by ring, rowE]; simp only [Fe]; ring
    refine ⟨he, ?_⟩
    show Nat.nth (P (2*(t+1)+1) (last (2*(t+1)))) (2*(t+1)) = Fo (t+1)
    rw [he, rowO]; simp only [Fo]; ring

lemma sumAP (n b d : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 (n+1), (b + d * (k-1))) = (n+1) * (2*b + d*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.mul_add, ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma aO (t : ℕ) : a (2*t+1) = (2*t+1)^2 * (2*t^2+2*t+1) := by
  simp only [a, T, Nat.add_sub_cancel, (last_eq t).1, rowO]
  nlinarith only [sumAP (2*t) ((2*t+1)*(2*t^2+1)) (2*(2*t+1))]

lemma aE (t : ℕ) : a (2*t+2) = 2*(t+1)^2*(2*t+1)*(2*t+3) := by
  simp only [a, T, show 2*t+2-1 = 2*t+1 by omega, (last_eq t).2, rowE]
  nlinarith only [sumAP (2*t+1) ((2*t+2)*((t+1)*(2*t+1))) (2*t+2)]

lemma closed (n : ℕ) : (a n : ℚ) = (n : ℚ)^2 * (-(-1 : ℚ)^n + n^2) / 2 := by
  rcases n with _ | n
  · simp [a]
  obtain ⟨t, h | h⟩ := Nat.even_or_odd' n <;> subst n
  · rw [aO, pow_succ (-1 : ℚ), pow_mul]
    push_cast
    norm_num
    ring
  · rw [show 2*t+1+1 = 2*t+2 by omega, aE, pow_add, pow_mul]
    push_cast
    norm_num
    ring

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 5 * (X + 1) ^ 3) =
      -X * (X ^ 6 + 4 * X ^ 5 + 31 * X ^ 4 + 24 * X ^ 3 + 31 * X ^ 2 + 4 * X + 1) := by
  set A := PowerSeries.mk (fun n => (a n : ℤ)) with hA
  have hQ : A * ((X - 1) ^ 5 * (X + 1) ^ 3) = A * X^8 - 2 * (A * X^7) - 2 * (A * X^6) + 6 * (A * X^5)
      - 6 * (A * X^3) + 2 * (A * X^2) + 2 * (A * X^1) - A := by ring
  rw [hQ, show (-X * (X ^ 6 + 4 * X ^ 5 + 31 * X ^ 4 + 24 * X ^ 3 + 31 * X ^ 2 + 4 * X + 1) : ℤ⟦X⟧)
        = -(X^7 + C 4 * X^6 + C 31 * X^5 + C 24 * X^4 + C 31 * X^3 + C 4 * X^2 + X) by simp only [map_ofNat]; ring]
  ext n
  rw [show (2:ℤ⟦X⟧) = C (2:ℤ) by simp, show (6:ℤ⟦X⟧) = C (6:ℤ) by simp]
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  by_cases h : n < 8
  · interval_cases n <;> simp only [coeff_C, coeff_X_pow, coeff_X] <;>
      qify <;> norm_num [closed]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n-8, by omega⟩
    simp (disch := omega) only [coeff_X_pow, coeff_X, coeff_C, if_pos, if_neg,
      Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
    qify
    simp only [closed, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring

end OMA.S_oeis_a204558

open OMA.S_oeis_a204558 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204558.main := ⟨fun n _ => closed n, gf⟩
