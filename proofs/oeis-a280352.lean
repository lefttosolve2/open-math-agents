import OMAStatements.S_oeis_a280352

-- Problem: A280352: Expansion of Sum_{k>=1} (x/(1 - x))^(k*(k+1)/2).
-- Upstream: formal-conjectures statements/oeis-a280352.lean:0 (declaration OMA.S_oeis_a280352.main)
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof sketch.  Write `s k = T_{k+1} - 1` and `A n = ∑_{k ≤ n} C(n, s k)`.
* Pascal's rule gives `A (n+1) = 2 A n + ∑_k (C(n, s k - 1) - C(n, s k)) - 1`.
* Fix `q ≥ 2`.  In the central window `|2j - n - 1| ≤ n/q` one has
  `|C(n,j-1) - C(n,j)| ≤ (4/q) C(n,j)`.
* Outside the window both coefficients lie beyond `n/2 + n/(4q)` (or symmetrically below),
  where binomial coefficients decay geometrically with ratio `(2q-1)/(2q+1)`, starting from a
  value at most `C(n, s*) ≤ A n`, where `s*` is the first triangular index `≥ n/2`
  (it is at most `n/2 + O(√n)`).
* Hence `|A (n+1)/A n - 2| ≤ 1/A n + 4/q + 2(n+1)ρ^(n/(4q)-2)`, which is eventually `< ε`.
-/

namespace OMA.A280352Proof

open Finset Filter
open scoped Topology

/-- The binomial index `T_{k+1} - 1` used by the sum. -/
def s (k : ℕ) : ℕ := ((k+1)*(k+2))/2 - 1

lemma two_s (k : ℕ) : 2 * s k + 2 = (k+1)*(k+2) := by
  unfold s
  have hd : 2 ∣ (k+1)*(k+2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+1))
  have h := Nat.mul_div_cancel' hd
  have hp : 2 ≤ (k+1)*(k+2) := by nlinarith
  generalize (k+1)*(k+2) = X at *
  omega

lemma s_succ (k : ℕ) : s (k+1) = s k + (k+2) := by
  have h1 := two_s (k+1)
  have h2 := two_s k
  ring_nf at h1 h2 ⊢
  nlinarith

lemma s_zero : s 0 = 0 := by decide

lemma le_s (k : ℕ) : k ≤ s k := by
  induction k with
  | zero => simp [s_zero]
  | succ k ih => rw [s_succ]; omega

/-- Pascal's rule summed over the index set. -/
lemma sum_succ (n : ℕ) :
    ((∑ k ∈ range (n+2), (n+1).choose (s k) : ℕ) : ℝ) + 1 =
      (∑ k ∈ range (n+1), (n.choose (s k) : ℝ)) + ∑ k ∈ range (n+1), (n.choose (s k - 1) : ℝ) := by
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by have := le_s n; rw [s_succ]; omega),
    add_zero]
  push_cast
  rw [← Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
  have hterm : ∀ k ∈ range n, ((n+1).choose (s (k+1)) : ℝ) =
      (n.choose (s (k+1)) : ℝ) + (n.choose (s (k+1) - 1) : ℝ) := by
    intro k _
    have h2 : s (k+1) = (s (k+1) - 1) + 1 := by rw [s_succ]; omega
    rw [h2, Nat.choose_succ_succ', Nat.add_sub_cancel]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, s_zero]
  simp
  ring

/-- Binomial coefficients decrease past the middle. -/
lemma choose_step_le {n i : ℕ} (h : n ≤ 2 * i + 1) : n.choose (i+1) ≤ n.choose i := by
  have e := Nat.choose_succ_right_eq n i
  have h1 : n - i ≤ i + 1 := by omega
  have : n.choose (i+1) * (i+1) ≤ n.choose i * (i+1) := by
    rw [e]; exact Nat.mul_le_mul_left _ h1
  exact Nat.le_of_mul_le_mul_right this (by omega)

lemma choose_mono {n i : ℕ} (h : n ≤ 2 * i) : ∀ d, n.choose (i+d) ≤ n.choose i := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    calc n.choose (i + (d+1)) = n.choose ((i+d)+1) := by ring_nf
      _ ≤ n.choose (i+d) := choose_step_le (by omega)
      _ ≤ n.choose i := ih

lemma choose_mono' {n i i' : ℕ} (h : n ≤ 2 * i) (hi : i ≤ i') : n.choose i' ≤ n.choose i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact choose_mono h d

/-- Geometric decay of binomial coefficients beyond `n/2 + n/(4q)`. -/
lemma choose_decay {q n i : ℕ} (hq : 1 ≤ q) (h : (2*q+1)*n ≤ 4*q*i) :
    ∀ d, (n.choose (i+d) : ℝ) ≤ n.choose i * (((2*q-1 : ℝ))/(2*q+1))^d := by
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0:ℝ) < 2*q+1 := by positivity
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    set j := i + d with hj
    have e := Nat.choose_succ_right_eq n j
    have hnat : (n - j) * (2*q+1) ≤ (2*q-1)*(j+1) := by
      rcases le_or_gt n j with hnj | hnj
      · rw [Nat.sub_eq_zero_of_le hnj]; simp
      · have hij : i ≤ j := by omega
        have h2q : 1 ≤ 2*q := by omega
        zify [hnj.le, h2q]
        have : (4*q*i : ℤ) ≤ 4*q*j := by
          have : (i:ℤ) ≤ j := by exact_mod_cast hij
          nlinarith
        have h' : ((2*q+1)*n : ℤ) ≤ 4*q*i := by exact_mod_cast h
        nlinarith
    have hreal : ((n.choose (j+1) : ℕ) : ℝ) * (j+1) * (2*q+1) ≤
        (n.choose j : ℝ) * ((2*q-1) * (j+1)) := by
      have e' : ((n.choose (j+1) : ℕ) : ℝ) * ((j:ℝ)+1) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast e
      have hn' : ((n - j : ℕ) : ℝ) * (2*q+1) ≤ (2*q-1)*((j:ℝ)+1) := by
        have h2q : 1 ≤ 2*q := by omega
        have := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast [h2q] at this
        linarith
      rw [e']
      have hc : (0:ℝ) ≤ n.choose j := by positivity
      nlinarith
    have hstep : ((n.choose (j+1) : ℕ) : ℝ) ≤ (n.choose j : ℝ) * ((2*q-1 : ℝ)/(2*q+1)) := by
      rw [mul_div_assoc', le_div_iff₀ hden]
      have hj1 : (0:ℝ) < j + 1 := by positivity
      nlinarith
    have hρ : (0:ℝ) ≤ (2*q-1 : ℝ)/(2*q+1) := by
      apply div_nonneg _ hden.le; linarith
    calc (n.choose (i + (d+1)) : ℝ) = ((n.choose (j+1) : ℕ) : ℝ) := by rw [hj]; ring_nf
      _ ≤ (n.choose j : ℝ) * ((2*q-1 : ℝ)/(2*q+1)) := hstep
      _ ≤ (n.choose i * ((2*q-1 : ℝ)/(2*q+1))^d) * ((2*q-1 : ℝ)/(2*q+1)) :=
          mul_le_mul_of_nonneg_right ih hρ
      _ = n.choose i * ((2*q-1 : ℝ)/(2*q+1))^(d+1) := by ring

/-- A triangular index just above `n/2`. -/
lemma exists_star {q n : ℕ} (hq : 1 ≤ q) (hn : 64*q^2 ≤ n) (hn1 : 1 ≤ n) :
    ∃ k, k ≤ n ∧ n ≤ 2 * s k ∧ 4*q*s k ≤ (2*q+1)*n := by
  have hex : ∃ k, n ≤ 2 * s k := ⟨n, by have := le_s n; omega⟩
  classical
  have hks : n ≤ 2 * s (Nat.find hex) := Nat.find_spec hex
  have hkn : Nat.find hex ≤ n := Nat.find_min' hex (by have := le_s n; omega)
  refine ⟨Nat.find hex, hkn, hks, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, s_zero] at hks; omega
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ n ≤ 2 * s m := Nat.find_min hex (by omega)
    rw [hm, s_succ]
    have h2 := two_s m
    have hlt' : 2 * s m < n := by omega
    have key : 4*q*(m+2) ≤ n := by
      by_contra hc
      push Not at hc
      have hsq : (m+1)*(m+2) < n + 2 := by omega
      have hqq : (1:ℕ) ≤ q := hq
      nlinarith
    nlinarith

/-- Pointwise estimate for one difference term. -/
lemma pointwise {q n j : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (Mx : ℝ)
    (hfar : ∀ i, (2*q+2)*n < 4*q*i + 2*q → (n.choose i : ℝ) ≤ Mx) :
    |(n.choose (j-1) : ℝ) - n.choose j| ≤ 4/q * n.choose j + 2*Mx := by
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hMx : 0 ≤ Mx := by
    have := hfar (n+1) (by nlinarith)
    rw [Nat.choose_eq_zero_of_lt (by omega)] at this
    simpa using this
  have hC : (0:ℝ) ≤ 4/q * n.choose j := by positivity
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0; have : (0:ℝ) ≤ 4/q := by positivity
    simp; linarith
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hA : q*(2*(i+1)) ≤ q*(n+1) + n ∧ q*(n+1) ≤ q*(2*(i+1)) + n
  · obtain ⟨hA1, hA2⟩ := hA
    have hin : i < n := by nlinarith
    have e := Nat.choose_succ_right_eq n i
    have e' : (n.choose (i+1) : ℝ) * ((i:ℝ)+1) = (n.choose i : ℝ) * ((n:ℝ) - i) := by
      have := congrArg (fun x : ℕ => (x:ℝ)) e
      push_cast [Nat.cast_sub hin.le] at this
      linarith
    have hni : (0:ℝ) < (n:ℝ) - i := by
      have : (i:ℝ) < n := by exact_mod_cast hin
      linarith
    have hA1' : (q:ℝ)*(2*((i:ℝ)+1)) ≤ q*((n:ℝ)+1) + n := by exact_mod_cast hA1
    have hA2' : (q:ℝ)*((n:ℝ)+1) ≤ q*(2*((i:ℝ)+1)) + n := by exact_mod_cast hA2
    -- 4 (n - i) ≥ n
    have h4 : (n:ℝ) ≤ 4*((n:ℝ) - i) := by nlinarith
    have hdiff : ((n.choose i : ℝ) - n.choose (i+1)) * ((n:ℝ) - i) =
        (n.choose (i+1) : ℝ) * ((2*(i:ℝ) + 1) - n) := by nlinarith
    have hcj : (0:ℝ) ≤ n.choose (i+1) := by positivity
    have habs : |(n.choose i : ℝ) - n.choose (i+1)| * ((n:ℝ) - i) =
        (n.choose (i+1) : ℝ) * |(2*(i:ℝ) + 1) - n| := by
      rw [← abs_of_pos hni, ← abs_mul, hdiff, abs_mul, abs_of_nonneg hcj]
    have hb : (q:ℝ) * |(2*(i:ℝ) + 1) - n| ≤ n := by
      rcases abs_cases ((2*(i:ℝ) + 1) - n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hq0 : (0:ℝ) < q := by linarith
    have : |(n.choose i : ℝ) - n.choose (i+1)| * ((n:ℝ) - i) * q ≤
        4/q * n.choose (i+1) * ((n:ℝ) - i) * q := by
      rw [habs]
      have : (4:ℝ)/q * q = 4 := by field_simp
      calc (n.choose (i+1) : ℝ) * |(2*(i:ℝ) + 1) - n| * q
          = (n.choose (i+1) : ℝ) * (q * |(2*(i:ℝ) + 1) - n|) := by ring
        _ ≤ (n.choose (i+1) : ℝ) * n := mul_le_mul_of_nonneg_left hb hcj
        _ ≤ (n.choose (i+1) : ℝ) * (4*((n:ℝ) - i)) := mul_le_mul_of_nonneg_left h4 hcj
        _ = 4/q * n.choose (i+1) * ((n:ℝ) - i) * q := by field_simp
    have hpos : (0:ℝ) < ((n:ℝ) - i) * q := by positivity
    have h' : |(n.choose i : ℝ) - n.choose (i+1)| * (((n:ℝ) - i) * q) ≤
        (4/q * n.choose (i+1)) * (((n:ℝ) - i) * q) := by linear_combination this
    exact le_trans (le_of_mul_le_mul_right h' hpos) (by linarith)
  · -- far case
    have hfar2 : ∀ i', (i' = i ∨ i' = i+1) → (n.choose i' : ℝ) ≤ Mx := by
      intro i' hi'
      rw [not_and_or] at hA
      rcases hA with hA | hA
      · push Not at hA
        apply hfar
        rcases hi' with rfl | rfl <;> nlinarith
      · push Not at hA
        have hjn : i + 1 ≤ n := by nlinarith
        have hi'n : i' ≤ n := by rcases hi' with rfl | rfl <;> omega
        rw [← Nat.choose_symm hi'n]
        apply hfar
        have : (q:ℤ)*(2*((i:ℤ)+1)) + n < q*((n:ℤ)+1) := by exact_mod_cast hA
        have h' : ((2*q+2)*n : ℤ) < 4*q*((n - i' : ℕ) : ℤ) + 2*q := by
          rcases hi' with rfl | rfl
          · push_cast [hi'n]; nlinarith
          · push_cast [hi'n]; nlinarith
        exact_mod_cast h'
    have h1 := hfar2 i (Or.inl rfl)
    have h2 := hfar2 (i+1) (Or.inr rfl)
    have : |(n.choose i : ℝ) - n.choose (i+1)| ≤ n.choose i + n.choose (i+1) := by
      rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg (n.choose i) : (0:ℝ) ≤ _),
        (Nat.cast_nonneg (n.choose (i+1)) : (0:ℝ) ≤ _)]
    linarith

/-- Far binomial coefficients are exponentially smaller than the sum. -/
lemma far {q n : ℕ} (hq : 2 ≤ q) (hn : 64*q^2 + 8*q ≤ n) :
    ∀ i, (2*q+2)*n < 4*q*i + 2*q →
      (n.choose i : ℝ) ≤ (∑ k ∈ range (n+1), (n.choose (s k) : ℝ)) *
        (((2*q-1 : ℝ))/(2*q+1))^(n/(4*q) - 2) := by
  intro i hi
  have hq1 : 1 ≤ q := by omega
  obtain ⟨k, hkn, hk1, hk2⟩ := exists_star (n := n) hq1 (by omega) (by nlinarith)
  set Q := 4*q with hQ
  have hQpos : 0 < Q := by omega
  set X := (2*q+1)*n with hX
  set i0 := (X + Q - 1) / Q with hi0
  set d := n / Q - 2 with hd
  have hdm := Nat.div_add_mod (X + Q - 1) Q
  have hml := Nat.mod_lt (X + Q - 1) hQpos
  have hdn := Nat.div_add_mod n Q
  have hnl := Nat.mod_lt n hQpos
  have h8 : 2*Q ≤ n := by nlinarith
  have hnQ : 2 ≤ n / Q := by
    rw [Nat.le_div_iff_mul_le hQpos]; omega
  -- linear facts about the products
  have hXn : X = 2*q*n + n := by rw [hX]; ring
  have hQi0 : X ≤ Q * i0 ∧ Q * i0 ≤ X + Q - 1 := by
    rw [hi0]; constructor <;> omega
  have hQd : Q * d ≤ n - 2*Q := by
    rw [hd, Nat.mul_sub]; omega
  have hiQ : Q * i + 2*q > X + n := by
    have : (2*q+2)*n = X + n := by rw [hX]; ring
    omega
  have hge : i0 + d ≤ i := by
    have : Q * (i0 + d) < Q * i := by
      rw [Nat.mul_add]; omega
    exact (Nat.lt_of_mul_lt_mul_left this).le
  have h2i0 : n ≤ 2 * i0 := by
    have : 2*q*n ≤ 2*q*(2*i0) := by
      have := hQi0.1; rw [hXn] at this; nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hs_i0 : s k ≤ i0 := by
    have : Q * s k ≤ Q * i0 := by have := hQi0.1; omega
    exact Nat.le_of_mul_le_mul_left this hQpos
  have hρ : (0:ℝ) ≤ ((2*q-1 : ℝ))/(2*q+1) := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    apply div_nonneg <;> linarith
  calc (n.choose i : ℝ) ≤ n.choose (i0 + d) := by
        exact_mod_cast choose_mono' (by omega) hge
    _ ≤ n.choose i0 * (((2*q-1 : ℝ))/(2*q+1))^d :=
        choose_decay hq1 (by have := hQi0.1; rw [hQ] at this; exact this) d
    _ ≤ n.choose (s k) * (((2*q-1 : ℝ))/(2*q+1))^d := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
        exact_mod_cast choose_mono' hk1 hs_i0
    _ ≤ (∑ k ∈ range (n+1), (n.choose (s k) : ℝ)) * (((2*q-1 : ℝ))/(2*q+1))^d := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
        exact Finset.single_le_sum (f := fun k => (n.choose (s k) : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem main_thm :
    let a (n : ℕ) := ∑ k ∈ range (n+1), n.choose (((k+1)*(k+2))/2-1)
    Tendsto (fun n : ℕ => (a (n+1):ℝ)/a n) atTop (𝓝 2) := by
  intro a
  have ha : ∀ n, (a n : ℝ) = ∑ k ∈ range (n+1), (n.choose (s k) : ℝ) := by
    intro n; simp only [a, s]; push_cast; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  set q : ℕ := ⌈12/ε⌉₊ + 2 with hqdef
  have hq2 : 2 ≤ q := by omega
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hq12 : 12/ε < q := by
    have := Nat.le_ceil (12/ε)
    have : ((⌈12/ε⌉₊ + 2 : ℕ) : ℝ) = (⌈12/ε⌉₊ : ℝ) + 2 := by push_cast; ring
    rw [hqdef, this]; linarith
  have h4q : 4/(q:ℝ) < ε/3 := by
    have hq0 : (0:ℝ) < q := by linarith
    rw [div_lt_iff₀ hq0]
    have := (div_lt_iff₀ hε).mp hq12
    linarith
  set ρ : ℝ := ((2*q-1 : ℝ))/(2*q+1) with hρdef
  have hρ0 : 0 ≤ ρ := by apply div_nonneg <;> linarith
  have hρ1 : ρ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have ht : Tendsto (fun m : ℕ => 8*q*((m:ℝ)+3)*ρ^m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := ρ)
      (by rw [abs_of_nonneg hρ0]; exact hρ1)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have h3 := ((h1.add (h2.const_mul 3)).const_mul (8*(q:ℝ)))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr (fun m => ?_)
    ring
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/3)))
  refine ⟨64*q^2 + 8*q + 4 + 4*q*(M+2) + ⌈3/ε⌉₊, fun n hn => ?_⟩
  have e1 : a (n+1) = ∑ k ∈ range (n+2), (n+1).choose (s k) := rfl
  have hsum' : (a (n+1) : ℝ) = ∑ k ∈ range (n+1), (n.choose (s k) : ℝ) +
      ∑ k ∈ range (n+1), (n.choose (s k - 1) : ℝ) - 1 := by
    rw [e1]; linarith [sum_succ n]
  rw [Real.dist_eq, hsum', ha n]
  set A := ∑ k ∈ range (n+1), (n.choose (s k) : ℝ) with hA
  set B := ∑ k ∈ range (n+1), (n.choose (s k - 1) : ℝ) with hB
  -- lower bound A ≥ n
  have hn4 : 4 ≤ n := by omega
  have hAn : (n:ℝ) ≤ A := by
    have h1 : (n.choose (s 1) : ℝ) ≤ A :=
      Finset.single_le_sum (f := fun k => (n.choose (s k) : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hs1 : s 1 = 2 := by decide
    have h2 : n ≤ n.choose 2 := by
      have := Nat.choose_le_succ_of_lt_half_left (r := 1) (n := n) (by omega)
      simpa using this
    rw [hs1] at h1
    have : (n:ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast h2
    linarith
  have hApos : 0 < A := by have : (4:ℝ) ≤ n := by exact_mod_cast hn4
                           linarith
  set d := n / (4*q) - 2 with hd
  have hfar := far hq2 (n := n) (by omega)
  have hpt : ∀ k ∈ range (n+1), |(n.choose (s k - 1) : ℝ) - n.choose (s k)| ≤
      4/q * n.choose (s k) + 2*(A * ρ^d) := by
    intro k _
    exact pointwise hq2 (by omega) _ hfar
  have hdiff : |B - A - 1| ≤ 1 + (4/q * A + (n+1) * (2*(A*ρ^d))) := by
    have e : B - A = ∑ k ∈ range (n+1), ((n.choose (s k - 1) : ℝ) - n.choose (s k)) := by
      rw [hA, hB, Finset.sum_sub_distrib]
    have h1 : |B - A| ≤ ∑ k ∈ range (n+1), (4/q * n.choose (s k) + 2*(A * ρ^d)) := by
      rw [e]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
    have h2 : ∑ k ∈ range (n+1), (4/q * (n.choose (s k) : ℝ) + 2*(A * ρ^d)) =
        4/q * A + (n+1) * (2*(A*ρ^d)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hA]
      push_cast; ring
    have h3 : |B - A - 1| ≤ |B - A| + |(1:ℝ)| := abs_sub _ _
    rw [abs_one] at h3
    linarith
  have hgoal : A + B - 1 - 2*A = B - A - 1 := by ring
  -- the three small pieces
  have hdM : M ≤ d := by
    rw [hd]
    have : M + 2 ≤ n / (4*q) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    omega
  have hgeo : 8*q*((d:ℝ)+3)*ρ^d < ε/3 := hM d hdM
  have hn1 : (n:ℝ) + 1 ≤ 4*q*((d:ℝ)+3) := by
    have h1 : n < 4*q*(n/(4*q) + 1) := by
      have := Nat.lt_mul_div_succ n (show 0 < 4*q by omega); linarith
    have h2 : 2 ≤ n/(4*q) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    have h3 : d + 3 = n/(4*q) + 1 := by omega
    have : n + 1 ≤ 4*q*(d+3) := by rw [h3]; omega
    exact_mod_cast this
  have hinv : 1/A < ε/3 := by
    have h3 : 3/ε < n := by
      have h5 := Nat.le_ceil (3/ε)
      have h6 : (⌈3/ε⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (show ⌈3/ε⌉₊ + 1 ≤ n by omega)
      linarith
    rw [div_lt_iff₀ hApos]
    have := (div_lt_iff₀ hε).mp h3
    nlinarith
  rw [show (A + B - 1) / A - 2 = (B - A - 1) / A by field_simp; ring, abs_div, abs_of_pos hApos,
    div_lt_iff₀ hApos]
  have hρd : 0 ≤ ρ^d := pow_nonneg hρ0 _
  have : ((n:ℝ)+1) * (2*(A*ρ^d)) ≤ A * (8*q*((d:ℝ)+3)*ρ^d) := by
    have hAρ : 0 ≤ A * ρ^d := mul_nonneg hApos.le hρd
    nlinarith
  have h1A : 1 < ε/3 * A := (div_lt_iff₀ hApos).mp hinv
  have h4A : 4/q * A < ε/3 * A := mul_lt_mul_of_pos_right h4q hApos
  nlinarith

end OMA.A280352Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280352.main :=
  OMA.A280352Proof.main_thm
