import OMAStatements.S_mo_212062
import Mathlib

namespace OMA.W212062

def T (n j : ℕ) : ℕ := (n / j).descFactorial j

def a (n : ℕ) : ℕ := n + ∑ j ∈ Finset.range (n + 1), T n j

theorem sum_ext (n J : ℕ) (hJ : n + 1 ≤ J) :
    ∑ j ∈ Finset.range J, T n j = ∑ j ∈ Finset.range (n + 1), T n j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    unfold T
    rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)

theorem df_mod (p s m : ℕ) : ∀ j : ℕ,
    (m + p * s).descFactorial j ≡ m.descFactorial j [MOD p] := by
  intro j
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    by_cases hmj : j ≤ m
    · have h1 : m + p * s - j = (m - j) + p * s := by omega
      rw [h1]
      apply Nat.ModEq.mul _ ih
      unfold Nat.ModEq
      exact Nat.add_mul_mod_self_left _ _ _
    · have h0 : m.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0, mul_zero]
      rw [h0] at ih
      have := Nat.ModEq.mul_left (m + p * s - j) ih
      simpa using this

theorem a_mono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold a
  have h1 : ∑ j ∈ Finset.range (n + 1), T n j ≤ ∑ j ∈ Finset.range (n + 1), T (n + 1) j := by
    apply Finset.sum_le_sum
    intro j _
    unfold T
    apply Nat.descFactorial_le
    exact Nat.div_le_div_right (by omega)
  have h2 : ∑ j ∈ Finset.range (n + 1), T (n + 1) j ≤
      ∑ j ∈ Finset.range (n + 1 + 1), T (n + 1) j := by
    apply Finset.sum_le_sum_of_subset
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  omega

theorem a_periodic (p : ℕ) (hp : p.Prime) (n : ℕ) :
    a (n + p * p.factorial) ≡ a n [MOD p] := by
  have hp0 : 0 < p := hp.pos
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  rw [← sum_ext n (n + p * p.factorial + 1) (by omega)]
  push_cast
  have hpz : ((p * p.factorial : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Dvd.intro _ rfl
  push_cast at hpz
  rw [hpz, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [ZMod.natCast_eq_natCast_iff]
  unfold T
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp [Nat.ModEq]
  by_cases hjp : j < p
  · have hdvd : j ∣ p.factorial := Nat.dvd_factorial hj hjp.le
    obtain ⟨q, hq⟩ := hdvd
    have h1 : (n + p * p.factorial) / j = n / j + p * q := by
      rw [hq]
      have : n + p * (j * q) = n + j * (p * q) := by ring
      rw [this, Nat.add_mul_div_left _ _ hj]
    rw [h1]
    exact df_mod p q (n / j) j
  · push Not at hjp
    have hdv : ∀ m : ℕ, p ∣ m.descFactorial j := fun m =>
      (Nat.dvd_factorial hp0 hjp).trans (Nat.factorial_dvd_descFactorial m j)
    exact (Nat.modEq_zero_iff_dvd.mpr (hdv _)).trans (Nat.modEq_zero_iff_dvd.mpr (hdv _)).symm

theorem a_lower (k : ℕ) (hk : 1 ≤ k) : ∀ n : ℕ, (k + 1) * (2 * (k + 1) + (2 * (k + 1)) ^ k) ≤ n →
    n ^ k < a n := by
  intro n hn
  obtain ⟨c, hc⟩ : ∃ c, c = k + 1 := ⟨_, rfl⟩
  rw [← hc] at hn
  have hc0 : 0 < c := by omega
  have hcn : c ≤ n := by
    have : 1 ≤ 2 * c + (2 * c) ^ k := by omega
    nlinarith
  have hterm : T n c ≤ a n := by
    unfold a
    have : T n c ≤ ∑ j ∈ Finset.range (n + 1), T n j :=
      Finset.single_le_sum (f := T n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  have hm : 2 * c + (2 * c) ^ k ≤ n / c := by
    rw [Nat.le_div_iff_mul_le hc0]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = n / c + 1 - c := ⟨_, rfl⟩
  have hr1 : c ≤ r := by
    have : 1 ≤ (2 * c) ^ k := Nat.one_le_pow _ _ (by omega)
    generalize (2 * c) ^ k = P at this hm
    rw [hr]; omega
  have hr2 : (2 * c) ^ k ≤ r := by
    generalize (2 * c) ^ k = P at hm ⊢
    rw [hr]; omega
  have hlow : r ^ c ≤ T n c := by rw [hr]; exact Nat.pow_sub_le_descFactorial _ _
  have hnlt : n < 2 * c * r := by
    have := Nat.lt_div_mul_add (a := n) hc0
    have h3 : n / c + 1 = r + c := by omega
    nlinarith
  have hk0 : k ≠ 0 := by omega
  have h4 : n ^ k < (2 * c * r) ^ k := Nat.pow_lt_pow_left hnlt hk0
  have h5 : (2 * c * r) ^ k ≤ r ^ c := by
    calc (2 * c * r) ^ k = (2 * c) ^ k * r ^ k := mul_pow _ _ _
      _ ≤ r * r ^ k := Nat.mul_le_mul_right _ hr2
      _ = r ^ c := by rw [hc, pow_succ']
  omega

theorem a_upper (n : ℕ) (hn : 1 ≤ n) : a n ≤ (n + 1) ^ (Nat.sqrt n + 2) := by
  set s := Nat.sqrt n
  have hT : ∀ j ∈ Finset.range (n + 1), T n j ≤ n ^ s := by
    intro j _
    unfold T
    by_cases h : n / j < j
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; exact Nat.zero_le _
    · push Not at h
      have hj0 : 0 < j ∨ j = 0 := by omega
      rcases hj0 with hj0 | hj0
      · have hjj : j * j ≤ n := (Nat.le_div_iff_mul_le hj0).mp h
        have hjs : j ≤ s := Nat.le_sqrt.mpr hjj
        calc (n / j).descFactorial j ≤ (n / j) ^ j := Nat.descFactorial_le_pow _ _
          _ ≤ n ^ j := Nat.pow_le_pow_left (Nat.div_le_self _ _) _
          _ ≤ n ^ s := Nat.pow_le_pow_right hn hjs
      · subst hj0; simp; exact Nat.one_le_pow _ _ hn
  have hsum : ∑ j ∈ Finset.range (n + 1), T n j ≤ (n + 1) * n ^ s := by
    have := Finset.sum_le_card_nsmul _ _ _ hT
    simpa using this
  have h1 : n ^ s ≤ (n + 1) ^ s := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (n + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  unfold a
  rw [pow_succ, pow_succ]
  set X := (n + 1) ^ s
  have h3 : (n + 1) * n ^ s ≤ (n + 1) * X := Nat.mul_le_mul_left _ h1
  have h4 : n + 1 ≤ (n + 1) * X := by nlinarith
  have h5 : 2 * ((n + 1) * X) ≤ X * (n + 1) * (n + 1) := by nlinarith
  omega

end OMA.W212062

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  refine ⟨OMA.W212062.a, OMA.W212062.a_mono, ?_, ?_, ?_⟩
  · intro k
    rw [Filter.eventually_atTop]
    refine ⟨max 1 ((k + 2) * (2 * (k + 2) + (2 * (k + 2)) ^ (k + 1))), ?_⟩
    intro n hn
    have h := OMA.W212062.a_lower (k + 1) (by omega) n (le_of_max_le_right hn)
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    calc n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn1 (by omega)
      _ < _ := h
  · intro ε hε
    set r : ℝ := 1 + ε with hr
    have hr1 : 1 < r := by linarith
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 hr1
    have hev : ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ 3 / r ^ s < 1 / 8 :=
      ht (Iio_mem_nhds (by norm_num))
    obtain ⟨S0, hS0⟩ := Filter.eventually_atTop.mp hev
    rw [Filter.eventually_atTop]
    refine ⟨(max S0 4) ^ 2, ?_⟩
    intro n hn
    set s := Nat.sqrt n with hs
    have hs4 : max S0 4 ≤ s := by
      rw [hs, Nat.le_sqrt]; nlinarith
    have hsS : S0 ≤ s := le_of_max_le_left hs4
    have hs4' : 4 ≤ s := le_of_max_le_right hs4
    have h16 : 16 ≤ (max S0 4) ^ 2 := by nlinarith [le_max_right S0 4]
    have hn1 : 1 ≤ n := by omega
    have hup := OMA.W212062.a_upper n hn1
    have hn2 : n + 1 ≤ (s + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      rw [← hs] at this; nlinarith
    have hss : s * s ≤ n := Nat.sqrt_le n
    -- natural number bound
    have hA : OMA.W212062.a n ≤ ((s + 1) ^ 3) ^ s := by
      calc OMA.W212062.a n ≤ (n + 1) ^ (s + 2) := hup
        _ ≤ ((s + 1) ^ 2) ^ (s + 2) := Nat.pow_le_pow_left hn2 _
        _ = (s + 1) ^ (2 * s + 4) := by rw [← pow_mul]; ring_nf
        _ ≤ (s + 1) ^ (3 * s) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = ((s + 1) ^ 3) ^ s := by rw [← pow_mul]
    have hkey := hS0 s hsS
    have hrs : 0 < r ^ s := by positivity
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hb : ((s : ℝ) + 1) ^ 3 < r ^ s := by
      rw [div_lt_iff₀ hrs] at hkey
      have : ((s : ℝ) + 1) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
        have : (s : ℝ) + 1 ≤ 2 * s := by linarith
        calc ((s : ℝ) + 1) ^ 3 ≤ (2 * (s : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) this 3
          _ = 8 * (s : ℝ) ^ 3 := by ring
      linarith
    have hs0 : s ≠ 0 := by omega
    have hc : (((s : ℝ) + 1) ^ 3) ^ s < (r ^ s) ^ s :=
      pow_lt_pow_left₀ hb (by positivity) hs0
    have hd : (r ^ s) ^ s ≤ r ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr1.le hss
    have hA' : (OMA.W212062.a n : ℝ) ≤ (((s : ℝ) + 1) ^ 3) ^ s := by exact_mod_cast hA
    linarith
  · refine ⟨0, ?_⟩
    intro p _ hp
    exact ⟨p * p.factorial, Nat.mul_pos hp.pos (Nat.factorial_pos p),
      OMA.W212062.a_periodic p hp⟩
