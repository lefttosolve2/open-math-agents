import OMAStatements.S_oeis_a265108

-- Problem: A265108
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): with S(k) the running digit total and D(k) the digit count of b(k),
-- Q = S^2 - 2 D b changes by D'^2 - 2(D'-D) b per step, so Q(k) <= 1 + k D^2 and
-- 9 Q(k) + 2*10^D >= 20. At the last d-digit index m(d), T(d) = S(m(d)) therefore satisfies
-- T(d) / sqrt(d 10^d) -> sqrt 2, and (d+1) a(d+1) = T(d+1) - T(d) exactly, which gives
-- a(n+1)/a(n) -> (10 sqrt2 - sqrt20) / (sqrt20 - sqrt2) = sqrt 10.

open Finset Filter Topology

namespace OMA.Oeis_a265108Proof
open OMA.S_oeis_a265108

def S (n : ℕ) : ℕ := (step^[n] (0, 1)).2
def D (x : ℕ) : ℕ := Nat.log 10 x + 1

lemma b_succ (k : ℕ) : b (k + 1) = b k + S k := by
  simp only [b, S, Function.iterate_succ_apply', step]

lemma S_succ (k : ℕ) : S (k + 1) = S k + D (b (k + 1)) := by
  simp only [b, S, D, Function.iterate_succ_apply', step]

lemma b_zero : b 0 = 0 := rfl
lemma S_zero : S 0 = 1 := rfl

lemma k_le_S (k : ℕ) : k + 1 ≤ S k := by
  induction k with
  | zero => simp [S_zero]
  | succ k ih => rw [S_succ]; unfold D; omega

lemma b_strictMono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro k; rw [b_succ]; have := k_le_S k; omega

lemma k_le_b (k : ℕ) : k ≤ b k := b_strictMono.le_apply

lemma D_mono {k l : ℕ} (h : k ≤ l) : D (b k) ≤ D (b l) := by
  unfold D
  have := Nat.log_mono_right (b := 10) (b_strictMono.monotone h)
  omega

lemma b_lt_pow (k : ℕ) : b k < 10 ^ D (b k) := Nat.lt_pow_succ_log_self (by norm_num) _

noncomputable def Q (k : ℕ) : ℤ := (S k : ℤ) ^ 2 - 2 * (D (b k) : ℤ) * (b k : ℤ)

lemma Q_succ (k : ℕ) : Q (k + 1) = Q k + (D (b (k + 1)) : ℤ) ^ 2
    - 2 * ((D (b (k + 1)) : ℤ) - (D (b k) : ℤ)) * (b k : ℤ) := by
  unfold Q; rw [S_succ, b_succ k]; push_cast; rw [← b_succ k]; ring

lemma Q_upper (k : ℕ) : Q k ≤ 1 + (k : ℤ) * (D (b k) : ℤ) ^ 2 := by
  induction k with
  | zero => simp [Q, S_zero, b_zero]
  | succ k ih =>
    rw [Q_succ]
    have h1 : (D (b k) : ℤ) ≤ D (b (k + 1)) := by exact_mod_cast D_mono (Nat.le_succ k)
    have h0 : (0 : ℤ) ≤ D (b k) := by positivity
    have hb : (0 : ℤ) ≤ b k := by positivity
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb, mul_le_mul h1 h1 h0 (by linarith)]

lemma Q_lower (k : ℕ) : 20 ≤ 9 * Q k + 2 * (10 : ℤ) ^ D (b k) := by
  induction k with
  | zero => simp [Q, S_zero, b_zero, D]
  | succ k ih =>
    rw [Q_succ]
    obtain ⟨e, he⟩ : ∃ e, D (b (k + 1)) = D (b k) + e :=
      ⟨D (b (k + 1)) - D (b k), by have := D_mono (k := k) (l := k + 1) (by omega); omega⟩
    rw [he]
    have hbl : (b k : ℤ) ≤ 10 ^ D (b k) := by exact_mod_cast (b_lt_pow k).le
    have hpow : (1 : ℤ) + 9 * e ≤ 10 ^ e := by
      have := one_add_mul_le_pow (a := (9 : ℤ)) (by norm_num) e
      norm_num at this ⊢; linarith
    have hP : (0 : ℤ) ≤ 10 ^ D (b k) := by positivity
    push_cast
    rw [pow_add]
    have he0 : (0 : ℤ) ≤ e := by positivity
    nlinarith [mul_nonneg hP (by linarith : (0 : ℤ) ≤ 10 ^ e - 1 - 9 * e),
      mul_nonneg he0 (by linarith : (0 : ℤ) ≤ 10 ^ D (b k) - b k),
      sq_nonneg ((D (b k) : ℤ) + e)]

lemma exN (d : ℕ) : ∃ k, 10 ^ d ≤ b k := ⟨10 ^ d, k_le_b _⟩

noncomputable def N (d : ℕ) : ℕ := Nat.find (exN d)

lemma N_spec (d : ℕ) : 10 ^ d ≤ b (N d) := Nat.find_spec (exN d)
lemma lt_N {d k : ℕ} : k < N d ↔ b k < 10 ^ d := by
  constructor
  · intro h; have := Nat.find_min (exN d) h; omega
  · intro h; by_contra h'; push Not at h'
    have := b_strictMono.monotone h'; have := N_spec d; omega

lemma N_pos (d : ℕ) : 1 ≤ N d := by
  have : 0 < N d := lt_N.mpr (by rw [b_zero]; positivity)
  omega

lemma N_mono {d e : ℕ} (h : d ≤ e) : N d ≤ N e := by
  by_contra h'; push Not at h'
  have := lt_N.mp h'
  have := N_spec e
  have : 10 ^ d ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) h
  omega

lemma a_eq (d : ℕ) (hd : 1 ≤ d) : a (d + 1) = N (d + 1) - N d := by
  have : {k : ℕ | Nat.log 10 (b k) + 1 = d + 1} = ↑(Finset.Ico (N d) (N (d + 1))) := by
    ext k
    simp only [Set.mem_setOf_eq, coe_Ico, Set.mem_Ico]
    rw [add_left_inj, Nat.log_eq_iff (Or.inl (by omega)), lt_N]
    have := @lt_N d k
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra h; push Not at h; have := this.mp h; omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra h; push Not at h; have := this.mpr h; omega, h2⟩
  rw [a, this, Set.ncard_coe_finset, Nat.card_Ico]

noncomputable def Tt (d : ℕ) : ℕ := S (N d - 1)

lemma D_eq {d k : ℕ} (h1 : N d ≤ k) (h2 : k < N (d + 1)) (hd : 1 ≤ d) : D (b k) = d + 1 := by
  unfold D
  rw [add_left_inj, Nat.log_eq_iff (Or.inl (by omega))]
  rw [lt_N] at h2
  constructor
  · by_contra h; push Not at h; have := lt_N.mpr h; omega
  · exact h2

lemma Tt_succ (d : ℕ) (hd : 1 ≤ d) : Tt (d + 1) = Tt d + (d + 1) * (N (d + 1) - N d) := by
  have hN := N_pos d
  have hmono := N_mono (by omega : d ≤ d + 1)
  have key : ∀ j, j ≤ N (d + 1) - N d → S (N d - 1 + j) = S (N d - 1) + (d + 1) * j := by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      rw [show N d - 1 + (j + 1) = (N d - 1 + j) + 1 by omega, S_succ, ih (by omega),
        show N d - 1 + j + 1 = N d + j by omega, D_eq (by omega) (by omega) hd]
      ring
  unfold Tt
  rw [← key _ le_rfl]
  congr 1
  have := N_pos (d + 1)
  omega

lemma at_m (d : ℕ) (hd : 1 ≤ d) :
    b (N d - 1) < 10 ^ d ∧ 10 ^ d ≤ b (N d - 1) + S (N d - 1) ∧ D (b (N d - 1)) ≤ d ∧ 1 ≤ D (b (N d - 1)) := by
  have hN := N_pos d
  have h1 : b (N d - 1) < 10 ^ d := lt_N.mp (by omega)
  refine ⟨h1, ?_, ?_, by unfold D; omega⟩
  · rw [← b_succ, show N d - 1 + 1 = N d by omega]; exact N_spec d
  · unfold D
    rcases Nat.eq_zero_or_pos (b (N d - 1)) with h | h
    · rw [h]; simp; omega
    · have := Nat.log_lt_of_lt_pow (b := 10) h.ne' h1
      omega

noncomputable def Y (d : ℕ) : ℝ := Real.sqrt 10 ^ d

lemma Y_sq (d : ℕ) : Y d ^ 2 = (10 : ℝ) ^ d := by
  rw [Y, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma Y_pos (d : ℕ) : 0 < Y d := by unfold Y; positivity

lemma upperT (d : ℕ) (hd : 1 ≤ d) :
    (Tt d : ℝ) ≤ Real.sqrt 2 * Real.sqrt d * Y d + 2 * (d : ℝ) ^ 2 * Real.sqrt d := by
  obtain ⟨h1, h2, h3, h4⟩ := at_m d hd
  have hQ := Q_upper (N d - 1)
  have hk := k_le_S (N d - 1)
  unfold Q at hQ
  set m := N d - 1
  have hs : (S m : ℝ) ^ 2 ≤ 2 * d * (10 : ℝ) ^ d + 1 + (S m : ℝ) * (d : ℝ) ^ 2 := by
    have hQ' : ((S m : ℤ) : ℝ) ^ 2 - 2 * ((D (b m) : ℤ) : ℝ) * ((b m : ℤ) : ℝ) ≤
        1 + ((m : ℤ) : ℝ) * ((D (b m) : ℤ) : ℝ) ^ 2 := by exact_mod_cast hQ
    push_cast at hQ'
    have e1 : (D (b m) : ℝ) ≤ d := by exact_mod_cast h3
    have e2 : (1 : ℝ) ≤ D (b m) := by exact_mod_cast h4
    have e3 : (b m : ℝ) ≤ (10 : ℝ) ^ d := by exact_mod_cast h1.le
    have e4 : (m : ℝ) ≤ S m := by have : m ≤ S m := by omega
                                  exact_mod_cast this
    have e5 : (0 : ℝ) ≤ b m := by positivity
    nlinarith [mul_le_mul e1 e3 e5 (by linarith), mul_le_mul e4 (pow_le_pow_left₀ (by linarith) e1 2)
      (by positivity) (by positivity)]
  rw [← Y_sq] at hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hY := Y_pos d
  have hs2p : 0 < Real.sqrt 2 := by positivity
  unfold Tt
  set s := (S m : ℝ)
  set R := Real.sqrt 2 * Real.sqrt d * Y d + 2 * (d : ℝ) ^ 2 * Real.sqrt d
  by_contra hc
  push Not at hc
  have hA : 0 ≤ Real.sqrt 2 * Real.sqrt d * Y d := by positivity
  have hR1 : Real.sqrt 2 * Real.sqrt d * Y d + (d : ℝ) ^ 2 ≤ R - (d : ℝ) ^ 2 := by
    have : 2 * (d : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 * Real.sqrt d := by nlinarith
    linarith
  have hsq : (Real.sqrt 2 * Real.sqrt d * Y d) ^ 2 = 2 * d * Y d ^ 2 := by
    rw [mul_pow, mul_pow, hs2, hsd2]
  have hB : 0 ≤ R - (d : ℝ) ^ 2 := by nlinarith
  have : R * (R - (d : ℝ) ^ 2) < s * (s - (d : ℝ) ^ 2) := by
    apply mul_lt_mul'' hc (by linarith) (by nlinarith) hB
  have hdd : 0 ≤ (d : ℝ) ^ 2 := by positivity
  have hR0 : Real.sqrt 2 * Real.sqrt d * Y d + (d : ℝ) ^ 2 ≤ R := by linarith
  have h5 : (Real.sqrt 2 * Real.sqrt d * Y d + (d : ℝ) ^ 2) * (Real.sqrt 2 * Real.sqrt d * Y d + (d : ℝ) ^ 2)
      ≤ R * (R - (d : ℝ) ^ 2) := mul_le_mul hR0 hR1 (by positivity) (by linarith)
  have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  nlinarith

lemma lowerT (d : ℕ) (hd : 1 ≤ d) (hb : 10 ^ (d - 1) ≤ b (N d - 1)) :
    Real.sqrt 2 * Real.sqrt d * (1 - 1 / (9 * d)) * Y d ≤ (Tt d : ℝ) + d := by
  obtain ⟨h1, h2, h3, h4⟩ := at_m d hd
  have hDd : D (b (N d - 1)) = d := by
    apply le_antisymm h3
    unfold D
    have := Nat.le_log_of_pow_le (b := 10) (by norm_num) hb
    omega
  have hQ := Q_lower (N d - 1)
  unfold Q at hQ
  rw [hDd] at hQ
  set m := N d - 1
  have hQ' : (20 : ℝ) ≤ 9 * ((S m : ℝ) ^ 2 - 2 * d * (b m : ℝ)) + 2 * (10 : ℝ) ^ d := by
    exact_mod_cast hQ
  have e2 : (10 : ℝ) ^ d ≤ b m + S m := by exact_mod_cast h2
  rw [← Y_sq] at hQ' e2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hY := Y_pos d
  unfold Tt
  set s := (S m : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hc0 : 0 ≤ 1 - 1 / (9 * (d : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hc1 : 1 - 1 / (9 * (d : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (9 * (d : ℝ)) := by positivity
    linarith
  set c := 1 - 1 / (9 * (d : ℝ))
  have hcd : 2 * d * c = 2 * d - 2 / 9 := by
    simp only [c]; field_simp
  set L := Real.sqrt 2 * Real.sqrt d * c * Y d
  have hL0 : 0 ≤ L := by positivity
  have hL2 : L ^ 2 = 2 * d * c ^ 2 * Y d ^ 2 := by
    simp only [L]; rw [mul_pow, mul_pow, mul_pow, hs2, hsd2]
  have hL3 : L ^ 2 ≤ (2 * d - 2 / 9) * Y d ^ 2 := by
    rw [hL2, ← hcd]
    have : c ^ 2 ≤ c := by nlinarith
    have : 0 ≤ 2 * (d : ℝ) * Y d ^ 2 := by positivity
    nlinarith
  have hsd : (2 * d - 2 / 9) * Y d ^ 2 ≤ (s + d) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (s + d - L)]

lemma one_lt_sqrt10 : 1 < Real.sqrt 10 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma tend_pow (k : ℕ) : Tendsto (fun d : ℕ => (d : ℝ) ^ k / Y d) atTop (𝓝 0) := by
  simpa [Y] using tendsto_pow_const_div_const_pow_of_one_lt k one_lt_sqrt10

lemma ev_hb : ∀ᶠ d : ℕ in atTop, 10 ^ (d - 1) ≤ b (N d - 1) := by
  have h := (tend_pow 3).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 5 by norm_num))
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  obtain ⟨h1, h2, h3, h4⟩ := at_m d hd1
  have hU := upperT d hd1
  have hY := Y_pos d
  rw [div_lt_iff₀ hY] at hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hsd : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  -- R ≤ 4 d^3 Y
  have hY1 : 1 ≤ Y d := by unfold Y; exact one_le_pow₀ one_lt_sqrt10.le
  have hR : Real.sqrt 2 * Real.sqrt d * Y d + 2 * (d : ℝ) ^ 2 * Real.sqrt d ≤ 4 * (d : ℝ) ^ 3 * Y d := by
    have e1 : Real.sqrt 2 * Real.sqrt d ≤ 2 * d := mul_le_mul hs2 hsd hsd0 (by norm_num)
    have e2 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have e3 : 2 * (d : ℝ) ^ 2 * Real.sqrt d ≤ 2 * (d : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hS : (S (N d - 1) : ℝ) ≤ 4 * (d : ℝ) ^ 3 * Y d := by unfold Tt at hU; linarith
  have h2' : (10 : ℝ) ^ d ≤ b (N d - 1) + S (N d - 1) := by exact_mod_cast h2
  rw [← Y_sq] at h2'
  have key : Y d ^ 2 / 10 ≤ b (N d - 1) := by nlinarith
  have e : (10 : ℝ) ^ d = 10 ^ (d - 1) * 10 := by rw [← pow_succ]; congr 1; omega
  rw [Y_sq, e] at key
  have key2 : (((10 ^ (d - 1) : ℕ)) : ℝ) ≤ (b (N d - 1) : ℝ) := by push_cast; linarith
  exact_mod_cast key2

noncomputable def w (d : ℕ) : ℝ := (Tt d : ℝ) / (Real.sqrt d * Y d)

lemma w_tendsto : Tendsto w atTop (𝓝 (Real.sqrt 2)) := by
  have hlo : Tendsto (fun d : ℕ => Real.sqrt 2 * (1 - 1 / (9 * (d : ℝ))) - (d : ℝ) ^ 2 / Y d) atTop
      (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun d : ℕ => 1 / (9 * (d : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (9 : ℝ)
      rw [zero_div] at this
      refine this.congr (fun d => ?_)
      rw [div_div, mul_comm]
    have := ((h1.const_sub 1).const_mul (Real.sqrt 2)).sub (tend_pow 2)
    simpa using this
  have hhi : Tendsto (fun d : ℕ => Real.sqrt 2 + 2 * ((d : ℝ) ^ 2 / Y d)) atTop (𝓝 (Real.sqrt 2)) := by
    simpa using (tend_pow 2).const_mul 2 |>.const_add (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [ev_hb, eventually_ge_atTop 1] with d hb hd
    have hL := lowerT d hd hb
    have hY := Y_pos d
    have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsd : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hdr
    have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
    unfold w
    rw [le_div_iff₀ (by positivity)]
    have : (d : ℝ) ^ 2 / Y d * (Real.sqrt d * Y d) = (d : ℝ) ^ 2 * Real.sqrt d := by
      field_simp
    rw [sub_mul, this]
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 * Real.sqrt d := by nlinarith
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hU := upperT d hd
    have hY := Y_pos d
    have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsd : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hdr
    unfold w
    rw [div_le_iff₀ (by positivity)]
    have : (Real.sqrt 2 + 2 * ((d : ℝ) ^ 2 / Y d)) * (Real.sqrt d * Y d) =
        Real.sqrt 2 * Real.sqrt d * Y d + 2 * (d : ℝ) ^ 2 * Real.sqrt d := by
      field_simp
    linarith

lemma Y_succ (n : ℕ) : Y (n + 1) = Y n * Real.sqrt 10 := by unfold Y; rw [pow_succ]

lemma Tt_w (k : ℕ) (hk : 1 ≤ k) : (Tt k : ℝ) = w k * (Real.sqrt k * Y k) := by
  have : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have := Y_pos k
  unfold w; field_simp

theorem final : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (𝓝 (Real.sqrt 10)) := by
  set r1 : ℕ → ℝ := fun n => Real.sqrt (((n : ℝ) + 1) / n)
  set r2 : ℕ → ℝ := fun n => Real.sqrt (((n - 1 : ℕ) : ℝ) / n)
  have hr1 : Tendsto r1 atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
      field_simp
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this; exact this
  have hr2 : Tendsto r2 atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ)) / n) atTop (𝓝 1) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
      rw [Nat.cast_sub hn]; field_simp; push_cast; ring
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this; exact this
  have hw1 : Tendsto (fun n : ℕ => w (n + 1)) atTop (𝓝 (Real.sqrt 2)) :=
    w_tendsto.comp (tendsto_add_atTop_nat 1)
  have hw0 : Tendsto (fun n : ℕ => w (n - 1)) atTop (𝓝 (Real.sqrt 2)) :=
    w_tendsto.comp (tendsto_sub_atTop_nat 1)
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h10 : 1 < Real.sqrt 10 := one_lt_sqrt10
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hden : Real.sqrt 2 - Real.sqrt 2 * 1 / Real.sqrt 10 ≠ 0 := by
    have : Real.sqrt 2 * 1 / Real.sqrt 10 < Real.sqrt 2 := by
      rw [mul_one, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hE := hq.mul (((hw1.mul hr1).mul_const (Real.sqrt 10)).sub w_tendsto |>.div
    (w_tendsto.sub ((hw0.mul hr2).div_const (Real.sqrt 10))) hden)
  have hval : 1 * ((Real.sqrt 2 * 1 * Real.sqrt 10 - Real.sqrt 2) /
      (Real.sqrt 2 - Real.sqrt 2 * 1 / Real.sqrt 10)) = Real.sqrt 10 := by
    rw [one_mul, div_eq_iff hden]
    have : Real.sqrt 10 ≠ 0 := by positivity
    field_simp
  rw [hval] at hE
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Pi.div_apply]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hn1r : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hsn1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1r
  have hsn2 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hY := Y_pos n
  have hY0 := Y_pos (n - 1)
  have hs10 : 0 < Real.sqrt 10 := by positivity
  have hYn : Y n = Y (n - 1) * Real.sqrt 10 := by
    rw [← Y_succ]; congr 1; omega
  -- a values
  have ha1 : ((n : ℝ) + 1) * (a (n + 1) : ℝ) = (Tt (n + 1) : ℝ) - Tt n := by
    have hm : N n ≤ N (n + 1) := N_mono (by omega)
    rw [a_eq n (by omega), Tt_succ n (by omega)]
    push_cast [Nat.cast_sub hm]; ring
  have ha0 : (n : ℝ) * (a n : ℝ) = (Tt n : ℝ) - Tt (n - 1) := by
    have e := Tt_succ (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at e
    have e2 := a_eq (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at e2
    have hm : N (n - 1) ≤ N n := N_mono (by omega)
    rw [e2, e]
    push_cast [Nat.cast_sub hm]; ring
  have eA : (a (n + 1) : ℝ) = ((Tt (n + 1) : ℝ) - Tt n) / ((n : ℝ) + 1) := by
    rw [← ha1]; field_simp
  have eB : (a n : ℝ) = ((Tt n : ℝ) - Tt (n - 1)) / n := by
    rw [← ha0]; field_simp
  rw [eA, eB, Tt_w (n + 1) (by omega), Tt_w n (by omega), Tt_w (n - 1) (by omega)]
  simp only [r1, r2]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Y_succ, hYn]
  push_cast
  field_simp


end OMA.Oeis_a265108Proof

open OMA.Oeis_a265108Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a265108.main := final
