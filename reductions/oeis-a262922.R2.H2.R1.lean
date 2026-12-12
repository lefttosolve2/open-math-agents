import OMAReductions.R_oeis_a262922_R2

/-!
For a fixed offset and period, extrapolate the affine lanes to modulus one.
The signed value at modulus zero cannot vanish. This leaves four possible
ordinary seeds at modulus one. Every later pair is computed deterministically.
The finite tests include closure, an actual flat class, and the fixed-gcd
congruences. Odd offsets have odd initial denominator. Before a reset, disjoint dyadic
windows sieve its numerator. A strict potential bound and a backward interval
certificate exclude the origin reset for every offset at least four.
For a dyadic modulus d dividing the accumulated product, the congruence
d ∣ p+qU implies d ∣ uq+wp whenever d ∣ u-wU. For u positive and w
nonnegative this gives d ≤ (u+6w)q. Two exact integer calculations using
this certificate exclude q ≤ 10^1000 for all odd offsets from 5 through 999.
A companion proof gives a denominator gap at every fixed offset, including
even offsets. The written argument, executable replay and local Lean lemmas
are available at the pinned research revision:
https://github.com/ipt01titus/open-math-agents/tree/2e2d0de663100f5701237490ad880cb15cdbcbff/research/a262922-denominator-gaps

Bounding every slope denominator by the period instead gives T > 10^1000
at all offsets using two finite computations. A separate written argument
uses the final R-6 fixed divisions to give superexponential growth of the
minimum possible period as the offset increases. Both verifiers and the
precise status of the terminal-product formalization are recorded here:
https://github.com/ipt01titus/open-math-agents/tree/ade4a0e00adaa1461efd24cb2940ac2d3a8866d7/research/a262922-terminal-divisions

Credit: @ipt01titus.
-/
namespace OMA.R_oeis_a262922_R2_H2_R1
open OMA.S_oeis_a262922 A262922

-- Growth estimates from the merged reductions R1 and R2.
private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl <;> omega

private theorem progression_slope_bound {R u T N z : ℕ} (hz : N ≤ z)
    (hqp : ∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n =
      2 * sequence R u (n + T)) :
    sequence R u (z + T) - sequence R u z ≤ 6 * T := by
  let s := sequence R u (z + T) - sequence R u z
  change s ≤ 6 * T
  by_contra! hx
  let k := u + 6 * (z + R + 6) + 1
  have hlo := Nat.mul_le_mul_left k (show 6 * T + 1 ≤ s by omega)
  have hup := growth R u (z + k * T)
  rw [affine_of_second_differences hqp hz k] at hup
  change sequence R u z + k * s ≤ _ at hup
  dsimp [k] at hlo hup
  nlinarith only [hlo, hup, Nat.zero_le (sequence R u z)]

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

-- Signed edge adapted to modulus zero from @teamwong111, PR 221451.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221451
private theorem signed_affine_edge {a b c d m T K R : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < K*T+m) (hT : 0 < T)
    (h : ∀ k : ℕ,
      c + k * d = if (a + k * b).gcd (K * T + m + k * T) = 1 then
        a + k * b + (K * T + m + k * T) + R
      else (a + k * b) / (a + k * b).gcd (K * T + m + k * T)) :
    let A := (a : ℤ) - (K : ℤ)*b
    let C := (c : ℤ) - (K : ℤ)*d
    (A*T = (b : ℤ)*m ∧ d = 0 ∧ 0 < C ∧ C*(b.gcd T : ℤ) = b ∧ C ≤ b) ∨
    (A*T ≠ (b : ℤ)*m ∧ ∃ g : ℕ, 0 < g ∧
      (∀ i : ℤ, (A+i*b).gcd ((m : ℤ)+i*T) = g) ∧
      ((g = 1 ∧ d = b+T ∧ C = A+m+R) ∨
       (2 ≤ g ∧ d*g = b ∧ C*g = A))) := by
  dsimp only
  have det : ((a : ℤ) - (K : ℤ)*b)*T = (b : ℤ)*m ↔
      T*a = b*(K*T+m) := by
    constructor
    · intro he
      exact_mod_cast (show (T : ℤ)*a = (b : ℤ)*(K*T+m) by linear_combination he)
    · intro he
      zify at he
      linear_combination he
  have scaled (he : T*a = b*(K*T+m)) (k : ℕ) :
      T * (a+k*b).gcd (K*T+m+k*T) = b.gcd T * (K*T+m+k*T) := by
    have hx : T*(a+k*b) = b*(K*T+m+k*T) := by linear_combination he
    rw [← Nat.gcd_mul_left, hx, Nat.gcd_mul_right]
  rcases affine_lane_gcd_or_reset hc (by omega : 0 < K*T+m) h with ⟨g,hg⟩ | ⟨hb,hd,he⟩
  · right
    have hpos : 0 < g := by
      rw [← hg 0]
      exact Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨?_, g, hpos, ?_, ?_⟩
    · intro hprop
      have s0 := scaled (det.mp hprop) 0
      have s1 := scaled (det.mp hprop) 1
      rw [hg 0] at s0
      rw [hg 1] at s1
      have hcop := Nat.gcd_pos_of_pos_right b hT
      have hgap := Nat.mul_pos hcop hT
      simp only [zero_mul, add_zero, one_mul, Nat.mul_add] at s0 s1
      omega
    · intro i
      have hi := fixed_gcd_int hpos hg (i-(K : ℤ))
      push_cast at hi
      convert hi using 2 <;> ring
    · by_cases hg1 : g = 1
      · have h0 := h 0
        have h1 := h 1
        rw [if_pos ((hg 0).trans hg1)] at h0
        rw [if_pos ((hg 1).trans hg1)] at h1
        simp at h0 h1
        have he : d = b + T := by omega
        refine Or.inl ⟨hg1, he, ?_⟩
        rw [he]
        push_cast
        have h₀ : (c : ℤ) = (a : ℤ) + (K * T + m) + R := by exact_mod_cast h0
        linarith
      · have mul (k : ℕ) : (c + k * d) * g = a + k * b := by
          have he := h k
          rw [if_neg (fun hk => hg1 ((hg k).symm.trans hk))] at he
          have hdvd : g ∣ a + k * b := hg k ▸ Nat.gcd_dvd_left _ _
          rw [he, ← hg k, hg k, Nat.div_mul_cancel hdvd]
        have h0 : c * g = a := by simpa using mul 0
        have h1 : (c + d) * g = a + b := by simpa using mul 1
        have he : d * g = b := by rw [Nat.add_mul, h0] at h1; omega
        refine Or.inr ⟨by omega, he, ?_⟩
        rw [sub_mul, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, h0, he]
  · left
    subst d
    let k := c+1
    let n := K*T+m+k*T
    let x := a+k*b
    let g := x.gcd n
    have hn : 0 < n := by dsimp [n]; omega
    have hk : c < x := by
      have hkb := Nat.le_mul_of_pos_right k hb
      dsimp [k,x] at *
      omega
    have hstep := h k
    change c+k*0 = (if g=1 then x+n+R else x/g) at hstep
    simp only [mul_zero, add_zero] at hstep
    have hg : g ≠ 1 := by intro hg; rw [if_pos hg] at hstep; omega
    rw [if_neg hg] at hstep
    have hx : c*g = x := by rw [hstep, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    have hxT : T*x = b*n := by dsimp [x,n]; linear_combination he
    have hs : T*g = b.gcd T * n := scaled he k
    have hcn : (c*(b.gcd T))*n = b*n := by
      calc _ = c*(T*g) := by rw [hs, Nat.mul_assoc]
           _ = T*(c*g) := by ring
           _ = _ := by rw [hx,hxT]
    have hcb : c*(b.gcd T) = b := Nat.eq_of_mul_eq_mul_right hn hcn
    have hle : c ≤ b := (Nat.le_mul_of_pos_right c (Nat.gcd_pos_of_pos_right b hT)).trans_eq hcb
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨det.mpr he, trivial, by exact_mod_cast hc, by exact_mod_cast hcb, by exact_mod_cast hle⟩

-- The dyadic parity mechanism follows @FelixDou's observations. The finite
-- closure below treats the small even denominators at every odd offset.
private theorem not_prop {v : ℤ} {x : ℚ} {m : ℕ}
    (hm : 0 < m) (large : m < x.den) : (v : ℚ) ≠ x*m := by
  intro eq
  have hx : x = (v : ℚ)/m := (eq_div_iff (by exact_mod_cast hm.ne' : (m:ℚ) ≠ 0)).2 eq.symm
  have dvd := Rat.den_dvd v (m : ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  rw [← hx] at dvd
  have := Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp dvd)
  omega

private theorem div_double {y x : ℚ} {g : ℕ} (h : y*g=x)
    (even : 2 ∣ x.den) (ge : 2 ∣ g) : 2*x.den ≤ y.den := by
  have dvd : x.den ∣ y.den := by simpa [←h] using Rat.mul_den_dvd y (g : ℚ)
  have ey := even.trans dvd
  have he := Rat.mul_den y (g : ℚ)
  rw [h] at he
  simp only [Rat.num_natCast, Rat.den_natCast, mul_one, Int.natAbs_mul, Int.natAbs_natCast] at he
  have two : 2 ∣ (y.num.natAbs*g).gcd y.den :=
    Nat.dvd_gcd (ge.trans (dvd_mul_left ..)) ey
  have pos := Nat.gcd_pos_of_pos_right (y.num.natAbs*g) y.den_pos
  have lo := Nat.le_of_dvd pos two
  have le := Nat.div_mul_le_self y.den ((y.num.natAbs*g).gcd y.den)
  rw [← he] at le
  exact (Nat.mul_le_mul_right x.den lo).trans (by simpa [Nat.mul_comm] using le)

private theorem next_dvd {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    {m : ℕ} (hm : 0 < m) (large : m < (s m).den) : (s m).den ∣ (s (m+1)).den := by
  have h := law m hm
  dsimp only at h
  rw [if_neg (not_prop hm large)] at h
  split at h
  · rw [h.2, Rat.add_ofNat_den]
  · simpa [← h.2] using Rat.mul_den_dvd (s (m+1)) (((b m).gcd (m : ℤ)) : ℚ)

private theorem carry {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (safe : j ≤ (s i).den) :
    (s i).den ∣ (s j).den := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj ih =>
    have hd := ih (by omega)
    have hl := Nat.le_of_dvd (s j).den_pos hd
    exact hd.trans (next_dvd law (by omega) (by omega))

private theorem even_gcd {z : ℤ} {m : ℕ} (hz : 2 ∣ z) (hm : 2 ∣ m) :
    2 ∣ z.gcd (m : ℤ) := Int.dvd_gcd hz (by exact_mod_cast hm)

private theorem even_cast_of_div {v w : ℤ} {g m : ℕ}
    (he : 2 ∣ v) (hm : m%2=1) (hg : g ∣ m) (hv : w*(g : ℤ)=v) : 2 ∣ w := by
  have odd : g%2=1 := by
    by_contra! h
    have d : 2 ∣ g := by omega
    have := d.trans hg
    omega
  have eq := congrArg (fun z : ℤ => z%2) hv
  change (w*(g : ℤ))%2=v%2 at eq
  rw [Int.mul_emod] at eq
  have hcast : (g : ℤ)%2=1 := by exact_mod_cast odd
  rw [hcast,mul_one, Int.emod_emod] at eq
  omega

private theorem forced_window {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (odd : R%2=1) {M k : ℕ} (hm : M=2^k) (hk : 0 < k)
    (large : M+2 < (s M).den) : ∃ i ≤ 2, 2 ∣ (b (M+i)).gcd ((M+i : ℕ) : ℤ) := by
  have mp : 0 < M := hm ▸ pow_pos (by decide) _
  have em : 2 ∣ M := hm ▸ dvd_pow_self 2 hk.ne'
  have allD (i : ℕ) (hi : i ≤ 3) : (s M).den ∣ (s (M+i)).den :=
    carry law mp (by omega) (by omega)
  have safe (i : ℕ) (hi : i ≤ 2) : M+i < (s (M+i)).den := by
    have := Nat.le_of_dvd (s (M+i)).den_pos (allD i (by omega)); omega
  by_cases h : 2 ∣ b M
  · exact ⟨0,by decide,by simpa using even_gcd h em⟩
  · have hnat : ¬ 2 ∣ (b M).natAbs := by
      intro hh
      exact h (Int.natCast_dvd.mpr hh)
    have cp : (b M).natAbs.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have g1 : (b M).gcd (M : ℤ) = 1 := by
      change (b M).natAbs.gcd ((M : ℤ).natAbs) = 1
      rw [Int.natAbs_natCast,hm]
      simpa [←hm] using cp.pow_right k
    have l := law M mp
    dsimp only at l
    rw [if_neg (not_prop mp (by omega)),if_pos g1] at l
    have even1 : 2 ∣ b (M+1) := by rw [l.1]; omega
    have z := law (M+1) (by omega)
    dsimp only at z
    rw [if_neg (not_prop (by omega) (safe 1 (by decide)))] at z
    have even2 : 2 ∣ b (M+2) := by
      split at z
      · rw [show M+2=M+1+1 by omega,z.1]
        omega
      · exact even_cast_of_div even1 (by omega : (M+1)%2=1)
          (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)) z.1
    exact ⟨2,le_rfl, even_gcd even2 (by omega)⟩

private theorem double_window {R : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (odd : R%2=1) {M k : ℕ} (hm : M=2^k) (hk : 0 < k)
    (large : M+2 < (s M).den) (e : 2 ∣ (s M).den) :
    2*(s M).den ≤ (s (M+3)).den ∧ 2 ∣ (s (M+3)).den := by
  have mp : 0 < M := hm ▸ pow_pos (by decide) _
  have em : 2 ∣ M := hm ▸ dvd_pow_self 2 hk.ne'
  have allD (i : ℕ) (hi : i ≤ 3) : (s M).den ∣ (s (M+i)).den :=
    carry law mp (by omega) (by omega)
  have safe (i : ℕ) (hi : i ≤ 2) : M+i < (s (M+i)).den := by
    have := Nat.le_of_dvd (s (M+i)).den_pos (allD i (by omega)); omega
  have forced := forced_window law odd hm hk large
  obtain ⟨i,hi,hg⟩ := forced
  have l := law (M+i) (by omega)
  dsimp only at l
  have ng : (b (M+i)).gcd ((M+i : ℕ) : ℤ) ≠ 1 := by omega
  rw [if_neg (not_prop (by omega) (safe i hi)),if_neg ng] at l
  have d := allD i (by omega)
  have dbl := div_double l.2 (e.trans d) hg
  have lo := Nat.le_of_dvd (s (M+i)).den_pos d
  have hd := carry law (i:=M+i+1) (j:=M+3) (by omega) (by omega) (by omega)
  have up := Nat.le_of_dvd (s (M+3)).den_pos hd
  exact ⟨by omega,e.trans (allD 3 le_rfl)⟩

private theorem dyadic_escape {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ}
    (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m) (odd : R%2=1) (cap : ∀ i ≥ 1, (s i).den ≤ T)
    {i k : ℕ} (hi : 0 < i) (hk : 0 < k) (start : i ≤ 2^k)
    (large : 2^k+2 < (s i).den) (even : 2 ∣ (s i).den) : False := by
  have init := carry law hi start (by omega)
  have lo := Nat.le_of_dvd (s (2^k)).den_pos init
  have init' : ∃ j > 0, 2^j+2 < (s (2^j)).den ∧ 2 ∣ (s (2^j)).den :=
    ⟨k,hk,by omega,even.trans init⟩
  have advance (j : ℕ) (hj : 0 < j) (h : 2^j+2 < (s (2^j)).den) (e : 2 ∣ (s (2^j)).den) :
      ∃ l > j, 2^l+2 < (s (2^l)).den ∧ 2 ∣ (s (2^l)).den := by
    obtain ⟨dbl,ev⟩ := double_window law odd rfl hj h e
    by_cases one : j=1
    · subst j
      norm_num only [pow_one] at h e dbl ev
      have ge : 6 ≤ (s 2).den := by omega
      have hd := carry law (i:=5) (j:=8) (by decide) (by decide) (by omega)
      have hl := Nat.le_of_dvd (s 8).den_pos hd
      exact ⟨3,by decide,by norm_num; omega,ev.trans hd⟩
    · have f : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j)
      have eq : 2^(j+1) = 2^j*2 := pow_succ _ _
      have hd := carry law (i:=2^j+3) (j:=2^(j+1)) (by omega) (by omega) (by omega)
      have hl := Nat.le_of_dvd (s (2^(j+1))).den_pos hd
      exact ⟨j+1,by omega,by omega,ev.trans hd⟩
  have arb (n : ℕ) : ∃ j ≥ n, 0 < j ∧ 2^j+2 < (s (2^j)).den ∧ 2 ∣ (s (2^j)).den := by
    induction n with
    | zero => obtain ⟨j,hj,h,e⟩ := init'; exact ⟨j,by omega,hj,h,e⟩
    | succ n ih =>
      obtain ⟨j,hjn,hj,h,e⟩ := ih
      obtain ⟨l,hl,hh,ee⟩ := advance j hj h e
      exact ⟨l,by omega,by omega,hh,ee⟩
  obtain ⟨j,hj,_,hh,_⟩ := arb T
  have p := Nat.lt_two_pow_self (n:=j)
  have := cap (2^j) (Nat.one_le_pow _ _ (by decide))
  omega

private def hitsWindow (m : ℕ) (x : ℚ) : Bool := decide (6 < x) ||
    ((x.den%2 == 0) && (List.range 8).any (fun k => decide (0<k ∧ m ≤ 2^k ∧ 2^k+2 < x.den)))

private abbrev replayCut : ℕ → ℕ → ℕ → ℤ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ => false) (fun _ prev R m v x =>
      hitsWindow m x || (
        let z : ℤ × ℚ := if (v : ℚ) = x*m then (x.num, 0)
          else let g := v.gcd (m : ℤ)
               if g=1 then (v+m+R, x+1) else (v/(g : ℤ), x/g)
        prev R (m+1) z.1 z.2))

private def ordinarySeedAt (R j : ℕ) : ℤ := if j=0 then -1 else if j=1 then 1
    else if j=2 then (R:ℤ)-1 else (R:ℤ)+1

private theorem window_safe {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (hr : 4 ≤ R) (odd : R%2=1)
    (rangeS : ∀ i ≥ 1, 0 ≤ s i ∧ s i ≤ 6)
    (cap : ∀ i ≥ 1, (s i).den ≤ T)
    (m : ℕ) (hm : 0 < m) : hitsWindow m (s m) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [hitsWindow,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,List.any_eq_true] at ht
    rcases ht with h | ⟨he,k,_,hk,hp,hd⟩
    · exact (not_lt_of_ge (rangeS m hm).2) h
    · exact dyadic_escape law odd cap hm hk hp hd (by omega)

  -- At offsets 5,7,...,29 the signed value and slope are known exactly.

private theorem replay_safe {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (hr : 4 ≤ R) (odd : R%2=1)
    (rangeS : ∀ i ≥ 1, 0 ≤ s i ∧ s i ≤ 6)
    (cap : ∀ i ≥ 1, (s i).den ≤ T)
    (k m : ℕ) (hm : 0 < m) : replayCut k R m (b m) (s m) = false := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      change (hitsWindow m (s m) || _) = false
      rw [window_safe law hr odd rangeS cap m hm,Bool.false_or]
      have h := law m hm
      dsimp only at h
      by_cases hp : (b m : ℚ) = s m*m
      · rw [if_pos hp] at h ⊢
        simpa only [h.1,h.2] using ih (m+1) (by omega)
      · rw [if_neg hp] at h ⊢
        dsimp only
        by_cases hg : (b m).gcd (m : ℤ)=1
        · rw [if_pos hg] at h ⊢
          rw [← h.1, ← h.2]
          exact ih (m+1) (by omega)
        · rw [if_neg hg] at h ⊢
          have pos : 0 < (b m).gcd (m : ℤ) := by
            change 0 < (b m).natAbs.gcd (m : ℤ).natAbs
            simpa using Nat.gcd_pos_of_pos_right (b m).natAbs hm
          have bg : b (m+1) = b m / (((b m).gcd (m:ℤ)):ℤ) := by
            exact (Int.ediv_eq_of_eq_mul_left (show (((b m).gcd (m:ℤ)):ℤ) ≠ 0 by exact_mod_cast pos.ne') h.1.symm).symm
          have sg : s (m+1) = s m / (((b m).gcd (m:ℤ)):ℚ) :=
            (eq_div_iff (by exact_mod_cast pos.ne')).2 h.2
          rw [← bg,← sg]
          exact ih (m+1) (by omega)



set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem odd_origin {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (hr : 4 ≤ R) (odd : R%2=1)
    (rangeS : ∀ i ≥ 1, 0 ≤ s i ∧ s i ≤ 6)
    (cap : ∀ i ≥ 1, (s i).den ≤ T)
    (seed : b 1 = -1 ∨ b 1 = 1 ∨ b 1 = (R : ℤ)-1 ∨ b 1 = (R : ℤ)+1) :
    Odd (s 1).den := by
  let cut := hitsWindow
  let exactCheck := replayCut
  let seedAt := ordinarySeedAt
  have live (m : ℕ) (hm : 0 < m) : cut m (s m) = false := window_safe law hr odd rangeS cap m hm
  have exactSound (k m : ℕ) (hm : 0 < m) : exactCheck k R m (b m) (s m) = false :=
    replay_safe law hr odd rangeS cap k m hm
  have smallTable : (List.range 13).all (fun r => (List.range 12).all (fun n =>
      (List.range 2).all (fun d => (List.range 4).all (fun j =>
        exactCheck 32 (5+2*r) 1 (seedAt (5+2*r) j)
          (((2*n+1 : ℕ):ℚ)/((2+2*d : ℕ):ℚ)))))) = true := by decide +kernel

  -- A lower bound on the signed value suffices at large offsets. The parity
  -- flag is exact; an even divisor allows either parity for its quotient.
  let coarse : ℕ → ℕ → ℤ → ℤ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ => false) (fun _ prev m lo t x =>
      cut m x || (
        let z := x*m
        !(decide (z.den=1 ∧ (lo:ℚ) ≤ z ∧ z.num%2=t)) &&
        (List.range m).all (fun i =>
          let g := i+1
          if m%g=0 ∧ ((m%2=0 ∧ t=0) ↔ g%2=0) then
            let out : List (ℤ × ℤ × ℚ) :=
              if g=1 then [(lo+m+31,(t+m+1)%2,x+1)]
              else if g%2=0 then [(lo/(g:ℤ),0,x/g),(lo/(g:ℤ),1,x/g)]
              else [(lo/(g:ℤ),t,x/g)]
            out.all (fun z => prev (m+1) z.1 z.2.1 z.2.2)
          else true)))
  have coarseSound (hR : 31 ≤ R) (k m : ℕ) (hm : 0 < m) (lo : ℤ) (low : lo ≤ b m) :
      coarse k m lo ((b m)%2) (s m) = false := by
    induction k generalizing m lo with
    | zero => rfl
    | succ k ih =>
      change (cut m (s m) || _) = false
      rw [live m hm,Bool.false_or]
      dsimp only
      apply Bool.eq_false_iff.mpr
      intro hx
      simp only [Bool.and_eq_true] at hx
      obtain ⟨deny,options⟩ := hx
      by_cases prop : (b m : ℚ) = s m*m
      · rw [← prop] at deny
        simp [low] at deny
      let g := (b m).gcd (m:ℤ)
      have hd : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have pos : 0 < g := by
        change 0 < (b m).natAbs.gcd (m : ℤ).natAbs
        simpa using Nat.gcd_pos_of_pos_right (b m).natAbs hm
      have le := Nat.le_of_dvd hm hd
      have gpar : (m%2=0 ∧ (b m)%2=0) ↔ g%2=0 := by
        constructor
        · rintro ⟨h0,h1⟩
          have d : 2 ∣ g := even_gcd (by omega : 2 ∣ b m) (by omega : 2 ∣ m)
          omega
        · intro h
          have de : 2 ∣ g := by omega
          have d1 := de.trans hd
          have dz : (2 : ℤ) ∣ g := by exact_mod_cast de
          have d2 := dz.trans (Int.gcd_dvd_left _ _ : (g : ℤ) ∣ b m)
          omega
      have branch := List.all_eq_true.mp options (g-1) (List.mem_range.mpr (by omega))
      rw [show g-1+1=g by omega,if_pos ⟨Nat.mod_eq_zero_of_dvd hd,gpar⟩] at branch
      have h := law m hm
      dsimp only at h
      rw [if_neg prop] at h
      by_cases hg : g=1
      · rw [if_pos hg] at h branch
        simp only [List.all_cons,List.all_nil,Bool.and_true] at branch
        have parity : (b (m+1))%2=((b m)%2+m+1)%2 := by rw [h.1]; omega
        have next := ih (m+1) (by omega) (lo+m+31) (by rw [h.1]; omega)
        rw [parity,h.2] at next
        exact Bool.noConfusion (next.symm.trans branch)
      · rw [if_neg hg] at h branch
        have nz : (g:ℤ) ≠ 0 := by exact_mod_cast pos.ne'
        have vl : lo/(g:ℤ) ≤ b (m+1) := by
          have he : b (m+1)*(g:ℤ) = b m := h.1
          rw [← he] at low
          simpa only [Int.mul_ediv_cancel _ nz] using Int.ediv_le_ediv (show (0:ℤ) < g by exact_mod_cast pos) low
        have eqs : s (m+1)=s m/(g:ℚ) := (eq_div_iff (by exact_mod_cast pos.ne')).2 h.2
        have next := ih (m+1) (by omega) (lo/(g:ℤ)) vl
        rw [eqs] at next
        by_cases eg : g%2=0
        · rw [if_pos eg] at branch
          simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at branch
          obtain ⟨a,c⟩ := branch
          rcases (show (b (m+1))%2=0 ∨ (b (m+1))%2=1 by omega) with hh|hh
          · rw [hh] at next; exact Bool.noConfusion (next.symm.trans a)
          · rw [hh] at next; exact Bool.noConfusion (next.symm.trans c)
        · rw [if_neg eg] at branch
          simp only [List.all_cons,List.all_nil,Bool.and_true] at branch
          have oddg : (g:ℤ)%2=1 := by exact_mod_cast (show g%2=1 by omega)
          have vmod := congrArg (fun z : ℤ => z%2) h.1
          change (b (m+1)*(g:ℤ))%2=(b m)%2 at vmod
          rw [Int.mul_emod,oddg,mul_one,Int.emod_emod] at vmod
          rw [vmod] at next
          exact Bool.noConfusion (next.symm.trans branch)
  -- The lower bound -1 and the two parities cover all four signed seeds.
  have largeTable : (List.range 12).all (fun n => (List.range 2).all (fun d =>
      (List.range 2).all (fun t => coarse 25 1 (-1) t
        (((2*n+1 : ℕ):ℚ)/((2+2*d : ℕ):ℚ))))) = true := by decide +kernel

  by_contra no
  have even : 2 ∣ (s 1).den := by have h : ¬ (s 1).den % 2 = 1 := fun hh => no (Nat.odd_iff.mpr hh); omega
  have tiny : (s 1).den ≤ 4 := by
    by_contra! h
    exact dyadic_escape law odd cap (i:=1) (k:=1) (by decide) (by decide) (by decide) (by simpa using h) even
  have denpos := (s 1).den_pos
  obtain ⟨d,hd⟩ : ∃ d : Fin 2, (s 1).den=2+2*d.val := by
    rcases (show (s 1).den=2 ∨ (s 1).den=4 by omega) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have xr := rangeS 1 (by decide)
  have nx := (s 1).num_div_den
  have dq : (0 : ℚ) < (s 1).den := by exact_mod_cast (s 1).den_pos
  have mulx : ((s 1).num : ℚ) = (s 1)*(s 1).den := (div_eq_iff dq.ne').mp nx
  have xlo : 0 ≤ (s 1).num := by exact_mod_cast (show (0:ℚ) ≤ (s 1).num by rw [mulx]; exact mul_nonneg xr.1 dq.le)
  have xhi : (s 1).num ≤ 6*((s 1).den:ℤ) := by
    exact_mod_cast (show ((s 1).num : ℚ) ≤ 6*(s 1).den by rw [mulx]; exact mul_le_mul_of_nonneg_right xr.2 dq.le)
  have exn : ¬ 2 ∣ (s 1).num.natAbs := by
    intro h
    have := Nat.dvd_gcd h even
    rw [(s 1).reduced] at this
    omega
  have absEq := Int.natAbs_of_nonneg xlo
  obtain ⟨n,hn⟩ : ∃ n : Fin 12, (s 1).num.natAbs=2*n.val+1 := by
    have dh : (s 1).den ≤ 4 := tiny
    refine ⟨⟨(s 1).num.natAbs/2, by omega⟩,?_⟩
    change (s 1).num.natAbs = 2*((s 1).num.natAbs/2)+1
    omega
  have form : (s 1) = ((2*n.val+1 : ℕ):ℚ)/((2+2*d.val : ℕ):ℚ) := by
    rw [←hn,←hd]
    have hn' : ((s 1).num.natAbs:ℚ) = (s 1).num := by rw [← Int.cast_natCast,absEq]
    rw [hn',nx]
  by_cases small : R < 31
  · obtain ⟨r,rr⟩ : ∃ r : Fin 13, R=5+2*r.val := by
      refine ⟨⟨(R-5)/2,by omega⟩,?_⟩
      change R=5+2*((R-5)/2)
      omega
    obtain ⟨j,hj⟩ : ∃ j : Fin 4, b 1 = seedAt R j.val := by
      rcases seed with hh|hh|hh|hh
      · exact ⟨0,hh⟩
      · exact ⟨1,hh⟩
      · exact ⟨2,hh⟩
      · exact ⟨3,hh⟩
    have atR := List.all_eq_true.mp smallTable r.val (List.mem_range.mpr r.isLt)
    have atN := List.all_eq_true.mp atR n.val (List.mem_range.mpr n.isLt)
    have atD := List.all_eq_true.mp atN d.val (List.mem_range.mpr d.isLt)
    have val := List.all_eq_true.mp atD j.val (List.mem_range.mpr j.isLt)
    change exactCheck 32 (5+2*r.val) 1 (seedAt (5+2*r.val) j.val) _ = true at val
    rw [←rr,←hj,←form] at val
    have bad := exactSound 32 1 (by decide)
    rw [bad] at val
    contradiction
  · have low : -1 ≤ b 1 := by rcases seed with h|h|h|h <;> omega
    obtain ⟨t,ht⟩ : ∃ t : Fin 2, (b 1)%2=(t.val:ℤ) := by
      rcases (show (b 1)%2=0 ∨ (b 1)%2=1 by omega) with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    have atN := List.all_eq_true.mp largeTable n.val (List.mem_range.mpr n.isLt)
    have atD := List.all_eq_true.mp atN d.val (List.mem_range.mpr d.isLt)
    have val := List.all_eq_true.mp atD t.val (List.mem_range.mpr t.isLt)
    change coarse 25 1 (-1) t.val _ = true at val
    rw [←ht,←form] at val
    have bad := coarseSound (by omega) 25 1 (by decide) (-1) low
    rw [bad] at val
    contradiction


private def smallRow (R j q : ℕ) : Bool :=
  if 12 ≤ R then (List.range ((q-1)/(R-7))).all (fun u =>
    replayCut 48 R 1 1 (((u+1:ℕ):ℚ)/q))
  else (List.range (6*q+1)).all (fun u =>
    replayCut 48 R 1 (ordinarySeedAt R j) ((u:ℚ)/q))

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow5 : (List.range 4).all (fun j =>
  (List.range 16).all (fun i => smallRow 5 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow7 : (List.range 4).all (fun j =>
  (List.range 16).all (fun i => smallRow 7 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow9 : (List.range 4).all (fun j =>
  (List.range 16).all (fun i => smallRow 9 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow11 : (List.range 4).all (fun j =>
  (List.range 16).all (fun i => smallRow 11 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow13 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 13 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow15 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 15 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow17 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 17 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow19 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 19 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow21 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 21 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow23 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 23 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow25 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 25 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow27 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 27 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow29 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 29 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow31 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 31 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow33 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 33 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow35 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 35 j (2*i+1))) = true := by decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem certRow37 : (List.range 1).all (fun j =>
  (List.range 16).all (fun i => smallRow 37 j (2*i+1))) = true := by decide +kernel

private theorem minimum_denominator {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ} (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m)
    (hr : 4 ≤ R) (odd : R%2=1)
    (rangeS : ∀ i ≥ 1, 0 ≤ s i ∧ s i ≤ 6)
    (cap : ∀ i ≥ 1, (s i).den ≤ T)
    (seed : b 1 = -1 ∨ b 1 = 1 ∨ b 1 = (R : ℤ)-1 ∨ b 1 = (R : ℤ)+1)
    (od : Odd (s 1).den)
    (high : 12 ≤ R → b 1 = 1 ∧ 0 < s 1 ∧ ((R:ℚ)-7)*s 1 < 1) :
    31 < (s 1).den := by
  by_contra! hsmall
  let q := (s 1).den
  let p := (s 1).num.natAbs
  have qr : 0 < q := (s 1).den_pos
  have qbound : q ≤ 31 := hsmall
  have qpos : (0:ℚ)<q := by exact_mod_cast qr
  have xr := rangeS 1 (by decide)
  have nx := (s 1).num_div_den
  have mulx : ((s 1).num : ℚ) = s 1*q := (div_eq_iff qpos.ne').mp nx
  have pn : 0 ≤ (s 1).num := by exact_mod_cast (show (0:ℚ) ≤ (s 1).num by rw [mulx]; exact mul_nonneg xr.1 qpos.le)
  have pz : (p:ℤ)=(s 1).num := Int.natAbs_of_nonneg pn
  have pq : (p:ℚ) = s 1*q := by rw [← Int.cast_natCast,pz,mulx]
  have pmax : p ≤ 6*q := by exact_mod_cast (show (p:ℚ) ≤ 6*q by rw [pq]; exact mul_le_mul_of_nonneg_right xr.2 qpos.le)
  have form : (p:ℚ)/q=s 1 := (div_eq_iff qpos.ne').2 pq
  obtain ⟨i,hi⟩ : ∃ i : Fin 16, q=2*i.val+1 := by
    obtain ⟨k,hk⟩ := od
    change q = 2*k+1 at hk
    exact ⟨⟨k,by omega⟩,hk⟩
  have actual := replay_safe law hr odd rangeS cap 48 1 (by decide)
  by_cases big : 12 ≤ R
  · obtain ⟨hv,hp,ineq⟩ := high big
    have pp : 0 < p := by exact_mod_cast (show (0:ℚ)<p by rw [pq]; exact mul_pos hp qpos)
    have ineq' := mul_lt_mul_of_pos_right ineq qpos
    have natcast : ((R-7:ℕ):ℚ)=(R:ℚ)-7 := Nat.cast_sub (by omega)
    have strict : (R-7)*p<q := by
      exact_mod_cast (show ((R-7:ℕ):ℚ)*(p:ℚ)<q by rw [natcast,pq]; nlinarith only [ineq'])
    have Rlim := (Nat.le_mul_of_pos_right (R-7) pp).trans_lt strict
    have table : (List.range 1).all (fun j => (List.range 16).all
        (fun i => smallRow R j (2*i+1))) = true := by
      rcases (show R=13 ∨ R=15 ∨ R=17 ∨ R=19 ∨ R=21 ∨ R=23 ∨ R=25 ∨ R=27 ∨ R=29 ∨ R=31 ∨ R=33 ∨ R=35 ∨ R=37 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact certRow13
      · exact certRow15
      · exact certRow17
      · exact certRow19
      · exact certRow21
      · exact certRow23
      · exact certRow25
      · exact certRow27
      · exact certRow29
      · exact certRow31
      · exact certRow33
      · exact certRow35
      · exact certRow37
    have row := List.all_eq_true.mp (List.all_eq_true.mp table 0 (by decide)) i.val (List.mem_range.mpr i.isLt)
    rw [←hi,smallRow,if_pos big] at row
    have quot : p ≤ (q-1)/(R-7) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
    have r := List.all_eq_true.mp row (p-1) (List.mem_range.mpr (by omega))
    rw [show p-1+1=p by omega,form,←hv,actual] at r
    contradiction
  · obtain ⟨j,hj⟩ : ∃ j : Fin 4, b 1 = ordinarySeedAt R j.val := by
      rcases seed with hh|hh|hh|hh
      · exact ⟨0,hh⟩
      · exact ⟨1,hh⟩
      · exact ⟨2,hh⟩
      · exact ⟨3,hh⟩
    have table : (List.range 4).all (fun j => (List.range 16).all
        (fun i => smallRow R j (2*i+1))) = true := by
      rcases (show R=5 ∨ R=7 ∨ R=9 ∨ R=11 by omega) with rfl|rfl|rfl|rfl
      · exact certRow5
      · exact certRow7
      · exact certRow9
      · exact certRow11
    have row := List.all_eq_true.mp (List.all_eq_true.mp table j.val (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr i.isLt)
    rw [←hi,smallRow,if_neg big] at row
    have r := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
    rw [form,←hj,actual] at r
    contradiction

/-- For an odd denominator q, all permitted numerators belong to the same
residue class modulo the power of two forced by the complete dyadic windows
before q. The prefix uses only the signed starting value and the offset. -/
private theorem numerator_sieve {R T : ℕ} {b : ℕ → ℤ} {s : ℕ → ℚ}
    (law : ∀ m : ℕ, 0 < m →
      let g := (b m).gcd (m : ℤ)
      if (b m : ℚ) = s m * m then b (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then b (m+1) = b m + m + R ∧ s (m+1) = s m+1
      else b (m+1) * (g : ℤ) = b m ∧ s (m+1)*(g : ℚ) = s m) (odd : R%2=1)
    (cap : ∀ i ≥ 1, (s i).den ≤ T) (origin : Odd (s 1).den)
    (F : ℕ → ℤ × ℕ × ℕ) (init : F 1 = (b 1,1,0))
    (step : ∀ m : ℕ, 0 < m →
      let z := F m
      let g := z.1.gcd (m:ℤ)
      F (m+1) = ((if g=1 then z.1+m+R else z.1/(g:ℤ)),
        z.2.1*g, (if g=1 then z.2.2+z.2.1 else z.2.2))) :
    ∀ k : ℕ, 2^(k+2)+3 ≤ (s 1).den →
      ((2:ℤ)^(k+1) ∣ (s 1).num + ((s 1).den:ℤ)*(F (2^(k+2)+3)).2.2) ∧
      (∀ e : ℕ, 2^e ∣ (F (2^(k+2)+3)).2.1 →
        (2:ℤ)^e ∣ (s 1).num + ((s 1).den:ℤ)*(F (2^(k+2)+3)).2.2) ∧
      (4 ≤ k → 1024 ∣ (F 67).2.1 → (2:ℤ)^(k+6) ∣ (s 1).num + ((s 1).den:ℤ)*(F (2^(k+2)+3)).2.2) := by
  let q := (s 1).den
  have large (m : ℕ) (hp : 0 < m) (hm : m < q) : m < (s m).den :=
    lt_of_lt_of_le hm (Nat.le_of_dvd (s m).den_pos (carry law (i:=1) (by decide) hp hm.le))
  have trace (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ q) :
      (F m).1 = b m ∧ s m*((F m).2.1:ℚ) = s 1 + ((F m).2.2:ℚ) := by
    induction m, hp using Nat.le_induction with
    | base => simp [init]
    | succ m hp ih =>
      have ⟨vb,vs⟩ := ih (by omega)
      have h := law m hp
      dsimp only at h
      rw [if_neg (not_prop hp (large m hp (by omega)))] at h
      have f := step m hp
      dsimp only at f
      rw [vb] at f
      rw [f]
      dsimp only
      by_cases hg : (b m).gcd (m:ℤ)=1
      · rw [if_pos hg] at h
        rw [hg,if_pos rfl,h.1,h.2]
        refine ⟨rfl,?_⟩
        push_cast
        linear_combination vs
      · rw [if_neg hg] at h ⊢
        have gp : 0 < (b m).gcd (m:ℤ) := by
          change 0 < (b m).natAbs.gcd (m:ℤ).natAbs
          simpa using Nat.gcd_pos_of_pos_right (b m).natAbs hp
        refine ⟨Int.ediv_eq_of_eq_mul_left (show (((b m).gcd (m:ℤ)):ℤ) ≠ 0 by exact_mod_cast gp.ne') h.1.symm,?_⟩
        push_cast
        simp only [if_neg hg]
        linear_combination ((F m).2.1:ℚ)*h.2 + vs
  have astep (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ q) :
      (F (m+1)).2.1 = (F m).2.1 * (b m).gcd (m:ℤ) := by
    have h := step m hp
    dsimp only at h
    rw [h]
    dsimp only
    rw [(trace m hp hm).1]
  have grows (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hjq : j ≤ q) :
      (F i).2.1 ∣ (F j).2.1 := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j hj ih =>
      rw [astep j (by omega) (by omega)]
      exact (ih (by omega)).trans (dvd_mul_right ..)
  have window (k d : ℕ) (hk : 0 < k) (hm : 2^k+3 ≤ q) (hd : d ∣ (F (2^k)).2.1) :
      2*d ∣ (F (2^k+3)).2.1 := by
    let M := 2^k
    have mp : 0 < M := pow_pos (by decide) _
    have big : M+2 < (s M).den := by
      have hd' := carry law (i:=1) (j:=M) (by decide) mp (by change 2^k ≤ q; omega)
      have le := Nat.le_of_dvd (s M).den_pos hd'
      change 2^k+2 < (s M).den
      change 2^k+3 ≤ (s 1).den at hm
      omega
    obtain ⟨i,hi,he⟩ := forced_window law odd (M:=M) rfl hk big
    have endq : M+3 ≤ q := hm
    have da := hd.trans (grows M (M+i) mp (by omega) (by omega))
    have ev := Nat.mul_dvd_mul da he
    rw [←astep (M+i) (by omega) (by omega)] at ev
    rw [Nat.mul_comm] at ev
    exact ev.trans (grows (M+i+1) (M+3) (by omega) (by omega) endq)
  have power (k : ℕ) (hk : 2^(k+2)+3 ≤ q) : 2^(k+1) ∣ (F (2^(k+2)+3)).2.1 := by
    induction k with
    | zero => exact window 2 1 (by decide) hk (one_dvd _)
    | succ k ih =>
      have scale : 2^(k+1+2)=2^(k+2)*2 := pow_succ _ _
      have four : 4 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+2)
      have hq : 2^(k+2)+3 ≤ q := by omega
      have h' := (ih hq).trans (grows (2^(k+2)+3) (2^(k+1+2)) (by omega) (by omega) (by omega))
      have w := window (k+1+2) (2^(k+1)) (by omega) hk h'
      simpa only [pow_succ 2 (k+1),Nat.mul_comm 2 (2^(k+1))] using w
  have amplified (l : ℕ) (hq : 2^(l+6)+3 ≤ q) (base : 1024 ∣ (F 67).2.1) :
      2^(l+10) ∣ (F (2^(l+6)+3)).2.1 := by
    induction l with
    | zero => exact base
    | succ l ih =>
      have scale : 2^(l+1+6)=2^(l+6)*2 := pow_succ _ _
      have four : 4 ≤ 2^(l+6) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤l+6)
      have hh := (ih (by omega)).trans (grows (2^(l+6)+3) (2^(l+1+6)) (by omega) (by omega) (by omega))
      have w := window (l+1+6) (2^(l+10)) (by omega) (by omega) hh
      simpa only [pow_succ 2 (l+10),Nat.mul_comm 2 (2^(l+10))] using w
  intro k hk
  let M := 2^(k+2)
  let N := M+3
  have hN : N ≤ q := hk
  have np : 0 < N := by dsimp [N]; positivity
  have four : 4 ≤ M := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+2)
  have qdvd := carry law (i:=1) (j:=N) (by decide) np hN
  have noEven (e : 2 ∣ (s N).den) : False := by
    obtain ⟨c,hc⟩ := qdvd
    have cp : 2 ≤ c := by
      have pos := (s N).den_pos
      have ono : ¬2 ∣ (s 1).den := by have := Nat.odd_iff.mp origin; omega
      rcases (show c=0 ∨ c=1 ∨ 2≤c by omega) with hh|hh|hh
      · simp [hh] at hc
      · simp [hh] at hc; exact False.elim (ono (hc ▸ e))
      · exact hh
    have ge : 2*q ≤ (s N).den := by rw [hc]; simpa [Nat.mul_comm] using Nat.mul_le_mul_right q cp
    have eq : 2^(k+3) = M*2 := pow_succ _ _
    apply dyadic_escape law odd cap (i:=N) (k:=k+3) np (by omega) (by dsimp [N]; omega) _ e
    dsimp [N] at hN
    omega
  have od : Odd (s N).den := Nat.odd_iff.mpr (by by_contra! h; exact noEven (by omega))
  have z := (trace N np hN).2
  have cross : ((s N).num:ℤ)*q*(F N).2.1 =
      ((s 1).num+(q:ℤ)*(F N).2.2)*(s N).den := by
    have z' : (((s N).num:ℚ)/(s N).den) * (F N).2.1 =
        (((s 1).num:ℚ)/(s 1).den) + (F N).2.2 := by simpa only [Rat.num_div_den] using z
    have hn0 : ((s N).den:ℚ)≠0 := by exact_mod_cast (s N).den_ne_zero
    have hq0 : ((s 1).den:ℚ)≠0 := by exact_mod_cast (s 1).den_ne_zero
    field_simp [hn0,hq0] at z'
    dsimp only [q]
    exact_mod_cast (show ((s N).num:ℚ)*(s 1).den*(F N).2.1 =
        ((s 1).num+((s 1).den:ℚ)*(F N).2.2)*(s N).den by linear_combination z')
  have allP (e : ℕ) (factor : 2^e ∣ (F N).2.1) :
      (2:ℤ)^e ∣ (s 1).num + ((s 1).den:ℤ)*(F N).2.2 := by
    have da : (2:ℤ)^e ∣ ((F N).2.1:ℤ) := by exact_mod_cast factor
    have dd := da.trans (dvd_mul_left (((F N).2.1):ℤ) ((s N).num*q))
    rw [cross] at dd
    apply Int.dvd_of_dvd_mul_left_of_gcd_one dd
    change ((2:ℤ)^e).natAbs.gcd ((s N).den:ℤ).natAbs = 1
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (Nat.coprime_two_left.mpr od).pow_left e
  refine ⟨allP (k+1) (power k hk),allP,?_⟩
  intro k4 base
  apply allP
  obtain ⟨l,hl⟩ : ∃ l, k=l+4 := ⟨k-4,by omega⟩
  subst k
  exact amplified l hk base

private theorem normalized_walk {R T : ℕ} (hT : 0 < T) (C : ℕ → ℤ) (S : ℕ → ℕ)
    (edge : ∀ j : ℕ,
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) :
    let s (m : ℕ) := (S m : ℚ)/T
    ∀ m : ℕ, 0 < m →
      let g := (C m).gcd (m : ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g : ℤ) = C m ∧ s (m+1)*(g : ℚ) = s m := by
  dsimp only
  intro m _
  have nz : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have test : ((C m : ℚ) = (S m : ℚ)/T*m) ↔ C m*T = (S m : ℤ)*m := by
    rw [div_mul_eq_mul_div, eq_div_iff nz]
    exact_mod_cast Iff.rfl
  rcases edge m with ⟨eq,hz,_,prod,_⟩ | ⟨neq,g,_,hw,ops⟩
  · rw [if_pos (test.mpr eq),hz]
    refine ⟨?_,by simp⟩
    have form : (S m : ℚ)/T = mkRat (S m) T := by rw [Rat.mkRat_eq_div]; simp
    rw [form,Rat.num_mkRat,if_neg hT.ne',Int.natAbs_natCast,Nat.gcd_comm]
    have pos := Nat.gcd_pos_of_pos_right (S m) hT
    exact (Int.ediv_eq_of_eq_mul_left (by exact_mod_cast pos.ne') prod.symm).symm
  · have ge := hw 0
    simp only [zero_mul,add_zero] at ge
    rw [if_neg (fun e => neq (test.mp e)),ge]
    rcases ops with ⟨hg,hs,hc⟩ | ⟨hg,hs,hc⟩
    · rw [if_pos hg,hs]
      exact ⟨hc,by push_cast; field_simp⟩
    · rw [if_neg (by omega : g ≠ 1)]
      refine ⟨hc,?_⟩
      rw [div_mul_eq_mul_div, ←Nat.cast_mul,hs]

private theorem normalized_cap {T S : ℕ} (hT : 0 < T) : ((S:ℚ)/T).den ≤ T := by
  have dvd := Rat.den_dvd (S:ℤ) (T:ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  exact Nat.le_of_dvd hT (Int.natCast_dvd_natCast.mp dvd)

private theorem numerator_choice {R q : ℕ} {p : ℤ} (od : Odd q)
    (lo : 0 ≤ p) (hi : p ≤ 6*(q:ℤ)) (tight : 12 ≤ R → 5*p < (q:ℤ)) (U : ℕ → ℕ)
    (sieve : ∀ k : ℕ, 2^(k+2)+3 ≤ q → (2:ℤ)^(k+1) ∣ p+(q:ℤ)*U k) :
    ∃ c : Fin 31, (12 ≤ R → c.val=0) ∧ p = if q < 7 then (c.val:ℤ) else
      let k := (q-3).log2-2
      let d : ℤ := 2^(k+1)
      (-(q:ℤ)*U k)%d + c.val*d := by
  by_cases small : q < 7
  · have ho := Nat.odd_iff.mp od
    have h : p.toNat < 31 := by omega
    refine ⟨⟨p.toNat,h⟩, ?_, by simp [small,Int.toNat_of_nonneg lo]⟩
    intro hr
    change p.toNat=0
    have := tight hr
    omega
  let k := (q-3).log2-2
  have hn : q-3 ≠ 0 := by omega
  have two : 2 ≤ (q-3).log2 := (Nat.le_log2 hn).mpr (by norm_num; omega)
  have he : k+2 = (q-3).log2 := by dsimp [k]; omega
  have h0 := Nat.log2_self_le hn
  have h1 := Nat.lt_log2_self (n:=q-3)
  rw [←he] at h0 h1
  let d : ℕ := 2^(k+1)
  have step : 2^(k+2) = d*2 := pow_succ _ _
  have step2 : 2^(k+2+1) = 2^(k+2)*2 := pow_succ _ _
  have d2 : 2 ≤ d := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+1)
  have qbound : q ≤ 4*d+2 := by omega
  have di : (0:ℤ) < d := by omega
  have lim : p/(d:ℤ) < 31 := (Int.ediv_lt_iff_lt_mul di).mpr (by omega)
  have nneg := Int.ediv_nonneg lo di.le
  let c : Fin 31 := ⟨(p/(d:ℤ)).toNat, by omega⟩
  have cc : (c.val:ℤ)=p/d := Int.toNat_of_nonneg nneg
  have dv := sieve k (by omega)
  have hmod : p%(d:ℤ) = (-(q:ℤ)*U k)%(d:ℤ) := by
    apply Int.modEq_iff_dvd.mpr
    have dz : (d:ℤ) ∣ p+(q:ℤ)*U k := by exact_mod_cast dv
    simpa only [neg_add_rev,neg_mul,sub_eq_add_neg] using (dvd_neg.mpr dz)
  refine ⟨c,?_,?_⟩
  · intro hr
    have := tight hr
    have less : p < (d:ℤ) := by omega
    have eq := Int.ediv_eq_zero_of_lt lo less
    dsimp [c]; simp [eq]
  · rw [if_neg small]
    change p = (-(q:ℤ)*U k)%((2:ℤ)^(k+1)) + (c.val:ℤ)*((2:ℤ)^(k+1))
    have castD : (d:ℤ)=(2:ℤ)^(k+1) := by dsimp [d]
    rw [←castD,←hmod,cc,mul_comm]
    exact (Int.emod_add_mul_ediv p d).symm

private theorem scaled_choice {R : ℕ} {x : ℚ} (offset : ℕ)
    (od : Odd x.den) (lower : (offset:ℚ) ≤ x) (upper : x ≤ 6)
    (tight : 12 ≤ R → 5*x < 1)
    (U : ℕ → ℕ) (sieve : ∀ k : ℕ, 2^(k+2)+3 ≤ x.den →
      (2:ℤ)^(k+1) ∣ x.num+(x.den:ℤ)*U k) :
    ∃ c : Fin 31, (12 ≤ R → c.val=0) ∧ x.num - (offset:ℤ)*x.den =
      if x.den < 7 then (c.val:ℤ) else
        let k := (x.den-3).log2-2
        let d : ℤ := 2^(k+1)
        (-(x.den:ℤ)*(U k+offset:ℕ))%d + c.val*d := by
  have qp : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have xn : (x.num:ℚ)=x*x.den := (div_eq_iff qp.ne').mp x.num_div_den
  have off : (0:ℚ) ≤ offset := by positivity
  apply numerator_choice od (U:=fun k => U k+offset)
  · exact_mod_cast (show (0:ℚ) ≤ x.num-(offset:ℚ)*x.den by rw [xn]; nlinarith only [mul_le_mul_of_nonneg_right lower qp.le])
  · exact_mod_cast (show (x.num:ℚ)-(offset:ℚ)*x.den ≤ 6*x.den by
      rw [xn]; nlinarith only [mul_le_mul_of_nonneg_right upper qp.le,mul_nonneg off qp.le])
  · intro big
    have scaled : 5*(x-offset)<1 := by linarith only [tight big,off]
    exact_mod_cast (show 5*((x.num:ℚ)-(offset:ℚ)*x.den) < x.den by
      rw [xn]; nlinarith only [mul_lt_mul_of_pos_right scaled qp])
  · intro k hk
    convert sieve k hk using 1
    push_cast
    ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
/-- For the three small offsets the backward walk from signed value zero
exhausts all predecessor intervals for the normalized slope within 24 steps. -/
private theorem backward_zero {R : ℕ} (hR : 4 ≤ R) (small : R ≤ 6)
    (B : ℕ → ℤ) (X : ℕ → ℚ) (start : B 0 = 0)
    (rangeX : ∀ j ≤ 24, 0 ≤ X j ∧ X j ≤ 6)
    (energy : ∀ j ≤ 24, -(B j:ℚ)-6 ≤ ((j:ℚ)+6-R)*X j)
    (steps : ∀ j < 24,
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      (0 < B j ∧ X j=0) ∨
      (if g=1 then B m = B j + m - R ∧ X m = X j-1
       else B m = B j*(g:ℤ) ∧ X m = X j*(g:ℚ))) : False := by
  let check : ℕ → ℕ → ℕ → ℤ → ℚ → ℚ → Bool :=
    Nat.rec (fun _ _ _ _ _ => false) (fun _ prev R j v l h =>
      !(decide (0 < v ∧ l ≤ 0 ∧ 0 ≤ h)) &&
      (List.range (j+1)).all (fun i =>
        let m := j+1
        let g := i+1
        let w : ℤ := if g=1 then v+m-R else v*g
        let u := max (max 0 (if g=1 then l-1 else l*g))
          ((-(w:ℚ)-6)/((m:ℚ)+6-R))
        let z := min 6 (if g=1 then h-1 else h*g)
        if w.gcd (m:ℤ)=g ∧ u ≤ z then prev R m w u z else true))
  have sound (k j : ℕ) (jk : k+j ≤ 24) (l h : ℚ) (lx : l ≤ X j) (xh : X j ≤ h) :
      check k R j (B j) l h = false := by
    induction k generalizing j l h with
    | zero => rfl
    | succ k ih =>
      apply Bool.eq_false_iff.mpr
      intro hk
      change (_ && _) = true at hk
      simp only [Bool.and_eq_true] at hk
      obtain ⟨live,opts⟩ := hk
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      have mp : 0 < m := Nat.zero_lt_succ _
      have mg : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
      have gp : 0 < g := by
        change 0 < (B m).natAbs.gcd (m:ℤ).natAbs
        simpa using Nat.gcd_pos_of_pos_right (B m).natAbs mp
      have gm := Nat.le_of_dvd mp mg
      have dpos : 0 < (m:ℚ)+6-R := by exact_mod_cast (show (0:ℤ)<(m:ℤ)+6-R by omega)
      have en : (-(B m:ℚ)-6)/((m:ℚ)+6-R) ≤ X m :=
        (div_le_iff₀ dpos).mpr (by rw [mul_comm]; exact energy m (by dsimp [m]; omega))
      have rg := rangeX m (by dsimp [m]; omega)
      rcases steps j (by omega) with ⟨bv,hz⟩ | edge
      · rw [hz] at lx xh
        simp [bv,lx,xh] at live
      · change (if g=1 then B m = B j + m - R ∧ X m=X j-1 else
            B m=B j*(g:ℤ) ∧ X m=X j*(g:ℚ)) at edge
        let w : ℤ := if g=1 then B j+m-R else B j*g
        let u : ℚ := max (max 0 (if g=1 then l-1 else l*g)) ((-(w:ℚ)-6)/((m:ℚ)+6-R))
        let z : ℚ := min 6 (if g=1 then h-1 else h*g)
        have wb : w=B m := by dsimp [w]; split <;> rename_i hh <;> simp [hh] at edge <;> exact edge.1.symm
        have left : u ≤ X m := by
          apply max_le
          · apply max_le rg.1
            by_cases one : g=1
            · rw [if_pos one] at edge ⊢
              linarith [edge.2]
            · rw [if_neg one] at edge ⊢
              rw [edge.2]; exact mul_le_mul_of_nonneg_right lx (by positivity)
          · simpa only [wb] using en
        have right : X m ≤ z := by
          apply le_min rg.2
          by_cases one : g=1
          · rw [if_pos one] at edge ⊢
            linarith [edge.2]
          · rw [if_neg one] at edge ⊢
            rw [edge.2]; exact mul_le_mul_of_nonneg_right xh (by positivity)
        have chosen := List.all_eq_true.mp opts (g-1) (List.mem_range.mpr (by dsimp [m] at gm; omega))
        rw [show g-1+1=g by omega] at chosen
        change (if w.gcd (m:ℤ)=g ∧ u≤z then _ else true)=true at chosen
        rw [if_pos ⟨by rw [wb],left.trans right⟩] at chosen
        change check k R m w u z = true at chosen
        rw [wb] at chosen
        have bad := ih m (by dsimp [m]; omega) u z left right
        rw [bad] at chosen
        contradiction
  have table : (List.range 3).all (fun t => check 24 (4+t) 0 0 0 6) = true := by decide +kernel
  have val := List.all_eq_true.mp table (R-4) (List.mem_range.mpr (by omega))
  change check 24 (4+(R-4)) 0 0 0 6 = true at val
  rw [show 4+(R-4)=R by omega,←start] at val
  have bad := sound 24 0 (by decide) 0 6 (rangeX 0 (by decide)).1 (rangeX 0 (by decide)).2
  rw [bad] at val
  contradiction

/-- The strict potential bound is the cyclic form of the estimate in
@FelixDou's signed-walk note. Translating by 24 periods allows the preceding
24 signed states to be checked even when the candidate period is small. -/
private theorem origin_constraints {R T : ℕ} (hR : 4 ≤ R) (hT : 0 < T)
    (C : ℕ → ℤ) (S : ℕ → ℕ) (bound : ∀ j, S j ≤ 6*T)
    (per : ∀ j, S (j+T)=S j) (drift : ∀ j, C (j+T)=C j+S j)
    (flat : ∃ t, S t=0 ∧ 0 < C t)
    (edge : ∀ j : ℕ, (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) : (∀ j : ℕ, ((j:ℤ)+R-6)*S j-C j*T < 6*T) ∧
      C 0 ≠ 0 ∧ ((R:ℤ)-5)*S 1-C 1*T < 6*T ∧
      (12 ≤ R → 1 < C 0 ∧ T ≤ S 0 ∧ ((R:ℤ)-7)*S 0 < C 0*T) := by
  let E (j : ℕ) : ℤ := ((j:ℤ)+R-6)*S j-C j*T
  have tpos : (0:ℤ) < T := by exact_mod_cast hT
  have next (j : ℕ) (old : E j < 6*(T:ℤ)) : E (j+1) < 6*(T:ℤ) := by
    rcases edge j with ⟨_,hz,hp,_,_⟩ | ⟨_,g,_,_,ops⟩
    · simp [E,hz]
      nlinarith [mul_pos hp tpos]
    · rcases ops with ⟨_,hs,hc⟩ | ⟨hg,hs,hc⟩
      · have maxS := bound (j+1)
        rw [hs] at maxS
        have eq : E (j+1)=E j+(S j:ℤ)-5*T := by simp [E,hs,hc]; ring
        rw [eq]
        omega
      · have eq : E (j+1)*(g:ℤ)=E j+S j := by
          have hs' : (S (j+1):ℤ)*g=S j := by exact_mod_cast hs
          dsimp only [E]
          push_cast
          linear_combination ((j:ℤ)+R-5)*hs' - (T:ℤ)*hc
        have upper : (S j:ℤ) ≤ 6*T := by exact_mod_cast bound j
        have cmp : 6*(T:ℤ)*2 ≤ 6*T*g :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity)
        by_contra! h
        have bad := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ g by positivity)
        linarith
  have eper (j : ℕ) : E (j+T)=E j := by simp only [E,per,drift,Nat.cast_add]; ring
  obtain ⟨t,tz,tp⟩ := flat
  have et : E t < 6*(T:ℤ) := by simp [E,tz]; nlinarith [mul_pos tp tpos]
  have after (j : ℕ) (h : t ≤ j) : E j < 6*(T:ℤ) := by
    induction j, h using Nat.le_induction with
    | base => exact et
    | succ i _ ih => exact next i ih
  have ep (j k : ℕ) : E (j+k*T)=E j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,eper,ih]
  have every (j : ℕ) : E j < 6*(T:ℤ) := by
    rw [←ep j t]
    have := Nat.le_mul_of_pos_right t hT
    exact after _ (by omega)
  have high (big : 12 ≤ R) : 1 < C 0 ∧ T ≤ S 0 ∧ ((R:ℤ)-7)*S 0 < C 0*T := by
    let j := T-1
    have link : j+1=T := by dsimp [j]; omega
    have jz : (j:ℤ)=(T:ℤ)-1 := by exact_mod_cast (show (j:ℤ)=(T:ℤ)-1 by omega)
    have ps : S T=S 0 := by simpa using per 0
    have pc : C T=C 0+S 0 := by simpa using drift 0
    have e := every j
    dsimp only [E] at e
    rcases edge j with ⟨eq,_,cp,prod,_⟩ | ⟨_,g,_,hw,ops⟩
    · have gs : (0:ℤ) < (S j).gcd T := by exact_mod_cast Nat.gcd_pos_of_pos_right (S j) hT
      have spos : (0:ℤ) < S j := prod ▸ mul_pos cp gs
      have fac : (S j:ℤ)=((S j:ℤ)-C j)*T := by rw [jz] at eq; linear_combination eq
      have facpos : 0 < (S j:ℤ)-C j := by
        by_contra! h
        nlinarith only [fac,spos,mul_nonpos_of_nonpos_of_nonneg h tpos.le]
      have sge : (T:ℤ) ≤ S j := by
        have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (S j:ℤ)-C j by omega) tpos.le
        linarith
      have ge := mul_le_mul_of_nonneg_right (show (6:ℤ) ≤ (R:ℤ)-6 by omega) spos.le
      exfalso
      nlinarith only [eq,e,sge,ge]
    · have h := hw (-1)
      rw [show (j:ℤ)+(-1)*(T:ℤ) = -1 by linarith,Int.gcd_neg] at h
      have one : g=1 := by simpa using h.symm
      rcases ops with ⟨_,hs,hc⟩ | ⟨h,_,_⟩
      · rw [link,ps] at hs
        rw [link,pc] at hc
        have sz : (S j:ℤ) = (S 0:ℤ)-T := by omega
        have bz : C j = C 0 + S 0 - (j:ℤ)-R := by omega
        rw [sz,bz,jz] at e
        have sharp : ((R:ℤ)-7)*S 0 < C 0*T := by linarith only [e]
        refine ⟨?_,by omega,sharp⟩
        by_contra! small
        have le := mul_le_mul_of_nonneg_right small tpos.le
        have ge := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (R:ℤ)-7 by omega) (show (0:ℤ) ≤ S 0 by positivity)
        nlinarith only [le,ge,sharp,show (T:ℤ) ≤ S 0 by omega]
      · omega
  refine ⟨every, ?_, (by convert every 1 using 1; dsimp [E]; ring), high⟩
  intro zero
  have both (k : ℕ) : S (k*T)=S 0 ∧ C (k*T)=C 0+k*S 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,per,drift,ih.1,ih.2]
      push_cast
      exact ⟨rfl,by ring⟩
  let J (i : ℕ) := 24*T-i
  let B (i : ℕ) : ℤ := C (J i)-24*S (J i)
  let X (i : ℕ) : ℚ := (S (J i):ℚ)/T
  have room := Nat.le_mul_of_pos_right 24 hT
  have base : B 0 = 0 := by simp [B,J,(both 24).1,(both 24).2,zero]
  have jp (i : ℕ) (hi : i ≤ 24) : (J i:ℤ)+i=24*T := by
    exact_mod_cast (show J i+i=24*T by dsimp [J]; omega)
  have tpq : (0:ℚ)<T := by exact_mod_cast hT
  have ranges (i : ℕ) (_ : i ≤ 24) : 0 ≤ X i ∧ X i ≤ 6 := by
    refine ⟨by dsimp [X]; positivity,(div_le_iff₀ tpq).2 ?_⟩
    exact_mod_cast bound (J i)
  have en (i : ℕ) (hi : i ≤ 24) : -(B i:ℚ)-6 < ((i:ℚ)+6-R)*X i := by
    dsimp only [X]
    rw [mul_div_assoc',lt_div_iff₀ tpq]
    have raw := every (J i)
    dsimp only [E] at raw
    have goal : (-B i-6)*(T:ℤ) < ((i:ℤ)+6-R)*S (J i) := by
      dsimp only [B]
      nlinarith only [raw,show ((J i:ℤ)+i)*(S (J i):ℤ)=(24*T)*(S (J i):ℤ) by rw [jp i hi]]
    exact_mod_cast goal
  have rev (j : ℕ) (hj : j < 24) :
      let m := j+1
      let g := (B m).gcd (m:ℤ)
      (0 < B j ∧ X j=0) ∨
      (if g=1 then B m = B j+m-R ∧ X m=X j-1 else B m=B j*(g:ℤ) ∧ X m=X j*(g:ℚ)) := by
    let m := j+1
    let n := J m
    have align : J j=n+1 := by dsimp [n,J,m]; omega
    have atM : (n:ℤ)-24*T = -(m:ℤ) := by have := jp m (by dsimp [m]; omega); dsimp [n]; omega
    rcases edge n with ⟨_,hz,hp,_,_⟩ | ⟨_,g,_,hw,ops⟩
    · left
      simpa [B,X,align,hz] using hp
    · right
      have actual := hw (-24)
      change (C n + (-24)*(S n:ℤ)).gcd ((n:ℤ)+(-24)*T) = g at actual
      rw [show (n:ℤ)+(-24)*T= -(m:ℤ) by linarith,Int.gcd_neg] at actual
      have eqg : (B m).gcd (m:ℤ)=g := by simpa [B,n,sub_eq_add_neg,neg_mul] using actual
      change (if (B m).gcd (m:ℤ)=1 then _ else _)
      rw [eqg]
      rcases ops with ⟨one,hs,hc⟩ | ⟨big,hs,hc⟩
      · rw [if_pos one]
        constructor
        · change C n-24*(S n:ℤ) = C (J j)-24*(S (J j):ℤ)+(m:ℤ)-R
          rw [align,hs,hc]
          push_cast
          linarith
        · change (S n:ℚ)/T=(S (J j):ℚ)/T-1
          rw [align,hs]
          push_cast
          field_simp; ring
      · rw [if_neg (by omega : g≠1)]
        have hsz : (S (n+1):ℤ)*g=S n := by exact_mod_cast hs
        constructor
        · change C n-24*(S n:ℤ) = (C (J j)-24*(S (J j):ℤ))*g
          rw [align]; linear_combination -hc+24*hsz
        · change (S n:ℚ)/T=(S (J j):ℚ)/T*g
          rw [align,div_mul_eq_mul_div,←Nat.cast_mul,hs]
  by_cases small : R ≤ 6
  · exact backward_zero hR small B X base ranges (fun j hj => (en j hj).le) rev
  have h := rev 0 (by decide)
  dsimp only at h
  rcases h with ⟨h,_⟩ | h
  · omega
  · simp only [show (B 1).gcd ((0+1:ℕ):ℤ)=1 by simp,if_true] at h
    obtain ⟨v,_⟩ := h
    have v' : B 1 = 1-(R:ℤ) := by simpa [base] using v
    have e := en 1 (by decide)
    rw [v'] at e
    push_cast at e
    have rg := (ranges 1 (by decide)).1
    have nr : (7:ℚ)-R ≤ 0 := by exact_mod_cast (show (7:ℤ)-R≤0 by omega)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg nr rg]

/-- A signed value two periods back stays below an envelope depending on the
distance to modulus zero. At a reset its new value is a reduced numerator,
and the denominator divides that distance. -/
private theorem intercept_upper {R T : ℕ} (hT : 0 < T) (space : R+3 ≤ T)
    (C : ℕ → ℤ) (S : ℕ → ℕ) (bound : ∀ j, S j ≤ 6*T)
    (per : ∀ j, S (j+T)=S j) (drift : ∀ j, C (j+T)=C j+S j)
    (first : C 1 ≤ R+1) (edge : ∀ j : ℕ, (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) :
    C 0 ≤ 6+((R:ℤ)+6)^2 := by
  let K := R+6
  let L := 2*T
  let W (j : ℕ) : ℤ := 6*((j:ℤ)+1)+((K-j:ℕ):ℤ)*K
  have floorW (j : ℕ) : 6*((j:ℤ)+1) ≤ W j := by
    dsimp only [W]; exact le_add_of_nonneg_right (by positivity)
  have substep (j : ℕ) : W (j+1)+(R:ℤ)-(j+1) ≤ W j := by
    by_cases hj : j < K
    · have h : K-j=K-(j+1)+1 := by omega
      dsimp only [W]
      rw [h]; push_cast
      dsimp only [K]; push_cast; nlinarith
    · have h : K-j=0 := by omega
      have hh : K-(j+1)=0 := by omega
      dsimp only [W]; rw [h,hh]; push_cast; dsimp only [K] at hj; omega
  have doubleW (j : ℕ) : W (j+1) ≤ 2*W j := by
    have e : ((K-(j+1):ℕ):ℤ) ≤ ((K-j:ℕ):ℤ) := by omega
    have h := mul_le_mul_of_nonneg_right e (show (0:ℤ)≤K by positivity)
    have h0 := floorW j
    dsimp only [W] at *
    push_cast
    linarith
  have law := normalized_walk hT C S edge
  have pos : (0:ℚ) < T := by exact_mod_cast hT
  have walk (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ L) :
      C n-2*S n ≤ W (L-n) := by
    induction n, hp using Nat.le_induction with
    | base =>
      have lo := floorW (L-1)
      dsimp only [L] at *
      omega
    | succ n hp ih =>
      let j := L-(n+1)
      have diff : L-n=j+1 := by dsimp [j]; omega
      have sum : n+(j+1)=L := by dsimp [j]; omega
      have iz : (n:ℤ)+(j+1)=2*T := by exact_mod_cast sum
      have old := ih (by omega)
      rw [diff] at old
      change C (n+1)-2*S (n+1) ≤ W j
      rcases edge n with ⟨eq,hz,_,_,_⟩ | ⟨_,g,_,_,ops⟩
      · let x : ℚ := (S n:ℚ)/T
        have prop : (C n:ℚ)=x*n := by
          dsimp [x]; rw [div_mul_eq_mul_div,eq_div_iff pos.ne']; exact_mod_cast eq
        have tr := law n hp
        dsimp only at tr
        rw [if_pos prop] at tr
        have eqj : ((2*(S n:ℤ)-C n:ℤ):ℚ)=x*((j+1:ℕ):ℚ) := by
          dsimp [x]; rw [div_mul_eq_mul_div,eq_div_iff pos.ne']
          exact_mod_cast (show (2*(S n:ℤ)-C n)*(T:ℤ)=(S n:ℤ)*(j+1) by
            nlinarith only [eq,show (S n:ℤ)*((n:ℤ)+(j+1))=(S n:ℤ)*(2*T) by rw [iz]])
        have dq : x.den ≤ j+1 := by
          by_contra! h
          exact (not_prop (Nat.zero_lt_succ j) h) eqj
        have posq : (0:ℚ)<x.den := by exact_mod_cast x.den_pos
        have num := (div_eq_iff posq.ne').mp x.num_div_den
        have xmax : x ≤ 6 := (div_le_iff₀ pos).mpr (by exact_mod_cast bound n)
        have nu : x.num ≤ 6*(x.den:ℤ) := by
          exact_mod_cast (show (x.num:ℚ) ≤ 6*(x.den:ℚ) by rw [num]; exact mul_le_mul_of_nonneg_right xmax posq.le)
        have nw := floorW j
        rw [hz]; simp only [Nat.cast_zero,mul_zero,sub_zero]
        have vv : C (n+1)=x.num := tr.1
        omega
      · rcases ops with ⟨_,hs,hc⟩ | ⟨hg,hs,hc⟩
        · rw [hs,hc]; push_cast
          linarith only [old,substep j,iz]
        · have hs' : (S (n+1):ℤ)*g=S n := by exact_mod_cast hs
          have relate : (C (n+1)-2*(S (n+1):ℤ))*g=C n-2*(S n:ℤ) := by linear_combination hc-2*hs'
          have wpos : 0 ≤ W j := by have := floorW j; omega
          have mulW := mul_le_mul_of_nonneg_right (show (2:ℤ)≤g by exact_mod_cast hg) wpos
          by_contra! bad
          have gt := mul_lt_mul_of_pos_right bad (show (0:ℤ)<g by exact_mod_cast (by omega : 0<g))
          nlinarith only [gt,relate,mulW,old,doubleW j]
  have final := walk L (by dsimp [L]; omega) le_rfl
  have s0 : S T=S 0 := by simpa using per 0
  have c0 : C T=C 0+S 0 := by simpa using drift 0
  have hh : L=T+T := by dsimp [L]; omega
  rw [Nat.sub_self,hh,drift,per,c0,s0] at final
  dsimp [W,K] at final
  nlinarith only [final]

private theorem ordinary_seed {R : ℕ} {a v : ℤ} (hg : 0 < a.natAbs)
    (h : (a.natAbs = 1 ∧ v = a + R) ∨ (v * (a.natAbs : ℤ) = a)) :
    (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) := by
  rcases Int.natAbs_eq a with ha | ha <;> rcases h with ⟨_,_⟩ | he
  · omega
  · have eq : (v-1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega
  · omega
  · have eq : (v+1)*(a.natAbs : ℤ)=0 := by linear_combination he+ha
    have := (mul_eq_zero.mp eq).resolve_right (by omega)
    omega



/-- A reset forces a block of nontrivial divisors whose product is at most
six times the common divisor of the period and the reset index. -/
private theorem terminal_block {R T : ℕ} (hT : 0 < T)
    (C : ℕ → ℤ) (S : ℕ → ℕ) (bound : ∀ j, S j ≤ 6*T)
    (per : ∀ j, S (j+T)=S j) (flat : ∃ t, S t=0)
    (energy : ∀ j : ℕ, ((j:ℤ)+R-6)*S j-C j*T < 6*T)
    (edge : ∀ j : ℕ, (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j)))) :
    ∃ n : ℕ, ∃ g : ℕ → ℕ,
      (∀ i < R-6, 2 ≤ g i ∧ g i ∣ n+i ∧ g i ∣ T) ∧
      (∏ i ∈ Finset.range (R-6), g i) ≤ 6*((n+(R-6)).gcd T) := by
  have hot : ∃ i, 0 < S i := by
    rcases edge 1 with ⟨_,_,hp,eq,_⟩ | ⟨_,g,_,hw,h⟩
    · exact ⟨1,by exact_mod_cast (eq ▸ mul_pos hp (show (0:ℤ)<(S 1).gcd T by
          exact_mod_cast Nat.gcd_pos_of_pos_right _ hT))⟩
    · have one : g=1 := by simpa using (hw 0).symm
      rcases h with ⟨_,hs,_⟩ | ⟨hh,_,_⟩
      · exact ⟨1+1,by rw [hs]; omega⟩
      · omega
  have rep (i k : ℕ) : S (i+k*T)=S i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]
  obtain ⟨v,hv⟩ := hot
  let w := v+R*T
  have wh : 0 < S w := by simpa only [w,rep] using hv
  have wr : R ≤ w := by dsimp [w]; have := Nat.le_mul_of_pos_right R hT; omega
  obtain ⟨t,ht⟩ := flat
  have ex : ∃ k, w < k ∧ S k=0 := by
    refine ⟨t+(w+1)*T,?_,by rw [rep,ht]⟩
    have := Nat.le_mul_of_pos_right (w+1) hT
    omega
  classical
  let j := Nat.find ex-1
  have fj : w < Nat.find ex ∧ S (Nat.find ex)=0 := Nat.find_spec ex
  have eqj : j+1=Nat.find ex := by dsimp [j]; omega
  have jbig : R ≤ j := by omega
  have sj : 0 < S j := by
    by_contra! h
    have hj : j ≠ w := by intro e; rw [e] at h; omega
    exact Nat.find_min ex (m:=j) (by omega) ⟨by omega,by omega⟩
  have after : S (j+1)=0 := eqj ▸ fj.2
  have aligned : C j*T=(S j:ℤ)*j := by
    rcases edge j with ⟨h,_⟩ | ⟨_,g,_,_,hh⟩
    · exact h
    · rcases hh with ⟨_,h,_⟩ | ⟨_,h,_⟩
      · omega
      · rw [after,zero_mul] at h; omega
  let G (i : ℕ) := (C i).gcd (i:ℤ)
  have prev (i : ℕ) (low : j+6 ≤ i+R) (il : i < j)
      (sp : 0 < S (i+1)) (al : C (i+1)*T=(S (i+1):ℤ)*j) :
      2 ≤ G i ∧ G i ∣ i ∧ G i ∣ T ∧
      S (i+1)*G i=S i ∧ C i*T=(S i:ℤ)*j := by
    rcases edge i with ⟨_,z,_⟩ | ⟨_,g,_,hw,ops⟩
    · omega
    · rcases ops with ⟨_,xs,bs⟩ | ⟨lg,xs,bs⟩
      · rw [xs,bs] at al
        push_cast at al
        have coef : (0:ℤ) ≤ (i:ℤ)+R-j-6 := by omega
        have contradiction := mul_nonneg coef (show (0:ℤ)≤S i by positivity)
        have face := mul_nonneg coef (show (0:ℤ)≤T by positivity)
        have en := energy i
        nlinarith only [al,contradiction,face,en]
      · have eqg : G i=g := by simpa [G] using hw 0
        have d0 : g ∣ i := by
          rw [←eqg]; exact Nat.gcd_dvd_right _ _
        have di (k : ℤ) : (g:ℤ) ∣ (i:ℤ)+k*T := by
          rw [←hw k]
          exact Int.gcd_dvd_right _ _
        have dT : (g:ℤ) ∣ (T:ℤ) := by
          simpa using dvd_sub (di 1) (di 0)
        have xz : (S (i+1):ℤ)*g=S i := by exact_mod_cast xs
        refine ⟨eqg ▸ lg,eqg ▸ d0,eqg ▸ (Int.natCast_dvd_natCast.mp dT),eqg ▸ xs,?_⟩
        linear_combination (g:ℤ)*al-(T:ℤ)*bs+(j:ℤ)*xz
  let n := j-(R-6)
  have nj : n+(R-6)=j := by dsimp [n]; omega
  have back (k : ℕ) (hk : k ≤ R-6) :
      0<S (j-k) ∧ C (j-k)*T=(S (j-k):ℤ)*j := by
    induction k with
    | zero => simpa using And.intro sj aligned
    | succ k ih =>
      let i := j-(k+1)
      have e : i+1=j-k := by dsimp [i]; omega
      obtain ⟨sp,al⟩ := ih (by omega)
      rw [←e] at sp al
      obtain ⟨lg,_,_,xs,bs⟩ := prev i (by dsimp [i]; omega) (by dsimp [i]; omega) sp al
      exact ⟨xs ▸ Nat.mul_pos sp (by omega),bs⟩
  have each (i : ℕ) (hi : i<R-6) :
      2≤G (n+i) ∧ G (n+i) ∣ n+i ∧ G (n+i) ∣ T ∧ S (n+i+1)*G (n+i)=S (n+i) := by
    let k := j-(n+i+1)
    have eq : j-k=n+i+1 := by dsimp [k]; omega
    obtain ⟨sp,al⟩ := back k (by dsimp [k]; omega)
    rw [eq] at sp al
    obtain ⟨h1,h2,h3,h4,_⟩ := prev (n+i) (by omega) (by omega) sp al
    exact ⟨h1,h2,h3,h4⟩
  have prod (k : ℕ) (hk : k≤R-6) :
      (∏ i ∈ Finset.range k, G (n+i))*S (n+k)=S n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have xs := (each k (by omega)).2.2.2
      rw [Finset.prod_range_succ, Nat.add_succ, mul_assoc, Nat.mul_comm (G _), xs,ih (by omega)]
  have has : T ∣ j*S j := by
    apply Int.natCast_dvd_natCast.mp
    exact ⟨C j,by push_cast; nlinarith only [aligned]⟩
  have div : T ∣ j.gcd T*S j := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd has (dvd_mul_right _ _)
  have supp := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right j hT) sj) div
  refine ⟨n,fun i=>G (n+i),fun i hi=>⟨(each i hi).1,(each i hi).2.1,(each i hi).2.2.1⟩,?_⟩
  rw [nj]
  refine Nat.le_of_mul_le_mul_right (c:=S j) ?_ sj
  have exactprod := prod (R-6) le_rfl
  rw [nj] at exactprod
  rw [exactprod,Nat.mul_assoc]
  exact (bound n).trans (Nat.mul_le_mul_left 6 supp)

/-- At odd offsets there are at most 31 numerators per seed and reduced denominator, and at most one for R ≥ 13. -/
def H1 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R+3 ≤ T → 2^R ≤ 24576*T →
  (∃ n : ℕ, ∃ g : ℕ → ℕ,
    (∀ i < R-6, 2 ≤ g i ∧ g i ∣ n+i ∧ g i ∣ T) ∧
    (∏ i ∈ Finset.range (R-6), g i) ≤ 6*((n+(R-6)).gcd T)) → R%2=1 →
  ∀ (v : ℤ) (s : ℕ), (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) → s ≤ 6*T →
  let o : ℕ := if v = -1 ∨ v = 1 then 0 else 1
  o*T ≤ s → ((R:ℤ)-5)*s-v*T < 6*T →
  (12 ≤ R → v=1 ∧ 0<s ∧ ((R:ℤ)-7)*(s:ℤ)<T ∧
    ∃ g : ℕ, g ∣ T ∧ R-6 ≤ g ∧ g ≤ (R+6)^2+6 ∧ T ≤ s*g ∧ s*g ≤ 6*T) →
  let x := (s:ℚ)/T
  let F : ℕ → ℤ × ℕ × ℕ := Nat.rec (v,1,0) (fun j z =>
      if j=0 then z else
        let g := z.1.gcd (j:ℤ)
        ((if g=1 then z.1+j+R else z.1/(g:ℤ)), z.2.1*g,
          (if g=1 then z.2.2+z.2.1 else z.2.2)))
  (31 < x.den ∧ Odd x.den ∧ (R < 12 → 67 ≤ x.den →
    let k := (x.den-3).log2-2
    x.num = (-(x.den:ℤ)*(F (2^(k+2)+3)).2.2)%((2:ℤ)^(k+6))) ∧ (∀ k e : ℕ, 2^(k+2)+3 ≤ x.den → 2^e ∣ (F (2^(k+2)+3)).2.1 →
    (2:ℤ)^e ∣ x.num+(x.den:ℤ)*(F (2^(k+2)+3)).2.2) ∧ ∃ c : Fin 31, (12 ≤ R → c.val=0) ∧ x.num-(o:ℤ)*x.den =
    if x.den < 7 then (c.val:ℤ) else
      let k := (x.den-3).log2-2
      let d : ℤ := 2^(k+1)
      (-(x.den:ℤ)*((F (2^(k+2)+3)).2.2+o:ℕ))%d + c.val*d) →
  let walk : ℕ → ℤ × ℕ := Nat.rec (v,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  ¬ (walk T = (v + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
    ∀ j : Fin T,
      let m : ℤ := (j.val : ℤ) + 1
      let z := walk j.val
      let δ := z.1 * T - (z.2 : ℤ) * m
      z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
        (δ ≠ 0 → ∀ k : Fin δ.natAbs,
          (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m))

/-- The remaining even offsets also have only the four ordinary signed seeds. -/
def H2 : Prop :=
  ∀ R T : ℕ, 4 ≤ R → 0 < T → R+3 ≤ T → 2^R ≤ 24576*T →
  (∃ n : ℕ, ∃ g : ℕ → ℕ,
    (∀ i < R-6, 2 ≤ g i ∧ g i ∣ n+i ∧ g i ∣ T) ∧
    (∏ i ∈ Finset.range (R-6), g i) ≤ 6*((n+(R-6)).gcd T)) → R%2=0 →
  ∀ (v : ℤ) (s : ℕ), (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) → s ≤ 6*T →
  let o : ℕ := if v = -1 ∨ v = 1 then 0 else 1
  o*T ≤ s → ((R:ℤ)-5)*s-v*T < 6*T →
  (12 ≤ R → v=1 ∧ 0<s ∧ ((R:ℤ)-7)*(s:ℤ)<T ∧
    ∃ g : ℕ, g ∣ T ∧ R-6 ≤ g ∧ g ≤ (R+6)^2+6 ∧ T ≤ s*g ∧ s*g ≤ 6*T) →
  let walk : ℕ → ℤ × ℕ := Nat.rec (v,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  ¬ (walk T = (v + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
    ∀ j : Fin T,
      let m : ℤ := (j.val : ℤ) + 1
      let z := walk j.val
      let δ := z.1 * T - (z.2 : ℤ) * m
      z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
        (δ ≠ 0 → ∀ k : Fin δ.natAbs,
          (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m))

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2.H2 := by
  rintro h1 h2 R u T N hR hu hT hspace hexp htail ⟨x,hx,hzero⟩
  let a := sequence R u
  let K := N+3
  let base := K*T-2
  have large : N+3 ≤ K*T := Nat.le_mul_of_pos_right K hT
  have baseEq : base+2 = K*T := by dsimp [base]; omega
  have late (j : ℕ) : N ≤ base+j := by omega
  let S (j : ℕ) := a (base+j+T)-a (base+j)
  let C (j : ℕ) : ℤ := (a (base+j) : ℤ) - (K : ℤ)*S j
  have bound (j : ℕ) : S j ≤ 6*T := progression_slope_bound (late j) htail
  have lift (j k : ℕ) : a (base+j+k*T) = a (base+j)+k*S j :=
    A262922.affine_of_second_differences htail (late j) k
  have per (j : ℕ) : S (j+T) = S j := by
    have e := htail (base+j) (late j)
    change a (base+j+2*T)+a (base+j) = 2*a (base+j+T) at e
    dsimp only [S]
    rw [show base+(j+T)=base+j+T by omega, show base+j+T+T=base+j+2*T by omega]
    omega
  have flatpos (j : ℕ) (h : S j = 0) : 0 < C j := by
    simpa [C,h,a] using (show (0 : ℤ) < (a (base+j) : ℕ) by exact_mod_cast positive hu R (base+j))
  have edge (j : ℕ) :
      (C j*T = (S j : ℤ)*j ∧ S (j+1) = 0 ∧ 0 < C (j+1) ∧
        C (j+1)*((S j).gcd T : ℤ) = S j ∧ C (j+1) ≤ S j) ∨
      (C j*T ≠ (S j : ℤ)*j ∧ ∃ g : ℕ, 0 < g ∧
        (∀ i : ℤ, (C j+i*S j).gcd ((j : ℤ)+i*T) = g) ∧
        ((g = 1 ∧ S (j+1) = S j+T ∧ C (j+1) = C j+j+R) ∨
         (2 ≤ g ∧ S (j+1)*g = S j ∧ C (j+1)*g = C j))) := by
    apply signed_affine_edge (a:=a (base+j)) (c:=a (base+(j+1))) (K:=K)
      (positive hu R _) (positive hu R _) (by omega) hT
    intro k
    rw [← lift j k, ← lift (j+1) k]
    rw [show base+(j+1)+k*T=base+j+k*T+1 by omega,
      show K*T+j+k*T=base+j+k*T+2 by omega]
    exact OMA.S_oeis_a262922.sequence.eq_2 R u _
  let path (s : ℕ) : ℕ → ℤ × ℕ := Nat.rec (C 1,s) (fun j z =>
    let m : ℤ := (j : ℤ) + 1
    let g := z.1.gcd m
    if z.1 * T = (z.2 : ℤ) * m then ((z.2 / z.2.gcd T : ℕ), 0)
    else if g = 1 then (z.1 + m + R, z.2 + T)
    else (z.1 / (g : ℤ), z.2 / g))
  let walk := path (S 1)
  let Good (s : ℕ) : Prop :=
    let walk := path s
    walk T = (C 1 + s, s) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
      ∀ j : Fin T,
        let m : ℤ := (j.val : ℤ) + 1
        let z := walk j.val
        let δ := z.1 * T - (z.2 : ℤ) * m
        z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
          (δ ≠ 0 → ∀ k : Fin δ.natAbs,
            (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m)
  have trace (j : ℕ) : walk j = (C (j+1), S (j+1)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (let z := walk j; let m : ℤ := (j : ℤ)+1; let g := z.1.gcd m
              if z.1*T = (z.2 : ℤ)*m then (((z.2 / z.2.gcd T : ℕ) : ℤ), 0)
              else if g=1 then (z.1+m+R,z.2+T) else (z.1 / (g : ℤ), z.2/g)) = _
      rw [ih]
      dsimp only
      rcases edge (j+1) with ⟨hp,hz,hpos,hm,_⟩ | ⟨hn,g,hg,hw,ops⟩
      · push_cast at hp
        rw [if_pos hp,hz]
        have fac : 0 < (S (j+1)).gcd T := Nat.gcd_pos_of_pos_right _ hT
        have dvd : (S (j+1)).gcd T ∣ S (j+1) := Nat.gcd_dvd_left _ _
        have intprod : ((S (j+1) / (S (j+1)).gcd T : ℕ) : ℤ) * (S (j+1)).gcd T = S (j+1) := by
          exact_mod_cast Nat.div_mul_cancel dvd
        have val := mul_right_cancel₀ (by exact_mod_cast fac.ne' : ((S (j+1)).gcd T : ℤ) ≠ 0) (intprod.trans hm.symm)
        rw [val]
      · push_cast at hn
        rw [if_neg hn]
        have ge := hw 0
        simp only [zero_mul,add_zero,Nat.cast_add,Nat.cast_one] at ge
        rw [ge]
        rcases ops with ⟨hg1,hs,hc⟩ | ⟨hg2,hs,hc⟩
        · rw [if_pos hg1,hs,hc]
          push_cast
          rfl
        · rw [if_neg (by omega : g ≠ 1)]
          have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
          have vq : C (j+1) / (g : ℤ) = C (j+1+1) := by
            rw [← hc, Int.mul_ediv_cancel _ hgZ]
          have sq : S (j+1)/g = S (j+1+1) := by rw [← hs,Nat.mul_div_cancel _ hg]
          rw [vq,sq]
  have zeroSeed : ∃ j : Fin T, S (j.val+1) = 0 := by
    have step := A262922.affine_of_second_differences htail hx
    have zlift (k : ℕ) : a (x+k*T) = a x := by simpa [a,hzero] using step k
    have zz : S (x+2) = 0 := by
      dsimp only [S]
      rw [show base+(x+2)=x+K*T by omega, show x+K*T+T=x+(K+1)*T by ring,
        zlift (K+1),zlift K,Nat.sub_self]
    have rp (i k : ℕ) : S (i+k*T)=S i := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]
    let r := (x+1)%T
    refine ⟨⟨r,Nat.mod_lt _ hT⟩,?_⟩
    change S (r+1) = 0
    have dec := Nat.mod_add_div (x+1) T
    have atx : r+1+((x+1)/T)*T=x+2 := by dsimp [r]; rw [Nat.mul_comm ((x+1)/T) T]; omega
    rw [← rp (r+1) ((x+1)/T),atx,zz]
  have works : Good (S 1) := by
    change walk T = (C 1 + S 1, S 1) ∧ (∃ j : Fin T, (walk j.val).2 = 0) ∧
        ∀ j : Fin T,
          let m : ℤ := (j.val : ℤ) + 1
          let z := walk j.val
          let δ := z.1 * T - (z.2 : ℤ) * m
          z.2 ≤ 6*T ∧ (z.2 = 0 → 0 < z.1) ∧
            (δ ≠ 0 → ∀ k : Fin δ.natAbs,
              (z.1 + (k.val : ℤ) * z.2).gcd (m + (k.val : ℤ) * T) = z.1.gcd m)
    refine ⟨?_,?_,?_⟩
    · rw [trace,show T+1=1+T by omega,per]
      have h := lift 1 1
      simp only [one_mul] at h
      dsimp only [C]
      rw [show base+(1+T)=base+1+T by omega,per,h]
      push_cast
      congr 1
      ring
    · obtain ⟨j,hj⟩ := zeroSeed
      exact ⟨j,by rw [trace]; exact hj⟩
    · intro j
      rw [trace]
      dsimp only
      refine ⟨bound _,flatpos _,?_⟩
      intro hd k
      rcases edge (j.val+1) with ⟨hp,_⟩ | ⟨_,g,_,hw,_⟩
      · push_cast at hp
        exact (hd (sub_eq_zero.mpr hp)).elim
      · have hk := hw (k.val : ℤ)
        have h0 := hw 0
        simp only [zero_mul,add_zero] at h0
        push_cast at hk h0
        exact hk.trans h0.symm
  have drift (j : ℕ) : C (j+T)=C j+S j := by
    have e := lift j 1
    simp only [one_mul] at e
    dsimp only [C]
    rw [show base+(j+T)=base+j+T by omega,per,e]
    push_cast
    ring
  obtain ⟨jflat,hflat⟩ := zeroSeed
  obtain ⟨allEnergy,nz,energy,high⟩ := origin_constraints hR hT C S bound per drift
    ⟨jflat.val+1,hflat,flatpos _ hflat⟩ edge
  let v := C 1
  let n := S 1
  let o : ℕ := if v = -1 ∨ v = 1 then 0 else 1
  have seed : (v = -1 ∨ v = 1 ∨ v = (R : ℤ)-1 ∨ v = (R : ℤ)+1) ∧ o*T ≤ n := by
    rcases edge 0 with ⟨hz,_⟩ | ⟨_,g,hg,hw,ops⟩
    · simp only [Nat.cast_zero,mul_zero] at hz
      exact False.elim (nz ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hT.ne')))
    · have ge := hw 0
      simp only [zero_mul,add_zero,Nat.cast_zero,Int.gcd_zero_right] at ge
      subst g
      rcases ops with ⟨one,hs,hc⟩ | ⟨_,_,hc⟩
      · have vs := ordinary_seed (a:=C 0) (v:=v) hg (Or.inl ⟨one,by simpa [v] using hc⟩)
        refine ⟨vs,?_⟩
        dsimp only [o,n]
        split <;> simp [hs]
      · have vs := ordinary_seed (R:=0) (a:=C 0) (v:=v) hg (Or.inr hc)
        have ids : v = -1 ∨ v = 1 := by norm_num at vs; tauto
        exact ⟨ids.imp_right Or.inl,by simp [o,ids]⟩
  have highSeed (big : 12 ≤ R) : v=1 ∧ 0<n ∧ ((R:ℤ)-7)*(n:ℤ)<T ∧
      ∃ g : ℕ, g ∣ T ∧ R-6 ≤ g ∧ g ≤ (R+6)^2+6 ∧ T ≤ n*g ∧ n*g ≤ 6*T := by
    obtain ⟨cb,up,sharp⟩ := high big
    rcases edge 0 with ⟨hz,_⟩ | ⟨_,g,_,hw,ops⟩
    · simp only [Nat.cast_zero,mul_zero] at hz
      exact False.elim (nz ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hT.ne')))
    have ge := hw 0
    simp only [zero_mul,add_zero,Nat.cast_zero,Int.gcd_zero_right] at ge
    have gh : (g:ℤ)=C 0 := by rw [←ge,Int.natAbs_of_nonneg (by omega)]
    rcases ops with ⟨one,_,_⟩ | ⟨_,hs,hc⟩
    · omega
    · rw [←gh] at hc
      have gne : (g:ℤ) ≠ 0 := by omega
      have vc : v=1 := mul_right_cancel₀ gne (by simpa only [one_mul,v] using hc)
      have np : 0<n := by
        have hp : 0 < n*g := by change 0<S 1*g; rw [show S 1*g=S 0 from hs]; exact lt_of_lt_of_le hT up
        exact Nat.pos_of_mul_pos_right hp
      have sz : (n:ℤ)*C 0 = S 0 := by rw [←gh]; exact_mod_cast hs
      have w : ((R:ℤ)-7)*(T:ℤ) < C 0*T := (mul_le_mul_of_nonneg_left (by exact_mod_cast up) (by omega : (0:ℤ)≤R-7)).trans_lt sharp
      have low : (R:ℤ)-7 < C 0 := lt_of_mul_lt_mul_right w (by positivity : (0:ℤ)≤T)
      have val : C 1 ≤ R+1 := by rcases seed.1 with h|h|h|h <;> dsimp only [v] at h <;> omega
      have upperC := intercept_upper hT hspace C S bound per drift val edge
      have ub : (g:ℤ) ≤ ((R:ℤ)+6)^2+6 := by linarith
      have ng := hw 1
      simp only [one_mul,Nat.cast_zero,zero_add] at ng
      have dv : g ∣ T := by
        apply Int.natCast_dvd_natCast.mp
        rw [←ng]
        exact Int.gcd_dvd_right _ _
      rw [←sz] at sharp
      have hh : (((R:ℤ)-7)*(n:ℤ))*C 0 < (T:ℤ)*C 0 := by nlinarith only [sharp]
      refine ⟨vc,np,lt_of_mul_lt_mul_right hh (by omega : (0:ℤ) ≤ C 0),g,dv,by omega,by exact_mod_cast ub,?_,?_⟩
      · change T ≤ S 1*g
        rwa [hs]
      · change S 1*g ≤ 6*T
        rw [hs]
        exact bound 0
  have block := terminal_block hT C S bound per ⟨jflat.val+1,hflat⟩ allEnergy edge
  by_cases odd : R%2=1
  · apply h1 R T hR hT hspace hexp block odd v n seed.1 (bound 1) seed.2 energy highSeed _ works
    let xj (j : ℕ) := (S j:ℚ)/T
    have law := normalized_walk hT C S edge
    have upper (j : ℕ) : xj j ≤ 6 := (div_le_iff₀ (by exact_mod_cast hT)).2 (by exact_mod_cast bound j)
    have cap (j : ℕ) (_ : 1 ≤ j) : (xj j).den ≤ T := normalized_cap hT
    have od := odd_origin (T:=T) (b:=C) (s:=xj) law hR odd
      (fun j _ => ⟨by dsimp [xj]; positivity,upper j⟩) cap seed.1
    let F : ℕ → ℤ × ℕ × ℕ := Nat.rec (v,1,0) (fun j z =>
      if j=0 then z else
        let g := z.1.gcd (j:ℤ)
        ((if g=1 then z.1+j+R else z.1/(g:ℤ)), z.2.1*g,
          (if g=1 then z.2.2+z.2.1 else z.2.2)))
    have ff (m : ℕ) (mp : 0 < m) :
        let z := F m
        let g := z.1.gcd (m:ℤ)
        F (m+1) = ((if g=1 then z.1+m+R else z.1/(g:ℤ)),z.2.1*g,
          (if g=1 then z.2.2+z.2.1 else z.2.2)) := by
      change (if m=0 then _ else _) = _
      rw [if_neg mp.ne']
    have hv := numerator_sieve (T:=T) (b:=C) (s:=xj) law odd cap od F rfl ff
    have pos : (0:ℚ)<T := by exact_mod_cast hT
    have lower : (o:ℚ) ≤ xj 1 := (le_div_iff₀ pos).mpr (by exact_mod_cast seed.2)
    have tight (hr : 12 ≤ R) : 5*xj 1 < 1 := by
      obtain ⟨_,_,sharp,_⟩ := highSeed hr
      have coeff : (5:ℤ) ≤ (R:ℤ)-7 := by omega
      have comp := mul_le_mul_of_nonneg_right coeff (show (0:ℤ)≤n by positivity)
      dsimp only [xj]
      rw [mul_div_assoc',div_lt_iff₀ pos,one_mul]
      exact_mod_cast (show (5:ℤ)*n<T by omega)
    have choice := scaled_choice o od lower (upper 1) tight
      (fun k => (F (2^(k+2)+3)).2.2) (fun k hk => (hv k hk).1)
    have single (sm : R<12) (large : 67 ≤ (xj 1).den) :
        let q := (xj 1).den
        let k := (q-3).log2-2
        (xj 1).num = (-(q:ℤ)*(F (2^(k+2)+3)).2.2)%((2:ℤ)^(k+6)) := by
      have base : 1024 ∣ (F 67).2.1 := by
        rcases (show R=5 ∨ R=7 ∨ R=9 ∨ R=11 by omega) with rfl|rfl|rfl|rfl <;>
          rcases seed.1 with h|h|h|h <;> dsimp only [F] <;> rw [h] <;> decide +kernel
      let q := (xj 1).den
      let k := (q-3).log2-2
      have nz : q-3 ≠ 0 := by dsimp [q]; omega
      have lg : 6 ≤ (q-3).log2 := (Nat.le_log2 nz).mpr (by dsimp only [q]; norm_num; omega)
      have ke : k+2=(q-3).log2 := by dsimp [k]; omega
      have le := Nat.log2_self_le nz
      have lt := Nat.lt_log2_self (n:=q-3)
      rw [←ke] at le lt
      have bigM : 64 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤k+2)
      have dbl : 2^(k+2+1)=2^(k+2)*2 := pow_succ _ _
      have size : (2:ℕ)^(k+6)=2^(k+2)*16 := by rw [show k+6=k+2+4 by omega,pow_add]; norm_num
      have hden := (xj 1).den_pos
      have dv := (hv k (by change 2^(k+2)+3≤q; omega)).2.2 (by omega) base
      have qp : (0:ℚ)<q := by exact_mod_cast hden
      have pn : (((xj 1).num:ℚ))=xj 1*q := (div_eq_iff qp.ne').mp (xj 1).num_div_den
      have p0 : 0 ≤ (xj 1).num := by exact_mod_cast (show (0:ℚ)≤(xj 1).num by rw [pn]; dsimp [xj]; positivity)
      have p6 : (xj 1).num ≤ 6*(q:ℤ) := by
        exact_mod_cast (show ((xj 1).num:ℚ)≤6*q by rw [pn]; exact mul_le_mul_of_nonneg_right (upper 1) qp.le)
      have d6 : 6*q<2^(k+6) := by omega
      have ps : (xj 1).num < (2:ℤ)^(k+6) := p6.trans_lt (by exact_mod_cast d6)
      change (xj 1).num = (-(q:ℤ)*(F (2^(k+2)+3)).2.2)%((2:ℤ)^(k+6))
      rw [←Int.emod_eq_of_lt p0 ps]
      apply Int.modEq_iff_dvd.mpr
      simpa only [neg_add_rev,neg_mul,sub_eq_add_neg] using (dvd_neg.mpr dv)
    have sharp (big : 12 ≤ R) : C 1=1 ∧ 0<xj 1 ∧ ((R:ℚ)-7)*xj 1<1 := by
      obtain ⟨one,posn,ineq,_⟩ := highSeed big
      refine ⟨one,div_pos (by exact_mod_cast posn) pos,?_⟩
      dsimp only [xj]
      rw [mul_div_assoc',div_lt_iff₀ pos,one_mul]
      exact_mod_cast ineq
    have above := minimum_denominator (T:=T) (b:=C) (s:=xj) law hR odd
      (fun j _ => ⟨by dsimp [xj]; positivity,upper j⟩) cap seed.1 od sharp
    exact ⟨above,od,single,fun k e hk hd => (hv k hk).2.1 e hd,choice⟩
  · exact h2 R T hR hT hspace hexp block (by omega) v n seed.1 (bound 1) seed.2 energy highSeed works

end OMA.R_oeis_a262922_R2_H2_R1
