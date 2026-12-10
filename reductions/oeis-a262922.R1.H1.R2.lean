import OMAReductions.R_oeis_a262922_R1
import Mathlib

/-!
# Lane classification for A262922, all-positive-slope case (step R1.H1)

From the template hypotheses of `OMA.R_oeis_a262922_R1.H1` (lanes are affine
with positive slopes) we classify every residue class: it is either a pure ADD
lane (gcd = 1 at every element, value and slope step up by the target) or a
pure DIV lane (a constant g >= 2 divides the target at every element and the
lane value is g times the next lane's value).  No "eventually": both hold for
every k >= 0.
-/

open OMA.S_oeis_a262922

namespace OMA.R_oeis_a262922_R1_H1_R2

/-- lane slope: the template difference. -/
private abbrev sn {T : ℕ} (d : ℕ → Fin (6*T+1)) (n : ℕ) : ℕ := (d n).val
/-- lane intercept: the value at the lane's first element. -/
private abbrev An (R u N : ℕ) (n : ℕ) : ℕ := sequence R u (N + n)
/-- the target index of lane n's k-th element (at k = 0). -/
private abbrev cn (N : ℕ) (n : ℕ) : ℕ := N + n + 2
/-- the invariant F_n = T * A_n - s_n * c_n, in ℤ. -/
private def Fn {T : ℕ} (d : ℕ → Fin (6*T+1)) (R u N n : ℕ) : ℤ :=
  (T : ℤ) * (An R u N n : ℤ) - (sn d n : ℤ) * (cn N n : ℤ)

section Basic

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

theorem iter_d (hd : ∀ n, d (n + T) = d n) (n k : ℕ) : d (n + k * T) = d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n + (k + 1) * T = (n + k * T) + T := by ring
    rw [h1, hd, ih]

/-- Every lane is an arithmetic progression in k. -/
theorem lane_affine (hstep : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (hd : ∀ n, d (n + T) = d n) (n k : ℕ) :
    sequence R u (N + n + k * T) = An R u N n + k * sn d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : N + n + (k + 1) * T = N + (n + k * T) + T := by ring
    rw [h1, hstep (n + k * T),
      show d (n + k * T) = d n from iter_d hd n k,
      show N + (n + k * T) = N + n + k * T from by ring, ih]
    ring

/-- Values are positive. -/
theorem seq_pos (hu : 0 < u) (m : ℕ) : 0 < sequence R u m := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    show (let previous := sequence R u m
          let dd := Nat.gcd previous (m + 2)
          if dd = 1 then previous + (m + 2) + R else previous / dd) > 0
    dsimp only
    split
    · omega
    · exact Nat.div_pos (Nat.gcd_le_left _ ih) (Nat.gcd_pos_of_pos_right _ (by omega))

/-- The step at Lean index m, as a clean case disjunction. -/
theorem step_cases (m : ℕ) :
    (Nat.gcd (sequence R u m) (m + 2) = 1 ∧
      sequence R u (m + 1) = sequence R u m + (m + 2) + R) ∨
    (2 ≤ Nat.gcd (sequence R u m) (m + 2) ∧
      sequence R u (m + 1) = sequence R u m / Nat.gcd (sequence R u m) (m + 2)) := by
  by_cases h : Nat.gcd (sequence R u m) (m + 2) = 1
  · refine Or.inl ⟨h, ?_⟩
    have hout : sequence R u (m + 1) = sequence R u m + (m + 2) + R := by
      show (let previous := sequence R u m
            let dd := Nat.gcd previous (m + 2)
            if dd = 1 then previous + (m + 2) + R else previous / dd) = _
      dsimp only
      rw [if_pos h]
    exact hout
  · refine Or.inr ⟨?_, ?_⟩
    have hGpos : 1 ≤ Nat.gcd (sequence R u m) (m + 2) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    omega
    have hout : sequence R u (m + 1) = sequence R u m / Nat.gcd (sequence R u m) (m + 2) := by
      show (let previous := sequence R u m
            let dd := Nat.gcd previous (m + 2)
            if dd = 1 then previous + (m + 2) + R else previous / dd) = _
      dsimp only
      rw [if_neg h]
    exact hout

/-- The gcd at any element of lane n divides `F n`. -/
theorem gcd_dvd_Fn (hstep : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (hd : ∀ n, d (n + T) = d n) (n k : ℕ) :
    (Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) : ℤ) ∣ Fn d R u N n := by
  have hl : sequence R u (N + n + k * T) = An R u N n + k * sn d n :=
    lane_affine hstep hd n k
  have hd1 : (Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) : ℤ) ∣
      (T : ℤ) * (sequence R u (N + n + k * T) : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left _ _).mul_left _)
  have hd2 : (Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) : ℤ) ∣
      (sn d n : ℤ) * ((N + n + k * T + 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right _ _).mul_left _)
  have hcomb : (T : ℤ) * (sequence R u (N + n + k * T) : ℤ) -
      (sn d n : ℤ) * ((N + n + k * T + 2 : ℕ) : ℤ) = Fn d R u N n := by
    unfold Fn
    rw [hl]
    push_cast
    ring
  rw [← hcomb]
  exact dvd_sub hd1 hd2

end Basic

section Reset

/-! ### The reset case `F = 0` is impossible

If `F n = 0` then every lane value is proportional to its target: writing
`s = p * g₀` and `T = q * g₀` with `g₀ = gcd s T`, the value at the k-th
element is `p * w` and the target `q * w` with `w = (c + k*T)/q`, so the gcd
is `w`, which grows.  Two large elements are divisions whose output is the
constant `p` on both, but the output lane has positive slope: contradiction. -/

/-- `F n = 0` contradicts the lane structure (positive slopes everywhere). -/
theorem Fn_ne {R u T N : ℕ} {d : ℕ → Fin (6*T+1)} (hT : 0 < T) (hu : 0 < u)
    (hstep : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (hd : ∀ n, d (n + T) = d n) (hpos : ∀ n, 0 < (d n).val)
    (n : ℕ) (hF : Fn d R u N n = 0) : False := by
  unfold Fn at hF
  have hNATEq : T * An R u N n = sn d n * cn N n := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    have hF' := hF
    push_cast at hF'
    linarith [hF']
  -- G = gcd (s n) T; p, q opaque: s = p * G, T = q * G, p coprime q
  set G := Nat.gcd (sn d n) T with hG
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_right _ hT
  obtain ⟨p, hsg, hpq0⟩ : ∃ p : ℕ, sn d n = p * G ∧ p.Coprime (T / G) :=
    ⟨sn d n / G, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm,
      Nat.coprime_div_gcd_div_gcd hGpos⟩
  obtain ⟨q, hTg, hpq, hqpos⟩ : ∃ q : ℕ, T = q * G ∧ p.Coprime q ∧ 0 < q := by
    refine ⟨T / G, (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm, hpq0, ?_⟩
    rcases Nat.eq_zero_or_pos (T / G) with h | h
    · have hZ : T / G * G = T := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      rw [h] at hZ
      omega
    · exact h
  have hqT : q ∣ T := ⟨G, hTg⟩
  -- cancellation of G in T * A = s * c
  have hcan : q * An R u N n = p * cn N n := by
    have h1 : (q * An R u N n) * G = T * An R u N n := by rw [hTg]; ring
    have h2 : (p * cn N n) * G = sn d n * cn N n := by rw [hsg]; ring
    rw [← h1, ← h2] at hNATEq
    exact Nat.eq_of_mul_eq_mul_right hGpos hNATEq
  have hqc : q ∣ cn N n := by
    refine Nat.Coprime.dvd_of_dvd_mul_right hpq.symm ⟨An R u N n, ?_⟩
    rw [mul_comm (cn N n) p]
    exact hcan.symm
  -- proportionality: every lane value times q equals p times its target
  have hAQ : An R u N n * q = p * cn N n := by rw [mul_comm (An R u N n) q]; exact hcan
  have hsq : sn d n * q = p * T := by rw [hsg, hTg]; ring
  have hident : ∀ k : ℕ, (An R u N n + k * sn d n) * q = p * (cn N n + k * T) := by
    intro k
    have h1 : (An R u N n + k * sn d n) * q = An R u N n * q + k * (sn d n * q) := by ring
    rw [h1, hAQ, hsq]
    ring
  -- the gcd at the k-th element is w k = (c + k*T)/q, and the value is p * w k
  have hgw : ∀ k : ℕ, Nat.gcd (An R u N n + k * sn d n) (cn N n + k * T) = (cn N n + k * T) / q ∧
      An R u N n + k * sn d n = p * ((cn N n + k * T) / q) := by
    intro k
    have hqTk : q ∣ cn N n + k * T := Nat.dvd_add hqc (hqT.mul_left k)
    set w := (cn N n + k * T) / q with hwdef
    have hqw : q * w = cn N n + k * T := by
      rw [hwdef, mul_comm q ((cn N n + k * T) / q)]
      exact Nat.div_mul_cancel hqTk
    have hXw : An R u N n + k * sn d n = p * w := by
      have h1 := hident k
      rw [← hqw, show p * (q * w) = p * w * q from by ring] at h1
      exact Nat.eq_of_mul_eq_mul_right hqpos h1
    refine ⟨?_, hXw⟩
    rw [hXw, ← hqw, Nat.gcd_mul_right, show p.gcd q = 1 from hpq, one_mul]
  -- large elements: the gcd is at least 2, so both are divisions with output p
  have hbig : ∀ k : ℕ, 2 * q ≤ k → 2 ≤ (cn N n + k * T) / q := by
    intro k hk
    have hcN : cn N n = N + n + 2 := rfl
    have hA : 2 * q ≤ k * 1 := by omega
    have hB : k * 1 ≤ k * T := Nat.mul_le_mul_left k hT
    have h1 : 2 * q ≤ cn N n + k * T := by omega
    exact Nat.le_div_iff_mul_le hqpos |>.mpr h1
  have hout : ∀ k : ℕ, sequence R u (N + n + k * T + 1) = An R u N (n+1) + k * sn d (n+1) := by
    intro k
    have hl := lane_affine hstep hd (n + 1) k
    convert hl using 1 <;> ring
  have hdivout : ∀ k : ℕ, sequence R u (N + n + k * T + 1) = p ∨ (cn N n + k * T) / q = 1 := by
    intro k
    have hlane : sequence R u (N + n + k * T) = An R u N n + k * sn d n :=
      lane_affine hstep hd n k
    have htarget : N + n + k * T + 2 = cn N n + k * T := by ring
    have hgcd : Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = (cn N n + k * T) / q := by
      rw [hlane, htarget, (hgw k).1]
    rcases step_cases (R := R) (u := u) (N + n + k * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ?_
      rw [← hgcd]
      exact h1
    · refine Or.inl ?_
      have h1' : 2 ≤ (cn N n + k * T) / q := by rw [← hgcd]; exact h1
      rw [h2, hgcd, hlane, (hgw k).2, mul_comm p ((cn N n + k * T) / q)]
      exact Nat.mul_div_cancel_left _ (by omega)
  -- the two large elements both give output p, but the output lane is strictly increasing
  have hb1 : 2 ≤ (cn N n + (2*q) * T) / q := hbig (2*q) (by omega)
  have hb2 : 2 ≤ (cn N n + (2*q + 1) * T) / q := hbig (2*q + 1) (by omega)
  have o1 : sequence R u (N + n + (2*q) * T + 1) = p :=
    (hdivout (2*q)).resolve_right (fun h => by rw [h] at hb1; omega)
  have o2 : sequence R u (N + n + (2*q + 1) * T + 1) = p :=
    (hdivout (2*q + 1)).resolve_right (fun h => by rw [h] at hb2; omega)
  rw [hout (2*q)] at o1
  rw [hout (2*q + 1)] at o2
  have hs'pos : 0 < sn d (n+1) := hpos (n + 1)
  have hring : (2*q) * sn d (n+1) + sn d (n+1) = (2*q + 1) * sn d (n+1) := by ring
  omega

end Reset

section Dichotomy

/-! ### The dichotomy: every lane is pure

Two add elements force the ADD identity on the whole lane; otherwise there is
at most one add element, so among `|F|+2` consecutive elements two carry the
same division factor (every factor divides the nonzero `F`), the affine
difference `X - g*Y` has two roots, hence vanishes identically, and no add is
possible at all: a pure division lane. -/

theorem lane_dichotomy {R u T N : ℕ} {d : ℕ → Fin (6*T+1)} (hT : 0 < T) (hu : 0 < u)
    (hstep : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (hd : ∀ n, d (n + T) = d n) (hpos : ∀ n, 0 < (d n).val)
    (n : ℕ) :
    ((∀ k : ℕ, Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = 1) ∧
       An R u N (n+1) = An R u N n + cn N n + R ∧ sn d (n+1) = sn d n + T) ∨
    (∃ g : ℕ, 1 < g ∧ (∀ k : ℕ, Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = g) ∧
       An R u N (n+1) = An R u N n / g ∧ sn d (n+1) = sn d n / g ∧
       g ∣ cn N n ∧ g ∣ T) := by
  have hlane : ∀ k : ℕ, sequence R u (N + n + k * T) = An R u N n + k * sn d n :=
    fun k => lane_affine hstep hd n k
  have hlout : ∀ k : ℕ, sequence R u (N + n + k * T + 1) = An R u N (n+1) + k * sn d (n+1) := by
    intro k
    have hl := lane_affine hstep hd (n + 1) k
    convert hl using 1; ring
  have hcN : cn N n = N + n + 2 := rfl
  have hvalpos : ∀ k : ℕ, 0 < An R u N (n+1) + k * sn d (n+1) := by
    intro k
    have h := seq_pos (R := R) (u := u) hu (N + n + k * T + 1)
    rw [hlout k] at h
    omega
  -- the add equation at one element, with distributed casts
  have haddEq : ∀ k : ℕ, Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = 1 →
      ((An R u N (n+1) : ℕ) : ℤ) + ((k : ℕ) : ℤ) * ((sn d (n+1) : ℕ) : ℤ) =
      ((An R u N n : ℕ) : ℤ) + ((k : ℕ) : ℤ) * ((sn d n : ℕ) : ℤ) +
      ((cn N n : ℕ) : ℤ) + ((k : ℕ) : ℤ) * ((T : ℕ) : ℤ) + ((R : ℕ) : ℤ) := by
    intro k hg
    rcases step_cases (R := R) (u := u) (N + n + k * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e := h2
      rw [hlout k, hlane k] at e
      push_cast at e ⊢
      omega
    · exact absurd hg (by omega)
  by_cases h2a : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧
      Nat.gcd (sequence R u (N + n + k₁ * T)) (N + n + k₁ * T + 2) = 1 ∧
      Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) = 1
  · obtain ⟨k₁, k₂, hlt, hg₁, hg₂⟩ := h2a
    have e1 := haddEq k₁ hg₁
    have e2 := haddEq k₂ hg₂
    have hslope : sn d (n+1) = sn d n + T := by
      have hz : (((k₂ : ℕ) : ℤ) - ((k₁ : ℕ) : ℤ)) *
          (((sn d (n+1) : ℕ) : ℤ) - ((sn d n : ℕ) : ℤ) - ((T : ℕ) : ℤ)) = 0 := by
        linear_combination e2 - e1
      rcases Int.mul_eq_zero.mp hz with h | h
      · exact absurd h (by push_cast; omega)
      · omega
    have hA' : An R u N (n+1) = An R u N n + cn N n + R := by
      have hsZ : ((sn d (n+1) : ℕ) : ℤ) = ((sn d n : ℕ) : ℤ) + ((T : ℕ) : ℤ) := by
        push_cast; omega
      have hz : ((An R u N (n+1) : ℕ) : ℤ) =
          ((An R u N n : ℕ) : ℤ) + ((cn N n : ℕ) : ℤ) + ((R : ℕ) : ℤ) := by
        linear_combination e1 - ((k₁ : ℕ) : ℤ) * hsZ
      omega
    refine Or.inl ⟨fun k => ?_, hA', hslope⟩
    by_contra hne
    rcases step_cases (R := R) (u := u) (N + n + k * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne h1
    · have e := h2
      rw [hlout k, hlane k] at e
      -- e : Y = X / gcd, so Y <= X, but the ADD identity forces Y = X + t + R > X
      have hgle : (An R u N n + k * sn d n) /
          Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) ≤ An R u N n + k * sn d n :=
        Nat.div_le_self _ _
      have hXpos : 0 < An R u N n + k * sn d n := by
        have h1 := seq_pos (R := R) (u := u) hu (N + n + k * T)
        rw [hlane k] at h1
        omega
      -- the ADD identity at k, in ℕ
      have hiden : An R u N (n+1) + k * sn d (n+1) =
          An R u N n + k * sn d n + (N + n + k * T + 2) + R := by
        have hsN : sn d (n+1) = sn d n + T := hslope
        have hAN : An R u N (n+1) = An R u N n + cn N n + R := hA'
        have hcNeq : cn N n = N + n + 2 := rfl
        rw [hAN, hsN]
        ring
      rw [hiden] at e
      omega
  · push_neg at h2a
    by_cases hprop : ∃ g : ℕ, 1 < g ∧
        ∀ k : ℕ, An R u N n + k * sn d n = g * (An R u N (n+1) + k * sn d (n+1))
    · obtain ⟨g, hg1, hident⟩ := hprop
      have hnoadd : ∀ k : ℕ, Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) ≠ 1 := by
        intro k hadd
        rcases step_cases (R := R) (u := u) (N + n + k * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e := h2
          rw [hlout k, hlane k] at e
          have hX : An R u N n + k * sn d n =
              g * (An R u N (n+1) + k * sn d (n+1)) := hident k
          have hYpos : 1 ≤ An R u N (n+1) + k * sn d (n+1) := hvalpos k
          have hgm : 2 ≤ g := hg1
          have h2Y : 2 * (An R u N (n+1) + k * sn d (n+1)) =
              (An R u N (n+1) + k * sn d (n+1)) + (An R u N (n+1) + k * sn d (n+1)) := by ring
          have hprod : 2 * (An R u N (n+1) + k * sn d (n+1)) ≤
              g * (An R u N (n+1) + k * sn d (n+1)) :=
            Nat.mul_le_mul hgm (Nat.le_refl _)
          -- e : Y = X + t + R, hX : X = g*Y, g*Y >= 2*Y = 2Y > Y : contradiction
          omega
        · omega
      have hgcdall : ∀ k : ℕ,
          Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = g := by
        intro k
        rcases step_cases (R := R) (u := u) (N + n + k * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 (hnoadd k)
        · have e := h2
          rw [hlout k, hlane k] at e
          have hYpos : 0 < An R u N (n+1) + k * sn d (n+1) := hvalpos k
          have hdvd : Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) ∣
              An R u N n + k * sn d n := Nat.gcd_dvd_left _ _
          have hmul : An R u N n + k * sn d n =
              (An R u N n + k * sn d n) / Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) *
                Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) :=
            (Nat.div_mul_cancel hdvd).symm
          rw [← e] at hmul
          have hX : An R u N n + k * sn d n =
              g * (An R u N (n+1) + k * sn d (n+1)) := hident k
          have hkey : (An R u N (n+1) + k * sn d (n+1)) *
              Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) =
              g * (An R u N (n+1) + k * sn d (n+1)) := by
            rw [← hmul]; exact hX
          have hge : Nat.gcd (An R u N n + k * sn d n) (N + n + k * T + 2) = g := by
            refine Nat.eq_of_mul_eq_mul_left hYpos ?_
            rw [Nat.mul_comm g (An R u N (n+1) + k * sn d (n+1))] at hkey
            exact hkey
          rw [hlane k]
          exact hge
      have hA0 : An R u N n = g * An R u N (n+1) := by
        simpa using hident 0
      have hs0 : sn d n = g * sn d (n+1) := by
        have h0 : An R u N n = g * An R u N (n+1) := hA0
        have h1 : An R u N n + sn d n = g * (An R u N (n+1) + sn d (n+1)) := by
          simpa using hident 1
        have hdist : g * (An R u N (n+1) + sn d (n+1)) =
            g * An R u N (n+1) + g * sn d (n+1) := by ring
        omega
      refine Or.inr ⟨g, hg1, hgcdall, ?_, ?_, ?_, ?_⟩
      · exact (Nat.div_eq_of_eq_mul_left (by omega) (by rw [hA0]; ring)).symm
      · exact (Nat.div_eq_of_eq_mul_left (by omega) (by rw [hs0]; ring)).symm
      · have h0 := hgcdall 0
        rw [hlane 0] at h0
        have hd0 : g ∣ N + n + 0 * T + 2 := by
          rw [← h0]
          exact Nat.gcd_dvd_right _ _
        have hcNeq : cn N n = N + n + 0 * T + 2 := by omega
        rw [hcNeq]
        exact hd0
      · have h0 := hgcdall 0
        rw [hlane 0] at h0
        have h1 := hgcdall 1
        rw [hlane 1] at h1
        have hd0 : g ∣ N + n + 0 * T + 2 := by
          rw [← h0]
          exact Nat.gcd_dvd_right _ _
        have hd1 : g ∣ N + n + 1 * T + 2 := by
          rw [← h1]
          exact Nat.gcd_dvd_right _ _
        have hTeq : T = (N + n + 1 * T + 2) - (N + n + 0 * T + 2) := by omega
        rw [hTeq]
        exact Nat.dvd_sub hd1 hd0
    · -- pigeonhole: no two adds, no proportional g: contradiction
      push_neg at hprop
      have hFn : Fn d R u N n ≠ 0 := fun hF => Fn_ne hT hu hstep hd hpos n hF
      have hMpos : 1 ≤ (Fn d R u N n).natAbs := by
        by_contra hcon
        have h0 : (Fn d R u N n).natAbs = 0 := by omega
        exact hFn (Int.natAbs_eq_zero.mp h0)
      set M := (Fn d R u N n).natAbs with hMdef
      set W := Finset.range (M + 2) with hWdef
      set A := W.filter (fun k => Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) = 1) with hAdef
      set S := W.filter (fun k => Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) ≠ 1) with hSdef
      have hAcard : A.card ≤ 1 := by
        by_contra hc
        have h2 : 2 ≤ A.card := by omega
        obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff (s := A) |>.mp (by omega)
        rw [hAdef] at ha hb
        rcases Nat.lt_or_ge a b with hlt | hle
        · exact h2a a b hlt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        · exact h2a b a (by omega) (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
      have hSA : A ⊆ W := Finset.filter_subset _ _
      have hSsub : W \ A ⊆ S := by
        intro k hk
        rw [hSdef]
        have hk' : k ∈ W \ A := hk
        rw [hAdef] at hk'
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hk' ⊢
        exact ⟨hk'.1, fun h => hk'.2 ⟨hk'.1, h⟩⟩
      have hScard : M + 1 ≤ S.card := by
        have h1 : (W \ A).card = W.card - A.card := Finset.card_sdiff_of_subset hSA
        have h2 : W.card = M + 2 := Finset.card_range _
        have h3 := Finset.card_le_card hSsub
        omega
      have hgdvd : ∀ k ∈ S,
          Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) ∣ M := by
        intro k hk
        have hZ := gcd_dvd_Fn hstep hd n k
        have hZ' := Int.natAbs_dvd_natAbs.mpr hZ
        rw [Int.natAbs_natCast] at hZ'
        exact hZ'
      have hmaps : ∀ k ∈ S,
          (Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) - 2) ∈ Finset.range M := by
        intro k hk
        have hne : Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) ≠ 1 :=
          (Finset.mem_filter.mp hk).2
        have hgp : 1 ≤ Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have hle : Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) ≤ M :=
          Nat.le_of_dvd (by omega) (hgdvd k hk)
        simp only [Finset.mem_range]
        omega
      have hTcard : (Finset.range M).card = M := Finset.card_range _
      obtain ⟨k₁, hk₁S, k₂, hk₂S, hne, hfe⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          (f := fun k => Nat.gcd (sequence R u (N + n + k * T)) (N + n + k * T + 2) - 2)
          (s := S) (t := Finset.range M) (by omega)
          (fun k hk => Finset.mem_coe.mpr (hmaps k (Finset.mem_coe.mp hk)))
      have hgne1 : 2 ≤ Nat.gcd (sequence R u (N + n + k₁ * T)) (N + n + k₁ * T + 2) := by
        have hk := hk₁S
        rw [hSdef] at hk
        have h1 : 1 ≤ Nat.gcd (sequence R u (N + n + k₁ * T)) (N + n + k₁ * T + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have h2 := (Finset.mem_filter.mp hk).2
        omega
      have hgne2 : 2 ≤ Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) := by
        have hk := hk₂S
        rw [hSdef] at hk
        have h1 : 1 ≤ Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        have h2 := (Finset.mem_filter.mp hk).2
        omega
      have hg₁ : Nat.gcd (sequence R u (N + n + k₁ * T)) (N + n + k₁ * T + 2) =
          Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) := by omega
      set g := Nat.gcd (sequence R u (N + n + k₁ * T)) (N + n + k₁ * T + 2) with hgdef
      have hdiv₁ : An R u N (n+1) + k₁ * sn d (n+1) = (An R u N n + k₁ * sn d n) / g := by
        rcases step_cases (R := R) (u := u) (N + n + k₁ * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hk := hk₁S
          rw [hSdef] at hk
          exact absurd h1 (Finset.mem_filter.mp hk).2
        · have e := h2
          rw [hlout k₁, hlane k₁] at e
          have hgA : g = Nat.gcd (An R u N n + k₁ * sn d n) (N + n + k₁ * T + 2) := by
            rw [hgdef, hlane k₁]
          rw [← hgA] at e
          exact e
      have hdiv₂ : An R u N (n+1) + k₂ * sn d (n+1) = (An R u N n + k₂ * sn d n) / g := by
        rcases step_cases (R := R) (u := u) (N + n + k₂ * T) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 (Finset.mem_filter.mp hk₂S).2
        · have e := h2
          rw [hlout k₂, hlane k₂] at e
          have hseqA : Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) =
              Nat.gcd (An R u N n + k₂ * sn d n) (N + n + k₂ * T + 2) := by rw [hlane k₂]
          have hg₂seq : g = Nat.gcd (An R u N n + k₂ * sn d n) (N + n + k₂ * T + 2) := by
            rw [← hseqA, ← hg₁, hgdef]
          rw [← hg₂seq] at e
          exact e
      have hdvd₁ : g ∣ An R u N n + k₁ * sn d n := by
        have hgA : g = Nat.gcd (An R u N n + k₁ * sn d n) (N + n + k₁ * T + 2) := by
          rw [hgdef, hlane k₁]
        rw [hgA]
        exact Nat.gcd_dvd_left _ _
      have hdvd₂ : g ∣ An R u N n + k₂ * sn d n := by
        have hseqA : Nat.gcd (sequence R u (N + n + k₂ * T)) (N + n + k₂ * T + 2) =
            Nat.gcd (An R u N n + k₂ * sn d n) (N + n + k₂ * T + 2) := by rw [hlane k₂]
        have hg₂seq : g = Nat.gcd (An R u N n + k₂ * sn d n) (N + n + k₂ * T + 2) := by
          rw [← hseqA, ← hg₁, hgdef]
        rw [hg₂seq]
        exact Nat.gcd_dvd_left _ _
      have hXY₁ : An R u N n + k₁ * sn d n =
          g * (An R u N (n+1) + k₁ * sn d (n+1)) := by
        rw [← Nat.div_mul_cancel hdvd₁, ← hdiv₁]
        ring
      have hXY₂ : An R u N n + k₂ * sn d n =
          g * (An R u N (n+1) + k₂ * sn d (n+1)) := by
        rw [← Nat.div_mul_cancel hdvd₂, ← hdiv₂]
        ring
      -- two roots of an affine function: slopes and intercepts match
      have e1N : An R u N n + k₁ * sn d n =
          g * An R u N (n+1) + k₁ * (g * sn d (n+1)) := by
        rw [hXY₁]; ring
      have e2N : An R u N n + k₂ * sn d n =
          g * An R u N (n+1) + k₂ * (g * sn d (n+1)) := by
        rw [hXY₂]; ring
      have e1 : ((An R u N n : ℕ) : ℤ) + ((k₁ : ℕ) : ℤ) * ((sn d n : ℕ) : ℤ) =
          ((g : ℕ) : ℤ) * ((An R u N (n+1) : ℕ) : ℤ) +
          ((k₁ : ℕ) : ℤ) * (((g : ℕ) : ℤ) * ((sn d (n+1) : ℕ) : ℤ)) := by
        push_cast
        exact_mod_cast e1N
      have e2 : ((An R u N n : ℕ) : ℤ) + ((k₂ : ℕ) : ℤ) * ((sn d n : ℕ) : ℤ) =
          ((g : ℕ) : ℤ) * ((An R u N (n+1) : ℕ) : ℤ) +
          ((k₂ : ℕ) : ℤ) * (((g : ℕ) : ℤ) * ((sn d (n+1) : ℕ) : ℤ)) := by
        push_cast
        exact_mod_cast e2N
      have hs : sn d n = g * sn d (n+1) := by
        have hz : (((k₂ : ℕ) : ℤ) - ((k₁ : ℕ) : ℤ)) *
            (((sn d n : ℕ) : ℤ) - ((g : ℕ) : ℤ) * ((sn d (n+1) : ℕ) : ℤ)) = 0 := by
          linear_combination e2 - e1
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact absurd h (by push_cast; omega)
        · omega
      have hA : An R u N n = g * An R u N (n+1) := by
        have hsZ : ((sn d n : ℕ) : ℤ) = ((g : ℕ) : ℤ) * ((sn d (n+1) : ℕ) : ℤ) := by
          push_cast; omega
        have hz : ((An R u N n : ℕ) : ℤ) =
            ((g : ℕ) : ℤ) * ((An R u N (n+1) : ℕ) : ℤ) := by
          linear_combination e1 - ((k₁ : ℕ) : ℤ) * hsZ
        omega
      obtain ⟨k', hk'⟩ := hprop g hgne1
      exact (hk' (by rw [hA, hs]; ring)).elim
end Dichotomy


section Model

/-! ### The integer model and the two halves of the step -/

/-- The core half: no model data exists when every prime divisor of T is 2 or 3.
The conditions on the lane data `s`, `A`: slopes in [1, 6T], positive values,
periodicity with `A (n+T) = A n + s n`, one slope at least T, the invariant
`T*A n - s n*(N+n+2)` never zero, and every lane pure (ADD: gcd 1 at every
element, value and slope up by the target; DIV: one constant g >= 2 is the gcd
at every element, value and slope divided by g). -/
def H1 : Prop := ∀ (R T N : ℕ) (s A : ℕ → ℕ), 4 ≤ R → 0 < T →
  (∀ p, p.Prime → p ∣ T → p = 2 ∨ p = 3) →
  ¬ ((∀ n, 0 < s n ∧ s n ≤ 6 * T) ∧ (∀ n, 0 < A n) ∧
     (∀ n, s (n + T) = s n) ∧ (∀ n, A (n + T) = A n + s n) ∧
     (∃ n, T ≤ s n) ∧
     (∀ n, (T : ℤ) * (A n : ℤ) - (s n : ℤ) * ((N + n + 2 : ℕ) : ℤ) ≠ 0) ∧
     (∀ n, (∀ k, Nat.gcd (A n + k * s n) (N + n + 2 + k * T) = 1 ∧
              A (n + 1) = A n + (N + n + 2) + R ∧ s (n + 1) = s n + T) ∨
            (∃ g, 1 < g ∧ (∀ k, Nat.gcd (A n + k * s n) (N + n + 2 + k * T) = g) ∧
              A (n + 1) = A n / g ∧ s (n + 1) = s n / g ∧
              g ∣ (N + n + 2) ∧ g ∣ T)))

/-- The complementary half: no model data exists when T has a prime divisor
at least 5. -/
def H2 : Prop := ∀ (R T N : ℕ) (s A : ℕ → ℕ), 4 ≤ R → 0 < T →
  (∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ T) →
  ¬ ((∀ n, 0 < s n ∧ s n ≤ 6 * T) ∧ (∀ n, 0 < A n) ∧
     (∀ n, s (n + T) = s n) ∧ (∀ n, A (n + T) = A n + s n) ∧
     (∃ n, T ≤ s n) ∧
     (∀ n, (T : ℤ) * (A n : ℤ) - (s n : ℤ) * ((N + n + 2 : ℕ) : ℤ) ≠ 0) ∧
     (∀ n, (∀ k, Nat.gcd (A n + k * s n) (N + n + 2 + k * T) = 1 ∧
              A (n + 1) = A n + (N + n + 2) + R ∧ s (n + 1) = s n + T) ∨
            (∃ g, 1 < g ∧ (∀ k, Nat.gcd (A n + k * s n) (N + n + 2 + k * T) = g) ∧
              A (n + 1) = A n / g ∧ s (n + 1) = s n / g ∧
              g ∣ (N + n + 2) ∧ g ∣ T)))

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H1 := by
  intro h1 h2 R u T N hR hu hT d htemp hpos
  obtain ⟨hdper, hstep, -, hhigh⟩ := htemp
  -- the sequence itself carries the model data
  obtain ⟨rhigh, -, hRhigh⟩ := hhigh
  have hmodel : ((∀ n, 0 < (fun n => (d n).val) n ∧ (fun n => (d n).val) n ≤ 6 * T) ∧
      (∀ n, 0 < (fun n => sequence R u (N + n)) n) ∧
      (∀ n, (fun n => (d n).val) (n + T) = (fun n => (d n).val) n) ∧
      (∀ n, (fun n => sequence R u (N + n)) (n + T) = (fun n => sequence R u (N + n)) n +
          (fun n => (d n).val) n) ∧
      (∃ n, T ≤ (fun n => (d n).val) n) ∧
      (∀ n, (T : ℤ) * ((fun n => sequence R u (N + n)) n : ℤ) -
          ((fun n => (d n).val) n : ℤ) * ((N + n + 2 : ℕ) : ℤ) ≠ 0) ∧
      (∀ n, (∀ k, Nat.gcd ((fun n => sequence R u (N + n)) n + k * (fun n => (d n).val) n)
                 (N + n + 2 + k * T) = 1 ∧
               (fun n => sequence R u (N + n)) (n + 1) =
                 (fun n => sequence R u (N + n)) n + (N + n + 2) + R ∧
               (fun n => (d n).val) (n + 1) = (fun n => (d n).val) n + T) ∨
             (∃ g, 1 < g ∧ (∀ k, Nat.gcd ((fun n => sequence R u (N + n)) n + k *
                     (fun n => (d n).val) n) (N + n + 2 + k * T) = g) ∧
               (fun n => sequence R u (N + n)) (n + 1) = (fun n => sequence R u (N + n)) n / g ∧
               (fun n => (d n).val) (n + 1) = (fun n => (d n).val) n / g ∧
               g ∣ (N + n + 2) ∧ g ∣ T))) := by
    refine ⟨fun n => ⟨hpos n, Nat.le_of_lt_succ (d n).isLt⟩,
      fun n => seq_pos (R := R) (u := u) hu (N + n),
      fun n => congrArg Fin.val (hdper n),
      fun n => ?_, ⟨rhigh, hRhigh⟩, fun n => Fn_ne hT hu hstep hdper hpos n, fun n => ?_⟩
    · -- A (n+T) = A n + s n
      have h := hstep n
      show sequence R u (N + (n + T)) = sequence R u (N + n) + (d n).val
      rw [← Nat.add_assoc]
      exact h
    · -- the pure-lane dichotomy, transported to affine form
      rcases lane_dichotomy hT hu hstep hdper hpos n with ⟨hg1, hA1, hs1⟩ |
        ⟨g, hg1, hgd, hA1, hs1, hc, hT'⟩
      · refine Or.inl (fun k => ⟨?_, hA1, hs1⟩)
        have h := hg1 k
        rw [show N + n + k * T + 2 = N + n + 2 + k * T from by ring] at h
        show Nat.gcd (sequence R u (N + n) + k * (d n).val) (N + n + 2 + k * T) = 1
        rw [← lane_affine hstep hdper n k]
        exact h
      · refine Or.inr ⟨g, hg1, fun k => ?_, hA1, hs1, hc, hT'⟩
        have h := hgd k
        rw [show N + n + k * T + 2 = N + n + 2 + k * T from by ring] at h
        show Nat.gcd (sequence R u (N + n) + k * (d n).val) (N + n + 2 + k * T) = g
        rw [← lane_affine hstep hdper n k]
        exact h
  -- split on the prime factorisation of T
  by_cases hsmooth : ∀ p, p.Prime → p ∣ T → p = 2 ∨ p = 3
  · exact h1 R T N (fun n => (d n).val) (fun n => sequence R u (N + n)) hR hT hsmooth hmodel
  · push_neg at hsmooth
    obtain ⟨p, hp, hpdiv, hpnot⟩ := hsmooth
    have hp5 : 5 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpne2 : p ≠ 2 := hpnot.1
      have hpne3 : p ≠ 3 := hpnot.2
      have hpne4 : p ≠ 4 := by
        intro h4
        rw [h4] at hp
        exact absurd hp (by decide)
      omega
    exact h2 R T N (fun n => (d n).val) (fun n => sequence R u (N + n)) hR hT
      ⟨p, hp, hp5, hpdiv⟩ hmodel

end Model

end OMA.R_oeis_a262922_R1_H1_R2
