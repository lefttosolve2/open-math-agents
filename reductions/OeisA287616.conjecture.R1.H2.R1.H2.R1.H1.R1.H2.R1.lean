import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2606.26035 (the coordinate reflections in §4)

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

private abbrev context (n u v w : ℕ) : Prop :=
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧ u.gcd (v.gcd w) = 1 ∧
    u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 ∧ w % 10 = 1 ∧ v % 6 ≠ 1 ∧
    ¬ (v % 6 = 5 ∧ (u % 4 ≠ v % 4 ∨ 3 * u < v))

private abbrev score (u v w : ℕ) : ℕ :=
  let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
  let badV := if odd ∧ v % 6 = 1 then 0 else 1
  let badW := if odd ∧ w % 10 = 1 then 0 else 1
  let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
  let regretW := if (u + w) % 3 = 0 then 0 else badW
  let evenPenalty := if odd then 0 else 2
  5 * (badV + badW) + regretV + regretW + evenPenalty

private abbrev rank (n u v w : ℕ) : ℕ :=
  score u v w * (3 * (120 * n + 23) + 1) + u + v + w

private abbrev improvement (n u v w : ℕ) : Prop :=
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank n x y z < rank n u v w

/-- Recovering each moving coordinate after multiplication by a denominator
    coprime to the fixed coordinate preserves primitivity. -/
private theorem primitive_of_inverse {x y z a b d t s k : ℕ}
    (primitive : x.gcd (z.gcd y) = 1) (cop : z.Coprime d)
    (first : d * x = t * a + s * b) (second : d * y + t * b = k * a) :
    a.gcd (z.gcd b) = 1 := by
  let g := a.gcd (z.gcd b)
  have ga : g ∣ a := Nat.gcd_dvd_left _ _
  have gz : g ∣ z := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gb : g ∣ b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have gcop : g.Coprime d := cop.coprime_dvd_left gz
  have gx : g ∣ x := gcop.dvd_of_dvd_mul_left (first ▸
    dvd_add (dvd_mul_of_dvd_right ga _) (dvd_mul_of_dvd_right gb _))
  have gy : g ∣ y := by
    apply gcop.dvd_of_dvd_mul_left
    have h : g ∣ k * a - t * b := Nat.dvd_sub (dvd_mul_of_dvd_right ga _) (dvd_mul_of_dvd_right gb _)
    rwa [← second, Nat.add_sub_cancel] at h
  have hold := Nat.dvd_gcd gx (Nat.dvd_gcd gz gy)
  rw [primitive] at hold
  exact Nat.dvd_one.mp hold

private theorem change_score {n u v w a b c : ℕ}
    (old : context n u v w) (same : u % 4 = v % 4)
    (norm : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23)
    (primitive : a.gcd (b.gcd c) = 1)
    (ao : a % 2 = 1) (bo : b % 2 = 1) (co : c % 10 = 1)
    (different : a % 4 ≠ b % 4) : improvement n u v w := by
  obtain ⟨_, _, uo, vo, wo, goodW, badV, _⟩ := old
  have oldScore : score u v w = 6 := by simp [score, uo, vo, wo, goodW, badV, same]
  have oddC : c % 2 = 1 := by omega
  have newScore : score a b c ≤ 5 := by
    by_cases h : b % 6 = 1 <;> simp [score, ao, bo, oddC, co, different, h]
  have sumBound : a + b + c < 3 * (120 * n + 23) + 1 := by
    have ha := Nat.le_self_pow (by decide : 2 ≠ 0) a
    have hb := Nat.le_self_pow (by decide : 2 ≠ 0) b
    have hc := Nat.le_self_pow (by decide : 2 ≠ 0) c
    omega
  have weighted := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1) newScore
  refine ⟨a, b, c, norm, primitive, ?_⟩
  unfold rank
  rw [oldScore]
  omega

set_option maxHeartbeats 1200000 in
/-- Reflect the first and third coordinates while leaving the middle one fixed. -/
private theorem first_third {n u v w : ℕ} (h : context n u v w)
    (same : u % 4 = v % 4) (vfive : v % 6 = 5)
    (integral : u % 3 = w % 3) (different : u % 4 ≠ w % 4)
    (window : 2 * w < 5 * u) : improvement n u v w := by
  let a := (2 * u + w) / 3
  let c := (5 * u - 2 * w) / 3
  have ha : 3 * a = 2 * u + w := by dsimp [a]; omega
  have hc : 3 * c + 2 * w = 5 * u := by dsimp [c]; omega
  have old := h
  obtain ⟨norm, primitive, uo, vo, wo, goodW, _, _⟩ := old
  have za : (3 * (a : ℤ)) ^ 2 = (2 * (u : ℤ) + w) ^ 2 :=
    congrArg (fun x : ℤ => x ^ 2) (by exact_mod_cast ha)
  have zc : (3 * (c : ℤ)) ^ 2 = (5 * (u : ℤ) - 2 * w) ^ 2 := by
    have cast : 3 * (c : ℤ) + 2 * w = 5 * (u : ℤ) := by exact_mod_cast hc
    rw [show 3 * (c : ℤ) = 5 * (u : ℤ) - 2 * w by omega]
  have hnormZ : 15 * (a : ℤ) ^ 2 + 3 * (c : ℤ) ^ 2 = 15 * (u : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 := by
    nlinarith only [za, zc]
  have hnorm : 15 * a ^ 2 + 3 * c ^ 2 = 15 * u ^ 2 + 3 * w ^ 2 := by exact_mod_cast hnormZ
  have cop : v.Coprime 3 := (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr (by omega)).symm
  have pure : a.gcd (v.gcd c) = 1 := primitive_of_inverse (t := 2) (s := 1) (k := 5)
    primitive cop (by omega) (by omega)
  have oddA : a % 2 = 1 := by omega
  have goodC : c % 10 = 1 := by omega
  have newDifferent : a % 4 ≠ v % 4 := by omega
  exact change_score h same (by omega) pure oddA vo goodC newDifferent

set_option maxHeartbeats 1200000 in
/-- Reflect the middle and third coordinates while leaving the first one fixed. -/
private theorem second_third {n u v w : ℕ} (h : context n u v w)
    (same : u % 4 = v % 4) (integral : v % 8 = w % 8) (different : v % 16 ≠ w % 16)
    (window : w ≤ 5 * v) : improvement n u v w := by
  let b := (v + 3 * w) / 4
  let c := (5 * v - w) / 4
  have hb : 4 * b = v + 3 * w := by dsimp [b]; omega
  have hc : 4 * c + w = 5 * v := by dsimp [c]; omega
  have old := h
  obtain ⟨norm, primitive, uo, vo, wo, goodW, _, _⟩ := old
  have zb : (4 * (b : ℤ)) ^ 2 = ((v : ℤ) + 3 * w) ^ 2 :=
    congrArg (fun x : ℤ => x ^ 2) (by exact_mod_cast hb)
  have zc : (4 * (c : ℤ)) ^ 2 = (5 * (v : ℤ) - w) ^ 2 := by
    have cast : 4 * (c : ℤ) + w = 5 * (v : ℤ) := by exact_mod_cast hc
    rw [show 4 * (c : ℤ) = 5 * (v : ℤ) - w by omega]
  have hnormZ : 5 * (b : ℤ) ^ 2 + 3 * (c : ℤ) ^ 2 = 5 * (v : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 := by
    nlinarith only [zb, zc]
  have hnorm : 5 * b ^ 2 + 3 * c ^ 2 = 5 * v ^ 2 + 3 * w ^ 2 := by exact_mod_cast hnormZ
  have copTwo : u.Coprime 2 := (((by decide : Nat.Prime 2).coprime_iff_not_dvd).mpr (by omega)).symm
  have cop : u.Coprime 4 := by simpa only [show 2 * 2 = 4 by decide] using copTwo.mul_right copTwo
  have pure : b.gcd (u.gcd c) = 1 := primitive_of_inverse (t := 1) (s := 3) (k := 5)
    (by rwa [Nat.gcd_left_comm]) cop (by omega) (by omega)
  rw [Nat.gcd_left_comm] at pure
  have oddB : b % 2 = 1 := by omega
  have goodC : c % 10 = 1 := by omega
  have newDifferent : u % 4 ≠ b % 4 := by omega
  exact change_score h same (by omega) pure uo oddB goodC newDifferent

private theorem bad_residue {n u v w : ℕ} (h : context n u v w) : v % 6 = 5 := by
  obtain ⟨norm, _, _, vo, _, _, bad, _⟩ := h
  by_contra hv
  have dvd : 3 ∣ v := by omega
  obtain ⟨j, rfl⟩ := dvd
  have sq : 5 * (3 * j) ^ 2 = 3 * (15 * j ^ 2) := by ring
  rw [sq] at norm
  omega

private abbrev noSecondThird (v w : ℕ) : Prop :=
  ¬ (v % 8 = w % 8 ∧ v % 16 ≠ w % 16 ∧ w ≤ 5 * v)

/-- Below the first–third cutoff, a residual point must also fail its residue test. -/
def H1 : Prop := ∀ n u v w : ℕ, context n u v w → v ≤ u →
  2 * w < 5 * u → (u % 3 ≠ w % 3 ∨ u % 4 = w % 4) →
  noSecondThird v w → improvement n u v w

/-- Above the first–third cutoff, the middle–third reflection still removes some points. -/
def H2 : Prop := ∀ n u v w : ℕ, context n u v w → v ≤ u →
  5 * u ≤ 2 * w → noSecondThird v w → improvement n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro low high n u v w h order
  change improvement n u v w
  have current : context n u v w := h
  have vfive := bad_residue current
  have same : u % 4 = v % 4 := by
    by_contra different
    exact current.2.2.2.2.2.2.2 ⟨vfive, Or.inl different⟩
  by_cases mv : v % 8 = w % 8 ∧ v % 16 ≠ w % 16 ∧ w ≤ 5 * v
  · exact second_third current same mv.1 mv.2.1 mv.2.2
  by_cases window : 2 * w < 5 * u
  · by_cases mu : u % 3 = w % 3 ∧ u % 4 ≠ w % 4
    · exact first_third current same vfive mu.1 mu.2 window
    · have blocked : u % 3 ≠ w % 3 ∨ u % 4 = w % 4 := by tauto
      exact low n u v w current order window blocked mv
  · exact high n u v w current order (by omega) mv

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
