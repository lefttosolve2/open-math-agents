import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith

/-!
Four one-step descents with a good heptagonal coordinate.

The pair switches are from Cao, Guo, Qiu, Feng and Gao (arXiv:2606.26035,
Section 4). The positive UV case uses the window identified in PR #104381.
The divisibility argument follows the neighboring R1.H2 reduction.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R2

open private score rank rank_drop from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1

private theorem divisor_of_linear_form {d a b c m : ℕ} (r s t : ℤ)
    (h : (m : ℤ) = r * a + s * b + t * c)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : d ∣ m := by
  rw [← Int.natCast_dvd_natCast, h]
  exact Int.dvd_add (Int.dvd_add
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ha) r)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hb) s))
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hc) t)

private theorem primitive_transport {u v w a b c k : ℕ} (h : u.gcd (v.gcd w) = 1)
    (inverse : ∀ d, d ∣ a → d ∣ b → d ∣ c → d ∣ k * u ∧ d ∣ k * v ∧ d ∣ k * w)
    (cancel : ∀ d, d ∣ a → d ∣ b → d ∣ c → d ∣ k → d = 1) :
    a.gcd (b.gcd c) = 1 := by
  have da := Nat.gcd_dvd_left a (b.gcd c)
  have dbc := Nat.gcd_dvd_right a (b.gcd c)
  have db := dbc.trans (Nat.gcd_dvd_left b c)
  have dc := dbc.trans (Nat.gcd_dvd_right b c)
  obtain ⟨dx, dy, dz⟩ := inverse _ da db dc
  have dk : a.gcd (b.gcd c) ∣ (k * u).gcd ((k * v).gcd (k * w)) :=
    Nat.dvd_gcd dx (Nat.dvd_gcd dy dz)
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, h, mul_one] at dk
  exact cancel _ da db dc dk

private theorem gcd_four_of_odd {u : ℕ} (h : u % 2 = 1) : Nat.gcd 4 u = 1 := by
  rcases (show u % 4 = 1 ∨ u % 4 = 3 by omega) with h4 | h4 <;>
    rw [Nat.gcd_rec, h4] <;> decide

private theorem marked_score {u v w : ℕ} (hu : u % 2 = 1)
    (hv : v % 6 = 5) (hw : w % 10 = 1) :
    score u v w = 5 + if u % 4 = v % 4 then 1 else 0 := by
  have vOdd : v % 2 = 1 := by omega
  have wOdd : w % 2 = 1 := by omega
  by_cases h : u % 4 = v % 4 <;> simp [score, hu, vOdd, wOdd, hv, hw, h]

private theorem smaller_rank {n u v w a b c : ℕ}
    (q : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23)
    (start : score u v w = 6)
    (improved : score a b c < 6 ∨ score a b c = 6 ∧ a + b + c < u + v + w) :
    rank n a b c < rank n u v w := by
  rcases improved with lower | ⟨equal, total⟩
  · apply rank_drop q
    rwa [start]
  · unfold rank
    rw [start, equal]
    omega

private theorem window_uv {n u v w : ℕ}
    (q : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (primitive : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 1) (same : u % 4 = v % 4) (small : v ≤ 3 * u) (lt : u < v) :
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w := by
  let a := (u + v) / 2
  let b := (3 * u - v) / 2
  have ha : 2 * a = u + v := by dsimp [a]; omega
  have hb : 2 * b + v = 3 * u := by dsimp [b]; omega
  have qa : (2 * a : ℤ) = u + v := by exact_mod_cast ha
  have qb : (2 * b : ℤ) = 3 * u - v := by
    have h : (2 * b + v : ℤ) = 3 * u := by exact_mod_cast hb
    omega
  have q' : 15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 = 120 * n + 23 := by
    have qz : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 : ℤ) = 120 * n + 23 := by exact_mod_cast q
    have qr : (15 * a ^ 2 + 5 * b ^ 2 + 3 * w ^ 2 : ℤ) = 120 * n + 23 := by
      nlinarith only [qz, congrArg (fun z : ℤ => z ^ 2) qa, congrArg (fun z : ℤ => z ^ 2) qb]
    exact_mod_cast qr
  refine ⟨a, b, w, q', ?_, ?_⟩
  · have coprime : Nat.gcd 2 w = 1 := by
      rw [Nat.gcd_rec, show w % 2 = 1 by omega]
      decide
    refine primitive_transport (k := 2) primitive (fun d da db dc => ⟨?_, ?_, ?_⟩)
      (fun d _ _ dc dk => Nat.dvd_one.mp (coprime ▸ Nat.dvd_gcd dk dc))
    · exact divisor_of_linear_form 1 1 0 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 3 (-1) 0 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 0 2 (by push_cast; omega) da db dc
  · apply smaller_rank q' (by simp [marked_score hu hv hw, same])
    right
    refine ⟨?_, by omega⟩
    have ha4 : a % 4 = b % 4 := by omega
    simp [marked_score (show a % 2 = 1 by omega) (show b % 6 = 5 by omega) hw, ha4]

private theorem window_uw {n u v w : ℕ}
    (q : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (primitive : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 1) (same : u % 4 = v % 4)
    (mod3 : u % 3 = w % 3) (window : 2 * w < 5 * u)
    (gain : u % 4 ≠ w % 4 ∨ u < w) :
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w := by
  let a := (2 * u + w) / 3
  let c := (5 * u - 2 * w) / 3
  have ha : 3 * a = 2 * u + w := by dsimp [a]; omega
  have hc : 3 * c + 2 * w = 5 * u := by dsimp [c]; omega
  have qa : (3 * a : ℤ) = 2 * u + w := by exact_mod_cast ha
  have qc : (3 * c : ℤ) = 5 * u - 2 * w := by
    have h : (3 * c + 2 * w : ℤ) = 5 * u := by exact_mod_cast hc
    omega
  have q' : 15 * a ^ 2 + 5 * v ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
    have qz : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 : ℤ) = 120 * n + 23 := by exact_mod_cast q
    have qr : (15 * a ^ 2 + 5 * v ^ 2 + 3 * c ^ 2 : ℤ) = 120 * n + 23 := by
      nlinarith only [qz, congrArg (fun z : ℤ => z ^ 2) qa, congrArg (fun z : ℤ => z ^ 2) qc]
    exact_mod_cast qr
  refine ⟨a, v, c, q', ?_, ?_⟩
  · have coprime : Nat.gcd 3 v = 1 := by
      rw [Nat.gcd_rec, show v % 3 = 2 by omega]
      decide
    refine primitive_transport (k := 3) primitive (fun d da db dc => ⟨?_, ?_, ?_⟩)
      (fun d _ db _ dk => Nat.dvd_one.mp (coprime ▸ Nat.dvd_gcd dk db))
    · exact divisor_of_linear_form 2 0 1 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 3 0 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 5 0 (-2) (by push_cast; omega) da db dc
  · apply smaller_rank q' (by simp [marked_score hu hv hw, same])
    rw [marked_score (show a % 2 = 1 by omega) hv (show c % 10 = 1 by omega)]
    by_cases h : a % 4 = v % 4
    · right
      exact ⟨by simp [h], by omega⟩
    · left
      simp [h]

private theorem window_vw {n u v w : ℕ}
    (q : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (primitive : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 1) (same : u % 4 = v % 4)
    (mod8 : v % 8 = w % 8) (window : w < 5 * v)
    (gain : v % 16 ≠ w % 16 ∨ v < w) :
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w := by
  let b := (v + 3 * w) / 4
  let c := (5 * v - w) / 4
  have hb : 4 * b = v + 3 * w := by dsimp [b]; omega
  have hc : 4 * c + w = 5 * v := by dsimp [c]; omega
  have qb : (4 * b : ℤ) = v + 3 * w := by exact_mod_cast hb
  have qc : (4 * c : ℤ) = 5 * v - w := by
    have h : (4 * c + w : ℤ) = 5 * v := by exact_mod_cast hc
    omega
  have q' : 15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
    have qz : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 : ℤ) = 120 * n + 23 := by exact_mod_cast q
    have qr : (15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 : ℤ) = 120 * n + 23 := by
      nlinarith only [qz, congrArg (fun z : ℤ => z ^ 2) qb, congrArg (fun z : ℤ => z ^ 2) qc]
    exact_mod_cast qr
  refine ⟨u, b, c, q', ?_, ?_⟩
  · refine primitive_transport (k := 4) primitive (fun d da db dc => ⟨?_, ?_, ?_⟩)
      (fun d da _ _ dk => Nat.dvd_one.mp (gcd_four_of_odd hu ▸ Nat.dvd_gcd dk da))
    · exact divisor_of_linear_form 4 0 0 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 1 3 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 5 (-1) (by push_cast; omega) da db dc
  · apply smaller_rank q' (by simp [marked_score hu hv hw, same])
    rw [marked_score hu (show b % 6 = 5 by omega) (show c % 10 = 1 by omega)]
    by_cases h : u % 4 = b % 4
    · right
      exact ⟨by simp [h], by omega⟩
    · left
      simp [h]

private theorem window_vw_signed {n u v w : ℕ}
    (q : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (primitive : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5)
    (hw : w % 10 = 1) (same : u % 4 = v % 4)
    (mod8 : (v + w) % 8 = 0) (window : v < 3 * w) (gain : (u + w) % 3 = 2) :
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w := by
  let b := (3 * w - v) / 4
  let c := (5 * v + w) / 4
  have hb : 4 * b + v = 3 * w := by dsimp [b]; omega
  have hc : 4 * c = 5 * v + w := by dsimp [c]; omega
  have qb : (4 * b : ℤ) = 3 * w - v := by
    have h : (4 * b + v : ℤ) = 3 * w := by exact_mod_cast hb
    omega
  have qc : (4 * c : ℤ) = 5 * v + w := by exact_mod_cast hc
  have q' : 15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
    have qz : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 : ℤ) = 120 * n + 23 := by exact_mod_cast q
    have qr : (15 * u ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 : ℤ) = 120 * n + 23 := by
      nlinarith only [qz, congrArg (fun z : ℤ => z ^ 2) qb, congrArg (fun z : ℤ => z ^ 2) qc]
    exact_mod_cast qr
  refine ⟨u, b, c, q', ?_, ?_⟩
  · refine primitive_transport (k := 4) primitive (fun d da db dc => ⟨?_, ?_, ?_⟩)
      (fun d da _ _ dk => Nat.dvd_one.mp (gcd_four_of_odd hu ▸ Nat.dvd_gcd dk da))
    · exact divisor_of_linear_form 4 0 0 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 (-1) 3 (by push_cast; omega) da db dc
    · exact divisor_of_linear_form 0 5 1 (by push_cast; omega) da db dc
  · apply smaller_rank q' (by simp [marked_score hu hv hw, same])
    left
    have bs : b % 6 = 1 := by omega
    have cs : c % 10 = 9 := by omega
    have good : (u + c) % 3 = 0 := by omega
    simp [score, hu, show b % 2 = 1 by omega, show c % 2 = 1 by omega, bs, cs, good]

-- The positive UW switch is integral here, but fails its rank-improving window.
def H1 : Prop :=
  ∀ n u v w : ℕ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (v.gcd w) = 1 → u % 2 = 1 → v % 6 = 5 → w % 10 = 1 →
    u % 4 = v % 4 → v ≤ u → u % 3 = w % 3 →
    ¬ (2 * w < 5 * u ∧ (u % 4 ≠ w % 4 ∨ u < w)) →
    ¬ (v % 8 = w % 8 ∧ w < 5 * v ∧ (v % 16 ≠ w % 16 ∨ v < w)) →
    ¬ ((v + w) % 8 = 0 ∧ v < 3 * w ∧ (u + w) % 3 = 2) →
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w

-- The positive UW switch is unavailable here.
def H2 : Prop :=
  ∀ n u v w : ℕ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (v.gcd w) = 1 → u % 2 = 1 → v % 6 = 5 → w % 10 = 1 →
    u % 4 = v % 4 → v ≤ u → u % 3 ≠ w % 3 →
    ¬ (v % 8 = w % 8 ∧ w < 5 * v ∧ (v % 16 ≠ w % 16 ∨ v < w)) →
    ¬ ((v + w) % 8 = 0 ∧ v < 3 * w ∧ (u + w) % 3 = 2) →
    ∃ a b c : ℕ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 ∧
      a.gcd (b.gcd c) = 1 ∧ rank n a b c < rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro integral nonintegral n u v w q primitive ⟨hu, hvOdd, _⟩ hw hvNot noSimple
  have h3 : v % 3 ≠ 0 := by
    intro hd
    have modulus : (5 * v ^ 2) % 3 = 2 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, hd] at modulus
    norm_num at modulus
  have hv : v % 6 = 5 := by omega
  have same : u % 4 = v % 4 := by by_contra h; exact noSimple ⟨hv, Or.inl h⟩
  by_cases lt : u < v
  · have small : v ≤ 3 * u := by by_contra h; exact noSimple ⟨hv, Or.inr (by omega)⟩
    exact window_uv q primitive hu hv hw same small lt
  have le : v ≤ u := by omega
  by_cases vw : v % 8 = w % 8 ∧ w < 5 * v ∧ (v % 16 ≠ w % 16 ∨ v < w)
  · exact window_vw q primitive hu hv hw same vw.1 vw.2.1 vw.2.2
  by_cases signed : (v + w) % 8 = 0 ∧ v < 3 * w ∧ (u + w) % 3 = 2
  · exact window_vw_signed q primitive hu hv hw same signed.1 signed.2.1 signed.2.2
  by_cases mod3 : u % 3 = w % 3
  · by_cases uw : 2 * w < 5 * u ∧ (u % 4 ≠ w % 4 ∨ u < w)
    · exact window_uw q primitive hu hv hw same mod3 uw.1 uw.2
    · exact integral n u v w q primitive hu hv hw same le mod3 uw vw signed
  · exact nonintegral n u v w q primitive hu hv hw same le mod3 vw signed

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R2
