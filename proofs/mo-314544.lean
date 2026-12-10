import OMAStatements.S_mo_314544
import Mathlib

-- Problem: mo-314544
-- Upstream: https://mathoverflow.net/questions/314544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314544

open OMA.S_mo_314544

variable {K : Type} [Field K]

omit [Field K] in
theorem u_ext {a b : U3 K} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hx
  cases hy
  cases hz
  rfl

omit [Field K] in
theorem h_ext {a b : Heis3 K} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hx
  cases hy
  cases hz
  rfl

theorem le_exp (a : Heis3 K) : logU3 (expU3 a) = a := by
  apply h_ext
  · rfl
  · rfl
  · dsimp [logU3, expU3]
    ring

theorem ex_log (g : U3 K) : expU3 (logU3 g) = g := by
  apply u_ext
  · rfl
  · rfl
  · dsimp [logU3, expU3]
    ring

theorem exp_inj : Function.Injective (expU3 (K := K)) := by
  intro a b h
  simpa only [le_exp] using congrArg logU3 h

theorem bch (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 a * expU3 b = expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b))) := by
  apply u_ext
  · change a.x + b.x = a.x + b.x + (2 : K)⁻¹ * 0
    ring
  · change a.y + b.y = a.y + b.y + (2 : K)⁻¹ * 0
    ring
  · change a.z + (2 : K)⁻¹ * (a.x * a.y) + (b.z + (2 : K)⁻¹ * (b.x * b.y)) + a.x * b.y =
      a.z + b.z + (2 : K)⁻¹ * (a.x * b.y - b.x * a.y) +
        (2 : K)⁻¹ * ((a.x + b.x + (2 : K)⁻¹ * 0) * (a.y + b.y + (2 : K)⁻¹ * 0))
    field_simp
    ring

theorem ux_mul (a b : U3 K) : (a * b).x = a.x + b.x := rfl
theorem uy_mul (a b : U3 K) : (a * b).y = a.y + b.y := rfl
theorem uz_mul (a b : U3 K) : (a * b).z = a.z + b.z + a.x * b.y := rfl
theorem ux_inv (a : U3 K) : (a⁻¹).x = -a.x := rfl
theorem uy_inv (a : U3 K) : (a⁻¹).y = -a.y := rfl
theorem uz_inv (a : U3 K) : (a⁻¹).z = -a.z + a.x * a.y := rfl

theorem exp_comm (a b : Heis3 K) :
    expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b) := by
  apply u_ext
  · simp only [ux_mul, ux_inv, expU3, heisBr]
    ring
  · simp only [uy_mul, uy_inv, expU3, heisBr]
    ring
  · simp only [uz_mul, uz_inv, ux_mul, ux_inv, uy_inv, expU3, heisBr]
    ring

theorem add_exp (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 (heisAdd a b) =
      expU3 a * expU3 b * expU3 (heisSmul (-(2 : K)⁻¹) (heisBr a b)) := by
  rw [bch h2]
  apply u_ext
  · simp only [ux_mul, expU3, heisBr, heisSmul, heisAdd]
    ring
  · simp only [uy_mul, expU3, heisBr, heisSmul, heisAdd]
    ring
  · simp only [uz_mul, expU3, heisBr, heisSmul, heisAdd]
    ring

theorem pow_basic (g : U3 K) : malcevPow g 0 = 1 ∧ malcevPow g 1 = g := by
  constructor
  · apply u_ext <;> simp only [malcevPow, heisSmul, logU3, expU3, OfNat.ofNat, One.one] <;> ring
  · simp only [malcevPow]
    have h : heisSmul 1 (logU3 g) = logU3 g := by
      apply h_ext <;> simp [heisSmul]
    rw [h, ex_log]

theorem pow_laws (h2 : (2 : K) ≠ 0) (g : U3 K) (c d : K) :
    malcevPow g (c + d) = malcevPow g c * malcevPow g d ∧
    malcevPow (malcevPow g c) d = malcevPow g (c * d) := by
  constructor
  · simp only [malcevPow, bch h2]
    congr 1
    apply h_ext <;> simp only [heisAdd, heisSmul, heisBr] <;> ring
  · simp only [malcevPow, le_exp]
    congr 1
    apply h_ext <;> simp only [heisSmul] <;> ring

end OMA.Aux_mo_314544

namespace OMA.Aux_mo_314544

open OMA.S_mo_314544
variable {K : Type} [Field K]

theorem map_exp_pow (a : Heis3 K) (c : K) :
    malcevPow (expU3 a) c = expU3 (heisSmul c a) := by
  simp only [malcevPow, le_exp]

theorem map_character (h2 : (2 : K) ≠ 0) (φ : U3 K → U3 K) :
    IsMalcevHom φ ↔ IsLieHom (fun a => logU3 (φ (expU3 a))) := by
  let ψ : Heis3 K → Heis3 K := fun a => logU3 (φ (expU3 a))
  have hexp (a : Heis3 K) : expU3 (ψ a) = φ (expU3 a) := ex_log _
  change IsMalcevHom φ ↔ IsLieHom ψ
  constructor
  · intro ⟨hm, hp⟩
    have hone : φ 1 = 1 := by
      apply mul_left_cancel (a := φ 1)
      rw [← hm, mul_one, mul_one]
    let F : U3 K →* U3 K := { toFun := φ, map_one' := hone, map_mul' := hm }
    have hi (g : U3 K) : φ g⁻¹ = (φ g)⁻¹ := map_inv F g
    have hsm (c : K) (a : Heis3 K) : ψ (heisSmul c a) = heisSmul c (ψ a) := by
      apply exp_inj
      rw [hexp, ← map_exp_pow, hp, ← hexp, map_exp_pow]
    have hbr (a b : Heis3 K) : ψ (heisBr a b) = heisBr (ψ a) (ψ b) := by
      apply exp_inj
      rw [hexp, ← exp_comm, ← exp_comm, hm, hm, hm, hi, hi]
      simp only [hexp]
    refine ⟨?_, hsm, hbr⟩
    intro a b
    apply exp_inj
    rw [hexp, add_exp h2, hm, hm, ← hexp a, ← hexp b,
      ← hexp (heisSmul (-(2 : K)⁻¹) (heisBr a b)), hsm, hbr, ← add_exp h2]
  · intro ⟨ha, hs, hb⟩
    constructor
    · intro g h
      rw [← ex_log g, ← ex_log h]
      rw [bch h2, ← hexp, ha, ha, hs, hb, ← bch h2, hexp, hexp]
    · intro g c
      rw [← ex_log g, map_exp_pow, ← hexp, hs, ← map_exp_pow, hexp]

theorem map_fil (hm : IsMalcevHom φ) (g : U3 K) (hg : InAugFil2 g) :
    InAugFil2 (φ g) := by
  have hone : φ 1 = 1 := by
    apply mul_left_cancel (a := φ 1)
    rw [← hm.1, mul_one, mul_one]
  let F : U3 K →* U3 K := { toFun := φ, map_one' := hone, map_mul' := hm.1 }
  have hi (u : U3 K) : φ u⁻¹ = (φ u)⁻¹ := map_inv F u
  let a : Heis3 K := ⟨g.z, 0, 0⟩
  let b : Heis3 K := ⟨0, 1, 0⟩
  have hg' : expU3 (heisBr a b) = g := by
    apply u_ext
    · exact hg.1.symm
    · exact hg.2.symm
    · simp [a, b, expU3, heisBr]
  rw [← hg', ← exp_comm, hm.1, hm.1, hm.1, hi, hi]
  unfold InAugFil2
  constructor
  · simp only [ux_mul, ux_inv]
    ring
  · simp only [uy_mul, uy_inv]
    ring

end OMA.Aux_mo_314544

namespace OMA.Aux_mo_314544

open OMA.S_mo_314544

theorem q_ext {a b : QSqrt2} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  cases hr
  cases hi
  rfl

theorem conj_add_q (a b : QSqrt2) :
    conjQSqrt2 (a + b) = conjQSqrt2 a + conjQSqrt2 b := by
  apply q_ext
  · rfl
  · change -(a.im + b.im) = -a.im + -b.im
    ring

theorem conj_mul_q (a b : QSqrt2) :
    conjQSqrt2 (a * b) = conjQSqrt2 a * conjQSqrt2 b := by
  apply q_ext
  · change a.re * b.re + 2 * a.im * b.im = a.re * b.re + 2 * (-a.im) * (-b.im)
    ring
  · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
    ring

theorem conj_invol_q (a : QSqrt2) : conjQSqrt2 (conjQSqrt2 a) = a := by
  apply q_ext
  · rfl
  · change - -a.im = a.im
    ring

theorem conj_zero_q : conjQSqrt2 0 = 0 := by
  apply q_ext
  · rfl
  · change -(0 : ℚ) = 0
    exact neg_zero

theorem conj_mul_u (g h : U3 QSqrt2) : conjU3 (g * h) = conjU3 g * conjU3 h := by
  apply u_ext
  · change conjQSqrt2 (g.x + h.x) = conjQSqrt2 g.x + conjQSqrt2 h.x
    exact conj_add_q _ _
  · change conjQSqrt2 (g.y + h.y) = conjQSqrt2 g.y + conjQSqrt2 h.y
    exact conj_add_q _ _
  · change conjQSqrt2 (g.z + h.z + g.x * h.y) =
      conjQSqrt2 g.z + conjQSqrt2 h.z + conjQSqrt2 g.x * conjQSqrt2 h.y
    simp only [conj_add_q, conj_mul_q]

theorem conj_invol_u (g : U3 QSqrt2) : conjU3 (conjU3 g) = g := by
  apply u_ext
  · exact conj_invol_q _
  · exact conj_invol_q _
  · exact conj_invol_q _

theorem conj_fil (g : U3 QSqrt2) (hg : InAugFil2 g) : InAugFil2 (conjU3 g) := by
  obtain ⟨hx, hy⟩ := hg
  change conjQSqrt2 g.x = 0 ∧ conjQSqrt2 g.y = 0
  rw [hx, hy, conj_zero_q]
  exact ⟨rfl, rfl⟩

theorem conj_not_malcev : ¬ IsMalcevHom conjU3 := by
  intro h
  let c : QSqrt2 := ⟨0, 1⟩
  have he := congrArg U3.x (h.2 ⟨1, 0, 0⟩ c)
  change conjQSqrt2 (c * 1) = c * conjQSqrt2 1 at he
  have ho : conjQSqrt2 1 = 1 := by
    apply q_ext
    · rfl
    · change -(0 : ℚ) = 0
      exact neg_zero
  rw [ho, mul_one] at he
  have hi := congrArg QSqrt2.im he
  change -(1 : ℚ) = 1 at hi
  norm_num at hi

theorem shift_counter {K : Type} [Field K] :
    ∃ f : ℕ → K, InAbAugFil 1 f ∧ ¬ InAbAugFil 1 (shiftLeft f) := by
  refine ⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩
  · intro n hn
    have : n = 0 := by omega
    simp [this]
  · intro h
    have he := h 0 (by decide)
    change (if 0 + 1 = 0 then 0 else (1 : K)) = 0 at he
    simp at he

end OMA.Aux_mo_314544

open OMA.S_mo_314544 OMA.Aux_mo_314544 in
theorem OMA.solution : type_of% @OMA.S_mo_314544.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K inst h2
    exact ⟨le_exp, ex_log, bch h2, exp_comm, pow_basic, pow_laws h2⟩
  · intro K inst h2 φ
    exact ⟨map_character h2 φ, fun hm g hg => map_fil hm g hg⟩
  · exact ⟨conj_mul_u, conj_invol_u, conj_fil, conj_not_malcev⟩
  · intro K inst
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, shift_counter⟩
