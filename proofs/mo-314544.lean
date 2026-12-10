import OMAStatements.S_mo_314544

namespace OMA.P_mo_314544

open OMA.S_mo_314544

private lemma half_add_half {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ h2]

private lemma log_exp {K : Type} [Field K] (a : Heis3 K) :
    logU3 (expU3 a) = a := by
  rcases a with ⟨ax, ay, az⟩
  change Heis3.mk ax ay (az + (2 : K)⁻¹ * (ax * ay) - (2 : K)⁻¹ * (ax * ay)) = Heis3.mk ax ay az
  congr 1
  exact add_sub_cancel_right az _

private lemma exp_log {K : Type} [Field K] (g : U3 K) :
    expU3 (logU3 g) = g := by
  rcases g with ⟨gx, gy, gz⟩
  change U3.mk gx gy (gz - (2 : K)⁻¹ * (gx * gy) + (2 : K)⁻¹ * (gx * gy)) = U3.mk gx gy gz
  congr 1
  exact sub_add_cancel gz _

private lemma bch_u3 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 a * expU3 b =
      expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b))) := by
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  change U3.mk (ax + bx) (ay + by_)
      ((az + (2 : K)⁻¹ * (ax * ay)) + (bz + (2 : K)⁻¹ * (bx * by_)) + ax * by_) =
    U3.mk (ax + bx + (2 : K)⁻¹ * 0) (ay + by_ + (2 : K)⁻¹ * 0)
      (az + bz + (2 : K)⁻¹ * (ax * by_ - bx * ay) +
        (2 : K)⁻¹ * ((ax + bx + (2 : K)⁻¹ * 0) * (ay + by_ + (2 : K)⁻¹ * 0)))
  congr 1
  · rw [mul_zero, add_zero]
  · rw [mul_zero, add_zero]
  · rw [mul_zero, add_zero, add_zero, add_mul, mul_add, mul_add, mul_sub, mul_add, mul_add, mul_add]
    have h1 : (2 : K)⁻¹ * (ax * by_) - (2 : K)⁻¹ * (bx * ay) +
        ((2 : K)⁻¹ * (ax * ay) + (2 : K)⁻¹ * (ax * by_) +
          ((2 : K)⁻¹ * (bx * ay) + (2 : K)⁻¹ * (bx * by_))) =
        (2 : K)⁻¹ * (ax * ay) + (2 : K)⁻¹ * (bx * by_) + ax * by_ := by
      have hcomb : (2 : K)⁻¹ * (ax * by_) + (2 : K)⁻¹ * (ax * by_) = ax * by_ := by
        rw [← add_mul, half_add_half h2, one_mul]
      calc
        (2 : K)⁻¹ * (ax * by_) - (2 : K)⁻¹ * (bx * ay) +
            ((2 : K)⁻¹ * (ax * ay) + (2 : K)⁻¹ * (ax * by_) +
              ((2 : K)⁻¹ * (bx * ay) + (2 : K)⁻¹ * (bx * by_)))
            = (2 : K)⁻¹ * (ax * ay) + (2 : K)⁻¹ * (bx * by_) +
                ((2 : K)⁻¹ * (ax * by_) + (2 : K)⁻¹ * (ax * by_)) +
                ((2 : K)⁻¹ * (bx * ay) - (2 : K)⁻¹ * (bx * ay)) := by
              rw [sub_eq_add_neg, sub_eq_add_neg]
              ac_rfl
        _ = (2 : K)⁻¹ * (ax * ay) + (2 : K)⁻¹ * (bx * by_) + ax * by_ := by
              rw [hcomb, sub_self, add_zero]
    rw [add_assoc (az + bz), h1]
    ac_rfl

private lemma comm_u3_general {K : Type} [Field K] (g h : U3 K) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, g.x * h.y - h.x * g.y⟩ := by
  rcases g with ⟨gx, gy, gz⟩; rcases h with ⟨hx, hy, hz⟩
  change U3.mk (((gx + hx) + (-gx)) + (-hx)) (((gy + hy) + (-gy)) + (-hy))
      ((((gz + hz + gx * hy) + (-gz + gx * gy) + (gx + hx) * (-gy)) + (-hz + hx * hy)) +
        ((gx + hx) + (-gx)) * (-hy)) =
    U3.mk 0 0 (gx * hy - hx * gy)
  have hx0 : (gx + hx) + (-gx) = hx := by
    rw [add_comm gx hx, add_assoc, add_neg_cancel, add_zero]
  have hy0 : (gy + hy) + (-gy) = hy := by
    rw [add_comm gy hy, add_assoc, add_neg_cancel, add_zero]
  congr 1
  · rw [hx0, add_neg_cancel]
  · rw [hy0, add_neg_cancel]
  · rw [hx0, mul_neg, add_mul, neg_add, mul_neg, sub_eq_add_neg]
    calc
      (((gz + hz + gx * hy) + (-gz + gx * gy) + (-(gx * gy) + -(hx * gy))) + (-hz + hx * hy)) +
          -(hx * hy)
          = (gz + -gz) + (hz + -hz) + (gx * gy + -(gx * gy)) + (hx * hy + -(hx * hy)) +
              (gx * hy + -(hx * gy)) := by ac_rfl
      _ = gx * hy + -(hx * gy) := by
          rw [add_neg_cancel, add_neg_cancel, add_neg_cancel, add_neg_cancel,
            zero_add, zero_add, zero_add, zero_add]

private lemma comm_exp {K : Type} [Field K] (a b : Heis3 K) :
    expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b) := by
  rw [comm_u3_general]
  change U3.mk 0 0 (a.x * b.y - b.x * a.y) =
    U3.mk 0 0 (a.x * b.y - b.x * a.y + (2 : K)⁻¹ * (0 * 0))
  congr 1
  rw [mul_zero, mul_zero, add_zero]

private lemma heisBr_smul_same {K : Type} [Field K] (c d : K) (a : Heis3 K) :
    heisBr (heisSmul c a) (heisSmul d a) = ⟨0, 0, 0⟩ := by
  rcases a with ⟨ax, ay, az⟩
  change Heis3.mk 0 0 ((c * ax) * (d * ay) - (d * ax) * (c * ay)) = Heis3.mk 0 0 0
  congr 1
  have h1 : (c * ax) * (d * ay) = (d * ax) * (c * ay) := by ac_rfl
  rw [h1, sub_self]

private lemma part1_u3_structure {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ a : Heis3 K, logU3 (expU3 a) = a) ∧
    (∀ g : U3 K, expU3 (logU3 g) = g) ∧
    (∀ a b : Heis3 K,
      expU3 a * expU3 b = expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b)))) ∧
    (∀ a b : Heis3 K,
      expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b)) ∧
    (∀ g : U3 K, malcevPow g 0 = 1 ∧ malcevPow g 1 = g) ∧
    (∀ (g : U3 K) (c d : K),
      malcevPow g (c + d) = malcevPow g c * malcevPow g d ∧
      malcevPow (malcevPow g c) d = malcevPow g (c * d)) := by
  refine ⟨log_exp, exp_log, bch_u3 h2, comm_exp, ?_, ?_⟩
  · intro g
    constructor
    · change expU3 (heisSmul 0 (logU3 g)) = 1
      rcases logU3 g with ⟨ax, ay, az⟩
      change U3.mk (0 * ax) (0 * ay) (0 * az + (2 : K)⁻¹ * ((0 * ax) * (0 * ay))) = U3.mk 0 0 0
      congr 1
      · exact zero_mul ax
      · exact zero_mul ay
      · rw [zero_mul, zero_mul, zero_mul, mul_zero, add_zero]
    · have h1 : heisSmul (1 : K) (logU3 g) = logU3 g := by
        rcases logU3 g with ⟨ax, ay, az⟩
        change Heis3.mk (1 * ax) (1 * ay) (1 * az) = Heis3.mk ax ay az
        congr 1 <;> exact one_mul _
      change expU3 (heisSmul 1 (logU3 g)) = g
      rw [h1, exp_log]
  · intro g c d
    constructor
    · change expU3 (heisSmul (c + d) (logU3 g)) =
        expU3 (heisSmul c (logU3 g)) * expU3 (heisSmul d (logU3 g))
      rw [bch_u3 h2, heisBr_smul_same]
      congr 1
      rcases logU3 g with ⟨ax, ay, az⟩
      change Heis3.mk ((c + d) * ax) ((c + d) * ay) ((c + d) * az) =
        Heis3.mk (c * ax + d * ax + (2 : K)⁻¹ * 0) (c * ay + d * ay + (2 : K)⁻¹ * 0)
          (c * az + d * az + (2 : K)⁻¹ * 0)
      congr 1 <;> rw [mul_zero, add_zero, add_mul]
    · change expU3 (heisSmul d (logU3 (expU3 (heisSmul c (logU3 g))))) =
        expU3 (heisSmul (c * d) (logU3 g))
      rw [log_exp]
      congr 1
      rcases logU3 g with ⟨ax, ay, az⟩
      change Heis3.mk (d * (c * ax)) (d * (c * ay)) (d * (c * az)) =
        Heis3.mk ((c * d) * ax) ((c * d) * ay) ((c * d) * az)
      congr 1 <;> ac_rfl

private lemma exp_add_from_bch {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 a * expU3 b * expU3 (heisSmul (-(2 : K)⁻¹) (heisBr a b)) = expU3 (heisAdd a b) := by
  rw [bch_u3 h2, bch_u3 h2]
  congr 1
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  change Heis3.mk
      (ax + bx + (2 : K)⁻¹ * 0 + (-(2 : K)⁻¹) * 0 + (2 : K)⁻¹ * 0)
      (ay + by_ + (2 : K)⁻¹ * 0 + (-(2 : K)⁻¹) * 0 + (2 : K)⁻¹ * 0)
      (az + bz + (2 : K)⁻¹ * (ax * by_ - bx * ay) +
        (-(2 : K)⁻¹) * (ax * by_ - bx * ay) +
        (2 : K)⁻¹ * ((ax + bx + (2 : K)⁻¹ * 0) * ((-(2 : K)⁻¹) * 0) -
          ((-(2 : K)⁻¹) * 0) * (ay + by_ + (2 : K)⁻¹ * 0))) =
    Heis3.mk (ax + bx) (ay + by_) (az + bz)
  congr 1
  · rw [mul_zero, mul_zero, add_zero, add_zero, add_zero]
  · rw [mul_zero, mul_zero, add_zero, add_zero, add_zero]
  · rw [mul_zero, mul_zero, mul_zero, zero_mul, sub_self, mul_zero, add_zero,
      neg_mul, add_assoc (az + bz), add_neg_cancel, add_zero]

private lemma map_inv_of_mul {G : Type} [Group G] (φ : G → G)
    (hmul : ∀ g h : G, φ (g * h) = φ g * φ h) (g : G) :
    φ g⁻¹ = (φ g)⁻¹ := by
  have h1 : φ 1 = 1 := by
    have h := hmul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h.symm)
  have h2 : φ g⁻¹ * φ g = 1 := by
    rw [← hmul, inv_mul_cancel, h1]
  exact eq_inv_of_mul_eq_one_left h2

private lemma part2_malcev_iff_lie {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (φ : U3 K → U3 K) :
    (IsMalcevHom φ ↔ IsLieHom (fun a => logU3 (φ (expU3 a)))) ∧
    (IsMalcevHom φ → ∀ g : U3 K, InAugFil2 g → InAugFil2 (φ g)) := by
  let ψ : Heis3 K → Heis3 K := fun a => logU3 (φ (expU3 a))
  have hφψ : ∀ a : Heis3 K, φ (expU3 a) = expU3 (ψ a) := fun a => (exp_log (φ (expU3 a))).symm
  constructor
  · constructor
    · rintro ⟨hmul, hpow⟩
      have hsmul : ∀ (c : K) (a : Heis3 K), ψ (heisSmul c a) = heisSmul c (ψ a) := by
        intro c a
        have h := hpow (expU3 a) c
        change φ (expU3 (heisSmul c (logU3 (expU3 a)))) =
          expU3 (heisSmul c (logU3 (φ (expU3 a)))) at h
        rw [log_exp] at h
        have h' := congrArg logU3 h
        rw [log_exp] at h'
        exact h'
      have hbr : ∀ a b : Heis3 K, ψ (heisBr a b) = heisBr (ψ a) (ψ b) := by
        intro a b
        have hc := congrArg φ (comm_exp a b)
        rw [hmul, hmul, hmul, map_inv_of_mul φ hmul, map_inv_of_mul φ hmul,
          hφψ a, hφψ b, comm_exp] at hc
        have hc' := congrArg logU3 hc
        rw [log_exp] at hc'
        exact hc'.symm
      refine ⟨?_, hsmul, hbr⟩
      intro a b
      have ha := congrArg φ (exp_add_from_bch h2 a b)
      rw [hmul, hmul, hφψ a, hφψ b, hφψ (heisSmul (-(2 : K)⁻¹) (heisBr a b)),
        hsmul, hbr, exp_add_from_bch h2] at ha
      have ha' := congrArg logU3 ha
      rw [log_exp] at ha'
      exact ha'.symm
    · rintro ⟨hadd, hsmul, hbr⟩
      change ∀ a b, ψ (heisAdd a b) = heisAdd (ψ a) (ψ b) at hadd
      change ∀ c a, ψ (heisSmul c a) = heisSmul c (ψ a) at hsmul
      change ∀ a b, ψ (heisBr a b) = heisBr (ψ a) (ψ b) at hbr
      constructor
      · intro g h
        have hg : g = expU3 (logU3 g) := (exp_log g).symm
        have hh : h = expU3 (logU3 h) := (exp_log h).symm
        conv_lhs => rw [hg, hh]
        rw [bch_u3 h2, hφψ, hadd, hadd, hsmul, hbr, ← bch_u3 h2, ← hφψ, ← hφψ, ← hg, ← hh]
      · intro g c
        change φ (expU3 (heisSmul c (logU3 g))) = expU3 (heisSmul c (logU3 (φ g)))
        rw [hφψ, hsmul]
        congr 2
        change logU3 (φ (expU3 (logU3 g))) = logU3 (φ g)
        rw [exp_log]
  · rintro ⟨hmul, _⟩ g ⟨hx, hy⟩
    have hg : g = expU3 (⟨1, 0, 0⟩ : Heis3 K) * expU3 (⟨0, g.z, 0⟩ : Heis3 K) *
        (expU3 (⟨1, 0, 0⟩ : Heis3 K))⁻¹ * (expU3 (⟨0, g.z, 0⟩ : Heis3 K))⁻¹ := by
      rw [comm_exp]
      rcases g with ⟨gx, gy, gz⟩
      dsimp only at hx hy
      subst hx; subst hy
      change U3.mk 0 0 gz = U3.mk 0 0 (1 * gz - 0 * 0 + (2 : K)⁻¹ * (0 * 0))
      congr 1
      rw [one_mul, mul_zero, sub_zero, mul_zero, add_zero]
    have hφg := congrArg φ hg
    rw [hmul, hmul, hmul, map_inv_of_mul φ hmul, map_inv_of_mul φ hmul, comm_u3_general] at hφg
    rw [hφg]
    exact ⟨rfl, rfl⟩

private lemma conjQSqrt2_add (u v : QSqrt2) :
    conjQSqrt2 (u + v) = conjQSqrt2 u + conjQSqrt2 v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  refine congrArg₂ QSqrt2.mk rfl ?_
  change -(b + d) = -b + -d
  rw [neg_add]

private lemma conjQSqrt2_mul (u v : QSqrt2) :
    conjQSqrt2 (u * v) = conjQSqrt2 u * conjQSqrt2 v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  refine congrArg₂ QSqrt2.mk ?_ ?_
  · change a * c + 2 * b * d = a * c + 2 * (-b) * (-d)
    rw [mul_neg, mul_assoc 2 (-b) d, neg_mul, mul_neg, neg_neg, ← mul_assoc 2 b d]
  · change -(a * d + b * c) = a * (-d) + (-b) * c
    rw [neg_add, mul_neg, neg_mul]

private lemma part3_galois_nonfull :
    (∀ g h : U3 QSqrt2, conjU3 (g * h) = conjU3 g * conjU3 h) ∧
    (∀ g : U3 QSqrt2, conjU3 (conjU3 g) = g) ∧
    (∀ g : U3 QSqrt2, InAugFil2 g → InAugFil2 (conjU3 g)) ∧
    ¬ IsMalcevHom conjU3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h
    rcases g with ⟨gx, gy, gz⟩; rcases h with ⟨hx, hy, hz⟩
    change U3.mk (conjQSqrt2 (gx + hx)) (conjQSqrt2 (gy + hy))
        (conjQSqrt2 (gz + hz + gx * hy)) =
      U3.mk (conjQSqrt2 gx + conjQSqrt2 hx) (conjQSqrt2 gy + conjQSqrt2 hy)
        (conjQSqrt2 gz + conjQSqrt2 hz + conjQSqrt2 gx * conjQSqrt2 hy)
    congr 1
    · exact conjQSqrt2_add gx hx
    · exact conjQSqrt2_add gy hy
    · rw [conjQSqrt2_add, conjQSqrt2_add, conjQSqrt2_mul]
  · intro g
    rcases g with ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩
    change U3.mk (QSqrt2.mk x1 (-(-x2))) (QSqrt2.mk y1 (-(-y2))) (QSqrt2.mk z1 (-(-z2))) =
      U3.mk (QSqrt2.mk x1 x2) (QSqrt2.mk y1 y2) (QSqrt2.mk z1 z2)
    congr 1 <;> exact congrArg (QSqrt2.mk _) (neg_neg _)
  · rintro g ⟨hx, hy⟩
    change conjQSqrt2 g.x = 0 ∧ conjQSqrt2 g.y = 0
    rw [hx, hy]
    refine ⟨?_, ?_⟩ <;> exact congrArg (QSqrt2.mk 0) neg_zero
  · rintro ⟨_, hpow⟩
    let g : U3 QSqrt2 := ⟨1, 0, 0⟩
    let s : QSqrt2 := ⟨0, 1⟩
    have h := hpow g s
    have hx := congrArg U3.x h
    have him := congrArg QSqrt2.im hx
    change -(0 * (0 : ℚ) + 1 * 1) = (0 * (0 : ℚ) + 1 * 1) at him
    rw [zero_mul, one_mul, zero_add] at him
    exact absurd him (by decide)

private lemma part4_shift_filtration (K : Type) [Field K] :
    (∀ f g : ℕ → K, shiftLeft (fun n => f n + g n) = fun n => shiftLeft f n + shiftLeft g n) ∧
    (∀ (c : K) (f : ℕ → K), shiftLeft (fun n => c * f n) = fun n => c * shiftLeft f n) ∧
    ∃ f : ℕ → K, InAbAugFil 1 f ∧ ¬ InAbAugFil 1 (shiftLeft f) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  refine ⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩
  · intro n hn
    have h0 : n = 0 := by omega
    subst h0
    rfl
  · intro h
    have h0 := h 0 (by decide)
    change (1 : K) = 0 at h0
    exact one_ne_zero h0

end OMA.P_mo_314544

theorem OMA.solution : type_of% @OMA.S_mo_314544.main := by
  refine ⟨?_, ?_, OMA.P_mo_314544.part3_galois_nonfull, ?_⟩
  · intro K _ h2
    exact OMA.P_mo_314544.part1_u3_structure h2
  · intro K _ h2 φ
    exact OMA.P_mo_314544.part2_malcev_iff_lie h2 φ
  · intro K _
    exact OMA.P_mo_314544.part4_shift_filtration K
