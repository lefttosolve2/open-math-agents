import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R2
import Mathlib

open Finset

private noncomputable def e (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))

private lemma e_zero (p : ℕ) : e p 0 = 1 := by
  simp [e]

private lemma e_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    e p (a + b) = e p a * e p b := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold e
  rw [← Complex.exp_add]
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) p
  have hcast : ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) =
      (a.val : ℂ) + (b.val : ℂ) := by
    rw [hval]
    exact_mod_cast (by linarith : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ)) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℂ)) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℂ)) / (p : ℂ) +
        (((a.val + b.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [← add_div, ← mul_add, ← hcast]
    field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma star_e (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (e p a) = e p (-a) := by
  have hmul : e p a * e p (-a) = 1 := by
    rw [← e_add, add_neg_cancel, e_zero]
  have hstar : starRingEnd ℂ (e p a) * e p a = 1 := by
    unfold e
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj :
        starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) := by
      have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      have ha : starRingEnd ℂ ((a.val : ℕ) : ℂ) = ((a.val : ℕ) : ℂ) := map_natCast (starRingEnd ℂ) a.val
      have hp : starRingEnd ℂ (p : ℂ) = (p : ℂ) := map_natCast (starRingEnd ℂ) p
      rw [map_div₀, map_mul, map_mul, map_mul, h2, Complex.conj_ofReal, Complex.conj_I, ha, hp]
      ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  calc
    starRingEnd ℂ (e p a) = starRingEnd ℂ (e p a) * (e p a * e p (-a)) := by rw [hmul, mul_one]
    _ = (starRingEnd ℂ (e p a) * e p a) * e p (-a) := by ring
    _ = e p (-a) := by rw [hstar, one_mul]

private lemma e_ne_one_of_ne_zero (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    e p a ≠ 1 := by
  unfold e
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha (by
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]))
  have hval_lt : a.val < p := ZMod.val_lt a
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hC : ((a.val : ℂ) / (p : ℂ)) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
  have hrat : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    have hre := congrArg Complex.re hC
    have hlhs : ((a.val : ℂ) / (p : ℂ)).re = (a.val : ℝ) / (p : ℝ) := by
      have : ((a.val : ℂ) / (p : ℂ)) = (((a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hrhs : (n : ℂ).re = (n : ℝ) := by
      have : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    linarith
  have h0 : (0 : ℝ) < (n : ℝ) := by rw [← hrat]; positivity
  have h1 : (n : ℝ) < 1 := by
    rw [← hrat, div_lt_one hp_pos]
    exact_mod_cast hval_lt
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
  have hn1 : n < (1 : ℤ) := by exact_mod_cast h1
  omega

private lemma sum_e_mul (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∑ ξ : ZMod p, e p (a * ξ) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [e_zero, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have hshift : e p a * ∑ ξ : ZMod p, e p (a * ξ) = ∑ ξ : ZMod p, e p (a * ξ) := by
      rw [Finset.mul_sum]
      calc
        ∑ ξ : ZMod p, e p a * e p (a * ξ)
            = ∑ ξ : ZMod p, e p (a * (ξ + 1)) := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [← e_add]
              ring_nf
        _ = ∑ ξ : ZMod p, e p (a * ξ) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hsub : (e p a - 1) * ∑ ξ : ZMod p, e p (a * ξ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (e_ne_one_of_ne_zero p ha))

private lemma parseval (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  have hC :
      (∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)‖ ^ 2 : ℂ)) =
        (p : ℂ) * ∑ x : ZMod p, ((g x : ℂ) ^ 2) := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    simp_rw [hnorm, map_sum, map_mul, Complex.conj_ofReal, star_e]
    calc
      ∑ ξ : ZMod p, (∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)) *
          (∑ y : ZMod p, (g y : ℂ) * e p (-(y * ξ)))
          = ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
              (g x : ℂ) * (g y : ℂ) * e p ((x - y) * ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have h1 : e p (x * ξ) * e p (-(y * ξ)) = e p ((x - y) * ξ) := by
              rw [← e_add]; congr 1; ring
            calc
              (g x : ℂ) * e p (x * ξ) * ((g y : ℂ) * e p (-(y * ξ)))
                  = (g x : ℂ) * (g y : ℂ) * (e p (x * ξ) * e p (-(y * ξ))) := by ring
              _ = (g x : ℂ) * (g y : ℂ) * e p ((x - y) * ξ) := by rw [h1]
      _ = ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, e p ((x - y) * ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
            (g x : ℂ) * (g y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
            simp_rw [sum_e_mul]
      _ = ∑ x : ZMod p, (g x : ℂ) * (g x : ℂ) * (p : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcond : ∀ y : ZMod p, (x - y = 0) ↔ y = x := fun y => by
              rw [sub_eq_zero, eq_comm]
            simp [hcond]
      _ = (p : ℂ) * ∑ x : ZMod p, (g x : ℂ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  exact_mod_cast hC

private lemma u2_parseval (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC :
      (∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)‖ ^ 4 : ℂ)) =
        (p : ℂ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₁ + h₂) : ℂ) := by
    have hnorm4 : ∀ z : ℂ, (‖z‖ ^ 4 : ℂ) = z * starRingEnd ℂ z * z * starRingEnd ℂ z := fun z => by
      have h2 : (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      calc
        (‖z‖ ^ 4 : ℂ) = (‖z‖ ^ 2 : ℂ) * (‖z‖ ^ 2 : ℂ) := by ring
        _ = (z * starRingEnd ℂ z) * (z * starRingEnd ℂ z) := by rw [h2]
        _ = z * starRingEnd ℂ z * z * starRingEnd ℂ z := by ring
    simp_rw [hnorm4, map_sum, map_mul, Complex.conj_ofReal, star_e]
    calc
      ∑ ξ : ZMod p,
          (∑ a : ZMod p, (g a : ℂ) * e p (a * ξ)) *
          (∑ b : ZMod p, (g b : ℂ) * e p (-(b * ξ))) *
          (∑ c : ZMod p, (g c : ℂ) * e p (c * ξ)) *
          (∑ d : ZMod p, (g d : ℂ) * e p (-(d * ξ)))
          = ∑ ξ : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
              (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ) * e p ((a - b + c - d) * ξ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            let A : ZMod p → ℂ := fun a => (g a : ℂ) * e p (a * ξ)
            let B : ZMod p → ℂ := fun b => (g b : ℂ) * e p (-(b * ξ))
            have hmul4 :
                (∑ a : ZMod p, A a) * (∑ b : ZMod p, B b) *
                (∑ c : ZMod p, A c) * (∑ d : ZMod p, B d) =
                ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
                  A a * B b * A c * B d := by
              calc
                (∑ a, A a) * (∑ b, B b) * (∑ c, A c) * (∑ d, B d)
                    = ((∑ a, A a) * (∑ b, B b)) * ((∑ c, A c) * (∑ d, B d)) := by ring
                _ = (∑ a, ∑ b, A a * B b) * (∑ c, ∑ d, A c * B d) := by
                      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
                _ = ∑ a, (∑ b, A a * B b) * (∑ c, ∑ d, A c * B d) := Finset.sum_mul _ _ _
                _ = ∑ a, ∑ b, (A a * B b) * (∑ c, ∑ d, A c * B d) := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
                _ = ∑ a, ∑ b, ∑ c, (A a * B b) * (∑ d, A c * B d) := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                        Finset.mul_sum _ _ _
                _ = ∑ a, ∑ b, ∑ c, ∑ d, A a * B b * A c * B d := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                        Finset.sum_congr rfl fun c _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun d _ => by ring
            change (∑ a : ZMod p, A a) * (∑ b : ZMod p, B b) *
                (∑ c : ZMod p, A c) * (∑ d : ZMod p, B d) = _
            rw [hmul4]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            dsimp only [A, B]
            have he : e p (a * ξ) * e p (-(b * ξ)) * e p (c * ξ) * e p (-(d * ξ)) =
                e p ((a - b + c - d) * ξ) := by
              rw [← e_add, ← e_add, ← e_add]; congr 1; ring
            calc
              (g a : ℂ) * e p (a * ξ) * ((g b : ℂ) * e p (-(b * ξ))) *
                  ((g c : ℂ) * e p (c * ξ)) * ((g d : ℂ) * e p (-(d * ξ)))
                  = (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ) *
                      (e p (a * ξ) * e p (-(b * ξ)) * e p (c * ξ) * e p (-(d * ξ))) := by ring
              _ = _ := by rw [he]
      _ = ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
            (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ) *
              ∑ ξ : ZMod p, e p ((a - b + c - d) * ξ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (a - b + c) : ℂ) * (p : ℂ) := by
            simp_rw [sum_e_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            have hcond : ∀ d : ZMod p, (a - b + c - d = 0) ↔ d = a - b + c := fun d => by
              rw [sub_eq_zero, eq_comm]
            simp [hcond]
      _ = ∑ b : ZMod p, ∑ a : ZMod p, ∑ c : ZMod p,
            (g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (a - b + c) : ℂ) * (p : ℂ) := by
            rw [Finset.sum_comm]
      _ = (p : ℂ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₁ + h₂) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun a => ?_
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun c => ?_
            simp only [Equiv.subRight_apply]
            have h1 : x + (a - x) = a := add_sub_cancel x a
            have h2 : x + (c - x) = c := add_sub_cancel x c
            have h3 : a + (c - x) = a - x + c := by ring
            rw [h1, h2, h3]
            ring
  exact_mod_cast hC

private lemma u2_le_max (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ₀)‖ ^ 2 := by
  let S : ZMod p → ℝ := fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * e p (x * ξ)‖ ^ 2
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) S Finset.univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum_g2 : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
    calc
      ∑ x : ZMod p, (g x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx := hg x
        nlinarith [abs_le.mp hx]
      _ = (p : ℝ) := by simp [ZMod.card]
  have hmul :
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * S ξ₀) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, (S ξ) ^ 2 := by
            rw [← u2_parseval p g]
            refine Finset.sum_congr rfl fun ξ _ => by dsimp [S]; ring
      _ ≤ ∑ ξ : ZMod p, S ξ₀ * S ξ := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            have hle := hmax ξ (Finset.mem_univ ξ)
            have hnn : 0 ≤ S ξ := sq_nonneg _
            nlinarith
      _ = S ξ₀ * ∑ ξ : ZMod p, S ξ := by rw [← Finset.mul_sum]
      _ = S ξ₀ * ((p : ℝ) * ∑ x : ZMod p, (g x) ^ 2) := by rw [parseval p g]
      _ ≤ S ξ₀ * ((p : ℝ) * (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hsum_g2 hp_pos.le
      _ = (p : ℝ) * ((p : ℝ) * S ξ₀) := by ring
  exact le_of_mul_le_mul_left hmul hp_pos

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2 := by
  intro p _ f hf
  have hbound : ∀ h : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ₀)‖ ^ 2 := by
    intro h
    refine u2_le_max p (fun x => f x * f (x + h)) fun x => ?_
    rw [abs_mul]
    calc
      |f x| * |f (x + h)| ≤ 1 * 1 :=
        mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  choose ξ hξ using hbound
  refine ⟨ξ, ?_⟩
  calc
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
        = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
          exact Finset.sum_comm
    _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
            (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => by ring
    _ = ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
            (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := rfl
    _ ≤ ∑ h : ZMod p, (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e p (x * ξ h)‖ ^ 2 :=
          Finset.sum_le_sum fun h _ => hξ h
    _ = (p : ℝ) * ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
          rfl
