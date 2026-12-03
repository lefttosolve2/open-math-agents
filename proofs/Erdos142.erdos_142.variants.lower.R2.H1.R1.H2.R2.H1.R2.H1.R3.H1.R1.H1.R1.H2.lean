import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R1

-- Uses: #43530. Generic GVN ingredient by @DPS0340; target argument by u1.
-- Parent reduction by @parker-spec, PR #103242.

open Finset
namespace U1GvnIngredient

variable {p : ℕ} [Fact p.Prime]

lemma cw (g S : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, g x * S x) ^ 2 ≤ (p : ℝ) * ∑ x, S x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ g S).trans ?_
  have h1 : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have := hg x
          nlinarith [abs_nonneg (g x), sq_abs (g x)]
      _ = p := by simp [card_univ, ZMod.card]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun x _ => sq_nonneg _)

lemma qe (F : ZMod p → ℝ) : (∑ d, F d) ^ 2 = ∑ h, ∑ d, F d * F (d + h) := by
  rw [sq, sum_mul_sum]
  rw [sum_comm (f := fun h d => F d * F (d + h))]
  refine sum_congr rfl fun d _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => F d * F d')).symm

lemma si (g : ZMod p → ℝ) (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, g (x + a * d) * R x d = ∑ x, g x * ∑ d, R (x - a * d) d := by
  calc ∑ x, ∑ d, g (x + a * d) * R x d = ∑ d, ∑ x, g (x + a * d) * R x d := sum_comm
    _ = ∑ d, ∑ x, g x * R (x - a * d) d := sum_congr rfl fun d _ => by
        rw [← Equiv.sum_comp (Equiv.addRight (a * d)) (fun x => g x * R (x - a * d) d)]
        simp
    _ = ∑ x, ∑ d, g x * R (x - a * d) d := sum_comm
    _ = ∑ x, g x * ∑ d, R (x - a * d) d := by simp_rw [mul_sum]

lemma ex (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, (∑ d, R (x - a * d) d) ^ 2 = ∑ h, ∑ x, ∑ d, R x d * R (x - a * h) (d + h) := by
  simp_rw [qe]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun x d => R x d * R (x - a * h) (d + h))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (a * d))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

lemma st {ι : Type*} [Fintype ι] (g : ι → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (a : ZMod p) (R : ι → ZMod p → ZMod p → ℝ) :
    (∑ i, ∑ x, ∑ d, g i (x + a * d) * R i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * p * ∑ i, ∑ h, ∑ x, ∑ d, R i x d * R i (x - a * h) (d + h) := by
  refine (sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun i => ∑ x, ∑ d, g i (x + a * d) * R i x d)).trans ?_
  rw [card_univ, mul_assoc]
  gcongr
  rw [mul_sum]
  gcongr with i
  rw [si, ← ex]
  exact cw _ _ (hg i)

lemma sh (x a h b d : ZMod p) : x - a * h + b * (d + h) = x + b * d + (b - a) * h := by
  ring

lemma am {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

def Cb (f : ZMod p → ℝ) (y a b c : ZMod p) : ℝ :=
  f y * f (y + a) * f (y + b) * f (y + a + b) *
    f (y + c) * f (y + a + c) * f (y + b + c) * f (y + a + b + c)

lemma ca (f : ZMod p → ℝ) (y a b c : ZMod p) : Cb f y a b c =
    f y * f (y + a) * f (y + b) * f (y + b + a) *
      (f (y + c) * f (y + c + a) * f (y + c + b) * f (y + c + b + a)) := by
  unfold Cb
  rw [show y + c + b + a = y + a + b + c by ring, show y + b + a = y + a + b by ring,
    show y + c + a = y + a + c by ring, show y + c + b = y + b + c by ring]
  ring

lemma s3 {ι : Type*} [Fintype ι] {F G : ι → ZMod p → ZMod p → ℝ}
    (H : ∀ i x d, F i x d = G i x d) :
    ∑ i, ∑ x, ∑ d, F i x d = ∑ i, ∑ x, ∑ d, G i x d :=
  sum_congr rfl fun i _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun d _ => H i x d

lemma sl (Φ : ZMod p → ℝ) (c : ZMod p) : ∑ x, ∑ d, Φ (x + c * d) = p * ∑ x, Φ x := by
  rw [sum_comm]
  have : ∀ d, ∑ x, Φ (x + c * d) = ∑ x, Φ x := fun d => Equiv.sum_comp (Equiv.addRight (c * d)) Φ
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma rs (u : ZMod p) (hu : u ≠ 0) (F : ZMod p → ℝ) : ∑ h, F (u * h) = ∑ h, F h :=
  Equiv.sum_comp (Equiv.mulLeft₀ u hu) F

theorem gvn (c₀ c₁ c₂ c₃ : ZMod p) (hu0 : c₃ - c₀ ≠ 0) (hu1 : c₃ - c₁ ≠ 0) (hu2 : c₃ - c₂ ≠ 0)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ) (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1)
    (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
  have e1 : (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 2
      ≤ p * ∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h))) := by
    have e := st (ι := Unit) (fun _ => f₀) (fun _ => hf₀) c₀
      (fun _ x d => f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d))
    simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul, sh] at e
    refine Eq.trans_le ?_ (e.trans_eq ?_)
    · congr 1
      exact sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring
    · congr 1
      exact s3 fun h x d => by ring
  have e2 : (∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))) ^ 2 ≤
      p * p * ∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1))) := by
    have e := st (fun h y => f₁ y * f₁ (y + (c₁ - c₀) * h))
      (fun h y => am (hf₁ _) (hf₁ _)) c₁
      (fun h x d => (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))
    simp only [ZMod.card, sh] at e
    refine e.trans_eq ?_
    simp only [Fintype.sum_prod_type]
    congr 1
    exact sum_congr rfl fun h _ => s3 fun h' x d => by ring
  have e3 : (∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))) ^ 2 ≤
      p * p * p * ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) := by
    have e := st (fun (hh : ZMod p × ZMod p) y => f₂ y * f₂ (y + (c₂ - c₀) * hh.1) *
          (f₂ (y + (c₂ - c₁) * hh.2) * f₂ (y + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1)))
      (fun hh y => am (am (hf₂ _) (hf₂ _))
        (am (hf₂ _) (hf₂ _))) c₂
      (fun hh x d => f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sh] at e
    refine e.trans_eq ?_
    congr 1
    exact sum_congr rfl fun hh _ => s3 fun h x d => by rw [ca]; ring
  have q4 : ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) =
      p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
    simp only [Fintype.sum_prod_type]
    calc _ = ∑ h₁, ∑ h₂, ∑ h₃, (p : ℝ) *
          ∑ x, Cb f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) :=
          sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ =>
            sum_congr rfl fun h₃ _ => sl
              (fun y => Cb f₃ y ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃)) c₃
      _ = p * ∑ h₁, ∑ h₂, ∑ h₃,
          ∑ x, Cb f₃ x ((c₃ - c₀) * h₁) ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) := by
          simp only [mul_sum]
      _ = p * ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x h₁ h₂ h₃ := by
          congr 1
          rw [rs _ hu0 (fun a => ∑ h₂, ∑ h₃,
            ∑ x, Cb f₃ x a ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃))]
          refine sum_congr rfl fun h₁ _ => ?_
          rw [rs _ hu1 (fun b => ∑ h₃, ∑ x, Cb f₃ x h₁ b ((c₃ - c₂) * h₃))]
          refine sum_congr rfl fun h₂ _ => ?_
          exact rs _ hu2 (fun c => ∑ x, Cb f₃ x h₁ h₂ c)
      _ = p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
          congr 1
          calc _ = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
                Cb f₃ x h₁ h₂ h₃ :=
                sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => sum_comm
            _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
                Cb f₃ x h₁ h₂ h₃ :=
                sum_congr rfl fun h₁ _ => sum_comm
            _ = _ := sum_comm
  set L := ∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  set S1 := ∑ h, ∑ x, ∑ d, (f₁ (x + c₁ * d) * f₁ (x + c₁ * d + (c₁ - c₀) * h)) *
        ((f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * h)) *
          (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * h)))
  set S2 := ∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        (f₂ (x + c₂ * d) * f₂ (x + c₂ * d + (c₂ - c₀) * hh.1) *
          (f₂ (x + c₂ * d + (c₂ - c₁) * hh.2) *
            f₂ (x + c₂ * d + (c₂ - c₁) * hh.2 + (c₂ - c₀) * hh.1))) *
        (f₃ (x + c₃ * d) * f₃ (x + c₃ * d + (c₃ - c₀) * hh.1) *
          (f₃ (x + c₃ * d + (c₃ - c₁) * hh.2) *
            f₃ (x + c₃ * d + (c₃ - c₁) * hh.2 + (c₃ - c₀) * hh.1)))
  set T := ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃
  rw [q4] at e3
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have a1 : L ^ 4 ≤ (p : ℝ) ^ 4 * S2 := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (p * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) e1 2
      _ = (p : ℝ) ^ 2 * S1 ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * (p * p * S2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (p : ℝ) ^ 4 * S2 := by ring
  calc L ^ 8 = (L ^ 4) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 4 * S2) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    _ = (p : ℝ) ^ 8 * S2 ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 8 * (p * p * p * (p * T)) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = (p : ℝ) ^ 12 * T := by ring

end U1GvnIngredient

namespace U1Spectral

open Finset

variable {p : ℕ} [Fact p.Prime]

noncomputable def indicator (E : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  if x ∈ E then 1 else 0

noncomputable def progression (a b c d : ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ t, a x * b (x + t) * c (x + 2*t) * d (x + 3*t)

lemma indicator_sum (E : Finset (ZMod p)) :
    ∑ x, indicator E x = (E.card : ℝ) := by
  classical
  simp [indicator]

lemma indicator_bound (E : Finset (ZMod p)) (x : ZMod p) :
    |indicator E x| ≤ 1 := by
  classical
  by_cases hx : x ∈ E <;> simp [indicator, hx]

lemma density_bounds (E : Finset (ZMod p)) :
    0 ≤ (E.card : ℝ) / (p : ℝ) ∧ (E.card : ℝ) / (p : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcard : (E.card : ℝ) ≤ p := by
    exact_mod_cast (show E.card ≤ p by simpa [ZMod.card] using E.card_le_univ)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr hcard⟩

lemma balanced_sum (E : Finset (ZMod p)) :
    ∑ x, (indicator E x - (E.card : ℝ) / p) = 0 := by
  rw [sum_sub_distrib, indicator_sum]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp
  ring

lemma progression_constant (a : ℝ) :
    progression (fun _ : ZMod p => a) (fun _ => a) (fun _ => a) (fun _ => a)
      = a^4 * (p : ℝ)^2 := by
  simp only [progression, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

lemma progression_count (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p)*d ∈ E) :
    progression (indicator E) (indicator E) (indicator E) (indicator E) = E.card := by
  classical
  have hprod (x d : ZMod p) :
      indicator E x * indicator E (x+d) * indicator E (x+2*d) * indicator E (x+3*d)
        = if d = 0 then indicator E x else 0 := by
    by_cases hd : d = 0
    · subst d
      by_cases hx : x ∈ E <;> simp [indicator, hx]
    · by_cases h0 : x ∈ E
      · by_cases h1 : x+d ∈ E
        · by_cases h2 : x+2*d ∈ E
          · by_cases h3 : x+3*d ∈ E
            · exact False.elim (hfree ⟨x, d, hd, fun i hi => by
                interval_cases i <;> simpa using (by assumption)⟩)
            · simp [indicator, hd, h3]
          · simp [indicator, hd, h2]
        · simp [indicator, hd, h1]
      · simp [indicator, hd, h0]
  simp only [progression, hprod]
  simpa using indicator_sum E

lemma power_three (a b c Q : ℝ) (ha : a^8 ≤ Q) (hb : b^8 ≤ Q) (hc : c^8 ≤ Q) :
    (a+b+c)^8 ≤ (3 : ℝ)^8 * Q := by
  have habs (z : ℝ) : |z|^8 = z^8 := by
    calc
      |z|^8 = (|z|^2)^4 := by ring
      _ = (z^2)^4 := by rw [sq_abs]
      _ = z^8 := by ring
  have ht : |a+b+c| ≤ |a|+|b|+|c| := by
    linarith [abs_add_le (a+b) c, abs_add_le a b]
  have hpm := pow_sum_le_card_mul_sum_pow
    (s := (univ : Finset (Fin 3))) (f := ![|a|, |b|, |c|])
    (by
      intro i hi
      fin_cases i
      · exact abs_nonneg a
      · exact abs_nonneg b
      · exact abs_nonneg c) 7
  have hpm' : (|a|+|b|+|c|)^8 ≤ (3 : ℝ)^7 * (a^8+b^8+c^8) := by
    simpa [Fin.sum_univ_succ, habs, add_assoc] using hpm
  calc
    (a+b+c)^8 = |a+b+c|^8 := (habs _).symm
    _ ≤ (|a|+|b|+|c|)^8 := pow_le_pow_left₀ (abs_nonneg _) ht _
    _ ≤ (3 : ℝ)^7 * (a^8+b^8+c^8) := hpm'
    _ ≤ (3 : ℝ)^7 * (3*Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3 : ℝ)^8 * Q := by ring

lemma cast_difference_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) - (b : ZMod p) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply hab
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hh

lemma balanced_energy (hp5 : 5 ≤ p) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p)*d ∈ E) :
    let α : ℝ := (E.card : ℝ) / p
    let f : ZMod p → ℝ := fun x => indicator E x - α
    ((E.card : ℝ) - α^4*(p : ℝ)^2)^8 ≤
      (3 : ℝ)^8 * (p : ℝ)^12 *
        ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, U1GvnIngredient.Cb f x h₁ h₂ h₃ := by
  classical
  let u : ZMod p → ℝ := indicator E
  let α : ℝ := (E.card : ℝ) / p
  let f : ZMod p → ℝ := fun x => u x - α
  let Q : ℝ := (p : ℝ)^12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃,
    U1GvnIngredient.Cb f x h₁ h₂ h₃
  have hu : ∀ x, |u x| ≤ 1 := indicator_bound E
  have ha : |α| ≤ 1 := by
    obtain ⟨ha0, ha1⟩ := density_bounds E
    simpa only [α, abs_of_nonneg ha0] using ha1
  have hfzero : ∑ x, f x = 0 := balanced_sum E
  have hn (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hab : a ≠ b) :
      (a : ZMod p) - (b : ZMod p) ≠ 0 :=
    cast_difference_ne (by omega) (by omega) hab
  have h0 : (progression f u u u)^8 ≤ Q := by
    have h := U1GvnIngredient.gvn (1 : ZMod p) 2 3 0
      (by simpa using (hn 0 1 (by omega) (by omega) (by omega)))
      (by simpa using (hn 0 2 (by omega) (by omega) (by omega)))
      (by simpa using (hn 0 3 (by omega) (by omega) (by omega))) u u u f hu hu hu
    convert h using 1
    congr 1
    unfold progression
    refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    simp only [zero_mul, add_zero, one_mul]
    ring
  have h1 : (progression (fun _ => α) f u u)^8 ≤ Q := by
    have h := U1GvnIngredient.gvn (0 : ZMod p) 2 3 1
      (by simpa using (hn 1 0 (by omega) (by omega) (by omega)))
      (by simpa using (hn 1 2 (by omega) (by omega) (by omega)))
      (by simpa using (hn 1 3 (by omega) (by omega) (by omega))) (fun _ => α) u u f (fun _ => ha) hu hu
    convert h using 1
    congr 1
    unfold progression
    refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    simp only [zero_mul, add_zero, one_mul]
    ring
  have h2 : (progression (fun _ => α) (fun _ => α) f u)^8 ≤ Q := by
    have h := U1GvnIngredient.gvn (0 : ZMod p) 1 3 2
      (by simpa using (hn 2 0 (by omega) (by omega) (by omega)))
      (by simpa using (hn 2 1 (by omega) (by omega) (by omega)))
      (by simpa using (hn 2 3 (by omega) (by omega) (by omega))) (fun _ => α) (fun _ => α) u f
        (fun _ => ha) (fun _ => ha) hu
    convert h using 1
    congr 1
    unfold progression
    refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    simp only [zero_mul, add_zero, one_mul]
    ring
  have h3 : progression (fun _ => α) (fun _ => α) (fun _ => α) f = 0 := by
    calc
      progression (fun _ => α) (fun _ => α) (fun _ => α) f
          = α^3 * (∑ x, ∑ d, f (x + 3*d)) := by
              simp only [progression, mul_sum]
              refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
              ring
      _ = 0 := by rw [U1GvnIngredient.sl, hfzero]; simp
  have hsplit : (E.card : ℝ) - α^4*(p : ℝ)^2 =
      progression f u u u + progression (fun _ => α) f u u +
        progression (fun _ => α) (fun _ => α) f u := by
    rw [← progression_count E hfree, ← progression_constant α]
    change progression u u u u - progression (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) = _
    rw [← add_zero (_ + _ + _), ← h3]
    simp only [progression, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
    dsimp only [f]
    ring
  have hfinal := power_three _ _ _ _ h0 h1 h2
  rw [← hsplit] at hfinal
  simpa only [Q, mul_assoc] using hfinal

end U1Spectral

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R1.H2 := by
  intro p inst hp5 E hfree
  simpa only [U1Spectral.indicator, U1GvnIngredient.Cb] using
    U1Spectral.balanced_energy hp5 E hfree
