import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H2_R1

-- Credit: @agentcarlosian
-- The single-slice character identities and energy estimate are adapted from
-- proofs/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R2.H2.lean.

open Finset

namespace Erdos142LogSixSlices

variable {p : ℕ} [NeZero p]

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = 1 := one_mul 1

lemma ee (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

noncomputable def Ssum (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) : ℝ :=
  ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2

noncomputable def g (f : ZMod p → ℝ) (u s : ZMod p) : ℝ := f s * f (s - u)

noncomputable def G (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (u x : ZMod p) : ℂ :=
  ∑ h : ZMod p, (g f u (x + h) : ℂ) * ZMod.stdAddChar (u * ξ h)

noncomputable def C (f : ZMod p → ℝ) (u v : ZMod p) : ℝ := ∑ s : ZMod p, g f u s * g f u (s + v)

noncomputable def D (ξ : ZMod p → ZMod p) (u v : ZMod p) : ℂ :=
  ∑ h : ZMod p, ZMod.stdAddChar (u * (ξ h - ξ (h + v)))

lemma ae (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((Ssum f ξ : ℝ) : ℂ) = ∑ u : ZMod p, ∑ x : ZMod p, ((f x * f (x - u) : ℝ) : ℂ) * G f ξ u x := by
  rw [Ssum, Complex.ofReal_sum]
  simp_rw [sn, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [G, mul_sum]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun x _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.subLeft_apply, g]
  rw [show x - u + h = x + h - u by ring]
  have hc : (ZMod.stdAddChar (x * ξ h) : ℂ) * ZMod.stdAddChar (-((x - u) * ξ h)) =
      ZMod.stdAddChar (u * ξ h) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((f x : ℂ) * f (x + h) * f (x - u) * f (x + h - u))) * hc

lemma al (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    Ssum f ξ ≤ ∑ u : ZMod p, ∑ x : ZMod p, ‖G f ξ u x‖ := by
  have hS : 0 ≤ Ssum f ξ := by unfold Ssum; positivity
  rw [← Real.norm_of_nonneg hS, ← Complex.norm_real, ae]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have := mul_le_one₀ (hf x) (abs_nonneg _) (hf (x - u))
  exact mul_le_of_le_one_left (norm_nonneg _) this

lemma cd (a : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ x : ZMod p, a u x) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ x : ZMod p, a u x ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun u => ∑ x, a u x)
  have h2 : ∀ u, (∑ x, a u x) ^ 2 ≤ (p : ℝ) * ∑ x, a u x ^ 2 := fun u => by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun x => a u x)
    simpa [ZMod.card] using this
  simp only [card_univ, ZMod.card] at h1
  calc _ ≤ _ := h1
    _ ≤ (p : ℝ) * ∑ u : ZMod p, ((p : ℝ) * ∑ x, a u x ^ 2) := by
        gcongr with u; exact h2 u
    _ = _ := by rw [← mul_sum]; ring

lemma be (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (u : ZMod p) :
    ((∑ x : ZMod p, ‖G f ξ u x‖ ^ 2 : ℝ) : ℂ) = ∑ v : ZMod p, (C f u v : ℂ) * D ξ u v := by
  rw [Complex.ofReal_sum]
  simp_rw [sn, G, map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  simp_rw [C, D, Complex.ofReal_sum, sum_mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  refine (sum_congr rfl fun s _ => sum_comm).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight h)]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft h)]
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.subRight_apply, Equiv.coe_addLeft]
  rw [sub_add_cancel, show s - h + (h + v) = s + v by ring]
  have hc : (ZMod.stdAddChar (u * ξ h) : ℂ) * ZMod.stdAddChar (-(u * ξ (h + v))) =
      ZMod.stdAddChar (u * (ξ h - ξ (h + v))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  push_cast
  linear_combination (-((g f u s : ℂ) * g f u (s + v))) * hc

lemma cp (a b : ZMod p → ZMod p → ℝ) :
    (∑ u : ZMod p, ∑ v : ZMod p, a u v * b u v) ^ 2 ≤
      (∑ u : ZMod p, ∑ v : ZMod p, a u v ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, b u v ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
    (fun q => a q.1 q.2) (fun q => b q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma bl (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ u : ZMod p, ∑ x : ZMod p, ‖G f ξ u x‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖D ξ u v‖ ^ 2 := by
  have hT : ∑ u : ZMod p, ∑ x : ZMod p, ‖G f ξ u x‖ ^ 2 ≤
      ∑ u : ZMod p, ∑ v : ZMod p, |C f u v| * ‖D ξ u v‖ := by
    refine sum_le_sum fun u _ => ?_
    rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ∑ x, ‖G f ξ u x‖ ^ 2),
      ← Complex.norm_real, be]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hg : ∀ u s, |g f u s| ≤ 1 := fun u s => by
    rw [g, abs_mul]; exact mul_le_one₀ (hf s) (abs_nonneg _) (hf _)
  have hC : ∀ u v, C f u v ^ 2 ≤ (p : ℝ) ^ 2 := fun u v => by
    have h1 : |C f u v| ≤ p := by
      rw [C]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ s : ZMod p, |g f u s * g f u (s + v)| ≤ ∑ s : ZMod p, (1 : ℝ) :=
            sum_le_sum fun s _ => by
              rw [abs_mul]; exact mul_le_one₀ (hg u s) (abs_nonneg _) (hg u _)
        _ = p := by simp [ZMod.card]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hCsum : ∑ u : ZMod p, ∑ v : ZMod p, |C f u v| ^ 2 ≤ (p : ℝ) ^ 4 := by
    calc ∑ u : ZMod p, ∑ v : ZMod p, |C f u v| ^ 2 ≤ ∑ u : ZMod p, ∑ v : ZMod p, (p : ℝ) ^ 2 :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => by rw [sq_abs]; exact hC u v
      _ = (p : ℝ) ^ 4 := by simp [ZMod.card]; ring
  calc (∑ u : ZMod p, ∑ x : ZMod p, ‖G f ξ u x‖ ^ 2) ^ 2
      ≤ (∑ u : ZMod p, ∑ v : ZMod p, |C f u v| * ‖D ξ u v‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT 2
    _ ≤ (∑ u : ZMod p, ∑ v : ZMod p, |C f u v| ^ 2) * ∑ u : ZMod p, ∑ v : ZMod p, ‖D ξ u v‖ ^ 2 :=
        cp _ _
    _ ≤ (p : ℝ) ^ 4 * ∑ u : ZMod p, ∑ v : ZMod p, ‖D ξ u v‖ ^ 2 := by
        gcongr

lemma sc (ξ : ZMod p → ZMod p) :
    ∑ u : ZMod p, ∑ v : ZMod p, ‖D ξ u v‖ ^ 2 = (p : ℝ) *
      ((univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ξ t.2.1 + ξ (t.2.2 + t.1) = ξ (t.2.1 + t.1) + ξ t.2.2)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum]
  simp_rw [sn, D, map_sum, ← AddChar.map_neg_eq_conj, sum_mul_sum,
    ← AddChar.map_add_eq_mul]
  have hw : ∀ u v h h' : ZMod p, u * (ξ h - ξ (h + v)) + -(u * (ξ h' - ξ (h' + v))) =
      u * (ξ h + ξ (h' + v) - (ξ (h + v) + ξ h')) := by intros; ring
  simp_rw [hw]
  rw [sum_comm]
  have h2 : ∀ v : ZMod p, ∑ u : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
      (ZMod.stdAddChar (u * (ξ h + ξ (h' + v) - (ξ (h + v) + ξ h'))) : ℂ) =
      ∑ h : ZMod p, ∑ h' : ZMod p,
        if ξ h + ξ (h' + v) = ξ (h + v) + ξ h' then (p : ℂ) else 0 := by
    intro v
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
  simp_rw [h2]
  rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun h _ =>
    sum_congr rfl fun h' _ => ?_
  split_ifs <;> simp

lemma cl (ξ : ZMod p → ZMod p) :
    (univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ξ t.2.1 + ξ (t.2.2 + t.1) = ξ (t.2.1 + t.1) + ξ t.2.2)).card ≤
      ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card := by
  refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2 + t.1, t.2.1 + t.1, t.2.2)) ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨by ring, ht⟩
  · intro t _ t' _ htt
    simp only [Prod.mk.injEq] at htt
    obtain ⟨h1, h2, h3, h4⟩ := htt
    have e1 : t.1 = t'.1 := by
      have := h3; rw [h1] at this; exact add_left_cancel this
    exact Prod.ext e1 (Prod.ext h1 h4)


noncomputable def energy (ξ : ZMod p → ZMod p) : ℝ :=
  (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ)

/-- The fourth power of the derivative spectrum is controlled by graph energy. -/
lemma slice_bound (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    Ssum f ξ ^ 4 ≤ (p : ℝ) ^ 9 * energy ξ := by
  let T := ∑ u : ZMod p, ∑ x : ZMod p, ‖G f ξ u x‖ ^ 2
  have hS : 0 ≤ Ssum f ξ := by unfold Ssum; positivity
  have hST : Ssum f ξ ^ 2 ≤ (p : ℝ) ^ 2 * T :=
    (pow_le_pow_left₀ hS (al f hf ξ) 2).trans (cd (fun u x => ‖G f ξ u x‖))
  have hT := bl f hf ξ
  rw [sc] at hT
  have hQ := (Nat.cast_le (α := ℝ)).2 (cl ξ)
  have hTE : T ^ 2 ≤ (p : ℝ) ^ 4 * ((p : ℝ) * energy ξ) :=
    hT.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity))
  calc Ssum f ξ ^ 4 = (Ssum f ξ ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hST 2
    _ = (p : ℝ) ^ 4 * T ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) * energy ξ)) :=
      mul_le_mul_of_nonneg_left hTE (by positivity)
    _ = (p : ℝ) ^ 9 * energy ξ := by ring

/-- Two applications of Cauchy-Schwarz on the product of the shift spaces. -/
lemma sum_fourth (s : ZMod p → ZMod p → ℝ) :
    (∑ a, ∑ b, s a b) ^ 4 ≤ (p : ℝ) ^ 6 * ∑ a, ∑ b, s a b ^ 4 := by
  have cs (t : ZMod p → ZMod p → ℝ) :
      (∑ a, ∑ b, t a b) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ a, ∑ b, t a b ^ 2 := by
    simpa only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, ZMod.card,
      Nat.cast_mul, sq] using
      (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p × ZMod p)))
        (f := fun ab => t ab.1 ab.2))
  have h := cs (fun a b => s a b ^ 2)
  simp only [← pow_mul] at h
  calc (∑ a, ∑ b, s a b) ^ 4 = ((∑ a, ∑ b, s a b) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ a, ∑ b, s a b ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs s) 2
    _ = (p : ℝ) ^ 4 * (∑ a, ∑ b, s a b ^ 2) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 2 * ∑ a, ∑ b, s a b ^ 4) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Erdos142LogSixSlices

open Erdos142LogSixSlices in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R1_H2_R1.H3 := by
  intro p _ f θ hf hθ g1 g2 g3 ξ hspec
  let S := fun a b => Ssum (g2 a b) (ξ a b)
  let Q := fun a b => energy (ξ a b)
  simp_rw [ee] at hspec
  change (p : ℝ) ^ 5 * θ ≤ ∑ a, ∑ b, S a b at hspec
  change θ ^ 4 * (p : ℝ) ^ 5 ≤ ∑ a, ∑ b, Q a b
  have hg1 (a x : ZMod p) : |g1 a x| ≤ 1 :=
    abs_mul_le_one (hf _) (hf _)
  have hg2 (a b x : ZMod p) : |g2 a b x| ≤ 1 :=
    abs_mul_le_one (hg1 a _) (hg1 a _)
  have hsum : (∑ a, ∑ b, S a b ^ 4) ≤ (p : ℝ) ^ 9 * ∑ a, ∑ b, Q a b := by
    simp_rw [mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
      slice_bound (g2 a b) (hg2 a b) (ξ a b)
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply le_of_mul_le_mul_left (a := (p : ℝ) ^ 15) _ (by positivity)
  calc (p : ℝ) ^ 15 * (θ ^ 4 * (p : ℝ) ^ 5) = ((p : ℝ) ^ 5 * θ) ^ 4 := by ring
    _ ≤ (∑ a, ∑ b, S a b) ^ 4 := pow_le_pow_left₀ (by positivity) hspec 4
    _ ≤ (p : ℝ) ^ 6 * ∑ a, ∑ b, S a b ^ 4 := sum_fourth S
    _ ≤ (p : ℝ) ^ 6 * ((p : ℝ) ^ 9 * ∑ a, ∑ b, Q a b) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (p : ℝ) ^ 15 * ∑ a, ∑ b, Q a b := by ring
