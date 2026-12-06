import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @agentcarlosian

-- The fiber energy estimate follows the fourth-moment argument of the companion x2 proof.
open Finset

namespace W
open Finset

variable {p : ℕ} [NeZero p]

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


lemma energy (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    Ssum f ξ ^ 4 ≤ (p : ℝ) ^ 9 *
      (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
  have hA := W.al f hf ξ
  have hA2 := W.cd (fun u x => ‖W.G f ξ u x‖)
  have hB := W.bl f hf ξ
  rw [W.sc] at hB
  have hNQ := (Nat.cast_le (α := ℝ)).2 (W.cl ξ)
  have hS : 0 ≤ W.Ssum f ξ := by unfold W.Ssum; positivity
  generalize W.Ssum f ξ = S at hS hA ⊢
  generalize ∑ u : ZMod p, ∑ x : ZMod p, ‖W.G f ξ u x‖ = A at hA hA2
  generalize ∑ u : ZMod p, ∑ x : ZMod p, ‖W.G f ξ u x‖ ^ 2 = T at hA2 hB
  generalize ((((univ : Finset (ZMod p × ZMod p × ZMod p)).filter (fun t : ZMod p × ZMod p × ZMod p =>
        ξ t.2.1 + ξ (t.2.2 + t.1) = ξ (t.2.1 + t.1) + ξ t.2.2)).card : ℕ) : ℝ) = N at hB hNQ
  generalize ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) = Q at hNQ ⊢
  have h1 : S ^ 2 ≤ (p : ℝ) ^ 2 * T :=
    (pow_le_pow_left₀ hS hA 2).trans hA2
  have h2 : S ^ 4 ≤ (p : ℝ) ^ 9 * Q := by
    have h3 : (S ^ 2) ^ 2 ≤ ((p : ℝ) ^ 2 * T) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * T) ^ 2 := h3
      _ = (p : ℝ) ^ 4 * T ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) * N)) := by gcongr
      _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * ((p : ℝ) * Q)) := by gcongr
      _ = (p : ℝ) ^ 9 * Q := by ring
  exact h2

end W

private noncomputable def cube {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : ZMod p → ℝ) (h : Fin n → ZMod p) (x : ZMod p) : ℝ :=
  ∏ τ : Fin n → Bool, f (x + ∑ r : Fin n, if τ r then h r else 0)

private noncomputable def mass {p : ℕ} [Fact p.Prime] {n : ℕ}
    (f : ZMod p → ℝ) (ξ : (Fin n → ZMod p) → ZMod p) (h : Fin n → ZMod p) : ℝ :=
  ‖∑ x : ZMod p, (cube f h x : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2

private lemma cube_bound {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (h : Fin n → ZMod p) (x : ZMod p) : |cube f h x| ≤ 1 := by
  unfold cube
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hf _)

private lemma popular {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : (Fin n → ZMod p) → ZMod p) (η : ℝ) (hη : 0 ≤ η)
    (hs : (p : ℝ)^n * p^2 * η ≤ ∑ h, mass f ξ h) :
    ∃ H : Finset (Fin n → ZMod p), (p : ℝ)^n * η / 2 ≤ H.card ∧
      ∀ h ∈ H, (p : ℝ)^2 * η / 2 ≤ mass f ξ h := by
  classical
  let b := (p : ℝ)^2 * η / 2
  let H := univ.filter (fun h ↦ b ≤ mass f ξ h)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hP : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbound (h : Fin n → ZMod p) : mass f ξ h ≤ (p : ℝ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc _ ≤ ∑ x : ZMod p, ‖(cube f h x : ℂ) * ZMod.stdAddChar (x * ξ h)‖ := norm_sum_le _ _
         _ ≤ ∑ _ : ZMod p, (1 : ℝ) := by
           refine sum_le_sum fun x _ ↦ ?_
           rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
           exact cube_bound f hf h x
         _ = _ := by simp [ZMod.card]
  have htotal : (∑ h, mass f ξ h) ≤ (H.card : ℝ) * p^2 + (p : ℝ)^n * b := by
    calc _ ≤ ∑ h, ((if h ∈ H then (p : ℝ)^2 else 0) + b) := by
           refine sum_le_sum fun h _ ↦ ?_
           by_cases hh : h ∈ H
           · rw [if_pos hh]; linarith [hbound h]
           · rw [if_neg hh, zero_add]
             exact le_of_lt (lt_of_not_ge (fun he ↦ hh (mem_filter.mpr ⟨mem_univ _, he⟩)))
         _ = _ := by simp [sum_add_distrib, ZMod.card, nsmul_eq_mul]
  refine ⟨H, ?_, fun h hh ↦ (mem_filter.mp hh).2⟩
  apply le_of_mul_le_mul_right (a := (p : ℝ)^2) _ (by positivity)
  dsimp [b] at htotal
  nlinarith only [hs.trans htotal]

private lemma cube_snoc {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (h : Fin n → ZMod p) (t x : ZMod p) :
    cube f (Fin.snoc (α := fun _ ↦ ZMod p) h t) x = cube f h x * cube f h (x+t) := by
  classical
  unfold cube
  rw [← Equiv.prod_comp (Fin.snocEquiv (fun _ : Fin (n+1) ↦ Bool)), Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [mul_comm]
  apply congrArg₂ (· * ·) <;> apply prod_congr rfl <;> intros <;> congr 1 <;> ac_rfl

private noncomputable def graphEnergy {p : ℕ} [Fact p.Prime] (φ : ZMod p → ZMod p) : ℝ :=
  (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter (fun w ↦
    w.1 + w.2.1 = w.2.2.1 + w.2.2.2 ∧ φ w.1 + φ w.2.1 = φ w.2.2.1 + φ w.2.2.2)).card : ℝ)

private lemma directional {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : (Fin (n+1) → ZMod p) → ZMod p) (η : ℝ) (hη : 0 ≤ η)
    (hs : (p : ℝ)^n * p^3 * η ≤ ∑ h, mass f ξ h) :
    (p : ℝ)^n * p^3 * η^4 ≤ ∑ h : Fin n → ZMod p,
      graphEnergy (fun t ↦ ξ (Fin.snoc (α := fun _ ↦ ZMod p) h t)) := by
  classical
  let S (h : Fin n → ZMod p) := ∑ t : ZMod p, mass f ξ (Fin.snoc (α := fun _ ↦ ZMod p) h t)
  let E (h : Fin n → ZMod p) := graphEnergy (fun t ↦ ξ (Fin.snoc (α := fun _ ↦ ZMod p) h t))
  have hsum : (∑ h, mass f ξ h) = ∑ h, S h := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) ↦ ZMod p)), Fintype.sum_prod_type_right]
    rfl
  rw [hsum] at hs
  have hE (h : Fin n → ZMod p) : S h ^ 4 ≤ (p : ℝ)^9 * E h := by
    have he := W.energy (cube f h) (cube_bound f hf h) (fun t ↦ ξ (Fin.snoc (α := fun _ ↦ ZMod p) h t))
    simpa only [S, mass, cube_snoc, W.Ssum, E, graphEnergy] using he
  let C := (p : ℝ)^n
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hC : 0 < C := by dsimp [C]; positivity
  have cs (a : (Fin n → ZMod p) → ℝ) : (∑ h, a h)^2 ≤ C * ∑ h, a h^2 := by
    simpa [C, Fintype.card_fun, ZMod.card] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))
  have h4 : (∑ h, S h)^4 ≤ C^3 * ((p : ℝ)^9 * ∑ h, E h) := by
    calc (∑ h, S h)^4 = ((∑ h, S h)^2)^2 := by ring
         _ ≤ (C * ∑ h, S h^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (cs S) _
         _ = C^2 * (∑ h, S h^2)^2 := by ring
         _ ≤ C^2 * (C * ∑ h, (S h^2)^2) := mul_le_mul_of_nonneg_left (cs (fun h ↦ S h^2)) (sq_nonneg _)
         _ = C^3 * ∑ h, S h^4 := by simp_rw [← pow_mul]; ring
         _ ≤ C^3 * ∑ h, (p : ℝ)^9 * E h := mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ hE h) (by positivity)
         _ = _ := by rw [← mul_sum]
  have hlow := (pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)^n * p^3 * η) hs 4).trans h4
  change C * (p : ℝ)^3 * η^4 ≤ ∑ h, E h
  apply le_of_mul_le_mul_left (a := C^3 * (p : ℝ)^9) _ (by positivity)
  change (C * (p : ℝ)^3 * η)^4 ≤ _ at hlow
  linarith only [hlow]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro p _ f ξ η hf hη
  dsimp only
  simp_rw [W.ee]
  intro hs
  change (p : ℝ)^4 * η ≤ ∑ h, mass f ξ h at hs
  obtain ⟨H, hcard, hpop⟩ := popular f hf ξ η hη (by convert hs using 1 <;> ring)
  refine ⟨H, hcard, hpop, ?_⟩
  have hE := directional (n := 1) f hf ξ η hη (by convert hs using 1 <;> ring)
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod p)).symm] at hE
  have heq (a t : ZMod p) : Fin.snoc (α := fun _ : Fin 2 ↦ ZMod p)
      ((Equiv.funUnique (Fin 1) (ZMod p)).symm a) t = ![a,t] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [heq] at hE
  simpa only [show (p : ℝ)^1 * (p : ℝ)^3 = (p : ℝ)^4 by ring, graphEnergy] using hE
