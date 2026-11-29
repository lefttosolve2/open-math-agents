import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace E142P47363
open Finset

variable {p : ℕ} [NeZero p]

lemma e_eq (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma norm_stdAddChar (a : ZMod p) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by
  have h1 : ((‖(ZMod.stdAddChar a : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [sq_norm_eq, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have h2 : ‖(ZMod.stdAddChar a : ℂ)‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg (ZMod.stdAddChar a : ℂ)]

lemma parseval (u : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ t : ZMod p, (u t : ℂ) * ZMod.stdAddChar (t * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, (u t) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [sq_norm_eq]
  push_cast
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Finset.sum_mul_sum]
  have key : ∀ x i j : ZMod p, (u i : ℂ) * ZMod.stdAddChar (i * x) *
      ((u j : ℂ) * ZMod.stdAddChar (-(j * x))) =
      (u i : ℂ) * (u j : ℂ) * ZMod.stdAddChar (x * (i - j)) := by
    intro x i j
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [key]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_comm)).trans ?_
  have h2 : ∀ i y : ZMod p, ∑ x : ZMod p, (u i : ℂ) * (u y : ℂ) * ZMod.stdAddChar (x * (i - y))
      = if i = y then (u i : ℂ) * (u y : ℂ) * p else 0 := by
    intro i y
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : i = y
    · simp [h]
    · simp [h, sub_eq_zero]
  simp_rw [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

noncomputable def G (g : ZMod p → ℝ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)

noncomputable def corr (g : ZMod p → ℝ) (t : ZMod p) : ℝ := ∑ y : ZMod p, g y * g (y + t)

noncomputable def U2 (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)

lemma sq_norm_G (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖G g ξ‖ ^ 2 : ℝ) : ℂ) = ∑ t : ZMod p, (corr g t : ℂ) * ZMod.stdAddChar (t * ξ) := by
  rw [sq_norm_eq, G, map_sum, Finset.sum_mul_sum]
  simp_rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  rw [Finset.sum_comm]
  have hy : ∀ y : ZMod p, ∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * ξ) *
      ((g y : ℂ) * ZMod.stdAddChar (-(y * ξ))) =
      ∑ t : ZMod p, (g y : ℂ) * (g (y + t) : ℂ) * ZMod.stdAddChar (t * ξ) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addLeft y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    have e1 : (y + t) * ξ + -(y * ξ) = t * ξ := by ring
    rw [e1]
    ring
  simp_rw [hy]
  rw [Finset.sum_comm]
  simp_rw [corr, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]

lemma sum_corr_sq (g : ZMod p → ℝ) : ∑ t : ZMod p, corr g t ^ 2 = U2 g := by
  simp_rw [U2, corr, sq, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_right_comm i t h]
  ring

lemma sum_pow4_G (g : ZMod p → ℝ) : ∑ ξ : ZMod p, ‖G g ξ‖ ^ 4 = (p : ℝ) * U2 g := by
  have h : ∀ ξ : ZMod p, ‖G g ξ‖ ^ 4 = (‖G g ξ‖ ^ 2) ^ 2 := fun _ => by ring
  simp_rw [h]
  rw [← sum_corr_sq, ← parseval]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← sq_norm_G, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma norm_G_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (ξ : ZMod p) : ‖G g ξ‖ ≤ (p : ℝ) := by
  calc ‖G g ξ‖
      ≤ ∑ x : ZMod p, ‖(g x : ℂ) * ZMod.stdAddChar (x * ξ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdAddChar, mul_one]
        exact hg x
    _ = (p : ℝ) := by simp [ZMod.card]

lemma sum_sq_G_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∑ ξ : ZMod p, ‖G g ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  unfold G
  rw [parseval]
  have hsq : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2
        ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg x)
      _ = (p : ℝ) := by simp [ZMod.card]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith

noncomputable def Fhat (f : ZMod p → ℝ) (u : ZMod p × ZMod p) : ℂ :=
  G (fun x => f x * f (x + u.1)) u.2

noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 0 else (starRingEnd ℂ z) / (‖z‖ : ℂ)

lemma unitPhase_mul (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_mul_eq_mul_div, mul_comm, ← sq_norm_eq]
    push_cast
    rw [sq, mul_div_cancel_right₀ _ hn]

lemma norm_unitPhase_le (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz, norm_div, RingHomIsometric.norm_map, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

lemma cross_sum_eq (f : ZMod p → ℝ) (u v : ZMod p × ZMod p) :
    ∑ x : ZMod p, (f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2) *
        ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2))) =
      ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * (starRingEnd ℂ) (Fhat f (v - u)) := by
  rw [Fhat, G, map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft (-u.1))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_addLeft, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_mul, map_mul,
    Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  have h1 : -u.1 + z + u.1 = z := by abel
  have h2 : -u.1 + z + v.1 = z + (v.1 - u.1) := by abel
  rw [h1, h2]
  have hchar : ZMod.stdAddChar ((-u.1 + z) * u.2) * ZMod.stdAddChar (-((-u.1 + z) * v.2)) =
      ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * ZMod.stdAddChar (-(z * (v.2 - u.2))) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (f z : ℂ) * ZMod.stdAddChar ((-u.1 + z) * u.2) *
        ((f (z + (v.1 - u.1)) : ℂ) * ZMod.stdAddChar (-((-u.1 + z) * v.2)))
      = (f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) *
          (ZMod.stdAddChar ((-u.1 + z) * u.2) * ZMod.stdAddChar (-((-u.1 + z) * v.2))) := by ring
    _ = (f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) *
          (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) * ZMod.stdAddChar (-(z * (v.2 - u.2)))) := by
        rw [hchar]
    _ = ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
          ((f z : ℂ) * (f (z + (v.1 - u.1)) : ℂ) * ZMod.stdAddChar (-(z * (v.2 - u.2)))) := by
        ring

lemma energy_eq_sum_r_sq {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    (Γ : Finset G₀) :
    ∑ d : G₀, (((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)).card : ℝ) ^ 2 =
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  let D_diff := ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.2 - q.1.1 = q.2.2 - q.2.1)
  have hbij : D_diff.card =
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2))).card := by
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
    · intro q hq
      simp only [D_diff, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, ?_⟩
      have heq := sub_eq_sub_iff_add_eq_add.mp hq.2
      calc q.1.1 + q.2.2 = q.2.2 + q.1.1 := add_comm _ _
        _ = q.1.2 + q.2.1 := heq.symm
        _ = q.2.1 + q.1.2 := add_comm _ _
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro q hq
      refine ⟨((q.1.1, q.2.2), (q.2.1, q.1.2)), ?_, ?_⟩
      · simp only [D_diff, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.2.1, hq.1.1.2⟩⟩, ?_⟩
        have heq := hq.2
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using heq.symm)
      · rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        rfl
  norm_cast
  rw [← hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.2 - q.1.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfib : D_diff.filter (fun q => q.1.2 - q.1.1 = d) =
      ((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)) ×ˢ
        ((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)) := by
    ext ⟨uv₁, uv₂⟩
    simp only [D_diff, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hd⟩
      exact ⟨⟨h1, hd⟩, ⟨h2, heq.symm.trans hd⟩⟩
    · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, hd1.trans hd2.symm⟩, hd1⟩
  rw [hfib, Finset.card_product, sq]

end E142P47363

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro p _ f η hf hη hU3
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hb : ∀ h x : ZMod p, |f x * f (x + h)| ≤ 1 := fun h x => by
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)
  let Γ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun u => (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2)
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp_rw [E142P47363.e_eq]
    exact (Finset.mem_filter.mp hu).2
  · intro h
    let Sh := Γ.filter (fun u => u.1 = h)
    let emb : ZMod p ↪ ZMod p × ZMod p := ⟨fun ξ => (h, ξ), fun a b hab => (Prod.mk.inj hab).2⟩
    have hsub : Sh ⊆ Finset.univ.map emb := by
      intro u hu
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_map.mpr ⟨u.2, Finset.mem_univ _, rfl⟩
    have hlow : (Sh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤ ∑ u ∈ Sh, ‖E142P47363.Fhat f u‖ ^ 2 := by
      calc (Sh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2)
          = ∑ _u ∈ Sh, (η / 2) * (p : ℝ) ^ 2 := by simp
        _ ≤ ∑ u ∈ Sh, ‖E142P47363.Fhat f u‖ ^ 2 :=
            Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hup : ∑ u ∈ Sh, ‖E142P47363.Fhat f u‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
      calc ∑ u ∈ Sh, ‖E142P47363.Fhat f u‖ ^ 2
          ≤ ∑ u ∈ Finset.univ.map emb, ‖E142P47363.Fhat f u‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ ξ : ZMod p, ‖E142P47363.G (fun x => f x * f (x + h)) ξ‖ ^ 2 := by
            rw [Finset.sum_map]
            rfl
        _ ≤ (p : ℝ) ^ 2 := E142P47363.sum_sq_G_le _ (hb h)
    have hpos : 0 < (η / 2) * (p : ℝ) ^ 2 := by positivity
    have hcomb : (Sh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤ (2 / η) * ((η / 2) * (p : ℝ) ^ 2) := by
      calc (Sh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2)
          ≤ (p : ℝ) ^ 2 := hlow.trans hup
        _ = (2 / η) * ((η / 2) * (p : ℝ) ^ 2) := by field_simp
    exact le_of_mul_le_mul_right hcomb hpos
  · -- Prove L4 lower bound on Γ first, used for both card and energy!
    have hF_le : ∀ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ≤ (p : ℝ) :=
      fun u => E142P47363.norm_G_le _ (hb u.1) u.2
    have hL2_univ : ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
      rw [Fintype.sum_prod_type]
      calc ∑ h : ZMod p, ∑ ξ : ZMod p, ‖E142P47363.G (fun x => f x * f (x + h)) ξ‖ ^ 2
          ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun h _ => E142P47363.sum_sq_G_le _ (hb h)
        _ = (p : ℝ) ^ 3 := by
            simp [ZMod.card]
            ring
    have hU3_eq : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ h₃ : ZMod p, E142P47363.U2 (fun x => f x * f (x + h₃)) := by
      simp only [E142P47363.U2]
      refine (Finset.sum_congr rfl fun x _ =>
        (Finset.sum_congr rfl fun h1 _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h3 _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
      ring
    have hL4_univ : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 4 := by
      rw [Fintype.sum_prod_type]
      dsimp only [E142P47363.Fhat]
      have hsum4 : ∑ h : ZMod p, ∑ ξ : ZMod p, ‖E142P47363.G (fun x => f x * f (x + h)) ξ‖ ^ 4 =
          (p : ℝ) * ∑ h : ZMod p, E142P47363.U2 (fun x => f x * f (x + h)) := by
        simp_rw [E142P47363.sum_pow4_G, ← Finset.mul_sum]
      rw [hsum4, ← hU3_eq]
      calc η * (p : ℝ) ^ 5
          = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
        _ ≤ (p : ℝ) * _ := mul_le_mul_of_nonneg_left hU3 hp.le
    have hL4_comp : ∑ u ∈ Finset.univ.filter (fun u => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2),
        ‖E142P47363.Fhat f u‖ ^ 4 ≤ (η / 2) * (p : ℝ) ^ 5 := by
      calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2),
              ((η / 2) * (p : ℝ) ^ 2) * ‖E142P47363.Fhat f u‖ ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hlt := not_le.mp (Finset.mem_filter.mp hu).2
            have h4 : ‖E142P47363.Fhat f u‖ ^ 4 = ‖E142P47363.Fhat f u‖ ^ 2 * ‖E142P47363.Fhat f u‖ ^ 2 := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ ≤ ∑ u : ZMod p × ZMod p, ((η / 2) * (p : ℝ) ^ 2) * ‖E142P47363.Fhat f u‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = ((η / 2) * (p : ℝ) ^ 2) * ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ ((η / 2) * (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := by gcongr
        _ = (η / 2) * (p : ℝ) ^ 5 := by ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p × ZMod p))
      (fun u => (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2)
      (fun u => ‖E142P47363.Fhat f u‖ ^ 4)
    have hL4_Γ : (η / 2) * (p : ℝ) ^ 5 ≤ ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ^ 4 := by
      dsimp only [Γ]
      linarith
    have hL4_card : ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ^ 4 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ^ 4
          ≤ ∑ _u ∈ Γ, (p : ℝ) ^ 4 := Finset.sum_le_sum fun u _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hF_le u) 4
        _ = (Γ.card : ℝ) * (p : ℝ) ^ 4 := by simp
    have hp4 : (0 : ℝ) < (p : ℝ) ^ 4 := by positivity
    have hmul : ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 4 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 4 = (η / 2) * (p : ℝ) ^ 5 := by ring
        _ ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := hL4_Γ.trans hL4_card
    exact le_of_mul_le_mul_right hmul hp4
  · -- Obligation 4: Additive energy lower bound
    have hF_le : ∀ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ≤ (p : ℝ) :=
      fun u => E142P47363.norm_G_le _ (hb u.1) u.2
    have hL2_univ : ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
      rw [Fintype.sum_prod_type]
      calc ∑ h : ZMod p, ∑ ξ : ZMod p, ‖E142P47363.G (fun x => f x * f (x + h)) ξ‖ ^ 2
          ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun h _ => E142P47363.sum_sq_G_le _ (hb h)
        _ = (p : ℝ) ^ 3 := by
            simp [ZMod.card]
            ring
    have hU3_eq : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ h₃ : ZMod p, E142P47363.U2 (fun x => f x * f (x + h₃)) := by
      simp only [E142P47363.U2]
      refine (Finset.sum_congr rfl fun x _ =>
        (Finset.sum_congr rfl fun h1 _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h3 _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
      ring
    have hL4_univ : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 4 := by
      rw [Fintype.sum_prod_type]
      dsimp only [E142P47363.Fhat]
      have hsum4 : ∑ h : ZMod p, ∑ ξ : ZMod p, ‖E142P47363.G (fun x => f x * f (x + h)) ξ‖ ^ 4 =
          (p : ℝ) * ∑ h : ZMod p, E142P47363.U2 (fun x => f x * f (x + h)) := by
        simp_rw [E142P47363.sum_pow4_G, ← Finset.mul_sum]
      rw [hsum4, ← hU3_eq]
      calc η * (p : ℝ) ^ 5
          = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
        _ ≤ (p : ℝ) * _ := mul_le_mul_of_nonneg_left hU3 hp.le
    have hL4_comp : ∑ u ∈ Finset.univ.filter (fun u => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2),
        ‖E142P47363.Fhat f u‖ ^ 4 ≤ (η / 2) * (p : ℝ) ^ 5 := by
      calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u => ¬ (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2),
              ((η / 2) * (p : ℝ) ^ 2) * ‖E142P47363.Fhat f u‖ ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hlt := not_le.mp (Finset.mem_filter.mp hu).2
            have h4 : ‖E142P47363.Fhat f u‖ ^ 4 = ‖E142P47363.Fhat f u‖ ^ 2 * ‖E142P47363.Fhat f u‖ ^ 2 := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ ≤ ∑ u : ZMod p × ZMod p, ((η / 2) * (p : ℝ) ^ 2) * ‖E142P47363.Fhat f u‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = ((η / 2) * (p : ℝ) ^ 2) * ∑ u : ZMod p × ZMod p, ‖E142P47363.Fhat f u‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ ((η / 2) * (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := by gcongr
        _ = (η / 2) * (p : ℝ) ^ 5 := by ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p × ZMod p))
      (fun u => (η / 2) * (p : ℝ) ^ 2 ≤ ‖E142P47363.Fhat f u‖ ^ 2)
      (fun u => ‖E142P47363.Fhat f u‖ ^ 4)
    have hL4_Γ : (η / 2) * (p : ℝ) ^ 5 ≤ ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ^ 4 := by
      dsimp only [Γ]
      linarith
    have hL1_Γ : (η / 2) * (p : ℝ) ^ 2 ≤ ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ := by
      have hle : ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ^ 4 ≤ (p : ℝ) ^ 3 * ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have h3 : ‖E142P47363.Fhat f u‖ ^ 3 ≤ (p : ℝ) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) (hF_le u) 3
        calc ‖E142P47363.Fhat f u‖ ^ 4
            = ‖E142P47363.Fhat f u‖ ^ 3 * ‖E142P47363.Fhat f u‖ := by ring
          _ ≤ (p : ℝ) ^ 3 * ‖E142P47363.Fhat f u‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
      have hmul : (p : ℝ) ^ 3 * ((η / 2) * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 3 * ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ := by
        calc (p : ℝ) ^ 3 * ((η / 2) * (p : ℝ) ^ 2) = (η / 2) * (p : ℝ) ^ 5 := by ring
          _ ≤ _ := hL4_Γ.trans hle
      exact le_of_mul_le_mul_left hmul hp3
    let w : ZMod p × ZMod p → ℂ := fun u => E142P47363.unitPhase (E142P47363.Fhat f u)
    let Sx : ZMod p → ℂ := fun x =>
      ∑ u ∈ Γ, w u * ((f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2))
    have hL1_le_Sx : ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ ≤ ∑ x : ZMod p, ‖Sx x‖ := by
      have hid : ((∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ : ℝ) : ℂ) = ∑ x : ZMod p, (f x : ℂ) * Sx x := by
        rw [Complex.ofReal_sum]
        simp_rw [← E142P47363.unitPhase_mul, E142P47363.Fhat, E142P47363.G, Complex.ofReal_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [Sx, w, E142P47363.Fhat, E142P47363.G]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Complex.ofReal_mul]
        ring
      have hnorm : ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ = ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖ := by
        have hnn : 0 ≤ ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        calc ∑ u ∈ Γ, ‖E142P47363.Fhat f u‖
            = ‖((∑ u ∈ Γ, ‖E142P47363.Fhat f u‖ : ℝ) : ℂ)‖ :=
              (Complex.norm_of_nonneg hnn).symm
          _ = ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖ := by rw [hid]
      rw [hnorm]
      calc ‖∑ x : ZMod p, (f x : ℂ) * Sx x‖
          ≤ ∑ x : ZMod p, ‖(f x : ℂ) * Sx x‖ := norm_sum_le _ _
        _ ≤ ∑ x : ZMod p, ‖Sx x‖ := Finset.sum_le_sum fun x _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
    have hcs1 : (∑ x : ZMod p, ‖Sx x‖) ^ 2 ≤ (p : ℝ) * ∑ x : ZMod p, ‖Sx x‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
        (fun _ => (1 : ℝ)) (fun x => ‖Sx x‖)
      simpa [ZMod.card] using h
    have hSx_sq_le : ∑ x : ZMod p, ‖Sx x‖ ^ 2 ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P47363.Fhat f (v - u)‖ := by
      have hid2 : ((∑ x : ZMod p, ‖Sx x‖ ^ 2 : ℝ) : ℂ) =
          ∑ u ∈ Γ, ∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
            (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
              (starRingEnd ℂ) (E142P47363.Fhat f (v - u))) := by
        rw [Complex.ofReal_sum]
        simp_rw [E142P47363.sq_norm_eq, Sx, map_sum, Finset.sum_mul_sum, map_mul,
          Complex.conj_ofReal]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hpull : ∑ x : ZMod p, w u * ((f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2)) *
            ((starRingEnd ℂ) (w v) * ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2)))) =
            w u * (starRingEnd ℂ (w v)) * ∑ x : ZMod p,
              (f (x + u.1) : ℂ) * ZMod.stdAddChar (x * u.2) *
                ((f (x + v.1) : ℂ) * (starRingEnd ℂ) (ZMod.stdAddChar (x * v.2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, E142P47363.cross_sum_eq]
      have hnn2 : 0 ≤ ∑ x : ZMod p, ‖Sx x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      calc ∑ x : ZMod p, ‖Sx x‖ ^ 2
          = ‖((∑ x : ZMod p, ‖Sx x‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_of_nonneg hnn2).symm
        _ = ‖∑ u ∈ Γ, ∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P47363.Fhat f (v - u)))‖ := by rw [hid2]
        _ ≤ ∑ u ∈ Γ, ‖∑ v ∈ Γ, w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P47363.Fhat f (v - u)))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖w u * (starRingEnd ℂ (w v)) *
              (ZMod.stdAddChar (-(u.1 * (u.2 - v.2))) *
                (starRingEnd ℂ) (E142P47363.Fhat f (v - u)))‖ :=
            Finset.sum_le_sum fun u _ => norm_sum_le _ _
        _ ≤ ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P47363.Fhat f (v - u)‖ := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            rw [norm_mul, norm_mul, norm_mul, RingHomIsometric.norm_map,
              E142P47363.norm_stdAddChar, one_mul, RingHomIsometric.norm_map]
            have hw1 : ‖w u‖ * ‖w v‖ ≤ 1 :=
              mul_le_one₀ (E142P47363.norm_unitPhase_le _) (norm_nonneg _)
                (E142P47363.norm_unitPhase_le _)
            exact mul_le_of_le_one_left (norm_nonneg _) hw1
    let rΓ : ZMod p × ZMod p → ℝ := fun d =>
      (((Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d)).card : ℝ)
    have hfib_sum : ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P47363.Fhat f (v - u)‖ =
        ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖ := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv : (ZMod p × ZMod p) × (ZMod p × ZMod p) => uv.2 - uv.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hcongr : ∑ uv ∈ (Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d), ‖E142P47363.Fhat f (uv.2 - uv.1)‖ =
          ∑ _uv ∈ (Γ ×ˢ Γ).filter (fun uv => uv.2 - uv.1 = d), ‖E142P47363.Fhat f d‖ :=
        Finset.sum_congr rfl fun uv huv => by rw [(Finset.mem_filter.mp huv).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hstep1 : (η ^ 2 / 4) * (p : ℝ) ^ 3 ≤ ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖ := by
      have hsq1 : ((η / 2) * (p : ℝ) ^ 2) ^ 2 ≤ (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖ := by
        have h0 : 0 ≤ (η / 2) * (p : ℝ) ^ 2 := by positivity
        calc ((η / 2) * (p : ℝ) ^ 2) ^ 2
            ≤ (∑ x : ZMod p, ‖Sx x‖) ^ 2 :=
              pow_le_pow_left₀ h0 (hL1_Γ.trans hL1_le_Sx) 2
          _ ≤ (p : ℝ) * ∑ x : ZMod p, ‖Sx x‖ ^ 2 := hcs1
          _ ≤ (p : ℝ) * ∑ u ∈ Γ, ∑ v ∈ Γ, ‖E142P47363.Fhat f (v - u)‖ :=
              mul_le_mul_of_nonneg_left hSx_sq_le hp.le
          _ = (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖ := by rw [hfib_sum]
      have hmul : (p : ℝ) * ((η ^ 2 / 4) * (p : ℝ) ^ 3) ≤
          (p : ℝ) * ∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖ := by
        calc (p : ℝ) * ((η ^ 2 / 4) * (p : ℝ) ^ 3) = ((η / 2) * (p : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ _ := hsq1
      exact le_of_mul_le_mul_left hmul hp
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      rΓ (fun d => ‖E142P47363.Fhat f d‖)
    have hE_eq : ∑ d : ZMod p × ZMod p, rΓ d ^ 2 =
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
      E142P47363.energy_eq_sum_r_sq Γ
    have hstep2 : ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) *
          (p : ℝ) ^ 3 := by
      have h0 : 0 ≤ (η ^ 2 / 4) * (p : ℝ) ^ 3 := by positivity
      have hE_nn : 0 ≤ ∑ d : ZMod p × ZMod p, rΓ d ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      calc ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2
          ≤ (∑ d : ZMod p × ZMod p, rΓ d * ‖E142P47363.Fhat f d‖) ^ 2 :=
            pow_le_pow_left₀ h0 hstep1 2
        _ ≤ (∑ d : ZMod p × ZMod p, rΓ d ^ 2) * (∑ d : ZMod p × ZMod p, ‖E142P47363.Fhat f d‖ ^ 2) := hcs2
        _ ≤ (∑ d : ZMod p × ZMod p, rΓ d ^ 2) * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hL2_univ hE_nn
        _ = _ := by rw [hE_eq]
    have hp3 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
    have hfin : ((η ^ 4 / 16) * (p : ℝ) ^ 3) * (p : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) *
          (p : ℝ) ^ 3 := by
      calc ((η ^ 4 / 16) * (p : ℝ) ^ 3) * (p : ℝ) ^ 3
          = ((η ^ 2 / 4) * (p : ℝ) ^ 3) ^ 2 := by ring
        _ ≤ _ := hstep2
    exact le_of_mul_le_mul_right hfin hp3
