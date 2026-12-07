import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2
import Mathlib

-- Step Erdos138.erdos_138.variants.upper.R2.H1
-- Credit: @tharunekam (OpenAI), with mathematical and formal sources credited below.

/-!
# Local two-colour progression counting

We establish the counting hypothesis in @Katsurado's second reduction of the upper
variant of Erdős problem 138. Its odd-length cancellation has its origin in that
reduction, following Gowers. The finite-field generalized von Neumann argument
uses @nnkostov's proof in the first reduction. The single-product telescope adapts
@tkaiman's first reduction. The finite Fourier identities use
the character-orthogonality argument of @Williamnowak.

The proof uses the product of two translated interval difference weights on the
start and common difference. Their Fourier coefficients have total absolute
mass one. The rectangle contains only positive steps and keeps each term in
the original interval. Telescoping the colour products, using the odd-length
cancellation when appropriate, leaves one balanced factor in each correlation.
-/
/-
Character-modulated averages of arithmetic progressions over a prime field.
The real generalized von Neumann bound and its auxiliary lemmas below are from
@nnkostov's upstream PR #30065. The two-coordinate character absorption
argument is for the local two-colour counting step in @Katsurado's PR #110061.
-/

namespace OMA.Erdos138GvN

open Finset

private lemma equiv_addRight_apply {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addRight a x = x + a := rfl

private lemma equiv_addLeft_apply {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addLeft a x = a + x := rfl

private lemma equiv_mulLeft0_apply {F : Type*} [GroupWithZero F] (a : F) (ha : a ≠ 0) (x : F) :
    Equiv.mulLeft₀ a ha x = a * x := rfl

private lemma avg_sq_le {ι : Type*} [Fintype ι] (hcard : 0 < (Fintype.card ι : ℝ))
    (a : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (a i) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set μ : ℝ := N⁻¹ * ∑ i : ι, a i
  have hN : N ≠ 0 := hcard.ne'
  have hsum_a : ∑ i : ι, a i = N * μ := by
    dsimp only [μ]
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hvar : 0 ≤ ∑ i : ι, (a i - μ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i : ι, (a i - μ) ^ 2 = (∑ i : ι, (a i) ^ 2) - N * μ ^ 2 := by
    have h1 : ∀ i : ι, (a i - μ) ^ 2 = (a i) ^ 2 - 2 * μ * a i + μ ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_a]
    dsimp only [N]
    ring
  have hle : N * μ ^ 2 ≤ ∑ i : ι, (a i) ^ 2 := by linarith
  calc
    μ ^ 2 = N⁻¹ * (N * μ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    _ ≤ N⁻¹ * ∑ i : ι, (a i) ^ 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)

private lemma avg_pow_two_le {ι : Type*} [Fintype ι] (hcard : 0 < (Fintype.card ι : ℝ)) :
    ∀ (n : ℕ) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i) ^ (2 ^ n) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (a i) ^ (2 ^ n)
  | 0, _, _ => by simp
  | n + 1, a, ha => by
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i :=
      mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun i _ => ha i)
    have ih := avg_pow_two_le hcard n a ha
    have hstep := pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
    have hfin := hstep.trans (avg_sq_le hcard (fun i => (a i) ^ (2 ^ n)))
    simpa only [pow_succ, pow_mul] using hfin

private def piSuccEquiv {m : ℕ} (α : Type*) :
    (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨f, x⟩
    apply Prod.ext
    · ext i; simp
    · simp

private lemma gowers_succ_eq {P : ℕ} [NeZero P] {m : ℕ} (u : ZMod P → ℝ) :
    ∑ h' : Fin (m + 1) → ZMod P, ∑ x : ZMod P,
        ∏ ω' : Fin (m + 1) → Bool,
          u (x + ∑ i : Fin (m + 1), if ω' i then h' i else 0) =
      ∑ h_last : ZMod P, ∑ x : ZMod P, ∑ h : Fin m → ZMod P,
        ∏ ω : Fin m → Bool,
          (u (x + ∑ i : Fin m, if ω i then h i else 0) *
            u ((x + ∑ i : Fin m, if ω i then h i else 0) + h_last)) := by
  rw [Fintype.sum_equiv (piSuccEquiv (ZMod P)) _
      (fun p => ∑ x : ZMod P, ∏ ω' : Fin (m + 1) → Bool,
        u (x + ∑ i : Fin (m + 1), if ω' i then Fin.snoc p.1 p.2 i else 0)) (fun h' => by
    have hs : Fin.snoc (piSuccEquiv (ZMod P) h').1 (piSuccEquiv (ZMod P) h').2 = h' :=
      (piSuccEquiv (ZMod P)).left_inv h'
    simp_rw [hs])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h_last _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.prod_equiv (piSuccEquiv Bool) _
      (fun p : (Fin m → Bool) × Bool => u (x + ∑ i : Fin (m + 1),
        if Fin.snoc (α := fun _ => Bool) p.1 p.2 i then
          Fin.snoc (α := fun _ => ZMod P) h h_last i
        else 0)) (fun ω' =>
    congrArg (fun φ : Fin (m + 1) → Bool =>
      u (x + ∑ i : Fin (m + 1),
        if φ i then Fin.snoc (α := fun _ => ZMod P) h h_last i else 0))
      ((piSuccEquiv Bool).left_inv ω').symm)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fintype.prod_bool,
    if_true, Bool.false_eq_true, if_false, add_zero]
  rw [mul_comm, ← add_assoc]

private theorem gvN_general {P : ℕ} [NeZero P] [Fact P.Prime] :
    ∀ (n : ℕ) (u : ZMod P → ℝ)
      (g : Fin (n + 1) → ZMod P → ℝ), (∀ i z, |g i z| ≤ 1) →
      ∀ (c : Fin (n + 1) → ZMod P), (∀ i, c i ≠ 0) →
        |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
            u y * ∏ i : Fin (n + 1), g i (y + c i * r)| ^ (2 ^ (n + 1)) ≤
          ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
            ∏ ω : Fin (n + 1) → Bool,
              u (x + ∑ i : Fin (n + 1), if ω i then h i else 0)
  | 0, u, g, hg, c, hc => by
    have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have hP_nonneg : 0 ≤ (P : ℝ) := hP_pos.le
    have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
    have hinner : ∀ y : ZMod P,
        ∑ r : ZMod P, u y * ∏ i : Fin 1, g i (y + c i * r) = u y * ∑ z : ZMod P, g 0 z := by
      intro y
      simp_rw [Fin.prod_univ_one, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv ((Equiv.mulLeft₀ (c 0) (hc 0)).trans (Equiv.addLeft y))
        (fun r => g 0 (y + c 0 * r)) (g 0) fun _ => rfl
    have hfact : ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r) =
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) * ((P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z) := by
      simp_rw [hinner, ← Finset.sum_mul]
      ring
    have hg_avg : |(P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hP_nonneg)]
      calc
        (P : ℝ)⁻¹ * |∑ z : ZMod P, g 0 z|
          ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |g 0 z| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hP_nonneg)
        _ ≤ (P : ℝ)⁻¹ * ∑ _z : ZMod P, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hg 0 z)
              (inv_nonneg.mpr hP_nonneg)
        _ = (P : ℝ)⁻¹ * (P : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul, mul_one]
        _ = 1 := inv_mul_cancel₀ hP_ne
    have hle : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ≤
        |(P : ℝ)⁻¹ * ∑ y : ZMod P, u y| := by
      rw [hfact, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hg_avg
    have hsq : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ^ (2 ^ 1) ≤
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) ^ 2 := by
      simpa only [pow_one, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    refine hsq.trans_eq ?_
    have hrhs : ∑ x : ZMod P, ∑ h : Fin 1 → ZMod P,
          ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h i else 0) =
        ∑ x : ZMod P, ∑ y : ZMod P, u x * u y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod P)) _
          (fun h0 => ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h0 else 0)) (fun h => by
        simp only [Fin.sum_univ_one]; rfl)]
      refine Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => u x * u y) fun h0 => ?_
      rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b => u (x + ∑ _i : Fin 1, if b then h0 else 0)) (fun ω => by
        simp only [Fin.sum_univ_one]; rfl)]
      rw [equiv_addLeft_apply]
      simp only [Fin.sum_univ_one, Fintype.prod_bool, if_true, Bool.false_eq_true, if_false,
        add_zero]
      rw [mul_comm]
    rw [hrhs, ← Finset.sum_mul_sum]
    ring
  | n + 1, u, g, hg, c, hc => by
    have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have hP_nonneg : 0 ≤ (P : ℝ) := hP_pos.le
    have hcard : 0 < (Fintype.card (ZMod P) : ℝ) := by rwa [ZMod.card P]
    let cL : ZMod P := c (Fin.last (n + 1))
    have hcL : cL ≠ 0 := hc (Fin.last (n + 1))
    let gL : ZMod P → ℝ := g (Fin.last (n + 1))
    let G (z r : ZMod P) : ℝ :=
      u (z - cL * r) * ∏ i : Fin (n + 1), g i.castSucc (z + (c i.castSucc - cL) * r)
    let A (z : ZMod P) : ℝ := (P : ℝ)⁻¹ * ∑ r : ZMod P, G z r
    let S : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        u y * ∏ i : Fin (n + 2), g i (y + c i * r)
    have hre : ∀ r : ZMod P,
        ∑ y : ZMod P, u y * ∏ i : Fin (n + 2), g i (y + c i * r) =
          ∑ z : ZMod P, gL z * G z r := by
      intro r
      refine Fintype.sum_equiv (Equiv.addRight (cL * r)) _ _ fun y => ?_
      rw [equiv_addRight_apply, Fin.prod_univ_castSucc]
      have hsub : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
      have hprod : ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) =
          ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      have hlast : g (Fin.last (n + 1)) (y + c (Fin.last (n + 1)) * r) = gL (y + cL * r) := rfl
      dsimp only [G]
      rw [hsub, ← hprod, hlast]
      ring
    have hS_eq : S = (P : ℝ)⁻¹ * ∑ z : ZMod P, gL z * A z := by
      dsimp only [S, A]
      rw [Finset.sum_comm]
      simp_rw [hre]
      rw [Finset.sum_comm]
      have hpull : ∀ z : ZMod P, gL z * ((P : ℝ)⁻¹ * ∑ r : ZMod P, G z r) =
          (P : ℝ)⁻¹ * (gL z * ∑ r : ZMod P, G z r) := fun z => by ring
      simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      ring
    have hS_abs : |S| ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |A z| := by
      rw [hS_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hP_nonneg)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP_nonneg)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg (Fin.last (n + 1)) z)
    have havg : ((P : ℝ)⁻¹ * ∑ z : ZMod P, |A z|) ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 := by
      have h0 := avg_sq_le hcard (fun z => |A z|)
      simpa only [ZMod.card P, sq_abs] using h0
    have hS_sq : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg S) hS_abs 2).trans havg
    let ut (t y : ZMod P) : ℝ := u y * u (y + (-cL * t))
    let gt (t : ZMod P) (i : Fin (n + 1)) (w : ZMod P) : ℝ :=
      g i.castSucc w * g i.castSucc (w + (c i.castSucc - cL) * t)
    let Xt (t : ZMod P) : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r)
    have hAz_sq : ∀ z : ZMod P,
        (A z) ^ 2 = ((P : ℝ) ^ 2)⁻¹ * ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
      intro z
      dsimp only [A]
      rw [mul_pow, ← inv_pow]
      congr 1
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft r)
        (fun t => G z r * G z (r + t)) (fun r' => G z r * G z r') fun _ => rfl).symm
    have hsum_eq : (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 = (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := by
      congr 1
      have hpull : ∑ z : ZMod P, (A z) ^ 2 =
          ((P : ℝ) ^ 2)⁻¹ * ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
        simp only [hAz_sq]
        rw [← Finset.mul_sum]
      have hmid : ∀ t : ZMod P,
          ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) =
            ∑ y : ZMod P, ∑ r : ZMod P,
              ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r) := by
        intro t
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (f := fun y r => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine (Fintype.sum_equiv (Equiv.addRight (cL * r))
          (fun y => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))
          (fun z => G z r * G z (r + t)) fun y => ?_).symm
        rw [equiv_addRight_apply]
        dsimp only [G, ut, gt]
        rw [Finset.prod_mul_distrib]
        have hu1 : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
        have hu2 : (y + cL * r) - cL * (r + t) = y + (-cL * t) := by ring
        have hp1 : ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) =
            ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ring
        have hp2 :
            ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * (r + t)) =
              ∏ i : Fin (n + 1),
                g i.castSucc ((y + c i.castSucc * r) + (c i.castSucc - cL) * t) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ring
        rw [hu1, hu2, hp1, hp2]
        ring
      have hcomm :
          ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) =
            ∑ t : ZMod P, ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) := by
        simp_rw [Finset.sum_comm (s := Finset.univ) (f := fun r t => G _ r * G _ (r + t))]
        exact Finset.sum_comm
      rw [hpull, hcomm]
      simp_rw [hmid]
      dsimp only [Xt]
      rw [Finset.mul_sum]
    have hS_sq' : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := hS_sq.trans_eq hsum_eq
    have hS_abs_sum : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| := by
      refine hS_sq'.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP_nonneg))
      exact Finset.sum_le_sum fun t _ => le_abs_self (Xt t)
    have hpow_lift : |S| ^ (2 ^ (n + 2)) ≤ ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) := by
      rw [pow_succ', pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg |S|) hS_abs_sum (2 ^ (n + 1))
    have hjensen :
        ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) := by
      have h0 := avg_pow_two_le hcard (n + 1) (fun t => |Xt t|) (fun t => abs_nonneg _)
      simpa only [ZMod.card P] using h0
    have hih :
        (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P,
            ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
              ∏ ω : Fin (n + 1) → Bool,
                ut t (x + ∑ i : Fin (n + 1), if ω i then h i else 0) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (inv_nonneg.mpr hP_nonneg)
      have hgt : ∀ i z, |gt t i z| ≤ 1 := fun i z => by
        dsimp only [gt]
        rw [abs_mul]
        exact mul_le_one₀ (hg i.castSucc z) (abs_nonneg _) (hg i.castSucc _)
      have hc' : ∀ i : Fin (n + 1), c i.castSucc ≠ 0 := fun i => hc i.castSucc
      exact gvN_general n (ut t) (gt t) hgt (fun i => c i.castSucc) hc'
    refine (hpow_lift.trans hjensen).trans (hih.trans_eq ?_)
    rw [← Finset.mul_sum, ← mul_assoc, show (P : ℝ)⁻¹ * ((P : ℝ) ^ (n + 2))⁻¹ =
        ((P : ℝ) ^ (n + 3))⁻¹ by rw [pow_succ, mul_inv]; ring]
    congr 1
    dsimp only [ut]
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (-cL) (neg_ne_zero.mpr hcL)) _
        (fun h_last => ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
          ∏ ω : Fin (n + 1) → Bool,
            u (x + ∑ i : Fin (n + 1), if ω i then h i else 0) *
              u ((x + ∑ i : Fin (n + 1), if ω i then h i else 0) + h_last))
        (fun _ => by simp only [equiv_mulLeft0_apply])]
    rw [← gowers_succ_eq u, Finset.sum_comm]

end OMA.Erdos138GvN

namespace E138.Modulated

open Finset

variable {p : ℕ} [NeZero p]

noncomputable def meanR (f : ZMod p → ZMod p → ℝ) : ℝ :=
  ((p : ℝ) ^ 2)⁻¹ * ∑ y, ∑ r, f y r

noncomputable def meanC (f : ZMod p → ZMod p → ℂ) : ℂ :=
  ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ y, ∑ r, f y r

noncomputable def profile {n : ℕ} (c : Fin n → ZMod p) (u : ZMod p → ℝ)
    (g : Fin n → ZMod p → ℝ) (y r : ZMod p) : ℝ :=
  u y * ∏ i : Fin n, g i (y + c i * r)

noncomputable def cube (s : ℕ) (u : ZMod p → ℝ) : ℝ :=
  ((p : ℝ) ^ (s + 1))⁻¹ * ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
    ∏ ω : Fin s → Bool, u (x + ∑ i : Fin s, if ω i then h i else 0)

/-- The centered coordinate can carry an arbitrary real function. -/
theorem test_bound [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ZMod p) (hc : ∀ i, c i ≠ 0) (u : ZMod p → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : cube s u < ε ^ (2 ^ s))
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1) :
    |meanR (profile c u g)| ≤ ε := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hraw := @OMA.Erdos138GvN.gvN_general p _ _ n u g hg c hc
  have hr : |meanR (profile c u g)| ^ (2 ^ (n + 1)) ≤ cube (n + 1) u := by
    simpa [meanR, profile, cube, Nat.add_assoc] using hraw
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε h.le (2 ^ (n + 1)))) (hr.trans_lt hu)

private lemma meanC_re (f : ZMod p → ZMod p → ℂ) :
    (meanC f).re = meanR (fun y r => (f y r).re) := by
  simp only [meanC, meanR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]

private lemma meanC_im (f : ZMod p → ZMod p → ℂ) :
    (meanC f).im = meanR (fun y r => (f y r).im) := by
  simp only [meanC, meanR, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum]

private lemma meanR_add (f g : ZMod p → ZMod p → ℝ) :
    meanR (fun y r => f y r + g y r) = meanR f + meanR g := by
  simp [meanR, Finset.sum_add_distrib, mul_add]

private lemma meanR_sub (f g : ZMod p → ZMod p → ℝ) :
    meanR (fun y r => f y r - g y r) = meanR f - meanR g := by
  simp [meanR, Finset.sum_sub_distrib, mul_sub]

private lemma with_two_tests {s : ℕ} (c : Fin s → ZMod p) (u : ZMod p → ℝ)
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1)
    (i j : Fin s) (v w : ZMod p → ℝ) (hv : ∀ z, |v z| ≤ 1) (hw : ∀ z, |w z| ≤ 1)
    {ε : ℝ} (test : ∀ h : Fin s → ZMod p → ℝ, (∀ t z, |h t z| ≤ 1) →
      |meanR (profile c u h)| ≤ ε) :
    |meanR (fun y r => profile c u g y r * v (y + c i * r) * w (y + c j * r))| ≤ ε := by
  classical
  let h (t : Fin s) (z : ZMod p) : ℝ :=
    g t z * (if t = i then v z else 1) * (if t = j then w z else 1)
  have hh : ∀ t z, |h t z| ≤ 1 := by
    intro t z
    have hv' : |if t = i then v z else (1 : ℝ)| ≤ 1 := by split_ifs <;> simp_all
    have hw' : |if t = j then w z else (1 : ℝ)| ≤ 1 := by split_ifs <;> simp_all
    simp only [h, abs_mul]
    calc
      _ ≤ (1 * 1 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul (hg t z) hv' (abs_nonneg _) zero_le_one)
          hw' (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have heq : profile c u h = fun y r =>
      profile c u g y r * v (y + c i * r) * w (y + c j * r) := by
    funext y r
    simp only [profile, h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [← heq]
  exact test h hh

/-- A character in the start and step factors through two nonparallel coordinates. -/
theorem split_phase [Fact p.Prime] (a b c d : ZMod p) (hcd : c ≠ d) :
    ∃ α β : ZMod p, ∀ y r : ZMod p,
      ZMod.stdAddChar (a*y+b*r) =
        ZMod.stdAddChar (α*(y+c*r)) * ZMod.stdAddChar (β*(y+d*r)) := by
  let α := (b - a*d)/(c-d)
  let β := a-α
  have he : α * (c - d) = b - a*d := div_mul_cancel₀ _ (sub_ne_zero.mpr hcd)
  have he' : α*c+β*d = b := by
    dsimp [β]
    linear_combination he
  refine ⟨α, β, fun y r => ?_⟩
  rw [← AddChar.map_add_eq_mul]
  congr 1
  calc
    a*y+b*r = a*y+(α*c+β*d)*r := by rw [he']
    _ = α*(y+c*r)+β*(y+d*r) := by dsimp [β]; ring

/-- A single Fourier mode on the start and step costs at most four real tests.
The distinguished coordinate carrying the balanced function remains untouched. -/
theorem modulated_bound [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ZMod p) (hc : ∀ i, c i ≠ 0) (u : ZMod p → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : cube s u < ε ^ (2 ^ s))
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1)
    (i j : Fin s) (hij : c i ≠ c j) (a b : ZMod p) :
    ‖meanC (fun y r => ZMod.stdAddChar (a*y+b*r) * (profile c u g y r : ℂ))‖ ≤ 4*ε := by
  classical
  obtain ⟨α, β, hab⟩ := split_phase a b (c i) (c j) hij
  let χ (f z : ZMod p) := ZMod.stdAddChar (f*z)
  let R (f z : ZMod p) := (χ f z).re
  let I (f z : ZMod p) := (χ f z).im
  have hn (f z : ZMod p) : ‖χ f z‖ = 1 := by
    dsimp [χ]
    exact (ZMod.stdAddChar (N := p)).norm_apply _
  have hR (f z : ZMod p) : |R f z| ≤ 1 := (Complex.abs_re_le_norm _).trans (hn f z).le
  have hI (f z : ZMod p) : |I f z| ≤ 1 := (Complex.abs_im_le_norm _).trans (hn f z).le
  let K (v w : ZMod p → ℝ) (y r : ZMod p) :=
    profile c u g y r * v (y+c i*r) * w (y+c j*r)
  have hK (v w : ZMod p → ℝ) (hv : ∀ z, |v z| ≤ 1) (hw : ∀ z, |w z| ≤ 1) :
      |meanR (K v w)| ≤ ε :=
    with_two_tests c u g hg i j v w hv hw (test_bound hs c hc u hε hu)
  let Z (y r : ZMod p) : ℂ := ZMod.stdAddChar (a*y+b*r) * (profile c u g y r : ℂ)
  have er : (fun y r => (Z y r).re) =
      fun y r => K (R α) (R β) y r - K (I α) (I β) y r := by
    funext y r
    simp only [Z, hab, K, R, I, χ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have ei : (fun y r => (Z y r).im) =
      fun y r => K (R α) (I β) y r + K (I α) (R β) y r := by
    funext y r
    simp only [Z, hab, K, R, I, χ, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    ring
  have br : |(meanC Z).re| ≤ 2*ε := by
    rw [meanC_re, er, meanR_sub]
    calc
      _ ≤ |meanR (K (R α) (R β))| + |meanR (K (I α) (I β))| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (meanR (K (R α) (R β))) (-meanR (K (I α) (I β)))
      _ ≤ 2*ε := by linarith [hK (R α) (R β) (hR α) (hR β), hK (I α) (I β) (hI α) (hI β)]
  have bi : |(meanC Z).im| ≤ 2*ε := by
    rw [meanC_im, ei, meanR_add]
    calc
      _ ≤ |meanR (K (R α) (I β))| + |meanR (K (I α) (R β))| := abs_add_le _ _
      _ ≤ 2*ε := by linarith [hK (R α) (I β) (hR α) (hI β), hK (I α) (R β) (hI α) (hR β)]
  exact (Complex.norm_le_abs_re_add_abs_im (meanC Z)).trans (by linarith)

/-- Start-variable form for an arbitrary surviving set of other progression
coordinates. The telescope may erase one or two elements of the original set. -/
theorem support_bound [Fact p.Prime] {k : ℕ} (hkp : k ≤ p) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) (hs : 2 ≤ S.card)
    (u : ZMod p → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hu : cube S.card u < ε ^ (2 ^ S.card))
    (g : Fin k → ZMod p → ℝ) (hg : ∀ j ∈ S, ∀ z, |g j z| ≤ 1) (a b : ZMod p) :
    ‖meanC (fun x r => ZMod.stdAddChar (a*x+b*r) *
        ((u (x+(i.val : ZMod p)*r) * ∏ j ∈ S, g j (x+(j.val : ZMod p)*r) : ℝ) : ℂ))‖ ≤
      4*ε := by
  classical
  let l (j : Fin k) : ZMod p := j.val
  have hinj : Function.Injective l := by
    intro j t heq
    apply Fin.ext
    have h := congrArg ZMod.val heq
    simpa only [l, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hkp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le t.isLt hkp)] using h
  let e : Fin S.card ≃ S := S.equivFin.symm
  let c (t : Fin S.card) : ZMod p := l (e t).val - l i
  let G (t : Fin S.card) := g (e t).val
  have hc (t : Fin S.card) : c t ≠ 0 := by
    intro hz
    have h : (e t).val = i := hinj (sub_eq_zero.mp hz)
    exact hi (h ▸ (e t).property)
  let t₀ : Fin S.card := ⟨0, by omega⟩
  let t₁ : Fin S.card := ⟨1, by omega⟩
  have hneq : c t₀ ≠ c t₁ := by
    intro heq
    have h : l (e t₀).val = l (e t₁).val := by
      simpa only [c, sub_add_cancel] using congrArg (fun z => z + l i) heq
    have h' : t₀ = t₁ := e.injective (Subtype.ext (hinj h))
    have := congrArg Fin.val h'
    change 0 = 1 at this
    omega
  have enumerate (f : Fin k → ℝ) : (∏ t : Fin S.card, f (e t).val) = ∏ j ∈ S, f j := by
    calc
      _ = ∏ j : S, f j.val := Fintype.prod_equiv e _ _ fun t => rfl
      _ = _ := by rw [← Finset.attach_eq_univ, Finset.prod_attach]
  let T (x r : ZMod p) : ℂ :=
    ZMod.stdAddChar (a*x+b*r) *
      ((u (x+l i*r) * ∏ j ∈ S, g j (x+l j*r) : ℝ) : ℂ)
  let D (y r : ZMod p) : ℂ :=
    ZMod.stdAddChar (a*y+(b-a*l i)*r) * (profile c u G y r : ℂ)
  have shift (x r : ZMod p) : T x r = D (x+l i*r) r := by
    have hv : a*(x+l i*r)+(b-a*l i)*r = a*x+b*r := by ring
    have hp (t : Fin S.card) : x+l i*r+c t*r = x+l (e t).val*r := by
      dsimp [c]
      ring
    simp only [T, D, hv, profile, hp, G]
    rw [enumerate (fun j => g j (x+l j*r))]
  have hmean : meanC T = meanC D := by
    unfold meanC
    congr 1
    rw [Finset.sum_comm (f := T), Finset.sum_comm (f := D)]
    apply Finset.sum_congr rfl
    intro r _
    exact Fintype.sum_equiv (Equiv.addRight (l i*r)) _ _ fun x => shift x r
  change ‖meanC T‖ ≤ _
  rw [hmean]
  exact modulated_bound (by omega) c hc u hε hu G
    (fun t => hg (e t).val (e t).property) t₀ t₁ hneq a (b-a*l i)

end E138.Modulated

/-
Translated difference weights in a finite cyclic group. Character orthogonality and the
squared-modulus expansion follow the argument of @Williamnowak for the R1 Fourier
inverse inequality. The translation and the two finite-set identities below are used to
localize the two variables of the progression count proposed by @Katsurado.
-/

namespace OMA.E138Counting

open Finset ComplexConjugate

variable {P : ℕ} [NeZero P]

private lemma char_orth (b : ZMod P) :
    ∑ ξ : ZMod P, ZMod.stdAddChar (N := P) (ξ * b) =
      if b = 0 then (P : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)]
  split_ifs <;> simp [ZMod.card]

/-- Number of ordered differences that land on a specified translate. -/
noncomputable def differenceCount (S : Finset (ZMod P)) (c x : ZMod P) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, if x = c + b - a then 1 else 0

/-- The nonnegative Fourier weights of an unnormalized finite-set difference measure. -/
noncomputable def spectralEnergy (S : Finset (ZMod P)) (ξ : ZMod P) : ℝ :=
  ‖∑ a ∈ S, ZMod.stdAddChar (N := P) (a * ξ)‖ ^ 2

private lemma energy_times_character (S : Finset (ZMod P)) (c x ξ : ZMod P) :
    (spectralEnergy S ξ : ℂ) * ZMod.stdAddChar (N := P) ((x - c) * ξ) =
      ∑ a ∈ S, ∑ b ∈ S, ZMod.stdAddChar (N := P) (ξ * (a - b + (x - c))) := by
  classical
  unfold spectralEnergy
  push_cast
  rw [← Complex.mul_conj']
  simp_rw [map_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Fourier inversion for a translated finite-set difference weight. -/
theorem translated_difference_synthesis (S : Finset (ZMod P)) (c x : ZMod P) :
    ∑ ξ : ZMod P, (spectralEnergy S ξ : ℂ) * ZMod.stdAddChar (N := P) ((x - c) * ξ) =
      (P : ℂ) * differenceCount S c x := by
  classical
  simp_rw [energy_times_character]
  rw [sum_comm]
  unfold differenceCount
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [char_orth]
  by_cases h : x = c + b - a
  · have hz : a - b + (x - c) = 0 := by rw [h]; ring
    rw [if_pos hz]
    simp [h]
  · have hz : a - b + (x - c) ≠ 0 := by
      intro e
      apply h
      linear_combination e
    rw [if_neg hz]
    simp [h]

omit [NeZero P] in
theorem difference_at_center (S : Finset (ZMod P)) (c : ZMod P) :
    differenceCount S c c = S.card := by
  classical
  unfold differenceCount
  have diff (a b : ZMod P) : c = c + b - a ↔ b = a := by
    constructor <;> intro h
    · linear_combination -h
    · rw [h]; ring
  simp_rw [diff]
  simp

/-- Exact total Fourier mass, including all frequencies. -/
theorem spectral_mass (S : Finset (ZMod P)) :
    ∑ ξ : ZMod P, spectralEnergy S ξ = (P : ℝ) * S.card := by
  apply Complex.ofReal_injective
  push_cast
  simpa [difference_at_center] using translated_difference_synthesis S 0 0

end OMA.E138Counting

namespace Erdos138Rectangle

open Finset

noncomputable section

abbrev Pair (n : ℕ) := Fin n × Fin n

/-- The difference of two coordinates in `[0,n)` translated by `n`. -/
def naturalPoint (n : ℕ) (u : Pair n) : ℕ := n + u.1.val - u.2.val

def point {P : ℕ} (n : ℕ) (u : Pair n) : ZMod P :=
  (n : ZMod P) + (u.1.val : ZMod P) - (u.2.val : ZMod P)

theorem cast_naturalPoint {P : ℕ} (n : ℕ) (u : Pair n) :
    (naturalPoint n u : ZMod P) = point n u := by
  have le : u.2.val ≤ n + u.1.val := by have := u.2.isLt; omega
  simp only [naturalPoint, Nat.cast_sub le, Nat.cast_add, point]

theorem point_bounds (n : ℕ) (u : Pair n) : 1 ≤ naturalPoint n u ∧ naturalPoint n u < 2 * n := by
  have := u.1.isLt
  have := u.2.isLt
  unfold naturalPoint
  omega

/-- A triangle of width `2n-1`, represented by the autocorrelation of an interval. -/
def triangle {P : ℕ} [NeZero P] (n : ℕ) (x : ZMod P) : ℝ :=
  (n : ℝ)⁻¹ * ∑ u : Pair n, if x = point n u then (1 : ℝ) else 0

theorem triangle_nonneg {P : ℕ} [NeZero P] (n : ℕ) (x : ZMod P) : 0 ≤ triangle n x := by
  unfold triangle
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem pair_of_positive {P : ℕ} [NeZero P] {n : ℕ} {x : ZMod P} (hx : 0 < triangle n x) :
    ∃ u : Pair n, x = point n u := by
  classical
  by_contra none
  have miss (u : Pair n) : x ≠ point n u := fun eq => none ⟨u, eq⟩
  simp [triangle, miss] at hx

/-- Integration against a triangle is the sum over its defining difference pairs. -/
theorem triangle_sum {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℝ) :
    ∑ x : ZMod P, triangle n x * f x = (n : ℝ)⁻¹ * ∑ u : Pair n, f (point n u) := by
  classical
  calc
    _ = (n : ℝ)⁻¹ * ∑ x : ZMod P, ∑ u : Pair n,
          (if x = point n u then (1 : ℝ) else 0) * f x := by
        simp only [triangle, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      simp [ite_mul]

theorem triangle_mass {P : ℕ} [NeZero P] (n : ℕ) : ∑ x : ZMod P, triangle n x = n := by
  have h := triangle_sum (P := P) n (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h
  by_cases hn : n = 0
  · simpa [hn] using h
  · have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [h]
    field_simp

/-- Total mass of the rectangle in cyclic coordinates. -/
theorem rectangle_mass {P : ℕ} [NeZero P] (L H : ℕ) :
    ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r = (L : ℝ) * H := by
  simp_rw [← Finset.mul_sum, triangle_mass]
  rw [← Finset.sum_mul, triangle_mass]

/-- The rectangle sum before normalization, with no character estimates or limiting process. -/
theorem rectangle_sum {P : ℕ} [NeZero P] (L H : ℕ) (f : ZMod P → ZMod P → ℝ) :
    ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r * f x r =
      (L : ℝ)⁻¹ * (H : ℝ)⁻¹ * ∑ u : Pair L, ∑ v : Pair H, f (point L u) (point H v) := by
  calc
    _ = ∑ x : ZMod P, triangle L x * ∑ r : ZMod P, triangle H r * f x r := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [triangle_sum]
      simp_rw [triangle_sum]
      rw [← Finset.mul_sum, mul_assoc]

theorem arithmetic_budget (M k : ℕ) : 2 * (M / 4) + 2 * k * (M / 4 / k) ≤ M := by
  have hk := Nat.mul_div_le (M / 4) k
  have hM := Nat.mul_div_le M 4
  rw [mul_assoc]
  omega

/-- Both cyclic coordinates have positive natural representatives and give a progression in `[1,M]`. -/
theorem rectangle_support {P : ℕ} [NeZero P] {M k L H : ℕ} {x r : ZMod P}
    (budget : 2 * L + 2 * k * H ≤ M) (hx : 0 < triangle L x) (hr : 0 < triangle H r) :
    ∃ b d : ℕ, 0 < d ∧ (b : ZMod P) = x ∧ (d : ZMod P) = r ∧
      ∀ j < k, 1 ≤ b + j * d ∧ b + j * d ≤ M := by
  obtain ⟨u, rfl⟩ := pair_of_positive hx
  obtain ⟨v, rfl⟩ := pair_of_positive hr
  obtain ⟨bx, bx'⟩ := point_bounds L u
  obtain ⟨dr, dr'⟩ := point_bounds H v
  refine ⟨naturalPoint L u, naturalPoint H v, dr, cast_naturalPoint L u, cast_naturalPoint H v, ?_⟩
  intro j hj
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ 2 * L + k * (2 * H) := Nat.add_le_add bx'.le (Nat.mul_le_mul hj.le dr'.le)
    _ = 2 * L + 2 * k * H := by ring
    _ ≤ M := budget

end
end Erdos138Rectangle

namespace Erdos138Rectangle

open Finset

/-- Lower bounds for the two integer window widths, before taking natural casts. -/
theorem width_lower {M k : ℕ} (hk : 0 < k) (hM : 20 * k ≤ M) :
    M ≤ 5 * (M / 4) ∧ M ≤ 5 * k * (M / 4 / k) := by
  have m20 : 20 ≤ M := by omega
  refine ⟨by omega, ?_⟩
  rw [Nat.div_div_eq_div_mul]
  have dk : 0 < 4 * k := by omega
  have width : 5 ≤ M / (4 * k) := (Nat.le_div_iff_mul_le dk).mpr (by omega)
  have remainder := Nat.mod_lt M dk
  have account := Nat.div_add_mod M (4 * k)
  have lo : 4 * k ≤ k * (M / (4 * k)) := by
    calc
      _ = k * 4 := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  nlinarith only [account, remainder, lo]

theorem mass_budget {M k P : ℕ} (hk : 0 < k) (hM : 20 * k ≤ M) (hP : P ≤ 4 * M) :
    P ^ 2 ≤ 400 * k * (M / 4) * (M / 4 / k) := by
  obtain ⟨lo, hi⟩ := width_lower hk hM
  have p := Nat.mul_le_mul hP hP
  have w := Nat.mul_le_mul lo hi
  nlinarith only [p, w]

/-- The normalized rectangle has mass at least `1/(400k)`. -/
theorem normalized_mass_lower {M k P : ℕ} [NeZero P] (hk : 0 < k)
    (hM : 20 * k ≤ M) (hP : P ≤ 4 * M) :
    1 / (400 * (k : ℝ)) ≤ ((P : ℝ) ^ 2)⁻¹ *
      ∑ x : ZMod P, ∑ r : ZMod P, triangle (M / 4) x * triangle (M / 4 / k) r := by
  rw [rectangle_mass, inv_mul_eq_div]
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have pp : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have ppos : 0 < (P : ℝ) := by exact_mod_cast pp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have estimate : (P : ℝ) ^ 2 ≤ 400 * (k : ℝ) * ((M / 4 : ℕ) : ℝ) * ((M / 4 / k : ℕ) : ℝ) := by
    exact_mod_cast mass_budget hk hM hP
  nlinarith only [estimate]

end Erdos138Rectangle

namespace Erdos138Rectangle

open Finset

noncomputable section

def monoScore {P : ℕ} (k : ℕ) (f : ZMod P → ℝ) (x r : ZMod P) : ℝ :=
  (∏ j : Fin k, f (x + (j.val : ZMod P) * r)) +
    ∏ j : Fin k, (1 - f (x + (j.val : ZMod P) * r))

private theorem positive_term {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra! none
  exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => none i)) h

/-- A positive weighted monochromatic count on the rectangle supplies a strictly increasing natural AP. -/
theorem exists_mono_of_rectangle {P M k L H : ℕ} [NeZero P] (hk : 0 < k)
    (budget : 2 * L + 2 * k * H ≤ M) (χ : ℕ → Fin 2) (f : ZMod P → ℝ)
    (color : ∀ n : ℕ, 1 ≤ n → n ≤ M → f (n : ZMod P) = if χ n = 0 then 1 else 0)
    (count : 0 < ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r * monoScore k f x r) :
    ∃ b d : ℕ, 0 < d ∧ ∀ j < k,
      (1 ≤ b + j * d ∧ b + j * d ≤ M) ∧ χ (b + j * d) = χ b := by
  classical
  obtain ⟨x, hx⟩ := positive_term count
  obtain ⟨r, term⟩ := positive_term hx
  have wx := triangle_nonneg L x
  have wr := triangle_nonneg H r
  obtain (⟨wpos, score⟩ | ⟨neg, _⟩) := mul_pos_iff.mp term
  · obtain (⟨xl, rh⟩ | ⟨neg, _⟩) := mul_pos_iff.mp wpos
    · obtain ⟨b, d, hd, bx, dr, fit⟩ := rectangle_support budget xl rh
      have values (j : Fin k) : f (x + (j.val : ZMod P) * r) =
          if χ (b + j.val * d) = 0 then 1 else 0 := by
        rw [← bx, ← dr]
        simpa only [Nat.cast_add, Nat.cast_mul] using color _ (fit j.val j.isLt).1 (fit j.val j.isLt).2
      have uniform : ∃ c : Fin 2, ∀ j : Fin k, χ (b + j.val * d) = c := by
        unfold monoScore at score
        by_cases first : 0 < ∏ j : Fin k, f (x + (j.val : ZMod P) * r)
        · refine ⟨0, fun j => ?_⟩
          by_contra neq
          have vanish : (∏ i : Fin k, f (x + (i.val : ZMod P) * r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by rw [values, if_neg neq])
          linarith
        · have second : 0 < ∏ j : Fin k, (1 - f (x + (j.val : ZMod P) * r)) := by linarith
          refine ⟨1, fun j => ?_⟩
          have nonzero : χ (b + j.val * d) ≠ 0 := by
            intro eq
            have vanish : (∏ i : Fin k, (1 - f (x + (i.val : ZMod P) * r))) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by rw [values, if_pos eq]; norm_num)
            linarith
          have two (e : Fin 2) : e = 0 ∨ e = 1 := by fin_cases e <;> simp
          exact (two _).resolve_left nonzero
      obtain ⟨c, same⟩ := uniform
      have base : χ b = c := by simpa using same ⟨0, hk⟩
      exact ⟨b, d, hd, fun j hj => ⟨fit j hj, (same ⟨j, hj⟩).trans base.symm⟩⟩
    · exact False.elim ((not_lt_of_ge wx) neg)
  · exact False.elim ((not_lt_of_ge (mul_nonneg wx wr)) neg)

end
end Erdos138Rectangle

namespace OMA.E138Counting

open Finset

private def vertexEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun J i := decide (i ∈ J)
  left_inv ω := by
    funext i
    cases hi : ω i <;> simp [hi]
  right_inv J := by
    ext i
    simp

/-- Boolean vertices and subsets give the same unnormalized real Gowers cube. -/
theorem cube_vertex_transport {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
      ∏ ω : Fin s → Bool, F (x + ∑ i, if ω i then h i else 0)) =
    ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ i ∈ J, h i) := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro h _
  apply Fintype.prod_equiv (vertexEquiv s)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

end OMA.E138Counting

namespace OMA.E138Counting

/-- The error tolerance in the registered local counting theorem. -/
noncomputable def tolerance (k : ℕ) : ℝ :=
  1 / (4096 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ k)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

theorem density_baseline {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (k : ℕ) :
    1 / (2 : ℝ) ^ k ≤ δ ^ k + (1 - δ) ^ k := by
  rw [← one_div_pow]
  have hd : 0 ≤ 1 - δ := by linarith
  by_cases h : 1 / 2 ≤ δ
  · exact (pow_le_pow_left₀ (by norm_num) h k).trans
      (le_add_of_nonneg_right (pow_nonneg hd k))
  · have h' : (1/2 : ℝ) ≤ 1 - δ := by linarith
    exact (pow_le_pow_left₀ (by norm_num) h' k).trans
      (le_add_of_nonneg_left (pow_nonneg hδ k))

theorem combined_error_lt (k : ℕ) (hk : 0 < k) :
    (k : ℝ) ^ 2 * (4 * tolerance k) <
      (1 / (400 * (k : ℝ))) * (1 / (2 : ℝ) ^ k) := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  unfold tolerance
  push_cast
  field_simp
  nlinarith [sq_nonneg (k : ℝ), pow_nonneg hK.le 3]

theorem count_positive {k : ℕ} (hk : 0 < k) {δ mass count : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hmass : 1 / (400 * (k : ℝ)) ≤ mass)
    (herr : |count - mass * (δ ^ k + (1 - δ) ^ k)| ≤ (k : ℝ)^2 * (4 * tolerance k)) :
    0 < count := by
  have hbase := density_baseline hδ hδ' k
  have hm₀ : 0 ≤ mass := (by positivity : (0 : ℝ) ≤ 1 / (400 * (k : ℝ))).trans hmass
  have hmain := mul_le_mul hmass hbase (by positivity) hm₀
  have hstrict := (combined_error_lt k hk).trans_le hmain
  linarith [(abs_le.mp herr).1]

end OMA.E138Counting

namespace OMA.E138Counting

/-- The registered balanced function, represented on the cyclic group for the Fourier estimate. -/
noncomputable def localField (P M : ℕ) (χ : ℕ → Fin 2) (δ : ℝ) (x : ZMod (P+1)) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0

theorem extended_red_bounds (P M : ℕ) (χ : ℕ → Fin 2) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (x : ZMod (P+1)) :
    0 ≤ δ + localField P M χ δ x ∧ δ + localField P M χ δ x ≤ 1 := by
  unfold localField
  split_ifs <;> constructor <;> linarith

theorem extended_red_at_nat {P M t : ℕ} (hM : M < P+1) (ht : 1 ≤ t) (ht' : t ≤ M)
    (χ : ℕ → Fin 2) (δ : ℝ) :
    δ + localField P M χ δ (t : ZMod (P+1)) = if χ t = 0 then 1 else 0 := by
  unfold localField
  rw [ZMod.val_natCast_of_lt (ht'.trans_lt hM), if_pos ⟨ht, ht'⟩]
  ring

end OMA.E138Counting

/-
Finite products for the two-colour local counting argument in Erdős 138.
The one-product telescope follows @tkaiman's canonical R1 reduction. The odd
cancellation follows @Katsurado's counting argument in upstream PR 110061.
-/

namespace Erdos138TwoColour

open Finset

private lemma product_difference {k : ℕ} (u v : Fin k → ℝ) :
    (∏ j : Fin k, u j) - (∏ j : Fin k, v j) =
      ∑ m : Fin k, ∏ j : Fin k, if j < m then u j else if j = m then u j - v j else v j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin n, u i.castSucc) * u (Fin.last n) -
        (∏ i : Fin n, v i.castSucc) * v (Fin.last n) =
        ((∏ i : Fin n, u i.castSucc) - (∏ i : Fin n, v i.castSucc)) * v (Fin.last n) +
        (∏ i : Fin n, u i.castSucc) * (u (Fin.last n) - v (Fin.last n)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_castSucc]
      have hlast : ¬ (Fin.last n < m.castSucc) ∧ Fin.last n ≠ m.castSucc :=
        ⟨not_lt_of_ge (Fin.le_last _), (Fin.castSucc_lt_last m).ne'⟩
      simp only [hlast.1, hlast.2, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlt : j.castSucc < Fin.last n := Fin.castSucc_lt_last j
      simp [hlt]

/-- Separate the coordinate at which a product changes from its other factors. -/
theorem product_difference_pivot {k : ℕ} (u v : Fin k → ℝ) :
    (∏ j, u j) - (∏ j, v j) =
      ∑ i, (u i - v i) * ∏ j ∈ univ.erase i, if j < i then u j else v j := by
  rw [product_difference]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g (j : Fin k) := if j < i then u j else if j = i then u j - v j else v j
  change (∏ j, g j) = _
  rw [← Finset.mul_prod_erase univ g (mem_univ i)]
  have hi : g i = u i - v i := by simp [g]
  rw [hi]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [g, (mem_erase.mp hj).1]

/-- The sum of the red and blue products with baseline density `δ`. -/
def colourCount {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) : ℝ :=
  (∏ j, (δ + F j)) + (∏ j, ((1 - δ) - F j))

/-- Two sums of `k` terms, valid without any parity condition. -/
theorem ordinary_telescope {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F - (δ ^ k + (1 - δ) ^ k) =
      (∑ i, F i * ∏ j ∈ univ.erase i, if j < i then δ + F j else δ) +
      ∑ i, (-F i) * ∏ j ∈ univ.erase i, if j < i then (1 - δ) - F j else 1 - δ := by
  have hr := product_difference_pivot (fun i => δ + F i) (fun _ => δ)
  have hb := product_difference_pivot (fun i => (1 - δ) - F i) (fun _ => 1 - δ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel_left,
    sub_sub_cancel_left] at hr hb
  unfold colourCount
  linarith only [hr, hb]

/-- At the omitted coordinate the sum of the two uncentered colours is one. -/
def hole {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m j : Fin k) : ℝ :=
  if j < m then (1 - δ) - F j else if j = m then 1 else -(δ + F j)

private theorem odd_first_telescope {k : ℕ} (hk : Odd k) (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F = ∑ m, ∏ j, hole δ F m j := by
  have hneg : (∏ j, -(δ + F j)) = -(∏ j, (δ + F j)) := by
    calc
      (∏ j, -(δ + F j)) = (∏ j, ((-1 : ℝ) * (δ + F j))) := by simp
      _ = -(∏ j, (δ + F j)) := by rw [prod_mul_distrib]; simp [hk.neg_one_pow]
  calc
    colourCount δ F = (∏ j, ((1 - δ) - F j)) - (∏ j, -(δ + F j)) := by
      rw [hneg]; unfold colourCount; ring
    _ = _ := by
      rw [product_difference]
      refine sum_congr rfl fun m _ => prod_congr rfl fun j _ => ?_
      unfold hole
      split_ifs <;> ring

/-- The residual factor at a third coordinate in the second telescope. -/
def oddFactor {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m i j : Fin k) : ℝ :=
  if j < i then hole δ F m j else hole δ (fun _ => 0) m j

private theorem hole_difference {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m : Fin k) :
    (∏ j, hole δ F m j) - (∏ j, hole δ (fun _ => 0) m j) =
      ∑ i ∈ univ.erase m, (-F i) * ∏ j ∈ (univ.erase i).erase m, oddFactor δ F m i j := by
  rw [product_difference_pivot]
  let t (i : Fin k) := (hole δ F m i - hole δ (fun _ => 0) m i) *
    ∏ j ∈ univ.erase i, oddFactor δ F m i j
  change (∑ i, t i) = _
  have htm : t m = 0 := by simp [t, hole]
  rw [← Finset.sum_erase univ htm]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≠ m := (mem_erase.mp hi).1
  have hiF : hole δ F m i - hole δ (fun _ => 0) m i = -F i := by
    unfold hole
    split_ifs <;> first | contradiction | ring
  have hm : oddFactor δ F m i m = 1 := by simp [oddFactor, hole]
  change (hole δ F m i - hole δ (fun _ => 0) m i) * _ = _
  rw [hiF, Finset.prod_erase (univ.erase i) hm]

/-- For odd length, one coordinate is absent and a distinct coordinate carries `-F`.
There are `k * (k-1)` ordered pairs, with `k-2` other factors in each term. -/
theorem odd_telescope {k : ℕ} (hk : Odd k) (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F - (δ ^ k + (1 - δ) ^ k) =
      ∑ m, ∑ i ∈ univ.erase m, (-F i) *
        ∏ j ∈ (univ.erase i).erase m, oddFactor δ F m i j := by
  have hz : colourCount δ (fun _ : Fin k => 0) = δ ^ k + (1 - δ) ^ k := by
    simp [colourCount]
  rw [← hz, odd_first_telescope hk, odd_first_telescope hk, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => hole_difference δ F m

/-- Bounded red and blue densities yield bounded correlation factors. -/
theorem oddFactor_abs_le_one {k : ℕ} (δ : ℝ) (F : Fin k → ℝ)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hF : ∀ j, 0 ≤ δ + F j ∧ δ + F j ≤ 1) (m i j : Fin k) :
    |oddFactor δ F m i j| ≤ 1 := by
  unfold oddFactor hole
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hF j).1, (hF j).2, hδ.1, hδ.2]

theorem odd_term_count (k : ℕ) :
    ∑ m : Fin k, (univ.erase m).card = k * (k - 1) := by
  simp [Finset.card_erase_of_mem]

theorem odd_remaining_count {k : ℕ} {m i : Fin k} (hi : i ≠ m) :
    ((univ.erase i).erase m).card = k - 2 := by
  have hm : m ∈ univ.erase i := mem_erase.mpr ⟨hi.symm, mem_univ m⟩
  rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  omega

end Erdos138TwoColour

/- Summing the finite two-colour expansion under a real linear functional. -/

namespace Erdos138TwoColour

open Finset

variable {A : Type*} {k : ℕ}

/-- The ordinary red correlation, with the centred function at `i`. -/
def redCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ univ.erase i, if j < i then δ + F a j else δ

/-- The ordinary blue correlation before taking its negative sign. -/
def blueCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ univ.erase i, if j < i then (1 - δ) - F a j else 1 - δ

/-- Both signs of the ordinary telescope have correlation factors bounded by one. -/
theorem ordinary_factor_bounds (δ : ℝ) (F : Fin k → ℝ)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hF : ∀ j, 0 ≤ δ + F j ∧ δ + F j ≤ 1) (i j : Fin k) :
    |if j < i then δ + F j else δ| ≤ 1 ∧
      |if j < i then (1 - δ) - F j else 1 - δ| ≤ 1 := by
  split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;>
    linarith [(hF j).1, (hF j).2, hδ.1, hδ.2]

/-- The odd-length correlation, omitting `m` and centring at `i`. -/
def oddCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (m i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ (univ.erase i).erase m, oddFactor δ (F a) m i j

theorem ordinary_correlation_identity (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      (∑ i, L (redCorrelation δ F i)) - ∑ i, L (blueCorrelation δ F i) := by
  have h : (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      (∑ i, redCorrelation δ F i) - ∑ i, blueCorrelation δ F i := by
    funext a
    rw [ordinary_telescope δ (F a)]
    simp only [Pi.sub_apply, Finset.sum_apply, redCorrelation, blueCorrelation,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h, map_sub, map_sum, map_sum]

theorem odd_correlation_identity (hk : Odd k) (L : (A → ℝ) →ₗ[ℝ] ℝ)
    (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      -(∑ m, ∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)) := by
  have h : (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      -(∑ m, ∑ i ∈ univ.erase m, oddCorrelation δ F m i) := by
    funext a
    simp only [Pi.neg_apply, Finset.sum_apply, odd_telescope hk, oddCorrelation,
      neg_mul, Finset.sum_neg_distrib]
  simp only [h, map_neg, map_sum]

/-- Extract the constant baseline using the mass of the functional. -/
theorem centered_mean (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      L (fun a => colourCount δ (F a)) - (δ ^ k + (1 - δ) ^ k) * L (fun _ => 1) := by
  have h (t : ℝ) : L (fun _ => t) = t * L (fun _ => 1) := by
    have hc : (fun _ : A => t) = t • (fun _ : A => (1 : ℝ)) := by
      funext a
      simp [smul_eq_mul]
    rw [hc, map_smul, smul_eq_mul]
  change L ((fun a => colourCount δ (F a)) - (fun _ => δ ^ k + (1 - δ) ^ k)) = _
  rw [map_sub, h]

private theorem uniform_sum_bound {I : Type*} (s : Finset I) (u : I → ℝ) (C : ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ C) : |∑ i ∈ s, u i| ≤ (s.card : ℝ) * C := by
  calc
    |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hu
    _ = (s.card : ℝ) * C := by simp [nsmul_eq_mul]

/-- If every constituent correlation has magnitude at most `C`, the ordinary
red/blue error has magnitude at most `2k C`. -/
theorem ordinary_aggregate_bound (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ C : ℝ) (F : A → Fin k → ℝ)
    (hr : ∀ i, |L (redCorrelation δ F i)| ≤ C)
    (hb : ∀ i, |L (blueCorrelation δ F i)| ≤ C) :
    |L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k))| ≤ 2 * (k : ℝ) * C := by
  rw [ordinary_correlation_identity]
  have r := uniform_sum_bound univ (fun i => L (redCorrelation δ F i)) C (fun i _ => hr i)
  have b := uniform_sum_bound univ (fun i => L (blueCorrelation δ F i)) C (fun i _ => hb i)
  simp only [card_univ, Fintype.card_fin] at r b
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- In the odd-length expansion there is one correlation for each ordered
pair of distinct coordinates, all with the same outer sign. -/
theorem odd_aggregate_bound (hk : Odd k) (L : (A → ℝ) →ₗ[ℝ] ℝ)
    (δ C : ℝ) (F : A → Fin k → ℝ)
    (h : ∀ m i, i ≠ m → |L (oddCorrelation δ F m i)| ≤ C) :
    |L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k))| ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * C := by
  rw [odd_correlation_identity hk, abs_neg]
  have inner (m : Fin k) : |∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)| ≤
      ((k - 1 : ℕ) : ℝ) * C := by
    simpa [Finset.card_erase_of_mem] using
      uniform_sum_bound (univ.erase m) (fun i => L (oddCorrelation δ F m i)) C
        (fun i hi => h m i (mem_erase.mp hi).1)
  simpa [mul_assoc] using uniform_sum_bound univ
    (fun m => ∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)) (((k - 1 : ℕ) : ℝ) * C)
    (fun m _ => inner m)

/-- Real weighted expectation on a finite grid; the normalization `c` may
for example be the reciprocal of the square of the group order. -/
noncomputable def weightedGrid {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (w : I → J → ℝ) : (I × J → ℝ) →ₗ[ℝ] ℝ :=
  c • ∑ i, ∑ j, w i j • (LinearMap.proj (i, j))

theorem weightedGrid_apply {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (w : I → J → ℝ) (f : I × J → ℝ) :
    weightedGrid c w f = c * ∑ i, ∑ j, w i j * f (i, j) := by
  simp [weightedGrid, LinearMap.sum_apply, smul_eq_mul]

end Erdos138TwoColour

namespace Erdos138Rectangle

open Finset OMA.E138Counting

noncomputable section

variable {P : ℕ}

/-- The natural initial interval `[0,n)` as distinct residues when `n ≤ P`. -/
def intervalEmbedding {n : ℕ} (hn : n ≤ P) : Fin n ↪ ZMod P where
  toFun i := (i.val : ZMod P)
  inj' := by
    intro i j eq
    apply Fin.ext
    have vals := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] using vals

def intervalSet (n : ℕ) (hn : n ≤ P) : Finset (ZMod P) := Finset.univ.map (intervalEmbedding hn)

@[simp] theorem interval_card (n : ℕ) (hn : n ≤ P) : (intervalSet n hn).card = n := by
  simp [intervalSet]

theorem difference_eq_pairs (n : ℕ) (hn : n ≤ P) (x : ZMod P) :
    differenceCount (intervalSet n hn) n x =
      ∑ u : Pair n, if x = point n u then (1 : ℕ) else 0 := by
  classical
  unfold differenceCount intervalSet
  simp only [Finset.sum_map, Fintype.sum_prod_type, point]
  rw [Finset.sum_comm]
  rfl

variable [NeZero P]

theorem triangle_eq_difference (n : ℕ) (hn : n ≤ P) (x : ZMod P) :
    triangle n x = (n : ℝ)⁻¹ * differenceCount (intervalSet n hn) n x := by
  rw [difference_eq_pairs, triangle]
  push_cast
  rfl

/-- Coefficients before the translating character. The denominator contains both the group order
and the interval cardinality, since `triangle` uses normalized difference multiplicity. -/
def windowEnergy (n : ℕ) (hn : n ≤ P) (ξ : ZMod P) : ℝ :=
  spectralEnergy (intervalSet n hn) ξ / ((P : ℝ) * n)

theorem windowEnergy_nonneg (n : ℕ) (hn : n ≤ P) (ξ : ZMod P) : 0 ≤ windowEnergy n hn ξ := by
  unfold windowEnergy spectralEnergy
  positivity

theorem windowEnergy_sum (n : ℕ) (hn : n ≤ P) (npos : 0 < n) :
    ∑ ξ : ZMod P, windowEnergy n hn ξ = 1 := by
  have pp : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  simp only [windowEnergy, ← Finset.sum_div, spectral_mass, interval_card]
  exact div_self (by positivity)

theorem triangle_synthesis (n : ℕ) (hn : n ≤ P) (npos : 0 < n) (x : ZMod P) :
    ∑ ξ : ZMod P, (windowEnergy n hn ξ : ℂ) * ZMod.stdAddChar ((x - (n : ZMod P)) * ξ) = (triangle n x : ℂ) := by
  have hp : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast npos.ne'
  calc
    _ = ((P : ℂ) * n)⁻¹ * ∑ ξ : ZMod P,
          (spectralEnergy (intervalSet n hn) ξ : ℂ) * ZMod.stdAddChar ((x - (n : ZMod P)) * ξ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      unfold windowEnergy
      push_cast
      ring
    _ = _ := by
      rw [translated_difference_synthesis, triangle_eq_difference n hn]
      push_cast
      field_simp

/-- Absolute Fourier coefficients for the two-variable weight have total mass exactly one. -/
def rectangleCoefficient (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P) (ξ η : ZMod P) : ℂ :=
  (windowEnergy L hL ξ : ℂ) * (windowEnergy H hH η : ℂ) *
    ZMod.stdAddChar (-((L : ZMod P) * ξ + (H : ZMod P) * η))

theorem rectangleCoefficient_norm (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P) (ξ η : ZMod P) :
    ‖rectangleCoefficient L H hL hH ξ η‖ = windowEnergy L hL ξ * windowEnergy H hH η := by
  simp only [rectangleCoefficient, norm_mul, (ZMod.stdAddChar (N := P)).norm_apply,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (windowEnergy_nonneg L hL ξ),
    abs_of_nonneg (windowEnergy_nonneg H hH η), mul_one]

theorem rectangleCoefficient_mass (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) :
    ∑ ξ : ZMod P, ∑ η : ZMod P, ‖rectangleCoefficient L H hL hH ξ η‖ = 1 := by
  simp_rw [rectangleCoefficient_norm, ← Finset.mul_sum, windowEnergy_sum H hH hpos, mul_one]
  exact windowEnergy_sum L hL lpos

/-- Expansion in the exact modulation convention `χ(ξ*x + η*r)`. -/
theorem rectangle_synthesis (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (x r : ZMod P) :
    (triangle L x : ℂ) * (triangle H r : ℂ) =
      ∑ ξ : ZMod P, ∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * ZMod.stdAddChar (ξ * x + η * r) := by
  rw [← triangle_synthesis L hL lpos, ← triangle_synthesis H hH hpos]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro η _
  have phase : ZMod.stdAddChar ((x - (L : ZMod P)) * ξ) * ZMod.stdAddChar ((r - (H : ZMod P)) * η) =
      ZMod.stdAddChar (-((L : ZMod P) * ξ + (H : ZMod P) * η)) * ZMod.stdAddChar (ξ * x + η * r) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold rectangleCoefficient
  linear_combination (windowEnergy L hL ξ : ℂ) * (windowEnergy H hH η : ℂ) * phase

end
end Erdos138Rectangle

namespace Erdos138Rectangle

open Finset E138.Modulated

noncomputable section

variable {P : ℕ} [NeZero P]

def weightedMean (L H : ℕ) (f : ZMod P → ZMod P → ℝ) : ℝ :=
  meanR (fun x r => triangle L x * triangle H r * f x r)

def frequencyMean (ξ η : ZMod P) (f : ZMod P → ZMod P → ℝ) : ℂ :=
  meanC (fun x r => ZMod.stdAddChar (ξ*x + η*r) * (f x r : ℂ))

private theorem swap_four (F : ZMod P → ZMod P → ZMod P → ZMod P → ℂ) :
    (∑ x, ∑ r, ∑ ξ, ∑ η, F x r ξ η) = ∑ ξ, ∑ η, ∑ x, ∑ r, F x r ξ η := by
  classical
  calc
    _ = ∑ u : ZMod P × ZMod P, ∑ v : ZMod P × ZMod P, F u.1 u.2 v.1 v.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ v : ZMod P × ZMod P, ∑ u : ZMod P × ZMod P, F u.1 u.2 v.1 v.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The localized average is an exact finite linear combination of ordinary modulated averages. -/
theorem weightedMean_eq_modes (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (f : ZMod P → ZMod P → ℝ) :
    (weightedMean L H f : ℂ) = ∑ ξ : ZMod P, ∑ η : ZMod P,
      rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f := by
  classical
  let t : ℝ := ((P : ℝ) ^ 2)⁻¹
  let K (x r ξ η : ZMod P) : ℂ := rectangleCoefficient L H hL hH ξ η *
      (ZMod.stdAddChar (ξ * x + η * r) * (f x r : ℂ))
  have expansion (x r : ZMod P) : ((triangle L x * triangle H r * f x r : ℝ) : ℂ) =
      ∑ ξ : ZMod P, ∑ η : ZMod P, K x r ξ η := by
    simp only [Complex.ofReal_mul]
    rw [rectangle_synthesis L H hL hH lpos hpos]
    simp only [Finset.sum_mul, K, mul_assoc]
  calc
    _ = (t : ℂ) * ∑ x : ZMod P, ∑ r : ZMod P, ((triangle L x * triangle H r * f x r : ℝ) : ℂ) := by
      simp [weightedMean, meanR, t]
    _ = (t : ℂ) * ∑ x : ZMod P, ∑ r : ZMod P, ∑ ξ : ZMod P, ∑ η : ZMod P, K x r ξ η := by
      simp_rw [expansion]
    _ = (t : ℂ) * ∑ ξ : ZMod P, ∑ η : ZMod P, ∑ x : ZMod P, ∑ r : ZMod P, K x r ξ η := by
      rw [swap_four K]
    _ = _ := by
      simp only [frequencyMean, meanC, K, t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      apply Finset.sum_congr rfl
      intro η _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Uniform control of all Fourier modulations implies the same bound for the localized real mean. -/
theorem weightedMean_bound (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (f : ZMod P → ZMod P → ℝ) {B : ℝ}
    (modes : ∀ ξ η : ZMod P, ‖frequencyMean ξ η f‖ ≤ B) : |weightedMean L H f| ≤ B := by
  classical
  calc
    _ = ‖(weightedMean L H f : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ ξ : ZMod P, ∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f‖ := by
      rw [weightedMean_eq_modes L H hL hH lpos hpos]
    _ ≤ ∑ ξ : ZMod P, ‖∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f‖ :=
      norm_sum_le _ _
    _ ≤ ∑ ξ : ZMod P, ∑ η : ZMod P, ‖rectangleCoefficient L H hL hH ξ η‖ * B := by
      apply Finset.sum_le_sum
      intro ξ _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro η _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (modes ξ η) (norm_nonneg _)
    _ = B := by simp only [← Finset.sum_mul, rectangleCoefficient_mass L H hL hH lpos hpos, one_mul]

end
end Erdos138Rectangle

namespace Erdos138Rectangle

open E138.Modulated

/-- Instantiate both windows and the normalized mass estimate using only the four size hypotheses
of Erdős 138, upper variant, second reduction. -/
theorem certified_windows {P M k : ℕ} [NeZero P] (hk : 3 ≤ k) (lo : 2 * M < P)
    (hi : P ≤ 4 * M) (big : 1024 * k * 2 ^ k ≤ P) :
    let L := M / 4
    let H := L / k
    0 < L ∧ 0 < H ∧ L ≤ P ∧ H ≤ P ∧ 2 * L + 2 * k * H ≤ M ∧
      1 / (400 * (k : ℝ)) ≤ meanR (fun x r : ZMod P => triangle L x * triangle H r) := by
  dsimp only
  have pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have coarse : 1024 * k ≤ P := (Nat.le_mul_of_pos_right (1024 * k) pow).trans big
  have bound : 20 * k ≤ M := by omega
  have positiveK : 0 < k := by omega
  have lpos : 0 < M / 4 := by omega
  have hpos : 0 < M / 4 / k := by
    apply (Nat.le_div_iff_mul_le positiveK).mpr
    omega
  have short := Nat.div_le_self (M / 4) k
  exact ⟨lpos, hpos, by omega, by omega, arithmetic_budget M k,
    normalized_mass_lower positiveK bound hi⟩

end Erdos138Rectangle

namespace OMA.E138Counting

open Finset Erdos138TwoColour

/-- The degree of uniformity required by the registered local problem. -/
def uniformityOrder (k : ℕ) : ℕ := max 2 (if Odd k then k - 2 else k - 1)

theorem count_from_correlations {k p : ℕ} (hk : 3 ≤ k)
    (L : (ZMod p × ZMod p → ℝ) →ₗ[ℝ] ℝ) (δ C : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hC : 0 ≤ C) (u : ZMod p → ℝ) (hu : ∀ z, 0 ≤ δ + u z ∧ δ + u z ≤ 1)
    (bound : ∀ (i : Fin k) (S : Finset (Fin k)), i ∉ S → S.card = uniformityOrder k →
      ∀ g : Fin k → ZMod p → ℝ, (∀ j ∈ S, ∀ z, |g j z| ≤ 1) →
      |L (fun a => u (a.1 + (i.val : ZMod p) * a.2) *
        ∏ j ∈ S, g j (a.1 + (j.val : ZMod p) * a.2))| ≤ C) :
    |L (fun a => colourCount δ (fun j : Fin k => u (a.1 + (j.val : ZMod p) * a.2)) -
      (δ ^ k + (1 - δ) ^ k))| ≤ (k : ℝ)^2 * C := by
  classical
  let F (a : ZMod p × ZMod p) (j : Fin k) := u (a.1 + (j.val : ZMod p) * a.2)
  change |L (fun a => colourCount δ (F a) - _)| ≤ _
  have hkR : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases special : Odd k ∧ 5 ≤ k
  · have hc (m i : Fin k) (hi : i ≠ m) :
        |L (oddCorrelation δ F m i)| ≤ C := by
      let S := (univ.erase i).erase m
      have hiS : i ∉ S := by simp [S]
      have hcS : S.card = uniformityOrder k := by
        rw [show S.card = k - 2 from odd_remaining_count hi]
        simp only [uniformityOrder, if_pos special.1]
        omega
      let g (j : Fin k) (z : ZMod p) := oddFactor δ (fun _ => u z) m i j
      have hg (j : Fin k) (_ : j ∈ S) (z : ZMod p) : |g j z| ≤ 1 :=
        oddFactor_abs_le_one δ (fun _ => u z) hδ (fun _ => hu z) m i j
      have term := bound i S hiS hcS g hg
      change |L (fun a => F a i * ∏ j ∈ S, oddFactor δ (F a) m i j)| ≤ C
      simpa only [F, g, oddFactor, hole] using term
    refine (odd_aggregate_bound special.1 L δ C F hc).trans ?_
    have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    apply mul_le_mul_of_nonneg_right _ hC
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hcast (by positivity)
  · have deg : uniformityOrder k = k - 1 := by
      unfold uniformityOrder
      by_cases ho : Odd k
      · have hsmall : ¬ 5 ≤ k := fun hn => special ⟨ho, hn⟩
        have eq : k = 3 := by
          obtain ⟨t, e⟩ := ho
          omega
        rw [if_pos ho, eq]
        decide
      · simp only [if_neg ho]
        omega
    have hcS (i : Fin k) : (univ.erase i).card = uniformityOrder k := by
      rw [deg]
      simp [card_erase_of_mem]
    have hr (i : Fin k) : |L (redCorrelation δ F i)| ≤ C := by
      let g (j : Fin k) (z : ZMod p) := if j < i then δ + u z else δ
      have hg (j : Fin k) (_ : j ∈ univ.erase i) (z : ZMod p) : |g j z| ≤ 1 :=
        (ordinary_factor_bounds δ (fun _ => u z) hδ (fun _ => hu z) i j).1
      exact bound i (univ.erase i) (by simp) (hcS i) g hg
    have hb (i : Fin k) : |L (blueCorrelation δ F i)| ≤ C := by
      let g (j : Fin k) (z : ZMod p) := if j < i then (1 - δ) - u z else 1 - δ
      have hg (j : Fin k) (_ : j ∈ univ.erase i) (z : ZMod p) : |g j z| ≤ 1 :=
        (ordinary_factor_bounds δ (fun _ => u z) hδ (fun _ => hu z) i j).2
      exact bound i (univ.erase i) (by simp) (hcS i) g hg
    refine (ordinary_aggregate_bound L δ C F hr hb).trans ?_
    apply mul_le_mul_of_nonneg_right _ hC
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (k : ℝ) - 2 by linarith)]

end OMA.E138Counting

namespace OMA.E138Counting

open Finset Erdos138Rectangle Erdos138TwoColour E138.Modulated

/-- Uniformity of the balanced colour implies a positive count on the translated rectangle. -/
theorem local_counting {k M P : ℕ} (hk : 3 ≤ k) (hp : (P + 1).Prime)
    (lo : 2*M < P+1) (hi : P+1 ≤ 4*M) (big : 1024*k*2^k ≤ P+1)
    (χ : ℕ → Fin 2) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (raw : let s := uniformityOrder k
           let F := localField P M χ δ
           (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
             ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j)) <
             ((P+1 : ℕ) : ℝ)^(s+1) * tolerance k ^ (2^s)) :
    ∃ b d : ℕ, 0 < d ∧ ∀ j < k,
      (1 ≤ b + j*d ∧ b+j*d ≤ M) ∧ χ (b+j*d) = χ b := by
  classical
  let N := P+1
  have : NeZero N := ⟨by dsimp [N]; omega⟩
  have : Fact N.Prime := ⟨hp⟩
  let u : ZMod N → ℝ := localField P M χ δ
  let s := uniformityOrder k
  let A := M/4
  let B := A/k
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_succ P)
  have hpow : 1 ≤ 2^k := Nat.one_le_pow k 2 (by omega)
  have hkN : k ≤ N := by
    have q := Nat.le_mul_of_pos_right (1024*k) hpow
    dsimp [N]
    omega
  have hCu : cube s u < tolerance k ^ (2^s) := by
    unfold cube
    apply (inv_mul_lt_iff₀ (pow_pos hn _)).mpr
    exact (cube_vertex_transport (P := P) (s := s) (localField P M χ δ)).trans_lt raw
  obtain ⟨ap,bp,aN,bN,budget,masslo⟩ := certified_windows (P := N) hk lo hi big
  let w (x r : ZMod N) := triangle A x * triangle B r
  let L : (ZMod N × ZMod N → ℝ) →ₗ[ℝ] ℝ := weightedGrid (((N : ℝ)^2)⁻¹) w
  have convert (f : ZMod N × ZMod N → ℝ) :
      L f = weightedMean A B (fun x r => f (x,r)) := by
    rw [show L f = _ from weightedGrid_apply _ _ f]
    rfl
  have hmass : 1 / (400*(k : ℝ)) ≤ L (fun _ => 1) := by
    rw [convert]
    simpa [weightedMean] using masslo
  have hb : ∀ (i : Fin k) (S : Finset (Fin k)), i ∉ S → S.card = uniformityOrder k →
      ∀ g : Fin k → ZMod N → ℝ, (∀ j ∈ S, ∀ z, |g j z| ≤ 1) →
        |L (fun a => u (a.1 + (i.val : ZMod N)*a.2) *
          ∏ j ∈ S, g j (a.1+(j.val : ZMod N)*a.2))| ≤ 4*tolerance k := by
    intro i S hiS hcard g hg
    rw [convert]
    apply weightedMean_bound A B aN bN ap bp
    intro a b
    have hs : 2 ≤ S.card := hcard.symm ▸ le_max_left _ _
    have hu : cube S.card u < tolerance k ^ (2^S.card) := by
      simpa only [hcard] using hCu
    exact support_bound hkN i S hiS hs u (tolerance_pos k).le hu g hg a b
  let F (a : ZMod N × ZMod N) (j : Fin k) := u (a.1 + (j.val : ZMod N)*a.2)
  have estimate := count_from_correlations hk L δ (4*tolerance k) ⟨hδ,hδ'⟩
    (mul_nonneg (by norm_num) (tolerance_pos k).le) u (extended_red_bounds P M χ hδ hδ') hb
  change |L (fun a => colourCount δ (F a) - _)| ≤ _ at estimate
  rw [centered_mean, mul_comm (δ ^ k + (1 - δ) ^ k)] at estimate
  have countpos := count_positive (by omega : 0 < k) hδ hδ' hmass estimate
  let red (z : ZMod N) := δ + u z
  have score (a : ZMod N × ZMod N) : colourCount δ (F a) = monoScore k red a.1 a.2 := by
    unfold colourCount monoScore
    congr 1
    apply prod_congr rfl
    intro j _
    dsimp [red,F]
    ring
  simp_rw [score] at countpos
  rw [convert] at countpos
  change 0 < ((N : ℝ)^2)⁻¹ * ∑ x : ZMod N, ∑ r : ZMod N,
    triangle A x * triangle B r * monoScore k red x r at countpos
  have positive_sum := pos_of_mul_pos_right countpos (by positivity)
  apply exists_mono_of_rectangle (P := N) (L := A) (H := B) (by omega) budget χ red _ positive_sum
  intro n hn₁ hnM
  exact extended_red_at_nat (by omega : M < P+1) hn₁ hnM χ δ

end OMA.E138Counting

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2.H1 := by
  intro k M P hk hp lo hi big χ δ hδ hδ' uniform
  exact OMA.E138Counting.local_counting hk hp lo hi big χ δ hδ hδ' uniform
