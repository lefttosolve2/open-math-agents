import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R13.H3.R3.H1.R1.H1
-- Credit: @jktcv2kz4f-cyber

namespace Erdos142GowersUs

open Finset

private lemma pow_two_sum_le {α : Type*} [Fintype α] (k : ℕ) (g : α → ℝ) :
    (∑ a : α, g a) ^ (2 ^ k) ≤
      (Fintype.card α : ℝ) ^ (2 ^ k - 1) * ∑ a : α, (g a) ^ (2 ^ k) := by
  induction k generalizing g with
  | zero =>
    simp
  | succ k ih =>
    have hcs : (∑ a : α, g a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, (g a) ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := g))
    have hpow :
        ((∑ a : α, g a) ^ 2) ^ (2 ^ k) ≤
          ((Fintype.card α : ℝ) * ∑ a : α, (g a) ^ 2) ^ (2 ^ k) :=
      pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ k)
    have hih := ih (fun a => (g a) ^ 2)
    have hpos : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ (2 ^ k) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hih hpos
    have hexp : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ]
      omega
    have hlhs : (∑ a : α, g a) ^ (2 ^ (k + 1)) = ((∑ a : α, g a) ^ 2) ^ (2 ^ k) := by
      rw [← pow_mul, pow_succ']
    have hrhs : ∀ a : α, ((g a) ^ 2) ^ (2 ^ k) = (g a) ^ (2 ^ (k + 1)) := by
      intro a
      rw [← pow_mul, pow_succ']
    rw [hlhs]
    calc
      ((∑ a : α, g a) ^ 2) ^ (2 ^ k)
          ≤ ((Fintype.card α : ℝ) * ∑ a : α, (g a) ^ 2) ^ (2 ^ k) := hpow
      _ = (Fintype.card α : ℝ) ^ (2 ^ k) * (∑ a : α, (g a) ^ 2) ^ (2 ^ k) := by rw [mul_pow]
      _ ≤ (Fintype.card α : ℝ) ^ (2 ^ k) *
            ((Fintype.card α : ℝ) ^ (2 ^ k - 1) * ∑ a : α, ((g a) ^ 2) ^ (2 ^ k)) := hmul
      _ = (Fintype.card α : ℝ) ^ (2 ^ (k + 1) - 1) * ∑ a : α, (g a) ^ (2 ^ (k + 1)) := by
        rw [← mul_assoc, ← pow_add, hexp]
        simp_rw [hrhs]

private def linear_pair_equiv {p : ℕ} [Fact p.Prime] (c0 c1 : ZMod p) (hne : c1 - c0 ≠ 0) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
  { toFun := fun q => (q.1 + c0 * q.2, q.1 + c1 * q.2)
    invFun := fun r =>
      (r.1 - c0 * ((r.2 - r.1) * (c1 - c0)⁻¹), (r.2 - r.1) * (c1 - c0)⁻¹)
    left_inv := fun ⟨x, d⟩ => by
      ext <;> dsimp
      · have h1 : (x + c1 * d - (x + c0 * d)) * (c1 - c0)⁻¹ = d := by
          have : x + c1 * d - (x + c0 * d) = (c1 - c0) * d := by ring
          rw [this, mul_comm (c1 - c0) d, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        rw [h1]
        ring
      · have : x + c1 * d - (x + c0 * d) = (c1 - c0) * d := by ring
        rw [this, mul_comm (c1 - c0) d, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    right_inv := fun ⟨u, v⟩ => by
      ext <;> dsimp
      · ring
      · have h2 : (v - u) * (c1 - c0)⁻¹ * (c1 - c0) = v - u := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        calc
          u - c0 * ((v - u) * (c1 - c0)⁻¹) + c1 * ((v - u) * (c1 - c0)⁻¹)
              = u + (v - u) * (c1 - c0)⁻¹ * (c1 - c0) := by ring
          _ = u + (v - u) := by rw [h2]
          _ = v := by ring }

private def bool_cons_equiv (s : ℕ) :
    (Bool × (Fin s → Bool)) ≃ (Fin (s + 1) → Bool) :=
  { toFun := fun q => Fin.cons q.1 q.2
    invFun := fun ω => (ω 0, Fin.tail ω)
    left_inv := fun ⟨b, ω⟩ => by
      ext
      · rfl
      · rfl
    right_inv := fun ω => by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl }

private def shift_cons_equiv {p : ℕ} [Fact p.Prime] (s : ℕ) (a : ZMod p) (ha : a ≠ 0) :
    (ZMod p × (Fin s → ZMod p)) ≃ (Fin (s + 1) → ZMod p) :=
  { toFun := fun q => Fin.cons (a * q.1) q.2
    invFun := fun H => (a⁻¹ * H 0, Fin.tail H)
    left_inv := fun ⟨h, h'⟩ => by
      ext
      · simp only [Fin.cons_zero]
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · rfl
    right_inv := fun H => by
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      | succ j => rfl }

private lemma pow_ge_add_two (s : ℕ) (hs : 1 ≤ s) : s + 2 ≤ 2 ^ (s + 1) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0; norm_num
    · have h := ih (by omega)
      rw [pow_succ]
      omega

private lemma base_one (p : ℕ) [Fact p.Prime]
    (c : Fin 2 → ZMod p) (hc : Function.Injective c)
    (f : Fin 2 → ZMod p → ℝ)
    (hf : ∀ i : Fin 1, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i (x + c i * d)) ^ (2 ^ 1) ≤
      (p : ℝ) ^ (2 ^ 2 - 1 - 1) *
        ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool,
            f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0) := by
  have hne : c 1 - c 0 ≠ 0 := by
    intro h
    have heq : c 1 = c 0 := sub_eq_zero.mp h
    exact (by decide : (1 : Fin 2) ≠ 0) (hc heq)
  let e := linear_pair_equiv (c 0) (c 1) hne
  have hsum_eq :
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i (x + c i * d)) =
        (∑ u : ZMod p, f 0 u) * (∑ v : ZMod p, f 1 v) := by
    have h1 :
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i (x + c i * d)) =
          ∑ q : ZMod p × ZMod p, f 0 (e q).1 * f 1 (e q).2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_two]
      rfl
    rw [h1]
    have h2 :
        (∑ q : ZMod p × ZMod p, f 0 (e q).1 * f 1 (e q).2) =
          ∑ r : ZMod p × ZMod p, f 0 r.1 * f 1 r.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h2, Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hf0_bound : (∑ u : ZMod p, f 0 u) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have habs : |∑ u : ZMod p, f 0 u| ≤ (p : ℝ) := by
      calc
        |∑ u : ZMod p, f 0 u| ≤ ∑ u : ZMod p, |f 0 u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun u _ => hf 0 u
        _ = (p : ℝ) := by simp [ZMod.card]
    have hsq : |∑ u : ZMod p, f 0 u| ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  have hrhs_eq :
      (∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool,
            f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0)) =
        (∑ v : ZMod p, f 1 v) ^ 2 := by
    have hinner : ∀ x : ZMod p,
        (∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool,
            f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0)) =
          f 1 x * ∑ y : ZMod p, f 1 y := by
      intro x
      have h1 :
          (∑ h : Fin 1 → ZMod p,
            ∏ ω : Fin 1 → Bool,
              f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0)) =
            ∑ t : ZMod p, f 1 (x + t) * f 1 x := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod p)) _ _ fun h => ?_
        have hp :
            (∏ ω : Fin 1 → Bool,
              f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0)) =
              ∏ b : Bool, f 1 (x + if b then h 0 else 0) := by
          refine Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun ω => ?_
          simp [Fin.last]
        rw [hp, Fintype.prod_bool]
        simp
      rw [h1]
      have h2 : (∑ t : ZMod p, f 1 (x + t) * f 1 x) = ∑ y : ZMod p, f 1 y * f 1 x :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      rw [h2, ← Finset.sum_mul, mul_comm]
    simp_rw [hinner, ← Finset.sum_mul, sq]
  rw [hsum_eq, hrhs_eq]
  norm_num
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hf0_bound (sq_nonneg _)

private lemma gowers_von_neumann (s p : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      exact base_one p
    have hs1 : 1 ≤ s := by omega
    intro c hc f hf
    let c' : Fin (s + 1) → ZMod p := fun i => c i.succ - c 0
    have hc' : Function.Injective c' := by
      intro i j hij
      have h1 : c i.succ = c j.succ := sub_left_inj.mp hij
      exact Fin.succ_injective _ (hc h1)
    have hc'_last_ne : c' (Fin.last s) ≠ 0 := by
      intro h
      have h1 : c (Fin.last s).succ = c 0 := sub_eq_zero.mp h
      exact (Fin.succ_ne_zero (Fin.last s)) (hc h1)
    let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 2), f i (x + c i * d)
    let B : ZMod p → ℝ := fun x => ∑ d : ZMod p, ∏ i : Fin (s + 1), f i.succ (x + c' i * d)
    have hS_eq : S = ∑ x : ZMod p, f 0 x * B x := by
      dsimp [S, B]
      rw [Finset.sum_comm]
      have hshift : ∀ d : ZMod p,
          (∑ x : ZMod p, ∏ i : Fin (s + 2), f i (x + c i * d)) =
            ∑ x : ZMod p, f 0 x * ∏ i : Fin (s + 1), f i.succ (x + c' i * d) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ fun x => ?_
        rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        dsimp [c']
        ring
      simp_rw [hshift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    have hS_sq : S ^ 2 ≤ (p : ℝ) * ∑ x : ZMod p, (B x) ^ 2 := by
      rw [hS_eq]
      have hcs :
          (∑ x : ZMod p, f 0 x * B x) ^ 2 ≤
            (∑ x : ZMod p, (f 0 x) ^ 2) * (∑ x : ZMod p, (B x) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => f 0 x) B
      have hf0_sq : ∑ x : ZMod p, (f 0 x) ^ 2 ≤ (p : ℝ) := by
        calc
          ∑ x : ZMod p, (f 0 x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 : |f 0 x| ≤ 1 := hf 0 x
            have h2 : |f 0 x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using h2
          _ = (p : ℝ) := by simp [ZMod.card]
      exact hcs.trans (mul_le_mul_of_nonneg_right hf0_sq
        (Finset.sum_nonneg fun x _ => sq_nonneg (B x)))
    let g : ZMod p → Fin (s + 1) → ZMod p → ℝ :=
      fun h i y => f i.succ y * f i.succ (y + c' i * h)
    let A : ZMod p → ℝ :=
      fun h => ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), g h i (x + c' i * d)
    have hB_eq : (∑ x : ZMod p, (B x) ^ 2) = ∑ h : ZMod p, A h := by
      have hexp1 : ∀ x : ZMod p,
          (B x) ^ 2 =
            ∑ d : ZMod p, ∑ h : ZMod p,
              ∏ i : Fin (s + 1), g h i (x + c' i * d) := by
        intro x
        dsimp [B]
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft d).symm _ _ fun d₂ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [g]
        congr 2
        ring
      simp_rw [hexp1]
      calc
        ∑ x : ZMod p, ∑ d : ZMod p, ∑ h : ZMod p, ∏ i : Fin (s + 1), g h i (x + c' i * d)
            = ∑ x : ZMod p, ∑ h : ZMod p, ∑ d : ZMod p,
                ∏ i : Fin (s + 1), g h i (x + c' i * d) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ h : ZMod p, A h := Finset.sum_comm
    have hg_bound : ∀ h : ZMod p, ∀ i : Fin s, ∀ y : ZMod p, |g h i.castSucc y| ≤ 1 := by
      intro h i y
      dsimp [g]
      rw [abs_mul]
      have h1 : |f i.castSucc.succ y| ≤ 1 := by
        simpa [Fin.castSucc_succ] using hf i.succ y
      have h2 : |f i.castSucc.succ (y + c' i.castSucc * h)| ≤ 1 := by
        simpa [Fin.castSucc_succ] using hf i.succ (y + c' i.castSucc * h)
      calc
        |f i.castSucc.succ y| * |f i.castSucc.succ (y + c' i.castSucc * h)|
            ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hS_pow :
        S ^ (2 ^ (s + 1)) ≤
          (p : ℝ) ^ (2 ^ s) *
            ((p : ℝ) ^ (2 ^ s - 1) * ∑ h : ZMod p, (A h) ^ (2 ^ s)) := by
      have hlhs : S ^ (2 ^ (s + 1)) = (S ^ 2) ^ (2 ^ s) := by
        rw [← pow_mul, pow_succ']
      rw [hlhs]
      have h1 : (S ^ 2) ^ (2 ^ s) ≤ ((p : ℝ) * ∑ h : ZMod p, A h) ^ (2 ^ s) := by
        rw [← hB_eq]
        exact pow_le_pow_left₀ (sq_nonneg S) hS_sq (2 ^ s)
      have h2 : (∑ h : ZMod p, A h) ^ (2 ^ s) ≤
          (p : ℝ) ^ (2 ^ s - 1) * ∑ h : ZMod p, (A h) ^ (2 ^ s) := by
        simpa [ZMod.card] using pow_two_sum_le s A
      calc
        (S ^ 2) ^ (2 ^ s) ≤ ((p : ℝ) * ∑ h : ZMod p, A h) ^ (2 ^ s) := h1
        _ = (p : ℝ) ^ (2 ^ s) * (∑ h : ZMod p, A h) ^ (2 ^ s) := by rw [mul_pow]
        _ ≤ (p : ℝ) ^ (2 ^ s) * ((p : ℝ) ^ (2 ^ s - 1) * ∑ h : ZMod p, (A h) ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsum_ih :
        ∑ h : ZMod p, (A h) ^ (2 ^ s) ≤
          (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
            ∑ h : ZMod p, ∑ x : ZMod p, ∑ h' : Fin s → ZMod p,
              ∏ ω : Fin s → Bool,
                g h (Fin.last s) (x + ∑ j : Fin s, if ω j then h' j else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => ih hs1 c' hc' (g h) (hg_bound h)
    have hcube_eq :
        (∑ h : ZMod p, ∑ x : ZMod p, ∑ h' : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            g h (Fin.last s) (x + ∑ j : Fin s, if ω j then h' j else 0)) =
        ∑ x : ZMod p, ∑ H : Fin (s + 1) → ZMod p,
          ∏ ω : Fin (s + 1) → Bool,
            f (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then H j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fintype.sum_prod_type (f := fun q : ZMod p × (Fin s → ZMod p) =>
        ∏ ω : Fin s → Bool,
          g q.1 (Fin.last s) (x + ∑ j : Fin s, if ω j then q.2 j else 0))]
      let eH := shift_cons_equiv s (c' (Fin.last s)) hc'_last_ne
      refine Fintype.sum_equiv eH _ _ fun ⟨h, h'⟩ => ?_
      let eB := bool_cons_equiv s
      have hprod_eq :
          (∏ ω : Fin (s + 1) → Bool,
            f (Fin.last (s + 1))
              (x + ∑ j : Fin (s + 1), if ω j then eH (h, h') j else 0)) =
          ∏ q : Bool × (Fin s → Bool),
            f (Fin.last (s + 1))
              (x + (if q.1 then c' (Fin.last s) * h else 0) +
                ∑ j : Fin s, if q.2 j then h' j else 0) := by
        refine (Fintype.prod_equiv eB _ _ fun ⟨b, ω'⟩ => ?_).symm
        congr 1
        rw [Fin.sum_univ_succ]
        simp only [eB, eH, bool_cons_equiv, shift_cons_equiv, Equiv.coe_fn_mk,
          Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hprod_eq, Fintype.prod_prod_type, Fintype.prod_bool]
      simp only [ite_true, ite_false, add_zero]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      dsimp [g]
      rw [mul_comm]
      congr 2 <;> ring
    have hexp_eq :
        2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1) = 2 ^ (s + 2) - (s + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have h2 : s + 2 ≤ 2 ^ (s + 1) := pow_ge_add_two s hs1
      have h3 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      have h4 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [pow_succ']
      omega
    calc
      S ^ (2 ^ (s + 1))
          ≤ (p : ℝ) ^ (2 ^ s) * ((p : ℝ) ^ (2 ^ s - 1) * ∑ h : ZMod p, (A h) ^ (2 ^ s)) := hS_pow
      _ ≤ (p : ℝ) ^ (2 ^ s) *
            ((p : ℝ) ^ (2 ^ s - 1) *
              ((p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
                ∑ h : ZMod p, ∑ x : ZMod p, ∑ h' : Fin s → ZMod p,
                  ∏ ω : Fin s → Bool,
                    g h (Fin.last s) (x + ∑ j : Fin s, if ω j then h' j else 0))) := by
        gcongr
      _ = (p : ℝ) ^ (2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1)) *
            ∑ h : ZMod p, ∑ x : ZMod p, ∑ h' : Fin s → ZMod p,
              ∏ ω : Fin s → Bool,
                g h (Fin.last s) (x + ∑ j : Fin s, if ω j then h' j else 0) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      _ = (p : ℝ) ^ (2 ^ (s + 2) - (s + 1) - 1) *
            ∑ x : ZMod p, ∑ H : Fin (s + 1) → ZMod p,
              ∏ ω : Fin (s + 1) → Bool,
                f (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then H j else 0) := by
        rw [hexp_eq, hcube_eq]

end Erdos142GowersUs

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1.H1 := by
  intro s p _ hs c hc f hf
  exact Erdos142GowersUs.gowers_von_neumann s p hs c hc f hf
