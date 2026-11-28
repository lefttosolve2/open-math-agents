import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Scratch proof of the General Gowers U^s Generalized von Neumann Inequality on ZMod p
-- for ALL s : ℕ via parameterized induction over an arbitrary finite type ι.

namespace ScratchGeneralGowers

open Finset

lemma sq_sum_le_card_mul_sum_sq {α : Type*} [Fintype α] (g h : α → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    (∑ x : α, g x * h x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, (h x) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) g h
  have h1 : ∑ x : α, (g x) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc ∑ x : α, (g x) ^ 2
        ≤ ∑ _x : α, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro x _
          have hx := hg x; rw [abs_le] at hx; nlinarith
      _ = (Fintype.card α : ℝ) := by simp
  exact hcs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma sum_sq_eq_sum_shift {G : Type*} [AddCommGroup G] [Fintype G] (F : G → ℝ) :
    (∑ d : G, F d) ^ 2 = ∑ τ : G, ∑ d : G, F d * F (d + τ) := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ d : G, ∑ τ : G, F d * F (d + τ)
  · apply Finset.sum_congr rfl; intro d _
    exact (Fintype.sum_equiv (Equiv.addLeft d)
      (fun τ => F d * F (d + τ)) (fun y => F y * F d) (fun τ => mul_comm (F d) (F (d + τ)))).symm
  · exact Finset.sum_comm

lemma gowers_param : ∀ (s : ℕ) {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : ι → Fin (s + 1) → ZMod p → ℝ),
      (∀ t (i : Fin s) x, |f t i.castSucc x| ≤ 1) →
      (∑ t : ι, ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f t i (x + c i * d)) ^ (2 ^ s) ≤
      (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ t : ι, ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f t (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  intro s
  induction s with
  | zero =>
    intro p _ ι _ c _ f _
    have hcard : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by simp
    simp only [pow_zero, Nat.sub_self, zero_add, pow_one, one_mul, Nat.sub_zero,
      show 2 - 1 = 1 by decide]
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ x : ZMod p, ∏ i : Fin 1, f t i (x + c i * d)) = ∑ x : ZMod p, f t 0 x := by
      intro d
      simp only [Fin.prod_univ_one]
      exact Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ (fun _ => rfl)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    simp [Fin.last]
  | succ s ih =>
    intro p _ ι _ c hc f hf
    by_cases hι : IsEmpty ι
    · have h0 : (2 ^ (s + 1) : ℕ) ≠ 0 := by positivity
      simp [Finset.univ_eq_empty, zero_pow h0]
    · have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
        haveI : Nonempty ι := not_isEmpty_iff.mp hι
        exact_mod_cast Fintype.card_pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      let a : Fin (s + 1) → ZMod p := fun i => c i.succ - c 0
      have ha_inj : Function.Injective a := fun i j hij =>
        Fin.succ_injective _ (hc (sub_left_inj.mp hij))
      have ha_last : a (Fin.last s) ≠ 0 := by
        dsimp [a]
        exact sub_ne_zero.mpr (fun heq => (Fin.succ_ne_zero (Fin.last s)) (hc heq))
      let S : ℝ := ∑ t : ι, ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin (s + 2), f t i (x + c i * d)
      let g : ι × ZMod p → Fin (s + 1) → ZMod p → ℝ := fun z i y =>
        f z.1 i.succ y * f z.1 i.succ (y + a i * z.2)
      have hg_bdd : ∀ z (i : Fin s) y, |g z i.castSucc y| ≤ 1 := fun z i y => by
        dsimp [g]; rw [abs_mul]
        have h1 := hf z.1 i.succ y
        have h2 := hf z.1 i.succ (y + a i.castSucc * z.2)
        have heq : (i.succ.castSucc : Fin (s + 2)) = i.castSucc.succ := by
          ext; simp
        rw [heq] at h1 h2
        calc |f z.1 i.castSucc.succ y| * |f z.1 i.castSucc.succ (y + a i.castSucc * z.2)|
            ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      let A : ℝ := ∑ z : ι × ZMod p, ∑ u : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin (s + 1), g z i (u + a i * d)
      have hS_eq : S = ∑ z : ι × ZMod p, f z.1 0 z.2 *
          (∑ d : ZMod p, ∏ i : Fin (s + 1), f z.1 i.succ (z.2 + a i * d)) := by
        rw [Fintype.sum_prod_type]
        dsimp [S]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_comm]
        trans ∑ d : ZMod p, ∑ u : ZMod p,
            f t 0 u * ∏ i : Fin (s + 1), f t i.succ (u + a i * d)
        · apply Finset.sum_congr rfl; intro d _
          refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ (fun x => ?_)
          rw [Fin.prod_univ_succ]
          congr 1
          apply Finset.prod_congr rfl; intro i _
          have he : x + c i.succ * d = (x + c 0 * d) + a i * d := by dsimp [a]; ring
          rw [he]; rfl
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
      have hcs : S ^ 2 ≤ ((Fintype.card ι : ℝ) * (p : ℝ)) * A := by
        have h1 := sq_sum_le_card_mul_sum_sq
          (fun z : ι × ZMod p => f z.1 0 z.2)
          (fun z : ι × ZMod p => ∑ d : ZMod p, ∏ i : Fin (s + 1), f z.1 i.succ (z.2 + a i * d))
          (fun z => by
            have h0 := hf z.1 0 z.2
            exact h0)
        rw [← hS_eq, Fintype.card_prod, Nat.cast_mul, ZMod.card] at h1
        refine h1.trans_eq ?_
        congr 1
        rw [Fintype.sum_prod_type]
        dsimp [A]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro t _
        simp_rw [sum_sq_eq_sum_shift]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro τ _
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        dsimp [g]
        have he : u + a i * (d + τ) = u + a i * d + a i * τ := by ring
        rw [he]
      have hA_nonneg : 0 ≤ A := by
        have hpos : 0 < (Fintype.card ι : ℝ) * (p : ℝ) := mul_pos hι_pos hp_pos
        nlinarith [sq_nonneg S, hcs]
      have hih := ih a ha_inj g hg_bdd
      rw [Fintype.card_prod, Nat.cast_mul, ZMod.card] at hih
      -- Cube-sum reindexing: combine τ (scaled by a (Fin.last s)) with h : Fin s → ZMod p
      have hcube : (∑ z : ι × ZMod p, ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            g z (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)) =
          ∑ t : ι, ∑ x : ZMod p, ∑ h : Fin (s + 1) → ZMod p,
            ∏ ω : Fin (s + 1) → Bool,
              f t (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then h j else 0) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        trans ∑ h₀ : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              (f t (Fin.last (s + 1)) (x + ∑ j : Fin s, if ω j then h j else 0) *
               f t (Fin.last (s + 1)) (x + h₀ + ∑ j : Fin s, if ω j then h j else 0))
        · refine Fintype.sum_equiv (Equiv.mulLeft₀ (a (Fin.last s)) ha_last) _ _ (fun τ => ?_)
          apply Finset.sum_congr rfl; intro h _
          apply Finset.prod_congr rfl; intro ω _
          simp only [Equiv.mulLeft₀_apply]
          dsimp [g]
          have hadd : x + (∑ j : Fin s, if ω j then h j else 0) + a (Fin.last s) * τ =
              x + a (Fin.last s) * τ + ∑ j : Fin s, if ω j then h j else 0 := by ring
          rw [hadd]
        · trans ∑ p' : ZMod p × (Fin s → ZMod p),
              ∏ ω : Fin s → Bool,
                (f t (Fin.last (s + 1)) (x + ∑ j : Fin s, if ω j then p'.2 j else 0) *
                 f t (Fin.last (s + 1)) (x + p'.1 + ∑ j : Fin s, if ω j then p'.2 j else 0))
          · exact (Fintype.sum_prod_type (fun p' : ZMod p × (Fin s → ZMod p) =>
              ∏ ω : Fin s → Bool,
                (f t (Fin.last (s + 1)) (x + ∑ j : Fin s, if ω j then p'.2 j else 0) *
                 f t (Fin.last (s + 1)) (x + p'.1 + ∑ j : Fin s, if ω j then p'.2 j else 0)))).symm
          · refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => ZMod p)) _ _ (fun p' => ?_)
            rcases p' with ⟨h₀, h⟩
            have hprod_split :
                (∏ ω : Fin (s + 1) → Bool,
                  f t (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then Fin.cons h₀ h j else 0)) =
                ∏ b : Bool, ∏ ω : Fin s → Bool,
                  f t (Fin.last (s + 1))
                    (x + (if b then h₀ else 0) + ∑ j : Fin s, if ω j then h j else 0) := by
              trans ∏ q : Bool × (Fin s → Bool),
                  f t (Fin.last (s + 1))
                    (x + (if q.1 then h₀ else 0) + ∑ j : Fin s, if q.2 j then h j else 0)
              · refine (Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)) _ _ (fun q => ?_)).symm
                rcases q with ⟨b, ω⟩
                congr 1
                rw [Fin.sum_univ_succ]
                dsimp [Fin.consEquiv]
                simp only [Fin.cons_zero, Fin.cons_succ]
                ring
              · exact Fintype.prod_prod_type _
            dsimp [Fin.consEquiv]
            rw [hprod_split, Fintype.prod_bool]
            simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
            rw [mul_comm, ← Finset.prod_mul_distrib]
      rw [hcube] at hih
      -- Combine exponents cleanly
      have hpow_step : S ^ (2 ^ (s + 1)) ≤
          ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ s) * A ^ (2 ^ s) := by
        have heq : S ^ (2 ^ (s + 1)) = (S ^ 2) ^ (2 ^ s) := by
          rw [← pow_mul, mul_comm, ← pow_succ]
        rw [heq]
        calc (S ^ 2) ^ (2 ^ s)
            ≤ (((Fintype.card ι : ℝ) * (p : ℝ)) * A) ^ (2 ^ s) :=
              pow_le_pow_left₀ (sq_nonneg S) hcs (2 ^ s)
          _ = ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ s) * A ^ (2 ^ s) := mul_pow _ _ _
      have hexp_ι : 2 ^ s + (2 ^ s - 1) = 2 ^ (s + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h2 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
        omega
      have hexp_p : 2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1) = 2 ^ (s + 2) - (s + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h2 : s + 1 ≤ 2 ^ (s + 1) := by have := Nat.lt_two_pow_self (n := s + 1); omega
        have h3 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
        have h4 : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by rw [pow_succ]; ring
        omega
      calc S ^ (2 ^ (s + 1))
          ≤ ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ s) * A ^ (2 ^ s) := hpow_step
        _ ≤ ((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ s) *
            (((Fintype.card ι : ℝ) * (p : ℝ)) ^ (2 ^ s - 1) * (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
              ∑ t : ι, ∑ x : ZMod p, ∑ h : Fin (s + 1) → ZMod p,
                ∏ ω : Fin (s + 1) → Bool,
                  f t (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then h j else 0)) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * (p : ℝ) ^ (2 ^ (s + 2) - (s + 1) - 1) *
            ∑ t : ι, ∑ x : ZMod p, ∑ h : Fin (s + 1) → ZMod p,
              ∏ ω : Fin (s + 1) → Bool,
                f t (Fin.last (s + 1)) (x + ∑ j : Fin (s + 1), if ω j then h j else 0) := by
            rw [mul_pow, mul_pow, ← hexp_ι, ← hexp_p, pow_add, pow_add, pow_add]
            ring

theorem general_gowers_von_neumann :
    ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  intro s p _ _ c hc f hf
  simpa using gowers_param s (ι := Unit) c hc (fun _ => f) (fun _ i x => hf i x)

end ScratchGeneralGowers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2.H2 := ScratchGeneralGowers.general_gowers_von_neumann
