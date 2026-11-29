import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1
import Mathlib
namespace OMA.S34b
open Real
open scoped BigOperators Classical
section Helpers
lemma sum_pow_two_pow_le {ι : Type*} [Fintype ι] (s : ℕ) (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ^ s ≤ (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (a i) ^ 2 ^ s := by
  induction s generalizing a with
  | zero =>
    simp
  | succ s ih =>
    have hcs : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) a
    have hpow : ((∑ i : ι, a i) ^ 2) ^ 2 ^ s ≤
        ((Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2) ^ 2 ^ s :=
      pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ s)
    have ih2 := ih (fun i => (a i) ^ 2)
    have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 ^ s := by positivity
    have hstep : (Fintype.card ι : ℝ) ^ 2 ^ s * (∑ i : ι, (a i) ^ 2) ^ 2 ^ s ≤
        (Fintype.card ι : ℝ) ^ 2 ^ s *
          ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, ((a i) ^ 2) ^ 2 ^ s) :=
      mul_le_mul_of_nonneg_left ih2 hcard_nonneg
    have hexp : 2 ^ s + (2 ^ s - 1) = 2 ^ (s + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hpow_eq : ∀ x : ℝ, (x ^ 2) ^ 2 ^ s = x ^ 2 ^ (s + 1) := by
      intro x
      rw [← pow_mul, mul_comm, ← pow_succ]
    calc
      (∑ i : ι, a i) ^ 2 ^ (s + 1)
          = ((∑ i : ι, a i) ^ 2) ^ 2 ^ s := (hpow_eq _).symm
      _ ≤ ((Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2) ^ 2 ^ s := hpow
      _ = (Fintype.card ι : ℝ) ^ 2 ^ s * (∑ i : ι, (a i) ^ 2) ^ 2 ^ s := mul_pow _ _ _
      _ ≤ (Fintype.card ι : ℝ) ^ 2 ^ s *
            ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, ((a i) ^ 2) ^ 2 ^ s) := hstep
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : ι, (a i) ^ 2 ^ (s + 1) := by
            rw [← mul_assoc, ← pow_add, hexp]
            congr 1
            exact Finset.sum_congr rfl fun i _ => hpow_eq (a i)
lemma prod_fin_succ_bool (s : ℕ) (F : (Fin (s + 1) → Bool) → ℝ) :
    (∏ w : Fin (s + 1) → Bool, F w) =
      ∏ w' : Fin s → Bool, (F (Fin.cons false w') * F (Fin.cons true w')) := by
  let e : Bool × (Fin s → Bool) ≃ (Fin (s + 1) → Bool) :=
    { toFun := fun bw => Fin.cons bw.1 bw.2
      invFun := fun w => (w 0, fun j => w j.succ)
      left_inv := fun ⟨b, w'⟩ => by
        ext
        · rfl
        · rfl
      right_inv := fun w => by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl }
  rw [← Fintype.prod_equiv e (fun bw => F (e bw)) F (fun _ => rfl)]
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun w' _ => ?_
  simp [e, mul_comm]
lemma sum_fin_succ_zmod {p : ℕ} [Fact p.Prime] (s : ℕ)
    (F : (Fin (s + 1) → ZMod p) → ℝ) :
    (∑ h : Fin (s + 1) → ZMod p, F h) =
      ∑ h₀ : ZMod p, ∑ h' : Fin s → ZMod p, F (Fin.cons h₀ h') := by
  let e : ZMod p × (Fin s → ZMod p) ≃ (Fin (s + 1) → ZMod p) :=
    { toFun := fun hh => Fin.cons hh.1 hh.2
      invFun := fun h => (h 0, fun j => h j.succ)
      left_inv := fun ⟨h₀, h'⟩ => by
        ext
        · rfl
        · rfl
      right_inv := fun h => by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl }
  rw [← Fintype.sum_equiv e (fun hh => F (e hh)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type _
lemma gvn_unnorm {p : ℕ} [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    ∀ (g : ZMod p → ℝ) (c : Fin s → ZMod p),
      (∀ i, c i ≠ 0) → Function.Injective c →
      ∀ h : Fin s → ZMod p → ℝ, (∀ i x, |h i x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin s, h i (x + c i * d)) ^ 2 ^ s ≤
        (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod p, ∑ u : Fin s → ZMod p,
            ∏ w : Fin s → Bool,
              g (x + ∑ j : Fin s, if w j then u j else 0) := by
  induction s with
  | zero => omega
  | succ s ih =>
    intro g c hc_ne hc_inj h hh_bd
    cases s with
    | zero =>
      have hsum_factor :
          (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin 1, h i (x + c i * d)) =
            (∑ x : ZMod p, g x) * (∑ y : ZMod p, h 0 y) := by
        calc
          (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin 1, h i (x + c i * d))
              = ∑ x : ZMod p, g x * ∑ d : ZMod p, h 0 (x + c 0 * d) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun d _ => by simp
          _ = ∑ x : ZMod p, g x * ∑ y : ZMod p, h 0 y := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  congr 1
                  let e : ZMod p ≃ ZMod p :=
                    (Equiv.mulLeft₀ (c 0) (hc_ne 0)).trans (Equiv.addLeft x)
                  exact Fintype.sum_equiv e (fun d => h 0 (x + c 0 * d)) (fun y => h 0 y)
                    (fun d => rfl)
          _ = (∑ x : ZMod p, g x) * (∑ y : ZMod p, h 0 y) := (Finset.sum_mul _ _ _).symm
      have hh0_sq : (∑ y : ZMod p, h 0 y) ^ 2 ≤ (p : ℝ) ^ 2 := by
        have habs : |∑ y : ZMod p, h 0 y| ≤ (p : ℝ) := by
          calc
            |∑ y : ZMod p, h 0 y| ≤ ∑ y : ZMod p, |h 0 y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun y _ => hh_bd 0 y
            _ = (p : ℝ) := by simp [ZMod.card]
        have hsq : |∑ y : ZMod p, h 0 y| ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq
      have hbox1 :
          (∑ x : ZMod p, ∑ u : Fin 1 → ZMod p,
            ∏ w : Fin 1 → Bool, g (x + ∑ j : Fin 1, if w j then u j else 0)) =
            (∑ x : ZMod p, g x) ^ 2 := by
        have h1 : ∀ x : ZMod p,
            (∑ u : Fin 1 → ZMod p,
              ∏ w : Fin 1 → Bool, g (x + ∑ j : Fin 1, if w j then u j else 0)) =
              g x * ∑ y : ZMod p, g y := by
          intro x
          rw [sum_fin_succ_zmod 0]
          have hinner : ∀ u₀ : ZMod p,
              (∑ u' : Fin 0 → ZMod p,
                ∏ w : Fin 1 → Bool,
                  g (x + ∑ j : Fin 1, if w j then Fin.cons u₀ u' j else 0)) =
                g x * g (x + u₀) := by
            intro u₀
            rw [Fintype.sum_unique]
            rw [prod_fin_succ_bool 0]
            rw [Fintype.prod_unique]
            simp
          simp_rw [hinner]
          rw [← Finset.mul_sum]
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft x) (fun u₀ => g (x + u₀)) g (fun _ => rfl)
        simp_rw [h1]
        rw [← Finset.sum_mul, sq]
      rw [hsum_factor, hbox1]
      have hexp1 : 2 ^ (1 + 1) - (1 + 1) = 2 := by norm_num
      rw [hexp1, pow_one, mul_pow]
      have hgx : (0 : ℝ) ≤ (∑ x : ZMod p, g x) ^ 2 := sq_nonneg _
      nlinarith
    | succ s =>
      let m := s + 1
      have hm : 1 ≤ m := Nat.succ_pos s
      let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin (m + 1), h i (x + c i * d)
      have hS_rew :
          S = ∑ y : ZMod p, h 0 y *
            (∑ d : ZMod p, g (y - c 0 * d) *
              ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)) := by
        dsimp only [S]
        rw [Finset.sum_comm]
        have hswap : ∀ d : ZMod p,
            (∑ x : ZMod p, g x * ∏ i : Fin (m + 1), h i (x + c i * d)) =
              ∑ y : ZMod p, h 0 y * (g (y - c 0 * d) *
                ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)) := by
          intro d
          refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ fun x => ?_
          rw [Fin.prod_univ_succ]
          change g x * (h 0 (x + c 0 * d) * ∏ i : Fin m, h i.succ (x + c i.succ * d)) =
            h 0 (x + c 0 * d) * (g (x + c 0 * d - c 0 * d) *
              ∏ i : Fin m, h i.succ (x + c 0 * d + (c i.succ - c 0) * d))
          have hsub1 : x + c 0 * d - c 0 * d = x := add_sub_cancel_right x (c 0 * d)
          have hsub2 : ∀ i : Fin m,
              x + c 0 * d + (c i.succ - c 0) * d = x + c i.succ * d := by
            intro i; ring
          simp only [hsub1, hsub2]
          ring
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      let B : ZMod p → ℝ := fun y =>
        ∑ d : ZMod p, g (y - c 0 * d) * ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)
      have hS_sq : S ^ 2 ≤ (p : ℝ) * ∑ y : ZMod p, (B y) ^ 2 := by
        rw [hS_rew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : ZMod p => h 0 y) B
        have hh0 : (∑ y : ZMod p, (h 0 y) ^ 2) ≤ (p : ℝ) := by
          calc
            ∑ y : ZMod p, (h 0 y) ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hy := hh_bd 0 y
              have hsq : |h 0 y| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
              simpa [sq_abs] using hsq
            _ = (p : ℝ) := by simp [ZMod.card]
        have hBnn : (0 : ℝ) ≤ ∑ y : ZMod p, (B y) ^ 2 :=
          Finset.sum_nonneg fun y _ => sq_nonneg _
        exact hcs.trans (mul_le_mul_of_nonneg_right hh0 hBnn)
      let g_t : ZMod p → ZMod p → ℝ := fun t x => g x * g (x - c 0 * t)
      let h_t : ZMod p → Fin m → ZMod p → ℝ := fun t i z =>
        h i.succ z * h i.succ (z + (c i.succ - c 0) * t)
      let A_t : ZMod p → ℝ := fun t =>
        ∑ x : ZMod p, ∑ d : ZMod p, g_t t x * ∏ i : Fin m, h_t t i (x + c i.succ * d)
      have hB_expand : (∑ y : ZMod p, (B y) ^ 2) = ∑ t : ZMod p, A_t t := by
        have hsq_exp : ∀ y : ZMod p, (B y) ^ 2 =
            ∑ d : ZMod p, ∑ t : ZMod p,
              (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                  h i.succ (y + (c i.succ - c 0) * (d + t))) := by
          intro y
          dsimp only [B]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addLeft d).symm _ _ fun d' => ?_
          simp only [Equiv.addLeft_symm_apply, Finset.prod_mul_distrib]
          ring
        simp_rw [hsq_exp]
        calc
          ∑ y : ZMod p, ∑ d : ZMod p, ∑ t : ZMod p,
              (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                  h i.succ (y + (c i.succ - c 0) * (d + t)))
              = ∑ d : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p,
                  (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                    ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                      h i.succ (y + (c i.succ - c 0) * (d + t))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ t : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
                g_t t x * ∏ i : Fin m, h_t t i (x + c i.succ * d) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
                refine Fintype.sum_equiv (Equiv.subRight (c 0 * d)) _ _ fun y => ?_
                change (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                    ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                      h i.succ (y + (c i.succ - c 0) * (d + t))) =
                  (g (y - c 0 * d) * g (y - c 0 * d - c 0 * t)) *
                    ∏ i : Fin m, (h i.succ (y - c 0 * d + c i.succ * d) *
                      h i.succ (y - c 0 * d + c i.succ * d + (c i.succ - c 0) * t))
                have e1 : y - c 0 * (d + t) = y - c 0 * d - c 0 * t := by ring
                have e2 : ∀ i : Fin m,
                    y + (c i.succ - c 0) * d = y - c 0 * d + c i.succ * d := by
                  intro i; ring
                have e3 : ∀ i : Fin m,
                    y + (c i.succ - c 0) * (d + t) =
                      y - c 0 * d + c i.succ * d + (c i.succ - c 0) * t := by
                  intro i; ring
                simp_rw [e1, e2, e3]
          _ = ∑ t : ZMod p, A_t t := by
                refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      have hS_pow : S ^ 2 ^ (m + 1) ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := by
        have h1 : S ^ 2 ≤ (p : ℝ) * ∑ t : ZMod p, A_t t := hB_expand ▸ hS_sq
        have h2 : (S ^ 2) ^ 2 ^ m ≤ ((p : ℝ) * ∑ t : ZMod p, A_t t) ^ 2 ^ m :=
          pow_le_pow_left₀ (sq_nonneg S) h1 (2 ^ m)
        have hjen := sum_pow_two_pow_le m A_t
        rw [ZMod.card] at hjen
        have hpm : (0 : ℝ) ≤ (p : ℝ) ^ 2 ^ m := by positivity
        have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
          have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
          omega
        calc
          S ^ 2 ^ (m + 1) = (S ^ 2) ^ 2 ^ m := by rw [← pow_mul, mul_comm, ← pow_succ]
          _ ≤ ((p : ℝ) * ∑ t : ZMod p, A_t t) ^ 2 ^ m := h2
          _ = (p : ℝ) ^ 2 ^ m * (∑ t : ZMod p, A_t t) ^ 2 ^ m := mul_pow _ _ _
          _ ≤ (p : ℝ) ^ 2 ^ m * ((p : ℝ) ^ (2 ^ m - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m) :=
                mul_le_mul_of_nonneg_left hjen hpm
          _ = (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := by
                rw [← mul_assoc, ← pow_add, hexp]
      have hIH_t : ∀ t : ZMod p,
          (A_t t) ^ 2 ^ m ≤
            (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
              ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
                ∏ w' : Fin m → Bool,
                  g_t t (x + ∑ j : Fin m, if w' j then u' j else 0) := by
        intro t
        apply ih hm (g_t t) (fun i => c i.succ)
        · intro i; exact hc_ne i.succ
        · intro i j hij; exact Fin.succ_injective _ (hc_inj hij)
        · intro i z
          dsimp only [h_t]
          rw [abs_mul]
          calc
            |h i.succ z| * |h i.succ (z + (c i.succ - c 0) * t)|
                ≤ 1 * 1 := mul_le_mul (hh_bd i.succ z)
                  (hh_bd i.succ _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      have hbox_comb :
          (∑ t : ZMod p, ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
            ∏ w' : Fin m → Bool,
              g_t t (x + ∑ j : Fin m, if w' j then u' j else 0)) =
            ∑ x : ZMod p, ∑ u : Fin (m + 1) → ZMod p,
              ∏ w : Fin (m + 1) → Bool,
                g (x + ∑ j : Fin (m + 1), if w j then u j else 0) := by
        have hnegc : -(c 0) ≠ 0 := neg_ne_zero.mpr (hc_ne 0)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_fin_succ_zmod m]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ (-(c 0)) hnegc) _ _ fun t => ?_
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [prod_fin_succ_bool m]
        refine Finset.prod_congr rfl fun w' _ => ?_
        have hmul_eq : (Equiv.mulLeft₀ (-(c 0)) hnegc) t = -(c 0) * t := rfl
        have hf :
            x + ∑ j : Fin (m + 1),
              (if (Fin.cons false w' : Fin (m + 1) → Bool) j
               then (Fin.cons (-(c 0) * t) u' : Fin (m + 1) → ZMod p) j else 0) =
              x + ∑ j : Fin m, if w' j then u' j else 0 := by
          rw [Fin.sum_univ_succ]
          simp
        have ht :
            x + ∑ j : Fin (m + 1),
              (if (Fin.cons true w' : Fin (m + 1) → Bool) j
               then (Fin.cons (-(c 0) * t) u' : Fin (m + 1) → ZMod p) j else 0) =
              x + (∑ j : Fin m, if w' j then u' j else 0) - c 0 * t := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ite_true]
          ring
        dsimp only [g_t]
        rw [hmul_eq, hf, ht]
      have hexp_tot : (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - (m + 1)) = 2 ^ (m + 2) - (m + 2) := by
        have hge : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have h2m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
        omega
      calc
        S ^ 2 ^ (m + 1)
            ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := hS_pow
        _ ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) *
              ∑ t : ZMod p, ((p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
                ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
                  ∏ w' : Fin m → Bool,
                    g_t t (x + ∑ j : Fin m, if w' j then u' j else 0)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hIH_t t) (by positivity)
        _ = (p : ℝ) ^ (2 ^ (m + 2) - (m + 2)) *
              ∑ x : ZMod p, ∑ u : Fin (m + 1) → ZMod p,
                ∏ w : Fin (m + 1) → Bool,
                  g (x + ∑ j : Fin (m + 1), if w j then u j else 0) := by
              rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, hexp_tot, hbox_comb]
lemma prod_sub_prod_fin (n : ℕ) (a b : Fin n → ℝ) :
    (∏ i : Fin n, b i) - (∏ i : Fin n, a i) =
      ∑ r : Fin n,
        ∏ i : Fin n, if i < r then a i else if i = r then b i - a i else b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hhead :
        (∏ i : Fin (n + 1),
          if i < 0 then a i else if i = 0 then b i - a i else b i) =
          (b 0 - a 0) * ∏ j : Fin n, b j.succ := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    have htail : ∀ r : Fin n,
        (∏ i : Fin (n + 1),
          if i < r.succ then a i else if i = r.succ then b i - a i else b i) =
          a 0 * ∏ j : Fin n,
            if j < r then a j.succ else if j = r then b j.succ - a j.succ else b j.succ := by
      intro r
      rw [Fin.prod_univ_succ]
      have h0 : (0 : Fin (n + 1)) < r.succ := Fin.succ_pos r
      simp only [h0, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [hhead]
    simp_rw [htail]
    rw [← Finset.mul_sum, ← ih (fun j => a j.succ) (fun j => b j.succ)]
    ring
lemma ap_count_diff {s p : ℕ} [Fact p.Prime] (hs1 : 1 ≤ s) (hkp : s + 1 ≤ p)
    (A : Finset (ZMod p)) :
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let ind : ZMod p → ℝ := fun x => if x ∈ A then (1 : ℝ) else 0
    let f : ZMod p → ℝ := fun x => ind x - α
    ((∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) -
        (p : ℝ) ^ 2 * α ^ (s + 1)) ^ 2 ^ s ≤
      (s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ w : Fin s → Bool, f (x + ∑ j : Fin s, if w j then h j else 0) := by
  intro α ind f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
    have h1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
    rw [ZMod.card] at h1
    exact_mod_cast h1
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hA_le_p
  have hind_bd : ∀ x, |ind x| ≤ 1 := by
    intro x; dsimp only [ind]; split_ifs <;> norm_num
  have hf_sum : ∑ x : ZMod p, f x = 0 := by
    dsimp only [f, ind]
    rw [Finset.sum_sub_distrib, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [α]
    field_simp
    ring
  have hcount_const :
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ _i : Fin (s + 1), α) = (p : ℝ) ^ 2 * α ^ (s + 1) := by
    simp [ZMod.card, sq, mul_assoc]
  let T : Fin (s + 1) → ℝ := fun r =>
    ∑ x : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (s + 1),
        if i < r then α
        else if i = r then f (x + (i.val : ZMod p) * d)
        else ind (x + (i.val : ZMod p) * d)
  have htele : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) -
      (p : ℝ) ^ 2 * α ^ (s + 1) = ∑ r : Fin (s + 1), T r := by
    rw [← hcount_const, ← Finset.sum_sub_distrib]
    have hinner : ∀ x : ZMod p,
        (∑ d : ZMod p, ∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) -
          (∑ d : ZMod p, ∏ _i : Fin (s + 1), α) =
          ∑ r : Fin (s + 1), ∑ d : ZMod p,
            ∏ i : Fin (s + 1),
              if i < r then α
              else if i = r then f (x + (i.val : ZMod p) * d)
              else ind (x + (i.val : ZMod p) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      trans ∑ d : ZMod p, ∑ r : Fin (s + 1),
          ∏ i : Fin (s + 1),
            if i < r then α
            else if i = r then f (x + (i.val : ZMod p) * d)
            else ind (x + (i.val : ZMod p) * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        exact prod_sub_prod_fin (s + 1) (fun _ => α) (fun i => ind (x + (i.val : ZMod p) * d))
      · exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  have hT_last : T (Fin.last s) = 0 := by
    dsimp only [T]
    have hprod : ∀ x d : ZMod p,
        (∏ i : Fin (s + 1),
          if i < Fin.last s then α
          else if i = Fin.last s then f (x + (i.val : ZMod p) * d)
          else ind (x + (i.val : ZMod p) * d)) =
          f (x + ((Fin.last s).val : ZMod p) * d) * α ^ s := by
      intro x d
      rw [Fin.prod_univ_castSucc]
      have hlt : ∀ j : Fin s, j.castSucc < Fin.last s := fun j => Fin.castSucc_lt_last j
      simp [hlt, mul_comm]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← Finset.sum_mul]
    have hshift :
        (∑ x : ZMod p, f (x + ((Fin.last s).val : ZMod p) * d)) = ∑ y : ZMod p, f y :=
      Fintype.sum_equiv (Equiv.addRight (((Fin.last s).val : ZMod p) * d)) _ _ fun _ => rfl
    rw [hshift, hf_sum, zero_mul]
  let Box : ℝ :=
    ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
      ∏ w : Fin s → Bool, f (x + ∑ j : Fin s, if w j then h j else 0)
  have hT_bound : ∀ r : Fin (s + 1),
      (T r) ^ 2 ^ s ≤ (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box := by
    intro r
    let c : Fin s → ZMod p := fun j =>
      ((r.succAbove j).val : ZMod p) - (r.val : ZMod p)
    have hc_ne : ∀ j : Fin s, c j ≠ 0 := by
      intro j h0
      have heq : (((r.succAbove j).val : ℕ) : ZMod p) = ((r.val : ℕ) : ZMod p) :=
        sub_eq_zero.mp h0
      have hlt1 : (r.succAbove j).val < p := by have := (r.succAbove j).isLt; omega
      have hlt2 : r.val < p := by have := r.isLt; omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Fin.succAbove_ne r j (Fin.ext hval)
    have hc_inj : Function.Injective c := by
      intro j₁ j₂ h12
      have heq : (((r.succAbove j₁).val : ℕ) : ZMod p) = (((r.succAbove j₂).val : ℕ) : ZMod p) := by
        linear_combination h12
      have hlt1 : (r.succAbove j₁).val < p := by have := (r.succAbove j₁).isLt; omega
      have hlt2 : (r.succAbove j₂).val < p := by have := (r.succAbove j₂).isLt; omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Fin.succAbove_right_injective (Fin.ext hval)
    let h : Fin s → ZMod p → ℝ := fun j z =>
      if r.succAbove j < r then α else ind z
    have hh_bd : ∀ j z, |h j z| ≤ 1 := by
      intro j z
      dsimp only [h]
      split_ifs
      · rwa [abs_of_nonneg hα0]
      · exact hind_bd z
    have hT_rew :
        T r = ∑ x : ZMod p, ∑ d : ZMod p, f x * ∏ j : Fin s, h j (x + c j * d) := by
      dsimp only [T]
      rw [Finset.sum_comm]
      trans ∑ d : ZMod p, ∑ x : ZMod p, f x * ∏ j : Fin s, h j (x + c j * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        refine Fintype.sum_equiv (Equiv.addRight ((r.val : ZMod p) * d)) _ _ fun x => ?_
        change (∏ i : Fin (s + 1),
            if i < r then α
            else if i = r then f (x + (i.val : ZMod p) * d)
            else ind (x + (i.val : ZMod p) * d)) =
          f (x + (r.val : ZMod p) * d) * ∏ j : Fin s, h j ((x + (r.val : ZMod p) * d) + c j * d)
        rw [Fin.prod_univ_succAbove _ r]
        have hr_lt : ¬ (r < r) := lt_irrefl r
        simp only [hr_lt, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : r.succAbove j ≠ r := Fin.succAbove_ne r j
        dsimp only [h, c]
        by_cases hlt : r.succAbove j < r
        · simp [hlt]
        · simp only [hlt, hne, ↓reduceIte]
          congr 1
          ring
      · exact Finset.sum_comm
    exact hT_rew ▸ gvn_unnorm s hs1 f c hc_ne hc_inj h hh_bd
  have hsplit : ∑ r : Fin (s + 1), T r = (∑ j : Fin s, T j.castSucc) + T (Fin.last s) :=
    Fin.sum_univ_castSucc T
  rw [hT_last, add_zero] at hsplit
  rw [htele, hsplit]
  have hjen := sum_pow_two_pow_le s (fun j : Fin s => T j.castSucc)
  rw [Fintype.card_fin] at hjen
  have hsum_le :
      (∑ j : Fin s, (T j.castSucc) ^ 2 ^ s) ≤
        (s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) := by
    calc
      ∑ j : Fin s, (T j.castSucc) ^ 2 ^ s
          ≤ ∑ _j : Fin s, ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) :=
            Finset.sum_le_sum fun j _ => hT_bound j.castSucc
      _ = (s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) := by simp
  have hs_exp : (s : ℝ) ^ (2 ^ s - 1) * (s : ℝ) = (s : ℝ) ^ 2 ^ s := by
    have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [← pow_succ, Nat.sub_add_cancel h2s]
  calc
    (∑ j : Fin s, T j.castSucc) ^ 2 ^ s
        ≤ (s : ℝ) ^ (2 ^ s - 1) * ∑ j : Fin s, (T j.castSucc) ^ 2 ^ s := hjen
    _ ≤ (s : ℝ) ^ (2 ^ s - 1) *
          ((s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box := by
          rw [← mul_assoc, ← mul_assoc, hs_exp]
end Helpers
lemma box3 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    (∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ w : Fin 3 → Bool,
        f (x + ∑ j : Fin 3, if w j then h j else 0)) =
      ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
        f x * f (x + u1) * f (x + u2) * f (x + u3) *
          f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_fin_succ_zmod]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ_zmod]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ_zmod]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  rw [prod_fin_succ_bool, prod_fin_succ_bool, prod_fin_succ_bool, Fintype.prod_unique]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_zero,
    if_true, if_false, Bool.false_eq_true, add_zero, zero_add, add_assoc]
  ring
end OMA.S34b
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H1 := by
  intro p _ hp5 E α ind f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have h : ((∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (3 + 1), ind (x + (i.val : ZMod p) * d)) -
        (p : ℝ) ^ 2 * α ^ (3 + 1)) ^ 2 ^ 3 ≤
      ((3 : ℕ) : ℝ) ^ 2 ^ 3 * (p : ℝ) ^ (2 ^ (3 + 1) - (3 + 1)) *
        ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p,
          ∏ w : Fin 3 → Bool, f (x + ∑ j : Fin 3, if w j then h j else 0) :=
    OMA.S34b.ap_count_diff (s := 3) (p := p) (by norm_num) (by omega) E
  have hprod : ∀ x d : ZMod p, (∏ i : Fin (3 + 1), ind (x + (i.val : ZMod p) * d)) =
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
    intro x d
    rw [Fin.prod_univ_four]
    simp
  simp only [hprod] at h
  have h' : ((∑ x : ZMod p, ∑ d : ZMod p,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (p : ℝ) ^ 2 * α ^ 4) ^ 8 ≤
      (6561 : ℝ) * (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ w : Fin 3 → Bool,
          f (x + ∑ j : Fin 3, if w j then h j else 0) := by
    norm_num at h
    exact h
  rw [OMA.S34b.box3 f] at h'
  have hmul : α ^ 4 * (p : ℝ) ^ 2 = (p : ℝ) ^ 2 * α ^ 4 := mul_comm _ _
  rw [hmul]
  refine le_trans h' ?_
  have hB : 0 ≤ (6561 : ℝ) * (p : ℝ) ^ 12 *
      ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
        f x * f (x + u1) * f (x + u2) * f (x + u3) *
          f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) :=
    le_trans (Even.pow_nonneg (by decide) _) h'
  have hc : (0 : ℝ) < (6561 : ℝ) * (p : ℝ) ^ 12 := by positivity
  have hBox := nonneg_of_mul_nonneg_right hB hc
  refine mul_le_mul_of_nonneg_right ?_ hBox
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_num
