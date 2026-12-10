import OMAStatements.S_mo_370703

open OMA.S_mo_370703
open Equiv Function

namespace OMA.P_mo_370703

abbrev P := Equiv.Perm Tuple

lemma pow_update (f : P) (i : ℕ) (c : Tuple → ℤ)
    (hf : ∀ v, f v = update v i (v i + c v))
    (hc : ∀ v a, c (update v i a) = c v) (z : ℤ) (v : Tuple) :
    (f ^ z) v = update v i (v i + z * c v) := by
  induction z using Int.induction_on generalizing v with
  | zero => simp
  | succ z ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hf]
    simp [hc, add_mul, Function.update_idem]
    ring_nf
  | pred z ih =>
    apply f.injective
    have he : f * f ^ (-(z : ℤ) - 1) = f ^ (-(z : ℤ)) := by
      calc
        _ = f ^ (1 : ℤ) * f ^ (-(z : ℤ) - 1) := by simp
        _ = f ^ ((1 : ℤ) + (-(z : ℤ) - 1)) := by rw [zpow_add]
        _ = _ := by congr 1; omega
    change (f * f ^ (-(z : ℤ) - 1)) v = _
    rw [he, ih, hf]
    simp [hc, Function.update_idem, sub_mul]
    ring_nf

lemma base_apply (v : Tuple) : expo succ v = update v 1 (v 1 + v 0) := by
  funext n
  have hp := pow_update succ 0 (fun _ => 1) (fun _ => rfl) (fun _ _ => rfl)
  rcases n with _ | n
  · simp [expo, update_of_ne]
  · simp [expo, hp, update_apply]

def conj (σ : Equiv.Perm ℕ) (f : P) : P := reorder σ * f * (reorder σ)⁻¹

lemma conj_apply (σ : Equiv.Perm ℕ) (f : P) (v : Tuple) (n : ℕ) :
    conj σ f v n = f (fun k => v (σ k)) (σ.symm n) := rfl

lemma swap_finite (i j : ℕ) : {n : ℕ | swap i j n ≠ n}.Finite := by
  apply (Set.finite_singleton j |>.insert i).subset
  intro n hn
  simpa using eq_or_eq_of_swap_apply_ne_self hn

def shift (i : ℕ) : P := conj (swap 0 i) succ

lemma shift_mem (i : ℕ) : InR (shift i) := InR.perm _ (swap_finite _ _) InR.succ

lemma shift_apply (i : ℕ) (v : Tuple) (n : ℕ) :
    shift i v n = if n = i then v i + 1 else v n := by
  rw [shift, conj_apply]
  change update (fun k => v (swap 0 i k)) 0 (v (swap 0 i 0) + 1) _ = _
  simp [update_apply, Equiv.symm_apply_eq]
  by_cases hn : n = i
  · simp [hn]
  · have hne : swap 0 i n ≠ 0 := fun he =>
      hn ((swap 0 i).injective (he.trans (swap_apply_right 0 i).symm))
    simp [hn, hne]

def sigma (i j : ℕ) : Equiv.Perm ℕ :=
  (swap 0 i).trans (swap (swap 0 i 1) j)

lemma sigma_zero (i j : ℕ) (h : i ≠ j) : sigma i j 0 = i := by
  have hh : swap 0 i 1 ≠ i := by
    intro he
    have := (swap 0 i).injective (he.trans (swap_apply_left 0 i).symm)
    omega
  simp [sigma, swap_apply_of_ne_of_ne hh.symm h]

lemma sigma_one (i j : ℕ) : sigma i j 1 = j := by simp [sigma]

lemma sigma_finite (i j : ℕ) : {n : ℕ | sigma i j n ≠ n}.Finite := by
  apply ((swap_finite 0 i).union (swap_finite (swap 0 i 1) j)).subset
  intro n hn
  by_contra h
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
  exact hn (by simp [sigma, h.1, h.2])

def shear (i j : ℕ) : P := conj (sigma i j) (expo succ)

lemma shear_mem (i j : ℕ) : InR (shear i j) :=
  InR.perm _ (sigma_finite _ _) (InR.expo InR.succ)

lemma shear_apply (i j : ℕ) (h : i ≠ j) (v : Tuple) :
    shear i j v = update v j (v j + v i) := by
  funext n
  rw [shear, conj_apply, base_apply]
  simp [update_apply, Equiv.symm_apply_eq, sigma_zero _ _ h, sigma_one]

lemma neg_shear_apply (i j : ℕ) (h : i ≠ j) (v : Tuple) :
    (shear i j)⁻¹ v = update v j (v j - v i) := by
  apply (shear i j).injective
  change (shear i j) ((shear i j).symm v) = _
  rw [Equiv.apply_symm_apply, shear_apply _ _ h]
  simp [update_of_ne h, Function.update_idem]

def rot (i j : ℕ) : P := shear i j * (shear j i)⁻¹ * shear i j

lemma rot_mem (i j : ℕ) : InR (rot i j) :=
  InR.mul (InR.mul (shear_mem _ _) (InR.inv (shear_mem _ _))) (shear_mem _ _)

lemma rot_apply (i j : ℕ) (h : i ≠ j) (v : Tuple) (n : ℕ) :
    rot i j v n = if n = i then -v j else if n = j then v i else v n := by
  simp only [rot, Equiv.Perm.mul_apply, shear_apply _ _ h, neg_shear_apply _ _ h.symm, update_apply]
  by_cases he : n = i <;> by_cases he' : n = j <;>
    simp_all [h, h.symm] <;> ring

def counter : P := shift 2 * rot 2 3 * rot 2 3 * shear 2 1

lemma counter_mem : InR counter :=
  InR.mul (InR.mul (InR.mul (shift_mem _) (rot_mem _ _)) (rot_mem _ _)) (shear_mem _ _)

lemma counter_apply (v : Tuple) (k : ℕ) :
    counter v k = if k = 1 then v 1 + v 2 else if k = 2 then 1 - v 2
      else if k = 3 then -v 3 else v k := by
  simp [counter, shift_apply, rot_apply _ _ (by decide : (2 : ℕ) ≠ 3),
    shear_apply _ _ (by decide : (2 : ℕ) ≠ 1), update_apply]
  by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;>
    simp_all <;> omega

lemma counter_pow (n : ℕ) (v : Tuple) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) (k : ℕ) :
    (counter ^ n) v k =
      if k = 1 then (n : ℤ) / 2 else if k = 2 then (n : ℤ) % 2 else if k = 3 then 0 else v k := by
  induction n generalizing k with
  | zero =>
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> by_cases hk3 : k = 3 <;> simp_all
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, counter_apply]
    simp only [ih, Nat.cast_succ]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> by_cases hk3 : k = 3 <;> simp_all <;> omega


def E : P := expo counter

lemma E_apply (v : Tuple) (h : 0 ≤ v 0) (h2 : v 2 = 0) (h3 : v 3 = 0) (h4 : v 4 = 0) (k : ℕ) :
    E v k = if k = 2 then v 0 / 2 else if k = 3 then v 0 % 2 else if k = 4 then 0 else v k := by
  rcases k with _ | k
  · simp [E, expo]
  · have hh : ((v 0).toNat : ℤ) = v 0 := Int.toNat_of_nonneg h
    change (counter ^ v 0) (fun j => v (j+1)) k = _
    rw [← hh, zpow_natCast, counter_pow _ _ h2 h3 h4, hh]
    by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> by_cases hk3 : k = 3 <;> simp_all <;> omega

def F : P :=
  rot 0 1 * E⁻¹ * (shear 2 1)⁻¹ * E * shear 1 0 * shear 1 0

lemma F_mem : InR F :=
  InR.mul (InR.mul (InR.mul (InR.mul (InR.mul (rot_mem _ _) (InR.inv (InR.expo counter_mem)))
    (InR.inv (shear_mem _ _))) (InR.expo counter_mem)) (shear_mem _ _)) (shear_mem _ _)

lemma F_apply (v : Tuple) (ha : 0 ≤ v 0) (hb : 0 ≤ v 1)
    (h2 : v 2 = 0) (h3 : v 3 = 0) (h4 : v 4 = 0) (k : ℕ) :
    F v k = if k = 0 then v 0 / 2 else if k = 1 then v 0 + 2 * v 1 else v k := by
  let u := shear 1 0 (shear 1 0 v)
  have hu (j : ℕ) : u j = if j = 0 then v 0 + 2 * v 1 else v j := by
    simp [u, shear_apply _ _ (by decide : (1 : ℕ) ≠ 0), update_apply]
    by_cases hj : j = 0
    · subst j; simp <;> ring
    · simp [hj]
  let w := update u 1 (u 1 - u 0 / 2)
  have eu (j : ℕ) := E_apply u (by simp [hu]; omega) (by simp [hu,h2])
      (by simp [hu,h3]) (by simp [hu,h4]) j
  have ew (j : ℕ) := E_apply w (by simp [w,hu,update_apply]; omega)
      (by simp [w,hu,update_apply,h2]) (by simp [w,hu,update_apply,h3])
      (by simp [w,hu,update_apply,h4]) j
  have hc : (shear 2 1)⁻¹ (E u) = E w := by
    funext j
    rw [neg_shear_apply _ _ (by decide : (2 : ℕ) ≠ 1), update_apply, eu, eu, eu, ew]
    by_cases hj1 : j = 1 <;> by_cases hj2 : j = 2 <;> by_cases hj3 : j = 3 <;> by_cases hj4 : j = 4 <;>
      simp_all [w, update_apply]
  change rot 0 1 (E⁻¹ ((shear 2 1)⁻¹ (E u))) k = _
  rw [hc, show E⁻¹ (E w) = w from E.symm_apply_apply w, rot_apply _ _ (by decide : (0 : ℕ) ≠ 1)]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;>
    simp_all [w, update_apply, hu] <;> omega

lemma F_pow (n : ℕ) (v : Tuple) (h0 : v 0 = 1) (h1 : 0 ≤ v 1)
    (h2 : v 2 = 0) (h3 : v 3 = 0) (h4 : v 4 = 0) :
    (F ^ n) v 0 = (if n = 0 then 1 else 0) ∧
    0 ≤ (F ^ n) v 1 ∧ ∀ k, 2 ≤ k → (F ^ n) v k = v k := by
  induction n with
  | zero => simp [h0,h1]
  | succ n ih =>
    rcases ih with ⟨e0,e1,er⟩
    have hh := F_apply ((F ^ n) v) (by rw [e0]; split <;> omega) e1
      (by rw [er 2 (by decide), h2]) (by rw [er 3 (by decide), h3]) (by rw [er 4 (by decide), h4])
    simp only [pow_succ', Equiv.Perm.mul_apply, hh, Nat.succ_ne_zero, if_false, if_true, e0]
    refine ⟨?_, ?_, ?_⟩
    · split <;> norm_num
    · split <;> omega
    · intro k hk
      rw [if_neg (by omega), if_neg (by omega), er k hk]

def init : P := shift 1 * (shear 0 1)⁻¹ * expo (shear 0 5) * shear 0 1

lemma init_mem : InR init :=
  InR.mul (InR.mul (InR.mul (shift_mem _) (InR.inv (shear_mem _ _)))
      (InR.expo (shear_mem _ _))) (shear_mem _ _)

lemma expo_shear (v : Tuple) (k : ℕ) :
    expo (shear 0 5) v k = if k = 6 then v 6 + v 0 * v 1 else v k := by
  have hp := pow_update (shear 0 5) 5 (fun w => w 0)
    (shear_apply _ _ (by decide : (0 : ℕ) ≠ 5)) (by intro w a; simp)
  rcases k with _ | k
  · simp [expo]
  · simp [expo, hp, update_apply]

lemma init_apply (z : ℤ) (k : ℕ) :
    init (zeroInput z) k = if k = 0 then z else if k = 1 then 1 else if k = 6 then z*z else 0 := by
  simp only [init, Equiv.Perm.mul_apply, shift_apply, neg_shear_apply _ _ (by decide : (0 : ℕ) ≠ 1),
    expo_shear, shear_apply _ _ (by decide : (0 : ℕ) ≠ 1), update_apply, zeroInput]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;> by_cases hk6 : k = 6 <;> simp_all

end OMA.P_mo_370703

open OMA.P_mo_370703

theorem OMA.solution : type_of% @OMA.S_mo_370703.main := by
  refine ⟨OMA.P_mo_370703.conj (swap 0 6) (expo F) * init,
    InR.mul (InR.perm _ (swap_finite _ _) (InR.expo F_mem)) init_mem, ?_⟩
  intro z
  let v : Tuple := fun j => init (zeroInput z) (swap 0 6 (j+1))
  have hv : ∀ j, v j = if j = 0 then 1 else if j = 5 then z else 0 := by
    intro j
    simp [v, init_apply, swap_apply_def]
    by_cases h : j = 0 <;> by_cases h' : j = 5 <;> simp_all <;> omega
  have hp := F_pow (z*z).toNat v (by simp [hv]) (by simp [hv])
    (by simp [hv]) (by simp [hv]) (by simp [hv])
  have hh : ((z*z).toNat : ℤ) = z*z := Int.toNat_of_nonneg (mul_self_nonneg _)
  simp only [Equiv.Perm.mul_apply, OMA.P_mo_370703.conj_apply]
  change (F ^ init (zeroInput z) 6) v 5 = z ∧ (F ^ init (zeroInput z) 6) v 0 = _
  rw [init_apply]
  simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, if_false, if_true]
  rw [← hh, zpow_natCast]
  constructor
  · exact (hp.2.2 5 (by decide)).trans (by simp [hv])
  · rw [hp.1]
    have hz : (z*z).toNat = 0 ↔ z = 0 := by
      constructor
      · intro h
        rw [h] at hh
        simp at hh
        exact hh
      · rintro rfl; simp
    simp [hz]
