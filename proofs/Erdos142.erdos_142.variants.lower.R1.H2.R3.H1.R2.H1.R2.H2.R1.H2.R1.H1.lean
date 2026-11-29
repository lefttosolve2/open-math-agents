import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H2.R1
-- Credit: @joffewilliam
-- Generalised von Neumann inequality by induction on the number of linear forms (translate one
-- form to the identity, Cauchy-Schwarz, then difference the remaining factors), followed by a
-- telescoping expansion of the progression count of the set around the count of its density.

namespace OMA.ScoutGvN

variable {p : ℕ} [NeZero p]

noncomputable def avg (g : ZMod p → ℝ) : ℝ := (∑ x, g x) / (p : ℝ)

theorem pos_p : (0 : ℝ) < p := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)

theorem avg_const (a : ℝ) : avg (fun _ : ZMod p => a) = a := by
  have h : (p : ℝ) ≠ 0 := (pos_p (p := p)).ne'
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

theorem avg_comm (F : ZMod p → ZMod p → ℝ) :
    avg (fun x => avg (fun y => F x y)) = avg (fun y => avg (fun x => F x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]

theorem avg_shift (g : ZMod p → ℝ) (a : ZMod p) : avg (fun x => g (x + a)) = avg g := by
  unfold avg
  congr 1
  exact Equiv.sum_comp (Equiv.addRight a) g

theorem avg_mul_left (c : ℝ) (g : ZMod p → ℝ) : avg (fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_mul_right (c : ℝ) (g : ZMod p → ℝ) : avg (fun x => g x * c) = avg g * c := by
  unfold avg
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem avg_sub (g h : ZMod p → ℝ) : avg (fun x => g x - h x) = avg g - avg h := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_le (g h : ZMod p → ℝ) (H : ∀ x, g x ≤ h x) : avg g ≤ avg h := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => H x) (Nat.cast_nonneg p)

theorem avg_sq (g : ZMod p → ℝ) : avg g ^ 2 ≤ avg (fun x => g x ^ 2) := by
  have hp : (0 : ℝ) < p := pos_p
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := g)
  rw [Finset.card_univ, ZMod.card] at h
  unfold avg
  rw [div_pow, div_le_div_iff₀ (pow_pos hp 2) hp]
  calc (∑ x, g x) ^ 2 * (p : ℝ) ≤ ((p : ℝ) * ∑ x, g x ^ 2) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right h hp.le
    _ = (∑ x, g x ^ 2) * (p : ℝ) ^ 2 := by ring

theorem avg_pow (s : ℕ) : ∀ g : ZMod p → ℝ, avg g ^ (2 ^ s) ≤ avg (fun x => g x ^ (2 ^ s)) := by
  induction s with
  | zero =>
    intro g
    simp
  | succ n ih =>
    intro g
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    rw [e, pow_mul]
    calc (avg g ^ 2) ^ (2 ^ n) ≤ (avg (fun x => g x ^ 2)) ^ (2 ^ n) :=
          pow_le_pow_left₀ (sq_nonneg _) (avg_sq g) _
      _ ≤ avg (fun x => (g x ^ 2) ^ (2 ^ n)) := ih _
      _ = avg (fun x => g x ^ (2 * 2 ^ n)) := by simp only [pow_mul]

def dif (a : ZMod p) (g : ZMod p → ℝ) : ZMod p → ℝ := fun y => g y * g (y + a)

noncomputable def gow : ℕ → (ZMod p → ℝ) → ℝ
  | 0, g => avg g
  | s + 1, g => avg (fun a => gow s (dif a g))

def term {m : ℕ} (c : Fin m → ZMod p) (f : Fin m → ZMod p → ℝ) (x d : ZMod p) : ℝ :=
  ∏ i, f i (x + c i * d)

noncomputable def form {m : ℕ} (c : Fin m → ZMod p) (f : Fin m → ZMod p → ℝ) : ℝ :=
  avg (fun x => avg (fun d => term c f x d))

theorem avg_scale [Fact p.Prime] (g : ZMod p → ℝ) (a : ZMod p) (ha : a ≠ 0) :
    avg (fun h => g (a * h)) = avg g := by
  unfold avg
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft₀ a ha) g

theorem von_neumann [Fact p.Prime] (s : ℕ) :
    ∀ c : Fin (s + 1) → ZMod p, Function.Injective c →
      ∀ f : Fin (s + 1) → ZMod p → ℝ, (∀ i x, |f i x| ≤ 1) →
        ∀ j, form c f ^ (2 ^ s) ≤ gow s (f j) := by
  induction s with
  | zero =>
    intro c _ f _ j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    have e : form c f = avg (f 0) := by
      unfold form term
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rw [avg_comm]
      have h : ∀ d : ZMod p, avg (fun x => f 0 (x + c 0 * d)) = avg (f 0) :=
        fun d => avg_shift (f 0) (c 0 * d)
      simp only [h, avg_const]
    rw [pow_zero, pow_one, e]
    exact le_of_eq (by rw [gow])
  | succ n ih =>
    intro c hc f hf j
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n + 2), i0 ≠ j := exists_ne j
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hi0)
    obtain ⟨c', hc'def⟩ : ∃ c' : Fin (n + 1) → ZMod p,
        c' = fun i => c (i0.succAbove i) - c i0 := ⟨_, rfl⟩
    obtain ⟨f', hf'def⟩ : ∃ f' : Fin (n + 1) → ZMod p → ℝ,
        f' = fun i => f (i0.succAbove i) := ⟨_, rfl⟩
    have hf' : ∀ i x, |f' i x| ≤ 1 := by
      intro i x
      rw [hf'def]
      exact hf _ _
    have hc' : Function.Injective c' := by
      intro a b h
      rw [hc'def] at h
      exact Fin.succAbove_right_injective (hc (sub_left_inj.1 h))
    have hform : form c f = avg (fun x => f i0 x * avg (term c' f' x)) := by
      have step : ∀ d : ZMod p, avg (fun x => term c f x d)
          = avg (fun x => ∏ i, f i (x + (c i - c i0) * d)) := by
        intro d
        refine (avg_shift (fun x => term c f x d) (-(c i0 * d))).symm.trans ?_
        congr 1
        funext x
        unfold term
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        ring
      unfold form
      calc avg (fun x => avg (fun d => term c f x d))
          = avg (fun d => avg (fun x => term c f x d)) := avg_comm _
        _ = avg (fun d => avg (fun x => ∏ i, f i (x + (c i - c i0) * d))) := by
            congr 1
            funext d
            exact step d
        _ = avg (fun x => avg (fun d => ∏ i, f i (x + (c i - c i0) * d))) :=
            avg_comm (fun d x => ∏ i, f i (x + (c i - c i0) * d))
        _ = avg (fun x => f i0 x * avg (term c' f' x)) := by
            congr 1
            funext x
            rw [← avg_mul_left]
            congr 1
            funext d
            rw [Fin.prod_univ_succAbove _ i0, sub_self, zero_mul, add_zero]
            unfold term
            rw [hc'def, hf'def]
    have h1 : form c f ^ 2 ≤ avg (fun x => avg (term c' f' x) ^ 2) := by
      rw [hform]
      refine (avg_sq _).trans (avg_le _ _ fun x => ?_)
      rw [mul_pow]
      have : f i0 x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hf i0 x)
      exact mul_le_of_le_one_left (sq_nonneg _) this
    have hsq : ∀ x, avg (term c' f' x) ^ 2
        = avg (fun d => avg (fun h => term c' (fun i => dif (c' i * h) (f' i)) x d)) := by
      intro x
      rw [sq, ← avg_mul_right]
      congr 1
      funext d
      rw [← avg_shift (term c' f' x) d, ← avg_mul_left]
      congr 1
      funext h
      unfold term dif
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show x + c' i * (h + d) = x + c' i * d + c' i * h by ring]
    have h2 : avg (fun x => avg (term c' f' x) ^ 2)
        = avg (fun h => form c' (fun i => dif (c' i * h) (f' i))) := by
      unfold form
      calc avg (fun x => avg (term c' f' x) ^ 2)
          = avg (fun x => avg (fun d => avg (fun h =>
              term c' (fun i => dif (c' i * h) (f' i)) x d))) := by
            congr 1
            funext x
            exact hsq x
        _ = avg (fun x => avg (fun h => avg (fun d =>
              term c' (fun i => dif (c' i * h) (f' i)) x d))) := by
            congr 1
            funext x
            exact avg_comm (fun d h => term c' (fun i => dif (c' i * h) (f' i)) x d)
        _ = avg (fun h => avg (fun x => avg (fun d =>
              term c' (fun i => dif (c' i * h) (f' i)) x d))) :=
            avg_comm (fun x h => avg (fun d => term c' (fun i => dif (c' i * h) (f' i)) x d))
    have hbound : ∀ h, form c' (fun i => dif (c' i * h) (f' i)) ^ (2 ^ n)
        ≤ gow n (dif (c' j' * h) (f j)) := by
      intro h
      have hbd : ∀ i x, |dif (c' i * h) (f' i) x| ≤ 1 := by
        intro i x
        show |f' i x * f' i (x + c' i * h)| ≤ 1
        rw [abs_mul]
        exact mul_le_one₀ (hf' _ _) (abs_nonneg _) (hf' _ _)
      have this : form c' (fun i => dif (c' i * h) (f' i)) ^ (2 ^ n)
          ≤ gow n (dif (c' j' * h) (f' j')) := ih c' hc' _ hbd j'
      have e : f' j' = f j := by
        rw [hf'def]
        show f (i0.succAbove j') = f j
        rw [hj']
      rwa [e] at this
    have hne : c' j' ≠ 0 := by
      have e : c' j' = c j - c i0 := by
        rw [hc'def]
        show c (i0.succAbove j') - c i0 = c j - c i0
        rw [hj']
      rw [e]
      exact sub_ne_zero.2 (fun h => hi0 (hc h).symm)
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    rw [e2, pow_mul]
    calc (form c f ^ 2) ^ (2 ^ n)
        ≤ (avg (fun x => avg (term c' f' x) ^ 2)) ^ (2 ^ n) :=
          pow_le_pow_left₀ (sq_nonneg _) h1 _
      _ = (avg (fun h => form c' (fun i => dif (c' i * h) (f' i)))) ^ (2 ^ n) := by rw [h2]
      _ ≤ avg (fun h => form c' (fun i => dif (c' i * h) (f' i)) ^ (2 ^ n)) := avg_pow n _
      _ ≤ avg (fun h => gow n (dif (c' j' * h) (f j))) := avg_le _ _ hbound
      _ = avg (fun a => gow n (dif a (f j))) :=
          avg_scale (fun a => gow n (dif a (f j))) (c' j') hne
      _ = gow (n + 1) (f j) := by rw [gow]

theorem gow_eq (s : ℕ) : ∀ g : ZMod p → ℝ,
    gow s g = (∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
      g (x + ∑ j : Fin s, if ω j then h j else 0)) / (p : ℝ) ^ (s + 1) := by
  induction s with
  | zero =>
    intro g
    rw [gow]
    unfold avg
    rw [pow_one]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Fintype.sum_unique, Fintype.prod_unique]
  | succ n ih =>
    intro g
    have key : ∀ x : ZMod p,
        (∑ h : Fin (n + 1) → ZMod p, ∏ ω : Fin (n + 1) → Bool,
          g (x + ∑ j : Fin (n + 1), if ω j then h j else 0))
        = ∑ a : ZMod p, ∑ h : Fin n → ZMod p, ∏ ω : Fin n → Bool,
          dif a g (x + ∑ j : Fin n, if ω j then h j else 0) := by
      intro x
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod p)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => ?_
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).prod_comp, Fintype.prod_prod_type,
        Fintype.prod_bool, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true,
        Bool.false_eq_true, if_false, zero_add]
      rw [show x + (a + ∑ j : Fin n, if ω j then h j else 0)
        = (x + ∑ j : Fin n, if ω j then h j else 0) + a by abel, mul_comm]
      rfl
    rw [gow]
    unfold avg
    simp only [ih]
    rw [← Finset.sum_div, div_div, ← pow_succ]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (key x).symm

def ind (E : Finset (ZMod p)) (y : ZMod p) : ℝ := if y ∈ E then 1 else 0

def slope (p m : ℕ) : Fin m → ZMod p := fun i => ((i : ℕ) : ZMod p)

def mixM {m : ℕ} (u : ZMod p → ℝ) (δ : ℝ) (t : ℕ) : Fin m → ZMod p → ℝ :=
  fun i y => if (i : ℕ) < t then u y else δ

def mixF {m : ℕ} (u : ZMod p → ℝ) (δ : ℝ) (t : ℕ) : Fin m → ZMod p → ℝ :=
  fun i y => if (i : ℕ) < t then u y else if (i : ℕ) = t then u y - δ else δ

theorem large_norm [Fact p.Prime] (s : ℕ) (hs : s ≠ 0) (hsp : s + 1 ≤ p) (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < s + 1 → a + (i : ZMod p) * d ∈ E)
    (δ : ℝ) (hδ : (E.card : ℝ) / (p : ℝ) = δ) (hbig : 2 ≤ δ ^ s * (p : ℝ)) :
    (δ ^ (s + 1) / (2 * ((s + 1 : ℕ) : ℝ))) ^ (2 ^ s) ≤ gow s (fun y => ind E y - δ) := by
  have hpR : (0 : ℝ) < p := pos_p
  have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
  have hk0 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero s)
  have hsum : ∑ y, ind E y = δ * (p : ℝ) := by
    have h : ∑ y, ind E y = (E.card : ℝ) := by
      simp [ind, Finset.sum_ite_mem]
    rw [h, ← hδ]
    field_simp
  have hδ0 : 0 ≤ δ := by
    rw [← hδ]
    positivity
  have hδ1 : δ ≤ 1 := by
    rw [← hδ, div_le_one hpR]
    exact_mod_cast le_trans (Finset.card_le_univ E) (ZMod.card p).le
  have hc : Function.Injective (slope p (s + 1)) := by
    intro a b h
    have h' := congrArg ZMod.val h
    unfold slope at h'
    rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.2 hsp),
      ZMod.val_cast_of_lt (lt_of_lt_of_le b.2 hsp)] at h'
    exact Fin.ext h'
  have hstep : ∀ t < s + 1,
      form (slope p (s + 1)) (mixM (ind E) δ (t + 1)) - form (slope p (s + 1)) (mixM (ind E) δ t)
        = form (slope p (s + 1)) (mixF (ind E) δ t) := by
    intro t ht
    unfold form
    rw [← avg_sub]
    congr 1
    funext x
    rw [← avg_sub]
    congr 1
    funext d
    unfold term
    obtain ⟨J, hJ⟩ : ∃ J : Fin (s + 1), (J : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i => mixM (ind E) δ (t + 1) i (x + slope p (s + 1) i * d)) (Finset.mem_univ J),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => mixM (ind E) δ t i (x + slope p (s + 1) i * d)) (Finset.mem_univ J),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => mixF (ind E) δ t i (x + slope p (s + 1) i * d)) (Finset.mem_univ J)]
    have hne : ∀ i ∈ Finset.univ.erase J, (i : ℕ) ≠ t := by
      intro i hi h
      exact (Finset.mem_erase.1 hi).1 (Fin.ext (h.trans hJ.symm))
    have e1 : ∏ i ∈ Finset.univ.erase J, mixM (ind E) δ (t + 1) i (x + slope p (s + 1) i * d)
        = ∏ i ∈ Finset.univ.erase J, mixF (ind E) δ t i (x + slope p (s + 1) i * d) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := hne i hi
      unfold mixM mixF
      by_cases h : (i : ℕ) < t
      · rw [if_pos (show (i : ℕ) < t + 1 by omega), if_pos h]
      · rw [if_neg (show ¬ (i : ℕ) < t + 1 by omega), if_neg h, if_neg hi']
    have e2 : ∏ i ∈ Finset.univ.erase J, mixM (ind E) δ t i (x + slope p (s + 1) i * d)
        = ∏ i ∈ Finset.univ.erase J, mixF (ind E) δ t i (x + slope p (s + 1) i * d) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := hne i hi
      unfold mixM mixF
      by_cases h : (i : ℕ) < t
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg hi']
    have a1 : mixM (ind E) δ (t + 1) J (x + slope p (s + 1) J * d)
        = ind E (x + slope p (s + 1) J * d) := by
      unfold mixM
      rw [if_pos (show (J : ℕ) < t + 1 by omega)]
    have a2 : mixM (ind E) δ t J (x + slope p (s + 1) J * d) = δ := by
      unfold mixM
      rw [if_neg (show ¬ (J : ℕ) < t by omega)]
    have a3 : mixF (ind E) δ t J (x + slope p (s + 1) J * d)
        = ind E (x + slope p (s + 1) J * d) - δ := by
      unfold mixF
      rw [if_neg (show ¬ (J : ℕ) < t by omega), if_pos hJ]
    rw [e1, e2, a1, a2, a3]
    ring
  have htel : ∑ t ∈ Finset.range (s + 1), form (slope p (s + 1)) (mixF (ind E) δ t)
      = form (slope p (s + 1)) (mixM (ind E) δ (s + 1))
        - form (slope p (s + 1)) (mixM (ind E) δ 0) := by
    rw [← Finset.sum_range_sub (fun t => form (slope p (s + 1)) (mixM (ind E) δ t))]
    exact Finset.sum_congr rfl fun t ht => (hstep t (Finset.mem_range.1 ht)).symm
  have h0 : form (slope p (s + 1)) (mixM (ind E) δ 0) = δ ^ (s + 1) := by
    have h : ∀ x d : ZMod p, term (slope p (s + 1)) (mixM (ind E) δ 0) x d = δ ^ (s + 1) := by
      intro x d
      simp [term, mixM]
    unfold form
    simp only [h, avg_const]
  have h1 : form (slope p (s + 1)) (mixM (ind E) δ (s + 1)) = δ / (p : ℝ) := by
    have hpt : ∀ x d : ZMod p, term (slope p (s + 1)) (mixM (ind E) δ (s + 1)) x d
        = if d = 0 then ind E x else 0 := by
      intro x d
      have e : term (slope p (s + 1)) (mixM (ind E) δ (s + 1)) x d
          = ∏ i : Fin (s + 1), ind E (x + slope p (s + 1) i * d) := by
        unfold term mixM
        exact Finset.prod_congr rfl fun i _ => if_pos i.2
      rw [e]
      split_ifs with hd
      · subst hd
        simp only [mul_zero, add_zero]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        by_cases hx : x ∈ E <;> simp [ind, hx]
      · have h : ¬ ∀ i : ℕ, i < s + 1 → x + (i : ZMod p) * d ∈ E := fun h => hfree ⟨x, d, hd, h⟩
        simp only [not_forall] at h
        obtain ⟨i, hi, hiE⟩ := h
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin (s + 1))) ?_
        show (if x + (i : ZMod p) * d ∈ E then (1 : ℝ) else 0) = 0
        exact if_neg hiE
    have hin : ∀ x : ZMod p, avg (fun d : ZMod p => if d = 0 then ind E x else 0)
        = (p : ℝ)⁻¹ * ind E x := by
      intro x
      unfold avg
      rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod p) (fun _ => ind E x),
        if_pos (Finset.mem_univ _), div_eq_inv_mul]
    unfold form
    simp only [hpt, hin]
    rw [avg_mul_left]
    unfold avg
    rw [hsum]
    field_simp
  have hsmall : δ / (p : ℝ) ≤ δ ^ (s + 1) / 2 := by
    rw [div_le_div_iff₀ hpR two_pos]
    have h := mul_le_mul_of_nonneg_left hbig hδ0
    have e : δ * (δ ^ s * (p : ℝ)) = δ ^ (s + 1) * (p : ℝ) := by ring
    rw [e] at h
    exact h
  have hF : ∀ t < s + 1, |form (slope p (s + 1)) (mixF (ind E) δ t)| ^ (2 ^ s)
      ≤ gow s (fun y => ind E y - δ) := by
    intro t ht
    have heven : Even (2 ^ s) := Nat.even_pow.2 ⟨even_two, hs⟩
    rw [heven.pow_abs]
    have hbd : ∀ (i : Fin (s + 1)) (y : ZMod p), |mixF (ind E) δ t i y| ≤ 1 := by
      intro i y
      have hu : 0 ≤ ind E y ∧ ind E y ≤ 1 := by
        unfold ind
        split_ifs <;> norm_num
      obtain ⟨hu0, hu1⟩ := hu
      unfold mixF
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have h := von_neumann s (slope p (s + 1)) hc (mixF (ind E) δ t) hbd ⟨t, ht⟩
    have e : mixF (ind E) δ t (⟨t, ht⟩ : Fin (s + 1)) = fun y => ind E y - δ := by
      funext y
      simp [mixF]
    rwa [e] at h
  have hex : ∃ t ∈ Finset.range (s + 1), δ ^ (s + 1) / (2 * ((s + 1 : ℕ) : ℝ))
      ≤ |form (slope p (s + 1)) (mixF (ind E) δ t)| := by
    by_contra hcon
    have hlt : ∀ t ∈ Finset.range (s + 1), |form (slope p (s + 1)) (mixF (ind E) δ t)|
        < δ ^ (s + 1) / (2 * ((s + 1 : ℕ) : ℝ)) :=
      fun t ht => lt_of_not_ge fun h => hcon ⟨t, ht, h⟩
    have h := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero s)) hlt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    have e : ((s + 1 : ℕ) : ℝ) * (δ ^ (s + 1) / (2 * ((s + 1 : ℕ) : ℝ))) = δ ^ (s + 1) / 2 := by
      field_simp
    rw [e] at h
    have h3 := Finset.abs_sum_le_sum_abs
      (fun t => form (slope p (s + 1)) (mixF (ind E) δ t)) (Finset.range (s + 1))
    rw [htel, h0, h1] at h3
    have h4 := neg_le_abs (δ / (p : ℝ) - δ ^ (s + 1))
    linarith
  obtain ⟨t, ht, hle⟩ := hex
  calc (δ ^ (s + 1) / (2 * ((s + 1 : ℕ) : ℝ))) ^ (2 ^ s)
      ≤ |form (slope p (s + 1)) (mixF (ind E) δ t)| ^ (2 ^ s) :=
        pow_le_pow_left₀ (div_nonneg (pow_nonneg hδ0 _) (by positivity)) hle _
    _ ≤ gow s (fun y => ind E y - δ) := hF t (Finset.mem_range.1 ht)

end OMA.ScoutGvN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro k hk p _ hp hkp E hfree hbig
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hbig
  have main := OMA.ScoutGvN.large_norm s (by omega) hkp E hfree _ rfl hbig
  rw [OMA.ScoutGvN.gow_eq s,
    le_div_iff₀ (pow_pos (OMA.ScoutGvN.pos_p (p := p)) (s + 1))] at main
  exact (mul_comm _ _).trans_le main
