import OMAReductions.R_wpc_entropy_influence_conjecture_R1

-- Step wpc-entropy-influence-conjecture.R1.H1
-- Credit: @xor2k

open OMA.S_wpc_entropy_influence_conjecture
open scoped Classical

namespace EntropyInfluenceH1

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> norm_num [sgn]

private lemma sum_chi_mul_chi {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : (∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) =
      ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
    have h1 : ∀ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)) =
        ∏ i ∈ S, (sgn (x i) * sgn (y i)) := fun S => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const_one]
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have h2 : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
      rw [sgn_mul_self]; norm_num
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

private lemma parseval_gen {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n),
        ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) ^ 2) =
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x ^ 2 := by
  have hsq : ∀ S : Finset (Fin n),
      ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) ^ 2 =
        (1 / (2 : ℝ) ^ n) ^ 2 *
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            g x * g y * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
    intro S
    rw [mul_pow, sq (∑ x, _), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hsq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      g x * g y * ((∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i)))) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        g x * g y * (∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * (∏ i ∈ S, sgn (y i))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
  rw [hswap]
  simp only [sum_chi_mul_chi, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ n) ^ 2 * ((∑ x : Fin n → Bool, g x * g x) * (2 : ℝ) ^ n)
      = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * g x := by field_simp
    _ = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun x _ => (sq (g x)).symm

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have h := parseval_gen (fun x => sgn (f x))
  simp_rw [sgn_sq] at h
  have hcard : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard, one_div_mul_cancel (by positivity)] at h
  exact h

private lemma coord_influence_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2) =
      (1 / (2 : ℝ) ^ n) *
        ∑ x : Fin n → Bool, if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i (!x i)
  have hflip_invol : Function.Involutive flip := by
    intro x; ext j
    dsimp only [flip]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  let g : (Fin n → Bool) → ℝ := fun x => (sgn (f x) - sgn (f (flip x))) / 2
  have hg_sq : ∀ x : Fin n → Bool, g x ^ 2 = if f x ≠ f (flip x) then 1 else 0 := by
    intro x
    dsimp only [g]
    cases h1 : f x <;> cases h2 : f (flip x) <;> norm_num [sgn]
  have hg_four : ∀ S : Finset (Fin n),
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * ∏ j ∈ S, sgn (x j) =
        if i ∈ S then fourier f S else 0 := by
    intro S
    have hsplit : (∑ x : Fin n → Bool, g x * ∏ j ∈ S, sgn (x j)) =
        (1 / 2) * (∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ S, sgn (x j)) -
        (1 / 2) * (∑ x : Fin n → Bool, sgn (f (flip x)) * ∏ j ∈ S, sgn (x j)) := by
      have hterm : ∀ x : Fin n → Bool, g x * ∏ j ∈ S, sgn (x j) =
          (1 / 2) * (sgn (f x) * ∏ j ∈ S, sgn (x j)) -
          (1 / 2) * (sgn (f (flip x)) * ∏ j ∈ S, sgn (x j)) := fun x => by dsimp only [g]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hchi_flip : ∀ x : Fin n → Bool,
        (∏ j ∈ S, sgn (flip x j)) = (if i ∈ S then -1 else 1) * ∏ j ∈ S, sgn (x j) := by
      intro x
      by_cases hi : i ∈ S
      · rw [if_pos hi, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
        have h1 : sgn (flip x i) = -sgn (x i) := by
          dsimp only [flip]; rw [Function.update_self, sgn_not]
        have h2 : ∀ j ∈ S.erase i, sgn (flip x j) = sgn (x j) := fun j hj => by
          dsimp only [flip]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h1, Finset.prod_congr rfl h2]
        ring
      · rw [if_neg hi, one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        dsimp only [flip]
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hne]
    have hflip_sum : (∑ x : Fin n → Bool, sgn (f (flip x)) * ∏ j ∈ S, sgn (x j)) =
        (if i ∈ S then -1 else 1) * ∑ x : Fin n → Bool, sgn (f x) * ∏ j ∈ S, sgn (x j) := by
      rw [← Equiv.sum_comp (Equiv.ofBijective flip hflip_invol.bijective)]
      simp only [Equiv.ofBijective_apply, hflip_invol _, hchi_flip]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, hflip_sum]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
      unfold OMA.S_wpc_entropy_influence_conjecture.fourier; ring
    · rw [if_neg hi, if_neg hi]; ring
  have hP := parseval_gen g
  simp_rw [hg_four, hg_sq] at hP
  have hfilt : (∑ S : Finset (Fin n), (if i ∈ S then fourier f S else 0) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [← hfilt, hP]

private lemma totalInfluence_comb {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f = (1 / (2 : ℝ) ^ n) *
      ∑ i : Fin n, ∑ x : Fin n → Bool, if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0 := by
  have h1 : totalInfluence f =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S ^ 2 := by
    unfold totalInfluence
    have hcard_sum : ∀ S : Finset (Fin n), (S.card : ℝ) * fourier f S ^ 2 =
        ∑ i : Fin n, if i ∈ S then fourier f S ^ 2 else 0 := by
      intro S
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [this]
    simp_rw [hcard_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  rw [h1]
  simp_rw [coord_influence_eq]
  rw [← Finset.mul_sum]

private lemma two_point_entropy_ineq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    2 * ((a + b) / 2) * Real.logb 2 (1 / ((a + b) / 2)) ≤
      a * Real.logb 2 (1 / a) + b * Real.logb 2 (1 / b) + |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb0 hb1 ha0 ha1 (le_of_not_ge hab)
    rw [add_comm b a, add_comm (b * _) (a * _), abs_sub_comm b a] at h
    exact h
  set m : ℝ := (a + b) / 2
  by_cases hm0 : m = 0
  · have ha : a = 0 := by dsimp only [m] at hm0; linarith
    have hb : b = 0 := by dsimp only [m] at hm0; linarith
    simp [m, ha, hb]
  · have hm_pos : 0 < m := lt_of_le_of_ne (by dsimp only [m]; linarith) (Ne.symm hm0)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set x : ℝ := a / m
    have hx0 : 0 ≤ x := div_nonneg ha0 (le_of_lt hm_pos)
    have hx1 : x ≤ 1 := (div_le_one hm_pos).mpr (by dsimp only [m]; linarith)
    have ha_eq : a = m * x := by dsimp only [x]; field_simp
    have hab_ne : a + b ≠ 0 := by dsimp only [m] at hm_pos; linarith
    have hb_eq : b = m * (2 - x) := by
      dsimp only [x, m]; field_simp [hab_ne]; ring
    have h1 : x * Real.log x ≤ 0 := by
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
        exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
    have h2 : (2 - x) * Real.log (2 - x) ≤ 2 * (1 - x) * Real.log 2 := by
      have hconv := Real.convexOn_mul_log.2 (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
        (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by linarith : 0 ≤ 1 - x) hx0 (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconv
      have harg : (1 - x) * 2 + x * 1 = 2 - x := by ring
      rw [harg] at hconv
      linarith
    have hsum_log : x * Real.log x + (2 - x) * Real.log (2 - x) ≤ 2 * (1 - x) * Real.log 2 := by
      linarith
    have hmul_m : m * (x * Real.log x + (2 - x) * Real.log (2 - x)) ≤
        m * (2 * (1 - x) * Real.log 2) := mul_le_mul_of_nonneg_left hsum_log (le_of_lt hm_pos)
    have hkey : a * Real.log a + b * Real.log b - 2 * m * Real.log m ≤ (b - a) * Real.log 2 := by
      have hlhs : a * Real.log a + b * Real.log b - 2 * m * Real.log m =
          m * (x * Real.log x + (2 - x) * Real.log (2 - x)) := by
        have hterm_b : b * Real.log b = m * (2 - x) * Real.log m + m * ((2 - x) * Real.log (2 - x)) := by
          rw [hb_eq, Real.log_mul hm_pos.ne' (by linarith : 2 - x ≠ 0)]; ring
        have hterm_a : a * Real.log a = m * x * Real.log m + m * (x * Real.log x) := by
          by_cases hx : x = 0
          · simp [ha_eq, hx]
          · rw [ha_eq, Real.log_mul hm_pos.ne' hx]; ring
        rw [hterm_a, hterm_b]; ring
      have hrhs : (b - a) * Real.log 2 = m * (2 * (1 - x) * Real.log 2) := by
        rw [ha_eq, hb_eq]; ring
      rw [hlhs, hrhs]
      exact hmul_m
    have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]
    have hlogb_inv : ∀ t : ℝ, Real.logb 2 (1 / t) = -Real.log t / Real.log 2 := fun t => by
      rw [Real.logb, one_div, Real.log_inv]
    rw [hlogb_inv m, hlogb_inv a, hlogb_inv b]
    have hdiv : -(2 * m * Real.log m) / Real.log 2 ≤
        -(a * Real.log a) / Real.log 2 + -(b * Real.log b) / Real.log 2 + (b - a) := by
      have hrearr : -(2 * m * Real.log m) ≤ -(a * Real.log a) + -(b * Real.log b) + (b - a) * Real.log 2 := by
        linarith
      have := div_le_div_of_nonneg_right hrearr (le_of_lt hlog2_pos)
      rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at this
      exact this
    have hmul_neg : ∀ u v w : ℝ, u * (-v / w) = -(u * v) / w := fun u v w => by ring
    rw [hmul_neg (2 * m), hmul_neg a, hmul_neg b]
    linarith

private lemma edge_isoperimetric : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let p : ℝ := (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, if f x then (1 : ℝ) else 0
    2 * p * Real.logb 2 (1 / p) ≤ totalInfluence f := by
  intro n
  induction n with
  | zero =>
    intro f p
    have hp_cases : p = 0 ∨ p = 1 := by
      dsimp only [p]
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x Fin.elim0
      rw [huniv, Finset.sum_singleton]
      cases f Fin.elim0 <;> simp
    have hinf_nn : 0 ≤ totalInfluence f := by
      unfold totalInfluence
      exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rcases hp_cases with hp0 | hp1
    · rw [hp0]; simp [hinf_nn]
    · rw [hp1]; simp [hinf_nn]
  | succ n ih =>
    intro f p
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    let p0 : ℝ := (1 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, if f0 y then (1 : ℝ) else 0
    let p1 : ℝ := (1 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, if f1 y then (1 : ℝ) else 0
    have hsplit_sum : ∀ (g : (Fin (n + 1) → Bool) → ℝ),
        (∑ x : Fin (n + 1) → Bool, g x) =
          (∑ y : Fin n → Bool, g (Fin.cons false y)) +
          (∑ y : Fin n → Bool, g (Fin.cons true y)) := by
      intro g
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := {
        toFun := fun q => Fin.cons q.1 q.2
        invFun := fun x => (x 0, fun j => x j.succ)
        left_inv := fun ⟨b, y⟩ => by ext <;> simp
        right_inv := fun x => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
      }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [e, Fintype.sum_bool, add_comm]
    have hp_eq : p = (p0 + p1) / 2 := by
      dsimp only [p, p0, p1, f0, f1]
      rw [hsplit_sum, pow_succ]
      ring
    have hp0_bounds : 0 ≤ p0 ∧ p0 ≤ 1 := by
      dsimp only [p0]
      constructor
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
      · have hle : (∑ y : Fin n → Bool, if f0 y then (1 : ℝ) else 0) ≤
            ∑ _y : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun y _ => by split_ifs <;> norm_num
        have hcard : (∑ _y : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
          simp [Fintype.card_pi, Fintype.card_bool]
        rw [hcard] at hle
        calc (1 / (2 : ℝ) ^ n) * (∑ y : Fin n → Bool, if f0 y then (1 : ℝ) else 0)
            ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
    have hp1_bounds : 0 ≤ p1 ∧ p1 ≤ 1 := by
      dsimp only [p1]
      constructor
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
      · have hle : (∑ y : Fin n → Bool, if f1 y then (1 : ℝ) else 0) ≤
            ∑ _y : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun y _ => by split_ifs <;> norm_num
        have hcard : (∑ _y : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
          simp [Fintype.card_pi, Fintype.card_bool]
        rw [hcard] at hle
        calc (1 / (2 : ℝ) ^ n) * (∑ y : Fin n → Bool, if f1 y then (1 : ℝ) else 0)
            ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
    have hinf_decomp : (totalInfluence f0 + totalInfluence f1) / 2 + |p0 - p1| ≤ totalInfluence f := by
      rw [totalInfluence_comb f, totalInfluence_comb f0, totalInfluence_comb f1, Fin.sum_univ_succ]
      have hcoord0 : (1 / (2 : ℝ) ^ (n + 1)) *
          (∑ x : Fin (n + 1) → Bool, if f x ≠ f (Function.update x 0 (!x 0)) then (1 : ℝ) else 0) ≥
          |p0 - p1| := by
        rw [hsplit_sum]
        have hu0 : ∀ (b : Bool) (y : Fin n → Bool),
            Function.update (Fin.cons (α := fun _ => Bool) b y) 0
              (!(Fin.cons (α := fun _ => Bool) b y 0)) = Fin.cons (α := fun _ => Bool) (!b) y := by
          intro b y; ext j; refine Fin.cases ?_ ?_ j <;> simp
        simp_rw [hu0]
        have hsym : (∑ y : Fin n → Bool, if f (Fin.cons true y) ≠ f (Fin.cons false y) then (1 : ℝ) else 0) =
            ∑ y : Fin n → Bool, if f (Fin.cons false y) ≠ f (Fin.cons true y) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => by simp only [ne_comm]
        simp only [Bool.not_false, Bool.not_true]
        rw [hsym]
        have hdouble : (1 / (2 : ℝ) ^ (n + 1)) *
            ((∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0) +
             (∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0)) =
            (1 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0 := by
          rw [pow_succ]; ring
        change |p0 - p1| ≤ (1 / (2 : ℝ) ^ (n + 1)) *
          ((∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0) +
           (∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0))
        rw [hdouble]
        dsimp only [p0, p1]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ y : Fin n → Bool, ((if f0 y then (1 : ℝ) else 0) - (if f1 y then (1 : ℝ) else 0))|
            ≤ ∑ y : Fin n → Bool, |(if f0 y then (1 : ℝ) else 0) - (if f1 y then (1 : ℝ) else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : Fin n → Bool, if f0 y ≠ f1 y then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              cases f0 y <;> cases f1 y <;> norm_num
      have hrest : (1 / (2 : ℝ) ^ (n + 1)) *
          (∑ i : Fin n, ∑ x : Fin (n + 1) → Bool,
            if f x ≠ f (Function.update x i.succ (!x i.succ)) then (1 : ℝ) else 0) =
          (((1 / (2 : ℝ) ^ n) * ∑ i : Fin n, ∑ y : Fin n → Bool,
              if f0 y ≠ f0 (Function.update y i (!y i)) then (1 : ℝ) else 0) +
           ((1 / (2 : ℝ) ^ n) * ∑ i : Fin n, ∑ y : Fin n → Bool,
              if f1 y ≠ f1 (Function.update y i (!y i)) then (1 : ℝ) else 0)) / 2 := by
        have husucc : ∀ (b : Bool) (i : Fin n) (y : Fin n → Bool),
            Function.update (Fin.cons (α := fun _ => Bool) b y) i.succ
              (!(Fin.cons (α := fun _ => Bool) b y i.succ)) =
              Fin.cons (α := fun _ => Bool) b (Function.update y i (!y i)) := by
          intro b i y; ext j
          refine Fin.cases ?_ ?_ j
          · simp [Fin.succ_ne_zero, Ne.symm]
          · intro k
            by_cases hki : k = i
            · subst hki; simp
            · simp [hki]
        simp_rw [hsplit_sum, husucc, Finset.sum_add_distrib]
        dsimp only [f0, f1]
        rw [pow_succ]; ring
      rw [mul_add, hrest]
      linarith
    have h2pt := two_point_entropy_ineq hp0_bounds.1 hp0_bounds.2 hp1_bounds.1 hp1_bounds.2
    have hih0 := ih f0
    have hih1 := ih f1
    rw [hp_eq]
    linarith

private lemma totalInfluence_not {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence (fun x => !f x) = totalInfluence f := by
  rw [totalInfluence_comb, totalInfluence_comb]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp

private lemma zero_sub_mul_log_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - v) * Real.logb 2 (1 / (1 - v)) ≤ 2 * v := by
  by_cases hv : v = 1
  · subst hv; norm_num
  · have hpos : 0 < 1 - v := by linarith [lt_of_le_of_ne hv1 hv]
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlog : Real.log (1 / (1 - v)) ≤ 1 / (1 - v) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul : (1 - v) * Real.log (1 / (1 - v)) ≤ v := by
      have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have h2 : (1 - v) * (1 / (1 - v) - 1) = v := by field_simp; ring
      exact h1.trans_eq h2
    have hlog_nn : 0 ≤ Real.log (1 / (1 - v)) :=
      Real.log_nonneg ((one_le_div hpos).mpr (by linarith))
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith

end EntropyInfluenceH1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1.H1 := by
  refine ⟨5, fun n f => ?_⟩
  let W : ℕ → ℝ := fun k =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2
  have hW_nn : ∀ k, 0 ≤ W k := fun k => Finset.sum_nonneg fun S _ => sq_nonneg _
  have hW_sum : ∑ k ∈ Finset.range (n + 1), W k = 1 := by
    have h := OMA.R_wpc_entropy_influence_conjecture_R1.sum_levels
      (fun S : Finset (Fin n) => fourier f S ^ 2) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    exact h.trans (EntropyInfluenceH1.parseval f)
  have hI_eq : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * W k = totalInfluence f := by
    have h := OMA.R_wpc_entropy_influence_conjecture_R1.sum_levels
      (fun S : Finset (Fin n) => fourier f S ^ 2) (fun k : ℕ => (k : ℝ))
    have hcomm : (∑ k ∈ Finset.range (n + 1), (k : ℝ) * W k) =
        ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, h]
    unfold totalInfluence
    exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  have hI_nn : 0 ≤ totalInfluence f := by
    rw [← hI_eq]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hW_nn k)
  have hW0_eq : W 0 = fourier f ∅ ^ 2 := by
    dsimp only [W]
    have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S; simp
    rw [hfilt, Finset.sum_singleton]
  set p : ℝ := (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, if f x then (1 : ℝ) else 0
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := by
    dsimp only [p]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num)
    · have hle : (∑ x : Fin n → Bool, if f x then (1 : ℝ) else 0) ≤
          ∑ _x : Fin n → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
      have hcard : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [hcard] at hle
      calc (1 / (2 : ℝ) ^ n) * (∑ x : Fin n → Bool, if f x then (1 : ℝ) else 0)
          ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
  have hf0_eq : fourier f ∅ = 1 - 2 * p := by
    unfold OMA.S_wpc_entropy_influence_conjecture.fourier
    dsimp only [p]
    simp only [Finset.prod_empty, mul_one]
    have hterm : ∀ x : Fin n → Bool, sgn (f x) = 1 - 2 * (if f x then (1 : ℝ) else 0) := fun x => by
      cases f x <;> norm_num [sgn]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcard : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard]
    field_simp
  set v : ℝ := 1 - W 0
  have hv_eq : v = 4 * p * (1 - p) := by
    dsimp only [v]
    rw [hW0_eq, hf0_eq]; ring
  have hv_sum : ∑ k ∈ Finset.Ico 1 (n + 1), W k = v := by
    have hsplit : ∑ k ∈ Finset.range (n + 1), W k = W 0 + ∑ k ∈ Finset.Ico 1 (n + 1), W k := by
      have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
    linarith [hW_sum]
  have hv_bounds : 0 ≤ v ∧ v ≤ 1 := by
    rw [hv_eq]
    constructor <;> nlinarith [hp_bounds.1, hp_bounds.2]
  have hv_le_I : v ≤ totalInfluence f := by
    rw [← hv_sum, ← hI_eq]
    have hsplit : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * W k =
        ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * W k := by
      have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    nlinarith [hW_nn k]
  -- Split LHS into k = 0 and k ∈ Ico 1 (n + 1)
  have hLHS_split : (∑ k ∈ Finset.range (n + 1), W k * Real.logb 2 (1 / W k)) =
      W 0 * Real.logb 2 (1 / W 0) + ∑ k ∈ Finset.Ico 1 (n + 1), W k * Real.logb 2 (1 / W k) := by
    have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp)]
  change (∑ k ∈ Finset.range (n + 1), W k * Real.logb 2 (1 / W k)) ≤ 5 * totalInfluence f
  rw [hLHS_split]
  by_cases hv0 : v = 0
  · have hW0_1 : W 0 = 1 := by dsimp only [v] at hv0; linarith
    have hWk_0 : ∀ k ∈ Finset.Ico 1 (n + 1), W k = 0 := by
      rw [hv0] at hv_sum
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hW_nn k)).mp hv_sum
    have htail0 : ∑ k ∈ Finset.Ico 1 (n + 1), W k * Real.logb 2 (1 / W k) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hWk_0 k hk]; simp
    rw [hW0_1, htail0]
    simp [hI_nn]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_bounds.1 (Ne.symm hv0)
    have hterm0 : W 0 * Real.logb 2 (1 / W 0) ≤ 2 * totalInfluence f := by
      have hW0_sub : W 0 = 1 - v := by dsimp only [v]; ring
      rw [hW0_sub]
      exact (EntropyInfluenceH1.zero_sub_mul_log_le hv_bounds.1 hv_bounds.2).trans (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htail : ∑ k ∈ Finset.Ico 1 (n + 1), W k * Real.logb 2 (1 / W k) ≤
        totalInfluence f + v * Real.logb 2 (1 / v) := by
      let q : ℕ → ℝ := fun k => v / (2 : ℝ) ^ k
      have hq_pos : ∀ k, 0 < q k := fun k => div_pos hv_pos (by positivity)
      have hterm : ∀ k ∈ Finset.Ico 1 (n + 1),
          W k * Real.logb 2 (1 / W k) ≤
            (k : ℝ) * W k + W k * Real.logb 2 (1 / v) + (q k - W k) / Real.log 2 := by
        intro k hk
        by_cases hWk0 : W k = 0
        · rw [hWk0]
          simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
          exact div_nonneg (le_of_lt (hq_pos k)) (le_of_lt hlog2_pos)
        · have hWk_pos : 0 < W k := lt_of_le_of_ne (hW_nn k) (Ne.symm hWk0)
          have hgibbs : W k * Real.log (q k / W k) ≤ q k - W k := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (hq_pos k) hWk_pos)
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hWk_pos)
            have h3 : W k * (q k / W k - 1) = q k - W k := by field_simp
            exact h2.trans_eq h3
          have hdecomp : Real.logb 2 (1 / W k) =
              (k : ℝ) + Real.logb 2 (1 / v) + Real.log (q k / W k) / Real.log 2 := by
            have h1 : 1 / W k = (2 : ℝ) ^ k * (1 / v) * (q k / W k) := by
              dsimp only [q]; field_simp
            have h2 : Real.log (1 / W k) =
                (k : ℝ) * Real.log 2 + Real.log (1 / v) + Real.log (q k / W k) := by
              rw [h1, Real.log_mul (by positivity) (div_ne_zero (hq_pos k).ne' hWk_pos.ne'),
                Real.log_mul (by positivity) (one_div_ne_zero hv_pos.ne'), Real.log_pow]
            rw [Real.logb, Real.logb, h2]
            field_simp
          rw [hdecomp]
          have hdiv := div_le_div_of_nonneg_right hgibbs (le_of_lt hlog2_pos)
          have hlin : W k * ((k : ℝ) + Real.logb 2 (1 / v) + Real.log (q k / W k) / Real.log 2) =
              (k : ℝ) * W k + W k * Real.logb 2 (1 / v) + (W k * Real.log (q k / W k)) / Real.log 2 := by
            ring
          rw [hlin]
          linarith
      have hq_sum_le : ∑ k ∈ Finset.Ico 1 (n + 1), q k ≤ v := by
        have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 (m + 1), ((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have h1 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp), ihm, pow_succ]
            ring
        have hq_eq : ∑ k ∈ Finset.Ico 1 (n + 1), q k =
            v * ∑ k ∈ Finset.Ico 1 (n + 1), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [q]; rw [one_div, inv_pow, div_eq_mul_inv]
        rw [hq_eq, hgeom n]
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
      have hsum_ineq := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hv_sum,
        ← Finset.sum_div, Finset.sum_sub_distrib, hv_sum] at hsum_ineq
      have hI_ico : ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * W k = totalInfluence f := by
        rw [← hI_eq]
        have h1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp)]; simp
      rw [hI_ico] at hsum_ineq
      have hneg : (∑ k ∈ Finset.Ico 1 (n + 1), q k - v) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hlog2_pos)
      linarith
    have hv_log_le : v * Real.logb 2 (1 / v) ≤ 2 * totalInfluence f := by
      have hiso1 : 2 * p * Real.logb 2 (1 / p) ≤ totalInfluence f :=
        EntropyInfluenceH1.edge_isoperimetric n f
      have hiso2 : 2 * (1 - p) * Real.logb 2 (1 / (1 - p)) ≤ totalInfluence f := by
        have h := EntropyInfluenceH1.edge_isoperimetric n (fun x => !f x)
        rw [EntropyInfluenceH1.totalInfluence_not] at h
        have hpnot : (1 / (2 : ℝ) ^ n) * (∑ x : Fin n → Bool, if !f x then (1 : ℝ) else 0) = 1 - p := by
          dsimp only [p]
          have hterm : ∀ x : Fin n → Bool, (if !f x then (1 : ℝ) else 0) =
              1 - (if f x then (1 : ℝ) else 0) := fun x => by cases f x <;> norm_num
          simp_rw [hterm, Finset.sum_sub_distrib]
          have hcard : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
            simp [Fintype.card_pi, Fintype.card_bool]
          rw [hcard]; field_simp
        rwa [hpnot] at h
      set r : ℝ := min p (1 - p)
      have hr_le_half : r ≤ 1 / 2 := by
        dsimp only [r]; by_cases h : p ≤ 1 / 2
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans (by linarith)
      have hr_pos : 0 < r := by
        dsimp only [r]
        have hp_pos : 0 < p := by
          by_contra h0
          have : p = 0 := le_antisymm (not_lt.mp h0) hp_bounds.1
          rw [this] at hv_eq; linarith
        have h1p_pos : 0 < 1 - p := by
          by_contra h0
          have : p = 1 := by linarith [not_lt.mp h0, hp_bounds.2]
          rw [this] at hv_eq; linarith
        exact lt_min hp_pos h1p_pos
      have hv_ge : 2 * r ≤ v := by
        have h1 : r * (1 - r) = p * (1 - p) := by
          dsimp only [r]
          by_cases h : p ≤ 1 - p
          · rw [min_eq_left h]
          · rw [min_eq_right (le_of_not_ge h)]; ring
        rw [hv_eq, show 4 * p * (1 - p) = 4 * (p * (1 - p)) by ring, ← h1]
        nlinarith
      have hv_le : v ≤ 4 * r := by
        have h1 : r * (1 - r) = p * (1 - p) := by
          dsimp only [r]
          by_cases h : p ≤ 1 - p
          · rw [min_eq_left h]
          · rw [min_eq_right (le_of_not_ge h)]; ring
        rw [hv_eq, show 4 * p * (1 - p) = 4 * (p * (1 - p)) by ring, ← h1]
        nlinarith
      have hlog_le : Real.logb 2 (1 / v) ≤ Real.logb 2 (1 / r) := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        exact one_div_le_one_div_of_le hr_pos (by linarith)
      have hlog_r_nn : 0 ≤ Real.logb 2 (1 / r) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hr_pos).mpr (by linarith))
      have hiso_r : 2 * r * Real.logb 2 (1 / r) ≤ totalInfluence f := by
        dsimp only [r]
        by_cases h : p ≤ 1 - p
        · rw [min_eq_left h]; exact hiso1
        · rw [min_eq_right (le_of_not_ge h)]; exact hiso2
      calc v * Real.logb 2 (1 / v)
          ≤ v * Real.logb 2 (1 / r) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hv_pos)
        _ ≤ (4 * r) * Real.logb 2 (1 / r) := mul_le_mul_of_nonneg_right hv_le hlog_r_nn
        _ = 2 * (2 * r * Real.logb 2 (1 / r)) := by ring
        _ ≤ 2 * totalInfluence f := by linarith
    linarith
