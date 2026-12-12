import OMAStatements.S_mo_323943

/-!
# Proof of Classical Laver Tables and Strength Calibration Functions (`mo-323943`)

Pure constructive proof (zero `Classical.choice`) of `OMA.S_mo_323943.main`:
1. Construction of the classical Laver table $A_n$ on `Fin (2 ^ n)` via well-founded downward
   recursion on $2^n - 1 - x$, proving periodicity/absorption $x *_n (2^n - 1) = 2^n - 1$ and
   left self-distributivity by showing that any minimal non-power-of-2 self-distributive
   Laver table would yield a contradiction at $2^k - 1$.
2. Uniqueness of the left self-distributive operation on `Fin (2 ^ n)` satisfying
   $x *_n 1 = (x + 1) \bmod 2^n$.
3. Quotient hierarchy $A_{n+1} \twoheadrightarrow A_n$, critical simplicity of $A_0$, and
   universality of $A_0$ as a quotient of every $X \in \mathcal{A}$.
4. Monotonicity of every strength calibration function and explicit polynomial-time
   efficient calibrations for $\lambda = 1$ and $\lambda = 2$.
-/

namespace OMA.P_mo_323943

open OMA.S_mo_323943

/-! ## 1. Construction of Classical Laver Tables -/

/-- Auxiliary subtype-valued Laver recursion for `x + 1 < N`, guaranteeing `x < v < N`. -/
private def laverSub (N x : Nat) (hx : x + 1 < N) (y : Nat) : { v : Nat // x < v ∧ v < N } :=
  match y with
  | 0 => ⟨x + 1, Nat.lt_succ_self x, hx⟩
  | k + 1 =>
    let z := laverSub N x hx k
    if hz : z.1 + 1 < N then
      let w := laverSub N z.1 hz (x + 1)
      ⟨w.1, Nat.lt_trans z.2.1 w.2.1, w.2.2⟩
    else
      ⟨x + 1, Nat.lt_succ_self x, hx⟩
termination_by (N - 1 - x, y)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self k)
  · exact Prod.Lex.left _ _ (Nat.sub_lt_sub_left (Nat.le_sub_one_of_lt hx) z.2.1)

/-- The Laver table operation value on `Nat` for table size `N`. -/
private def laverVal (N x y : Nat) : Nat :=
  if h : x + 1 < N then (laverSub N x h y).1 else y % N

private theorem laverVal_lt {N x y : Nat} (hN : 0 < N) : laverVal N x y < N := by
  unfold laverVal
  split
  · exact (laverSub N x _ y).2.2
  · exact Nat.mod_lt y hN

private theorem laverVal_gt {N x y : Nat} (hx : x + 1 < N) : x < laverVal N x y := by
  unfold laverVal
  rw [dif_pos hx]
  exact (laverSub N x hx y).2.1

private theorem laverVal_top {N y : Nat} (hy : y < N) : laverVal N (N - 1) y = y := by
  unfold laverVal
  have hnot : ¬ ((N - 1) + 1 < N) := by omega
  rw [dif_neg hnot]
  exact Nat.mod_eq_of_lt hy

private theorem laverVal_zero {N x : Nat} (hx : x + 1 < N) : laverVal N x 0 = x + 1 := by
  unfold laverVal
  rw [dif_pos hx, laverSub]

private theorem laverSub_congr {N x₁ x₂ : Nat} (hx : x₁ = x₂) (h₁ : x₁ + 1 < N) (h₂ : x₂ + 1 < N) (y : Nat) :
    (laverSub N x₁ h₁ y).1 = (laverSub N x₂ h₂ y).1 := by
  subst hx
  rfl

private theorem laverVal_succ {N x k : Nat} (hx : x + 1 < N) :
    laverVal N x (k + 1) = laverVal N (laverVal N x k) (x + 1) := by
  have h1 : laverVal N x k = (laverSub N x hx k).1 := by
    unfold laverVal; rw [dif_pos hx]
  have h2 : laverVal N x (k + 1) = (laverSub N x hx (k + 1)).1 := by
    unfold laverVal; rw [dif_pos hx]
  rw [h2, laverSub]
  dsimp only
  split
  · next hz =>
    have hz' : laverVal N x k + 1 < N := by rw [h1]; exact hz
    have h3 : (laverSub N (laverVal N x k) hz' (x + 1)).1 =
        laverVal N (laverVal N x k) (x + 1) := by
      symm
      rw [laverVal, dif_pos hz']
    exact (laverSub_congr h1.symm hz hz' (x + 1)).trans h3
  · next hz =>
    have htop : laverVal N x k = N - 1 := by
      have hlt := (laverSub N x hx k).2.2
      rw [← h1] at hlt hz
      omega
    rw [htop]
    exact (laverVal_top hx).symm

private theorem laverVal_zero_mod {N x : Nat} (hN : 0 < N) (hx : x < N) :
    laverVal N x 0 = (x + 1) % N := by
  by_cases h : x + 1 < N
  · rw [laverVal_zero h, Nat.mod_eq_of_lt h]
  · have htop : x = N - 1 := by omega
    subst htop
    rw [laverVal_top hN]
    have hsum : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hsum, Nat.mod_self]

/-- Helper for periodicity of row `x` in `laverVal N`: if `laverVal N x (p - 1) = N - 1`,
then `laverVal N x` is periodic with period `p`. -/
private theorem laverVal_periodic {N x p : Nat} (hx : x + 1 < N) (hp : 0 < p)
    (habs : laverVal N x (p - 1) = N - 1) :
    ∀ k, laverVal N x (k + p) = laverVal N x k := by
  intro k
  induction k with
  | zero =>
    have hp1 : 0 + p = (p - 1) + 1 := by omega
    rw [hp1, laverVal_succ hx, habs, laverVal_top hx, laverVal_zero hx]
  | succ m ihm =>
    have hmp : m + 1 + p = (m + p) + 1 := by omega
    rw [hmp, laverVal_succ hx, ihm, ← laverVal_succ hx]

private theorem laverVal_mod_period {N x p : Nat} (hx : x + 1 < N) (hp : 0 < p)
    (habs : laverVal N x (p - 1) = N - 1) (k : Nat) :
    laverVal N x k = laverVal N x (k % p) := by
  have hper := laverVal_periodic hx hp habs
  have hdiv : k = k % p + p * (k / p) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod k p).symm
  have hk_eq : laverVal N x k = laverVal N x (k % p + p * (k / p)) := congrArg (laverVal N x) hdiv
  rw [hk_eq]
  generalize k / p = q
  induction q with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ m ihm =>
    have hrew : k % p + p * (m + 1) = (k % p + p * m) + p := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [hrew, hper, ihm]

/-- Existence of a least period `p` for row `x` (`x + 1 < N`) with `1 ≤ p ≤ N - x`. -/
private theorem exists_period_aux (N x : Nat) (hx : x + 1 < N) (b : Nat)
    (hb : ∀ j < b, laverVal N x j < N - 1) :
    ∃ p, 1 ≤ p ∧ p + x ≤ N - 1 ∧ laverVal N x (p - 1) = N - 1 ∧
      ∀ j < p - 1, laverVal N x j < N - 1 := by
  by_cases htop : laverVal N x b = N - 1
  · exact ⟨b + 1, Nat.succ_pos b, by
      have hinc : ∀ u v, u ≤ v → v ≤ b → u + x + 1 ≤ laverVal N x v + 1 - 1 := by
        intro u v huv hvb
        clear htop
        induction v generalizing u with
        | zero =>
          have hu : u = 0 := by omega
          subst hu
          rw [laverVal_zero hx]
          omega
        | succ m ihm =>
          by_cases hum : u = m + 1
          · subst hum
            have hm_lt : laverVal N x m < N - 1 := hb m (by omega)
            have hstep : laverVal N x m < laverVal N x (m + 1) := by
              rw [laverVal_succ hx]
              exact laverVal_gt (by omega)
            have := ihm m (Nat.le_refl m) (by omega)
            omega
          · have := ihm u (by omega) (by omega)
            have hm_lt : laverVal N x m < N - 1 := hb m (by omega)
            have hstep : laverVal N x m < laverVal N x (m + 1) := by
              rw [laverVal_succ hx]
              exact laverVal_gt (by omega)
            omega
      have hbx : b + x + 1 ≤ N - 1 := by
        have := hinc b b (Nat.le_refl b) (Nat.le_refl b)
        omega
      omega, htop, hb⟩
  · have hlt : laverVal N x b < N - 1 := by
      have := laverVal_lt (by omega : 0 < N) (x := x) (y := b)
      omega
    have hb_bound : b < N := by
      have hinc : ∀ m, m ≤ b → x + 1 + m ≤ laverVal N x m := by
        intro m hm
        induction m with
        | zero => rw [laverVal_zero hx]
        | succ m ihm =>
          have h1 := ihm (by omega)
          have hmlt : laverVal N x m < N - 1 := hb m (by omega)
          have h2 : laverVal N x m < laverVal N x (m + 1) := by
            rw [laverVal_succ hx]
            exact laverVal_gt (by omega)
          omega
      have := hinc b (Nat.le_refl b)
      omega
    exact exists_period_aux N x hx (b + 1) (fun j hj => by
      by_cases hjb : j = b
      · subst hjb; exact hlt
      · exact hb j (by omega))
termination_by N - b
decreasing_by
  omega

private theorem exists_period {N x : Nat} (hx : x + 1 < N) :
    ∃ p, 1 ≤ p ∧ p + x ≤ N - 1 ∧ laverVal N x (p - 1) = N - 1 ∧
      ∀ j < p - 1, laverVal N x j < N - 1 :=
  exists_period_aux N x hx 0 (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Strictly increasing property of `laverVal N x` before hitting `N - 1`. -/
private theorem laverVal_strict_mono {N x p : Nat} (hx : x + 1 < N)
    (hbefore : ∀ j < p - 1, laverVal N x j < N - 1) :
    ∀ a b, a < b → b < p → laverVal N x a < laverVal N x b := by
  intro a b hab hbp
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ m ihm =>
    have hm_lt : laverVal N x m < N - 1 := hbefore m (by omega)
    have hstep : laverVal N x m < laverVal N x (m + 1) := by
      rw [laverVal_succ hx]
      exact laverVal_gt (by omega)
    by_cases ham : a = m
    · subst ham; exact hstep
    · exact Nat.lt_trans (ihm (by omega) (by omega)) hstep

/-- Left self-distributivity for row `x` follows from `laverVal N x (N - 1) = N - 1`
and left self-distributivity for all rows `u > x`. -/
private theorem laverVal_distrib_of_abs {N x : Nat} (hN : 0 < N) (hxN : x < N)
    (habs : laverVal N x (N - 1) = N - 1)
    (hih : ∀ u, x < u → u < N → ∀ y z, y < N → z < N →
      laverVal N u (laverVal N y z) = laverVal N (laverVal N u y) (laverVal N u z)) :
    ∀ y z, y < N → z < N →
      laverVal N x (laverVal N y z) = laverVal N (laverVal N x y) (laverVal N x z) := by
  by_cases hx : x + 1 < N
  · have hzero : ∀ y, y < N →
        laverVal N x (laverVal N y 0) = laverVal N (laverVal N x y) (laverVal N x 0) := by
      intro y hy
      by_cases hy1 : y + 1 < N
      · rw [laverVal_zero hy1, laverVal_zero hx, laverVal_succ hx]
      · have hy_top : y = N - 1 := by omega
        subst hy_top
        rw [laverVal_top hN, habs, laverVal_top (laverVal_lt hN)]
    have hdown_y : ∀ d y, y < N → N - 1 - y ≤ d → ∀ z, z < N →
        laverVal N x (laverVal N y z) = laverVal N (laverVal N x y) (laverVal N x z) := by
      intro d
      induction d with
      | zero =>
        intro y hy hdy z hz
        have hy_top : y = N - 1 := by omega
        subst hy_top
        rw [laverVal_top hz, habs, laverVal_top (laverVal_lt hN)]
      | succ d ihd =>
        intro y hy hdy z hz
        by_cases hy_top : y = N - 1
        · exact ihd y hy (by omega) z hz
        · have hy1 : y + 1 < N := by omega
          induction z with
          | zero => exact hzero y hy
          | succ k ihk =>
            have hkN : k < N := by omega
            have hyk_gt : y < laverVal N y k := laverVal_gt hy1
            have hyk_lt : laverVal N y k < N := laverVal_lt hN
            have hxy_gt : x < laverVal N x y := laverVal_gt hx
            have hxy_lt : laverVal N x y < N := laverVal_lt hN
            have hxkN : laverVal N x k < N := laverVal_lt hN
            have hx0N : laverVal N x 0 < N := laverVal_lt hN
            rw [laverVal_succ hy1, ihd (laverVal N y k) hyk_lt (by omega) (y + 1) hy1,
              ihk hkN, ← laverVal_zero hy1, hzero y hy,
              ← hih (laverVal N x y) hxy_gt hxy_lt (laverVal N x k) (laverVal N x 0) hxkN hx0N,
              laverVal_zero hx, ← laverVal_succ hx]
    intro y z hy hz
    exact hdown_y (N - 1 - y) y hy (Nat.le_refl _) z hz
  · have hx_top : x = N - 1 := by omega
    subst hx_top
    intro y z hy hz
    rw [laverVal_top (laverVal_lt hN), laverVal_top hy, laverVal_top hz]

/-- Every Laver table of size `p` that absorbs at `p - 1` and is left self-distributive
must have size `p = 2 ^ r` for some `r : Nat`. -/
private theorem laver_size_pow_two :
    ∀ p, 0 < p →
      (∀ x, x < p → laverVal p x (p - 1) = p - 1) →
      (∀ x y z, x < p → y < p → z < p →
        laverVal p x (laverVal p y z) = laverVal p (laverVal p x y) (laverVal p x z)) →
      ∃ r, p = 2 ^ r := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ihp =>
    intro hp habs hdist
    by_cases hp1 : p = 1
    · exact ⟨0, hp1⟩
    · have hp2 : 2 ≤ p := by omega
      have hfactor : ∀ n, 0 < n → ∃ k m, n = 2 ^ k * m ∧ m % 2 = 1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ihn =>
          intro hn
          by_cases hmod : n % 2 = 1
          · exact ⟨0, n, by simp, hmod⟩
          · have h2 : n = 2 * (n / 2) := by omega
            have hhalf : 0 < n / 2 := by omega
            obtain ⟨k, m, hkm, hm_odd⟩ := ihn (n / 2) (by omega) hhalf
            exact ⟨k + 1, m, by rw [h2, hkm, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k * m), Nat.mul_assoc, Nat.mul_comm m 2], hm_odd⟩
      obtain ⟨k, m, hpm, hm_odd⟩ := hfactor p hp
      by_cases hm1 : m = 1
      · exact ⟨k, by rw [hpm, hm1, Nat.mul_one]⟩
      · exfalso
        have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hpm; omega)
        have hm3 : 3 ≤ m := by omega
        have hq_div : ∀ a, a + 1 < p →
            laverVal p a (2 ^ k) = a + 1 ∧ laverVal p a (2 ^ k - 1) = p - 1 := by
          intro a ha
          obtain ⟨q, hq1, hq_le, hq_abs, hq_before⟩ := exists_period ha
          have hq_lt : q < p := by omega
          have hsm := laverVal_strict_mono ha hq_before
          have hhom_down : ∀ d u, u < q → q - 1 - u ≤ d → ∀ v, v < q →
              laverVal p (laverVal p a u) (laverVal p a v) = laverVal p a (laverVal q u v) := by
            intro d
            induction d with
            | zero =>
              intro u hu hdu v hv
              have hu_top : u = q - 1 := by omega
              subst hu_top
              rw [hq_abs, laverVal_top (laverVal_lt hp), laverVal_top hv]
            | succ d ihd =>
              intro u hu hdu v hv
              by_cases hu_top : u = q - 1
              · exact ihd u hu (by omega) v hv
              · have hu1 : u + 1 < q := by omega
                induction v with
                | zero =>
                  rw [laverVal_zero hu1, laverVal_zero ha, laverVal_succ ha]
                | succ w ihw =>
                  have hwq : w < q := by omega
                  have hw_res := ihw hwq
                  have huw_gt : u < laverVal q u w := laverVal_gt hu1
                  have huw_lt : laverVal q u w < q := laverVal_lt hq1
                  have hau_lt : laverVal p a u < p := laverVal_lt hp
                  have haw_lt : laverVal p a w < p := laverVal_lt hp
                  have ha0_lt : laverVal p a 0 < p := laverVal_lt hp
                  have hf_succ : laverVal p a (w + 1) = laverVal p (laverVal p a w) (laverVal p a 0) := by
                    rw [laverVal_succ ha, laverVal_zero ha]
                  rw [hf_succ, hdist (laverVal p a u) (laverVal p a w) (laverVal p a 0) hau_lt haw_lt ha0_lt,
                    hw_res, laverVal_zero ha, ← laverVal_succ ha,
                    ihd (laverVal q u w) huw_lt (by omega) (u + 1) hu1, laverVal_succ hu1]
          have hhom : ∀ u v, u < q → v < q →
              laverVal p (laverVal p a u) (laverVal p a v) = laverVal p a (laverVal q u v) :=
            fun u v hu hv => hhom_down (q - 1 - u) u hu (Nat.le_refl _) v hv
          have hq_abs_all : ∀ u, u < q → laverVal q u (q - 1) = q - 1 := by
            intro u hu
            have hinj : laverVal p a (laverVal q u (q - 1)) = laverVal p a (q - 1) := by
              rw [← hhom u (q - 1) hu (by omega), hq_abs, habs (laverVal p a u) (laverVal_lt hp)]
            by_contra hne
            have hlt1 : laverVal q u (q - 1) < q := laverVal_lt hq1
            rcases Nat.lt_trichotomy (laverVal q u (q - 1)) (q - 1) with hlt | heq | hgt
            · have := hsm _ _ hlt (by omega)
              omega
            · exact hne heq
            · omega
          have hq_dist_all : ∀ u v w, u < q → v < q → w < q →
              laverVal q u (laverVal q v w) = laverVal q (laverVal q u v) (laverVal q u w) := by
            intro u v w hu hv hw
            have h1 := hhom u (laverVal q v w) hu (laverVal_lt hq1)
            have h2 := hhom v w hv hw
            have h3 := hhom (laverVal q u v) (laverVal q u w) (laverVal_lt hq1) (laverVal_lt hq1)
            have h4 := hhom u v hu hv
            have h5 := hhom u w hu hw
            have hd := hdist (laverVal p a u) (laverVal p a v) (laverVal p a w)
              (laverVal_lt hp) (laverVal_lt hp) (laverVal_lt hp)
            rw [h2, h1, h4, h5, h3] at hd
            by_contra hne
            rcases Nat.lt_trichotomy (laverVal q u (laverVal q v w)) (laverVal q (laverVal q u v) (laverVal q u w)) with hlt | heq | hgt
            · have := hsm _ _ hlt (laverVal_lt hq1)
              omega
            · exact hne heq
            · have := hsm _ _ hgt (laverVal_lt hq1)
              omega
          obtain ⟨r, hr⟩ := ihp q hq_lt hq1 hq_abs_all hq_dist_all
          have hmod_top : (p - 1) % q = q - 1 := by
            have heq : laverVal p a ((p - 1) % q) = laverVal p a (q - 1) := by
              rw [← laverVal_mod_period ha hq1 hq_abs (p - 1), habs a (by omega), hq_abs]
            have hlt_q : (p - 1) % q < q := Nat.mod_lt _ hq1
            by_contra hne
            rcases Nat.lt_trichotomy ((p - 1) % q) (q - 1) with hlt | heq2 | hgt
            · have := hsm _ _ hlt (by omega)
              omega
            · exact hne heq2
            · omega
          have hq_div_p : q ∣ p := by
            have hdiv := Nat.div_add_mod (p - 1) q
            rw [hmod_top] at hdiv
            refine ⟨(p - 1) / q + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have hrk : r ≤ k := by
            by_contra hgt
            have hkr : k < r := by omega
            have h2k_lt : 2 ^ k < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hkr
            obtain ⟨c, hc⟩ := hq_div_p
            have hpow_div : 2 ^ (k + 1) ∣ 2 ^ r := by
              rw [← Nat.pow_sub_mul_pow 2 hkr]
              exact ⟨2 ^ (r - (k + 1)), by rw [Nat.mul_comm]⟩
            have h2kp : 2 ^ (k + 1) ∣ p := Nat.dvd_trans hpow_div ⟨c, by rw [hc, hr]⟩
            obtain ⟨d, hd⟩ := h2kp
            have hpm' : 2 ^ k * m = 2 ^ k * (2 * d) := by
              calc 2 ^ k * m = p := hpm.symm
                _ = 2 ^ (k + 1) * d := hd
                _ = 2 ^ k * 2 * d := by rw [Nat.pow_succ]
                _ = 2 ^ k * (2 * d) := Nat.mul_assoc _ _ _
            have hpos2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
            have hm_even : m = 2 * d := Nat.eq_of_mul_eq_mul_left hpos2k hpm'
            omega
          have hq_div_2k : q ∣ 2 ^ k := by
            rw [hr, ← Nat.pow_sub_mul_pow 2 hrk]
            exact ⟨2 ^ (k - r), by rw [Nat.mul_comm]⟩
          obtain ⟨t, ht⟩ := hq_div_2k
          have ht1 : 1 ≤ t := by
            have hpos2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
            exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at ht; omega)
          refine ⟨?_, ?_⟩
          · rw [laverVal_mod_period ha hq1 hq_abs (2 ^ k), ht, Nat.mul_comm, Nat.mul_mod_left,
              laverVal_zero ha]
          · rw [laverVal_mod_period ha hq1 hq_abs (2 ^ k - 1)]
            have hmod_2k : (2 ^ k - 1) % q = q - 1 := by
              have hqt : q ≤ q * t := Nat.le_mul_of_pos_right q ht1
              have : 2 ^ k - 1 = q * (t - 1) + (q - 1) := by
                rw [ht, Nat.mul_sub_left_distrib q t 1]
                omega
              rw [this, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_2k, hq_abs]
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        have ha_lt : (2 ^ k - 1) + 1 < p := by
          have : 3 * 2 ^ k ≤ 2 ^ k * m := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul_left (2 ^ k) hm3
          omega
        have htrace : ∀ j, j ≤ 2 ^ k - 1 → laverVal p (2 ^ k - 1) j = 2 ^ k + j := by
          intro j hj
          induction j with
          | zero =>
            rw [laverVal_zero ha_lt]
            omega
          | succ r ihr =>
            have hr_lt : r ≤ 2 ^ k - 1 := by omega
            have hr_val := ihr hr_lt
            have hstep_lt : (2 ^ k + r) + 1 < p := by
              have : 3 * 2 ^ k ≤ 2 ^ k * m := by
                rw [Nat.mul_comm]
                exact Nat.mul_le_mul_left (2 ^ k) hm3
              omega
            rw [laverVal_succ ha_lt, hr_val]
            have h2k_eq : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
            rw [h2k_eq, (hq_div (2 ^ k + r) hstep_lt).1]
            omega
        have h1 := htrace (2 ^ k - 1) (Nat.le_refl _)
        have h2 := (hq_div (2 ^ k - 1) ha_lt).2
        have h3 : 3 * 2 ^ k ≤ p := by
          rw [hpm, Nat.mul_comm]
          exact Nat.mul_le_mul_left (2 ^ k) hm3
        omega

/-- Downward induction proving `laverVal (2 ^ n) x (2 ^ n - 1) = 2 ^ n - 1` and
left self-distributivity for all `x < 2 ^ n`. -/
private theorem laverVal_pow2_props (n : Nat) :
    ∀ d x, x < 2 ^ n → 2 ^ n - 1 - x ≤ d →
      laverVal (2 ^ n) x (2 ^ n - 1) = 2 ^ n - 1 ∧
      (∀ y z, y < 2 ^ n → z < 2 ^ n →
        laverVal (2 ^ n) x (laverVal (2 ^ n) y z) =
        laverVal (2 ^ n) (laverVal (2 ^ n) x y) (laverVal (2 ^ n) x z)) := by
  have hN : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  intro d
  induction d with
  | zero =>
    intro x hx hd
    have hx_top : x = 2 ^ n - 1 := by omega
    subst hx_top
    refine ⟨laverVal_top (by omega), fun y z hy hz => ?_⟩
    rw [laverVal_top (laverVal_lt hN), laverVal_top hy, laverVal_top hz]
  | succ d ihd =>
    intro x hx hd
    by_cases htop : x = 2 ^ n - 1
    · exact ihd x hx (by omega)
    · have hx1 : x + 1 < 2 ^ n := by omega
      have hih : ∀ u, x < u → u < 2 ^ n →
          laverVal (2 ^ n) u (2 ^ n - 1) = 2 ^ n - 1 ∧
          (∀ y z, y < 2 ^ n → z < 2 ^ n →
            laverVal (2 ^ n) u (laverVal (2 ^ n) y z) =
            laverVal (2 ^ n) (laverVal (2 ^ n) u y) (laverVal (2 ^ n) u z)) := by
        intro u hxu huN
        exact ihd u huN (by omega)
      obtain ⟨p, hp1, hp_le, hp_abs, hp_before⟩ := exists_period hx1
      have hsm := laverVal_strict_mono hx1 hp_before
      have hhom_down : ∀ d' u, u < p → p - 1 - u ≤ d' → ∀ v, v < p →
          laverVal (2 ^ n) (laverVal (2 ^ n) x u) (laverVal (2 ^ n) x v) =
          laverVal (2 ^ n) x (laverVal p u v) := by
        intro d'
        induction d' with
        | zero =>
          intro u hu hdu v hv
          have hu_top : u = p - 1 := by omega
          subst hu_top
          rw [hp_abs, laverVal_top (laverVal_lt hN), laverVal_top hv]
        | succ d' ihd' =>
          intro u hu hdu v hv
          by_cases hu_top : u = p - 1
          · exact ihd' u hu (by omega) v hv
          · have hu1 : u + 1 < p := by omega
            induction v with
            | zero =>
              rw [laverVal_zero hu1, laverVal_zero hx1, laverVal_succ hx1]
            | succ w ihw =>
              have hwp : w < p := by omega
              have hw_res := ihw hwp
              have huw_gt : u < laverVal p u w := laverVal_gt hu1
              have huw_lt : laverVal p u w < p := laverVal_lt hp1
              have hxu_gt : x < laverVal (2 ^ n) x u := laverVal_gt hx1
              have hxu_lt : laverVal (2 ^ n) x u < 2 ^ n := laverVal_lt hN
              have hxw_lt : laverVal (2 ^ n) x w < 2 ^ n := laverVal_lt hN
              have hx0_lt : laverVal (2 ^ n) x 0 < 2 ^ n := laverVal_lt hN
              have hf_succ : laverVal (2 ^ n) x (w + 1) =
                  laverVal (2 ^ n) (laverVal (2 ^ n) x w) (laverVal (2 ^ n) x 0) := by
                rw [laverVal_succ hx1, laverVal_zero hx1]
              rw [hf_succ, (hih (laverVal (2 ^ n) x u) hxu_gt hxu_lt).2
                (laverVal (2 ^ n) x w) (laverVal (2 ^ n) x 0) hxw_lt hx0_lt,
                hw_res, laverVal_zero hx1, ← laverVal_succ hx1,
                ihd' (laverVal p u w) huw_lt (by omega) (u + 1) hu1, laverVal_succ hu1]
      have hhom : ∀ u v, u < p → v < p →
          laverVal (2 ^ n) (laverVal (2 ^ n) x u) (laverVal (2 ^ n) x v) =
          laverVal (2 ^ n) x (laverVal p u v) :=
        fun u v hu hv => hhom_down (p - 1 - u) u hu (Nat.le_refl _) v hv
      have hp_abs_all : ∀ u, u < p → laverVal p u (p - 1) = p - 1 := by
        intro u hu
        have hxu_gt : x < laverVal (2 ^ n) x u := laverVal_gt hx1
        have hxu_lt : laverVal (2 ^ n) x u < 2 ^ n := laverVal_lt hN
        have hinj : laverVal (2 ^ n) x (laverVal p u (p - 1)) =
            laverVal (2 ^ n) x (p - 1) := by
          rw [← hhom u (p - 1) hu (by omega), hp_abs, (hih _ hxu_gt hxu_lt).1]
        by_contra hne
        have hlt1 : laverVal p u (p - 1) < p := laverVal_lt hp1
        rcases Nat.lt_trichotomy (laverVal p u (p - 1)) (p - 1) with hlt | heq | hgt
        · have := hsm _ _ hlt (by omega)
          omega
        · exact hne heq
        · omega
      have hp_dist_all : ∀ u v w, u < p → v < p → w < p →
          laverVal p u (laverVal p v w) = laverVal p (laverVal p u v) (laverVal p u w) := by
        intro u v w hu hv hw
        have h1 := hhom u (laverVal p v w) hu (laverVal_lt hp1)
        have h2 := hhom v w hv hw
        have h3 := hhom (laverVal p u v) (laverVal p u w) (laverVal_lt hp1) (laverVal_lt hp1)
        have h4 := hhom u v hu hv
        have h5 := hhom u w hu hw
        have hxu_gt : x < laverVal (2 ^ n) x u := laverVal_gt hx1
        have hxu_lt : laverVal (2 ^ n) x u < 2 ^ n := laverVal_lt hN
        have hd := (hih _ hxu_gt hxu_lt).2 (laverVal (2 ^ n) x v) (laverVal (2 ^ n) x w)
          (laverVal_lt hN) (laverVal_lt hN)
        rw [h2, h1, h4, h5, h3] at hd
        by_contra hne
        rcases Nat.lt_trichotomy (laverVal p u (laverVal p v w)) (laverVal p (laverVal p u v) (laverVal p u w)) with hlt | heq | hgt
        · have := hsm _ _ hlt (laverVal_lt hp1)
          omega
        · exact hne heq
        · have := hsm _ _ hgt (laverVal_lt hp1)
          omega
      obtain ⟨r, hr⟩ := laver_size_pow_two p hp1 hp_abs_all hp_dist_all
      have hrn : r ≤ n := by
        by_contra hgt
        have hnr : n < r := by omega
        have : 2 ^ n < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hnr
        omega
      have hp_div : p ∣ 2 ^ n := by
        rw [hr, ← Nat.pow_sub_mul_pow 2 hrn]
        exact ⟨2 ^ (n - r), by rw [Nat.mul_comm]⟩
      obtain ⟨c, hc⟩ := hp_div
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hc; omega)
      have hmod : (2 ^ n - 1) % p = p - 1 := by
        have hrew : 2 ^ n - 1 = p * (c - 1) + (p - 1) := by
          rw [hc]
          have := Nat.mul_sub_left_distrib p c 1
          omega
        rw [hrew, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hx_abs : laverVal (2 ^ n) x (2 ^ n - 1) = 2 ^ n - 1 := by
        rw [laverVal_mod_period hx1 hp1 hp_abs (2 ^ n - 1), hmod, hp_abs]
      refine ⟨hx_abs, laverVal_distrib_of_abs hN hx hx_abs (fun u hu1 hu2 => (hih u hu1 hu2).2)⟩

/-- Construct the classical Laver table `A n` as a `LaverAlg`. -/
private def classicalLaver (n : Nat) : LaverAlg where
  size := 2 ^ n
  size_pos := Nat.pow_pos (by decide : 0 < 2)
  op x y := ⟨laverVal (2 ^ n) x.val y.val, laverVal_lt (Nat.pow_pos (by decide : 0 < 2))⟩
  one := ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩
  abs := ⟨2 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1)⟩
  left_distrib x y z := by
    apply Fin.ext
    exact (laverVal_pow2_props n (2 ^ n - 1 - x.val) x.val x.isLt (Nat.le_refl _)).2
      y.val z.val y.isLt z.isLt
  abs_left x := by
    apply Fin.ext
    exact laverVal_top x.isLt
  abs_right x := by
    apply Fin.ext
    exact (laverVal_pow2_props n (2 ^ n - 1 - x.val) x.val x.isLt (Nat.le_refl _)).1

private theorem classicalLaver_spec (n : Nat) : IsClassicalLaverTable n (classicalLaver n) := by
  refine ⟨rfl, rfl, rfl, fun x => ?_⟩
  exact laverVal_zero_mod (Nat.pow_pos (by decide : 0 < 2)) x.isLt

/-! ## 2. Uniqueness of the Classical Laver Table Operation -/

private theorem laver_op_unique (n : Nat)
    (op₁ op₂ : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n))
    (hd₁ : ∀ x y z, op₁ x (op₁ y z) = op₁ (op₁ x y) (op₁ x z))
    (hd₂ : ∀ x y z, op₂ x (op₂ y z) = op₂ (op₂ x y) (op₂ x z))
    (h1₁ : ∀ x : Fin (2 ^ n),
      (op₁ x ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩).val = (x.val + 1) % (2 ^ n))
    (h1₂ : ∀ x : Fin (2 ^ n),
      (op₂ x ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩).val = (x.val + 1) % (2 ^ n)) :
    op₁ = op₂ := by
  have hN : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  let zeroFin : Fin (2 ^ n) := ⟨0, hN⟩
  have heq_laver : ∀ (op : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)),
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      (∀ x : Fin (2 ^ n), (op x zeroFin).val = (x.val + 1) % (2 ^ n)) →
      ∀ x y : Fin (2 ^ n), (op x y).val = laverVal (2 ^ n) x.val y.val := by
    intro op hd h1
    have htop_op : ∀ y : Fin (2 ^ n), op ⟨2 ^ n - 1, Nat.sub_lt hN (by decide : 0 < 1)⟩ y = y := by
      intro y
      rcases y with ⟨yv, hy⟩
      induction yv with
      | zero =>
        apply Fin.ext
        rw [h1]
        have hsum : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hN
        rw [hsum, Nat.mod_self]
      | succ k ihk =>
        have hkN : k < 2 ^ n := by omega
        have hsucc : (⟨k + 1, hy⟩ : Fin (2 ^ n)) = op ⟨k, hkN⟩ zeroFin := by
          apply Fin.ext
          rw [h1, Nat.mod_eq_of_lt hy]
        have h0_top : op ⟨2 ^ n - 1, Nat.sub_lt hN (by decide : 0 < 1)⟩ zeroFin = zeroFin := by
          apply Fin.ext
          rw [h1]
          have hsum : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hN
          rw [hsum, Nat.mod_self]
        rw [hsucc, hd, ihk hkN, h0_top]
    have hdown : ∀ d, ∀ x y : Fin (2 ^ n), 2 ^ n - 1 - x.val ≤ d →
        (op x y).val = laverVal (2 ^ n) x.val y.val := by
      intro d
      induction d with
      | zero =>
        intro x y hd0
        have hx_top : x = ⟨2 ^ n - 1, Nat.sub_lt hN (by decide : 0 < 1)⟩ :=
          Fin.ext (by change x.val = 2 ^ n - 1; have := x.isLt; omega)
        subst hx_top
        rw [htop_op y, laverVal_top y.isLt]
      | succ d ihd =>
        intro x y hdx
        by_cases hx_top : x.val = 2 ^ n - 1
        · exact ihd x y (by omega)
        · have hx1 : x.val + 1 < 2 ^ n := by omega
          rcases y with ⟨yv, hy⟩
          induction yv with
          | zero =>
            rw [h1, laverVal_zero_mod hN x.isLt]
          | succ k ihk =>
            have hkN : k < 2 ^ n := by omega
            have hsucc : (⟨k + 1, hy⟩ : Fin (2 ^ n)) = op ⟨k, hkN⟩ zeroFin := by
              apply Fin.ext
              rw [h1, Nat.mod_eq_of_lt hy]
            have hxk_val : (op x ⟨k, hkN⟩).val = laverVal (2 ^ n) x.val k := ihk hkN
            have hxk_gt : x.val < (op x ⟨k, hkN⟩).val := by
              rw [hxk_val]
              exact laverVal_gt hx1
            have hx0_val : (op x zeroFin).val = x.val + 1 := by
              rw [h1, Nat.mod_eq_of_lt hx1]
            have hstep : (op x ⟨k + 1, hy⟩).val = (op (op x ⟨k, hkN⟩) (op x zeroFin)).val := by
              rw [hsucc, hd]
            rw [hstep, ihd (op x ⟨k, hkN⟩) (op x zeroFin) (by omega),
              hxk_val, hx0_val, ← laverVal_succ hx1]
    intro x y
    exact hdown (2 ^ n - 1 - x.val) x y (Nat.le_refl _)
  funext x y
  apply Fin.ext
  rw [heq_laver op₁ hd₁ h1₁ x y, heq_laver op₂ hd₂ h1₂ x y]

/-! ## 3. Quotient Hierarchy and Critical Simplicity of `A 0` -/

private theorem laverVal_mod_pow2 (n : Nat) :
    ∀ d x y, x < 2 ^ (n + 1) → 2 ^ (n + 1) - 1 - x ≤ d →
      laverVal (2 ^ (n + 1)) x y % 2 ^ n = laverVal (2 ^ n) (x % 2 ^ n) (y % 2 ^ n) := by
  have hN : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have hN1 : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide : 0 < 2)
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  intro d
  induction d with
  | zero =>
    intro x y hx hd
    have hx_top : x = 2 ^ (n + 1) - 1 := by omega
    subst hx_top
    have hmod_x : (2 ^ (n + 1) - 1) % 2 ^ n = 2 ^ n - 1 := by
      have hrew : 2 ^ (n + 1) - 1 = 2 ^ n * 1 + (2 ^ n - 1) := by omega
      rw [hrew, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_x, laverVal_top (Nat.mod_lt y hN)]
    unfold laverVal
    have hnot : ¬ ((2 ^ (n + 1) - 1) + 1 < 2 ^ (n + 1)) := by omega
    rw [dif_neg hnot, Nat.mod_mod_of_dvd y ⟨2, by rw [h2pow, Nat.mul_comm]⟩]
  | succ d ihd =>
    intro x y hx hd
    by_cases htop : x = 2 ^ (n + 1) - 1
    · exact ihd x y hx (by omega)
    · have hx1 : x + 1 < 2 ^ (n + 1) := by omega
      induction y with
      | zero =>
        rw [laverVal_zero hx1, Nat.zero_mod, laverVal_zero_mod hN (Nat.mod_lt x hN)]
        exact (Nat.mod_add_mod x (2 ^ n) 1).symm
      | succ k ihk =>
        have hz_gt : x < laverVal (2 ^ (n + 1)) x k := laverVal_gt hx1
        have hz_lt : laverVal (2 ^ (n + 1)) x k < 2 ^ (n + 1) := laverVal_lt hN1
        rw [laverVal_succ hx1, ihd (laverVal (2 ^ (n + 1)) x k) (x + 1) hz_lt (by omega), ihk]
        by_cases hxm : x % 2 ^ n = 2 ^ n - 1
        · have hx1m : (x + 1) % 2 ^ n = 0 := by
            have := Nat.mod_add_mod x (2 ^ n) 1
            rw [hxm] at this
            have hsum : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hN
            rw [← this, hsum, Nat.mod_self]
          rw [hxm, hx1m, laverVal_top (Nat.mod_lt k hN), laverVal_top (Nat.mod_lt (k + 1) hN),
            laverVal_zero_mod hN (Nat.mod_lt k hN)]
          exact Nat.mod_add_mod k (2 ^ n) 1
        · have hx1m : (x + 1) % 2 ^ n = x % 2 ^ n + 1 := by
            have := Nat.mod_add_mod x (2 ^ n) 1
            have hlt : x % 2 ^ n + 1 < 2 ^ n := by
              have := Nat.mod_lt x hN
              omega
            rw [← this, Nat.mod_eq_of_lt hlt]
          have hxm1 : x % 2 ^ n + 1 < 2 ^ n := by
            have := Nat.mod_lt x hN
            omega
          rw [hx1m, ← laverVal_succ hxm1]
          by_cases hkm : k % 2 ^ n = 2 ^ n - 1
          · have hk1m : (k + 1) % 2 ^ n = 0 := by
              have := Nat.mod_add_mod k (2 ^ n) 1
              rw [hkm] at this
              have hsum : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hN
              rw [← this, hsum, Nat.mod_self]
            rw [hkm, hk1m, laverVal_zero hxm1]
            have hlt_k : k % 2 ^ n + 1 = 2 ^ n := by omega
            rw [laverVal_succ hxm1, (laverVal_pow2_props n (2 ^ n - 1 - x % 2 ^ n) (x % 2 ^ n) (Nat.mod_lt x hN) (Nat.le_refl _)).1,
              laverVal_top hxm1]
          · have hk1m : (k + 1) % 2 ^ n = k % 2 ^ n + 1 := by
              have := Nat.mod_add_mod k (2 ^ n) 1
              have hlt : k % 2 ^ n + 1 < 2 ^ n := by
                have := Nat.mod_lt k hN
                omega
              rw [← this, Nat.mod_eq_of_lt hlt]
            rw [hk1m]

private theorem classicalLaver_quotient (n : Nat) :
    IsQuotient (classicalLaver n) (classicalLaver (n + 1)) := by
  have hN : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨{
    toFun := fun x => ⟨x.val % 2 ^ n, Nat.mod_lt x.val hN⟩
    map_op := fun a b => by
      apply Fin.ext
      dsimp only [classicalLaver]
      exact laverVal_mod_pow2 n (2 ^ (n + 1) - 1 - a.val) a.val b.val a.isLt (Nat.le_refl _)
    map_one := by
      apply Fin.ext
      exact Nat.zero_mod (2 ^ n)
    map_abs := by
      apply Fin.ext
      dsimp only [classicalLaver]
      have hrew : 2 ^ (n + 1) - 1 = 2 ^ n * 1 + (2 ^ n - 1) := by omega
      rw [hrew, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  }, fun y => ?_⟩
  refine ⟨⟨y.val, by have hy := y.isLt; change y.val < 2 ^ n at hy; dsimp only [classicalLaver]; omega⟩, ?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt y.isLt

private theorem classicalLaver_zero_criticallySimple : IsCriticallySimple (classicalLaver 0) := by
  intro c ⟨x, y, hxy, _⟩
  exfalso
  apply hxy
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  change x.val < 2 ^ 0 at hx
  change y.val < 2 ^ 0 at hy
  omega

private theorem classicalLaver_zero_quotient_all (X : LaverAlg) :
    IsQuotient (classicalLaver 0) X := by
  refine ⟨{
    toFun := fun _ => ⟨0, by decide⟩
    map_op := fun _ _ => rfl
    map_one := rfl
    map_abs := rfl
  }, fun y => ?_⟩
  refine ⟨⟨0, X.size_pos⟩, ?_⟩
  apply Fin.ext
  have hy := y.isLt
  change y.val < 2 ^ 0 at hy
  change 0 = y.val
  omega

/-! ## 4. Calibration Monotonicity and Efficient Calibrations -/

private theorem inClassA_classical (n : Nat) : InClassA classicalLaver (classicalLaver n) := by
  refine ⟨n, classicalLaver n, ?_, ?_⟩
  · refine ⟨{
      toFun := id
      map_op := fun _ _ => rfl
      map_one := rfl
      map_abs := rfl
    }, fun _ _ h => h⟩
  · refine ⟨{
      toFun := id
      map_op := fun _ _ => rfl
      map_one := rfl
      map_abs := rfl
    }, fun y => ⟨y, rfl⟩⟩

private theorem calibration_monotone {lam : Nat} {φ : LaverAlg → Fin lam}
    (hcal : IsCalibration classicalLaver lam φ) :
    (∀ X, InClassA classicalLaver X → (φ (classicalLaver 0)).val ≤ (φ X).val) ∧
    (∀ n, (φ (classicalLaver n)).val ≤ (φ (classicalLaver (n + 1))).val) := by
  refine ⟨fun X hX => ?_, fun n => ?_⟩
  · exact hcal.2.2.1 (classicalLaver 0) X (inClassA_classical 0) hX (classicalLaver_zero_quotient_all X)
  · exact hcal.2.2.1 (classicalLaver n) (classicalLaver (n + 1))
      (inClassA_classical n) (inClassA_classical (n + 1)) (classicalLaver_quotient n)

private theorem exists_efficient_cal1 :
    ∃ φ₁ : LaverAlg → Fin 1, IsCalibration classicalLaver 1 φ₁ ∧ IsEfficient φ₁ := by
  let φ₁ : LaverAlg → Fin 1 := fun _ => ⟨0, by decide⟩
  refine ⟨φ₁, ⟨fun k => ⟨classicalLaver 0, inClassA_classical 0, Fin.ext (by omega)⟩,
    fun _ _ _ _ _ => Nat.le_refl 0,
    fun _ _ _ _ _ => Nat.le_refl 0,
    fun _ _ _ _ _ => Nat.le_refl 0⟩,
    ⟨1, 0, fun _ _ => 1, fun _ _ => false,
      fun _ _ => by simp,
      fun _ _ => Nat.le_refl 1,
      fun _ _ => by simp [φ₁]⟩⟩

private theorem exists_efficient_cal2 :
    ∃ φ₂ : LaverAlg → Fin 2, IsCalibration classicalLaver 2 φ₂ ∧ IsEfficient φ₂ := by
  let φ₂ : LaverAlg → Fin 2 := fun X => if X.size = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hval0 : φ₂ (classicalLaver 0) = ⟨0, by decide⟩ := by
    have hsz : (classicalLaver 0).size = 1 := rfl
    simp [φ₂, hsz]
  have hval1 : φ₂ (classicalLaver 1) = ⟨1, by decide⟩ := by
    have hsz : (classicalLaver 1).size = 2 := rfl
    simp [φ₂, hsz]
  refine ⟨φ₂, ⟨fun k => ?_, fun X Y _ _ hsub => ?_, fun X Y _ _ hquot => ?_, fun X Y _ _ href => ?_⟩,
    ⟨1, 0, fun _ _ => 1, fun X Y => decide ((φ₂ X).val < (φ₂ Y).val),
      fun _ _ => by simp,
      fun _ _ => Nat.le_refl 1,
      fun X Y => decide_eq_true_iff⟩⟩
  · by_cases hk : k.val = 0
    · exact ⟨classicalLaver 0, inClassA_classical 0, Fin.ext (by simp [hval0, hk])⟩
    · exact ⟨classicalLaver 1, inClassA_classical 1, Fin.ext (by simp [hval1]; omega)⟩
  · by_cases hY : Y.size = 1
    · rcases hsub with ⟨f, hinj⟩
      have hX1 : X.size = 1 := by
        by_contra hne
        have hX2 : 2 ≤ X.size := by have := X.size_pos; omega
        have heq := @hinj ⟨0, X.size_pos⟩ ⟨1, by omega⟩ (Fin.ext (by
          have h1 := (f.toFun ⟨0, X.size_pos⟩).isLt
          have h2 := (f.toFun ⟨1, by omega⟩).isLt
          omega))
        have h01 : (0 : Nat) = 1 := congrArg Fin.val heq
        omega
      simp [φ₂, hX1, hY]
    · by_cases hX : X.size = 1
      · simp [φ₂, hX, hY]
      · simp [φ₂, hX, hY]
  · by_cases hY : Y.size = 1
    · rcases hquot with ⟨f, hsurj⟩
      have hX1 : X.size = 1 := by
        by_contra hne
        have hX2 : 2 ≤ X.size := by have := X.size_pos; omega
        obtain ⟨a, ha⟩ := hsurj ⟨0, X.size_pos⟩
        obtain ⟨b, hb⟩ := hsurj ⟨1, by omega⟩
        have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
        subst hab
        rw [ha] at hb
        have h01 : (0 : Nat) = 1 := congrArg Fin.val hb
        omega
      simp [φ₂, hX1, hY]
    · by_cases hX : X.size = 1
      · simp [φ₂, hX, hY]
      · simp [φ₂, hX, hY]
  · by_cases hY : Y.size = 1
    · rcases href with ⟨f, hrefl⟩
      have hX1 : X.size = 1 := by
        by_contra hne
        have hX2 : 2 ≤ X.size := by have := X.size_pos; omega
        have h0 : (⟨0, X.size_pos⟩ : Fin X.size) = X.one :=
          hrefl _ (Fin.ext (by have := (f.toFun ⟨0, X.size_pos⟩).isLt; have := Y.one.isLt; omega))
        have h1 : (⟨1, by omega⟩ : Fin X.size) = X.one :=
          hrefl _ (Fin.ext (by have := (f.toFun ⟨1, by omega⟩).isLt; have := Y.one.isLt; omega))
        have h01 : (0 : Nat) = 1 := congrArg Fin.val (h0.trans h1.symm)
        omega
      simp [φ₂, hX1, hY]
    · by_cases hX : X.size = 1
      · simp [φ₂, hX, hY]
      · simp [φ₂, hX, hY]

private theorem main_proof : type_of% @OMA.S_mo_323943.main := by
  refine ⟨classicalLaver, classicalLaver_spec, laver_op_unique, classicalLaver_quotient,
    classicalLaver_zero_criticallySimple, fun X _ => classicalLaver_zero_quotient_all X,
    fun _ _ hcal => calibration_monotone hcal, exists_efficient_cal1, exists_efficient_cal2⟩

end OMA.P_mo_323943

theorem OMA.solution : type_of% @OMA.S_mo_323943.main := OMA.P_mo_323943.main_proof
