import OMAStatements.S_oeis_a265099
import Mathlib

open OMA.S_oeis_a265099

namespace A265

inductive Reach : ℕ → ℕ → ℕ → Prop
  | one : Reach 1 0 0
  | even {m m' h t} : Reach m h t → m' ≠ 1 → m' % 2 = 0 → m' / 2 = m → Reach m' (h+1) t
  | odd {m m' h t} : Reach m h t → m' ≠ 1 → m' % 2 = 1 → 3 * m' + 1 = m → Reach m' h (t+1)

lemma key {m h t} (H : Reach m h t) :
    (∃ N, collatzStep^[N] m = 1) ∧ steps m = h + t ∧ halvings m = h := by
  have aux : ∀ m m' : ℕ, (∃ N, collatzStep^[N] m = 1) → m' ≠ 1 → collatzStep m' = m →
      (∃ N, collatzStep^[N] m' = 1) ∧ steps m' = steps m + 1 ∧
      halvings m' = halvings m + (if m' % 2 = 0 then 1 else 0) := by
    intro m m' hm h1 hs
    have hm' : ∃ N, collatzStep^[N] m' = 1 := by
      obtain ⟨N, hN⟩ := hm
      exact ⟨N+1, by rw [Function.iterate_succ_apply, hs]; exact hN⟩
    have hst : steps m' = steps m + 1 := by
      have a : collatzStep^[steps m] m = 1 := Nat.sInf_mem (s := {t | collatzStep^[t] m = 1}) hm
      have b : collatzStep^[steps m'] m' = 1 := Nat.sInf_mem (s := {t | collatzStep^[t] m' = 1}) hm'
      have c : steps m' ≤ steps m + 1 := by
        apply Nat.sInf_le
        show collatzStep^[steps m + 1] m' = 1
        rw [Function.iterate_succ_apply, hs]; exact a
      have d : steps m' ≠ 0 := by
        intro h0
        rw [h0] at b
        exact h1 b
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero d
      have e : steps m ≤ p := by
        apply Nat.sInf_le
        show collatzStep^[p] m = 1
        rw [hp, Function.iterate_succ_apply, hs] at b; exact b
      omega
    refine ⟨hm', hst, ?_⟩
    unfold halvings
    rw [hst, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have : ((fun i => decide (collatzStep^[i] m' % 2 = 0)) ∘ Nat.succ)
        = (fun i => decide (collatzStep^[i] m % 2 = 0)) := by
      funext i
      simp only [Function.comp, Function.iterate_succ_apply, hs]
    rw [this]
    by_cases hp : m' % 2 = 0
    · simp [hp]
    · simp [hp]
  induction H with
  | one =>
    have : steps 1 = 0 := by
      have : steps 1 ≤ 0 := Nat.sInf_le (by simp)
      omega
    refine ⟨⟨0, rfl⟩, this, ?_⟩
    unfold halvings
    rw [this]; rfl
  | @even m m' h t _ h1 hp hd ih =>
    obtain ⟨a, b, c⟩ := aux m m' ih.1 h1 (by unfold collatzStep; rw [if_pos hp]; exact hd)
    refine ⟨a, by omega, ?_⟩
    rw [c, if_pos hp, ih.2.2]
  | @odd m m' h t _ h1 hp hd ih =>
    have hp' : ¬ m' % 2 = 0 := by omega
    obtain ⟨a, b, c⟩ := aux m m' ih.1 h1 (by unfold collatzStep; rw [if_neg hp']; exact hd)
    refine ⟨a, by omega, ?_⟩
    rw [c, if_neg hp', ih.2.2, add_zero]

def Good (m : ℕ) (c : ℝ) : Prop :=
  ∃ h t, Reach m h t ∧ (2:ℝ)^h / 3^t = m + c

lemma dbl {m c} (hm : 1 ≤ m) (H : Good m c) (a : ℕ) : Good (2^a * m) (2^a * c) := by
  induction a with
  | zero => simpa using H
  | succ a ih =>
    obtain ⟨h, t, R, v⟩ := ih
    have p : 1 ≤ 2^a * m := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : 2^(a+1) * m = 2 * (2^a * m) := by ring
    refine ⟨h+1, t, Reach.even R ?_ ?_ ?_, ?_⟩
    · omega
    · omega
    · omega
    · rw [pow_succ, mul_div_right_comm, v, e]
      push_cast; ring

lemma oddstep {m c a k} (hm : 1 ≤ m) (H : Good m c) (ha : 1 ≤ a) (hk : 3*k+1 = 2^a*m)
    (hk1 : k ≠ 1) : Good k ((2^a * c + 1)/3) := by
  obtain ⟨h, t, R, v⟩ := dbl hm H a
  have : 2^a * m % 2 = 0 := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add, pow_one, mul_assoc]; omega
  refine ⟨h, t+1, Reach.odd R hk1 (by omega) hk, ?_⟩
  rw [pow_succ, ← div_div, v, ← hk]
  push_cast; ring

noncomputable def f (c : ℝ) (a : ℕ) : ℝ := (2^a * c + 1)/3

lemma chain (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    ∃ r : ℕ, ∀ m c, 3 ≤ m → Good m c → m ≡ r [MOD 3^l.length] →
      ∃ k, 3 ≤ k ∧ Good k (l.foldl f c) := by
  induction l with
  | nil => exact ⟨0, fun m c h g _ => ⟨m, h, g⟩⟩
  | cons a l ih =>
    obtain ⟨r', hr⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have ha : 1 ≤ a := hl a List.mem_cons_self
    obtain ⟨u, hu⟩ : ∃ u, 2 * u = 3^(l.length+1) + 1 := by
      have : Odd (3^(l.length+1)) := Odd.pow (by decide)
      obtain ⟨w, hw⟩ := this
      exact ⟨w+1, by omega⟩
    refine ⟨(3*r'+1) * u^a, fun m c hm g hmod => ?_⟩
    rw [List.length_cons] at hmod
    have h2u : 2 * u ≡ 1 [MOD 3^(l.length+1)] := by
      rw [hu]; exact Nat.add_modEq_left
    have h1 : 2^a * m ≡ 3*r'+1 [MOD 3^(l.length+1)] := by
      have h3 := hmod.mul_left (2^a)
      have e : 2^a * ((3*r'+1) * u^a) = (2*u)^a * (3*r'+1) := by rw [mul_pow]; ring
      rw [e] at h3
      have h4 := (h2u.pow a).mul_right (3*r'+1)
      rw [one_pow, one_mul] at h4
      exact h3.trans h4
    have h3 : 2^a * m % 3 = 1 := by
      have := h1.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _))
      unfold Nat.ModEq at this
      omega
    obtain ⟨k, hk⟩ : ∃ k, 3*k+1 = 2^a*m := ⟨2^a*m/3, by omega⟩
    have hk' : k ≡ r' [MOD 3^l.length] := by
      rw [← hk, pow_succ'] at h1
      exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' 1 h1)
    have h2 : 2 * m ≤ 2^a * m := by
      apply Nat.mul_le_mul_right
      calc 2 = 2^1 := rfl
        _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
    have h4 : 2^a*m % 2 = 0 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [pow_add, pow_one, mul_assoc]; omega
    have hk3 : 3 ≤ k := by omega
    have g' := oddstep (by omega) g ha hk (by omega)
    exact hr k _ hk3 g' hk'

lemma binom (x : ℤ) (e : ℕ) : ∃ z, (1+x)^e = 1 + e*x + x^2*z := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + e + x*z, ?_⟩
    rw [pow_succ, hz]; push_cast; ring

lemma four (L : ℕ) : ∃ w : ℤ, (4:ℤ)^(3^L) = 1 + 3^(L+1) * (1 + 3*w) := by
  induction L with
  | zero => exact ⟨0, by norm_num⟩
  | succ L ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 3^L*(1+3*w)^2 + 3^L * 3^L * (1+3*w)^3, ?_⟩
    rw [pow_succ 3 L, pow_mul, hw]
    ring

lemma log4 (L r : ℕ) : ∃ s : ℕ, (3:ℤ)^(L+1) ∣ 4^s - (3*r+1) := by
  induction L with
  | zero => exact ⟨0, ⟨-r, by ring⟩⟩
  | succ L ih =>
    obtain ⟨s, d, hd⟩ := ih
    obtain ⟨w, hw⟩ := four L
    obtain ⟨q, hq⟩ : (3:ℤ) ∣ 4^s - 1 := by
      have := sub_dvd_pow_sub_pow (4:ℤ) 1 s
      simpa using this
    obtain ⟨e, he⟩ : ∃ e : ℕ, (3:ℤ) ∣ d + e := ⟨((-d) % 3).toNat, by omega⟩
    obtain ⟨y, hy⟩ := he
    obtain ⟨z, hz⟩ := binom (3^(L+1) * (1+3*w)) e
    refine ⟨s + 3^L * e, y + e*w + q*e*(1+3*w) + 4^s * 3^L * (1+3*w)^2 * z, ?_⟩
    rw [pow_add, pow_mul, hw, hz]
    have h1 : (4:ℤ)^s = 1 + 3*q := by omega
    have h2 : d = 3*y - e := by omega
    have h3 : (3*r+1 : ℤ) = 4^s - 3^(L+1)*d := by omega
    rw [h3, h2, h1]
    ring

lemma start (L r : ℕ) : ∃ m, 3 ≤ m ∧ Good m (1/3) ∧ m ≡ r [MOD 3^L] := by
  obtain ⟨s0, h0⟩ := log4 L r
  obtain ⟨w, hw⟩ := four L
  set s := s0 + 3^L * 2 with hs
  have hd : (3:ℤ)^(L+1) ∣ 4^s - (3*r+1) := by
    have : (4:ℤ)^s - (3*r+1) = (4^s0 - (3*r+1)) + 4^s0 * ((4^(3^L))^2 - 1) := by
      rw [hs, pow_add, pow_mul]; ring
    rw [this]
    apply dvd_add h0
    apply Dvd.dvd.mul_left
    rw [hw]
    exact ⟨(1+3*w) * (2 + 3^(L+1)*(1+3*w)), by ring⟩
  have hs2 : 2 ≤ s := by
    have : 1 ≤ 3^L := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h4 : 4^s % 3 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨m, hm⟩ : ∃ m, 3*m+1 = 4^s := ⟨4^s/3, by omega⟩
  have h16 : 16 ≤ 4^s := by
    calc 16 = 4^2 := rfl
      _ ≤ 4^s := Nat.pow_le_pow_right (by norm_num) hs2
  have hm3 : 3 ≤ m := by omega
  refine ⟨m, hm3, ?_, ?_⟩
  · have g1 : Good 1 0 := ⟨0, 0, Reach.one, by norm_num⟩
    have e : 3*m+1 = 2^(2*s) * 1 := by rw [pow_mul, mul_one]; exact hm
    have := oddstep le_rfl g1 (by omega : 1 ≤ 2*s) e (by omega)
    simpa using this
  · have hm' : (3:ℤ)*m+1 = 4^s := by exact_mod_cast hm
    rw [← hm', pow_succ'] at hd
    have : (3:ℤ) * m + 1 - (3*r+1) = 3 * ((m:ℤ) - r) := by ring
    rw [this] at hd
    have h5 := (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).1 hd
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd]
    exact_mod_cast h5

lemma all_good (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) : ∃ k, 3 ≤ k ∧ Good k (l.foldl f (1/3)) := by
  obtain ⟨r, hr⟩ := chain l hl
  obtain ⟨m, hm, g, hmod⟩ := start l.length r
  exact hr m _ hm g hmod

lemma f2 (i : ℕ) : (List.replicate i 2).foldl f (1/3) + 1 = (4/3:ℝ)^(i+1) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [List.replicate_succ', List.foldl_append, pow_succ, ← ih]
    simp only [List.foldl_cons, List.foldl_nil, f]
    ring

lemma f1 (j : ℕ) (c : ℝ) : (List.replicate j 1).foldl f c - 1 = (2/3:ℝ)^j * (c - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', List.foldl_append, pow_succ']
    simp only [List.foldl_cons, List.foldl_nil, f]
    rw [mul_assoc, ← ih]
    ring

lemma approx (x y : ℝ) (hxy : x < y) (J : ℕ) : ∃ I j : ℕ, J ≤ I ∧ J ≤ j ∧
    x < I * Real.log (4/3) - j * Real.log (3/2) ∧
    I * Real.log (4/3) - j * Real.log (3/2) < y := by
  set α := Real.log (4/3) with hα
  set β := Real.log (3/2) with hβ
  have a0 : 0 < α := Real.log_pos (by norm_num)
  have b0 : 0 < β := Real.log_pos (by norm_num)
  have indep : ∀ p q : ℕ, 0 < p → (p:ℝ) * α - q * β ≠ 0 := by
    intro p q hp h
    have h1 : Real.log ((4/3)^p) = Real.log ((3/2)^q) := by
      rw [Real.log_pow, Real.log_pow, ← hα, ← hβ]; linarith
    have h2 : ((4:ℝ)/3)^p = (3/2)^q :=
      Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h1
    rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)] at h2
    have h3 : 4^p * 2^q = 3^q * 3^p := by exact_mod_cast h2
    have h4 : 2 ∣ 4^p * 2^q := Dvd.dvd.mul_right (dvd_pow (by norm_num) hp.ne') _
    rw [h3] at h4
    have h5 : Odd (3^q * 3^p) := (Odd.pow (by decide)).mul (Odd.pow (by decide))
    exact (Nat.not_even_iff_odd.2 h5) (even_iff_two_dvd.2 h4)
  obtain ⟨N, hN⟩ := exists_nat_gt (β / (y - x))
  have hyx : 0 < y - x := by linarith
  obtain ⟨q, p, hp, _, hle⟩ := Real.exists_int_int_abs_mul_sub_le (α/β) (n := N+1) (by omega)
  have hq : 0 ≤ q := by
    by_contra hc
    have hc' : (q:ℝ) ≤ -1 := by exact_mod_cast (by omega : q ≤ -1)
    have : 0 < (p:ℝ) * (α/β) := by
      have : (0:ℝ) < p := by exact_mod_cast hp
      positivity
    have h2 : (1:ℝ)/((N+1:ℕ)+1) < 1 := by
      rw [div_lt_one (by positivity)]
      push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have h3 := (le_abs_self _).trans hle
    linarith
  obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  obtain ⟨Q, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  have hP : 0 < P := by exact_mod_cast hp
  set δ := (P:ℝ) * α - Q * β with hδ
  have hδ0 : δ ≠ 0 := indep P Q hP
  have hδs : |δ| < y - x := by
    have e : δ = β * ((P:ℝ) * (α/β) - Q) := by rw [hδ]; field_simp
    have hle' : |(P:ℝ) * (α/β) - Q| ≤ 1/((N+1:ℕ)+1) := by simpa using hle
    rw [e, abs_mul, abs_of_pos b0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle' b0.le) ?_
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hyx] at hN
    push_cast
    nlinarith
  have fin : ∀ I0 j0 s : ℕ, J ≤ I0 → J ≤ j0 → x < I0 * α - j0 * β + s * δ →
      I0 * α - j0 * β + s * δ < y → ∃ I j : ℕ, J ≤ I ∧ J ≤ j ∧
      x < I * α - j * β ∧ I * α - j * β < y := by
    intro I0 j0 s h1 h2 h3 h4
    have e : ((I0 + s*P : ℕ):ℝ) * α - ((j0 + s*Q : ℕ):ℝ) * β = I0 * α - j0 * β + s * δ := by
      rw [hδ]; push_cast; ring
    exact ⟨I0 + s*P, j0 + s*Q, le_add_right h1, le_add_right h2, by rw [e]; exact h3,
      by rw [e]; exact h4⟩
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · have hd : 0 < -δ := by linarith
    rw [abs_of_neg hneg] at hδs
    obtain ⟨I1, hI1⟩ := exists_nat_gt ((y + J * β)/α)
    set I0 := max I1 J with hI0
    have h1 : y < I0 * α - J * β := by
      rw [div_lt_iff₀ a0] at hI1
      have : (I1:ℝ) ≤ I0 := by exact_mod_cast le_max_left I1 J
      nlinarith
    set z := (I0:ℝ) * α - J * β with hz
    set w := (z - y)/(-δ) with hw
    have w0 : 0 ≤ w := div_nonneg (by linarith) hd.le
    have f1 := Nat.floor_le w0
    have f2 := Nat.lt_floor_add_one w
    have e : w * (-δ) = z - y := div_mul_cancel₀ _ hd.ne'
    have g1 := mul_le_mul_of_nonneg_right f1 hd.le
    have g2 := mul_lt_mul_of_pos_right f2 hd
    refine fin I0 J (⌊w⌋₊+1) (le_max_right _ _) le_rfl ?_ ?_
    · rw [← hz]; push_cast; nlinarith
    · rw [← hz]; push_cast; nlinarith
  · rw [abs_of_pos hpos] at hδs
    obtain ⟨j1, hj1⟩ := exists_nat_gt ((J * α - x)/β)
    set j0 := max j1 J with hj0
    have h1 : J * α - j0 * β < x := by
      rw [div_lt_iff₀ b0] at hj1
      have : (j1:ℝ) ≤ j0 := by exact_mod_cast le_max_left j1 J
      nlinarith
    set z := (J:ℝ) * α - j0 * β with hz
    set w := (x - z)/δ with hw
    have w0 : 0 ≤ w := div_nonneg (by linarith) hpos.le
    have f1 := Nat.floor_le w0
    have f2 := Nat.lt_floor_add_one w
    have e : w * δ = x - z := div_mul_cancel₀ _ hpos.ne'
    have g1 := mul_le_mul_of_nonneg_right f1 hpos.le
    have g2 := mul_lt_mul_of_pos_right f2 hpos
    refine fin J j0 (⌊w⌋₊+1) le_rfl (le_max_right _ _) ?_ ?_
    · rw [← hz]; push_cast; nlinarith
    · rw [← hz]; push_cast; nlinarith

lemma dense (u v : ℝ) (u0 : 0 < u) (huv : u < v) :
    ∃ i j : ℕ, u < (2/3:ℝ)^j * ((4/3)^(i+1) - 2) ∧ (2/3:ℝ)^j * ((4/3)^(i+1) - 2) < v := by
  set m := (u+v)/2 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  have mv : m < v := by rw [hm]; linarith
  have v0 : 0 < v := by linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < (v-u)/4 by linarith)
    (show (2/3:ℝ) < 1 by norm_num)
  obtain ⟨I, j, hI, hj, h1, h2⟩ := approx _ _ (Real.log_lt_log m0 mv) (J+1)
  have e : (I:ℝ) * Real.log (4/3) - j * Real.log (3/2) = Real.log ((4/3)^I * (2/3)^j) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (2/3) = - Real.log (3/2) := by
      rw [← Real.log_inv]; norm_num
    rw [this]; ring
  rw [e] at h1 h2
  have k1 := (Real.log_lt_log_iff m0 (by positivity)).1 h1
  have k2 := (Real.log_lt_log_iff (by positivity) v0).1 h2
  have k3 : (2/3:ℝ)^j ≤ (2/3)^J :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have k4 : (0:ℝ) < (2/3)^j := by positivity
  obtain ⟨i, rfl⟩ : ∃ i, I = i+1 := ⟨I-1, by omega⟩
  refine ⟨i, j, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma finish (n k b : ℕ) (c : ℝ) (hk : 1 ≤ k) (g : Good k c) (h1 : (n:ℝ) ≤ 2^b * c)
    (h2 : 2^b * c < n+1) : ∃ k : ℕ, 1 ≤ k ∧
    (((2 ^ halvings k / 3 ^ triplings k : ℕ) : ℤ) - (k : ℤ) = (n : ℤ)) := by
  obtain ⟨h, t, R, v⟩ := dbl hk g b
  obtain ⟨_, s, hh⟩ := key R
  refine ⟨2^b*k, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  have ht : triplings (2^b*k) = t := by unfold triplings; omega
  rw [hh, ht]
  have : 2^h / 3^t = 2^b*k + n := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    push_cast at v ⊢
    rw [v, Nat.floor_eq_iff (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : (0:ℝ) ≤ 2^b * k := by positivity
      linarith)]
    push_cast
    constructor <;> linarith
  rw [this]; push_cast; ring

end A265

open A265 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265099.main := by
  intro n
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · obtain ⟨_, s, hh⟩ := key Reach.one
      refine ⟨1, le_rfl, ?_⟩
      have ht : triplings 1 = 0 := by unfold triplings; omega
      rw [hh, ht]; norm_num
    · obtain ⟨k, hk, g⟩ := all_good [] (by simp)
      exact finish 1 k 2 _ (by omega) g (by norm_num) (by norm_num)
  · set L := Nat.log 2 n with hL
    have L1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    obtain ⟨b, hb⟩ : ∃ b, L = b+1 := ⟨L-1, by omega⟩
    have p1 : 2^L ≤ n := Nat.pow_log_le_self 2 (by omega)
    rw [hb, pow_succ] at p1
    have q1 : (2:ℝ)^b * 2 ≤ n := by exact_mod_cast p1
    have B : (0:ℝ) < 2^b := by positivity
    have u1 : 2 ≤ (n:ℝ)/2^b := by rw [le_div_iff₀ B]; linarith
    have uv : (n:ℝ)/2^b < ((n:ℝ)+1)/2^b := div_lt_div_of_pos_right (by linarith) B
    obtain ⟨i, j, h1, h2⟩ := dense ((n:ℝ)/2^b - 1) (((n:ℝ)+1)/2^b - 1) (by linarith) (by linarith)
    obtain ⟨k, hk, g⟩ := all_good (List.replicate i 2 ++ List.replicate j 1) (by
      intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha | ha <;> have := List.eq_of_mem_replicate ha <;> omega)
    set c := (List.replicate i 2 ++ List.replicate j 1).foldl f (1/3) with hc
    have ec : c - 1 = (2/3:ℝ)^j * ((4/3)^(i+1) - 2) := by
      rw [hc, List.foldl_append, f1, ← f2 i]; ring
    rw [← ec] at h1 h2
    have c1 : (n:ℝ)/2^b < c := by linarith
    have c2 : c < ((n:ℝ)+1)/2^b := by linarith
    rw [div_lt_iff₀ B] at c1
    rw [lt_div_iff₀ B] at c2
    exact finish n k b c (by omega) g (by linarith) (by linarith)
