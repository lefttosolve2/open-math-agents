import OMAStatements.S_mo_467195
import Mathlib

open Filter Set OMA.S_mo_467195
open scoped Topology

namespace OMA.P_mo_467195

private lemma closedForm {c : ℝ} (x : ℝ) (hc : 0 < c) (hc' : c < 1) (n : ℕ) :
    orbit c x n = x - (n : ℝ)*c + upwardSteps c x n := by
  induction n with
  | zero => simp [orbit, upwardSteps]
  | succ n ih =>
    let r := x - (n : ℝ)*c
    let s := x - ((n+1 : ℕ) : ℝ)*c
    let j := (1 : ℤ) - ⌈r⌉
    let k := (1 : ℤ) - ⌈s⌉
    let a := max (0 : ℤ) (min (n : ℤ) j)
    let b := max (0 : ℤ) (min ((n+1 : ℕ) : ℤ) k)
    have hrs : s = r-c := by dsimp [r, s]; push_cast; ring
    have hjk : j ≤ k := by
      have hw : ⌈s⌉ ≤ ⌈r⌉ := Int.ceil_mono (by linarith)
      dsimp [j, k]
      omega
    have hkj : k ≤ j+1 := by
      have hw : ⌈r⌉ ≤ ⌈s⌉+1 := Int.ceil_le.mpr (by
        push_cast
        linarith [Int.le_ceil s])
      dsimp [j, k]
      omega
    have hle : r + (a : ℝ) ≤ c ↔ a < k := by
      constructor
      · intro h
        have hi : ⌈s⌉ ≤ -a := Int.ceil_le.mpr (by push_cast; linarith)
        dsimp [k]
        omega
      · intro h
        have hi : ⌈s⌉ ≤ -a := by dsimp [k] at h; omega
        have h' := Int.ceil_le.mp hi
        push_cast at h'
        linarith
    have hb : (if a < k then a+1 else a) = b := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      split <;> omega
    change orbit c x n = r + (a : ℝ) at ih
    rw [orbit, ih]
    change (if r + (a : ℝ) ≤ c then r + a + (1-c) else r + a - c) = s + (b : ℝ)
    by_cases h : a < k
    · rw [if_pos (hle.mpr h)]
      simp only [if_pos h] at hb
      rw [← hb, Int.cast_add, Int.cast_one, hrs]
      ring
    · rw [if_neg (fun h' => h (hle.mp h'))]
      simp only [if_neg h] at hb
      rw [← hb, hrs]
      ring

private lemma stepCount (c x : ℝ) (n : ℕ) :
    orbit c x n = x - (n : ℝ)*c + (Nat.count (fun i => orbit c x i ≤ c) n : ℝ) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, Nat.count_succ]
    by_cases h : orbit c x n ≤ c
    · rw [if_pos h, if_pos h, ih]
      push_cast
      ring
    · rw [if_neg h, if_neg h, ih]
      push_cast
      ring

private lemma eventual_bounds {c : ℝ} (x : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ n : ℕ in atTop, orbit c x n ∈ Ioc (0 : ℝ) 1 := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ)*c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  have h₂ : Tendsto (fun n : ℕ => (n : ℝ)*(1-c)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hc')
  filter_upwards [h₁.eventually_ge_atTop x, h₂.eventually_ge_atTop (1-x)] with n h₁n h₂n
  have hlo : (0 : ℤ) ≤ 1 - ⌈x-(n:ℝ)*c⌉ := by
    have h : ⌈x-(n:ℝ)*c⌉ ≤ 0 := Int.ceil_le.mpr (by simp; linarith)
    omega
  have hhi : (1 : ℤ) - ⌈x-(n:ℝ)*c⌉ ≤ (n:ℤ) := by
    have h : (1 : ℝ) - (n:ℝ) ≤ (⌈x-(n:ℝ)*c⌉ : ℤ) := by
      have h' := Int.le_ceil (x-(n:ℝ)*c)
      linarith
    have h' : (1 : ℤ) - (n:ℤ) ≤ ⌈x-(n:ℝ)*c⌉ := by exact_mod_cast h
    omega
  rw [closedForm x hc hc', upwardSteps, min_eq_right hhi, max_eq_right hlo]
  push_cast
  refine ⟨?_, ?_⟩
  · linarith [Int.ceil_lt_add_one (x-(n:ℝ)*c)]
  · linarith [Int.le_ceil (x-(n:ℝ)*c)]

private lemma integral_generation (c : ℝ) : ∃ p : ℕ, ∀ n, integralPeriod c n ↔ p ∣ n := by
  classical
  have zeroPeriod : integralPeriod c 0 := ⟨0, by simp⟩
  by_cases h : ∃ n : ℕ, 0 < n ∧ integralPeriod c n
  · let p := Nat.find h
    have hp : 0 < p := (Nat.find_spec h).1
    obtain ⟨a, ha⟩ := (Nat.find_spec h).2
    change (p : ℝ) * c = a at ha
    refine ⟨p, fun n => ⟨?_, ?_⟩⟩
    · rintro ⟨z, hz⟩
      have hmod : integralPeriod c (n%p) := by
        have hm : (n%p : ℕ) + p*(n/p) = n := Nat.mod_add_div n p
        have hr : ((n%p : ℕ) : ℝ) + (p:ℝ)*((n/p : ℕ):ℝ) = n := by exact_mod_cast hm
        let q : ℕ := n/p
        change ((n%p : ℕ) : ℝ) + (p:ℝ)*(q:ℝ) = n at hr
        refine ⟨z - (q:ℤ)*a, ?_⟩
        push_cast
        linear_combination c * hr + hz - (q:ℝ) * ha
      have hzero : n%p = 0 := by
        by_contra hne
        exact (not_lt_of_ge (Nat.find_min' h ⟨Nat.pos_of_ne_zero hne, hmod⟩)) (Nat.mod_lt _ hp)
      exact Nat.dvd_of_mod_eq_zero hzero
    · rintro ⟨m, rfl⟩
      refine ⟨(m:ℤ)*a, ?_⟩
      push_cast
      linear_combination (m:ℝ)*ha
  · refine ⟨0, fun n => ⟨?_, ?_⟩⟩
    · intro hn
      have hn' : n = 0 := by
        by_contra! hne
        exact h ⟨n, Nat.pos_of_ne_zero hne, hn⟩
      simp [hn']
    · intro hn
      obtain rfl := Nat.zero_dvd.mp hn
      exact zeroPeriod

private lemma restart (c x : ℝ) (a n : ℕ) :
    orbit c x (a+n) = orbit c (orbit c x a) n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [← Nat.add_assoc, orbit, orbit, ih]

private lemma invariant {c x : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : x ∈ Ioc (0 : ℝ) 1) (n : ℕ) : orbit c x n ∈ Ioc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h₀ := ih.1
    have h₁ := ih.2
    rw [orbit]
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

private lemma threshold_period {c : ℝ} (hc : 0 < c) (hc' : c < 1) (n : ℕ) :
    orbit c c n = c ↔ integralPeriod c n := by
  classical
  rw [stepCount]
  constructor
  · intro h
    exact ⟨(Nat.count (fun i => orbit c c i ≤ c) n : ℤ), by push_cast; linarith⟩
  · rintro ⟨z, hz⟩
    have horb := invariant hc hc' ⟨hc, hc'.le⟩ n
    rw [stepCount, hz] at horb
    rw [hz]
    let m := (Nat.count (fun i => orbit c c i ≤ c) n : ℤ)
    have hm : (m:ℝ)-z < 1 ∧ -1 < (m:ℝ)-z := by
      have h₀ := horb.1
      have h₁ := horb.2
      dsimp [m]
      push_cast
      constructor <;> linarith
    have hm' : m - z < 1 ∧ -1 < m - z :=
      ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hEq : m = z := by omega
    have hEq' : (m:ℝ) = z := by exact_mod_cast hEq
    change c - (z:ℝ) + (m:ℝ) = c
    linarith

private lemma quotient_small {u : ℕ → ℝ} {B : ℝ}
    (hB : ∀ᶠ n : ℕ in atTop, |u n| ≤ B) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n : ℕ => B / (n : ℝ))
  · filter_upwards [hB] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
    exact div_le_div_of_nonneg_right hn (by positivity)
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma strict_frequency {c : ℝ} (x : ℝ) (hc : 0 < c) (hc' : c < 1) :
    Tendsto (share (fun i => c < orbit c x i)) atTop (𝓝 (1-c)) := by
  classical
  have hsmall : Tendsto (fun n : ℕ => (x - orbit c x n) / n) atTop (𝓝 0) := by
    apply quotient_small (B := |x| + 1)
    filter_upwards [eventual_bounds x hc hc'] with n hn
    have hnorm : |orbit c x n| ≤ 1 := by rw [abs_of_pos hn.1]; exact hn.2
    exact (abs_sub _ _).trans (add_le_add_right hnorm _)
  have ht := (tendsto_const_nhds (x := 1-c)).add hsmall
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hs := stepCount c x n
  have hcount : Nat.count (fun i => orbit c x i ≤ c) n +
      Nat.count (fun i => c < orbit c x i) n = n := by
    simp_rw [Nat.count_eq_card_filter_range, ← not_le (a := orbit c x _) (b := c)]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcast : (Nat.count (fun i => orbit c x i ≤ c) n : ℝ) +
      (Nat.count (fun i => c < orbit c x i) n : ℝ) = n := by exact_mod_cast hcount
  change 1-c + (x-orbit c x n)/(n:ℝ) = _
  unfold share
  have hne : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private lemma count_dvd_blocks (p : ℕ) (hp : 0 < p) (k : ℕ) :
    Nat.count (fun i => p ∣ i) (p*k) = k := by
  classical
  have hbase : Nat.count (fun i => p ∣ i) p = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter (p ∣ ·) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hd⟩
        by_contra hne
        exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
      · rintro rfl
        simp [hp]
    rw [hset, Finset.card_singleton]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    simp only [Nat.count_eq_card_filter_range, (Nat.dvd_add_iff_right (dvd_mul_right p k)).symm] at hbase ⊢
    rw [hbase]

private lemma count_dvd_error (p n : ℕ) (hp : 0 < p) :
    |(Nat.count (fun i => p ∣ i) n : ℝ) - (n:ℝ)/p| ≤ 1 := by
  let k := n/p
  have hlow : p*k ≤ n := by simpa [k, mul_comm] using Nat.div_mul_le_self n p
  have hupp : n ≤ p*(k+1) := by
    have hrem := Nat.mod_lt n hp
    have heq : n % p + p*k = n := Nat.mod_add_div n p
    rw [Nat.mul_succ]
    omega
  have hl := Nat.count_monotone (fun i => p ∣ i) hlow
  have hu := Nat.count_monotone (fun i => p ∣ i) hupp
  rw [count_dvd_blocks p hp] at hl hu
  have hpc : (0:ℝ) < p := by exact_mod_cast hp
  have hl' : (k:ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hpc).mpr (by exact_mod_cast (mul_comm p k ▸ hlow))
  have hu' : (n:ℝ)/p ≤ (k:ℝ)+1 := (div_le_iff₀ hpc).mpr (by
    exact_mod_cast (show n ≤ (k+1)*p by simpa [mul_comm] using hupp))
  have hc₁ : (k:ℝ) ≤ (Nat.count (fun i => p ∣ i) n : ℝ) := by exact_mod_cast hl
  have hc₂ : (Nat.count (fun i => p ∣ i) n : ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hu
  apply abs_le.mpr
  constructor <;> linarith

private lemma shifted_hit_frequency (P : ℕ → Prop) (a p : ℕ)
    (hbefore : ∀ n < a, ¬ P n) (hafter : ∀ n, P (a+n) ↔ p ∣ n) :
    Tendsto (share P) atTop (𝓝 (1/(p:ℝ))) := by
  classical
  have hcount (n : ℕ) (hn : a ≤ n) :
      Nat.count P n = Nat.count (fun i => p ∣ i) (n-a) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn]
    rw [Nat.count_add, Nat.count_iff_forall_not.mpr hbefore, zero_add]
    simp_rw [hafter]
  by_cases hp : p = 0
  · subst p
    rw [Nat.cast_zero, div_zero]
    change Tendsto (fun n : ℕ => (Nat.count P n:ℝ)/n) atTop (𝓝 0)
    apply quotient_small (B := 1)
    filter_upwards [eventually_ge_atTop a] with n hn
    rw [abs_of_nonneg (by positivity), hcount n hn]
    norm_cast
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (Nat.zero_dvd.mp (Finset.mem_filter.mp hi).2).trans
      (Nat.zero_dvd.mp (Finset.mem_filter.mp hj).2).symm
  · have hp' : 0 < p := Nat.pos_of_ne_zero hp
    have hsmall : Tendsto (fun n : ℕ =>
        ((Nat.count P n : ℝ) - (n:ℝ)/p) / n) atTop (𝓝 0) := by
      apply quotient_small (B := 1+|(a:ℝ)/p|)
      filter_upwards [eventually_ge_atTop a] with n hn
      rw [hcount n hn]
      have h := count_dvd_error p (n-a) hp'
      rw [Nat.cast_sub hn, sub_div] at h
      calc
        _ = |((Nat.count (fun i => p ∣ i) (n-a) : ℝ) - ((n:ℝ)/p-(a:ℝ)/p))
                - (a:ℝ)/p| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add_left h _)
    have ht := (tendsto_const_nhds (x := 1/(p:ℝ))).add hsmall
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 1/(p:ℝ) + ((Nat.count P n : ℝ) - (n:ℝ)/p)/n = _
    unfold share
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hp'' : (p:ℝ) ≠ 0 := by positivity
    field_simp
    ring

private lemma frequency_split (u : ℕ → ℝ) (c : ℝ) :
    share (fun i => c ≤ u i) =
      fun n => share (fun i => c < u i) n + share (fun i => u i = c) n := by
  classical
  funext n
  have h (n : ℕ) : Nat.count (fun i => c ≤ u i) n =
      Nat.count (fun i => c < u i) n + Nat.count (fun i => u i = c) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.count_succ, ih]
      rcases lt_trichotomy (u n) c with h | h | h
      · simp [not_le_of_gt h, not_lt_of_ge h.le, h.ne]
      · simp [h, add_assoc]
      · simp [h, h.le, h.ne', add_comm, add_left_comm]
  simp [share, h n, add_div]

end OMA.P_mo_467195

open OMA.P_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x hc hc'
  classical
  refine ⟨closedForm x hc hc', ?_⟩
  obtain ⟨p, hp⟩ := integral_generation c
  refine ⟨p, hp, ?_⟩
  rw [frequency_split]
  apply (strict_frequency x hc hc').add
  by_cases h : ∃ n, orbit c x n = c
  · rw [if_pos h]
    let a := Nat.find h
    have ha : orbit c x a = c := Nat.find_spec h
    apply shifted_hit_frequency _ a p
    · intro n hn hhit
      exact (not_le_of_gt hn) (Nat.find_min' h hhit)
    · intro n
      rw [restart, ha, threshold_period hc hc', hp]
  · rw [if_neg h]
    have he : share (fun n => orbit c x n = c) = fun _ => 0 := by
      funext n
      classical
      unfold share
      rw [Nat.count_iff_forall_not.mpr (fun m _ hm => h ⟨m, hm⟩), Nat.cast_zero, zero_div]
    rw [he]
    exact tendsto_const_nhds
