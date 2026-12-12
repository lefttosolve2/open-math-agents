import OMAReductions.R_oeis_a067992_R2_H2_R1_H1_R1

-- Step oeis-a067992.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a067992.R2.H2.R1.H1.R1
-- Credit: @dysfunctionalsapien
-- H2 := ∀ d u v : ℕ, d ∈ ({8, 10, 12} : Finset ℕ) → 2 ≤ u → u < v → v < 5 * u →     Nat.Coprime u v →     2 * cnt u v + 2 * cnt (d * u) v ≤ cnt (d * u) (d * v)  set_option maxHeartbeats 800000 in
namespace CountProof
open Finset

private def c (u n : ℕ) := ((range n).filter (Nat.Coprime u)).card
private def bit (u i : ℕ) : ℤ := if u.gcd i = 1 then 1 else 0
private def up (n d : ℕ) := (n + d - 1) / d
private def D (d u n : ℕ) : ℤ :=
  c (d*u) n - 2 * (c u (up n d) : ℤ) - 2 * (c (d*u) (up n d) : ℤ)

private lemma up_le {n d k : ℕ} (hd : 0 < d) : up n d ≤ k ↔ n ≤ d*k := by
  unfold up
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_comm k]
  omega

private lemma up_mul (n : ℕ) {d : ℕ} (hd : 0 < d) : up (d*n) d = n := by
  apply le_antisymm ((up_le hd).mpr le_rfl)
  exact Nat.le_of_mul_le_mul_left ((up_le hd).mp le_rfl) hd

private lemma up_succ (n : ℕ) {d : ℕ} (hd : 0 < d) :
    up (n+1) d = if d ∣ n then up n d + 1 else up n d := by
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    rw [up_mul k hd]
    apply le_antisymm ((up_le hd).mpr (by rw [Nat.mul_succ];omega))
    exact Nat.lt_of_not_ge fun e => by have := (up_le hd).mp e; omega
  · rename_i h
    have hle : n ≤ d * up n d := (up_le hd).mp le_rfl
    have hne : n ≠ d * up n d := fun e => h ⟨_,e⟩
    exact le_antisymm ((up_le hd).mpr (by omega))
      ((up_le hd).mpr (le_trans (Nat.le_succ n) ((up_le hd).mp le_rfl)))

private lemma c_succ (u n : ℕ) : (c u (n+1) : ℤ) = c u n + bit u n := by
  rw [c, range_add_one, filter_insert]
  by_cases h : Nat.Coprime u n
  · rw [if_pos h, card_insert_of_notMem (by simp)]
    simp [c, bit, h.gcd_eq_one]
  · rw [if_neg h]
    have he : u.gcd n ≠ 1 := h
    simp [c, bit, he]

private lemma c_mul (m n p : ℕ) (hp : p.Prime) (hm : p.Coprime m) :
    (c (p*m) n : ℤ) = c m n - (c m (up n p) : ℤ) := by
  induction n with
  | zero => simp [c, show up 0 p = 0 by exact Nat.eq_zero_of_le_zero ((up_le hp.pos).mpr (by simp))]
  | succ n ih =>
    rw [c_succ, c_succ m n, ih, up_succ n hp.pos]
    by_cases h : p ∣ n
    · rw [if_pos h, c_succ]
      obtain ⟨k,rfl⟩ := h
      rw [up_mul k hp.pos]
      have h1 : ¬ (p*m).Coprime (p*k) := by
        rw [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
        simp
      have h2 : m.Coprime (p*k) ↔ m.Coprime k := by
        rw [Nat.coprime_mul_iff_right, and_iff_right hm.symm]
      simp only [bit, ← Nat.coprime_iff_gcd_eq_one, h1, h2, if_false]
      ring
    · rw [if_neg h]
      have h1 : (p*m).Coprime n ↔ m.Coprime n := by
        rw [Nat.coprime_mul_iff_left, and_iff_right (hp.coprime_iff_not_dvd.mpr h)]
      simp only [bit, ← Nat.coprime_iff_gcd_eq_one, h1]
      ring

private lemma D_mul {d m p : ℕ} (hd : 0 < d) (hp : p.Prime) (hm : p.Coprime m)
    (hc : p.Coprime d) (i : ℕ) : D d (p*m) i = D d m i - D d m (up i p) := by
  have he : up (up i d) p = up (up i p) d := by
    apply le_antisymm
    · rw [up_le hp.pos, up_le hd, ← mul_assoc, mul_comm d, mul_assoc, ← up_le hp.pos, ← up_le hd] <;> exact le_rfl
    · rw [up_le hd, up_le hp.pos, ← mul_assoc, mul_comm p, mul_assoc, ← up_le hd, ← up_le hp.pos] <;> exact le_rfl
  unfold D
  rw [mul_left_comm d p m, c_mul _ _ _ hp (hc.mul_right hm), c_mul _ _ _ hp hm,
    c_mul _ _ _ hp (hc.mul_right hm), he]
  ring

private def delta (d u i : ℕ) : ℤ :=
  bit (d*u) i - if i % d = 0 then 2 * bit u (i/d) + 2 * bit (d*u) (i/d) else 0

private lemma D_succ {d : ℕ} (hd : 0 < d) (u i : ℕ) :
    D d u (i+1) = D d u i + delta d u i := by
  unfold D delta
  rw [up_succ i hd, c_succ]
  simp only [← Nat.dvd_iff_mod_eq_zero]
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    rw [up_mul k hd, Nat.mul_div_cancel_left k hd, c_succ, c_succ]
    ring
  · ring

private def Good (d u : ℕ) : Prop :=
  (∃ r : ℚ, 0 < r ∧ ∀ i : ℕ,
    -(7*r*d*u) ≤ 2*((D d u i : ℚ) - r*i) ∧
    2*((D d u i : ℚ) - r*i) ≤ 3*r*d*u) ∧
  ∀ v : ℕ, u < v → 0 ≤ D d u (d*v)

private def scan (d u a : ℕ) : ℕ → ℕ → ℤ → Bool
  | 0, _, z => decide (z = a)
  | k+1, i, z =>
    let e : ℤ := 2*((30:ℤ)*d*z - a*(i:ℤ))
    decide (-(7*(a:ℤ)*d*u) ≤ e ∧ e ≤ 3*(a:ℤ)*d*u ∧ (i % d = 0 → 0 ≤ z)) &&
    scan d u a k (i+1) (z + delta d u i)

private lemma scan_sound {d u a : ℕ} (hd : 0 < d) (k i : ℕ)
    (hs : scan d u a k i (D d u i) = true) :
    D d u (i+k) = a ∧ ∀ j, i ≤ j → j < i+k →
    let e : ℤ := 2*((30:ℤ)*d*D d u j - a*(j:ℤ));
    -(7*(a:ℤ)*d*u) ≤ e ∧ e ≤ 3*(a:ℤ)*d*u ∧ (j % d = 0 → 0 ≤ D d u j) := by
  induction k generalizing i with
  | zero =>
    simp only [scan, decide_eq_true_eq] at hs
    exact ⟨by simpa using hs, fun j h1 h2 => by omega⟩
  | succ k ih =>
    rw [scan] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← D_succ hd] at hs
    obtain ⟨he,hh⟩ := ih (i+1) hs.2
    refine ⟨by rwa [show i+k.succ = i+1+k by omega], ?_⟩
    intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl|hlt
    · exact hs.1
    exact hh j hlt (by omega)

private lemma bit_period {u k : ℕ} (hu : u ∣ k) (i : ℕ) : bit u (i+k) = bit u i := by
  obtain ⟨r,rfl⟩ := hu
  simp only [bit, ← Nat.coprime_iff_gcd_eq_one, mul_comm u r, Nat.coprime_add_mul_right_right]

private lemma per {d u : ℕ} (hd : 0 < d) (hu : u ∣ 30) (hd30 : ∀ i, bit (d*u) (i+30) = bit (d*u) i)
    (i : ℕ) : D d u (i+30*d) = D d u i + D d u (30*d) := by
  induction i with
  | zero =>
    have h : up 0 d = 0 := Nat.eq_zero_of_le_zero ((up_le hd).mpr (by simp))
    simp [D,h,c]
  | succ i ih =>
    have e : delta d u (i+30*d) = delta d u i := by
      unfold delta
      rw [bit_period (show d*u ∣ 30*d by rw [mul_comm 30]; exact Nat.mul_dvd_mul_left d hu),
        Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, hd30, bit_period hu]
    rw [show i.succ+30*d = i+30*d+1 by omega, D_succ hd, D_succ hd u i, ih,e]
    ring

private lemma basis {d u a : ℕ} (hd : 0 < d) (hu : u ∣ 30)
    (hdu : ∀ i, bit (d*u) (i+30) = bit (d*u) i)
    (ha : 0 < a) (hs : scan d u a (30*d) 0 0 = true) : Good d u := by
  have hz : D d u 0 = 0 := by
    have h : up 0 d = 0 := Nat.eq_zero_of_le_zero ((up_le hd).mpr (by simp))
    simp [D,h,c]
  have H := scan_sound (u:=u) (a:=a) hd (30*d) 0 (by rwa [hz])
  rw [zero_add] at H
  have h (i : ℕ) :
      let e : ℤ := 2*((30:ℤ)*d*D d u i - a*(i:ℤ));
      -(7*(a:ℤ)*d*u) ≤ e ∧ e ≤ 3*(a:ℤ)*d*u ∧ (i % d = 0 → 0 ≤ D d u i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 30*d
      · exact H.2 _ (by omega) hi
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
      rw [add_comm] at hj
      subst i
      have hp := ih j (by omega)
      dsimp only at hp ⊢
      rw [per hd hu hdu, H.1, Nat.add_mul_mod_self_right, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      refine ⟨by linarith [hp.1], by linarith [hp.2.1], fun h0 => ?_⟩
      exact add_nonneg (hp.2.2 h0) (by positivity)
  refine ⟨⟨(a:ℚ)/(30*d), by positivity, ?_⟩, ?_⟩
  · intro i
    have h1 := (h i).1
    have h2 := (h i).2.1
    have hq1 := (show -(7*(a:ℚ)*d*u) ≤ 2*(30*d*(D d u i:ℚ)-a*(i:ℚ)) by exact_mod_cast h1)
    have hq2 := (show 2*(30*d*(D d u i:ℚ)-a*(i:ℚ)) ≤ 3*(a:ℚ)*d*u by exact_mod_cast h2)
    constructor <;> field_simp <;> linarith
  · exact fun v _ => (h (d*v)).2.2 (by simp)

private lemma basePeriodic (d u : ℕ) (hd : d ∈ ({8,10,12} : Finset ℕ)) (hu : u ∣ 30) :
    ∀ i, bit (d*u) (i+30) = bit (d*u) i := by
  intro i
  have he (j : ℕ) : (d*u).Coprime j ↔ ((d*u).gcd 30).Coprime j := by
    have hm : d*u ∣ 30^4 := by
      apply dvd_trans (Nat.mul_dvd_mul_left d hu)
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> decide
    constructor
    · intro hc
      exact hc.of_dvd_left (Nat.gcd_dvd_left _ _)
    · intro hc
      by_contra hn
      obtain ⟨p,hp,hp1,hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have h30 := hp.dvd_of_dvd_pow (dvd_trans hp1 hm)
      have hh := Nat.dvd_gcd (Nat.dvd_gcd hp1 h30) hp2
      rw [hc.gcd_eq_one] at hh
      exact hp.not_dvd_one hh
  have hb := bit_period (Nat.gcd_dvd_right (d*u) 30) i
  simp only [bit, ← Nat.coprime_iff_gcd_eq_one, he] at hb ⊢
  exact hb

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma base (d u : ℕ) (hd : d ∈ ({8,10,12} : Finset ℕ)) (hu : u ∣ 30) :
    Good d u := by
  have hp := basePeriodic d u hd hu
  have hu' : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6 ∨ u = 10 ∨ u = 15 ∨ u = 30 := by
    have h := Nat.le_of_dvd (by decide : 0 < 30) hu
    interval_cases u <;> omega
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;>
    rcases hu' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact basis (a:=30) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=60) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=20) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=24) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=40) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=48) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=16) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=32) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=36) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=66) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=24) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=48) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=44) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=72) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=32) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=48) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=40) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=70) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=60) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=32) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=80) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=56) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=48) (by decide) hu hp (by decide) (by decide +kernel)
  · exact basis (a:=64) (by decide) hu hp (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
private lemma grow {d m p : ℕ} (hd : 0 < d) (hm : 0 < m) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hpm : p.Coprime m) (hpd : p.Coprime d) (H : Good d m) :
    Good d (p*m) := by
  obtain ⟨⟨r,hr,h⟩,_⟩ := H
  let s := r/(p:ℚ)
  have hs : 0 < s := by unfold s; positivity
  have hsp : s*p = r := div_mul_cancel₀ _ (by positivity)
  have h7 : (7:ℚ) ≤ p := by exact_mod_cast hp7
  have hrs : s < r := by nlinarith
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast hd
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hrm : r ≤ r*d*m := by
    calc
      r ≤ r*d := by nlinarith
      _ ≤ r*d*m := by nlinarith [show 0 < r*d by positivity]
  have hscale : 6*r*d*m ≤ (r-s)*d*(p*m : ℕ) := by
    push_cast
    have hbig := mul_le_mul_of_nonneg_right h7 (show 0 ≤ r*d*m by positivity)
    linarith [congrArg (fun x : ℚ => x*d*m) hsp]
  have err (i : ℕ) :
      -(10*r*d*m) - 2*r ≤ 2*((D d (p*m) i : ℚ) - (r-s)*i) ∧
      2*((D d (p*m) i : ℚ) - (r-s)*i) ≤ 10*r*d*m := by
    have hl : i ≤ p*up i p := (up_le hp.pos).mp le_rfl
    have hh : p*up i p ≤ i+p := by
      unfold up
      rw [mul_comm]
      exact le_trans (Nat.div_mul_le_self _ _) (by omega)
    have hll : (i:ℚ) ≤ p*(up i p:ℚ) := by exact_mod_cast hl
    have hhh : (p:ℚ)*(up i p:ℚ) ≤ (i:ℚ)+p := by exact_mod_cast hh
    have h1 := mul_le_mul_of_nonneg_left hll hs.le
    have h2 := mul_le_mul_of_nonneg_left hhh hs.le
    rw [← mul_assoc, hsp] at h1
    rw [mul_add, ← mul_assoc, hsp] at h2
    rw [D_mul hd hp hpm hpd, Int.cast_sub]
    constructor <;> linarith [(h i).1,(h i).2,(h (up i p)).1,(h (up i p)).2]
  refine ⟨⟨r-s,sub_pos.mpr hrs,fun i => ?_⟩,?_⟩
  · constructor <;> linarith [(err i).1,(err i).2]
  intro v hv
  have hh := mul_le_mul_of_nonneg_left (show ((p*m:ℕ):ℚ) ≤ v by exact_mod_cast hv.le)
    (show 0 ≤ (r-s)*d by have := sub_pos.mpr hrs; positivity)
  have e := (err (d*v)).1
  rw [Nat.cast_mul] at e
  have : (0:ℚ) ≤ D d (p*m) (d*v) := by linarith
  exact_mod_cast this

private lemma repeatFactor {d m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (H : Good d m) : Good d (p*m) := by
  have same (a : ℕ) (ha : p ∣ a) (n : ℕ) : c (p*a) n = c a n := by
    have he : Nat.Coprime (p*a) = Nat.Coprime a := by
      funext i
      exact propext (Nat.coprime_mul_iff_left.trans (and_iff_right_of_imp
        (fun h => Nat.Coprime.of_dvd_left ha h)))
    unfold c
    simp only [he]
  have he (i : ℕ) : D d (p*m) i = D d m i := by
    unfold D
    rw [mul_left_comm d p m, same _ (dvd_mul_of_dvd_right hm d), same _ hm,
      same _ (dvd_mul_of_dvd_right hm d)]
  obtain ⟨⟨r,hr,h⟩,h'⟩ := H
  have hle := Nat.le_mul_of_pos_left m hp.pos
  refine ⟨⟨r, hr, fun i => ?_⟩,fun v hv => by rw [he];exact h' _ (lt_of_le_of_lt hle hv)⟩
  rw [he]
  have ha := mul_le_mul_of_nonneg_left (show (m:ℚ) ≤ ↑(p*m) by exact_mod_cast hle)
    (show 0 ≤ r*d by positivity)
  constructor <;> linarith [(h i).1,(h i).2]

private lemma all_good (d : ℕ) (hd : d ∈ ({8,10,12} : Finset ℕ)) (u : ℕ) (hu : 0 < u) :
    Good d u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h : u ∣ 30
    · exact base d u hd h
    let g := u.gcd 30
    obtain ⟨q,hq⟩ : g ∣ u := Nat.gcd_dvd_left _ _
    have hq1 : q ≠ 1 := by
      intro he
      rw [he,mul_one] at hq
      exact h (hq.symm ▸ (show g ∣ 30 from Nat.gcd_dvd_right _ _) : u ∣ 30)
    obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd hq1
    obtain ⟨r,hr⟩ := hpq
    let m := g*r
    have he : u = p*m := by rw [hq,hr];unfold m;ring
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [he,e,mul_zero] at hu;omega)
    have hlt : m < u := by rw [he]; nlinarith [hp.one_lt]
    have H := ih m hlt hm
    rw [he]
    by_cases hpm : p ∣ m
    · exact repeatFactor hp hpm H
    have hn : ¬ p ∣ 30 := fun e => hpm (dvd_mul_of_dvd_left
      (show p ∣ g from Nat.dvd_gcd (he ▸ dvd_mul_right p m) e) r)
    have hp7 : 7 ≤ p := by
      by_contra! hh
      interval_cases p <;> contradiction
    have hd' : 0 < d := by simp only [mem_insert,mem_singleton] at hd;omega
    have hpd : p.Coprime d := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hdiv
      apply hn
      apply hp.dvd_of_dvd_pow (dvd_trans hdiv (show d ∣ 30^3 from ?_))
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> decide
    exact grow hd' hm hp hp7 (hp.coprime_iff_not_dvd.mpr hpm) hpd H

end CountProof

open CountProof

theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R1_H1_R1.H2 := by
  intro d u v hd hu huv _ _
  have h := (all_good d hd u (by omega)).2 v huv
  have hp : 0 < d := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd;omega
  unfold D at h
  rw [up_mul v hp] at h
  change 2*c u v + 2*c (d*u) v ≤ c (d*u) (d*v)
  omega
