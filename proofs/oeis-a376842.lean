import OMAStatements.S_oeis_a376842

-- Problem: oeis-a376842 (statement written in this run, statements/oeis-a376842.lean)
-- Credit: @julianibarz

namespace OMA.A376842
open OMA.S_oeis_a376842

-- Consecutive tower differences factor through the previous difference.
def gap (n k : ℕ) : ℕ := tet n (k+1) - tet n k

theorem tower_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < tet n k := by
  cases k with
  | zero => simp [tet]
  | succ k => exact pow_pos (by omega) _

theorem tower_lt {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : tet n k < tet n (k+1) := by
  induction k with
  | zero => simpa [tet] using (show 1 < n by omega)
  | succ k ih => exact Nat.pow_lt_pow_right (by omega) ih

theorem gap_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < gap n k :=
  Nat.sub_pos_of_lt (tower_lt hn k)

theorem gap_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    gap n (k+1) = n ^ tet n k * (n ^ gap n k - 1) := by
  have he : tet n k + gap n k = tet n (k+1) := by
    unfold gap
    have := tower_lt hn k
    omega
  conv_lhs => unfold gap
  change n ^ tet n (k+1) - n ^ tet n k = _
  rw [← he, pow_add, Nat.mul_sub_left_distrib, mul_one]

theorem gap_grows {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : gap n k ≤ gap n (k+1) := by
  rw [gap_step hn]
  have h := Nat.lt_pow_self (n := gap n k) (a := n) (by omega)
  have hp : 1 ≤ n ^ tet n k := Nat.one_le_pow _ _ (by omega)
  calc
    gap n k ≤ n ^ gap n k - 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ hp

theorem tet_odd_mod4 {n : ℕ} (h : n % 2 = 1) (k : ℕ) :
    tet n (k+1) ≡ n [MOD 4] := by
  have odd_tet : ∀ j, tet n j % 2 = 1 := by
    intro j
    cases j with
    | zero => simp [tet]
    | succ j =>
      change n ^ tet n j % 2 = 1
      have he : n ≡ 1 [MOD 2] := h
      simpa [Nat.ModEq] using he.pow (tet n j)
  have hsq : n ^ 2 ≡ 1 [MOD 4] := by
    have hr : n % 4 = 1 ∨ n % 4 = 3 := by omega
    have he : n ≡ n % 4 [MOD 4] := (Nat.mod_mod _ _).symm
    rcases hr with hr | hr <;> rw [hr] at he
    · exact (he.pow 2).trans (by decide)
    · exact (he.pow 2).trans (by decide)
  have he := odd_tet k
  have hh : tet n k = 2 * (tet n k / 2) + 1 := by omega
  change n ^ tet n k ≡ n [MOD 4]
  rw [hh, pow_add, pow_mul]
  simpa using (hsq.pow (tet n k / 2)).mul_right n

theorem tet_even_mod4 {n : ℕ} (hn : 2 ≤ n) (h : n % 2 = 0) (k : ℕ) :
    tet n (k+2) ≡ 0 [MOD 4] := by
  have hsq : n ^ 2 ≡ 0 [MOD 4] := by
    have hr : n % 4 = 0 ∨ n % 4 = 2 := by omega
    have he : n ≡ n % 4 [MOD 4] := (Nat.mod_mod _ _).symm
    rcases hr with hr | hr <;> rw [hr] at he
    · exact (he.pow 2).trans (by decide)
    · exact (he.pow 2).trans (by decide)
  have hp : 2 ≤ tet n (k+1) := by
    change 2 ≤ n ^ tet n k
    calc
      2 ≤ n := hn
      _ = n ^ 1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (tower_pos hn k)
  change n ^ tet n (k+1) ≡ 0 [MOD 4]
  rw [← Nat.add_sub_of_le hp, pow_add]
  simpa using hsq.mul_right (n ^ (tet n (k+1) - 2))

theorem gap_four {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 4 ∣ gap n (k+2) := by
  apply (Nat.modEq_iff_dvd' (tower_lt hn (k+2)).le).mp
  by_cases h : n % 2 = 0
  · exact (tet_even_mod4 hn h k).trans (tet_even_mod4 hn h (k+1)).symm
  · have ho : n % 2 = 1 := by omega
    exact (tet_odd_mod4 ho (k+1)).trans (tet_odd_mod4 ho (k+2)).symm

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Lifting the exponent gives the increments of the valuations when the base is a unit.
def val (p n k : ℕ) : ℕ := padicValNat p (gap n k)

def a5 (n : ℕ) : ℕ := padicValNat 5 (n^4-1)

def a2 (n : ℕ) : ℕ := padicValNat 2 (n-1) + padicValNat 2 (n+1) - 1

theorem gap_zero (n : ℕ) : gap n 0 = n-1 := by simp [gap, tet]

theorem tet_one (n : ℕ) : tet n 1 = n := by simp [tet]

theorem pow_one_mod5 {n : ℕ} (h : ¬5 ∣ n) : n ^ 4 ≡ 1 [MOD 5] := by
  have hc : n.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h |>.symm
  exact Nat.ModEq.pow_card_sub_one_eq_one (by decide) hc

theorem pow_dvd_sub {n m p : ℕ} (hn : 2 ≤ n) (_hm : m ≠ 0) (h : n^m ≡ 1 [MOD p]) :
    p ∣ n^m - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h.symm

theorem a5_pos {n : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) : 0 < a5 n := by
  have hp : 1 < n^4 := Nat.one_lt_pow (by decide) (by omega)
  exact (padicValNat_dvd_iff_le (by omega : n^4 - 1 ≠ 0) (n := 1)).mp
    (by simpa using pow_dvd_sub hn (by decide : (4 : ℕ) ≠ 0) (pow_one_mod5 h5))

theorem val_coprime_step {p n k : ℕ} [Fact (Nat.Prime p)] (hn : 2 ≤ n) (hp : ¬p ∣ n) :
    val p n (k+1) = padicValNat p (n ^ gap n k - 1) := by
  have ht : 1 < n ^ gap n k := Nat.one_lt_pow (gap_pos hn k).ne' (by omega)
  have hp' : ¬p ∣ n ^ tet n k := fun h => hp ((Fact.out : Nat.Prime p).dvd_of_dvd_pow h)
  unfold val
  rw [gap_step hn, padicValNat.mul (by positivity) (by omega),
    padicValNat.eq_zero_of_not_dvd hp', zero_add]

theorem val_dvd_step {p n k : ℕ} [Fact (Nat.Prime p)] (hn : 2 ≤ n) (hp : p ∣ n) :
    val p n (k+1) = tet n k * padicValNat p n := by
  have ht : 1 < n ^ gap n k := Nat.one_lt_pow (gap_pos hn k).ne' (by omega)
  have hp' : p ∣ n ^ gap n k := dvd_trans hp (dvd_pow_self _ (gap_pos hn k).ne')
  unfold val
  rw [gap_step hn, padicValNat.mul (by positivity) (by omega), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd (p := p) (n := n ^ gap n k - 1), add_zero]
  intro hh
  exact (Fact.out : Nat.Prime p).not_dvd_one ((Nat.dvd_sub_iff_right ht.le hp').mp hh)

theorem lte5 {n m : ℕ} (hn : 2 ≤ n) (hc : ¬5 ∣ n) (hm : m ≠ 0)
    (h : 5 ∣ n^m - 1) : padicValNat 5 (n^m-1) = a5 n + padicValNat 5 m := by
  have hx : 1 < n^m := Nat.one_lt_pow hm (by omega)
  have hy : 1 < n^4 := Nat.one_lt_pow (by decide) (by omega)
  have left := padicValNat.pow_sub_pow (p := 5) (y := 1) (by decide) hx h
    (fun d => hc (Nat.Prime.dvd_of_dvd_pow (by decide) d)) (n := 4) (by decide)
  have right := padicValNat.pow_sub_pow (p := 5) (y := 1) (by decide) hy
    (pow_dvd_sub hn (by decide) (pow_one_mod5 hc))
    (fun d => hc (Nat.Prime.dvd_of_dvd_pow (by decide) d)) hm
  have hz : padicValNat 5 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [one_pow, hz, add_zero, ← pow_mul, mul_comm m 4, pow_mul] at left
  rw [one_pow] at right
  exact left.symm.trans right

theorem val5_step {n k : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) (h4 : 4 ∣ gap n k) :
    val 5 n (k+1) = val 5 n k + a5 n := by
  rw [val_coprime_step hn h5, lte5 hn h5 (gap_pos hn k).ne', val, add_comm]
  apply pow_dvd_sub hn (gap_pos hn k).ne'
  obtain ⟨q,hq⟩ := h4
  rw [hq, pow_mul]
  simpa using (pow_one_mod5 h5).pow q

theorem val5_step_cond {n k : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) :
    val 5 n (k+1) = 0 ∨ val 5 n (k+1) = a5 n + val 5 n k := by
  rw [val_coprime_step hn h5]
  by_cases h : 5 ∣ n ^ gap n k - 1
  · exact Or.inr (lte5 hn h5 (gap_pos hn k).ne' h)
  · exact Or.inl (padicValNat.eq_zero_of_not_dvd h)

theorem val2_step {n k : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) (he : 2 ∣ gap n k) :
    val 2 n (k+1) = val 2 n k + a2 n := by
  have hx : 1 < n ^ gap n k := Nat.one_lt_pow (gap_pos hn k).ne' (by omega)
  have h := Nat.two_pow_sub_pow (x := n) (y := 1) (show 2 ∣ n - 1 by omega)
    ho (even_iff_two_dvd.mpr he)
  rw [one_pow,
    ← padicValNat_eq_emultiplicity (by omega : n ^ gap n k - 1 ≠ 0),
    ← padicValNat_eq_emultiplicity (by omega : n + 1 ≠ 0),
    ← padicValNat_eq_emultiplicity (by omega : n - 1 ≠ 0),
    ← padicValNat_eq_emultiplicity (gap_pos hn k).ne'] at h
  rw [val_coprime_step hn ho, val, a2]
  have h' : padicValNat 2 (n ^ gap n k - 1) + 1 =
    padicValNat 2 (n + 1) + padicValNat 2 (n - 1) + padicValNat 2 (gap n k) := by
    exact_mod_cast h
  have hn1 : 1 ≤ padicValNat 2 (n-1) :=
    (padicValNat_dvd_iff_le (by omega : n-1 ≠ 0) (n := 1)).mp (by simpa using (show 2 ∣ n-1 by omega))
  omega

theorem val_exact {p x e : ℕ} [Fact (Nat.Prime p)] (hx : x ≠ 0)
    (he : p^e ∣ x) (he' : ¬p^(e+1) ∣ x) : padicValNat p x = e := by
  have hl := (padicValNat_dvd_iff_le hx).mp he
  have hu : ¬ e+1 ≤ padicValNat p x := fun h => he' ((padicValNat_dvd_iff_le hx).mpr h)
  omega

theorem val2_ten : padicValNat 2 10 = 1 := val_exact (by decide) (by decide) (by decide)

theorem val5_ten : padicValNat 5 10 = 1 := val_exact (by decide) (by decide) (by decide)

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842

theorem stable_min (n k : ℕ) : stableDigits n k = min (val 2 n k) (val 5 n k) := rfl

theorem speed_one (n : ℕ) : speed n 1 = stableDigits n 1 := by simp [speed]

theorem speed_succ (n k : ℕ) (hk : 1 ≤ k) :
    speed n (k+1) = stableDigits n (k+1) - stableDigits n k := by
  simp [speed, show k ≠ 0 by omega]

theorem firstExists {n : ℕ} (h : ∃ b, StableFrom n b) : ∃ b, FirstStable n b := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hb => Nat.find_min' h hb⟩

theorem firstRate {n b K c : ℕ} (hb : FirstStable n b) (h : ∀ k ≥ K, speed n k = c) :
    speed n b = c :=
  (hb.1.2 _ (le_max_left b K)).symm.trans (h _ (le_max_right b K))

-- Extend eventual agreement back across a constant-speed segment.
theorem affineEq {n : ℕ} {F : ℕ → ℕ} {K c : ℕ}
    (hF : ∀ k ≥ K, F (k+1) = F k + c)
    (hS : ∀ k ≥ K, speed n (k+1) = c)
    (hK : 1 ≤ K) (hc : 0 < c)
    (hEnd : ∀ k ≥ K + 1, ∃ j ≥ k, stableDigits n j = F j) :
    ∀ k ≥ K, stableDigits n k = F k := by
  intro k hk
  obtain ⟨j, hjk, he⟩ := hEnd (k+1) (by omega)
  have hs (i : ℕ) (hi : k ≤ i) :
      stableDigits n i + F k = F i + stableDigits n k := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have h₁ := hF i (by omega)
      have h₂ := hS i (by omega)
      rw [speed_succ n i (by omega)] at h₂
      omega
  have := hs j (by omega)
  omega

-- The slower valuation must be strictly smaller at the first stable height.
theorem first_strict {n c : ℕ} {F G : ℕ → ℕ}
    (hc : 0 < c) (hS : ∀ k, stableDigits n k = min (F k) (G k))
    (hF : ∀ k ≥ 1, F (k+1) = F k + c)
    (hG : ∀ k ≥ 1, G k + c < G (k+1))
    (hone : F 1 = c → F 1 < G 1) :
    ∃ b, FirstStable n b ∧ ∀ k ≥ b, F k < G k := by
  have close (t : ℕ) : F (t+1) + t ≤ G (t+1) + F 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h₁ := hF (t+1) (by omega)
      have h₂ := hG (t+1) (by omega)
      omega
  have hev (k : ℕ) (hk : F 1+2 ≤ k) : F k < G k := by
    have h := close (k-1)
    rw [show k-1+1=k by omega] at h
    omega
  have hrate (k : ℕ) (hk : F 1+3 ≤ k) : speed n k = c := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [speed_succ n i (by omega), hS, hS, min_eq_left (hev i (by omega)).le,
      min_eq_left (hev (i+1) (by omega)).le, hF i (by omega)]
    omega
  obtain ⟨b,hb⟩ := firstExists ⟨F 1+3, by omega, fun k hk =>
    (hrate k hk).trans (hrate _ le_rfl).symm⟩
  refine ⟨b,hb,?_⟩
  have hb1 := hb.1.1
  have hbRate := firstRate hb hrate
  let K := max 1 (b-1)
  have hEq : ∀ k ≥ K, stableDigits n k = F k := by
    apply affineEq (K := K) (c := c)
    · intro k hk
      exact hF k (by dsimp [K] at hk; omega)
    · intro k hk
      exact (hb.1.2 _ (by dsimp [K] at hk; omega)).trans hbRate
    · dsimp [K]; omega
    · exact hc
    · intro k _
      refine ⟨max k (F 1+2), le_max_left _ _, ?_⟩
      rw [hS, min_eq_left (hev _ (le_max_right _ _)).le]
  intro k hk
  by_cases h : k = 1
  · subst k
    have hb' : b = 1 := by omega
    subst b
    have hEq1 := hEq 1 (by simp [K])
    rw [speed_one, hEq1] at hbRate
    exact hone hbRate
  · have hm := hEq (k-1) (by dsimp [K]; omega)
    rw [hS] at hm
    have hFprev : F (k-1) ≤ G (k-1) := by omega
    have hd := hG (k-1) (by omega)
    have hf := hF (k-1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hd hf
    omega

theorem first_nonstrict {n c : ℕ} {F : ℕ → ℕ} (hS : ∀ k ≥ 1, stableDigits n k = F k)
    (hF : ∀ k ≥ 1, F (k+1) = F k+c) :
    ∃ b, FirstStable n b ∧ (b = 1 ∨ b = 2) := by
  have hrate (k : ℕ) (hk : 2 ≤ k) : speed n k = c := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [speed_succ n i (by omega), hS (i+1) (by omega), hS i (by omega), hF i (by omega)]
    omega
  have h2 : StableFrom n 2 := ⟨by omega, fun k hk => (hrate k hk).trans (hrate _ le_rfl).symm⟩
  obtain ⟨b,hb⟩ := firstExists ⟨2,h2⟩
  have hL := hb.1.1
  have hU := hb.2 _ h2
  exact ⟨b,hb,by omega⟩

end OMA.A376842

namespace OMA.A376842
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def unit (p x : ℕ) : ℕ := x / p ^ padicValNat p x

theorem unit_factor (p x : ℕ) : p ^ padicValNat p x * unit p x = x :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

theorem unit_mul {p x y : ℕ} [Fact (Nat.Prime p)] (hx : x ≠ 0) (hy : y ≠ 0) :
    unit p (x*y) = unit p x * unit p y := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  unfold unit
  rw [padicValNat.mul hx hy, pow_add]
  conv_lhs =>
    congr
    · rw [← unit_factor p x, ← unit_factor p y]
  rw [show (p ^ padicValNat p x * unit p x) * (p ^ padicValNat p y * unit p y) =
    (p ^ padicValNat p x * p ^ padicValNat p y) * (unit p x * unit p y) by ac_rfl]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem unit_not_dvd {p x : ℕ} [Fact (Nat.Prime p)] (hx : x ≠ 0) : ¬ p ∣ unit p x := by
  intro h
  have hd : p ^ (padicValNat p x + 1) ∣ x := by
    rw [pow_succ]
    conv_rhs => rw [← unit_factor p x]
    exact Nat.mul_dvd_mul_left _ h
  have := (padicValNat_dvd_iff_le hx).mp hd
  omega

def geom (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + x * geom x k

theorem geom_pos (x k : ℕ) : 0 < geom x (k+1) := by simp [geom]

theorem geom_fac {x : ℕ} (hx : 1 ≤ x) (m : ℕ) : (x-1)*geom x m + 1 = x^m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
    have hn : 1 + a - 1 = a := by omega
    rw [hn] at ih ⊢
    rw [geom, pow_succ, ← ih]
    ring

theorem geom_mod {x p : ℕ} (hx : x ≡ 1 [MOD p]) (m : ℕ) : geom x m ≡ m [MOD p] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [geom]
    simpa [Nat.add_comm] using (hx.mul ih).add_left 1

theorem geom_five {x : ℕ} (hx : x ≡ 1 [MOD 5]) : geom x 5 ≡ 5 [MOD 25] := by
  have h : x = 1 + 5 * (x / 5) := by
    have hh : x % 5 = 1 := hx
    omega
  obtain ⟨k, rfl⟩ : ∃ k, x = 1 + 5 * k := ⟨_, h⟩
  have he : geom (1+5*k) 5 = 5 + 25 * (2*k + 10*k^2 + 25*k^3 + 25*k^4) := by
    norm_num [geom]
    ring
  rw [he]
  simp [Nat.ModEq, Nat.add_mod]

theorem geom_five_unit {x : ℕ} (hx : x ≡ 1 [MOD 5]) : unit 5 (geom x 5) ≡ 1 [MOD 5] := by
  have h : geom x 5 % 25 = 5 := geom_five hx
  have hp : 5 ∣ geom x 5 := Nat.dvd_of_mod_eq_zero (by omega)
  have hv : padicValNat 5 (geom x 5) = 1 := by
    have hg : geom x 5 ≠ 0 := (geom_pos x 4).ne'
    have hv1 := (padicValNat_dvd_iff_le (p := 5) hg (n := 1)).mp (by simpa using hp)
    by_contra! hh
    have ht := (padicValNat_dvd_iff_le (p := 5) hg (n := 2)).mpr (by omega)
    norm_num at ht
    have := Nat.mod_eq_zero_of_dvd ht
    omega
  unfold unit
  rw [hv, pow_one]
  change geom x 5 / 5 % 5 = 1
  rw [← Nat.mod_mul_right_div_self, h]

-- Track the unit after removing factors of five from a power difference.
theorem unit_five_pow {x : ℕ} (hx : 1 < x) (hx5 : x ≡ 1 [MOD 5]) :
    ∀ m : ℕ, m ≠ 0 → unit 5 (x^m-1) ≡ unit 5 (x-1) * unit 5 m [MOD 5] := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h5 : 5 ∣ m
    · obtain ⟨t, rfl⟩ := h5
      have ht : 0 < t := by omega
      have hxpow : 1 < x ^ t := Nat.one_lt_pow (by omega) hx
      have hxpow5 : x ^ t ≡ 1 [MOD 5] := by simpa using hx5.pow t
      have he : x ^ (5*t) - 1 = (x^t-1) * geom (x^t) 5 := by
        rw [mul_comm 5 t, pow_mul, ← geom_fac hxpow.le 5, Nat.add_sub_cancel]
      rw [he, unit_mul (by omega) (geom_pos (x^t) 4).ne', unit_mul (by decide) ht.ne']
      have hu : unit 5 5 = 1 := by simp [unit]
      rw [hu, one_mul]
      simpa using (ih t (by omega) ht.ne').mul (geom_five_unit hxpow5)
    · have hg := geom_mod hx5 m
      have hng : ¬ 5 ∣ geom x m := by
        intro h
        exact h5 (Nat.dvd_of_mod_eq_zero (show m % 5 = 0 from (show m % 5 = geom x m % 5 from hg.symm).trans (Nat.mod_eq_zero_of_dvd h)))
      have he : x ^ m - 1 = (x-1) * geom x m := by rw [← geom_fac hx.le m, Nat.add_sub_cancel]
      have hpos : geom x m ≠ 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact (geom_pos x k).ne'
      rw [he, unit_mul (by omega) hpos]
      have aux (z : ℕ) (hz : ¬ 5 ∣ z) : unit 5 z = z := by
        simp [unit, padicValNat.eq_zero_of_not_dvd hz]
      rw [aux _ hng, aux _ h5]
      exact hg.mul_left _

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def quot (n k : ℕ) : ℕ := gap n k / 10 ^ min (val 2 n k) (val 5 n k)

theorem quot_fac (n k : ℕ) : 10 ^ stableDigits n k * quot n k = gap n k := by
  unfold quot
  rw [stable_min]
  apply Nat.mul_div_cancel'
  rw [show (10:ℕ) = 2 * 5 by decide, mul_pow]
  exact (Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)).mul_dvd_of_dvd_of_dvd
    (dvd_trans (Nat.pow_dvd_pow 2 (min_le_left _ _)) pow_padicValNat_dvd)
    (dvd_trans (Nat.pow_dvd_pow 5 (min_le_right _ _)) pow_padicValNat_dvd)

theorem quot_nonzero {n k : ℕ} (hn : 2 ≤ n) : quot n k ≠ 0 := by
  have h := quot_fac n k
  have hp := gap_pos hn k
  intro hq
  simp [hq] at h
  omega

theorem val_quot {p n k : ℕ} [Fact (Nat.Prime p)] (hn : 2 ≤ n) (h10 : padicValNat p 10 = 1) :
    padicValNat p (quot n k) + stableDigits n k = val p n k := by
  unfold val
  conv_rhs => rw [← quot_fac n k]
  rw [padicValNat.mul (by positivity) (quot_nonzero hn), padicValNat.pow, h10, mul_one, add_comm]

theorem quot_dvd {p n k : ℕ} [Fact (Nat.Prime p)] (hn : 2 ≤ n) (h10 : padicValNat p 10 = 1) :
    p ∣ quot n k ↔ stableDigits n k < val p n k := by
  have h := val_quot (k := k) hn h10
  have he := padicValNat_dvd_iff_le (n := 1) (quot_nonzero (k := k) hn) (p := p)
  simp only [pow_one] at he
  omega

theorem quot_unit5 {n k : ℕ} (h : val 5 n k ≤ val 2 n k) :
    unit 5 (gap n k) = 2 ^ val 5 n k * quot n k := by
  have hs : stableDigits n k = val 5 n k := by rw [stable_min, min_eq_right h]
  have hf := quot_fac n k
  rw [hs, show (10 : ℕ) = 2 * 5 by decide, mul_pow] at hf
  change gap n k / 5 ^ val 5 n k = _
  conv_lhs => rw [← hf]
  rw [show 2 ^ val 5 n k * 5 ^ val 5 n k * quot n k =
    5 ^ val 5 n k * (2 ^ val 5 n k * quot n k) by ac_rfl]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem digit_five {n k : ℕ} (hn : 2 ≤ n) (h : val 2 n k < val 5 n k) : phaseDigit n k = 5 := by
  have hs : stableDigits n k = val 2 n k := by rw [stable_min, min_eq_left h.le]
  have h2 := quot_dvd (p := 2) (k := k) hn val2_ten
  have h5 := quot_dvd (p := 5) (k := k) hn val5_ten
  rw [hs] at h2 h5
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h5
  change (10 - quot n k % 10) % 10 = 5
  omega

theorem digit_mods {n k : ℕ} :
    phaseDigit n k < 10 ∧ phaseDigit n k % 2 = quot n k % 2 ∧
      (phaseDigit n k : ZMod 5) = -(quot n k : ZMod 5) := by
  change (10 - quot n k % 10) % 10 < 10 ∧
    (10 - quot n k % 10) % 10 % 2 = quot n k % 2 ∧ _
  refine ⟨by omega, by omega, ?_⟩
  change (((10 - quot n k % 10) % 10 : ℕ) : ZMod 5) = -(quot n k : ZMod 5)
  have hm (a : ℕ) : ((a % 10 : ℕ) : ZMod 5) = (a : ZMod 5) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (show a % 10 ≡ a [MOD 10] from Nat.mod_mod _ _).of_dvd (by decide)
  rw [hm, Nat.cast_sub (by omega), hm]
  have : ((10 : ℕ) : ZMod 5) = 0 := by decide
  rw [this, zero_sub]

theorem cast5_ne_zero {a : ℕ} (ha : ¬ 5 ∣ a) : (a : ZMod 5) ≠ 0 := by
  intro hz
  apply ha
  have hm := (ZMod.natCast_eq_natCast_iff a 0 5).mp (by simpa using hz)
  exact Nat.dvd_of_mod_eq_zero hm

theorem zunit5_step {n k : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) (h4 : 4 ∣ gap n k) :
    (4 : ZMod 5) * (unit 5 (gap n (k+1)) : ZMod 5) =
      (n : ZMod 5) ^ tet n k * (unit 5 (n^4-1) : ZMod 5) *
        (unit 5 (gap n k) : ZMod 5) := by
  obtain ⟨m,hm⟩ := h4
  have hm0 : m ≠ 0 := by have := gap_pos hn k; omega
  have hx : 1 < n ^ (4:ℕ) := Nat.one_lt_pow (by decide) (by omega)
  have hpos : 1 < n ^ gap n k := Nat.one_lt_pow (gap_pos hn k).ne' (by omega)
  have hfac := unit_five_pow hx (pow_one_mod5 h5) m hm0
  have hh := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr hfac
  push_cast at hh
  have hnunit : unit 5 (n^tet n k) = n^tet n k := by
    simp [unit, padicValNat.eq_zero_of_not_dvd
      (fun h => h5 (Nat.Prime.dvd_of_dvd_pow (by decide) h))]
  conv_lhs => rw [gap_step hn, unit_mul (by positivity) (by omega), hnunit, hm, pow_mul]
  rw [hm, unit_mul (by decide) hm0]
  have h4u : unit 5 4 = 4 := by simp [unit, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ (4 : ℕ))]
  rw [h4u]
  push_cast
  rw [hh]
  ring

theorem pow5_exponent {n x y : ℕ} (h5 : ¬5 ∣ n) (h : x ≡ y [MOD 4]) :
    (n : ZMod 5)^x = (n : ZMod 5)^y := by
  have hpow : (n : ZMod 5)^4 = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr (pow_one_mod5 h5)
    exact_mod_cast hh
  have aux (z : ℕ) : (n : ZMod 5)^z = (n : ZMod 5)^(z%4) := by
    conv_lhs => rw [← Nat.mod_add_div z 4]
    simp [pow_add, pow_mul, hpow]
  rw [aux x, aux y, show x % 4 = y % 4 from h]

def multiplier (n b : ℕ) : ZMod 5 :=
  (4 * 2 ^ a5 n)⁻¹ * ((n : ZMod 5) ^ tet n b * (unit 5 (n^4-1) : ZMod 5))

-- The decimal quotient follows a geometric progression modulo five.
theorem quot_geom5 {n b : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n)
    (h4 : ∀ k ≥ b, 4 ∣ gap n k)
    (hdom : ∀ k ≥ b, val 5 n k ≤ val 2 n k) :
    multiplier n b ≠ 0 ∧ ∀ k ≥ b,
      (quot n (k+1) : ZMod 5) = multiplier n b * (quot n k : ZMod 5) := by
  let d : ZMod 5 := 4 * 2 ^ a5 n
  let r : ZMod 5 := (n : ZMod 5) ^ tet n b * (unit 5 (n^4-1) : ZMod 5)
  have hd : d ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have hr : r ≠ 0 := mul_ne_zero (pow_ne_zero _ (cast5_ne_zero h5))
    (cast5_ne_zero (unit_not_dvd (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by decide) (by omega)))))
  refine ⟨mul_ne_zero (inv_ne_zero hd) hr, ?_⟩
  intro k hk
  have ht : tet n b ≡ tet n k [MOD 4] := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact ih.trans ((Nat.modEq_iff_dvd' (tower_lt hn k).le).mpr (h4 k hk))
  have h := zunit5_step hn h5 (h4 k hk)
  rw [quot_unit5 (hdom k hk), quot_unit5 (hdom (k+1) (by omega)),
    val5_step hn h5 (h4 k hk)] at h
  push_cast at h
  rw [← pow5_exponent h5 ht, pow_add] at h
  have he : (2 : ZMod 5)^val 5 n k * (d * (quot n (k+1) : ZMod 5)) =
      (2 : ZMod 5)^val 5 n k * (r * (quot n k : ZMod 5)) := by
    dsimp [d, r]
    linear_combination h
  have he' := mul_left_cancel₀ (pow_ne_zero _ (by decide : (2:ZMod 5) ≠ 0)) he
  calc
    _ = d⁻¹ * (d * (quot n (k+1) : ZMod 5)) := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    _ = _ := by change _ = (d⁻¹ * r) * _; rw [he']; exact (mul_assoc _ _ _).symm

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842

def digit (e : ℕ) (a : ZMod 5) : ℕ :=
  if a.val % 2 = e then a.val else a.val + 5

theorem digit_eq {n k e : ℕ} (h : quot n k % 2 = e) :
    phaseDigit n k = digit e (-(quot n k : ZMod 5)) := by
  obtain ⟨hlt,hpar,hmod⟩ := digit_mods (n := n) (k := k)
  rw [← hmod, digit, ZMod.val_natCast]
  split <;> omega

-- Enumerate the possible blocks from the starting residue and multiplier.
theorem even_compression (a c : ZMod 5) (ha : a ≠ 0) (hc : c ≠ 0) :
    compressDigits (digit 0 a) (digit 0 (c*a)) (digit 0 (c*(c*a))) (digit 0 (c*(c*(c*a))))
      ∈ conjecturedSet := by
  fin_cases a <;> fin_cases c <;> first | contradiction | decide

theorem odd_compression (u : ZMod 5) (hu : u ≠ 0) :
    compressDigits (digit 1 (-u^3)) (digit 1 (-u^4)) (digit 1 (-u^5)) (digit 1 (-u^6))
      ∈ conjecturedSet := by
  fin_cases u <;> first | contradiction | decide

theorem phases_five {n b : ℕ} (hn : 2 ≤ n)
    (h : ∀ k ≥ b, val 2 n k < val 5 n k) :
    compressDigits (phaseDigit n b) (phaseDigit n (b+1)) (phaseDigit n (b+2))
      (phaseDigit n (b+3)) ∈ conjecturedSet := by
  rw [digit_five hn (h b le_rfl), digit_five hn (h (b+1) (by omega)),
    digit_five hn (h (b+2) (by omega)), digit_five hn (h (b+3) (by omega))]
  decide

theorem phases_even {n b : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) (h4 : ∀ k ≥ b, 4 ∣ gap n k)
    (h : ∀ k ≥ b, val 5 n k < val 2 n k) :
    compressDigits (phaseDigit n b) (phaseDigit n (b+1)) (phaseDigit n (b+2))
      (phaseDigit n (b+3)) ∈ conjecturedSet := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hs (k : ℕ) (hk : k ≥ b) : stableDigits n k = val 5 n k := by
    rw [stable_min, min_eq_right (h k hk).le]
  have hp (k : ℕ) (hk : k ≥ b) : quot n k % 2 = 0 := by
    have he := quot_dvd (p := 2) (k := k) hn val2_ten
    rw [hs k hk] at he
    exact Nat.mod_eq_zero_of_dvd (he.mpr (h k hk))
  have hu : ¬5 ∣ quot n b := by
    have he := quot_dvd (p := 5) (k := b) hn val5_ten
    rw [hs b le_rfl] at he
    exact fun hd => (lt_irrefl _) (he.mp hd)
  let c := multiplier n b
  obtain ⟨hc,hstep⟩ : c ≠ 0 ∧ _ := quot_geom5 hn h5 h4 (fun k hk => (h k hk).le)
  have hd (k : ℕ) (hk : k ≥ b) :
      -(quot n (k+1) : ZMod 5) = c * -(quot n k : ZMod 5) := by
    rw [hstep k hk, mul_neg]
  rw [digit_eq (hp b le_rfl), digit_eq (hp (b+1) (by omega)),
    digit_eq (hp (b+2) (by omega)), digit_eq (hp (b+3) (by omega))]
  rw [show b+3 = b+2+1 by omega, hd (b+2) (by omega)]
  rw [show b+2 = b+1+1 by omega, hd (b+1) (by omega), hd b le_rfl]
  exact even_compression _ _ (neg_ne_zero.mpr (cast5_ne_zero hu)) hc

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem one_le_val {p x : ℕ} [Fact (Nat.Prime p)] (hx : x ≠ 0) (h : p ∣ x) :
    1 ≤ padicValNat p x := (padicValNat_dvd_iff_le hx).mp (by simpa using h)

theorem odd_gap_four {n : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) {k : ℕ} (hk : 1 ≤ k) :
    4 ∣ gap n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp : n % 2 = 1 := by omega
  exact (Nat.modEq_iff_dvd' (tower_lt hn (j+1)).le).mp
    ((tet_odd_mod4 hp j).trans (tet_odd_mod4 hp (j+1)).symm)

theorem odd_val2 {n k : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) :
    val 2 n (k+1) = val 2 n k + a2 n := by
  apply val2_step hn ho
  by_cases hk : k = 0
  · subst k
    rw [gap_zero]
    omega
  exact dvd_trans (by decide : 2 ∣ (4:ℕ)) (odd_gap_four hn ho (by omega))

theorem val_zero (p n : ℕ) : val p n 0 = padicValNat p (n-1) := by rw [val, gap_zero]

theorem a2_ge_two {n : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) : 2 ≤ a2 n := by
  have h₁ := one_le_val (p := 2) (by omega : n-1 ≠ 0) (by omega : 2 ∣ n-1)
  have h₂ := one_le_val (p := 2) (by omega : n+1 ≠ 0) (by omega : 2 ∣ n+1)
  have hc : 4 ∣ n-1 ∨ 4 ∣ n+1 := by omega
  rcases hc with hc | hc
  · have h := (padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega : n-1 ≠ 0)).mp hc
    unfold a2
    omega
  · have h := (padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega : n+1 ≠ 0)).mp hc
    unfold a2
    omega

theorem a5_from_sub {n : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) (h : 5 ∣ n-1) :
    padicValNat 5 (n-1) = a5 n := by
  have hl := padicValNat.pow_sub_pow (y := 1) (p := 5) (by decide) (by omega : 1 < n) h h5
    (n := 4) (by decide)
  simpa [a5, padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ (4:ℕ))] using hl.symm

theorem val5_zero_cases {n : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) :
    val 5 n 0 = 0 ∨ val 5 n 0 = a5 n := by
  rw [val_zero]
  by_cases h : 5 ∣ n-1
  · exact Or.inr (a5_from_sub hn h5 h)
  · exact Or.inl (padicValNat.eq_zero_of_not_dvd h)

theorem val5_one_cases {n : ℕ} (hn : 2 ≤ n) (h5 : ¬5 ∣ n) :
    val 5 n 1 = 0 ∨ val 5 n 1 = a5 n + val 5 n 0 := val5_step_cond hn h5

theorem min_swap (n k : ℕ) : stableDigits n k = min (val 5 n k) (val 2 n k) := by
  rw [stable_min, min_comm]

theorem odd_no5_first {n : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) (h5 : ¬5 ∣ n) :
    (∃ b, FirstStable n b ∧ ∀ k ≥ b, val 2 n k < val 5 n k) ∨
    (∃ b, FirstStable n b ∧ ∀ k ≥ b, val 5 n k < val 2 n k) ∨
    (a2 n = a5 n ∧ val 2 n 0 = a5 n ∧ val 5 n 0 = a5 n) := by
  have hF (k : ℕ) (_ : 1 ≤ k) := odd_val2 (k := k) hn ho
  have hG (k : ℕ) (hk : 1 ≤ k) := val5_step hn h5 (odd_gap_four hn ho hk)
  have hp := a2_ge_two hn ho
  have hq := a5_pos hn h5
  have h0 : 1 ≤ val 2 n 0 := by
    rw [val_zero]
    exact one_le_val (by omega) (by omega)
  have h1 : val 2 n 1 = val 2 n 0 + a2 n := odd_val2 hn ho
  rcases lt_trichotomy (a2 n) (a5 n) with hlt | heq | hgt
  · exact Or.inl (first_strict (by omega) (stable_min n) hF
      (fun k hk => by have := hG k hk; omega) (by omega))
  · have diff (k : ℕ) (hk : 1 ≤ k) :
        val 2 n k + val 5 n 1 = val 5 n k + val 2 n 1 := by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ih => have := hF k hk; have := hG k hk; omega
    rcases lt_trichotomy (val 2 n 1) (val 5 n 1) with hl | h | hr
    · have dom (k : ℕ) (hk : 1 ≤ k) : val 2 n k < val 5 n k := by
        have := diff k hk
        omega
      obtain ⟨b,hb,_⟩ := first_nonstrict
        (fun k hk => by rw [stable_min, min_eq_left (dom k hk).le]) hF
      exact Or.inl ⟨b,hb,fun k hk => dom k (le_trans hb.1.1 hk)⟩
    · right; right
      have hh := val5_one_cases hn h5
      have hh' := val5_zero_cases hn h5
      omega
    · have dom (k : ℕ) (hk : 1 ≤ k) : val 5 n k < val 2 n k := by
        have := diff k hk
        omega
      obtain ⟨b,hb,_⟩ := first_nonstrict
        (fun k hk => by rw [stable_min, min_eq_right (dom k hk).le]) hG
      exact Or.inr (Or.inl ⟨b,hb,fun k hk => dom k (le_trans hb.1.1 hk)⟩)
  · exact Or.inr (Or.inl (first_strict hq (min_swap n) hG
      (fun k hk => by have := hF k hk; omega) (by omega)))

theorem twice_le_pow2 (t : ℕ) : 2*t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    have h := Nat.one_le_pow t 2 (by decide)
    omega

theorem val2_size {x : ℕ} (hx : 0 < x) : 2 * padicValNat 2 x ≤ x :=
  (twice_le_pow2 _).trans (Nat.le_of_dvd hx pow_padicValNat_dvd)

theorem val2_once {x : ℕ} (hx : x ≠ 0) (h2 : 2 ∣ x) (h4 : ¬4 ∣ x) :
    padicValNat 2 x = 1 := by
  have hh := one_le_val hx h2
  have hn : ¬2 ≤ padicValNat 2 x := fun h =>
    h4 ((padicValNat_dvd_iff_le (p := 2) (n := 2) hx).mpr h)
  omega

theorem odd_dvd5_first {n : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) (h5 : 5 ∣ n) :
    ∃ b, FirstStable n b ∧ ∀ k ≥ b, val 2 n k < val 5 n k := by
  have hn5 : 5 ≤ n := Nat.le_of_dvd (by omega) h5
  have hc := one_le_val (by omega : n ≠ 0) h5
  have hB := a2_ge_two hn ho
  have hBlim : a2 n < n-1 := by
    have h₁ := val2_size (by omega : 0 < n-1)
    have h₂ := val2_size (by omega : 0 < n+1)
    rcases (show ¬4 ∣ n-1 ∨ ¬4 ∣ n+1 by omega) with h | h
    · have hv := val2_once (by omega : n-1 ≠ 0) (by omega) h
      unfold a2
      omega
    · have hv := val2_once (by omega : n+1 ≠ 0) (by omega) h
      unfold a2
      omega
  have h0 : 1 ≤ val 2 n 0 := by rw [val_zero]; exact one_le_val (by omega) (by omega)
  have h1 : val 2 n 1 = val 2 n 0 + a2 n := odd_val2 hn ho
  apply first_strict (by omega : 0 < a2 n) (stable_min n) (fun _ _ => odd_val2 hn ho) _ (by omega)
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [val_dvd_step hn h5, val_dvd_step hn h5]
  have hg : n-1 ≤ gap n i := by
    have := monotone_nat_of_le_succ (gap_grows hn) (Nat.zero_le i)
    simpa [gap_zero] using this
  have he : tet n (i+1) = tet n i + gap n i := by
    unfold gap
    have := tower_lt hn i
    omega
  rw [he, add_mul]
  have := Nat.le_mul_of_pos_right (gap n i) hc
  omega

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem exp_bound (t : ℕ) (ht : 9 ≤ t) : (3*t)^4 < 5^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h := Nat.pow_le_pow_left (show 3*(t+1) ≤ 4*t by omega) 4
    rw [pow_succ 5 t]
    have h' : (4*t)^4 < (3*t)^4 * 5 := by
      rw [mul_pow, mul_pow]
      have : 0 < t^4 := by positivity
      nlinarith only [this]
    omega

theorem a5_even_bound {n : ℕ} (hn : 4 ≤ n) (he : 2 ∣ n) (h5 : ¬5 ∣ n) : 3*a5 n < n := by
  by_cases h : 26 ≤ n
  · by_contra! hc
    have ha : 9 ≤ a5 n := by omega
    have h1 := exp_bound _ ha
    have h2 := Nat.pow_le_pow_left hc 4
    have h3 : 5 ^ a5 n ≤ n^4-1 := Nat.le_of_dvd (by
      have := Nat.one_lt_pow (n := 4) (by decide) (by omega : 1 < n)
      omega) pow_padicValNat_dvd
    omega
  · have hd : ¬ 5 ^ ((n+2)/3) ∣ n^4-1 := by
      interval_cases n <;> decide
    have ha : a5 n < (n+2)/3 := by
      by_contra! hh
      exact hd (dvd_trans (Nat.pow_dvd_pow 5 hh) pow_padicValNat_dvd)
    omega

theorem even_initial {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) (h5 : ¬5 ∣ n) :
    val 5 n 1 = 0 ∨ (val 5 n 1 = 2*a5 n ∧ val 5 n 2 = 3*a5 n) := by
  by_cases h : 5 ∣ n-1
  · right
    have hm : n ≡ 1 [MOD 5] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr h |>.symm
    have step (k : ℕ) : val 5 n (k+1) = a5 n + val 5 n k := by
      rw [val_coprime_step hn h5, lte5 hn h5 (gap_pos hn k).ne', val]
      apply pow_dvd_sub hn (gap_pos hn k).ne'
      simpa using hm.pow (gap n k)
    have hz : val 5 n 0 = a5 n := by rw [val_zero, a5_from_sub hn h5 h]
    have h1 : val 5 n 1 = a5 n + val 5 n 0 := step 0
    have h2 : val 5 n 2 = a5 n + val 5 n 1 := step 1
    omega
  · left
    rw [val_coprime_step hn h5, gap_zero]
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hnz : 1 ≤ n^(n-1) := Nat.one_le_pow _ _ (by omega)
    have hm := (Nat.modEq_iff_dvd' hnz).mpr hd
    have hm' : (n : ZMod 5) ^ (n-1) = 1 := by
      have hh := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr hm.symm
      exact_mod_cast hh
    have hn' : (n : ZMod 5) ≠ 1 := by
      intro hh
      exact h ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp
        ((ZMod.natCast_eq_natCast_iff 1 n 5).mp (by simpa using hh.symm)))
    rcases (show (n-1) ≡ 1 [MOD 4] ∨ (n-1) ≡ 3 [MOD 4] by unfold Nat.ModEq; omega) with hh | hh
    · rw [pow5_exponent h5 hh, pow_one] at hm'
      exact hn' hm'
    · rw [pow5_exponent h5 hh] at hm'
      generalize hN : (n : ZMod 5) = z at hn' hm'
      fin_cases z <;> contradiction

-- For even bases the 5-adic valuation is strictly smaller from height two.
theorem even_first {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) (h5 : ¬5 ∣ n) :
    ∃ b, FirstStable n b ∧ 2 ≤ b ∧ ∀ k ≥ b, val 5 n k < val 2 n k := by
  have A := a5_pos hn h5
  have hv := one_le_val (by omega : n ≠ 0) he
  have hstart : val 5 n 2 < val 2 n 2 := by
    by_cases h : n = 2
    · subst n
      have hy : val 5 2 2 = 0 := by
        rw [val_coprime_step hn h5, show gap 2 1 = 2 by decide]
        exact padicValNat.eq_zero_of_not_dvd (by decide)
      rw [hy, val_dvd_step hn he, tet_one]
      omega
    have ht := a5_even_bound (by omega : 4 ≤ n) he h5
    have hx : n ≤ val 2 n 2 := by
      rw [val_dvd_step hn he, tet_one]
      exact Nat.le_mul_of_pos_right n hv
    have h1 : val 5 n 1 = 0 ∨ val 5 n 1 = a5 n + val 5 n 0 := val5_step_cond hn h5
    have h2 : val 5 n 2 = 0 ∨ val 5 n 2 = a5 n + val 5 n 1 := val5_step_cond hn h5
    have h0 := val5_zero_cases hn h5
    omega
  have F (k : ℕ) (hk : 2 ≤ k) : val 5 n (k+1) = val 5 n k + a5 n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [add_comm] using val5_step hn h5 (gap_four hn i)
  have hg (k : ℕ) (hk : 2 ≤ k) : gap n (k-1) ≥ n := by
    have h := monotone_nat_of_le_succ (gap_grows hn) (show 1 ≤ k-1 by omega)
    have D : n ≤ gap n 1 := by
      unfold gap
      change n ≤ n ^ tet n 1 - tet n 1
      rw [tet_one]
      have hh := Nat.pow_le_pow_right (n := n) (by omega : 0 < n) hn
      have hh' : n + n ≤ n^2 := by nlinarith
      omega
    exact D.trans h
  have hA : a5 n < n := by
    by_cases h : n = 2
    · subst n
      have : a5 2 = 1 := val_exact (by decide) (by decide) (by decide)
      omega
    · have := a5_even_bound (by omega : 4 ≤ n) he h5
      omega
  have dom (k : ℕ) (hk : 2 ≤ k) : val 5 n k < val 2 n k := by
    induction k, hk using Nat.le_induction with
    | base => exact hstart
    | succ k hk ih =>
      have h5k := F k hk
      have h' := hg k hk
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change n ≤ gap n i at h'
      have heq : tet n (i+1) = tet n i + gap n i := by
        unfold gap
        have := tower_lt hn i
        omega
      rw [val_dvd_step hn he] at ih ⊢
      rw [heq, add_mul]
      have := Nat.le_mul_of_pos_right (gap n i) hv
      omega
  have hr (k : ℕ) (hk : 3 ≤ k) : speed n k = a5 n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [speed_succ n i (by omega), min_swap, min_swap, min_eq_left (dom i (by omega)).le,
      min_eq_left (dom (i+1) (by omega)).le, F i (by omega)]
    omega
  obtain ⟨b,hb⟩ := firstExists ⟨3, by omega, fun k hk => (hr k hk).trans (hr 3 (by omega)).symm⟩
  have hL := hb.1.1
  have hb2 : 2 ≤ b := by
    by_contra! h
    have hb1 : b = 1 := by omega
    subst b
    have hR := firstRate hb hr
    have hR2 := (hb.1.2 2 (by omega)).trans hR
    rw [speed_one] at hR
    rw [show (2:ℕ) = 1+1 by decide, speed_succ n 1 (by omega), min_swap,
      min_eq_left (dom 2 (by omega)).le] at hR2
    rcases even_initial hn he h5 with h | ⟨_,h⟩
    · rw [min_swap, h, zero_min] at hR
      omega
    · omega
  exact ⟨b,hb,hb2,fun k hk => dom k (hb2.trans hk)⟩

end OMA.A376842
namespace OMA.A376842
open OMA.S_oeis_a376842
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Equal valuations fix the first stable height at two and the first quotient at the cube of the initial unit.
theorem tie_first {n : ℕ} (hn : 2 ≤ n) (ho : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hb : a2 n = a5 n) (hx : val 2 n 0 = a5 n) (hy : val 5 n 0 = a5 n) :
    FirstStable n 2 ∧ compressDigits (phaseDigit n 2) (phaseDigit n 3)
      (phaseDigit n 4) (phaseDigit n 5) ∈ conjecturedSet := by
  have hc := a5_pos hn h5
  have h4 (k : ℕ) : 4 ∣ gap n k := by
    by_cases hk : k = 0
    · subst k
      apply (padicValNat_dvd_iff_le (p := 2) (n := 2) (gap_pos hn 0).ne').mpr
      change 2 ≤ val 2 n 0
      rw [hx, ← hb]
      exact a2_ge_two hn ho
    · exact odd_gap_four hn ho (by omega)
  have h5sub : 5 ∣ n-1 := by
    rw [← gap_zero]
    exact (padicValNat_dvd_iff_le (p := 5) (n := 1) (gap_pos hn 0).ne').mpr (by
      change 1 ≤ val 5 n 0
      omega)
  have H (k : ℕ) : val 2 n k = val 5 n k := by
    induction k with
    | zero => exact hx.trans hy.symm
    | succ k ih => rw [odd_val2 hn ho, val5_step hn h5 (h4 k), ih, hb]
  have hs (k : ℕ) : stableDigits n k = val 5 n k := by rw [stable_min, H, min_self]
  have hr (k : ℕ) (hk : 2 ≤ k) : speed n k = a5 n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [speed_succ n i (by omega), hs, hs, val5_step hn h5 (h4 i)]
    omega
  refine ⟨⟨⟨by omega, fun k hk => (hr k hk).trans (hr 2 (by omega)).symm⟩, ?_⟩, ?_⟩
  · intro k hk
    have hk1 := hk.1
    by_contra! hl
    have hkk : k=1 := by omega
    subst k
    have h := (hk.2 2 (by omega)).symm.trans (hr 2 (by omega))
    rw [speed_one, hs, show (1:ℕ) = 0+1 by decide, val5_step hn h5 (h4 0), hy] at h
    omega
  · let u : ZMod 5 := quot n 0
    have h0 : (n : ZMod 5) = 1 := by
      have hh := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr h5sub
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ 5).mpr hh.symm
    have hunit := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr
      (unit_five_pow (by omega : 1 < n) ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr h5sub).symm 4 (by decide))
    rw [show unit 5 4 = 4 by simp [unit, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ (4:ℕ))],
      ← gap_zero n, quot_unit5 (H 0).ge, hy] at hunit
    push_cast at hunit
    have hmul : multiplier n 0 = u := by
      unfold multiplier
      rw [h0, one_pow, one_mul, hunit]
      have hd : (4 : ZMod 5) * 2 ^ a5 n ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
      change ((4 : ZMod 5) * 2 ^ a5 n)⁻¹ * ((2 ^ a5 n * u) * 4) = u
      rw [show (2 ^ a5 n * u) * (4 : ZMod 5) = (4 * 2 ^ a5 n) * u by ac_rfl,
        ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    obtain ⟨hu,hstep⟩ := quot_geom5 (b := 0) hn h5 (fun k _ => h4 k) (fun k _ => (H k).ge)
    rw [hmul] at hu hstep
    have hp (k : ℕ) : quot n k % 2 = 1 := by
      have hh := quot_dvd (p := 2) (k := k) hn val2_ten
      rw [hs, H, lt_self_iff_false, iff_false, Nat.dvd_iff_mod_eq_zero] at hh
      omega
    have hP (k : ℕ) : (quot n k : ZMod 5) = u ^ (k+1) := by
      induction k with
      | zero => simp [u]
      | succ k ih => rw [hstep k (by omega), ih, pow_succ u (k+1), mul_comm]
    simp only [digit_eq (hp 2), digit_eq (hp 3), digit_eq (hp 4), digit_eq (hp 5), hP]
    exact odd_compression u hu

end OMA.A376842

open OMA.S_oeis_a376842 OMA.A376842 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376842.main := by
  intro n hn h10
  have hh : ¬ (2 ∣ n ∧ 5 ∣ n) := by omega
  by_cases he : 2 ∣ n
  · have h5 : ¬ 5 ∣ n := fun h => hh ⟨he,h⟩
    obtain ⟨b,hb,hb2,h⟩ := even_first hn he h5
    refine ⟨b,hb,phases_even hn h5 ?_ h⟩
    intro k hk
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (hb2.trans hk)
    simpa [add_comm] using gap_four hn i
  · by_cases h5 : 5 ∣ n
    · obtain ⟨b,hb,h⟩ := odd_dvd5_first hn he h5
      exact ⟨b,hb,phases_five hn h⟩
    · rcases odd_no5_first hn he h5 with ⟨b,hb,h⟩ | ⟨b,hb,h⟩ | ⟨hc,hu,hv⟩
      · exact ⟨b,hb,phases_five hn h⟩
      · exact ⟨b,hb,phases_even hn h5 (fun k hk => odd_gap_four hn he (hb.1.1.trans hk)) h⟩
      · obtain ⟨hb,h⟩ := tie_first hn he h5 hc hu hv
        exact ⟨2,hb,h⟩
