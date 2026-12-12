import OMAReductions.R_oeis_a191355_R1_H2_R1

-- Step oeis-a191355.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a191355.R1.H2.R1
-- Credit: @para1lel
-- H2 := ∀ k : ℕ, 10 ≤ k → k % 10 = 7 → IsPal k →     (k / 10 ^ ((Nat.digits 10 k).length - 3) = 725 ∨       k / 10 ^ ((Nat.digits 10 k).length - 3) = 727 ∨       k / 10 ^ ((Nat.digits 10 k).length - 3) = 729) →     ¬ IsPal (k ^ 3)

namespace CubeMirror

open OMA.S_oeis_a191355 OMA.R_oeis_a191355_R1_H2_R1

-- The leading block of k, its matching suffix, and the leading block of k³.
structure Block where
  p : ℕ
  s : ℕ
  g : ℕ

def front (k w : ℕ) := k / 10 ^ ((Nat.digits 10 k).length - w)

def state (k w : ℕ) : Block := ⟨front k w, k % 10^w, front (k^3) w⟩

def extend (N : ℕ) (x : Block) (a : ℕ) : Block :=
  let z := x.s + N*a
  ⟨10*x.p + a, z, 10*x.g + z^3 / N % 10⟩

lemma grow_front {n w : ℕ} (hn : n ≠ 0) (h : IsPal n)
    (hw : w < (Nat.digits 10 n).length) :
    front n (w+1) = 10 * front n w + n / 10^w % 10 := by
  have hd := pal_sym hn h hw
  rw [digit_get hn hw, digit_get hn (by omega)] at hd
  unfold front
  rw [hd, show (Nat.digits 10 n).length - 1 - w = (Nat.digits 10 n).length - (w+1) by omega]
  rw [show (Nat.digits 10 n).length - w = (Nat.digits 10 n).length - (w+1) + 1 by omega,
    pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ 10).symm

lemma grow_suffix (n w : ℕ) :
    n % 10^(w+1) = n % 10^w + 10^w * (n / 10^w % 10) := by
  rw [pow_succ]
  exact Nat.mod_mul

lemma grow_state {k w : ℕ} (hk : k ≠ 0) (h : IsPal k) (hc : IsPal (k^3))
    (len : (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length)
    (hw : w < (Nat.digits 10 k).length) :
    state k (w+1) = extend (10^w) (state k w) (k / 10^w % 10) := by
  have hz : (k % 10^(w+1))^3 / 10^w % 10 = k^3 / 10^w % 10 := by
    have aux : (k % 10^(w+1))^3 % 10^(w+1) = k^3 % 10^(w+1) := by
      rw [← Nat.pow_mod]
    rw [pow_succ 10 w] at aux
    rw [pow_succ 10 w]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (k^3), aux]
  simp only [state, extend, grow_front hk h hw, grow_front (pow_ne_zero 3 hk) hc
    (show w < (Nat.digits 10 (k^3)).length by omega), ← grow_suffix, hz]

-- The two intervals for the cube must intersect.
def possible (N : ℕ) (x : Block) : Bool :=
  decide (x.p^3 < (x.g+1)*N^2 ∧ x.g*N^2 < (x.p+1)^3)

lemma state_possible {k w : ℕ}
    (len : (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length)
    (hw : w ≤ (Nat.digits 10 k).length) : possible (10^w) (state k w) = true := by
  let d := (Nat.digits 10 k).length
  let m := 10^(d-w)
  have hm : 0 < m := pow_pos (by decide) _
  have hex : 10^((Nat.digits 10 (k^3)).length-w) = (10^w)^2 * m^3 := by
    change _ = (10^w)^2 * (10^(d-w))^3
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    dsimp [d]; omega
  have hcg : front (k^3) w = k^3 / ((10^w)^2 * m^3) := by rw [front, hex]
  have hp : front k w = k / m := rfl
  simp only [possible, state, hp, hcg]
  apply decide_eq_true
  constructor
  · apply (Nat.mul_lt_mul_right (pow_pos hm 3)).mp
    rw [← mul_pow, mul_assoc]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)
      ((Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _))
  · apply (Nat.mul_lt_mul_right (pow_pos hm 3)).mp
    rw [← mul_pow, mul_assoc]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (Nat.pow_lt_pow_left
      ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)) (by decide))

-- For each width beyond the finite search, the only remaining prefixes are
-- 7299…99 and 7299…97. Encode their distances from the limiting decimal.
def recurring (N : ℕ) (x : Block) : Bool :=
  decide ((100*(x.p+1) = 73*N ∧ 10*(x.s+73) = 10*N ∧ 1000000*(x.g+1) = 389017*N) ∨
    (100*(x.p+3) = 73*N ∧ 10*(x.s+73) = 8*N ∧ 1000000*(x.g+5) = 389017*N))

def search : ℕ → ℕ → Block → Bool
  | 0, N, x => !possible N x || recurring N x
  | r+1, N, x => !possible N x ||
      (decide (x.p ≠ x.s ∨ x.p^3 < x.g*N^2) &&
        (List.range 10).all fun a => search r (N*10) (extend N x a))

def fromPrefix : ℕ → ℕ → Block
  | 0, _ => ⟨0, 0, 0⟩
  | w+1, p => extend (10^w) (fromPrefix w (p/10)) (p%10)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma seeds : search 9 1000 (fromPrefix 3 725) = true ∧
    search 9 1000 (fromPrefix 3 727) = true ∧
    search 9 1000 (fromPrefix 3 729) = true := by
  decide +kernel

lemma state_prefix {k : ℕ} (hk : k ≠ 0) (h : IsPal k) (hc : IsPal (k^3))
    (len : (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length)
    (w : ℕ) (hw : w ≤ (Nat.digits 10 k).length) :
    state k w = fromPrefix w (front k w) := by
  induction w with
  | zero =>
    simp [state, fromPrefix, front, Nat.mod_one, Nat.div_eq_of_lt (pow_bounds hk rfl).2,
      Nat.div_eq_of_lt (pow_bounds (pow_ne_zero 3 hk) rfl).2]
  | succ w ih =>
    have hd : k / 10^w % 10 < 10 := Nat.mod_lt _ (by decide)
    rw [grow_state hk h hc len hw, fromPrefix, grow_front hk h hw, ih (by omega)]
    rw [show (10 * front k w + k / 10^w % 10) / 10 = front k w by omega,
        show (10 * front k w + k / 10^w % 10) % 10 = k / 10^w % 10 by omega]

lemma terminal {k w : ℕ} (hk : k ≠ 0)
    (len : (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length)
    (hw : w = (Nat.digits 10 k).length) :
    (state k w).p = k ∧ (state k w).s = k ∧ (state k w).g * (10^w)^2 ≤ (state k w).p^3 := by
  have ht := (pow_bounds hk hw).2
  have e : (Nat.digits 10 (k^3)).length - w = w*2 := by omega
  simp only [state, front, e, pow_mul, Nat.mod_eq_of_lt ht,
    show (Nat.digits 10 k).length - w = 0 by omega, pow_zero, Nat.div_one]
  exact ⟨trivial, trivial, Nat.div_mul_le_self _ _⟩

lemma searched {k : ℕ} (hk : k ≠ 0) (h : IsPal k) (hc : IsPal (k^3))
    (len : (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length)
    (r w : ℕ) (hw : w ≤ (Nat.digits 10 k).length)
    (hs : search r (10^w) (state k w) = true) :
    w+r ≤ (Nat.digits 10 k).length ∧ recurring (10^(w+r)) (state k (w+r)) = true := by
  induction r generalizing w with
  | zero =>
    simp only [search, state_possible len hw, Bool.not_true, Bool.false_or] at hs
    exact ⟨hw, hs⟩
  | succ r ih =>
    simp only [search, state_possible len hw, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, List.all_eq_true] at hs
    have ht : w < (Nat.digits 10 k).length := by
      by_contra! hn
      obtain ⟨hp, hq, hg⟩ := terminal hk len (le_antisymm hn hw).symm
      exact (of_decide_eq_true hs.1).elim (fun he => he (hp.trans hq.symm))
        (fun he => (not_lt.mpr hg) he)
    rw [show w + (r+1) = (w+1)+r by omega]
    apply ih (w+1) ht
    rw [grow_state hk h hc len ht, pow_succ]
    exact hs.2 _ (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 10)))

-- The suffix z is -73 modulo B = 10^(w-1). For the next cube digit we
-- need only the linear term of the expansion of (B*c - 73)^3, and a borrow.
lemma cube_digit (B c z : ℕ) (hB : 389017 < B) (hb : 100 ∣ B) (hc : 0 < c)
    (hz : z + 73 = B*c) :
    z^3 / (B*10) % 10 = (15987*c - 1) / 10 % 10 := by
  have he : z^3 + 389017 + B*(219*B*c^2) = B*(B^2*c^3 + 15987*c) := by
    calc
      _ = z^3 + 389017 + 219*(B*c)^2 := by ring
      _ = (B*c)^3 + 15987*(B*c) := by rw [← hz]; ring
      _ = _ := by ring
  have hq : z^3/B + 1 + 219*B*c^2 = B^2*c^3 + 15987*c := by
    have hl := Nat.mul_div_le (z^3) B
    have hh := (Nat.div_lt_iff_lt_mul (show 0 < B by omega)).mp (Nat.lt_succ_self (z^3/B))
    rw [Nat.succ_eq_add_one, mul_comm _ B] at hh
    apply le_antisymm
    · by_contra! hgt
      have := Nat.mul_le_mul_left B (Nat.le_of_lt_succ (show B^2*c^3+15987*c <
        (z^3/B + 219*B*c^2)+1 by omega))
      rw [mul_add B (z^3/B)] at this
      omega
    · by_contra! hgt
      have := Nat.mul_le_mul_left B (show z^3/B+1+219*B*c^2+1 ≤ B^2*c^3+15987*c by omega)
      rw [mul_add B (_ + _), mul_add B (z^3/B+1), mul_one] at this
      omega
  have hab : 100 ∣ 219*B*c^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
  have hbb : 100 ∣ B^2*c^3 := dvd_mul_of_dvd_left (dvd_pow hb (by decide : 2 ≠ 0)) _
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbb
  have heq : z^3 / B + 100*u = 15987*c - 1 + 100*v := by omega
  have hm := congrArg (fun t => t % 100) heq
  simp only [Nat.add_mul_mod_self_left] at hm
  rw [← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_div_self (15987*c-1)]
  exact congrArg (fun t => t / 10) hm

-- For x close to 0.73 N the normalized slope of x³ is between 1.59 and 1.60.
lemma slope (N x y : ℕ) (h : 100*x = 73*N) (h₁ : 729*N ≤ 1000*y) (h₂ : y ≤ x) :
    159*N^2 ≤ 100*(x^2+x*y+y^2) ∧ 100*(x^2+x*y+y^2) ≤ 160*N^2 := by
  have hy := Nat.pow_le_pow_left h₁ 2
  have hx := congrArg (fun t : ℕ => t^2) h
  have hxy := Nat.pow_le_pow_left h₂ 2
  have hl := Nat.mul_le_mul_right y h₂
  have hu := Nat.mul_le_mul_left x h₂
  constructor <;> nlinarith

lemma cube_center (N x y : ℕ) (hx : 100*x = 73*N) (hy : 1000000*y = 389017*N) :
    x^3 = y*N^2 := by
  apply Nat.mul_left_cancel (by decide : 0 < 1000000)
  rw [← mul_assoc, hy, mul_assoc 389017, ← pow_succ', show 1000000 = 100^3 by decide,
    ← mul_pow, hx, mul_pow]
  rfl

lemma offsets (N x y p g u v : ℕ) (hN : 100000 ≤ N)
    (hx : 100*x = 73*N) (hy : 1000000*y = 389017*N)
    (hp : p+u = x) (hg : g+v = y) (hu : 1 ≤ u) (hum : u ≤ 30)
    (hl : p^3 < (g+1)*N^2) (hh : g*N^2 < (p+1)^3) :
    159*(u-1) < 100*v ∧ 100*(v-1) < 160*u := by
  have hpow := cube_center N x y hx hy
  clear hy
  have hpos : 0 < N^2 := pow_pos (lt_of_lt_of_le (by decide : 0 < 100000) hN) _
  have hs := (slope N x (p+1) hx (by linarith only [hx, hN, hp, hum])
    (by rw [← hp]; exact Nat.add_le_add_left hu p)).1
  have ht := (slope N x p hx (by linarith only [hx, hN, hp, hum])
    (by rw [← hp]; exact Nat.le_add_right _ _)).2
  constructor
  · apply (Nat.mul_lt_mul_right hpos).mp
    have he : (x^2 + x*(p+1) + (p+1)^2)*(u-1) + (p+1)^3 = x^3 := by
      have eq : x = (p+1)+(u-1) := by rw [← hp, add_assoc, Nat.add_sub_cancel' hu]
      rw [eq]; ring
    have hv := congrArg (fun t : ℕ => t*N^2) hg
    linarith only [Nat.mul_le_mul_right (u-1) hs, he, hh, hpow, hv]
  · apply (Nat.mul_lt_mul_right hpos).mp
    have he : (x^2+x*p+p^2)*u+p^3 = x^3 := by rw [← hp]; ring
    by_cases hv : v = 0
    · rw [hv, Nat.zero_sub, mul_zero, zero_mul]
      exact Nat.mul_pos (Nat.mul_pos (by decide) hu) hpos
    have hgv := congrArg (fun t : ℕ => t*N^2)
      (show g+1+(v-1) = y by rw [add_assoc, Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hv), hg])
    linarith only [Nat.mul_le_mul_right u ht, he, hl, hpow, hgv]

lemma step_bound (N : ℕ) (x : Block) (a r t c : ℕ)
    (hB : 389017 < N/10) (hb : 100 ∣ N/10) (h10 : N/10*10 = N)
    (ha : a < 10) (hr : 1 ≤ r) (hr' : r ≤ 3) (ht : 1 ≤ t) (hc : 0 < c)
    (hp : 100*(x.p+r) = 73*N) (hs : 10*(x.s+73) = c*N)
    (hg : 1000000*(x.g+t) = 389017*N)
    (good : possible (N*10) (extend N x a) = true) :
    let b := (15987*(c+10*a) - 1)/10%10
    (x.s+N*a)^3/N%10 = b ∧ 159*(10*r-a-1) < 100*(10*t-b) ∧
      100*(10*t-b-1) < 160*(10*r-a) := by
  have hz : x.s + N*a + 73 = N/10*(c+10*a) := by
    apply Nat.mul_left_cancel (by decide : 0 < 10)
    calc
      _ = c*N + 10*(N*a) := by omega
      _ = N*(c+10*a) := by ring
      _ = _ := by rw [← mul_assoc, mul_comm 10 (N/10), h10]
  have hd := cube_digit (N/10) (c+10*a) (x.s + N*a) hB hb (by omega) hz
  rw [h10] at hd
  refine ⟨hd, ?_⟩
  rw [← hd]
  have hl := of_decide_eq_true good
  simp only [extend] at hl
  exact offsets (N*10) (10*(x.p+r)) (10*(x.g+t)) (10*x.p+a)
    (10*x.g+(x.s+N*a)^3/N%10) (10*r-a) (10*t-(x.s+N*a)^3/N%10)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hl.1 hl.2

set_option maxHeartbeats 600000 in
lemma transitions (w : ℕ) (hw : 12 ≤ w) (x : Block) (a : ℕ) (ha : a < 10)
    (hin : recurring (10^w) x = true)
    (good : possible (10^w*10) (extend (10^w) x a) = true) :
    recurring (10^w*10) (extend (10^w) x a) = true := by
  have hl : 10^12 ≤ 10^w := Nat.pow_le_pow_right (by decide) hw
  have hb : 100 ∣ 10^w/10 := by
    have h : 10^3 ∣ 10^w := pow_dvd_pow _ (by omega)
    change 1000 ∣ 10^w at h
    omega
  have hm : 10^w/10*10 = 10^w := Nat.div_mul_cancel (dvd_pow_self 10 (by omega))
  have step := step_bound (10^w) x a
  have hB : 389017 < 10^w/10 := by omega
  rcases of_decide_eq_true hin with ⟨hp, hs, hg⟩ | ⟨hp, hs, hg⟩
  · obtain ⟨hd, h₁, h₂⟩ := step 1 1 10 hB hb hm ha (by decide) (by decide) (by decide)
      (by decide) hp hs hg good
    have hv : (a = 7 ∧ (15987*(10+10*a)-1)/10%10 = 5) ∨
        (a = 9 ∧ (15987*(10+10*a)-1)/10%10 = 9) := by
      clear * - ha h₁ h₂
      interval_cases a <;> norm_num at *
    apply decide_eq_true
    simp only [extend]
    rcases hv with ⟨ha', hd'⟩ | ⟨ha', hd'⟩
    · right; rw [hd, hd', ha']
      exact ⟨by linarith only [hp], by linarith only [hs], by linarith only [hg]⟩
    · left; rw [hd, hd', ha']
      exact ⟨by linarith only [hp], by linarith only [hs], by linarith only [hg]⟩
  · obtain ⟨_, h₁, h₂⟩ := step 3 5 8 hB hb hm ha (by decide) (by decide) (by decide)
      (by decide) hp hs hg good
    exfalso
    clear * - ha h₁ h₂
    interval_cases a <;> norm_num at *

lemma cube_length {k : ℕ} (hk : k ≠ 0) (h : 725 ≤ front k 3) :
    3 ≤ (Nat.digits 10 k).length ∧
      (Nat.digits 10 (k^3)).length = 3 * (Nat.digits 10 k).length := by
  let d := (Nat.digits 10 k).length
  have hh : k < 10^d := (pow_bounds hk rfl).2
  have hp : 725 * 10^(d-3) ≤ k :=
    le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)
  have hd : 3 ≤ d := by
    by_contra! ht
    have hle := Nat.pow_le_pow_right (by decide : 0 < 10) (show d ≤ 2 by omega)
    rw [show d-3 = 0 by omega] at hp
    omega
  have hll : 10^(3*d-1) ≤ k^3 := by
    apply le_trans _ (Nat.pow_le_pow_left hp _)
    rw [show 3*d-1 = 8 + (d-3)*3 by omega, pow_add, mul_pow, pow_mul]
    exact Nat.mul_le_mul_right _ (by decide : 10^8 ≤ 725^3)
  have hhh : k^3 < 10^(3*d) := by
    rw [mul_comm 3 d, pow_mul]
    exact Nat.pow_lt_pow_left hh (by decide)
  have ht := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).2 hll
  have hs := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 hhh
  refine ⟨hd, ?_⟩
  change _ = 3*d
  omega

end CubeMirror

open CubeMirror

theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R1.H2 := by
  intro k hk _ h hp hc
  change front k 3 = 725 ∨ front k 3 = 727 ∨ front k 3 = 729 at hp
  have h0 : k ≠ 0 := by omega
  obtain ⟨hd, len⟩ := cube_length h0 (by omega)
  have hs : search 9 (10^3) (state k 3) = true := by
    rw [state_prefix h0 h hc len 3 hd]
    rcases hp with he | he | he
    · rw [he]; exact seeds.1
    · rw [he]; exact seeds.2.1
    · rw [he]; exact seeds.2.2
  obtain ⟨h12, hr⟩ := searched h0 h hc len 9 3 hd hs
  have all : ∀ w : ℕ, 12 ≤ w → w ≤ (Nat.digits 10 k).length →
      recurring (10^w) (state k w) = true := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => exact fun _ => hr
    | succ w hw ih =>
      intro hl
      have hg := state_possible len hl
      rw [grow_state h0 h hc len hl, pow_succ] at hg ⊢
      exact transitions w hw _ _ (Nat.mod_lt _ (by decide : 0 < 10)) (ih (by omega)) hg
  have ht := of_decide_eq_true (all _ h12 le_rfl)
  obtain ⟨hp', hq', _⟩ := terminal h0 len rfl
  have hm : 10^12 ≤ 10^(Nat.digits 10 k).length := Nat.pow_le_pow_right (by decide) h12
  rcases ht with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

