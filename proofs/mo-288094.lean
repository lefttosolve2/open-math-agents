import OMAStatements.S_mo_288094

/-!
The Mersenne implication uses the rotation of bit columns from Fedja’s
[MathOverflow answer](https://mathoverflow.net/a/288302). The converse uses
Shahrooz Janbaz’s [case split](https://mathoverflow.net/a/516203), with the
successor overlap identity replacing the valuation sum.
-/

open scoped BigOperators

namespace OMA.MO288094

def weight (x : ℕ) : ℕ := (Nat.digits 2 x).sum

def overlap (x y : ℕ) : ℕ := weight (x &&& y)

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

@[simp] theorem overlap_zero_left (x : ℕ) : overlap 0 x = 0 := by simp [overlap]

@[simp] theorem overlap_zero_right (x : ℕ) : overlap x 0 = 0 := by simp [overlap]

theorem overlap_comm (x y : ℕ) : overlap x y = overlap y x := by
  rw [overlap, overlap, Nat.land_comm]

@[simp] theorem overlap_self (x : ℕ) : overlap x x = weight x := by simp [overlap]

theorem weight_div (x : ℕ) : weight x = weight (x / 2) + x % 2 := by
  by_cases hx : x = 0
  · subst x
    rfl
  unfold weight
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx, List.sum_cons, add_comm]

theorem weight_bit (b : Bool) (x : ℕ) : weight (Nat.bit b x) = weight x + b.toNat := by
  rw [weight_div (Nat.bit b x)]
  cases b
  · simp [Nat.bit]
  · change weight ((2*x+1)/2) + (2*x+1)%2 = weight x + 1
    rw [show (2*x+1)/2=x by omega, show (2*x+1)%2=1 by omega]

theorem overlap_bit (a b : Bool) (x y : ℕ) :
    overlap (Nat.bit a x) (Nat.bit b y) = overlap x y + (a && b).toNat := by
  unfold overlap
  rw [Nat.land_bit, weight_bit]

theorem overlap_div (x y : ℕ) :
    overlap x y = overlap (x / 2) (y / 2) + (x % 2) * (y % 2) := by
  have hx : Nat.bit x.bodd (x / 2) = x := by
    simpa only [Nat.div2_val] using Nat.bit_bodd_div2 x
  have hy : Nat.bit y.bodd (y / 2) = y := by
    simpa only [Nat.div2_val] using Nat.bit_bodd_div2 y
  conv_lhs => rw [← hx, ← hy]
  rw [overlap_bit, Nat.mod_two_of_bodd x, Nat.mod_two_of_bodd y]
  cases x.bodd <;> cases y.bodd <;> rfl

@[simp] theorem weight_double (x : ℕ) : weight (2*x) = weight x := by
  rw [weight_div (2*x), show (2*x)/2=x by omega, show (2*x)%2=0 by omega, add_zero]

@[simp] theorem weight_double_succ (x : ℕ) : weight (2*x+1) = weight x + 1 := by
  rw [weight_div (2*x+1), show (2*x+1)/2=x by omega, show (2*x+1)%2=1 by omega]

@[simp] theorem overlap_double_double (x y : ℕ) :
    overlap (2*x) (2*y) = overlap x y := by
  rw [overlap_div (2*x) (2*y)]
  have hx : (2*x) / 2 = x := by omega
  have hy : (2*y) / 2 = y := by omega
  rw [hx, hy, show 2*x%2=0 by omega, zero_mul, add_zero]

@[simp] theorem overlap_double_succ (x y : ℕ) :
    overlap (2*x) (2*y+1) = overlap x y := by
  rw [overlap_div (2*x) (2*y+1)]
  have hx : (2*x) / 2 = x := by omega
  have hy : (2*y+1) / 2 = y := by omega
  rw [hx, hy, show 2*x%2=0 by omega, zero_mul, add_zero]

@[simp] theorem overlap_succ_double (x y : ℕ) :
    overlap (2*x+1) (2*y) = overlap x y := by
  rw [overlap_comm, overlap_double_succ, overlap_comm]

@[simp] theorem overlap_double_succ_double_succ (x y : ℕ) :
    overlap (2*x+1) (2*y+1) = overlap x y + 1 := by
  rw [overlap_div (2*x+1) (2*y+1)]
  have hx : (2*x+1) / 2 = x := by omega
  have hy : (2*y+1) / 2 = y := by omega
  rw [hx, hy, show (2*x+1)%2=1 by omega, show (2*y+1)%2=1 by omega, one_mul]

/-- Adding one introduces exactly one new one-bit. -/
theorem weight_succ_eq_overlap_add_one (v : ℕ) :
    weight (v+1) = overlap v (v+1) + 1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    have h := Nat.mod_add_div v 2
    have hr := Nat.mod_lt v (by decide : 0 < 2)
    by_cases hv : v % 2 = 0
    · rw [show v = 2*(v/2) by omega, weight_double_succ, overlap_double_succ, overlap_self]
    · let u := v/2
      have h₁ : v = 2*u+1 := by omega
      rw [h₁, show 2*u+1+1=2*(u+1) by omega, weight_double, overlap_succ_double]
      exact ih u (by omega)

private theorem mul_pow_succ (s x : ℕ) : x*2^(s+1) = (x*2^s)*2 := by
  rw [pow_succ, mul_assoc]

theorem overlap_concat (s x y u v : ℕ) (hu : u < 2^s) (hv : v < 2^s) :
    overlap (x*2^s+u) (y*2^s+v) = overlap x y + overlap u v := by
  induction s generalizing u v with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hu hv
    simp [hu, hv]
  | succ s ih =>
    have hu' : u/2 < 2^s := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hu)
    have hv' : v/2 < 2^s := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hv)
    rw [mul_pow_succ s x, mul_pow_succ s y, overlap_div ((x*2^s)*2+u) ((y*2^s)*2+v),
      show ((x*2^s)*2+u)/2 = x*2^s+u/2 by omega,
      show ((y*2^s)*2+v)/2 = y*2^s+v/2 by omega,
      show ((x*2^s)*2+u)%2 = u%2 by omega,
      show ((y*2^s)*2+v)%2 = v%2 by omega,
      ih _ _ hu' hv', overlap_div u v]
    ac_rfl

theorem weight_concat (s x u : ℕ) (hu : u < 2^s) :
    weight (x*2^s+u) = weight x + weight u := by
  simpa only [overlap_self] using overlap_concat s x x u u hu hu

theorem odd_times_pow_two (m : ℕ) (hm : 0 < m) :
    ∃ a q : ℕ, q % 2 = 1 ∧ m = q * 2^a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hr := Nat.mod_lt m (by decide : 0 < 2)
    have hd := Nat.mod_add_div m 2
    by_cases h : m%2=1
    · exact ⟨0, m, h, by simp⟩
    · obtain ⟨a, q, hq, ha⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨a+1, q, hq, ?_⟩
      rw [mul_pow_succ, ← ha]
      omega

theorem nat_even_iff_cast_zero (x : ℕ) : Even x ↔ (x : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]

theorem add_self_zmod (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2:ZMod 2)=0 from ZMod.natCast_self 2, zero_mul]

theorem nat_cast_two_mul (x : ℕ) : ((2*x : ℕ) : ZMod 2) = 0 := by
  rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem sum_range_append {R : Type*} [AddCommMonoid R] (f : ℕ → R) (u v : ℕ) :
    (∑ j ∈ Finset.range (u+v), f j) =
      (∑ j ∈ Finset.range u, f j) + ∑ j ∈ Finset.range v, f (u+j) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [show u+(v+1)=u+v+1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p q : ℕ) :
    (∑ j ∈ Finset.range (p*q), f j) =
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range q, f (a*q+b) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_append, ih, Finset.sum_range_succ]

theorem sum_range_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (q : ℕ) :
    (∑ j ∈ Finset.range (2*q), f j) =
      ∑ v ∈ Finset.range q, (f (2*v) + f (2*v+1)) := by
  rw [mul_comm 2 q, sum_range_blocks]
  apply Finset.sum_congr rfl
  intro v _
  simp [Finset.sum_range_succ, mul_comm]

end OMA.MO288094

open scoped BigOperators

namespace OMA.MO288094

open OMA.S_mo_288094 (common)

def overlapPrefix (m d : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range m, (overlap j (j+d) : ZMod 2)

theorem prefix_succ (m d : ℕ) :
    overlapPrefix (m+1) d = overlapPrefix m d + (overlap m (m+d) : ZMod 2) := by
  exact Finset.sum_range_succ _ _

theorem prefix_start_one (m d : ℕ) :
    overlapPrefix (m+1) d = ∑ j ∈ Finset.range m, (overlap (j+1) (j+1+d) : ZMod 2) := by
  unfold overlapPrefix
  rw [Finset.sum_range_succ']
  simp

theorem cyclic_sum_split {R : Type*} [AddCommMonoid R] (B : ℕ → ℕ → R)
    (hcomm : ∀ x y, B x y = B y x) {n d : ℕ} (hd : d ≤ n) :
    (∑ j ∈ Finset.range n, B (j+1) ((j+d)%n+1)) =
      (∑ j ∈ Finset.range (n-d), B (j+1) (j+1+d)) +
        ∑ j ∈ Finset.range d, B (j+1) (j+1+(n-d)) := by
  have he : n = (n-d)+d := (Nat.sub_add_cancel hd).symm
  calc
    _ = (∑ j ∈ Finset.range (n-d), B (j+1) ((j+d)%n+1)) +
        ∑ j ∈ Finset.range d, B (n-d+j+1) ((n-d+j+d)%n+1) := by
          rw [← sum_range_append, he.symm]
    _ = _ := by
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [Nat.mod_eq_of_lt (by omega : j+d<n)]
        congr 1
        omega
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show n-d+j+d=n+j by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : j<n), hcomm (n-d+j+1)]
        congr 1
        omega

theorem common_split {n d : ℕ} (hd : d ≤ n) :
    (common n d : ZMod 2) = overlapPrefix (n-d+1) d + overlapPrefix (d+1) (n-d) := by
  unfold common
  simp only [Nat.cast_sum, prefix_start_one]
  exact cyclic_sum_split (fun x y => (overlap x y : ZMod 2)) (fun x y => by rw [overlap_comm]) hd

theorem prefix_even_even (m t : ℕ) : overlapPrefix (2*m) (2*t) = (m : ZMod 2) := by
  unfold overlapPrefix
  rw [sum_range_pairs]
  calc
    _ = ∑ _v ∈ Finset.range m, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [show 2*v+2*t=2*(v+t) by omega, show 2*v+1+2*t=2*(v+t)+1 by omega,
        overlap_double_double, overlap_double_succ_double_succ, Nat.cast_add, Nat.cast_one,
        ← add_assoc, add_self_zmod, zero_add]
    _ = _ := by simp

theorem prefix_even_odd (m t : ℕ) :
    overlapPrefix (2*m) (2*t+1) = overlapPrefix m t + overlapPrefix m (t+1) := by
  unfold overlapPrefix
  rw [sum_range_pairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [show 2*v+(2*t+1)=2*(v+t)+1 by omega,
    show 2*v+1+(2*t+1)=2*(v+(t+1)) by omega,
    overlap_double_succ, overlap_succ_double]

theorem prefix_zero_one (m : ℕ) :
    overlapPrefix m 0 + overlapPrefix m 1 = (m : ZMod 2) + (weight m : ZMod 2) := by
  induction m with
  | zero => simp [overlapPrefix]
  | succ m ih =>
    rw [prefix_succ, prefix_succ, add_zero, overlap_self, add_add_add_comm, ih,
      weight_succ_eq_overlap_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    linear_combination add_self_zmod (weight m : ZMod 2) - add_self_zmod 1

theorem common_zero_odd (q : ℕ) (hq : 0 < q) :
    (common (2*q-1) 0 : ZMod 2) = q := by
  rw [common_split (Nat.zero_le _), Nat.sub_zero,
    show 2*q-1+1=2*q by omega, show 0+1=1 by rfl, prefix_even_even q 0]
  simp [overlapPrefix]

theorem common_zero_even (q : ℕ) :
    (common (2*q) 0 : ZMod 2) = (q : ZMod 2) + (weight q : ZMod 2) := by
  rw [common_split (Nat.zero_le _), Nat.sub_zero, prefix_succ, add_zero, overlap_self,
    prefix_even_even q 0]
  simp [overlapPrefix]

theorem common_even_shift {q t : ℕ} (ht : t ≤ q) :
    (common (2*q) (2*t) : ZMod 2) =
      (q : ZMod 2) + (overlap q t : ZMod 2) + (overlap q (q-t) : ZMod 2) := by
  rw [common_split (by omega), show 2*q-2*t=2*(q-t) by omega, prefix_succ, prefix_succ,
    prefix_even_even, prefix_even_even, show 2*(q-t)+2*t=2*q by omega,
    show 2*t+2*(q-t)=2*q by omega, overlap_double_double, overlap_double_double,
    overlap_comm (q-t) q, overlap_comm t q,
    Nat.cast_sub ht]
  ring

theorem common_three_odd_half (h : ℕ) (hh : 1 ≤ h) :
    (common (2*(2*h+1)) 3 : ZMod 2) = (weight (2*h+1) : ZMod 2) := by
  have he : 2*(2*h+1)-3+1 = 2*(2*h) := by omega
  have ht : 3 = 2*1+1 := by decide
  rw [common_split (by omega), he, ht, prefix_even_odd]
  norm_num only [one_add_one_eq_two]
  rw [prefix_even_even h 1, prefix_even_odd h 0, prefix_zero_one]
  have hf : overlapPrefix 4 (2*(2*h+1)-3) = 1 := by
    have he₁ : (1:ℕ)+(2*(2*h+1)-3) = 2*(2*h) := by omega
    have he₂ : (2:ℕ)+(2*(2*h+1)-3) = 2*(2*h)+1 := by omega
    have he₃ : (3:ℕ)+(2*(2*h+1)-3) = 2*(2*h+1) := by omega
    have ha : overlap 1 (2*(2*h)) = 0 := by
      simpa only [Nat.mul_zero, Nat.zero_add, overlap_zero_left] using overlap_succ_double 0 (2*h)
    have hb : overlap 2 (2*(2*h)+1) = 0 := by
      calc
        _ = overlap 1 (2*h) := overlap_double_succ 1 (2*h)
        _ = 0 := by simpa only [Nat.mul_zero, Nat.zero_add, overlap_zero_left] using overlap_succ_double 0 h
    have hc : overlap 3 (2*(2*h+1)) = 1 := by
      calc
        _ = overlap 1 (2*h+1) := overlap_succ_double 1 (2*h+1)
        _ = 1 := by
          simpa only [Nat.mul_zero, Nat.zero_add, overlap_zero_left] using overlap_double_succ_double_succ 0 h
    unfold overlapPrefix
    rw [Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1]
    simp only [Finset.range_one, Finset.sum_singleton, overlap_zero_left, Nat.cast_zero]
    rw [he₁, he₂, he₃, ha, hb, hc]
    simp
  rw [hf, weight_double_succ, Nat.cast_add, Nat.cast_one]
  linear_combination add_self_zmod (h : ZMod 2)

theorem not_all_even_even_half_odd (h : ℕ) (hh : 1 ≤ h)
    (ha : ∀ d < 2*(2*h+1), (common (2*(2*h+1)) d : ZMod 2) = 0) : False := by
  have h₀ := ha 0 (by omega)
  have h₃ := ha 3 (by omega)
  rw [common_zero_even] at h₀
  rw [common_three_odd_half h hh] at h₃
  rw [h₃, add_zero, Nat.cast_add, Nat.cast_one, nat_cast_two_mul, zero_add] at h₀
  exact one_ne_zero h₀

theorem not_all_even_even_half_even {q : ℕ} (hq : 0 < q) (he : q%2=0)
    (ha : ∀ d < 2*q, (common (2*q) d : ZMod 2) = 0) : False := by
  obtain ⟨a,p,hp,hq'⟩ := odd_times_pow_two q hq
  have hp₀ : 0 < p := by omega
  have ha₀ : 0 < a := by
    by_contra! h
    have ha' : a = 0 := by omega
    simp [ha'] at hq'
    omega
  let D := 2^a
  let t := D/2
  have hD : 2 ≤ D := by
    cases a with
    | zero => omega
    | succ a =>
      change 2 ≤ 2^(a+1)
      rw [pow_succ]
      have : 0 < (2:ℕ)^a := by positivity
      omega
  have hDe : D%2=0 := by
    cases a with
    | zero => omega
    | succ a => simp [D, pow_succ]
  have hDt : D = 2*t := by
    have hm := Nat.mod_add_div D 2
    dsimp [t]
    omega
  have htd : t < D := by omega
  have hDq : D ≤ q := by
    rw [hq']
    exact Nat.le_mul_of_pos_left _ hp₀
  have htq : t < q := htd.trans_le hDq
  have hq₂ : q = p * D := hq'
  have hqt : q-t = (p-1)*D+t := by
    have hh : p*D=(p-1)*D+D := by
      nth_rewrite 1 [show p=(p-1)+1 by omega]
      rw [Nat.add_mul, one_mul]
    omega
  have hw : weight q = weight p := by
    rw [hq₂, ← Nat.add_zero (p*D)]
    simpa using weight_concat a p 0 (by positivity : 0 < (2:ℕ)^a)
  have hb₀ : overlap q t = 0 := by
    calc
      _ = overlap (p*2^a+0) (0*2^a+t) := by simp [hq₂, D]
      _ = _ := by rw [overlap_concat a p 0 0 t (by positivity) htd]; simp
  have hb₁ : weight q = overlap q (q-t) + 1 := by
    rw [hw, hqt]
    have hh :
        overlap q ((p-1)*D+t) = overlap p (p-1) := by
      rw [hq₂, ← Nat.add_zero (p*D)]
      simpa only [overlap_zero_left, add_zero] using
        overlap_concat a p (p-1) 0 t (by positivity) htd
    rw [hh, overlap_comm p]
    have h := weight_succ_eq_overlap_add_one (p-1)
    rwa [show p-1+1=p by omega] at h
  have h₀ := ha 0 (by omega)
  have h₁ := ha (2*t) (by omega)
  rw [common_zero_even, hb₁, Nat.cast_add, Nat.cast_one] at h₀
  rw [common_even_shift htq.le, hb₀, Nat.cast_zero, add_zero] at h₁
  exact one_ne_zero (by linear_combination h₀ - h₁)

theorem even_length_impossible {n : ℕ} (hn : 3 ≤ n) (he : n%2=0)
    (ha : ∀ d < n, (common n d : ZMod 2) = 0) : False := by
  let q := n/2
  have hq : 0 < q := by omega
  have hnq : n = 2*q := by omega
  rw [hnq] at ha
  by_cases h : q%2=0
  · exact not_all_even_even_half_even hq h ha
  · let u := q/2
    have hqu : q = 2*u+1 := by omega
    have hu : 1 ≤ u := by omega
    rw [hqu] at ha
    exact not_all_even_even_half_odd u hu ha

end OMA.MO288094

open scoped BigOperators

namespace OMA.MO288094

open OMA.S_mo_288094 (common)

theorem pow_four_factor (a : ℕ) : (2:ℕ)^(a+2) = 4*2^a := by
  rw [pow_add]
  ring

theorem weight_pow_two (a : ℕ) : weight (2^a) = 1 := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [pow_succ, mul_comm, weight_double, ih]

theorem prefix_pow_two_zero (a : ℕ) : overlapPrefix (2^(a+2)) 0 = 0 := by
  rw [pow_four_factor, show 4*2^a = 2*(2*2^a) by ring,
    prefix_even_even (2*2^a) 0, nat_cast_two_mul]

theorem pow_two_cast_zero (a : ℕ) : ((2^(a+2) : ℕ) : ZMod 2) = 0 := by
  rw [pow_four_factor, show 4*2^a=2*(2*2^a) by ring, nat_cast_two_mul]

theorem prefix_full_pow_blocks (a p : ℕ) : overlapPrefix (p*2^(a+2)) (2^(a+2)) = 0 := by
  let D : ℕ := 2^(a+2)
  change overlapPrefix (p*D) D = 0
  unfold overlapPrefix
  rw [sum_range_blocks]
  apply Finset.sum_eq_zero
  intro u _
  have hconst : (∑ _v ∈ Finset.range D, (overlap u (u+1) : ZMod 2)) = 0 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_eq_zero_of_left (pow_two_cast_zero a) _
  calc
    _ = (∑ v ∈ Finset.range D, ((overlap u (u+1) : ZMod 2) + (weight v : ZMod 2))) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hv' := Finset.mem_range.mp hv
      rw [show u*D+v+D=(u+1)*D+v by ring]
      rw [show overlap (u*D+v) ((u+1)*D+v) = overlap u (u+1) + weight v by
        simpa only [overlap_self] using overlap_concat (a+2) u (u+1) v v hv' hv']
      push_cast
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, hconst, zero_add]
      simpa only [overlapPrefix, add_zero, overlap_self] using prefix_pow_two_zero a

theorem prefix_prev_pow_wrap (a r : ℕ) (hr : 0 < r) (hre : r%2=0) :
    overlapPrefix (2^(a+2)+1) (r*2^(a+2)-1) = 1 := by
  let D : ℕ := 2^(a+2)
  change overlapPrefix (D+1) (r*D-1) = 1
  have hD : 0 < D := by unfold D; positivity
  have hrD : 0 < r*D := Nat.mul_pos hr hD
  have hend : overlap D (D+(r*D-1)) = 0 := by
    have e : D+(r*D-1)=r*D+(D-1) := by omega
    rw [e]
    have H := overlap_concat (a+2) 1 r 0 (D-1) hD (by omega : D-1 < D)
    have hlow : overlap 1 r = 0 := by
      have er : r = 2*(r/2) := by omega
      rw [er]
      simpa only [Nat.mul_zero, Nat.zero_add, overlap_zero_left] using overlap_succ_double 0 (r/2)
    simpa only [one_mul, add_zero, overlap_zero_left, hlow] using H
  have hprev : overlapPrefix D (r*D-1) = overlapPrefix (D-1) 1 := by
    nth_rewrite 1 [show D=(D-1)+1 by omega]
    rw [prefix_start_one]
    unfold overlapPrefix
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := Finset.mem_range.mp hv
    rw [show v+1+(r*D-1)=r*D+v by omega]
    have H := overlap_concat (a+2) 0 r (v+1) v (by omega : v+1 < D) (by omega : v < D)
    simpa only [zero_mul, zero_add, overlap_zero_left, overlap_comm (v+1) v] using
      congrArg (fun x : ℕ => (x : ZMod 2)) H
  have hlast : overlap (D-1) D = 0 := by
    have H := overlap_concat (a+2) 0 1 (D-1) 0 (by omega : D-1 < D) hD
    simpa only [zero_mul, one_mul, zero_add, add_zero, overlap_zero_left, overlap_zero_right] using H
  have hsame : overlapPrefix D 1 = overlapPrefix (D-1) 1 := by
    nth_rewrite 1 [show D=(D-1)+1 by omega]
    rw [prefix_succ]
    rw [show D-1+1=D by omega, hlast, Nat.cast_zero, add_zero]
  rw [prefix_succ, hend, Nat.cast_zero, add_zero, hprev, ← hsame]
  have h := prefix_zero_one D
  rw [show overlapPrefix D 0=0 from prefix_pow_two_zero a, zero_add,
    show ((D:ℕ):ZMod 2)=0 from pow_two_cast_zero a, zero_add,
    show weight D=1 from weight_pow_two (a+2), Nat.cast_one] at h
  exact h

theorem odd_length_forces_mersenne {n : ℕ} (hn : 3 ≤ n) (ho : n%2=1)
    (ha : ∀ d < n, (common n d : ZMod 2) = 0) : ∃ s : ℕ, n = 2^s-1 := by
  let u := (n+1)/2
  have hu : 0 < u := by omega
  have hun : n = 2*u-1 := by omega
  have h0 := ha 0 (by omega)
  rw [hun, common_zero_odd u hu] at h0
  obtain ⟨w, hw⟩ := (nat_even_iff_cast_zero u).2 h0
  have h4 : (n+1)%4=0 := by omega
  obtain ⟨a,q,hq,hqa⟩ := odd_times_pow_two (n+1) (by omega)
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at hqa <;> omega
  by_cases hq1 : q=1
  · exact ⟨a, by rw [hq1, one_mul] at hqa; omega⟩
  let p := a-2
  have hap : a = p+2 := by omega
  let D : ℕ := 2^(p+2)
  have hqd : n+1 = q*D := by rw [hqa, hap]
  have hD : 0 < D := by unfold D; positivity
  let r := q-1
  have hr : 0 < r := by omega
  have hre : r%2=0 := by omega
  have hmul : q*D = r*D+D := by
    nth_rewrite 1 [show q=r+1 by omega]
    rw [Nat.add_mul, one_mul]
  have hrD : 2 ≤ r*D := by
    have hD4 : 4 ≤ D := by
      unfold D
      rw [pow_four_factor]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by omega : 2 ≤ D).trans (Nat.le_mul_of_pos_left _ hr)
  have hd : D < n := by omega
  have h := ha D hd
  rw [common_split hd.le, show n-D+1 = r*D by omega,
    show n-D = r*D-1 by omega,
    show overlapPrefix (r*D) D=0 from prefix_full_pow_blocks p r,
    show overlapPrefix (D+1) (r*D-1)=1 from prefix_prev_pow_wrap p r hr hre,
    zero_add] at h
  exact (one_ne_zero h).elim

theorem all_even_forces_mersenne {n : ℕ} (hn : 3 ≤ n)
    (ha : ∀ d < n, (common n d : ZMod 2) = 0) : ∃ s : ℕ, n = 2^s-1 := by
  have h := Nat.mod_lt n (by decide : 0 < 2)
  by_cases he : n%2=0
  · exact (even_length_impossible hn he ha).elim
  · exact odd_length_forces_mersenne hn (by omega) ha

end OMA.MO288094

open scoped BigOperators

namespace OMA.MO288094

open OMA.S_mo_288094 (common)

def bitVal (x r : ℕ) : ℕ := (x.testBit r).toNat

theorem bitVal_zero (x : ℕ) : bitVal x 0 = x%2 := by
  unfold bitVal
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
  have h := Nat.mod_lt x (by decide : 0 < 2)
  by_cases hx : x%2=1
  · simp [hx]
  · have h₀ : x%2=0 := by omega
    simp [h₀]

theorem bitVal_succ (x r : ℕ) : bitVal x (r+1) = bitVal (x/2) r := by
  unfold bitVal
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, pow_succ]
  rw [mul_comm 2]

theorem bitVal_land (x y r : ℕ) : bitVal (x &&& y) r = bitVal x r * bitVal y r := by
  unfold bitVal
  rw [Nat.testBit_land]
  cases x.testBit r <;> cases y.testBit r <;> rfl

theorem weight_bits {x s : ℕ} (hx : x < 2^s) :
    weight x = ∑ r ∈ Finset.range s, bitVal x r := by
  induction s generalizing x with
  | zero =>
    have h : x=0 := by simpa using hx
    simp [h]
  | succ s ih =>
    rw [weight_div x, Finset.sum_range_succ', bitVal_zero]
    simp_rw [bitVal_succ]
    have hdiv : x/2 < 2^s := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hx)
    rw [ih hdiv]

def column (n r d : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range n, (bitVal (j+1) r : ZMod 2) * (bitVal ((j+d)%n+1) r : ZMod 2)

theorem common_eq_columns {n d s : ℕ} (hn : n < 2^s) :
    (common n d : ZMod 2) = ∑ r ∈ Finset.range s, column n r d := by
  unfold common column
  simp only [Nat.cast_sum]
  change (∑ j ∈ Finset.range n, (weight ((j+1) &&& ((j+d)%n+1)) : ZMod 2)) = _
  calc
    _ = ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range s,
          (bitVal (j+1) r : ZMod 2) * (bitVal ((j+d)%n+1) r : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [weight_bits (Nat.and_le_left.trans_lt (by omega : j+1 < 2^s)), Nat.cast_sum]
      simp only [bitVal_land, Nat.cast_mul]
    _ = _ := Finset.sum_comm

def oddPrefix (m d : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range m, ((j%2 : ℕ) : ZMod 2) * ((((j+d)%2) : ℕ) : ZMod 2)

theorem oddPrefix_calc (m d : ℕ) :
    oddPrefix m d = if d%2=0 then ((m/2 : ℕ) : ZMod 2) else 0 := by
  have he (u : ℕ) :
      oddPrefix (2*u) d = if d%2=0 then (u : ZMod 2) else 0 := by
    unfold oddPrefix
    rw [sum_range_pairs]
    split_ifs with h
    · calc
        _ = ∑ _v ∈ Finset.range u, (1 : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [show (2*v)%2=0 by omega, show (2*v+1)%2=1 by omega,
            show (2*v+1+d)%2=1 by omega]
          simp
        _ = _ := by simp
    · apply Finset.sum_eq_zero
      intro v _
      rw [show (2*v)%2=0 by omega, show (2*v+1+d)%2=0 by omega]
      simp
  let q := m/2
  by_cases hm : m%2=0
  · have hm' : m=2*q := by omega
    have hq : m/2=q := rfl
    rw [hq]
    conv_lhs => rw [hm']
    exact he q
  · have hm' : m=2*q+1 := by omega
    have hq : m/2=q := rfl
    rw [hq]
    conv_lhs => rw [hm']
    unfold oddPrefix
    rw [Finset.sum_range_succ, show (2*q)%2=0 by omega, Nat.cast_zero, zero_mul, add_zero]
    exact he q

theorem column_zero_split {n d : ℕ} (hd : d ≤ n) :
    column n 0 d = oddPrefix (n-d+1) d + oddPrefix (d+1) (n-d) := by
  unfold column oddPrefix
  simp only [bitVal_zero]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_mod, Nat.cast_zero, zero_mul, add_zero]
  exact cyclic_sum_split (fun x y => (((x%2 : ℕ) : ZMod 2) * ((y%2 : ℕ) : ZMod 2)))
    (fun x y => mul_comm _ _) hd

theorem column_zero_bits {n d c : ℕ} (hd : d < n) (hc : n+1=4*c) :
    column n 0 d = (bitVal d 0 : ZMod 2) + (bitVal d 1 : ZMod 2) := by
  rw [column_zero_split hd.le, oddPrefix_calc, oddPrefix_calc,
    bitVal_zero, bitVal_succ d 0, bitVal_zero, ZMod.natCast_mod (d/2) 2]
  have h₂ := Nat.mod_lt d (by decide : 0 < 2)
  by_cases h : d%2=0
  · have h' : ¬ (n-d)%2=0 := by omega
    have hcast : ((n-d+1)/2 : ℕ) = 2*c-d/2 := by omega
    rw [if_pos h, if_neg h', add_zero, hcast,
      Nat.cast_sub (by omega : d/2 ≤ 2*c), nat_cast_two_mul, h, Nat.cast_zero]
    linear_combination -add_self_zmod ((d/2 : ℕ) : ZMod 2)
  · have h' : (n-d)%2=0 := by omega
    have he : d%2=1 := by omega
    rw [if_neg h, if_pos h', zero_add, he, Nat.cast_one,
      show (d+1)/2=d/2+1 by omega, Nat.cast_succ, add_comm]

def mersenne (a : ℕ) : ℕ := 2*2^a-1

theorem mersenne_pos (a : ℕ) : 0 < mersenne a := by
  have h : 0 < (2:ℕ)^a := by positivity
  unfold mersenne
  omega

theorem mersenne_odd (a : ℕ) : mersenne a % 2 = 1 := by
  have h : 0 < (2:ℕ)^a := by positivity
  unfold mersenne
  omega

def rotateBits (a x : ℕ) : ℕ := Nat.bit (x.testBit a) (x % 2^a)

theorem rotate_bit_succ {a x r : ℕ} (hr : r < a) :
    bitVal (rotateBits a x) (r+1) = bitVal x r := by
  unfold rotateBits bitVal
  rw [Nat.testBit_bit_succ, Nat.testBit_mod_two_pow]
  simp [hr]

theorem rotate_bit_zero (a x : ℕ) : bitVal (rotateBits a x) 0 = bitVal x a := by
  rw [bitVal_zero]
  unfold rotateBits bitVal
  cases x.testBit a <;> simp [Nat.bit]

theorem rotate_bits_arithmetic {a x : ℕ} (hx : x ≤ mersenne a) :
    rotateBits a x = if x < 2^a then 2*x else 2*x-mersenne a := by
  have hpa : 0 < (2:ℕ)^a := by positivity
  have hxe : x < 2*2^a := by unfold mersenne at hx; omega
  unfold rotateBits
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp [Nat.bit]
  · have hdiv : x/2^a=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : x%2^a=x-2^a := by
      have hh := Nat.mod_add_div x (2^a)
      rw [hdiv, mul_one] at hh
      omega
    rw [hdiv, hmod]
    simp [Nat.bit]
    unfold mersenne
    omega

theorem affine_label {a j : ℕ} (hj : j < mersenne a) :
    (2*j+1) % mersenne a + 1 = rotateBits a (j+1) := by
  have hpa : 0 < (2:ℕ)^a := by positivity
  rw [rotate_bits_arithmetic (by omega : j+1 ≤ mersenne a)]
  by_cases h : j+1 < 2^a
  · rw [if_pos h, Nat.mod_eq_of_lt (by unfold mersenne; omega)]
    omega
  · have hl : mersenne a ≤ 2*j+1 := by unfold mersenne; omega
    have hr : 2*j+1-mersenne a < mersenne a := by unfold mersenne at *; omega
    rw [if_neg h, Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt hr]
    omega

theorem double_shift_bits {a d : ℕ} (hd : d < mersenne a) :
    2*d % mersenne a = rotateBits a d := by
  have hpa : 0 < (2:ℕ)^a := by positivity
  rw [rotate_bits_arithmetic hd.le]
  by_cases h : d < 2^a
  · rw [if_pos h, Nat.mod_eq_of_lt (by unfold mersenne; omega)]
  · have hl : mersenne a ≤ 2*d := by unfold mersenne; omega
    have hr : 2*d-mersenne a < mersenne a := by omega
    rw [if_neg h, Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt hr]

private def affine (a c : ℕ) (x : Fin (mersenne a)) : Fin (mersenne a) :=
  ⟨(2*x.val+c)%mersenne a, Nat.mod_lt _ (mersenne_pos a)⟩

private theorem affine_bijective (a c : ℕ) : Function.Bijective (affine a c) := by
  have hodd : Odd (mersenne a) := ⟨mersenne a / 2, by have := mersenne_odd a; omega⟩
  have hcop : (mersenne a).Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hinj : Function.Injective (affine a c) := by
    intro x y h
    have he : 2*x.val+c ≡ 2*y.val+c [MOD mersenne a] := congrArg Fin.val h
    have hh := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' c he)
    exact Fin.ext (hh.eq_of_lt_of_lt x.isLt y.isLt)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem affine_shift (n j d : ℕ) :
    (2*((j+d)%n)+1)%n = ((2*j+1)%n+(2*d)%n)%n := by
  have h₁ := ((Nat.mod_modEq (j+d) n).mul_left 2).add_right 1
  have h₂ := (Nat.mod_modEq (2*j+1) n).add (Nat.mod_modEq (2*d) n)
  rw [show 2*(j+d)+1=(2*j+1)+(2*d) by ring] at h₁
  exact h₁.trans h₂.symm

theorem column_double {a r d : ℕ} (hr : r < a) :
    column (mersenne a) (r+1) ((2*d)%mersenne a) = column (mersenne a) r d := by
  unfold column
  simp only [← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_bijective (affine a 1) (affine_bijective a 1) _ _ ?_
  intro j
  change _ = (bitVal ((2*j.val+1)%mersenne a+1) (r+1) : ZMod 2) *
    (bitVal ((((2*j.val+1)%mersenne a+(2*d)%mersenne a)%mersenne a)+1) (r+1) : ZMod 2)
  rw [← affine_shift, affine_label j.isLt,
    affine_label (Nat.mod_lt _ (mersenne_pos a)),
    rotate_bit_succ hr, rotate_bit_succ hr]

theorem column_bits {a : ℕ} (ha : 1 ≤ a) {r d : ℕ} (hr : r ≤ a) (hd : d < mersenne a) :
    column (mersenne a) r d =
      (bitVal d r : ZMod 2) + (bitVal d (if r=a then 0 else r+1) : ZMod 2) := by
  induction r generalizing d with
  | zero =>
    have h₄ : mersenne a + 1 = 4*2^(a-1) := by
      have e : a = (a-1)+1 := by omega
      unfold mersenne
      conv_lhs => rw [e, pow_succ]
      have h : 0 < (2:ℕ)^(a-1) := by positivity
      omega
    simpa only [Nat.ne_of_lt ha, if_false, Nat.zero_add] using column_zero_bits hd h₄
  | succ r ih =>
    have hr' : r < a := by omega
    obtain ⟨x,hx⟩ := (affine_bijective a 0).2 ⟨d,hd⟩
    have hdx : (2*x.val)%mersenne a=d := by simpa [affine] using congrArg Fin.val hx
    have hrot : rotateBits a x.val = d := (double_shift_bits x.isLt).symm.trans hdx
    calc
      _ = column (mersenne a) r x.val := by rw [← hdx, column_double hr']
      _ = (bitVal x.val r : ZMod 2) + (bitVal x.val (r+1) : ZMod 2) := by
        simpa only [hr'.ne, if_false] using ih hr'.le x.isLt
      _ = _ := by
        rw [← hrot, rotate_bit_succ hr']
        by_cases h : r+1=a
        · rw [if_pos h, rotate_bit_zero, h]
        · rw [if_neg h, rotate_bit_succ (by omega : r+1 < a)]

private theorem sum_cyclic_succ (a : ℕ) (f : ℕ → ZMod 2) :
    (∑ r ∈ Finset.range (a+1), f (if r=a then 0 else r+1)) =
      ∑ r ∈ Finset.range (a+1), f r := by
  calc
    _ = (∑ r ∈ Finset.range a, f (r+1)) + f 0 := by
      rw [Finset.sum_range_succ, if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_range.mp hj).ne]
    _ = _ := by rw [Finset.sum_range_succ', add_comm]

theorem mersenne_common_zero {a d : ℕ} (ha : 1 ≤ a) (hd : d < mersenne a) :
    (common (mersenne a) d : ZMod 2)=0 := by
  have hsize : mersenne a < 2^(a+1) := by
    unfold mersenne
    rw [pow_succ, mul_comm]
    have : 0 < (2:ℕ)^a := by positivity
    omega
  rw [common_eq_columns hsize]
  calc
    _ = ∑ r ∈ Finset.range (a+1),
        ((bitVal d r : ZMod 2) + (bitVal d (if r=a then 0 else r+1) : ZMod 2)) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact column_bits ha (by have := Finset.mem_range.mp hr; omega) hd
    _ = _ := by rw [Finset.sum_add_distrib, sum_cyclic_succ a (fun x => (bitVal d x : ZMod 2)), add_self_zmod]

end OMA.MO288094

/-- The overlap parity criterion in both directions. -/
theorem OMA.solution : type_of% @OMA.S_mo_288094.main := by
  intro n hn
  constructor
  · intro h
    apply OMA.MO288094.all_even_forces_mersenne hn
    intro d hd
    exact (OMA.MO288094.nat_even_iff_cast_zero _).mp (h d hd)
  · rintro ⟨s,hs⟩ d hd
    have h₂ : 2 ≤ s := by
      by_contra! h
      interval_cases s <;> norm_num at hs <;> omega
    let a := s-1
    have ha : 1 ≤ a := by omega
    have hs' : s=a+1 := by omega
    have hn' : n=OMA.MO288094.mersenne a := by
      rw [hs, hs', pow_succ, OMA.MO288094.mersenne, mul_comm]
    apply (OMA.MO288094.nat_even_iff_cast_zero _).mpr
    rw [hn'] at hd ⊢
    exact OMA.MO288094.mersenne_common_zero ha hd
