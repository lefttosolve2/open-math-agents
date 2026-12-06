import OMAReductions.R_oeis_a136863_R1

/-!
# The three decimal carry cases for A136863

Any candidate in the gap branch has a tail of at least `t+1` digits. The
first two occupied gaps determine which terminal digits its tail can have.
Each hypothesis concerns one of the three different carry alignments.
-/

-- Agent: codex. Model: gpt-6.2-sol.
-- Credit: @samuelmichelich.

namespace OMA.R_oeis_a136863_R1_H2_R1

open OMA.S_oeis_a136863

theorem divide_window {t d v : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) :
    (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) / 10^d = 2*v + 49*10^(t-d) + 10^t*(14*v + 10^d*v^2) := by
  have hpot : 10^d * 10^(t-d) = (10:ℕ)^t := by
    rw [← pow_add, Nat.add_sub_of_le hdt]
  have hb : 14 < (10:ℕ)^d := lt_of_lt_of_le (by decide : 14 < 100)
    (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hd)
  have he : (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) = 14 + 10^d *
      (2*v + 49*10^(t-d) + 10^t*(14*v + 10^d*v^2)) := by
    calc
      (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) = 14 + 10^d*(2*v) + 49*(10^d*10^(t-d)) +
          10^d*10^t*(14*v + 10^d*v^2) := by rw [hpot]; ring
      _ = _ := by ring
  rw [he, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem lower_window {t d v : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) :
    ((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) / 10^d) % 10^t = (2*v + 49*10^(t-d)) % 10^t := by
  rw [divide_window hd hdt]
  simp

theorem dig_from_window {a b t i : ℕ} (h : a % 10^t = b % 10^t) (hi : i < t) :
    (a / 10^i % 10) = (b / 10^i % 10) := by
  have hdiv : (10:ℕ)^(i+1) ∣ 10^t := pow_dvd_pow _ hi
  have hmod : a % 10^(i+1) = b % 10^(i+1) := by
    rw [← Nat.mod_mod_of_dvd a hdiv, ← Nat.mod_mod_of_dvd b hdiv, h]
  have hx (n : ℕ) : n % 10^(i+1) / 10^i = (n / 10^i % 10) := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [← hx a, ← hx b, hmod]

theorem tens_when_equal {v : ℕ} (hu : v%10=1 ∨ v%10=4)
    (hv : (((v / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) (hs : ((((2*v+49) / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) : (v / 10^1 % 10) = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  norm_num at *
  omega

theorem tens_when_separated {v j : ℕ} (hj : 2 ≤ j) (hu : v%10=7)
    (hv : (((v / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) (hs : ((((2*v+49*10^j) / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) : (v / 10^1 % 10) = 0 := by
  have hdiv : (10:ℕ)^2 ∣ 10^j := pow_dvd_pow _ hj
  have hm : (2*v+49*10^j) % 10^2 = (2*v) % 10^2 := by
    obtain ⟨w,hw⟩ := hdiv
    rw [hw]
    have he : 2*v+49*(10^2*w) = 2*v+10^2*(49*w) := by ring
    rw [he]
    simp
  rw [dig_from_window hm (by decide : 1 < 2)] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  norm_num at *
  omega

theorem two_digits_when_adjacent {v : ℕ} (hu : v%10=7)
    (hv1 : (((v / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) (hv2 : (((v / 10^2 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ)))
    (hs1 : ((((2*v+490) / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) (hs2 : ((((2*v+490) / 10^2 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) :
    ((v / 10^1 % 10) = 0 ∧ (v / 10^2 % 10) = 1) ∨
      ((v / 10^1 % 10) = 7 ∧ ((v / 10^2 % 10) = 4 ∨ (v / 10^2 % 10) = 7)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  norm_num at *
  omega

theorem allowed_of_digits {n : ℕ} (h : UsesDigits n) (i : ℕ) :
    (((n / 10^i % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
  induction i generalizing n with
  | zero =>
    by_cases hz : n = 0
    · simp [hz]
    · apply h
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      simp []
  | succ i ih =>
    by_cases hz : n = 0
    · simp [hz]
    have hdiv : UsesDigits (n / 10) := by
      intro a ha
      apply h
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      exact List.mem_cons_of_mem _ ha
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih hdiv

theorem window_allowed {t d v i : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) (hi : i < t)
    (hs : UsesDigits ((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2))) :
    ((((2*v + 49*10^(t-d)) / 10^i % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
  rw [← dig_from_window (lower_window (v := v) hd hdt) hi]
  simpa only [Nat.div_div_eq_div_mul, pow_add] using allowed_of_digits hs (d+i)

theorem exclude_wrong_tail_digits {t d v : ℕ} (hd : 2 ≤ d)
    (hv : UsesDigits v)
    (hs : UsesDigits ((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2)))
    (halign : (d = t ∧ (v%10 = 1 ∨ v%10 = 4)) ∨ (d < t ∧ v%10 = 7)) :
    (d=t ∧ (v / 10^1 % 10)=1) ∨
      (d+1=t ∧ (((v / 10^1 % 10)=0 ∧ (v / 10^2 % 10)=1) ∨
                 ((v / 10^1 % 10)=7 ∧ ((v / 10^2 % 10)=4 ∨ (v / 10^2 % 10)=7)))) ∨
      (d+2≤t ∧ (v / 10^1 % 10)=0) := by
  have hdt : d ≤ t := by rcases halign with h | h <;> omega
  have h1 := window_allowed hd hdt (by omega : 1 < t) hs
  rcases halign with ⟨rfl, he⟩ | ⟨hlt, hu⟩
  · simp only [Nat.sub_self, pow_zero, mul_one] at h1
    exact Or.inl ⟨rfl, tens_when_equal he (allowed_of_digits hv 1) h1⟩
  · right
    by_cases he : d+1 = t
    · have h2 := window_allowed hd hdt (by omega : 2 < t) hs
      have ht : t-d = 1 := by omega
      rw [ht] at h1 h2
      exact Or.inl ⟨he, two_digits_when_adjacent hu (allowed_of_digits hv 1)
        (allowed_of_digits hv 2) h1 h2⟩
    · exact Or.inr ⟨by omega, tens_when_separated (by omega) hu (allowed_of_digits hv 1) h1⟩

theorem shifted_prefix_impossible {v c : ℕ} (hu : v%10=1 ∨ v%10=4)
    (hv1 : (v / 10^1 % 10)=1) (hc : c≤2) (h0 : ((((14*v+c) / 10^0 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ)))
    (h1 : ((((14*v+c) / 10^1 % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ))) : False := by
  have hvmod : v%100=11 ∨ v%100=14 := by
    change v/10%10=1 at hv1
    omega
  have hm : (14*v+c)%100 = (14*(v%100)+c)%100 := by omega
  have hbits : (((14*v+c)%100%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) ∧ (((14*v+c)%100/10%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
    constructor
    · rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
      simpa only [pow_zero, Nat.div_one] using h0
    · rw [show (100:ℕ) = 10*10 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]
      simpa only [pow_one] using h1
  rw [hm] at hbits
  rcases hvmod with he | he <;> rw [he] at hbits <;> interval_cases c <;>
    norm_num [Finset.mem_insert, Finset.mem_singleton] at hbits

theorem equal_alignment_requires_long_tail {t v : ℕ} (ht : 2 ≤ t)
    (hv : UsesDigits v)
    (hs : UsesDigits ((2 * (7 + 10^t*v) + 10^t*(7 + 10^t*v)^2)))
    (hu : v%10 = 1 ∨ v%10 = 4) : 10^t ≤ v := by
  by_contra! hvb
  let B := (10:ℕ)^t
  have hB : 100 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) ht
  have hBpos : 0 < B := by omega
  have h14 : 14 < B := by omega
  have htens := window_allowed ht (le_refl t) (by omega : 1<t) hs
  simp only [Nat.sub_self, pow_zero, mul_one] at htens
  have hv1 := tens_when_equal hu (allowed_of_digits hv 1) htens
  let c := (49+2*v)/B
  have hc : c ≤ 2 := by
    change v < B at hvb
    apply Nat.lt_succ_iff.mp
    change (49+2*v)/B < 3
    rw [Nat.div_lt_iff_lt_mul hBpos]
    omega
  have he : (2 * (7 + 10^t*v) + 10^t*(7 + 10^t*v)^2) = 14 + B*(49+2*v+B*(14*v+B*v^2)) := by
    unfold B
    ring
  have hquot : (2 * (7 + 10^t*v) + 10^t*(7 + 10^t*v)^2) / B / B = 14*v+c+B*v^2 := by
    rw [he, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt h14, Nat.zero_add,
      Nat.add_mul_div_left _ _ hBpos]
    unfold c
    ac_rfl
  have hmod : ((2 * (7 + 10^t*v) + 10^t*(7 + 10^t*v)^2) / B / B) % 10^t = (14*v+c) % 10^t := by
    rw [hquot]
    unfold B
    simp
  have hbits (i : ℕ) (hi : i<t) : ((((14*v+c) / 10^i % 10)) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
    rw [← dig_from_window hmod hi]
    simpa only [B, Nat.div_div_eq_div_mul, pow_add] using allowed_of_digits hs (t+t+i)
  have h0 := hbits 0 (by omega)
  have h1 := hbits 1 (by omega)
  exact shifted_prefix_impossible hu hv1 hc h0 h1

theorem digits_bound {v k : ℕ} (hv : UsesDigits v)
    (hk : v < 10^k) : 9*v+7 ≤ 7*10^k := by
  induction k generalizing v with
  | zero => simp only [pow_zero] at hk; omega
  | succ k ih =>
    by_cases hz : v = 0
    · have hp : 1 ≤ (10:ℕ)^(k+1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hdiv : UsesDigits (v/10) := by
      intro a ha
      apply hv
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      exact List.mem_cons_of_mem _ ha
    have hk' : v/10 < 10^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at hk
    have hmod := allowed_of_digits hv 0
    simp only [pow_zero, Nat.div_one, Finset.mem_insert, Finset.mem_singleton] at hmod
    rw [pow_succ]
    have hb := ih hdiv hk'
    omega

theorem leading_seven_obstruction {t d v : ℕ} (hd : 2≤d) (hdt : d≤t)
    (hv : UsesDigits v) (hvlt : v < 10^t)
    (h7 : 7*10^(t-1) ≤ v)
    (hs : UsesDigits ((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2))) : False := by
  let B := (10:ℕ)^t
  let Q := (10:ℕ)^d
  let M := (10:ℕ)^(t-1)
  let j := t+d+(t-1)
  let A := (10:ℕ)^j
  let C := (10:ℕ)^(j+j-t)
  let x := 1+7*B+B*Q*v
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < (10:ℕ)) (by omega : t ≠ 0)
  have hQ : 100 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hd
  have hA : A = B*Q*M := by simp only [A, j, pow_add, B, Q, M]
  have h10 : M*10 = B := by unfold M B; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hC : B*C = A^2 := by
    unfold B C A
    rw [← pow_add, pow_two, ← pow_add, Nat.add_sub_of_le (show t ≤ j+j by dsimp [j]; omega)]
  have hCpos : 0 < C := Nat.pow_pos (by decide)
  have hxl : 7*A ≤ x := by
    rw [hA]
    have hmul := Nat.mul_le_mul_left (B*Q) h7
    change 7*M ≤ v at h7
    dsimp [x]
    nlinarith [show (B*Q)*(7*M)=7*(B*Q*M) by ring]
  have hxu : 9*x ≤ 70*A := by
    rw [hA]
    have hbound := digits_bound hv hvlt
    change 9*v+7 ≤ 7*B at hbound
    have hmul := Nat.mul_le_mul_left (B*Q) hbound
    have hqmul := Nat.mul_le_mul_left B hQ
    have hEq : 70*(B*Q*M)=7*B*Q*B := by
      calc
        70*(B*Q*M) = 7*B*Q*(M*10) := by ring
        _ = _ := by rw [h10]
    rw [hEq]
    dsimp [x]
    nlinarith
  have hxl2 : 49*A^2 ≤ x^2 := by
    nlinarith [Nat.mul_self_le_mul_self hxl]
  have hxu2 : x^2 < 61*A^2 := by
    have hp : 0 < A := Nat.pow_pos (by decide)
    nlinarith [Nat.mul_self_le_mul_self hxu, Nat.mul_pos hp hp]
  have hsq : x^2 = 1+B*(2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) := by unfold x B Q; ring
  let y := (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2)
  change x^2 = 1+B*y at hsq
  have hylo : 49*C ≤ y := by
    by_contra! hybad
    have hm := Nat.mul_le_mul_left B (show y+1 ≤ 49*C by omega)
    rw [← hC, hsq] at hxl2
    nlinarith
  have hyhi : y < 61*C := by
    by_contra! hybad
    have hm := Nat.mul_le_mul_left B hybad
    rw [← hC, hsq] at hxu2
    nlinarith
  have hquo : 49 ≤ y/C ∧ y/C < 61 :=
    ⟨(Nat.le_div_iff_mul_le hCpos).2 (by simpa [Nat.mul_comm] using hylo),
      (Nat.div_lt_iff_lt_mul hCpos).2 (by simpa [Nat.mul_comm] using hyhi)⟩
  have h0 := allowed_of_digits hs (j+j-t)
  have h1 := allowed_of_digits hs (j+j-t+1)
  change ((y/C%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) at h0
  change ((y/(10^(j+j-t+1))%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) at h1
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  change ((y/C/10%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) at h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  omega

theorem short_tail_excluded {t d v : ℕ} (hd : 2 ≤ d)
    (hv : UsesDigits v)
    (hs : UsesDigits ((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2)))
    (halign : (d = t ∧ (v%10 = 1 ∨ v%10 = 4)) ∨ (d < t ∧ v%10 = 7)) :
    10^t ≤ v := by
  rcases halign with ⟨rfl, hv0⟩ | ⟨hlt, hu⟩
  · exact equal_alignment_requires_long_tail hd hv hs hv0
  · by_contra! hvb
    let B := (10:ℕ)^t
    let Q := (10:ℕ)^d
    let T := (10:ℕ)^(t-d)
    let c := (2*v+49*T)/B
    have hBpos : 0 < B := Nat.pow_pos (by decide)
    have hQ : 100 ≤ Q := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hd
    have hQT : Q*T=B := by unfold Q T B; rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have h49 : 2*(49*T) ≤ B := by
      rw [← hQT]
      calc
        2*(49*T) = 98*T := by ring
        _ ≤ Q*T := Nat.mul_le_mul_right T (by omega)
    have hquot : (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) / Q / B = 14*v+c+Q*v^2 := by
      change (2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) / 10^d / 10^t = _
      rw [divide_window hd hlt.le, Nat.add_mul_div_left _ _ hBpos]
      unfold Q c B T
      ac_rfl
    have hpost : ((((2 * (7 + 10^d*v) + 10^t*(7 + 10^d*v)^2) / Q / B) % 10) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
      simpa only [Q, B, Nat.div_div_eq_div_mul, pow_add] using allowed_of_digits hs (d+t)
    have h0 : (((14*v+c)%10) ∈ ({0, 1, 4, 7} : Finset ℕ)) := by
      rw [hquot] at hpost
      have hpow : Q = 10*10^(d-1) := by
        unfold Q
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      simpa only [hpow, mul_assoc, Nat.add_mul_mod_self_left] using hpost
    have carry_ge_two (w : ℕ) (h : (((14*v+w)%10) ∈ ({0, 1, 4, 7} : Finset ℕ))) : 2 ≤ w := by
      have hm : (14*v+w)%10 = (14*(v%10)+w)%10 := by omega
      rw [hm, hu] at h
      by_contra! hbad
      interval_cases w <;> norm_num [Finset.mem_insert, Finset.mem_singleton] at h
    have hc : 2 ≤ c := carry_ge_two c h0
    have h2 : 2*B ≤ 2*v+49*T := (Nat.le_div_iff_mul_le hBpos).1 hc
    have h7 : 7*10^(t-1) ≤ v := by
      have hb : (10:ℕ)^(t-1)*10=B := by unfold B; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    exact leading_seven_obstruction hd hlt.le hv hvb h7 hs

/-- Equal gaps. The next digit is forced to be 1. -/
def H1 : Prop :=
  ∀ t v : ℕ, 2 ≤ t → UsesDigits v → 10^t ≤ v → (v%100 = 11 ∨ v%100 = 14) →
    let u := 7+10^t*v
    ¬ UsesDigits (2*u+10^t*u^2)

/-- The first gap is just one digit longer than the second. -/
def H2 : Prop :=
  ∀ d v : ℕ, 2 ≤ d → UsesDigits v → 10^(d+1) ≤ v →
    (v%1000 = 107 ∨ v%1000 = 477 ∨ v%1000 = 777) →
    let u := 7+10^d*v
    ¬ UsesDigits (2*u+10^(d+1)*u^2)

/-- The first gap exceeds the second by at least two digits. -/
def H3 : Prop :=
  ∀ t d v : ℕ, 2 ≤ d → d+2 ≤ t → UsesDigits v → 10^t ≤ v → v%100 = 7 →
    let u := 7+10^d*v
    ¬ UsesDigits (2*u+10^t*u^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a136863_R1.H2 := by
  intro h1 h2 h3 t d v ht hd _ _ hv halign
  dsimp
  intro _ hs
  have hvlen := short_tail_excluded hd hv hs halign
  rcases exclude_wrong_tail_digits hd hv hs halign with ⟨rfl, hv1⟩ | ⟨he, hv1⟩ | ⟨he, hv1⟩
  · have hu : v%10=1 ∨ v%10=4 := by rcases halign with h | h <;> omega
    have hm : v%100=11 ∨ v%100=14 := by change v/10%10=1 at hv1; omega
    exact h1 d v ht hv hvlen hm hs
  · have hu : v%10=7 := by rcases halign with h | h <;> omega
    norm_num at hv1
    have hm : v%1000=107 ∨ v%1000=477 ∨ v%1000=777 := by omega
    subst t
    exact h2 d v hd hv hvlen hm hs
  · have hu : v%10=7 := by rcases halign with h | h <;> omega
    have hm : v%100=7 := by change v/10%10=0 at hv1; omega
    exact h3 t d v hd he hv hvlen hm hs

end OMA.R_oeis_a136863_R1_H2_R1
