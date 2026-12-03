import OMAStatements.S_oeis_a349325

-- Problem: oeis-a349325
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a349325.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A349325

def slopeNum (o : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | j+1 => (if o j then 3 else 1) * slopeNum o j

@[simp] theorem slopeNum_zero (o : ℕ → Bool) : slopeNum o 0 = 1 := rfl

theorem slopeNum_succ (o : ℕ → Bool) (j : ℕ) :
    slopeNum o (j+1) = (if o j then 3 else 1) * slopeNum o j := rfl

theorem slopeNum_odd (o : ℕ → Bool) (j : ℕ) : slopeNum o j % 2 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [slopeNum_succ]
    cases o j <;> simp <;> omega

theorem slopeNum_ne (o : ℕ → Bool) {j : ℕ} (hj : 0 < j) :
    slopeNum o j ≠ 2 ^ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := slopeNum_odd o (i+1)
  intro hEq
  change slopeNum o (i+1) = 2^(i+1) at hEq
  simp [hEq, pow_succ] at h

theorem slopeNum_congr {o p : ℕ → Bool} (j : ℕ) (h : ∀ i < j, o i = p i) :
    slopeNum o j = slopeNum p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [slopeNum_succ, slopeNum_succ, h j (by omega), ih (fun i hi => h i (by omega))]

abbrev straddles (a d a' d' : ℕ) : Prop :=
  (a < d ∧ d' < a') ∨ (a' < d' ∧ d < a)

def changeCount (o : ℕ → Bool) (L : ℕ) : ℕ :=
  ((Finset.range L).filter fun j => straddles (slopeNum o j) (2^j)
    (slopeNum o (j+1)) (2^(j+1))).card

theorem changeCount_congr {o p : ℕ → Bool} (L : ℕ) (h : ∀ i < L, o i = p i) :
    changeCount o L = changeCount p L := by
  unfold changeCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [slopeNum_congr j (fun i hi => h i (by omega)),
    slopeNum_congr (j+1) (fun i hi => h i (by omega))]

theorem changeCount_succ (o : ℕ → Bool) (L : ℕ) : changeCount o (L+1) =
    changeCount o L + (if straddles (slopeNum o L) (2^L)
      (slopeNum o (L+1)) (2^(L+1)) then 1 else 0) := by
  classical
  unfold changeCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

def Realized (a d c : ℕ) : Prop :=
  ∃ (L : ℕ) (o : ℕ → Bool), slopeNum o L = a ∧ 2^L = d ∧ changeCount o L = c

theorem realized_empty : Realized 1 1 0 :=
  ⟨0, fun _ => false, rfl, rfl, by simp [changeCount]⟩

theorem realized_append {a d c : ℕ} (h : Realized a d c) (b : Bool) :
    let a' := (if b then 3 else 1) * a
    Realized a' (2*d) (c + if straddles a d a' (2*d) then 1 else 0) := by
  obtain ⟨L, o, rfl, rfl, rfl⟩ := h
  let p (i : ℕ) := if i = L then b else o i
  have hp : ∀ i < L, p i = o i := by intro i hi; simp [p, Nat.ne_of_lt hi]
  have ha := slopeNum_congr L hp
  have hb : slopeNum p (L+1) = (if b then 3 else 1) * slopeNum o L := by
    rw [slopeNum_succ, ha, show p L = b by simp [p]]
  have hd : (2:ℕ)^(L+1) = 2*2^L := by rw [pow_succ, Nat.mul_comm]
  exact ⟨L+1, p, hb, hd, by rw [changeCount_succ, changeCount_congr L hp, hb, ha, hd]⟩

theorem realized_even {a d c : ℕ} (h : Realized a d c) :
    Realized a (2*d) (c + if straddles a d a (2*d) then 1 else 0) := by
  simpa using realized_append h false

theorem realized_odd {a d c : ℕ} (h : Realized a d c) :
    Realized (3*a) (2*d) (c + if straddles a d (3*a) (2*d) then 1 else 0) := by
  simpa using realized_append h true

def InBand (c : ℕ) : Prop :=
  ∃ a d, Realized a d c ∧ 0 < d ∧ d ≤ 2*a ∧ 4*a ≤ 3*d

theorem band_zero : InBand 0 := by
  refine ⟨1, 2, ?_, by decide, by decide, by decide⟩
  exact realized_even realized_empty

theorem band_one : InBand 1 := by
  refine ⟨3, 4, ?_, by decide, by decide, by decide⟩
  exact realized_even (realized_odd realized_empty)

theorem band_pair {c : ℕ} (h : InBand c) : InBand (c+2) := by
  obtain ⟨a,d,hr,hd,hl,hu⟩ := h
  have hne : 3*a ≠ 2*d := by
    obtain ⟨L,o,ha,_,_⟩ := hr
    have hh := slopeNum_odd o L
    omega
  have ha : a < d := by omega
  by_cases hh : 2*d < 3*a
  · have h₁ : straddles a d (3*a) (2*d) := Or.inl ⟨ha, hh⟩
    have h₂ : straddles (3*a) (2*d) (3*a) (2*(2*d)) := Or.inr ⟨by omega, hh⟩
    have h₃ := realized_even (realized_odd hr)
    rw [if_pos h₁, if_pos h₂] at h₃
    exact ⟨_,_,h₃, by omega, by omega, by omega⟩
  · have hb : 3*a < 2*d := by omega
    have h₁ : ¬ straddles a d (3*a) (2*d) := by dsimp [straddles]; omega
    have h₂ : straddles (3*a) (2*d) (3*(3*a)) (2*(2*d)) := Or.inl ⟨hb, by omega⟩
    have h₃ : straddles (3*(3*a)) (2*(2*d)) (3*(3*a)) (2*(2*(2*d))) :=
      Or.inr ⟨by omega, by omega⟩
    have h₄ := realized_even (realized_odd (realized_odd hr))
    rw [if_neg h₁, if_pos h₂, if_pos h₃] at h₄
    exact ⟨_,_,h₄, by omega, by omega, by omega⟩

theorem band_all (c : ℕ) : InBand c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => exact band_zero
    | succ n =>
      cases n with
      | zero => exact band_one
      | succ n => exact band_pair (ih n (by omega))

theorem word_exists (k : ℕ) (hk : 0 < k) :
    ∃ (L : ℕ) (o : ℕ → Bool), 0 < L ∧ slopeNum o L < 2^L ∧
    (∀ j, 0 < j → j ≤ L → slopeNum o j ≠ 2^j) ∧
    ((Finset.range L).filter fun j => (slopeNum o j < 2^j ∧ 2^(j+1) < slopeNum o (j+1))
      ∨ (slopeNum o (j+1) < 2^(j+1) ∧ 2^j < slopeNum o j)).card + 1 = k := by
  obtain ⟨a,d,⟨L,o,ha,hd,hc⟩,hpos,_,hu⟩ := band_all (k-1)
  have hlt : slopeNum o L < 2^L := by omega
  have hL : 0 < L := by
    cases L with
    | zero => simp at hlt
    | succ j => omega
  exact ⟨L,o,hL,hlt,fun j hj _ => slopeNum_ne o hj, show changeCount o L + 1 = k by omega⟩

open OMA.S_oeis_a349325

private theorem two_res (j : ℕ) : 2^j % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    have := Nat.mod_lt (2^j) (by decide : 0 < 3)
    omega

private theorem lift_unit (j : ℕ) :
    ∃ v : ℤ, (4 : ℤ)^(3^j) = 1 + (3 : ℤ)^(j+1)*v ∧ v % 3 = 1 := by
  induction j with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ j ih =>
    obtain ⟨v, hv, hv3⟩ := ih
    let m : ℤ := 3^j
    have h : (4 : ℤ)^(3^j) = 1 + 3*m*v := by
      dsimp [m]; rw [hv, pow_succ]; ring
    refine ⟨v + 3*(m*v^2 + m^2*v^3), ?_, by omega⟩
    rw [pow_succ (3 : ℕ), pow_mul, h]
    simp only [pow_succ (3 : ℤ)]
    dsimp [m]
    ring

private theorem choose_digit (q w : ℤ) (hw : w % 3 ≠ 0) :
    q % 3 = 0 ∨ (q+w) % 3 = 0 ∨ (q+2*w) % 3 = 0 := by
  have hq0 := Int.emod_nonneg q (by decide : (3:ℤ) ≠ 0)
  have hq1 := Int.emod_lt_of_pos q (by decide : (0:ℤ) < 3)
  have hw0 := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
  have hw1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hv : w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hq with h | h | h <;> rcases hv with v | v <;>
    simp [Int.add_emod, Int.mul_emod, h, v]

private theorem unit_hit (j b H : ℕ) (hb : b % 3 ≠ 0) :
    ∃ e : ℕ, H ≤ e ∧ ∃ q : ℤ, (2:ℤ)^e = b + (3:ℤ)^(j+1)*q := by
  induction j with
  | zero =>
    have h : (2:ℤ)^(2*H) % 3 = 1 := by
      change (2:ℤ)^(2*H) ≡ 1 [ZMOD 3]
      rw [pow_mul]
      simpa using Int.ModEq.pow H (by decide : (4:ℤ) ≡ 1 [ZMOD 3])
    have hb' : (b:ℤ) % 3 ≠ 0 := by exact_mod_cast hb
    by_cases h1 : (b:ℤ) % 3 = 1
    · refine ⟨2*H, by omega, ((2:ℤ)^(2*H) - b)/3, ?_⟩
      simp only [zero_add, pow_one]; omega
    · refine ⟨2*H+1, by omega, ((2:ℤ)^(2*H+1) - b)/3, ?_⟩
      rw [pow_succ]; simp only [zero_add, pow_one]; omega
  | succ j ih =>
    obtain ⟨e, he, q, hq⟩ := ih
    obtain ⟨v, hv, hv3⟩ := lift_unit j
    let x : ℤ := 2^e
    let m : ℤ := 3^(j+1)
    let d := 2*3^j
    have hp : (2:ℤ)^d = 1 + m*v := by simpa [d, pow_mul, m] using hv
    have hx : x = b + m*q := hq
    have hm : m % 3 = 0 := by simp [m, pow_succ]
    have hx3 : x % 3 ≠ 0 := by dsimp [x]; exact_mod_cast two_res e
    have hw : (x*v) % 3 ≠ 0 := by rw [Int.mul_emod, hv3, mul_one, Int.emod_emod]; exact hx3
    rcases choose_digit q (x*v) hw with h | h | h
    · refine ⟨e, he, q/3, ?_⟩
      have hh : q = 3*(q/3) := by omega
      change x = b + (m*3)*(q/3)
      linear_combination hx + m*hh
    · refine ⟨e+d, by omega, (q+x*v)/3, ?_⟩
      have hh : q+x*v = 3*((q+x*v)/3) := by omega
      rw [pow_add, hp]; change x*(1+m*v) = b + (m*3)*_
      linear_combination hx + m*hh
    · let z := q + 2*(x*v) + m*(x*v^2)
      have hz : z % 3 = 0 := by
        dsimp [z]; rw [Int.add_emod, h, Int.mul_emod m, hm]; simp
      have hh : z = 3*(z/3) := by omega
      refine ⟨e+(d+d), by omega, z/3, ?_⟩
      rw [pow_add, pow_add, hp]; change x*((1+m*v)*(1+m*v)) = b + (m*3)*_
      dsimp [z] at hh
      linear_combination hx + m*hh

def offset (o : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if o j then 3*offset o j+2^j else offset o j

private theorem coeff_form (o : ℕ → Bool) (j : ℕ) :
    ∃ s : ℕ, slopeNum o j = 3^s ∧ (s = 0 ∨ offset o j % 3 ≠ 0) := by
  induction j with
  | zero => exact ⟨0, rfl, Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨s, hs, hb⟩ := ih
    cases h : o j with
    | false => exact ⟨s, by simp [slopeNum, h, hs], by simpa [offset, h] using hb⟩
    | true =>
      refine ⟨s+1, by simp [slopeNum, h, hs, pow_succ, mul_comm], Or.inr ?_⟩
      simpa [offset, h, Nat.add_mod] using two_res j

private theorem start_exists (o : ℕ → Bool) (L T : ℕ) :
    ∃ n h : ℕ, T < n ∧ slopeNum o L * n + offset o L = 2^L * 2^h := by
  obtain ⟨s, ha, hb⟩ := coeff_form o L
  let H := L + 3^s*T + offset o L + 1
  have hh : ∃ e : ℕ, H ≤ e ∧ ∃ q : ℤ, (2:ℤ)^e = (offset o L : ℤ) + (3:ℤ)^s*q := by
    cases s with
    | zero => exact ⟨H, le_rfl, (2:ℤ)^H-offset o L, by simp⟩
    | succ s => exact unit_hit s _ H (hb.resolve_left (by omega))
  obtain ⟨e, he, q, hq⟩ := hh
  have hbig : 3^s*T + offset o L < 2^e := by
    have := Nat.lt_two_pow_self (n := e)
    dsimp [H] at he; omega
  have hbig' : (3:ℤ)^s*T + (offset o L : ℤ) < (2:ℤ)^e := by exact_mod_cast hbig
  have hT : (T:ℤ) < q := by
    by_contra! hz
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℤ) ≤ 3^s)
    linarith
  have hq' : (q.toNat:ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hn : 3^s*q.toNat + offset o L = 2^e := by
    exact_mod_cast (show (3:ℤ)^s*(q.toNat:ℤ)+(offset o L:ℤ) = (2:ℤ)^e by rw [hq']; linarith)
  refine ⟨q.toNat, e-L, by omega, ?_⟩
  rw [ha, hn, ← pow_add]
  congr 1
  dsimp [H] at he; omega

def numerator (o : ℕ → Bool) (n j : ℕ) := slopeNum o j * n + offset o j

private theorem num_step (o : ℕ → Bool) (n j : ℕ) :
    numerator o n (j+1) =
    if o j then 3*numerator o n j + 2^j else numerator o n j := by
  cases h : o j <;> simp [numerator, slopeNum, offset, h]
  ring

private theorem prefix_div (o : ℕ → Bool) (n L : ℕ)
    (hd : 2^L ∣ numerator o n L) : ∀ j ≤ L, 2^j ∣ numerator o n j := by
  induction L with
  | zero => intro j hj
            have hz : j = 0 := by omega
            simp [hz]
  | succ L ih =>
    have hdiv : 2^L ∣ numerator o n (L+1) := dvd_trans (by simp [pow_succ]) hd
    rw [num_step] at hdiv
    have prev : 2^L ∣ numerator o n L := by
      cases h : o L with
      | false => simpa [h] using hdiv
      | true =>
        simp only [h, if_true] at hdiv
        have hmul : 2^L ∣ 3*numerator o n L := (Nat.dvd_add_iff_left (dvd_refl _)).mpr hdiv
        have hc : Nat.Coprime (2^L) 3 := (by decide : Nat.Coprime 2 3).pow_left L
        exact hc.dvd_of_dvd_mul_left hmul
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with h | h
    · simpa [h] using hd
    · exact ih prev j (by omega)

private theorem step_match (o : ℕ → Bool) (n j x y : ℕ) (hx : 1 < x)
    (ex : numerator o n j = 2^j*x) (ey : numerator o n (j+1) = 2^(j+1)*y) :
    step x = y := by
  rw [num_step, pow_succ, ex] at ey
  have hd : 0 < 2^j := by positivity
  cases h : o j with
  | false =>
    simp only [h, Bool.false_eq_true, if_false] at ey
    have he : x = 2*y := by
      apply Nat.eq_of_mul_eq_mul_left hd
      linear_combination ey
    simp [step, show x ≠ 1 by omega, show x % 2 = 0 by omega]; omega
  | true =>
    simp only [h, if_true] at ey
    have he : 3*x+1 = 2*y := by
      apply Nat.eq_of_mul_eq_mul_left hd
      linear_combination ey
    simp [step, show x ≠ 1 by omega, show x % 2 ≠ 0 by omega]; omega

private theorem offset_mono (o : ℕ → Bool) : Monotone (offset o) := by
  apply monotone_nat_of_le_succ
  intro j
  have hp := Nat.zero_le (2^j)
  cases h : o j <;> simp [offset, h]
  omega

private theorem pow_tail (h t : ℕ) : step^[t] (2^h) ≤ 2^h := by
  induction t generalizing h with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases h with
    | zero => simpa [step] using ih 0
    | succ h =>
      have hx : step (2^(h+1)) = 2^h := by
        have hp : 0 < 2^h := by positivity
        simp [step, pow_succ, show 2^h*2 ≠ 1 by omega]
      rw [hx, pow_succ]
      have := ih h
      omega

private theorem realize (o : ℕ → Bool) (L T : ℕ)
    (last : slopeNum o L < 2^L)
    (unequal : ∀ j, 0 < j → j ≤ L → slopeNum o j ≠ 2^j) :
    ∃ n : ℕ, T < n ∧ {j | Crosses n j} =
      ↑((Finset.range L).filter fun j =>
        (slopeNum o j < 2^j ∧ 2^(j+1) < slopeNum o (j+1)) ∨
        (slopeNum o (j+1) < 2^(j+1) ∧ 2^j < slopeNum o j)) := by
  obtain ⟨n,h,hn,he⟩ := start_exists o L (T + offset o L + 2 * 2^L)
  have he' : numerator o n L = 2^L * 2^h := he
  have hd := prefix_div o n L (dvd_of_mul_right_eq _ he'.symm)
  let v := fun j => numerator o n j / 2^j
  have eqv (j : ℕ) (hj : j ≤ L) : numerator o n j = 2^j * v j :=
    (Nat.mul_div_cancel' (hd j hj)).symm
  have posA (j : ℕ) : 1 ≤ slopeNum o j := by
    obtain ⟨s, hs, _⟩ := coeff_form o j
    rw [hs]; exact Nat.succ_le_of_lt (pow_pos (by decide) _)
  have big (j : ℕ) (hj : j ≤ L) : 1 < v j := by
    have eq := eqv j hj
    unfold numerator at eq
    have hpow : 2^j ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) hj
    have hmul : n ≤ slopeNum o j*n := by simpa using Nat.mul_le_mul_right n (posA j)
    by_contra! hsmall
    have := Nat.mul_le_mul_left (2^j) hsmall
    simp only [mul_one] at this
    omega
  have iter (j : ℕ) (hj : j ≤ L) : step^[j] n = v j := by
    induction j with
    | zero => simp [v, numerator, slopeNum, offset]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact step_match o n j _ _ (big j (by omega)) (eqv j (by omega)) (eqv (j+1) hj)
  have below (j : ℕ) (hj : j ≤ L) (hs : slopeNum o j < 2^j) : v j < n := by
    have hoff : offset o j ≤ offset o L := offset_mono o hj
    have e := eqv j hj
    unfold numerator at e
    have hm := Nat.mul_le_mul_right n (show slopeNum o j + 1 ≤ 2^j by omega)
    rw [Nat.add_mul, one_mul] at hm
    by_contra! hv
    have := Nat.mul_le_mul_left (2^j) hv
    omega
  have above (j : ℕ) (hj : j ≤ L) (hs : 2^j < slopeNum o j) : n < v j := by
    have e := eqv j hj
    unfold numerator at e
    have hm := Nat.mul_le_mul_right n (show 2^j + 1 ≤ slopeNum o j by omega)
    rw [Nat.add_mul, one_mul] at hm
    by_contra! hv
    have := Nat.mul_le_mul_left (2^j) hv
    omega
  have sides (j : ℕ) (hj : j ≤ L) :
      (step^[j] n < n ↔ slopeNum o j < 2^j) ∧
      (n < step^[j] n ↔ 2^j < slopeNum o j) := by
    cases j with
    | zero => simp [slopeNum]
    | succ j =>
      rw [iter _ hj]
      rcases lt_or_gt_of_ne (unequal (j+1) (by omega) hj) with hs | hs
      · have := below _ hj hs; omega
      · have := above _ hj hs; omega
  have vend : v L = 2^h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^L)
    ((eqv L le_rfl).symm.trans he')
  have tail (j : ℕ) (hj : L ≤ j) : step^[j] n < n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Function.iterate_add_apply, iter L le_rfl, vend]
    have hlt := below L le_rfl last
    rw [vend] at hlt
    exact lt_of_le_of_lt (pow_tail h t) hlt
  refine ⟨n, by omega, ?_⟩
  ext j
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Crosses]
  by_cases hj : j < L
  · rw [(sides j (by omega)).1, (sides j (by omega)).2,
        (sides (j+1) (by omega)).1, (sides (j+1) (by omega)).2]
    simp [hj]
  · have h1 := tail j (by omega)
    have h2 := tail (j+1) (by omega)
    simp only [hj, false_and, iff_false]
    omega

end A349325

theorem OMA.solution : type_of% @OMA.S_oeis_a349325.main := by
  intro k hk
  obtain ⟨L, o, _, hlast, hne, hc⟩ := A349325.word_exists k hk
  apply Set.infinite_iff_exists_gt.mpr
  intro T
  obtain ⟨n, hn, he⟩ := A349325.realize o L T hlast hne
  refine ⟨n, ⟨by omega, ?_⟩, hn⟩
  rw [he, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hc
