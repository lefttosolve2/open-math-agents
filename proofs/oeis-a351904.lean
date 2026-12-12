import OMAStatements.S_oeis_a351904
import Mathlib

open OMA.S_oeis_a351904

theorem qd (d r : ℕ) (ho : Odd d) (hd : d ∣ 2 ^ r) : d = 1 := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  subst d
  cases j with
  | zero => simp
  | succ j =>
    have hdiv : 2 ∣ 2 ^ (j + 1) := by
      rw [pow_succ]
      exact dvd_mul_left 2 (2 ^ j)
    exact False.elim (ho.not_two_dvd_nat hdiv)

theorem qr (k q r : ℕ) (hk : Even k)
    (hkpos : 2 ≤ k) (h : (k - 1) * (q + 1) = 2 * 2 ^ r) : k = 2 := by
  have ho : Odd (k - 1) := by
    obtain ⟨t, ht⟩ := hk
    refine ⟨t - 1, ?_⟩
    omega
  have hd : k - 1 ∣ 2 ^ (r + 1) := by
    rw [pow_succ]
    exact ⟨q + 1, by nlinarith [h]⟩
  have := qd (k - 1) (r + 1) ho hd
  omega

theorem qn (n j q p : ℕ)
    (hj : 3 ≤ j) (hgap : 2 * p < q) (hn : 2 * n = j * q) :
    2 * p < n := by
  have hmul : 3 * q ≤ j * q := Nat.mul_le_mul_right q hj
  nlinarith

theorem bounded_power_subpart_lower_bound
    (n j k t q r : ℕ) (hj : j = 1 ∨ 3 ≤ j) (hk : Even k) (hkpos : 2 ≤ k)
    (hq : k < q) (hnj : 2 * n = j * t) (hnk : 2 * n = k * q)
    (harea : 2 * 2 ^ r + q + j = t + k) :
    2 * 2 ^ r ≤ n + 1 := by
  rcases hj with hj | hj
  · subst j
    have hfactor : (k - 1) * (q + 1) = 2 * 2 ^ r := by
      have hks : k - 1 + 1 = k := by omega
      nlinarith
    have hk2 := qr k q r hk hkpos hfactor
    subst k
    nlinarith
  · have hgap : 2 * 2 ^ r < t := by omega
    have := qn n j t (2 ^ r) hj hgap hnj
    omega

namespace q5

def ph (g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, g (j + 1)

theorem step (g : ℕ → ℤ) (i : ℕ) :
    ph g (i + 1) = ph g i + g (i + 1) := by
  simp [ph, Finset.sum_range_succ]

theorem rise (g : ℕ → ℤ) (i : ℕ) (level : ℤ)
    (hbound : g (i + 1) ≤ 1)
    (hleft : ph g i < level)
    (hright : level ≤ ph g (i + 1)) : g (i + 1) = 1 := by
  have hs := step g i
  omega

theorem fall (g : ℕ → ℤ) (i : ℕ) (level : ℤ)
    (hbound : -1 ≤ g (i + 1))
    (hleft : level ≤ ph g i)
    (hright : ph g (i + 1) < level) : g (i + 1) = -1 := by
  have hs := step g i
  omega

def event (n i : ℕ) : ℤ :=
  if (n-i*(i+1)/2)%i = 0 then if Odd i then 1 else -1 else 0

theorem qN (n i : ℕ) : -1 ≤ event n i ∧ event n i ≤ 1 := by
  unfold event
  split_ifs <;> norm_num

theorem qM (n i : ℕ) (h : event n i = 1) : Odd i := by
  unfold event at h
  split_ifs at h with hc ho <;> simp_all

theorem qL (n i : ℕ) (h : event n i = -1) : Even i := by
  unfold event at h
  split_ifs at h with hc ho <;> simp_all
  all_goals exact Nat.not_odd_iff_even.mp ho

theorem qe (F : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (F i - F (i+1))) = F a - F b := by
  have h := Finset.sum_Ico_eq_sub (fun i => F (i+1) - F i) hab
  rw [Finset.sum_range_sub, Finset.sum_range_sub] at h
  calc
    (∑ i ∈ Finset.Ico a b, (F i - F (i+1))) =
        -(∑ i ∈ Finset.Ico a b, (F (i+1) - F i)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = F a - F b := by rw [h]; ring

end q5

def q1 (n i : ℕ) : ℕ := (2*(n+1)+2*i-1-i*(i+1))/(2*i)

theorem q8 (n i : ℕ) (hi : 0 < i)
    (htri : i*(i+1)/2 ≤ n) (hevent : (n-i*(i+1)/2)%i = 0) :
    ∃ m : ℕ, 2*n = i*(i+1+2*m) := by
  have htwo : 2 ∣ i*(i+1) := (Nat.even_mul_succ_self i).two_dvd
  have htriangle : 2 * (i*(i+1)/2) = i*(i+1) := by
    simpa [mul_comm] using Nat.mul_div_cancel' htwo
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hevent
  refine ⟨m, ?_⟩
  have hn : n = i*(i+1)/2 + i*m := by omega
  nlinarith

theorem q4 (n i m : ℕ) (hi : 0 < i)
    (hn : 2*n = i*(i+1+2*m)) : q1 n i = m+1 := by
  have hnum : 2*(n+1)+2*i-1-i*(i+1) = (2*i)*(m+1)+1 := by
    have heq : 2*(n+1)+2*i = i*(i+1)+(2*i)*(m+1)+2 := by nlinarith
    omega
  unfold q1
  rw [hnum]
  have hid : 1 < 2*i := by omega
  rw [Nat.mul_add_div (by omega)]
  simp [Nat.div_eq_of_lt hid]

def q0 (n : ℕ) : ℕ := (Nat.sqrt (8*n+1)-1)/2

theorem q2 (n i : ℕ) (hi : i ≤ q0 n) :
    i*(i+1)/2 ≤ n := by
  let s := Nat.sqrt (8*n+1)
  have hs : 1 ≤ s := by
    dsimp [s]
    apply Nat.le_sqrt.mpr
    omega
  have hsq : s*s ≤ 8*n+1 := by simpa [s] using Nat.sqrt_le (8*n+1)
  have hd : (s-1)/2 * 2 ≤ s-1 := Nat.div_mul_le_self (s-1) 2
  have hsmall : 2*i+1 ≤ s := by
    dsimp [q0] at hi
    change i ≤ (s-1)/2 at hi
    omega
  have hmul : (2*i+1)*(2*i+1) ≤ s*s := Nat.mul_self_le_mul_self hsmall
  have hprod : i*(i+1) ≤ 2*n := by nlinarith
  omega

theorem qj (n j k r : ℕ)
    (hjpos : 0 < j) (hjk : j < k) (hkr : k ≤ q0 n)
    (hje : q5.event n j = 1) (hke : q5.event n k = -1)
    (hsize : q1 n j - q1 n k = 2 ^ r) :
    2 * 2 ^ r ≤ n + 1 := by
  have hjr : j ≤ q0 n := by omega
  have hjtri := q2 n j hjr
  have hktri := q2 n k hkr
  have hjmod : (n-j*(j+1)/2)%j = 0 := by
    by_contra h
    have : q5.event n j = 0 := by simp [q5.event, h]
    omega
  have hkmod : (n-k*(k+1)/2)%k = 0 := by
    by_contra h
    have : q5.event n k = 0 := by simp [q5.event, h]
    omega
  have hkpos : 0 < k := by omega
  obtain ⟨mj, hnj⟩ := q8 n j hjpos hjtri hjmod
  obtain ⟨mk, hnk⟩ := q8 n k hkpos hktri hkmod
  have hfj := q4 n j mj hjpos hnj
  have hfk := q4 n k mk hkpos hnk
  have hpow : 0 < 2^r := pow_pos (by omega) _
  have hdiff : 2^r + mk = mj := by rw [hfj, hfk] at hsize; omega
  have hjodd := q5.qM n j hje
  have hkeven := q5.qL n k hke
  have hjcases : j = 1 ∨ 3 ≤ j := by obtain ⟨z, hz⟩ := hjodd; omega
  have hk2 : 2 ≤ k := by omega
  have hq : k < k+1+2*mk := by omega
  have harea : 2*2^r + (k+1+2*mk) + j = (j+1+2*mj) + k := by omega
  exact bounded_power_subpart_lower_bound n j k (j+1+2*mj) (k+1+2*mk) r
    hjcases hkeven hk2 hq hnj hnk harea

theorem qJ (n i : ℕ) (hi : 0 < i)
    (hir : i ≤ q0 n)
    (hevent : (n-i*(i+1)/2)%i = 0) : q1 n i ≤ n := by
  have htri := q2 n i hir
  obtain ⟨m, hm⟩ := q8 n i hi htri hevent
  rw [q4 n i m hi hm]
  have hmul : 1 * (i+1+2*m) ≤ i * (i+1+2*m) :=
    Nat.mul_le_mul_right _ (by omega : 1 ≤ i)
  omega

namespace q7

def radius (n : ℕ) : ℕ := (Nat.sqrt (8*n+1)-1)/2

def endpoint (n i : ℕ) : ℕ := (2*(n+1)+2*i-1-i*(i+1))/(2*i)

def event (n i : ℕ) : ℤ :=
  if (n-i*(i+1)/2)%i = 0 then if Odd i then 1 else -1 else 0

def halfHeight (n i : ℕ) : ℤ := ∑ j ∈ Finset.range i, event n (j+1)

def qD (n p : ℕ) : Prop :=
  ∃ j k : ℕ, 0 < j ∧ j < k ∧ k ≤ radius n ∧
    event n j = 1 ∧ event n k = -1 ∧ halfHeight n (j-1) = halfHeight n k ∧
    (∀ i ∈ Finset.Ico j k, halfHeight n j ≤ halfHeight n i) ∧
    p = endpoint n j - endpoint n k

def qx (n p : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ radius n ∧ event n j = 1 ∧
    (∀ i ∈ Finset.Icc j (radius n), halfHeight n j ≤ halfHeight n i) ∧
    p = 2 * endpoint n j - 1

def qh (n p : ℕ) : Prop := qD n p ∨ qx n p

def leastIndex (p n : ℕ) : Prop :=
  0 < p ∧ 0 < n ∧ qh n p ∧ ∀ m : ℕ, 0 < m → m < n → ¬ qh m p

end q7

theorem qp (n r : ℕ)
    (h : q7.qh n (2^(r+1))) :
    2 * 2^(r+1) ≤ n+1 := by
  rcases h with ⟨j, k, hj, hjk, hkr, hje, hke, _, _, hsize⟩ |
    ⟨j, hj, hjr, hje, _, hsize⟩
  · exact qj n j k (r+1) hj hjk hkr hje hke hsize.symm
  · have htri := q2 n j hjr
    have hmod : (n-j*(j+1)/2)%j = 0 := by
      by_contra hh
      have : q5.event n j = 0 := by simp [q5.event, hh]
      change q5.event n j = 1 at hje
      omega
    obtain ⟨m, hm⟩ := q8 n j hj htri hmod
    have hf := q4 n j m hj hm
    change 2^(r+1) = 2 * q1 n j - 1 at hsize
    rw [hf, pow_succ] at hsize
    omega

theorem qB (n j : ℕ) (hj : 0 < j) (hjr : j ≤ q0 n)
    (hje : q5.event n j = 1) : q1 n j ≤ n := by
  have hmod : (n-j*(j+1)/2)%j = 0 := by
    by_contra hh
    have : q5.event n j = 0 := by simp [q5.event, hh]
    omega
  exact qJ n j hj hjr hmod

theorem qH (n p : ℕ) (hn : 0 < n)
    (h : q7.qh n p) : p ≤ 2*n-1 := by
  rcases h with ⟨j, k, hj, hjk, hkr, hje, hke, _, _, hsize⟩ |
    ⟨j, hj, hjr, hje, _, hsize⟩
  · have hjr : j ≤ q0 n := by
      change k ≤ q0 n at hkr
      omega
    have hbound := qB n j hj hjr hje
    change p = q1 n j - q1 n k at hsize
    omega
  · have hbound := qB n j hj hjr hje
    change p = 2 * q1 n j - 1 at hsize
    omega

namespace q6

def radius (n : ℕ) : ℕ := (Nat.sqrt (8*n+1)-1)/2

def endpoint (n i : ℕ) : ℕ := (2*(n+1)+2*i-1-i*(i+1))/(2*i)

def event (n i : ℕ) : ℤ :=
  if (n-i*(i+1)/2)%i = 0 then if Odd i then 1 else -1 else 0

def H (n i : ℕ) : ℤ := ∑ j ∈ Finset.range i, event n (j+1)

theorem qS (n : ℕ) (hn : 1 ≤ n) : 1 ≤ radius n := by
  have h : 3 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by nlinarith)
  unfold radius
  omega

theorem qR (n : ℕ) (hn : 3 ≤ n) : 2 ≤ radius n := by
  have h : 5 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by nlinarith)
  unfold radius
  omega

theorem qu (n : ℕ) : endpoint n 1 = n := by
  unfold endpoint
  omega

theorem qC (n : ℕ) : event n 1 = 1 := by simp [event] <;> omega

theorem qT (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) : event n 2 = -1 := by
  have hmod : (n-3)%2 = 0 := by obtain ⟨t, ht⟩ := ho; omega
  simp [event, hmod]

theorem qV (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    H n 0 = 0 ∧ H n 1 = 1 ∧ H n 2 = 0 := by
  simp [H, Finset.sum_range_succ, qC, qT n hn ho]

end q6
theorem qQ (p : ℕ) (hp : 2 ≤ p) :
    q7.qh (2*p-1) p := by
  let n := 2*p-1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have ho : Odd n := by
    refine ⟨p-1, ?_⟩
    dsimp [n]
    omega
  have hr : 2 ≤ q0 n := q6.qR n hn
  have he1 : q5.event n 1 = 1 := q6.qC n
  have he2 : q5.event n 2 = -1 := q6.qT n hn ho
  have hf1 : q1 n 1 = n := q6.qu n
  have hparam : 2*n = 2*(2+1+2*(p-2)) := by dsimp [n]; omega
  have hf2 : q1 n 2 = p-1 := by
    have h := q4 n 2 (p-2) (by omega) hparam
    rw [h]
    omega
  have hs := q6.qV n hn ho
  change q7.qh n p
  left
  refine ⟨1, 2, by omega, by omega, hr, he1, he2, ?_, ?_, ?_⟩
  · change q6.H n 0 = q6.H n 2
    omega
  · intro i hi
    have hv := Finset.mem_Ico.mp hi
    have : i = 1 := by omega
    subst i
    rfl
  · change p = q1 n 1 - q1 n 2
    rw [hf1, hf2]
    dsimp [n]
    omega

theorem qq (r i m : ℕ) (hi : 2 ≤ i)
    (h : 2 * 2^r = i * (i+1+2*m)) : False := by
  by_cases ho : Odd i
  · have hd : i ∣ 2^(r+1) := by
      refine ⟨i+1+2*m, ?_⟩
      rw [pow_succ]
      nlinarith [h]
    have := qd i (r+1) ho hd
    omega
  · have he : Even i := Nat.not_odd_iff_even.mp ho
    have hq : Odd (i+1+2*m) := by
      obtain ⟨z, hz⟩ := he
      refine ⟨z+m, ?_⟩
      omega
    have hd : (i+1+2*m) ∣ 2^(r+1) := by
      refine ⟨i, ?_⟩
      rw [pow_succ]
      nlinarith [h]
    have := qd (i+1+2*m) (r+1) hq hd
    omega

theorem qz (r i : ℕ) (hi : 2 ≤ i)
    (hir : i ≤ q0 (2^r)) :
    q5.event (2^r) i = 0 := by
  by_contra hne
  have hmod : (2^r-i*(i+1)/2)%i = 0 := by
    by_contra h
    have : q5.event (2^r) i = 0 := by simp [q5.event, h]
    exact hne this
  have htri := q2 (2^r) i hir
  obtain ⟨m, hm⟩ := q8 (2^r) i (by omega) htri hmod
  exact qq r i m hi hm

theorem qC (n : ℕ) : q5.event n 1 = 1 := by
  simp [q5.event] <;> omega

theorem qk (r i : ℕ) (hi : 1 ≤ i)
    (hir : i ≤ q0 (2^r)) :
    q5.ph (q5.event (2^r)) i = 1 := by
  unfold q5.ph
  calc
    (∑ j ∈ Finset.range i, q5.event (2^r) (j+1)) =
        q5.event (2^r) 1 := by
          apply Finset.sum_eq_single 0
          · intro j hj hj0
            have hjlt := Finset.mem_range.mp hj
            exact qz r (j+1) (by omega) (by omega)
          · intro h0
            have : 0 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
            exact (h0 this).elim
    _ = 1 := qC _

theorem qg (R : ℕ → ℕ → Prop)
    (h : ∀ r : ℕ,
      R (2^(r+1)) (2^(r+2)-1) ∧ R (2^(r+2)-1) (2^(r+1))) :
    Set.Infinite {xy : ℕ × ℕ | R xy.1 xy.2 ∧ R xy.2 xy.1} := by
  let f : ℕ → ℕ × ℕ := fun r => (2^(r+1), 2^(r+2)-1)
  have hfi : Function.Injective f := by
    intro r s heq
    have hp : (2 : ℕ) ^ (r+1) = 2 ^ (s+1) := congrArg Prod.fst heq
    have hrs := (pow_right_strictMono₀ (by norm_num : 1 < (2 : ℕ))).injective hp
    omega
  apply (Set.infinite_range_of_injective hfi).mono
  rintro x ⟨r, rfl⟩
  exact h r

theorem q3 (r : ℕ) : 2 ≤ 2^(r+1) := by
  have hp : 1 ≤ (2:ℕ)^r := Nat.one_le_pow r 2 (by decide)
  rw [pow_succ]
  nlinarith

theorem qP (r : ℕ) :
    q7.qh (2^(r+1)) (2^(r+2)-1) := by
  have hp : 2 ≤ 2^(r+1) := q3 r
  have hr : 1 ≤ q0 (2^(r+1)) := q6.qS _ (by omega)
  right
  refine ⟨1, by omega, hr, qC _, ?_, ?_⟩
  · intro i hi
    have hv := Finset.mem_Icc.mp hi
    have hh := qk (r+1) i hv.1 hv.2
    have h1 := qk (r+1) 1 (by omega) hr
    change q5.ph (q5.event (2^(r+1))) 1 ≤
      q5.ph (q5.event (2^(r+1))) i
    omega
  · change 2^(r+2)-1 = 2 * q1 (2^(r+1)) 1 - 1
    rw [show q1 (2^(r+1)) 1 = 2^(r+1) from q6.qu _]
    simp [pow_succ, Nat.add_assoc, Nat.mul_comm]

theorem qo (r : ℕ) :
    q7.leastIndex (2^(r+1)) (2^(r+2)-1) := by
  have hp : 2 ≤ 2^(r+1) := q3 r
  have heq : 2^(r+2) = 2 * 2^(r+1) := by simp [pow_succ, Nat.add_assoc, Nat.mul_comm]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h := qQ (2^(r+1)) hp
    rw [heq]
    exact h
  · intro m hm hlt hsub
    have hb := qp m r hsub
    rw [heq] at hlt
    omega

theorem ql (r : ℕ) :
    q7.leastIndex (2^(r+2)-1) (2^(r+1)) := by
  have hp : 2 ≤ 2^(r+1) := q3 r
  have heq : 2^(r+2) = 2 * 2^(r+1) := by simp [pow_succ, Nat.add_assoc, Nat.mul_comm]
  refine ⟨by omega, by omega, qP r, ?_⟩
  intro m hm hlt hsub
  have hb := qH m (2^(r+2)-1) hm hsub
  rw [heq] at hb
  omega

theorem qU : Set.Infinite {xy : ℕ × ℕ |
    q7.leastIndex xy.1 xy.2 ∧ q7.leastIndex xy.2 xy.1} := by
  apply qg q7.leastIndex
  intro r
  exact ⟨qo r, ql r⟩

theorem qc (n s : ℕ) (level : ℤ)
    (hs : s < radius n) (hl : 0 < level)
    (hinside : level ≤ height n s)
    (hleft : s = 0 ∨ height n (s-1) < level) :
    OMA.S_oeis_a351904.event n (s+1) = 1 := by
  have hb : q5.event n (s+1) ≤ 1 := (q5.qN n (s+1)).2
  have hprev : q5.ph (q5.event n) s < level := by
    by_cases hs0 : s = 0
    · subst s
      simpa [q5.ph] using hl
    · have hp : height n (s-1) < level := by
        rcases hleft with hh | hh
        · exact (hs0 hh).elim
        · exact hh
      have hsl : s-1 < radius n := by omega
      have hid : s-1+1 = s := by omega
      change (if s-1 < radius n then
        q5.ph (q5.event n) (s-1+1)
        else q5.ph (q5.event n) (2*radius n-(s-1))) < level at hp
      rw [if_pos hsl, hid] at hp
      exact hp
  have hnext : level ≤ q5.ph (q5.event n) (s+1) := by
    change level ≤ (if s < radius n then
      q5.ph (q5.event n) (s+1)
      else q5.ph (q5.event n) (2*radius n-s)) at hinside
    rw [if_pos hs] at hinside
    exact hinside
  exact q5.rise _ s level hb hprev hnext

theorem qs (n stop : ℕ) (level : ℤ)
    (ht0 : 0 < stop) (ht : stop < radius n)
    (hinside : level ≤ height n (stop-1))
    (hright : height n stop < level) :
    OMA.S_oeis_a351904.event n (stop+1) = -1 := by
  have hb : -1 ≤ q5.event n (stop+1) := (q5.qN n (stop+1)).1
  have hprev : level ≤ q5.ph (q5.event n) stop := by
    have htprev : stop-1 < radius n := by omega
    have hid : stop-1+1 = stop := by omega
    change level ≤ (if stop-1 < radius n then
      q5.ph (q5.event n) (stop-1+1)
      else q5.ph (q5.event n) (2*radius n-(stop-1))) at hinside
    rw [if_pos htprev, hid] at hinside
    exact hinside
  have hnext : q5.ph (q5.event n) (stop+1) < level := by
    change (if stop < radius n then
      q5.ph (q5.event n) (stop+1)
      else q5.ph (q5.event n) (2*radius n-stop)) < level at hright
    rw [if_pos ht] at hright
    exact hright
  exact q5.fall _ stop level hb hprev hnext

theorem qb (n i : ℕ) (hi : i < 2*radius n) :
    height n (2*radius n-1-i) = height n i := by
  by_cases h : i < radius n
  · have hm : ¬ 2*radius n-1-i < radius n := by omega
    have hj : 2*radius n-(2*radius n-1-i) = i+1 := by omega
    simp [height, h, hm, hj]
  · have hm : 2*radius n-1-i < radius n := by omega
    have hj : 2*radius n-1-i+1 = 2*radius n-i := by omega
    simp [height, h, hm, hj]

theorem qy (n i : ℕ) (hi : i < 2*radius n) :
    width n (2*radius n-1-i) = width n i := by
  by_cases h : i < radius n
  · have hm : ¬ 2*radius n-1-i < radius n := by omega
    have hj : 2*radius n-(2*radius n-1-i) = i+1 := by omega
    simp [width, h, hm, hj]
  · have hm : 2*radius n-1-i < radius n := by omega
    have hj : 2*radius n-1-i+1 = 2*radius n-i := by omega
    simp [width, h, hm, hj]

theorem qO (n : ℕ) (hr : 0 < radius n) :
    height n (radius n-1) =
      height n (radius n) := by
  have h := qb n (radius n-1) (by omega)
  have heq : 2*radius n-1-(radius n-1) =
      radius n := by omega
  rw [heq] at h
  exact h.symm

theorem qw (n start stop : ℕ) (level : ℤ)
    (hs : start < radius n)
    (ht : radius n < stop)
    (htop : stop ≤ 2*radius n)
    (hinside : ∀ i ∈ Finset.Ico start stop, level ≤ height n i)
    (hleft : start = 0 ∨ height n (start-1) < level)
    (hright : stop = 2*radius n ∨ height n stop < level) :
    start + stop = 2*radius n := by
  by_contra hne
  have hcases : start+stop < 2*radius n ∨
      2*radius n < start+stop := by omega
  rcases hcases with hlo | hhi
  · have hstop : stop < 2*radius n := by omega
    have hright' : height n stop < level := by
      rcases hright with hh | hh
      · omega
      · exact hh
    let i := 2*radius n-1-stop
    have himem : i ∈ Finset.Ico start stop := by
      apply Finset.mem_Ico.mpr
      dsimp [i]
      omega
    have hge := hinside i himem
    have href := qb n stop hstop
    change height n i = height n stop at href
    omega
  · have hstart : 0 < start := by omega
    have hleft' : height n (start-1) < level := by
      rcases hleft with hh | hh
      · omega
      · exact hh
    let i := 2*radius n-start
    have himem : i ∈ Finset.Ico start stop := by
      apply Finset.mem_Ico.mpr
      dsimp [i]
      omega
    have hge := hinside i himem
    have href := qb n (start-1) (by omega)
    have heq : 2*radius n-1-(start-1)=i := by dsimp [i]; omega
    rw [heq] at href
    omega

theorem qm (w : ℕ → ℤ) (R start stop : ℕ)
    (hR : 0 < R) (hs : start ≤ R) (ht : R ≤ stop)
    (hstop : stop ≤ 2*R) (heq : start+stop=2*R)
    (hreflect : ∀ i < 2*R, w (2*R-1-i)=w i) :
    (∑ i ∈ Finset.Ico start stop, w i) = 2 * ∑ i ∈ Finset.Ico start R, w i := by
  have hleft : (2*R-1)+1-stop=start := by omega
  have hright : (2*R-1)+1-R=R := by omega
  have href := Finset.sum_Ico_reflect w R (m := stop) (n := 2*R-1) (by omega)
  rw [hleft, hright] at href
  have hrew : (∑ i ∈ Finset.Ico R stop, w (2*R-1-i)) =
      ∑ i ∈ Finset.Ico R stop, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hv := Finset.mem_Ico.mp hi
    exact hreflect i (by omega)
  have hsum : (∑ i ∈ Finset.Ico R stop, w i) = ∑ i ∈ Finset.Ico start R, w i := by
    rw [← hrew]
    exact href
  calc
    (∑ i ∈ Finset.Ico start stop, w i) =
        (∑ i ∈ Finset.Ico start R, w i) + ∑ i ∈ Finset.Ico R stop, w i := by
          symm
          exact Finset.sum_Ico_consecutive w hs ht
    _ = 2 * ∑ i ∈ Finset.Ico start R, w i := by rw [hsum]; ring

theorem qI (n start stop : ℕ) (level : ℤ)
    (hst : start < stop) (htop : stop ≤ 2*radius n)
    (hinside : ∀ i ∈ Finset.Ico start stop, level ≤ height n i)
    (hleft : start = 0 ∨ height n (start-1) < level)
    (hright : stop = 2*radius n ∨ height n stop < level) :
    let a := 2*radius n-stop
    let b := 2*radius n-start
    a < b ∧ b ≤ 2*radius n ∧
    (∀ i ∈ Finset.Ico a b, level ≤ height n i) ∧
    (a = 0 ∨ height n (a-1) < level) ∧
    (b = 2*radius n ∨ height n b < level) ∧
    (∑ i ∈ Finset.Ico a b, width n i) =
      ∑ i ∈ Finset.Ico start stop, width n i := by
  dsimp only
  constructor
  · omega
  constructor
  · omega
  constructor
  · intro i hi
    have hib := Finset.mem_Ico.mp hi
    have himem : 2*radius n-1-i ∈ Finset.Ico start stop := by
      apply Finset.mem_Ico.mpr
      omega
    have hv := hinside _ himem
    have href := qb n i (by omega)
    omega
  constructor
  · by_cases he : stop = 2*radius n
    · left; omega
    · right
      have hstop : stop < 2*radius n := by omega
      have hv : height n stop < level := by
        rcases hright with hh | hh
        · contradiction
        · exact hh
      have href := qb n (2*radius n-stop-1) (by omega)
      have heq : 2*radius n-1-(2*radius n-stop-1)=stop := by omega
      rw [heq] at href
      omega
  constructor
  · by_cases he : start = 0
    · left; omega
    · right
      have hs0 : 0 < start := by omega
      have hv : height n (start-1) < level := by
        rcases hleft with hh | hh
        · contradiction
        · exact hh
      have href := qb n (2*radius n-start) (by omega)
      have heq : 2*radius n-1-(2*radius n-start)=start-1 := by omega
      rw [heq] at href
      omega
  · have hleft' : (2*radius n-1)+1-(2*radius n-start)=start := by omega
    have hright' : (2*radius n-1)+1-(2*radius n-stop)=stop := by omega
    have href := Finset.sum_Ico_reflect (width n)
      (2*radius n-stop) (m := 2*radius n-start)
      (n := 2*radius n-1) (by omega)
    rw [hleft', hright'] at href
    have hrew : (∑ i ∈ Finset.Ico (2*radius n-stop) (2*radius n-start),
        width n (2*radius n-1-i)) =
        ∑ i ∈ Finset.Ico (2*radius n-stop) (2*radius n-start),
          width n i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hv := Finset.mem_Ico.mp hi
      exact qy n i (by omega)
    rw [← hrew]
    exact href

theorem qG (n : ℕ) :
    2*n < (q0 n+1)*(q0 n+2) := by
  let s := Nat.sqrt (8*n+1)
  have hs : 1 ≤ s := by
    dsimp [s]
    apply Nat.le_sqrt.mpr
    omega
  have hdiv := Nat.mod_add_div (s-1) 2
  have hmod : (s-1)%2 < 2 := Nat.mod_lt _ (by omega)
  have hsmall : s < 2 * q0 n + 3 := by
    dsimp [q0]
    change s < 2*((s-1)/2)+3
    omega
  have hsq : 8*n+1 < (2*q0 n+3)*(2*q0 n+3) := by
    apply Nat.sqrt_lt.mp
    exact hsmall
  nlinarith

theorem qi (n : ℕ) :
    (2*(n+1)+2*(q0 n+1)-1-
      (q0 n+1)*(q0 n+2))/(2*(q0 n+1)) = 0 := by
  let i := q0 n+1
  have htri : 2*n < i*(i+1) := by
    dsimp [i]
    simpa [Nat.add_assoc] using qG n
  have heven : Even (i*(i+1)) := Nat.even_mul_succ_self i
  obtain ⟨z, hz⟩ := heven
  change (2*(n+1)+2*i-1-i*(i+1))/(2*i) = 0
  apply Nat.div_eq_of_lt
  omega

theorem qa (n p start stop : ℕ) (level : ℤ)
    (hstart : start < stop) (hstop : stop < radius n)
    (hlevel : 0 < level)
    (hinside : ∀ i ∈ Finset.Ico start stop, level ≤ height n i)
    (hleft : start = 0 ∨ height n (start-1) < level)
    (hright : height n stop < level)
    (harea : (p : ℤ) = ∑ i ∈ Finset.Ico start stop, width n i) :
    q7.qD n p := by
  have hsrad : start < radius n := by omega
  have htpos : 0 < stop := by omega
  have hsInside : level ≤ height n start :=
    hinside start (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have htInside : level ≤ height n (stop-1) :=
    hinside (stop-1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have heRise := qc n start level hsrad hlevel hsInside hleft
  have heFall := qs n stop level htpos hstop htInside hright
  have hpref : q5.ph (q5.event n) start < level := by
    by_cases hs0 : start = 0
    · subst start
      simpa [q5.ph] using hlevel
    · have hp : height n (start-1) < level := by
        rcases hleft with hh | hh
        · exact (hs0 hh).elim
        · exact hh
      have hlt : start-1 < radius n := by omega
      have hid : start-1+1=start := by omega
      change (if start-1 < radius n then
        q5.ph (q5.event n) (start-1+1)
        else q5.ph (q5.event n) (2*radius n-(start-1))) < level at hp
      rw [if_pos hlt, hid] at hp
      exact hp
  have hsval : level ≤ q5.ph (q5.event n) (start+1) := by
    change level ≤ (if start < radius n then
      q5.ph (q5.event n) (start+1)
      else q5.ph (q5.event n) (2*radius n-start)) at hsInside
    rw [if_pos hsrad] at hsInside
    exact hsInside
  have htval : level ≤ q5.ph (q5.event n) stop := by
    have htprev : stop-1 < radius n := by omega
    have hid : stop-1+1=stop := by omega
    change level ≤ (if stop-1 < radius n then
      q5.ph (q5.event n) (stop-1+1)
      else q5.ph (q5.event n) (2*radius n-(stop-1))) at htInside
    rw [if_pos htprev, hid] at htInside
    exact htInside
  have hafter : q5.ph (q5.event n) (stop+1) < level := by
    change (if stop < radius n then
      q5.ph (q5.event n) (stop+1)
      else q5.ph (q5.event n) (2*radius n-stop)) < level at hright
    rw [if_pos hstop] at hright
    exact hright
  have hstepS := q5.step (q5.event n) start
  have hstepT := q5.step (q5.event n) stop
  change q5.event n (start+1) = 1 at heRise
  change q5.event n (stop+1) = -1 at heFall
  have heqLevel : q5.ph (q5.event n) (start+1) = level := by omega
  have heqBefore : q5.ph (q5.event n) start =
      q5.ph (q5.event n) (stop+1) := by omega
  have hwidth : (∑ i ∈ Finset.Ico start stop, width n i) =
      (endpoint n (start+1) : ℤ) - endpoint n (stop+1) := by
    calc
      (∑ i ∈ Finset.Ico start stop, width n i) =
          ∑ i ∈ Finset.Ico start stop,
            ((endpoint n (i+1) : ℤ) - endpoint n (i+2)) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have hil : i < radius n := by omega
              simp [width, hil, Nat.add_assoc]
      _ = _ := q5.qe (fun i => (endpoint n (i+1) : ℤ)) start stop (by omega)
  rw [hwidth] at harea
  have hnat : p = endpoint n (start+1) - endpoint n (stop+1) := by omega
  refine ⟨start+1, stop+1, by omega, by omega, ?_, heRise, heFall, ?_, ?_, hnat⟩
  · change stop+1 ≤ radius n
    omega
  · change q5.ph (q5.event n) (start+1-1) =
      q5.ph (q5.event n) (stop+1)
    simpa using heqBefore
  · intro i hi
    have hib := Finset.mem_Ico.mp hi
    have hmem : i-1 ∈ Finset.Ico start stop := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hvi := hinside (i-1) hmem
    have hlt : i-1 < radius n := by omega
    have hid : i-1+1=i := by omega
    change level ≤ (if i-1 < radius n then
      q5.ph (q5.event n) (i-1+1)
      else q5.ph (q5.event n) (2*radius n-(i-1))) at hvi
    rw [if_pos hlt, hid] at hvi
    change q5.ph (q5.event n) (start+1) ≤
      q5.ph (q5.event n) i
    omega

theorem qv (n p start stop : ℕ) (level : ℤ)
    (hs : start < radius n)
    (ht : radius n < stop)
    (htop : stop ≤ 2*radius n) (hlevel : 0 < level)
    (hinside : ∀ i ∈ Finset.Ico start stop, level ≤ height n i)
    (hleft : start = 0 ∨ height n (start-1) < level)
    (hright : stop = 2*radius n ∨ height n stop < level)
    (harea : (p : ℤ) = (∑ i ∈ Finset.Ico start stop, width n i) - 1) :
    q7.qx n p := by
  have hsInside : level ≤ height n start :=
    hinside start (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have heRise := qc n start level hs hlevel hsInside hleft
  have hpref : q5.ph (q5.event n) start < level := by
    by_cases hs0 : start = 0
    · subst start
      simpa [q5.ph] using hlevel
    · have hp : height n (start-1) < level := by
        rcases hleft with hh | hh
        · exact (hs0 hh).elim
        · exact hh
      have hlt : start-1 < radius n := by omega
      have hid : start-1+1=start := by omega
      change (if start-1 < radius n then
        q5.ph (q5.event n) (start-1+1)
        else q5.ph (q5.event n) (2*radius n-(start-1))) < level at hp
      rw [if_pos hlt, hid] at hp
      exact hp
  have hsval : level ≤ q5.ph (q5.event n) (start+1) := by
    change level ≤ (if start < radius n then
      q5.ph (q5.event n) (start+1)
      else q5.ph (q5.event n) (2*radius n-start)) at hsInside
    rw [if_pos hs] at hsInside
    exact hsInside
  have hstep := q5.step (q5.event n) start
  change q5.event n (start+1) = 1 at heRise
  have heqLevel : q5.ph (q5.event n) (start+1) = level := by omega
  have hsym := qw n start stop level hs ht htop hinside hleft hright
  have hsum : (∑ i ∈ Finset.Ico start stop, width n i) =
      2 * ∑ i ∈ Finset.Ico start (radius n), width n i := by
    apply qm (width n) (radius n) start stop
      (by omega) (by omega) (by omega) htop hsym
    intro i hi
    exact qy n i hi
  have hhalf : (∑ i ∈ Finset.Ico start (radius n), width n i) =
      (endpoint n (start+1) : ℤ) - endpoint n (radius n+1) := by
    calc
      (∑ i ∈ Finset.Ico start (radius n), width n i) =
          ∑ i ∈ Finset.Ico start (radius n),
            ((endpoint n (i+1) : ℤ) - endpoint n (i+2)) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have hil : i < radius n := by omega
              simp [width, hil, Nat.add_assoc]
      _ = _ := q5.qe (fun i => (endpoint n (i+1) : ℤ))
        start (radius n) (by omega)
  have hzero : endpoint n (radius n+1) = 0 := by
    change (2*(n+1)+2*(q0 n+1)-1-
      (q0 n+1)*(q0 n+2))/(2*(q0 n+1)) = 0
    exact qi n
  rw [hsum, hhalf, hzero] at harea
  have hnat : p = 2 * endpoint n (start+1) - 1 := by omega
  refine ⟨start+1, by omega, ?_, heRise, ?_, hnat⟩
  · change start+1 ≤ radius n
    omega
  · intro i hi
    change i ∈ Finset.Icc (start+1) (radius n) at hi
    have hib := Finset.mem_Icc.mp hi
    have hmem : i-1 ∈ Finset.Ico start stop := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hvi := hinside (i-1) hmem
    have hlt : i-1 < radius n := by omega
    have hid : i-1+1=i := by omega
    change level ≤ (if i-1 < radius n then
      q5.ph (q5.event n) (i-1+1)
      else q5.ph (q5.event n) (2*radius n-(i-1))) at hvi
    rw [if_pos hlt, hid] at hvi
    change q5.ph (q5.event n) (start+1) ≤
      q5.ph (q5.event n) i
    omega

theorem q9 (n start stop : ℕ) (level : ℤ)
    (hst : start < stop) (htop : stop ≤ 2*radius n)
    (hinside : ∀ i ∈ Finset.Ico start stop, level ≤ height n i)
    (hright : stop = 2*radius n ∨ height n stop < level) :
    stop ≠ radius n := by
  intro heq
  have hr : 0 < radius n := by omega
  have hv := hinside (radius n-1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  have hout : height n stop < level := by
    rcases hright with hh | hh
    · omega
    · exact hh
  have hm := qO n hr
  rw [heq] at hout
  omega

theorem qt (n p : ℕ)
    (h : OMA.S_oeis_a351904.subpart n p) : q7.qh n p := by
  rcases h with ⟨level, start, stop, hlevel, hst, htop, hinside, hleft, hright, harea⟩
  have hnotmid := q9 n start stop level hst htop hinside hright
  by_cases hs : start < radius n
  · by_cases ht : stop < radius n
    · have hr : height n stop < level := by
        rcases hright with hh | hh
        · omega
        · exact hh
      have hc : ¬ (start < radius n ∧ radius n < stop) := by omega
      simp only [hc, ↓reduceIte, sub_zero] at harea
      exact Or.inl (qa n p start stop level hst ht hlevel hinside hleft hr harea)
    · have ht' : radius n < stop := by omega
      have hc : start < radius n ∧ radius n < stop := ⟨hs, ht'⟩
      simp only [if_pos hc] at harea
      exact Or.inr (qv n p start stop level hs ht' htop hlevel hinside hleft hright harea)
  · have hr : 0 < radius n := by omega
    let a := 2*radius n-stop
    let b := 2*radius n-start
    have href := qI n start stop level hst htop hinside hleft hright
    change a < b ∧ b ≤ 2*radius n ∧
      (∀ i ∈ Finset.Ico a b, level ≤ height n i) ∧
      (a = 0 ∨ height n (a-1) < level) ∧
      (b = 2*radius n ∨ height n b < level) ∧
      (∑ i ∈ Finset.Ico a b, width n i) =
        ∑ i ∈ Finset.Ico start stop, width n i at href
    rcases href with ⟨hab, hbtop, hinside', hleft', hright', hsum⟩
    have hnotmid' := q9 n a b level hab hbtop hinside' hright'
    have hb : b < radius n := by dsimp [b] at *; omega
    have hright'' : height n b < level := by
      rcases hright' with hh | hh
      · omega
      · exact hh
    have hc : ¬ (start < radius n ∧ radius n < stop) := by omega
    simp only [hc, ↓reduceIte, sub_zero] at harea
    rw [← hsum] at harea
    exact Or.inl (qa n p a b level hab hb hlevel hinside' hleft' hright'' harea)

theorem qE (p : ℕ) (hp : 2 ≤ p) :
    OMA.S_oeis_a351904.subpart (2*p-1) p := by
  let n := 2*p-1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have ho : Odd n := by
    refine ⟨p-1, ?_⟩
    dsimp [n]
    omega
  have hr : 2 ≤ radius n := q6.qR n hn
  have hs := q6.qV n hn ho
  have hf1 : q1 n 1 = n := q6.qu n
  have hparam : 2*n = 2*(2+1+2*(p-2)) := by dsimp [n]; omega
  have hf2 : q1 n 2 = p-1 := by
    have h := q4 n 2 (p-2) (by omega) hparam
    rw [h]
    omega
  change OMA.S_oeis_a351904.subpart n p
  refine ⟨1, 0, 1, by omega, by omega, by omega, ?_, Or.inl rfl, Or.inr ?_, ?_⟩
  · intro i hi
    have hv := Finset.mem_Ico.mp hi
    have : i=0 := by omega
    subst i
    change (1 : ℤ) ≤ (if 0 < radius n then q6.H n 1
      else q6.H n (2*radius n))
    rw [if_pos (by omega)]
    omega
  · change (if 1 < radius n then q6.H n 2
      else q6.H n (2*radius n-1)) < 1
    rw [if_pos (by omega)]
    omega
  · have hnc : ¬ (0 < radius n ∧ radius n < 1) := by omega
    simp only [hnc, ↓reduceIte, sub_zero, ← Finset.range_eq_Ico, Finset.sum_range_one,
      width, if_pos (show 0 < radius n by omega)]
    change (p : ℤ) = (q1 n 1 : ℤ) - q1 n 2
    rw [hf1, hf2]
    dsimp [n]
    omega

theorem qA (r : ℕ) :
    OMA.S_oeis_a351904.subpart (2^(r+1)) (2^(r+2)-1) := by
  let n := 2^(r+1)
  have hp : 2 ≤ n := by dsimp [n]; exact q3 r
  have hr : 0 < radius n := by
    have hh : 1 ≤ radius n := q6.qS n (by omega)
    omega
  have hall : ∀ i ∈ Finset.Ico 0 (2*radius n),
      (1 : ℤ) ≤ height n i := by
    intro i hi
    have hib := Finset.mem_Ico.mp hi
    by_cases hil : i < radius n
    · have hh : q5.ph (q5.event n) (i+1) = 1 := by
        dsimp [n]
        apply qk (r+1) (i+1) (by omega)
        change i+1 ≤ radius (2^(r+1))
        dsimp [n] at hil
        omega
      change (1 : ℤ) ≤ (if i < radius n then
        q5.ph (q5.event n) (i+1)
        else q5.ph (q5.event n) (2*radius n-i))
      rw [if_pos hil, hh]
    · have hh : q5.ph (q5.event n) (2*radius n-i) = 1 := by
        dsimp [n]
        apply qk (r+1) (2*radius (2^(r+1))-i) (by dsimp [n] at *; omega)
        change 2*radius (2^(r+1))-i ≤ radius (2^(r+1))
        dsimp [n] at *
        omega
      change (1 : ℤ) ≤ (if i < radius n then
        q5.ph (q5.event n) (i+1)
        else q5.ph (q5.event n) (2*radius n-i))
      rw [if_neg hil, hh]
  have hsum : (∑ i ∈ Finset.Ico 0 (2*radius n), width n i) =
      2 * ∑ i ∈ Finset.Ico 0 (radius n), width n i := by
    apply qm (width n) (radius n) 0
      (2*radius n) hr (by omega) (by omega) (by omega) (by omega)
    intro i hi
    exact qy n i hi
  have hhalf : (∑ i ∈ Finset.Ico 0 (radius n), width n i) =
      (endpoint n 1 : ℤ) - endpoint n (radius n+1) := by
    calc
      (∑ i ∈ Finset.Ico 0 (radius n), width n i) =
          ∑ i ∈ Finset.Ico 0 (radius n),
            ((endpoint n (i+1) : ℤ) - endpoint n (i+2)) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have hil : i < radius n := by omega
              simp [width, hil, Nat.add_assoc]
      _ = _ := by
        simpa using (q5.qe
          (fun i => (endpoint n (i+1) : ℤ)) 0 (radius n) (by omega))
  have hzero : endpoint n (radius n+1) = 0 := by
    change (2*(n+1)+2*(q0 n+1)-1-
      (q0 n+1)*(q0 n+2))/(2*(q0 n+1)) = 0
    exact qi n
  have hfirst : endpoint n 1 = n := q6.qu n
  have heq : 2^(r+2) = 2 * 2^(r+1) := by simp [pow_succ, Nat.add_assoc, Nat.mul_comm]
  change OMA.S_oeis_a351904.subpart n (2^(r+2)-1)
  refine ⟨1, 0, 2*radius n, by omega, by omega, by omega, hall, Or.inl rfl, Or.inl rfl, ?_⟩
  have hcross : 0 < radius n ∧ radius n < 2*radius n := by omega
  simp only [if_pos hcross]
  rw [hsum, hhalf, hzero, hfirst]
  rw [heq, Nat.cast_sub (by have := q3 r; omega)]
  push_cast
  dsimp [n]
  ring

theorem qf (p n : ℕ)
    (h : q7.leastIndex p n)
    (hw : OMA.S_oeis_a351904.subpart n p) :
    OMA.S_oeis_a351904.leastIndex p n := by
  rcases h with ⟨hp, hn, _, hmin⟩
  exact ⟨hp, hn, hw, fun m hm hmn hsub => hmin m hm hmn (qt m p hsub)⟩

theorem qK (r : ℕ) :
    OMA.S_oeis_a351904.leastIndex (2^(r+1)) (2^(r+2)-1) := by
  apply qf _ _ (qo r)
  have hp := q3 r
  have heq : 2^(r+2) = 2 * 2^(r+1) := by simp [pow_succ, Nat.add_assoc, Nat.mul_comm]
  rw [heq]
  exact qE _ hp

theorem qF (r : ℕ) :
    OMA.S_oeis_a351904.leastIndex (2^(r+2)-1) (2^(r+1)) := by
  exact qf _ _ (ql r) (qA r)

theorem OMA.solution : type_of% @OMA.S_oeis_a351904.main := by
  apply qg OMA.S_oeis_a351904.leastIndex
  intro r
  exact ⟨qK r, qF r⟩

