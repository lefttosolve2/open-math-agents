import OMAReductions.R_oeis_a179118_R1

open OMA.S_oeis_a179118

def q3 (x h y : Nat) : Prop :=
  repeatCollatz h x = y ∧ ∀ e < h, repeatCollatz e x ≠ 1

theorem qg (y : Nat) : q3 y 0 y :=
  ⟨rfl, fun e he => absurd he (Nat.not_lt_zero _)⟩

theorem qf {x h y : Nat} (hx : x ≠ 1) (H : q3 (collatzStep x) h y) :
    q3 x (h + 1) y := by
  refine ⟨H.1, fun e he => ?_⟩
  cases e with
  | zero => exact hx
  | succ e => exact H.2 e (by omega)

theorem q4 : ∀ a b x, repeatCollatz (a + b) x = repeatCollatz b (repeatCollatz a x)
  | 0, b, x => by simp [repeatCollatz]
  | a + 1, b, x => by
    rw [Nat.add_right_comm]
    exact q4 a b (collatzStep x)

theorem k5 {x a y b z : Nat} (h1 : q3 x a y) (h2 : q3 y b z) :
    q3 x (a + b) z := by
  refine ⟨by rw [q4, h1.1, h2.1], fun e he => ?_⟩
  by_cases hea : e < a
  · exact h1.2 e hea
  · obtain ⟨e', rfl⟩ : ∃ e', e = a + e' := ⟨e - a, by omega⟩
    rw [q4, h1.1]
    exact h2.2 e' (by omega)

theorem kC {x H a y : Nat} (hH : q3 x H 1) (ha : q3 x a y) :
    a ≤ H ∧ q3 y (H - a) 1 := by
  have hle : a ≤ H := by
    apply Nat.le_of_not_lt
    intro hlt
    exact ha.2 H hlt hH.1
  refine ⟨hle, ?_, fun e he => ?_⟩
  · rw [← ha.1, ← q4, Nat.add_sub_cancel' hle]
    exact hH.1
  · rw [← ha.1, ← q4]
    exact hH.2 _ (by omega)

theorem q7 {w h y : Nat} (H : q3 w h y) : q3 (2 * w) (h + 1) y := by
  apply qf (by omega)
  have : collatzStep (2 * w) = w := by
    unfold collatzStep
    rw [if_pos (by omega)]
    omega
  rw [this]; exact H

theorem qj {x h y : Nat} (h1 : x % 2 = 1) (h2 : x ≠ 1) (H : q3 (3 * x + 1) h y) :
    q3 x (h + 1) y := by
  apply qf h2
  have : collatzStep x = 3 * x + 1 := by
    unfold collatzStep
    rw [if_neg (by omega)]
  rw [this]; exact H

theorem qa (z f y : Nat) (H : q3 z f y) : ∀ v, q3 (z * 2 ^ v) (f + v) y
  | 0 => by simpa using H
  | v + 1 => by
    have e : z * 2 ^ (v + 1) = 2 * (z * 2 ^ v) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    rw [e, ← Nat.add_assoc]
    exact q7 (qa z f y H v)

theorem k6 {w h y : Nat} (hw : 1 ≤ w) (H : q3 (3 * w + 1) h y) :
    q3 (4 * w + 1) (h + 3) y := by
  have H2 := q7 (q7 H)
  have e : 2 * (2 * (3 * w + 1)) = 3 * (4 * w + 1) + 1 := by omega
  rw [e] at H2
  exact qj (by omega) (by omega) H2

theorem q5 (j h y : Nat) : ∀ k c, 1 ≤ c →
    q3 (3 ^ k * c * 2 ^ j + 1) h y → q3 (c * 4 ^ k * 2 ^ j + 1) (h + 3 * k) y
  | 0, c, _, H => by simpa using H
  | k + 1, c, hc, H => by
    have e1 : 3 ^ (k + 1) * c = 3 ^ k * (3 * c) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1] at H
    have H' := q5 j h y k (3 * c) (by omega) H
    have hw : 1 ≤ c * 4 ^ k * 2 ^ j :=
      Nat.mul_pos (Nat.mul_pos hc (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have e2 : 3 * c * 4 ^ k * 2 ^ j = 3 * (c * 4 ^ k * 2 ^ j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [e2] at H'
    have H3 := k6 hw H'
    have e3 : 4 * (c * 4 ^ k * 2 ^ j) = c * 4 ^ (k + 1) * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, ← Nat.mul_assoc c 4, Nat.mul_comm c 4,
        Nat.mul_assoc 4 c, Nat.mul_assoc 4 (c * 4 ^ k)]
    rw [e3, show h + 3 * k + 3 = h + 3 * (k + 1) by omega] at H3
    exact H3

theorem q5' (k j : Nat) : q3 (2 ^ (2 * k + j) + 1) (3 * k) (3 ^ k * 2 ^ j + 1) := by
  have H := q5 j 0 (3 ^ k * 1 * 2 ^ j + 1) k 1 (by omega) (qg _)
  rw [Nat.mul_one, Nat.one_mul, Nat.zero_add, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul,
    ← Nat.pow_add] at H
  exact H

noncomputable def qk (s : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.log2 (Nat.xor s (Nat.sub s 1))) 64 (Nat.beq s 0)

noncomputable def qi (k : Nat → Nat → Bool) (p f : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add p 1) false
    (fun q => Nat.casesOn (motive := fun _ => Bool) (Nat.add f 1) false (fun g => k q g))

noncomputable def q9 (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (qi k (Nat.shiftRight p v) (Nat.sub f v))
      (Nat.ble v f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0)

noncomputable def q8 (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (qi k (Nat.shiftRight (Nat.add (Nat.mul 3 p) 3) v) (Nat.sub (Nat.sub f v) 1))
      (Nat.ble (Nat.add v 1) f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0)

noncomputable def qh (k : Nat → Nat → Bool) (p f : Nat) (s : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add (qk s) 1) false
    (fun v => Bool.rec (motive := fun _ => Bool) (q8 k p f v) (q9 k p f v)
      (Nat.beq (Nat.mod p 2) 1))

noncomputable def q6 (t n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih p f =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (qh ih p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t)) n

theorem qd (a P : Nat) (hP : 0 < P) (h : (a + 1) % P = 0) : (a / P + 1) * P = a + 1 := by
  have h1 : (a + 1) / P * P = a + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨m, hm⟩ : ∃ m, (a + 1) / P = m := ⟨_, rfl⟩
  rw [hm] at h1
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.zero_mul] at h1; omega
    · exact h0
  have e2 : (m - 1) * P = m * P - P := Nat.sub_one_mul m P
  have e3 : P ≤ m * P := Nat.le_mul_of_pos_left P hm1
  have ea : a = (P - 1) + (m - 1) * P := by omega
  have ed : a / P = m - 1 := by
    rw [ea, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by omega)]
    omega
  rw [ed, Nat.sub_add_cancel hm1, h1]

theorem qc (k : Nat → Nat → Bool) (p f : Nat) (H : qi k p f = true) :
    k p f = true := H

theorem qn (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : q9 k p f v = true) :
    (p >>> v + 1) * 2 ^ v = p + 1 ∧ v ≤ f ∧ P (p >>> v) (f - v) := by
  unfold q9 at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble v f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (p % 2 ^ v + 1) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (qc _ _ _ H)⟩
  rw [Nat.mod_add_mod] at hm
  rw [Nat.shiftRight_eq_div_pow]
  exact qd _ _ (Nat.pow_pos (by omega)) hm

theorem qm (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : q8 k p f v = true) :
    ((3 * p + 3) >>> v + 1) * 2 ^ v = 3 * p + 4 ∧ v + 1 ≤ f ∧ P ((3 * p + 3) >>> v) (f - v - 1) := by
  unfold q8 at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble (Nat.add v 1) f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (3 * (p % 2 ^ v) + 4) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v + 1 ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (qc _ _ _ H)⟩
  have hm2 : (3 * p + 3 + 1) % 2 ^ v = 0 := by
    have e : 3 * (p % 2 ^ v) % 2 ^ v = 3 * p % 2 ^ v := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod] at hm
    rw [← hm]
  rw [Nat.shiftRight_eq_div_pow]
  exact qd _ _ (Nat.pow_pos (by omega)) hm2

theorem qb (t : Nat) : ∀ n p f, q6 t n p f = true →
    q3 (p + 1) f (t + 1)
  | 0, p, f, H => absurd H (by simp [q6])
  | n + 1, p, f, H => by
    have ih := qb t n
    change Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (qh (q6 t n) p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t) = true at H
    cases hpt : Nat.beq p t <;> rw [hpt] at H
    · cases hp0 : Nat.beq p 0 <;> rw [hp0] at H
      · have hp0' : p ≠ 0 := Nat.ne_of_beq_eq_false hp0
        generalize Bool.rec (motive := fun _ => Nat) _ _ _ = s at H
        unfold qh at H
        generalize qk s = v at H
        change Bool.rec (motive := fun _ => Bool) (q8 (q6 t n) p f v)
          (q9 (q6 t n) p f v) (Nat.beq (Nat.mod p 2) 1) = true at H
        cases hpar : Nat.beq (Nat.mod p 2) 1 <;> rw [hpar] at H
        · have hpar' : p % 2 ≠ 1 := Nat.ne_of_beq_eq_false hpar
          obtain ⟨e, hv, hP⟩ := qm _ _ ih _ _ _ H
          have := qa _ _ _ hP v
          rw [e, show 3 * p + 4 = 3 * (p + 1) + 1 by omega] at this
          have := qj (by omega) (by omega) this
          rw [show f - v - 1 + v + 1 = f by omega] at this
          exact this
        · obtain ⟨e, hv, hP⟩ := qn _ _ ih _ _ _ H
          have := qa _ _ _ hP v
          rw [e, show f - v + v = f by omega] at this
          exact this
      · exact absurd H (by simp)
    · have hx : p = t := Nat.eq_of_beq_eq_true hpt
      subst hx
      have hf : f = 0 := Nat.eq_of_beq_eq_true H
      subst hf
      exact qg _

theorem qe {x h h' : Nat} (H1 : q3 x h 1) (H2 : q3 x h' 1) : h = h' := by
  rcases Nat.lt_trichotomy h h' with hlt | heq | hgt
  · exact absurd H1.1 (H2.2 h hlt)
  · exact heq
  · exact absurd H2.1 (H1.2 h' hgt)

theorem q0 (n k j f h N : Nat) (hn : 2 * k + j = n) (hh : 3 * k + f = h)
    (hc : q6 0 N (3 ^ k * 2 ^ j) f = true) : hasHeight n h := by
  have SX := q5' k j
  rw [hn] at SX
  have PX := k5 SX (qb _ _ _ _ hc)
  rw [hh] at PX
  exact PX

theorem ql (a ha hb s H : Nat) (hs : s ≤ a) (hs2 : a + 1 ≤ s + 1030)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) (hne : hb ≠ ha + 1)
    (hr : ∀ o < 1031, hasHeight (s + o) (H + o)) : False := by
  have h1 := hr (a - s) (by omega)
  have h2 := hr (a + 1 - s) (by omega)
  rw [show s + (a - s) = a by omega] at h1
  rw [show s + (a + 1 - s) = a + 1 by omega] at h2
  have u1 := qe hA h1
  have u2 := qe hB h2
  omega

def q2 (c : Nat) : Prop :=
  ∀ s, s ≤ c → ∀ H, (∀ o < 1031, hasHeight (s + o) (H + o)) → False

theorem kB (a ha hb : Nat) (hle : a ≤ 1029) (hne : hb ≠ ha + 1)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) : q2 a :=
  fun s hs H hr => ql a ha hb s H hs (by omega) hA hB hne hr

theorem q1 (a a' ha hb : Nat) (hgap : a ≤ a' + 1030) (hne : hb ≠ ha + 1)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) (hG : q2 a') : q2 a := by
  intro s hs H hr
  by_cases h : s ≤ a'
  · exact hG s h H hr
  · exact ql a ha hb s H hs (by omega) hA hB hne hr

def kA : hasHeight 346 2210 :=
  q0 346 173 0 1691 2210 1692 rfl rfl (by decide +kernel)

def kz : hasHeight 347 2229 :=
  q0 347 173 1 1710 2229 1711 rfl rfl (by decide +kernel)

def kx : hasHeight 1342 9614 :=
  q0 1342 671 0 7601 9614 7602 rfl rfl (by decide +kernel)

def kw : hasHeight 1343 9827 :=
  q0 1343 671 1 7814 9827 7815 rfl rfl (by decide +kernel)

def kv : hasHeight 2355 16937 :=
  q0 2355 1177 1 13406 16937 13407 rfl rfl (by decide +kernel)

def ku : hasHeight 2356 16633 :=
  q0 2356 1178 0 13099 16633 13100 rfl rfl (by decide +kernel)

def kt : hasHeight 3380 24913 :=
  q0 3380 1690 0 19843 24913 19844 rfl rfl (by decide +kernel)

def ks : hasHeight 3381 24216 :=
  q0 3381 1690 1 19146 24216 19147 rfl rfl (by decide +kernel)

def kr : hasHeight 4410 32028 :=
  q0 4410 2205 0 25413 32028 25414 rfl rfl (by decide +kernel)

def kq : hasHeight 4411 32864 :=
  q0 4411 2205 1 26249 32864 26250 rfl rfl (by decide +kernel)

def kp : hasHeight 5434 37555 :=
  q0 5434 2717 0 29404 37555 29405 rfl rfl (by decide +kernel)

def ko : hasHeight 5435 38339 :=
  q0 5435 2717 1 30188 38339 30189 rfl rfl (by decide +kernel)

def kn : hasHeight 6338 46568 :=
  q0 6338 3169 0 37061 46568 37062 rfl rfl (by decide +kernel)

def km : hasHeight 6339 46600 :=
  q0 6339 3169 1 37093 46600 37094 rfl rfl (by decide +kernel)

def kl : hasHeight 7314 51649 :=
  q0 7314 3657 0 40678 51649 40679 rfl rfl (by decide +kernel)

def kk : hasHeight 7315 54359 :=
  q0 7315 3657 1 43388 54359 43389 rfl rfl (by decide +kernel)

def kj : hasHeight 8210 59377 :=
  q0 8210 4105 0 47062 59377 47063 rfl rfl (by decide +kernel)

def ki : hasHeight 8211 59864 :=
  q0 8211 4105 1 47549 59864 47550 rfl rfl (by decide +kernel)

def kh : hasHeight 9162 65455 :=
  q0 9162 4581 0 51712 65455 51713 rfl rfl (by decide +kernel)

def kg : hasHeight 9163 64802 :=
  q0 9163 4581 1 51059 64802 51060 rfl rfl (by decide +kernel)

def k4 : hasHeight 10148 72526 :=
  q0 10148 5074 0 57304 72526 57305 rfl rfl (by decide +kernel)

def k3 : hasHeight 10149 76120 :=
  q0 10149 5074 1 60898 76120 60899 rfl rfl (by decide +kernel)

def k2 : hasHeight 11092 79193 :=
  q0 11092 5546 0 62555 79193 62556 rfl rfl (by decide +kernel)

def k1 : hasHeight 11093 81952 :=
  q0 11093 5546 1 65314 81952 65315 rfl rfl (by decide +kernel)

def k0 : hasHeight 11906 83582 :=
  q0 11906 5953 0 65723 83582 65724 rfl rfl (by decide +kernel)

def zZ : hasHeight 11907 86256 :=
  q0 11907 5953 1 68397 86256 68398 rfl rfl (by decide +kernel)

def zY : hasHeight 12858 92899 :=
  q0 12858 6429 0 73612 92899 73613 rfl rfl (by decide +kernel)

def zX : hasHeight 12859 94544 :=
  q0 12859 6429 1 75257 94544 75258 rfl rfl (by decide +kernel)

def zW : hasHeight 13750 99806 :=
  q0 13750 6875 0 79181 99806 79182 rfl rfl (by decide +kernel)

def zV : hasHeight 13751 101526 :=
  q0 13751 6875 1 80901 101526 80902 rfl rfl (by decide +kernel)

def zU : hasHeight 14587 103360 :=
  q0 14587 7293 1 81481 103360 81482 rfl rfl (by decide +kernel)

def zT : hasHeight 14588 105284 :=
  q0 14588 7294 0 83402 105284 83403 rfl rfl (by decide +kernel)

def zS : hasHeight 15552 114706 :=
  q0 15552 7776 0 91378 114706 91379 rfl rfl (by decide +kernel)

def zR : hasHeight 15553 111569 :=
  q0 15553 7776 1 88241 111569 88242 rfl rfl (by decide +kernel)

def zQ : hasHeight 16571 115725 :=
  q0 16571 8285 1 90870 115725 90871 rfl rfl (by decide +kernel)

def zP : hasHeight 16572 121956 :=
  q0 16572 8286 0 97098 121956 97099 rfl rfl (by decide +kernel)

def zO : hasHeight 17094 122478 :=
  q0 17094 8547 0 96837 122478 96838 rfl rfl (by decide +kernel)

def zN : hasHeight 17095 124821 :=
  q0 17095 8547 1 99180 124821 99181 rfl rfl (by decide +kernel)

def zM : hasHeight 17694 125420 :=
  q0 17694 8847 0 98879 125420 98880 rfl rfl (by decide +kernel)

def zL : hasHeight 17695 129456 :=
  q0 17695 8847 1 102915 129456 102916 rfl rfl (by decide +kernel)

def zK : hasHeight 18682 138601 :=
  q0 18682 9341 0 110578 138601 110579 rfl rfl (by decide +kernel)

def zJ : hasHeight 18683 133042 :=
  q0 18683 9341 1 105019 133042 105020 rfl rfl (by decide +kernel)

def zI : hasHeight 19670 141590 :=
  q0 19670 9835 0 112085 141590 112086 rfl rfl (by decide +kernel)

def zH : hasHeight 19671 144075 :=
  q0 19671 9835 1 114570 144075 114571 rfl rfl (by decide +kernel)

def zG : hasHeight 20690 148116 :=
  q0 20690 10345 0 117081 148116 117082 rfl rfl (by decide +kernel)

def zF : hasHeight 20691 154644 :=
  q0 20691 10345 1 123609 154644 123610 rfl rfl (by decide +kernel)

def zE : hasHeight 21260 151912 :=
  q0 21260 10630 0 120022 151912 120023 rfl rfl (by decide +kernel)

def zD : hasHeight 21261 155214 :=
  q0 21261 10630 1 123324 155214 123325 rfl rfl (by decide +kernel)

def zC : hasHeight 22283 159475 :=
  q0 22283 11141 1 126052 159475 126053 rfl rfl (by decide +kernel)

def zB : hasHeight 22284 164576 :=
  q0 22284 11142 0 131150 164576 131151 rfl rfl (by decide +kernel)

def zA : hasHeight 23276 169050 :=
  q0 23276 11638 0 134136 169050 134137 rfl rfl (by decide +kernel)

def zz : hasHeight 23277 170315 :=
  q0 23277 11638 1 135401 170315 135402 rfl rfl (by decide +kernel)

def zy : hasHeight 24006 172060 :=
  q0 24006 12003 0 136051 172060 136052 rfl rfl (by decide +kernel)

def zx : hasHeight 24007 174483 :=
  q0 24007 12003 1 138474 174483 138475 rfl rfl (by decide +kernel)

def zw : hasHeight 24740 175216 :=
  q0 24740 12370 0 138106 175216 138107 rfl rfl (by decide +kernel)

def zv : hasHeight 24741 178306 :=
  q0 24741 12370 1 141196 178306 141197 rfl rfl (by decide +kernel)

def zu : hasHeight 25510 183299 :=
  q0 25510 12755 0 145034 183299 145035 rfl rfl (by decide +kernel)

def zt : hasHeight 25511 185311 :=
  q0 25511 12755 1 147046 185311 147047 rfl rfl (by decide +kernel)

def zs : hasHeight 26251 192878 :=
  q0 26251 13125 1 153503 192878 153504 rfl rfl (by decide +kernel)

def zr : hasHeight 26252 188849 :=
  q0 26252 13126 0 149471 188849 149472 rfl rfl (by decide +kernel)

def zq : hasHeight 27278 196694 :=
  q0 27278 13639 0 155777 196694 155778 rfl rfl (by decide +kernel)

def zp : hasHeight 27279 198900 :=
  q0 27279 13639 1 157983 198900 157984 rfl rfl (by decide +kernel)

def zo : hasHeight 28150 199771 :=
  q0 28150 14075 0 157546 199771 157547 rfl rfl (by decide +kernel)

def zn : hasHeight 28151 201385 :=
  q0 28151 14075 1 159160 201385 159161 rfl rfl (by decide +kernel)

def zm : hasHeight 28811 208598 :=
  q0 28811 14405 1 165383 208598 165384 rfl rfl (by decide +kernel)

def zl : hasHeight 28812 202046 :=
  q0 28812 14406 0 158828 202046 158829 rfl rfl (by decide +kernel)

def zk : hasHeight 29838 215785 :=
  q0 29838 14919 0 171028 215785 171029 rfl rfl (by decide +kernel)

def zj : hasHeight 29839 215897 :=
  q0 29839 14919 1 171140 215897 171141 rfl rfl (by decide +kernel)

def zi : hasHeight 30690 216748 :=
  q0 30690 15345 0 170713 216748 170714 rfl rfl (by decide +kernel)

def zh : hasHeight 30691 222878 :=
  q0 30691 15345 1 176843 222878 176844 rfl rfl (by decide +kernel)

def zg : hasHeight 31252 223439 :=
  q0 31252 15626 0 176561 223439 176562 rfl rfl (by decide +kernel)

def zf : hasHeight 31253 232322 :=
  q0 31253 15626 1 185444 232322 185445 rfl rfl (by decide +kernel)

def ze : hasHeight 32232 234808 :=
  q0 32232 16116 0 186460 234808 186461 rfl rfl (by decide +kernel)

def zd : hasHeight 32233 233302 :=
  q0 32233 16116 1 184954 233302 184955 rfl rfl (by decide +kernel)

def zc : hasHeight 33236 237880 :=
  q0 33236 16618 0 188026 237880 188027 rfl rfl (by decide +kernel)

def zb : hasHeight 33237 244868 :=
  q0 33237 16618 1 195014 244868 195015 rfl rfl (by decide +kernel)

def za : hasHeight 34266 245897 :=
  q0 34266 17133 0 194498 245897 194499 rfl rfl (by decide +kernel)

def z9 : hasHeight 34267 250365 :=
  q0 34267 17133 1 198966 250365 198967 rfl rfl (by decide +kernel)

def z8 : hasHeight 34740 250838 :=
  q0 34740 17370 0 198728 250838 198729 rfl rfl (by decide +kernel)

def z7 : hasHeight 34741 251374 :=
  q0 34741 17370 1 199264 251374 199265 rfl rfl (by decide +kernel)

def z6 : hasHeight 35516 256122 :=
  q0 35516 17758 0 202848 256122 202849 rfl rfl (by decide +kernel)

def z5 : hasHeight 35517 257824 :=
  q0 35517 17758 1 204550 257824 204551 rfl rfl (by decide +kernel)

def z4 : hasHeight 36530 261970 :=
  q0 36530 18265 0 207175 261970 207176 rfl rfl (by decide +kernel)

def z3 : hasHeight 36531 269819 :=
  q0 36531 18265 1 215024 269819 215025 rfl rfl (by decide +kernel)

def z2 : hasHeight 37156 270444 :=
  q0 37156 18578 0 214710 270444 214711 rfl rfl (by decide +kernel)

def z1 : hasHeight 37157 271815 :=
  q0 37157 18578 1 216081 271815 216082 rfl rfl (by decide +kernel)

def z0 : hasHeight 37942 274275 :=
  q0 37942 18971 0 217362 274275 217363 rfl rfl (by decide +kernel)

def qZ : hasHeight 37943 272601 :=
  q0 37943 18971 1 215688 272601 215689 rfl rfl (by decide +kernel)

def qY : hasHeight 38972 280780 :=
  q0 38972 19486 0 222322 280780 222323 rfl rfl (by decide +kernel)

def qX : hasHeight 38973 284896 :=
  q0 38973 19486 1 226438 284896 226439 rfl rfl (by decide +kernel)

def ky : q2 346 :=
  kB 346 2210 2229 (by decide) (by decide) kA kz

def kf : q2 1342 :=
  q1 1342 346 9614 9827 (by decide) (by decide) kx kw
    ky

def ke : q2 2355 :=
  q1 2355 1342 16937 16633 (by decide) (by decide) kv ku
    kf

def kd : q2 3380 :=
  q1 3380 2355 24913 24216 (by decide) (by decide) kt ks
    ke

def kc : q2 4410 :=
  q1 4410 3380 32028 32864 (by decide) (by decide) kr kq
    kd

def kb : q2 5434 :=
  q1 5434 4410 37555 38339 (by decide) (by decide) kp ko
    kc

def ka : q2 6338 :=
  q1 6338 5434 46568 46600 (by decide) (by decide) kn km
    kb

def k9 : q2 7314 :=
  q1 7314 6338 51649 54359 (by decide) (by decide) kl kk
    ka

def k8 : q2 8210 :=
  q1 8210 7314 59377 59864 (by decide) (by decide) kj ki
    k9

def k7 : q2 9162 :=
  q1 9162 8210 65455 64802 (by decide) (by decide) kh kg
    k8

def qW : q2 10148 :=
  q1 10148 9162 72526 76120 (by decide) (by decide) k4 k3
    k7

def qV : q2 11092 :=
  q1 11092 10148 79193 81952 (by decide) (by decide) k2 k1
    qW

def qU : q2 11906 :=
  q1 11906 11092 83582 86256 (by decide) (by decide) k0 zZ
    qV

def qT : q2 12858 :=
  q1 12858 11906 92899 94544 (by decide) (by decide) zY zX
    qU

def qS : q2 13750 :=
  q1 13750 12858 99806 101526 (by decide) (by decide) zW zV
    qT

def qR : q2 14587 :=
  q1 14587 13750 103360 105284 (by decide) (by decide) zU zT
    qS

def qQ : q2 15552 :=
  q1 15552 14587 114706 111569 (by decide) (by decide) zS zR
    qR

def qP : q2 16571 :=
  q1 16571 15552 115725 121956 (by decide) (by decide) zQ zP
    qQ

def qO : q2 17094 :=
  q1 17094 16571 122478 124821 (by decide) (by decide) zO zN
    qP

def qN : q2 17694 :=
  q1 17694 17094 125420 129456 (by decide) (by decide) zM zL
    qO

def qM : q2 18682 :=
  q1 18682 17694 138601 133042 (by decide) (by decide) zK zJ
    qN

def qL : q2 19670 :=
  q1 19670 18682 141590 144075 (by decide) (by decide) zI zH
    qM

def qK : q2 20690 :=
  q1 20690 19670 148116 154644 (by decide) (by decide) zG zF
    qL

def qJ : q2 21260 :=
  q1 21260 20690 151912 155214 (by decide) (by decide) zE zD
    qK

def qI : q2 22283 :=
  q1 22283 21260 159475 164576 (by decide) (by decide) zC zB
    qJ

def qH : q2 23276 :=
  q1 23276 22283 169050 170315 (by decide) (by decide) zA zz
    qI

def qG : q2 24006 :=
  q1 24006 23276 172060 174483 (by decide) (by decide) zy zx
    qH

def qF : q2 24740 :=
  q1 24740 24006 175216 178306 (by decide) (by decide) zw zv
    qG

def qE : q2 25510 :=
  q1 25510 24740 183299 185311 (by decide) (by decide) zu zt
    qF

def qD : q2 26251 :=
  q1 26251 25510 192878 188849 (by decide) (by decide) zs zr
    qE

def qC : q2 27278 :=
  q1 27278 26251 196694 198900 (by decide) (by decide) zq zp
    qD

def qB : q2 28150 :=
  q1 28150 27278 199771 201385 (by decide) (by decide) zo zn
    qC

def qA : q2 28811 :=
  q1 28811 28150 208598 202046 (by decide) (by decide) zm zl
    qB

def qz : q2 29838 :=
  q1 29838 28811 215785 215897 (by decide) (by decide) zk zj
    qA

def qy : q2 30690 :=
  q1 30690 29838 216748 222878 (by decide) (by decide) zi zh
    qz

def qx : q2 31252 :=
  q1 31252 30690 223439 232322 (by decide) (by decide) zg zf
    qy

def qw : q2 32232 :=
  q1 32232 31252 234808 233302 (by decide) (by decide) ze zd
    qx

def qv : q2 33236 :=
  q1 33236 32232 237880 244868 (by decide) (by decide) zc zb
    qw

def qu : q2 34266 :=
  q1 34266 33236 245897 250365 (by decide) (by decide) za z9
    qv

def qt : q2 34740 :=
  q1 34740 34266 250838 251374 (by decide) (by decide) z8 z7
    qu

def qs : q2 35516 :=
  q1 35516 34740 256122 257824 (by decide) (by decide) z6 z5
    qt

def qr : q2 36530 :=
  q1 36530 35516 261970 269819 (by decide) (by decide) z4 z3
    qs

def qq : q2 37156 :=
  q1 37156 36530 270444 271815 (by decide) (by decide) z2 z1
    qr

def qp : q2 37942 :=
  q1 37942 37156 274275 272601 (by decide) (by decide) z0 qZ
    qq

def qo : q2 38972 :=
  q1 38972 37942 280780 284896 (by decide) (by decide) qY qX
    qp

theorem OMA.solution : OMA.R_oeis_a179118_R1.H3 := by
  intro s L H hrun
  obtain ⟨_, hle, hr⟩ := hrun
  apply Nat.le_of_not_lt
  intro hgt
  exact qo s (by omega) H (fun o ho => hr o (by omega))
