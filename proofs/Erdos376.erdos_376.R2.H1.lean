import OMAReductions.R_Erdos376_erdos_376_R2

/-! Intersecting finite digit intervals for two odd bases. -/

namespace OMA.TwoBases

private def Safe (p i a : ℕ) : Prop :=
  p ^ i ∣ a ∧ ∀ n : ℕ, a ≤ n → n ≤ a + p ^ i / 2 →
    ∀ t : ℕ, i < t → 2 * (n % p ^ t) < p ^ t

private theorem rem_bound {a d n : ℕ} (hd : d ∣ a) (hl : a ≤ n)
    (hr : n ≤ a + d / 2) (ho : Odd d) : 2 * (n % d) < d := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨u, hu⟩ := ho
  have h : n - d * k < d := by omega
  calc
    2 * (n % d) = 2 * ((n - d * k + d * k) % d) := by rw [Nat.sub_add_cancel hl]
    _ < d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]; omega

-- Choose the last child starting at or before the other interval's right endpoint.
private theorem split_interval (p d a b B : ℕ) (hp : Odd p) (hd : Odd d)
    (hsize : d ≤ B) (hl : a ≤ b + B / 2) (hr : b ≤ a + d * p / 2) :
    ∃ k : ℕ, a + d*k + d/2 ≤ a + d*p/2 ∧
      a + d*k ≤ b + B/2 ∧ b ≤ a + d*k + d/2 := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hd
  have he : d*p = 2*(d*u) + d := by rw [hu]; ring
  let x := b + B/2 - a
  have hx : a + x = b + B/2 := Nat.add_sub_of_le hl
  by_cases h : d*u ≤ x
  · exact ⟨u, by omega, by omega, by omega⟩
  · have hm := Nat.mul_div_le x d
    have hn := Nat.div_add_mod x d
    have ht := Nat.mod_lt x (show 0 < d by omega)
    exact ⟨x/d, by omega, by omega, by omega⟩

private theorem refine_left {p i a b B : ℕ} (hp : Odd p)
    (ha : Safe p (i+1) a) (hsize : p^i ≤ B)
    (hl : a ≤ b + B/2) (hr : b ≤ a + p^(i+1)/2) :
    ∃ c : ℕ, a ≤ c ∧ Safe p i c ∧ c ≤ b + B/2 ∧ b ≤ c + p^i/2 := by
  rw [pow_succ] at hr
  obtain ⟨k, hk, h₁, h₂⟩ := split_interval p _ a b B hp hp.pow hsize hl hr
  refine ⟨_, Nat.le_add_right a (p^i*k), ⟨?_, ?_⟩, h₁, h₂⟩
  · exact dvd_add (dvd_trans (pow_dvd_pow p (Nat.le_succ i)) ha.1) (dvd_mul_right _ _)
  · intro n hn hn' t ht
    have hna : a ≤ n := by omega
    rw [← pow_succ] at hk
    have hnr := hn'.trans hk
    by_cases h : t = i+1
    · subst t
      exact rem_bound ha.1 hna hnr hp.pow
    · exact ha.2 n hna hnr t (by omega)

private def Good (p n : ℕ) : Prop := ∀ t : ℕ, 2 * (n % p^t) < p^t

private theorem meet {p q i j a b : ℕ} (hp : Odd p) (hq : Odd q)
    (ha : Safe p i a) (hb : Safe q j b)
    (hs : p^i ≤ q^j*p) (ht : q^j ≤ p^i*q)
    (hl : a ≤ b + q^j/2) (hr : b ≤ a + p^i/2) :
    ∃ n : ℕ, a ≤ n ∧ b ≤ n ∧ Good p n ∧ Good q n := by
  by_cases h : p^i ≤ 1 ∧ q^j ≤ 1
  · have hab : b = a := by omega
    subst b
    refine ⟨a, le_rfl, le_rfl, ?_, ?_⟩
    · intro t
      by_cases ht' : i < t
      · exact ha.2 a le_rfl (by omega) t ht'
      · have hd := dvd_trans (pow_dvd_pow p (le_of_not_gt ht')) ha.1
        rw [Nat.mod_eq_zero_of_dvd hd]
        exact (show Odd (_ ^ t) from hp.pow).pos
    · intro t
      by_cases ht' : j < t
      · exact hb.2 a le_rfl (by omega) t ht'
      · have hd := dvd_trans (pow_dvd_pow q (le_of_not_gt ht')) hb.1
        rw [Nat.mod_eq_zero_of_dvd hd]
        exact (show Odd (_ ^ t) from hq.pow).pos
  by_cases hspl : ∃ k, i = k+1 ∧ q^j ≤ p^k*q
  · obtain ⟨k, rfl, hk⟩ := hspl
    rw [pow_succ] at hs
    have hsmall := Nat.le_of_mul_le_mul_right hs hp.pos
    obtain ⟨c, hac, hc, l, r⟩ := refine_left hp ha hsmall hl hr
    obtain ⟨n, cn, bn, hn⟩ := meet hp hq hc hb
      (hsmall.trans (Nat.le_mul_of_pos_right _ hp.pos)) hk l r
    exact ⟨n, hac.trans cn, bn, hn⟩
  · cases j with
    | zero =>
      cases i with
      | zero => simp at h
      | succ i =>
        exact (hspl ⟨i, rfl, by rw [pow_zero]; exact Nat.mul_pos (pow_pos hp.pos _) hq.pos⟩).elim
    | succ j =>
      rw [pow_succ] at ht
      have hsmall := Nat.le_of_mul_le_mul_right ht hq.pos
      have hk : p^i ≤ q^j*p := by
        cases i with
        | zero => rw [pow_zero]; exact Nat.mul_pos (pow_pos hq.pos _) hp.pos
        | succ i =>
          rw [pow_succ]
          apply Nat.mul_le_mul_right
          by_contra! hh
          exact hspl ⟨i, rfl, by rw [pow_succ]; exact Nat.mul_le_mul_right _ hh.le⟩
      obtain ⟨c, hbc, hc, l, r⟩ := refine_left hq hb hsmall hr hl
      obtain ⟨n, an, cn, hn⟩ := meet hp hq ha hc hk
        (hsmall.trans (Nat.le_mul_of_pos_right _ hq.pos)) r l
      exact ⟨n, an, hbc.trans cn, hn⟩
termination_by i+j

private theorem cop {p n : ℕ} (hp : p.Prime) (hn : Good p n) :
    n.centralBinom.Coprime p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd,
    dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne', not_not,
    Nat.centralBinom, two_mul, padicValNat_choose' (Nat.lt_succ_self (Nat.log p (n+n)))]
  apply Finset.card_eq_zero.mpr
  ext t
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  have := hn t
  omega

private theorem start {p q i j : ℕ} (hp : Odd p) (hq : Odd q) (hp3 : 3 ≤ p)
    (h₁ : q^j ≤ p^i) (h₂ : 2*p^i < q^(j+1)) :
    ∃ n : ℕ, p^i ≤ n ∧ Good p n ∧ Good q n := by
  have ha : Safe p i (p^i) := by
    refine ⟨dvd_refl _, ?_⟩
    intro n _ hn t ht
    have h := Nat.pow_le_pow_right hp.pos ht
    change p^(i+1) ≤ p^t at h
    rw [pow_succ] at h
    have := Nat.mul_le_mul_left (p^i) hp3
    obtain ⟨u, hu⟩ := (show Odd (p^i) from hp.pow)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)) (by omega)
  have hb : Safe q (j+1) 0 := by
    refine ⟨dvd_zero _, ?_⟩
    intro n _ hn t ht
    have h := Nat.pow_le_pow_right hq.pos ht.le
    have ho : Odd (q^(j+1)) := hq.pow
    obtain ⟨u, hu⟩ := ho
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)) (by omega)
  obtain ⟨n, hn, _, hg⟩ := meet hp hq ha hb
    (le_trans (by omega : p^i ≤ q^(j+1)) (Nat.le_mul_of_pos_right _ hp.pos))
    (by rw [pow_succ]; exact Nat.mul_le_mul_right _ h₁) (by omega) (by omega)
  exact ⟨n, hn, hg⟩

private theorem large {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hle : q ≤ p) (m : ℕ) :
    ∃ n : ℕ, m < n ∧ Good p n ∧ Good q n := by
  have hm := lt_of_lt_of_le (Nat.lt_two_pow_self (n := m))
    (Nat.pow_le_pow_left (show 2 ≤ p by omega) m)
  have hA := Nat.mul_le_mul_left (p^m) hp3
  by_cases he : p = q
  · subst q
    obtain ⟨n, hn, hg⟩ := start hp hp hp3 (le_refl (p^m))
      (by rw [pow_succ]; omega)
    exact ⟨n, hm.trans_le hn, hg⟩
  have hp5 : 5 ≤ p := by
    obtain ⟨u, hu⟩ := hp
    omega
  let j := Nat.log q (p^m)
  have hj : q^j ≤ p^m := Nat.pow_log_le_self _ (by omega)
  have hk : p^m < q^(j+1) := Nat.lt_pow_succ_log_self (by omega) _
  by_cases h : 2*p^m < q^(j+1)
  · obtain ⟨n, hn, hg⟩ := start hp hq hp3 hj h
    exact ⟨n, hm.trans_le hn, hg⟩
  · have := Nat.mul_le_mul_left (p^m) hp5
    obtain ⟨n, hn, hq', hp'⟩ := start hq hp hq3 hk.le
      (by rw [pow_succ p]; omega)
    exact ⟨n, by omega, hp', hq'⟩

end OMA.TwoBases

open OMA.TwoBases in
theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H1 := by
  intro p q pp op pq oq
  have hp : 3 ≤ p := by
    have := pp.two_le
    obtain ⟨k, hk⟩ := op
    omega
  have hq : 3 ≤ q := by
    have := pq.two_le
    obtain ⟨k, hk⟩ := oq
    omega
  apply Set.infinite_of_forall_exists_gt
  intro m
  rcases le_total q p with h | h
  · obtain ⟨n, hn, a, b⟩ := large op oq hp hq h m
    exact ⟨n, Nat.coprime_mul_iff_right.mpr ⟨cop pp a, cop pq b⟩, hn⟩
  · obtain ⟨n, hn, b, a⟩ := large oq op hq hp h m
    exact ⟨n, Nat.coprime_mul_iff_right.mpr ⟨cop pp a, cop pq b⟩, hn⟩
