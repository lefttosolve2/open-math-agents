import OMAReductions.R_oeis_a308394_R1_H1_R2

/-!
For every odd c, the only solution of q^b = c^2 + 2^a with q = c^2 + 2
and a,b at least two is (q,a,b) = (3,3,2). No primality test is needed.
-/

private theorem odd_square_form {x : ℕ} (h : Odd x) :
    ∃ m : ℕ, x^2 = 4*m + 1 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t*t+t, by ring⟩

private theorem odd_factor {d a : ℕ} (ho : Odd d) (hd : d ∣ 2^a) : d = 1 :=
  ((Nat.coprime_two_right.mpr ho).pow_right a).eq_one_of_dvd hd

/-- The two odd square roots in a power-of-two gap are consecutive odd numbers. -/
private theorem two_gap {x c a : ℕ} (hx : Odd x) (hc : Odd c)
    (hg : x^2 = c^2 + 2^a) : x = c + 2 := by
  have hl : c < x := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 2
    have hp : 0 < 2^a := by positivity
    omega
  obtain ⟨d, hd, he⟩ : ∃ d : ℕ, 0 < d ∧ x = c + 2*d := by
    rw [Nat.odd_iff] at hc hx
    exact ⟨(x-c)/2, by omega, by omega⟩
  have hf : 2^a = 4*d*(c+d) := by
    rw [he] at hg
    nlinarith
  have hdo : Odd d := by
    by_contra hn
    have hcd : Odd (c+d) := hc.add_even (Nat.not_odd_iff_even.mp hn)
    have hone := odd_factor hcd (show c+d ∣ 2^a from ⟨4*d, by rw [hf, mul_comm]⟩)
    rw [Nat.odd_iff] at hc
    omega
  have hd1 := odd_factor hdo (show d ∣ 2^a from ⟨4*(c+d), by rw [hf]; ring⟩)
  omega

private theorem classify {q c a b : ℕ} (hc : Odd c) (hq : q = c^2 + 2)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : q^b = c^2 + 2^a) :
    q = 3 ∧ a = 3 ∧ b = 2 := by
  have hqo : Odd q := by rw [hq]; exact (hc.pow (n := 2)).add_even (by decide)
  obtain ⟨u, hu⟩ := odd_square_form hc
  have he : Even b := by
    by_contra hn
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    obtain ⟨v, hv⟩ := odd_square_form (hqo.pow (n := k))
    obtain ⟨w, hw⟩ : 4 ∣ 2^a := pow_dvd_pow 2 ha
    rw [hk, pow_succ, mul_comm 2 k, pow_mul, hv, hw, hq, hu] at hg
    have hm : (4*v+1)*(4*u+1+2) = 4*(4*v*u+3*v+u)+3 := by ring
    omega
  obtain ⟨k, hk⟩ := he
  have hx : (q^k)^2 = c^2 + 2^a := by rwa [hk, pow_add, ← sq] at hg
  have hgap := two_gap (hqo.pow (n := k)) hc hx
  have hle : q ≤ q^k := by
    simpa using (Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ k by omega))
  have hc1 : c = 1 := by nlinarith
  have hq3 : q = 3 := by omega
  have hx3 : q^k = 3 := by omega
  rw [hx3, hc1] at hx
  refine ⟨hq3, Nat.pow_right_injective (by decide : 2 ≤ 2) ?_,
    Nat.pow_right_injective (show 2 ≤ q by omega) ?_⟩
  · norm_num at hx ⊢
    omega
  · change q^b = q^2
    rw [hk, pow_add, hx3, hq3]
    norm_num

theorem OMA.solution : OMA.R_oeis_a308394_R1_H1_R2.H2 := by
  intro q r s h c _ hq8 hq hh hr hs hrq hsq
  have hc : Odd c := by
    apply (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [Nat.odd_iff]
    omega
  have hg : q^(s+1) = c^2 + 2^(r+1) := by
    rw [pow_succ, hsq, pow_succ 2 r, hrq]
    nlinarith
  obtain ⟨hq3, hr3, hs2⟩ := classify hc hq (by omega) (by omega) hg
  rw [show s = 1 by omega, pow_one] at hsq
  omega
