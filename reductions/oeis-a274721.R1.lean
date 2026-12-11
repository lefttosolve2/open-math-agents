import OMAStatements.S_oeis_a274721

/-!
# Two prime-power bounds for A274721

Robert Israel observed that only 5, 13 and 17 can attain the maximal exponent below
5^n. The two roots of minus one modulo 5^n are complementary. At least one of them
has exact valuation n, so excluding earlier roots at 13 and 17 gives the conjecture.
Source https://oeis.org/A274721

The theorem verified_prefix establishes the conjecture through exponent 65536.
A root R modulo p^65536 certifies a band from l through h when both roots modulo
p^l are at least 5^h. The certificate uses 22 bands for 13 and 18 bands for 17.
The lifting polynomial x*(x^2+3)/2 doubles the known modulus exponent. All
divisibilities, inequalities and interval covers are checked by the kernel.
-/

namespace OMA.R_oeis_a274721_R1

open OMA.S_oeis_a274721

private lemma root_exists (n : ℕ) : ∃ k : ℕ, 5 ^ n ∣ k ^ 2 + 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide)
    (by decide) (by decide) ((by decide : Odd 5).pow (n := n))
  simp only [one_pow, show 4 + 1 = 5 by rfl, padicValNat_self, padicValNat.prime_pow] at h
  refine ⟨2 ^ 5 ^ n, ?_⟩
  have he : (2 ^ 5 ^ n : ℕ) ^ 2 = 4 ^ 5 ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  rw [he, (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_def _ (by decide), h]
  omega

private lemma first_root (n : ℕ) : 5 ^ n ∣ A034939 n ^ 2 + 1 ∧ A034939 n < 5 ^ n := by
  obtain ⟨x, hx⟩ := root_exists n
  have hmod := ((Nat.mod_modEq x (5 ^ n)).pow 2).add_right 1
  have hx' := (hmod.dvd_iff (dvd_refl _)).2 hx
  let S := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}
  have hS : S.Nonempty := ⟨_, hx⟩
  exact ⟨Nat.sInf_mem hS, (Nat.sInf_le (s := S) hx').trans_lt (Nat.mod_lt _ (by positivity))⟩

private lemma not_five (n x : ℕ) (hn : 0 < n) (hx : 5 ^ n ∣ x ^ 2 + 1) : ¬5 ∣ x := by
  have hd : 5 ∣ x ^ 2 + 1 := (dvd_pow_self 5 hn.ne').trans hx
  rintro ⟨t, rfl⟩
  ring_nf at hd
  omega

private lemma other_root (n x : ℕ) (hx : x ≤ 5 ^ n) (hr : 5 ^ n ∣ x ^ 2 + 1) :
    5 ^ n ∣ (5 ^ n - x) ^ 2 + 1 := by
  rw [← Nat.modEq_zero_iff_dvd, Nat.modEq_iff_dvd] at hr ⊢
  push_cast [Nat.cast_sub hx] at hr ⊢
  have hp : (5 : ℤ) ^ n ∣ (5 : ℤ) ^ n * (2 * x - (5 : ℤ) ^ n) := dvd_mul_right _ _
  have he : -(((5 : ℤ)^n - (x : ℤ))^2 + 1) =
      -((x : ℤ)^2+1) + (5 : ℤ)^n * (2*(x : ℤ)-(5 : ℤ)^n) := by ring
  simpa only [zero_sub, he] using dvd_add hr hp

private lemma roots_compare (p n r x : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 0 < n) (hxr : r ≤ x) (hr : p ^ n ∣ r ^ 2 + 1) (hx : p ^ n ∣ x ^ 2 + 1)
    (hxb : x < p ^ n) : x = r ∨ x = p ^ n - r := by
  have heq : r ^ 2 + 1 + (x - r) * (x + r) = x ^ 2 + 1 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxr
    simp
    ring
  have hd : p ^ n ∣ (x - r) * (x + r) := by
    exact (Nat.dvd_add_iff_right hr).mpr (heq ▸ hx)
  have hnot : ¬p ∣ r := by
    intro h
    have hsq : p ∣ r^2 := h.trans (dvd_pow_self r (by decide : 2 ≠ 0))
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hsq).mpr ((dvd_pow_self p hn.ne').trans hr))
  by_cases h : p ∣ x - r
  · have hh : ¬p ∣ x + r := by
      intro hs
      have hdif := Nat.dvd_sub hs h
      rw [show x + r - (x - r) = 2 * r by omega] at hdif
      rcases hp.dvd_mul.mp hdif with h2 | hbad
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
      · exact hnot hbad
    have hc := (hp.coprime_iff_not_dvd.mpr hh).pow_left n
    have hd' := hc.dvd_of_dvd_mul_right hd
    by_cases eq : x = r
    · exact Or.inl eq
    · have := Nat.le_of_dvd (by omega : 0 < x-r) hd'
      omega
  · have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left n
    have hd' := hc.dvd_of_dvd_mul_left hd
    obtain ⟨c, hc⟩ := hd'
    have hrpos : r ≠ 0 := by rintro rfl; exact hnot (dvd_zero _)
    have hb : 0 < x + r := by omega
    have hm : 0 < p ^ n := pow_pos hp.pos n
    have hcl : c ≤ 1 := by
      by_contra! hlarge
      have := Nat.mul_le_mul_left (p ^ n) (show 2 ≤ c by omega)
      omega
    interval_cases c <;> simp_all
    omega

private lemma exact_root (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ, u < 5 ^ n ∧ 5 ^ n ∣ u ^ 2 + 1 ∧ ¬ 5 ^ (n+1) ∣ u ^ 2 + 1 := by
  let r := A034939 n
  let v := 5 ^ n - r
  obtain ⟨hr, hrb⟩ := first_root n
  have hv : 5 ^ n ∣ v ^ 2 + 1 := other_root n r hrb.le hr
  have hrv : r ≤ v := Nat.sInf_le (s := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}) hv
  have hnot := not_five n r hn hr
  have hvb : v < 5 ^ n := by dsimp [v]; omega
  by_cases hl : 5 ^ (n+1) ∣ r ^ 2 + 1
  · refine ⟨v, hvb, hv, ?_⟩
    intro hlv
    have he : r ^ 2 + 1 + (v - r) * (v + r) = v ^ 2 + 1 := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hrv
      rw [ht]
      simp
      ring
    have hdiff := (Nat.dvd_add_iff_right hl).mpr (show 5 ^ (n+1) ∣ r ^ 2 + 1 + (v-r)*(v+r) by rwa [he])
    have hsum : v + r = 5 ^ n := Nat.sub_add_cancel hrb.le
    rw [hsum, Nat.mul_comm (v-r), pow_succ] at hdiff
    have hh : 5 ∣ v - r := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 5 ^ n) hdiff
    have h5 : 5 ∣ 5 ^ n := dvd_pow_self 5 hn.ne'
    omega
  · exact ⟨r, hrb, hr, hl⟩

private lemma small_primes : ∀ p : ℕ, p < 25 → p.Prime →
    ∀ r : ℕ, r < p ^ 2 → p ^ 2 ∣ r ^ 2 + 1 → p = 5 ∨ p = 13 ∨ p = 17 := by
  decide +kernel

private lemma only_five {n k p : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n)
    (h13 : ¬13^n ∣ k^2+1) (h17 : ¬17^n ∣ k^2+1) (hp : p.Prime) (hd : p ^ n ∣ k ^ 2 + 1) : p = 5 := by
  have hbound : k ^ 2 + 1 < 25 ^ n := by
    rw [show (25:ℕ) = 5 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2, pow_mul]
    have hh : 1 < (5:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
    nlinarith [Nat.mul_self_le_mul_self (show k + 1 ≤ 5 ^ n by omega)]
  have hp25 : p < 25 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh n
    have := Nat.le_of_dvd (by positivity : 0 < k ^ 2 + 1) hd
    omega
  have hd2 : p ^ 2 ∣ k ^ 2 + 1 := (pow_dvd_pow p (show 2 ≤ n by omega)).trans hd
  have hmo := (((Nat.mod_modEq k (p ^ 2)).pow 2).add_right 1).dvd_iff (dvd_refl _)
  rcases small_primes p hp25 hp _ (Nat.mod_lt _ (pow_pos hp.pos 2)) (hmo.mpr hd2)
      with h | rfl | rfl
  · exact h
  · exact (h13 hd).elim
  · exact (h17 hd).elim

private lemma band_certificate (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ℕ) (bands : List (ℕ × ℕ)) (hR : p ^ 65536 ∣ R ^ 2 + 1)
    (htable : bands.all (fun b => decide (0 < b.1 ∧ b.1 ≤ 65536 ∧
      5 ^ b.2 ≤ R % p ^ b.1 ∧ 5 ^ b.2 ≤ p ^ b.1 - R % p ^ b.1)) = true)
    (hcover : ∀ n : ℕ, 5 ≤ n → n ≤ 65536 → ∃ b ∈ bands, b.1 ≤ n ∧ n ≤ b.2) :
    ∀ n k : ℕ, 5 ≤ n → n ≤ 65536 → k < 5 ^ n → ¬p ^ n ∣ k ^ 2 + 1 := by
  intro n k hn hcap hk hd
  obtain ⟨b, hb, hlo, hhi⟩ := hcover n hn hcap
  have ⟨hb0, hbcap, h1, h2⟩ := of_decide_eq_true (List.all_eq_true.mp htable b hb)
  let x := R % p ^ b.1
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) hhi
  have hkx : k < x := lt_of_lt_of_le (hk.trans_le hpow) h1
  have hx : p ^ b.1 ∣ x ^ 2 + 1 :=
    ((((Nat.mod_modEq R (p ^ b.1)).pow 2).add_right 1).dvd_iff (dvd_refl _)).mpr
      ((pow_dvd_pow p hbcap).trans hR)
  have hkroot := (pow_dvd_pow p hlo).trans hd
  rcases roots_compare p b.1 k x hp hp2 hb0 hkx.le hkroot hx (Nat.mod_lt _ (pow_pos hp.pos _))
    with hh | hh
  · omega
  · change 5 ^ b.2 ≤ p ^ b.1 - x at h2
    have hxlt : x < p ^ b.1 := Nat.mod_lt _ (pow_pos hp.pos _)
    omega

private lemma certified_13 : ∀ n k : ℕ, 5 ≤ n → n ≤ 65536 →
    k < 5 ^ n → ¬ 13 ^ n ∣ k ^ 2 + 1 := by
  let lift := fun z : ℕ × ℕ => (z.1 ^ 2, (z.2 * (z.2 ^ 2 + 3) / 2) % (z.1 ^ 2))
  let R := (lift^[16] (13, 5)).2
  let bands : List (ℕ × ℕ) := 
    [(5, 7), (8, 9), (10, 15), (16, 23), (24, 37),
     (38, 58), (59, 93), (94, 149), (150, 238), (239, 379),
     (380, 604), (605, 962), (963, 1534), (1535, 2445), (2446, 3897),
     (3898, 6210), (6211, 9896), (9897, 15771), (15772, 25134), (25135, 40056),
     (40057, 63837), (63838, 65536)]
  apply band_certificate 13 (by decide) (by decide) R bands
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

private lemma certified_17 : ∀ n k : ℕ, 5 ≤ n → n ≤ 65536 →
    k < 5 ^ n → ¬ 17 ^ n ∣ k ^ 2 + 1 := by
  let lift := fun z : ℕ × ℕ => (z.1 ^ 2, (z.2 * (z.2 ^ 2 + 3) / 2) % (z.1 ^ 2))
  let R := (lift^[16] (17, 4)).2
  let bands : List (ℕ × ℕ) := 
    [(5, 7), (8, 13), (14, 23), (24, 40), (41, 71),
     (72, 125), (126, 220), (221, 388), (389, 684), (685, 1204),
     (1205, 2119), (2120, 3731), (3732, 6568), (6569, 11563), (11564, 20356),
     (20357, 35834), (35835, 63082), (63083, 65536)]
  apply band_certificate 17 (by decide) (by decide) R bands
  · decide +kernel
  · decide +kernel
  · intro n hn hcap
    simp [bands]
    omega

private lemma max_lower_iff {n k t : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n)
    (h13 : ¬13^n ∣ k^2+1) (h17 : ¬17^n ∣ k^2+1) (ht : n ≤ t) :
    t ≤ maxExp (k ^ 2 + 1) ↔ 5 ^ t ∣ k ^ 2 + 1 := by
  have ht0 : 0 < t := by omega
  have hnz : k ^ 2 + 1 ≠ 0 := by positivity
  rw [maxExp, Finset.le_sup_iff ht0]
  constructor
  · rintro ⟨p, hp, hval⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpt := (hp'.pow_dvd_iff_le_factorization hnz).mpr hval
    have hpn := (pow_dvd_pow p ht).trans hpt
    rwa [only_five hn hk h13 h17 hp' hpn] at hpt
  · intro hd
    have hp : Nat.Prime 5 := by decide
    have h5 := (dvd_pow_self 5 ht0.ne').trans hd
    exact ⟨5, Nat.mem_primeFactors.mpr ⟨hp, h5, hnz⟩,
      (hp.pow_dvd_iff_le_factorization hnz).mp hd⟩

private lemma inf_certificate (P : ℕ → Prop) (w : ℕ) (hw : P w) (hsmall : ∀ x < w, ¬ P x) :
    sInf {x : ℕ | P x} = w := by
  apply le_antisymm (Nat.sInf_le (s := {x | P x}) hw)
  by_contra! h
  exact hsmall _ h (Nat.sInf_mem (s := {x | P x}) ⟨w, hw⟩)

private lemma finite_case (n w : ℕ) (hn : 2 ≤ n) (hw : w < 5^n)
    (hr : 5 ^ n ∣ w ^ 2 + 1) (hrnext : ¬5^(n+1) ∣ w^2+1)
    (hr' : ∀ x < w, ¬5 ^ n ∣ x ^ 2 + 1)
    (hO : ∀ x ≤ w, ¬13^n ∣ x^2+1 ∧ ¬17^n ∣ x^2+1) : a n = A034939 n := by
  have hiff {x t : ℕ} (hx : x ≤ w) (ht : n ≤ t) :=
    max_lower_iff hn (hx.trans_lt hw) (hO x hx).1 (hO x hx).2 ht
  have hmin : maxExp (w^2+1) = n := by
    have := (hiff le_rfl le_rfl).mpr hr
    have := (hiff le_rfl (Nat.le_succ n)).not.mpr hrnext
    omega
  have hmin' : ∀ x < w, maxExp (x^2+1) ≠ n := by
    intro x hx he
    exact hr' x hx ((hiff hx.le le_rfl).mp he.ge)
  exact (inf_certificate (fun x => maxExp (x ^ 2 + 1) = n) w hmin hmin').trans
    (inf_certificate (fun x => 5 ^ n ∣ x ^ 2 + 1) w hr hr').symm

private lemma root_case (n : ℕ) (hn : 2 ≤ n)
    (bound13 : ∀ k : ℕ, k < 5 ^ n → ¬13 ^ n ∣ k ^ 2 + 1)
    (bound17 : ∀ k : ℕ, k < 5 ^ n → ¬17 ^ n ∣ k ^ 2 + 1) :
    a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  obtain ⟨u, hu, hroot, hexact⟩ := exact_root n (by omega)
  have hmu : maxExp (u ^ 2 + 1) = n := by
    have hlo := (max_lower_iff (by omega) hu (bound13 u hu) (bound17 u hu) le_rfl).mpr hroot
    have hhi := (max_lower_iff (by omega) hu (bound13 u hu) (bound17 u hu) (Nat.le_succ n)).not.mpr hexact
    omega
  let S := {y : ℕ | maxExp (y ^ 2 + 1) = n}
  have hmin : a n ≤ u := Nat.sInf_le (s := S) hmu
  have hs : maxExp (a n ^ 2 + 1) = n := Nat.sInf_mem (s := S) ⟨u, hmu⟩
  have hbound := lt_of_le_of_lt hmin hu
  have hx := (max_lower_iff (by omega) hbound (bound13 _ hbound) (bound17 _ hbound) le_rfl).mp hs.ge
  have hle : A034939 n ≤ a n := Nat.sInf_le (s := {y : ℕ | 5 ^ n ∣ y ^ 2 + 1}) hx
  exact roots_compare 5 n _ _ (by decide) (by decide) (by omega) hle (first_root n).1 hx hbound

/-- Israel's conjecture for every exponent from two through 65536. -/
theorem verified_prefix (n : ℕ) (hn : 1 < n) (hcap : n ≤ 65536) :
    a n = A034939 n ∨ a n = 5 ^ n - A034939 n := by
  by_cases hlarge : 5 ≤ n
  · exact root_case n hn (fun k hk => certified_13 n k hlarge hcap hk)
      (fun k hk => certified_17 n k hlarge hcap hk)
  · left
    interval_cases n
    · apply finite_case 2 7 <;> decide +kernel
    · apply finite_case 3 57 <;> decide +kernel
    · apply finite_case 4 182 <;> decide +kernel

def H1 : Prop := ∀ n k : ℕ, 65536 < n → k < 5 ^ n → ¬ 13 ^ n ∣ k ^ 2 + 1

def H2 : Prop := ∀ n k : ℕ, 65536 < n → k < 5 ^ n → ¬ 17 ^ n ∣ k ^ 2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274721.main := by
  intro h13 h17 n hn
  by_cases hcap : n ≤ 65536
  · exact verified_prefix n hn hcap
  · exact root_case n hn (fun k hk => h13 n k (by omega) hk)
      (fun k hk => h17 n k (by omega) hk)

end OMA.R_oeis_a274721_R1
