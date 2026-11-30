import OMAStatements.S_mo_275278
import Mathlib

private theorem dvd_bad {n d : ℕ} (h : Nat.Coprime n (Nat.totient n)) {p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hd : d ∣ n) (hpd : p ∣ Nat.totient d) : False := by
  have h1 : p ∣ Nat.gcd n (Nat.totient n) :=
    Nat.dvd_gcd hpn (hpd.trans (Nat.totient_dvd_of_dvd hd))
  rw [h] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

private theorem sqfree {n : ℕ} (h : Nat.Coprime n (Nat.totient n)) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxx
  have hx' : Nat.Prime x := hx
  refine dvd_bad h hx' (dvd_of_mul_left_dvd hxx) hxx ?_
  rw [← pow_two, Nat.totient_prime_pow_succ hx']
  simp

private theorem nodvd {n : ℕ} (h : Nat.Coprime n (Nat.totient n)) {p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) : ¬ p ∣ q - 1 := by
  intro hpq
  have hq' := Nat.prime_of_mem_primeFactors hq
  refine dvd_bad h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hq) ?_
  rwa [Nat.totient_prime hq']

private def L : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private theorem memL : ∀ x < 94, x.Prime → x ∈ L := by decide

private theorem table : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x * y * z ≤ 561 → x ≠ y → x ≠ z → y ≠ z →
    ¬ x ∣ y - 1 → ¬ x ∣ z - 1 → ¬ y ∣ x - 1 → ¬ y ∣ z - 1 → ¬ z ∣ x - 1 → ¬ z ∣ y - 1 →
    (x * y * z = 255 ∨ x * y * z = 345 ∨ x * y * z = 435 ∨ x * y * z = 455 ∨
      x * y * z = 561) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  intro n hn
  constructor
  · rintro ⟨h, h3⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.1 h3
    have hprod := Nat.prod_primeFactors_of_squarefree (sqfree h)
    rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
      Finset.prod_singleton, ← mul_assoc] at hprod
    have mx : x ∈ n.primeFactors := by rw [hs]; simp
    have my : y ∈ n.primeFactors := by rw [hs]; simp
    have mz : z ∈ n.primeFactors := by rw [hs]; simp
    have px := (Nat.prime_of_mem_primeFactors mx)
    have py := (Nat.prime_of_mem_primeFactors my)
    have pz := (Nat.prime_of_mem_primeFactors mz)
    have x2 := px.two_le
    have y2 := py.two_le
    have z2 := pz.two_le
    have hb : x * y * z ≤ 561 := hprod ▸ hn
    have m6 : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a ≠ b → 6 ≤ a * b := by
      intro a b ha hb hab
      rcases Nat.lt_or_gt_of_ne hab with h | h <;> nlinarith
    have e1 := m6 y z y2 z2 hyz
    have e2 := m6 x z x2 z2 hxz
    have e3 := m6 x y x2 y2 hxy
    have bx : x < 94 := by
      by_contra hc
      have : 94 * 6 ≤ x * (y * z) := Nat.mul_le_mul (by omega) e1
      rw [← mul_assoc] at this
      omega
    have by' : y < 94 := by
      by_contra hc
      have : 94 * 6 ≤ y * (x * z) := Nat.mul_le_mul (by omega) e2
      rw [show y * (x * z) = x * y * z by ring] at this
      omega
    have bz : z < 94 := by
      by_contra hc
      have : 94 * 6 ≤ z * (x * y) := Nat.mul_le_mul (by omega) e3
      rw [show z * (x * y) = x * y * z by ring] at this
      omega
    rw [← hprod]
    exact table x (memL x bx px) y (memL y by' py) z (memL z bz pz) hb hxy hxz hyz
      (nodvd h mx my) (nodvd h mx mz) (nodvd h my mx) (nodvd h my mz) (nodvd h mz mx)
      (nodvd h mz my)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide +kernel, by decide +kernel⟩
