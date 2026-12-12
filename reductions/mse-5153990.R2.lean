import OMAStatements.S_mse_5153990

-- Reduction mse-5153990.R2 of: Is there a Fibonacci number that is the area of a right triangle with integer
-- sides? (Mohanty-Mohanty Conjecture 4). Target: for every n, Nat.fib n is not a Pythagorean number.
-- Credit: @sn31122
--
-- A Pythagorean area N corresponds to integers p (semiperimeter), q (inradius) and d with
-- 0 < q, 5q < p <= 2q^2+3q+1, pq = N, (p+q)^2 = d^2+8N and p+q+d even (areaDivisorCriterion below).
-- main proves the target outright for every index n except the following residual case:
-- n >= 252 (all smaller indices are excluded by kernel-checked factorization and divisor-tree certificates),
-- n mod 60 in {0, 12, 48} (all other residues are excluded by congruences mod 3, 5, 8),
-- the Lucas factor 2F(k+1)-F(k)-1 = L(k)-1 with k = 4(n/12) is composite (the prime case is excluded by a
-- rigidity argument), n is not 12 p^e for a prime p > 5 (prime-power descent), and n is not m p^e with
-- 0 < m < n, p > 5 prime and p > 3F(m) (general descent: an area F(m p^e) would give an area F(m)).
-- The hypotheses state that this residual case has no witness (p, q, d), split by n mod 60:
--   H1: the residual case with n mod 60 = 0 has no witness.
--   H2: the residual case with n mod 60 = 12 has no witness.
--   H3: the residual case with n mod 60 = 48 has no witness.

open OMA.S_mse_5153990

private theorem areaResidue8 : ∀ a b c N : ZMod 8,
    a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * N → N.val % 2 = 0 := by
  decide

private theorem areaResidue3 : ∀ a b c N : ZMod 3,
    a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * N → N.val = 0 := by
  decide

private theorem areaResidue5 : ∀ a b c N : ZMod 5,
    a ^ 2 + b ^ 2 = c ^ 2 → a * b = 2 * N →
    N.val = 0 ∨ N.val = 1 ∨ N.val = 4 := by
  decide

private theorem areaResidues {N : ℕ} (h : IsPythagorean N) :
    N % 6 = 0 ∧ (N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 4) := by
  obtain ⟨_, a, b, c, _, _, _, htri, hab⟩ := h
  have ht (m : ℕ) : (a : ZMod m) ^ 2 + (b : ZMod m) ^ 2 = (c : ZMod m) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ZMod m)) htri
  have hp (m : ℕ) : (a : ZMod m) * (b : ZMod m) = 2 * (N : ZMod m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ZMod m)) hab
  have h8 := areaResidue8 (a : ZMod 8) (b : ZMod 8) (c : ZMod 8) (N : ZMod 8) (ht 8) (hp 8)
  have h3 := areaResidue3 (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (N : ZMod 3) (ht 3) (hp 3)
  have h5 := areaResidue5 (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (N : ZMod 5) (ht 5) (hp 5)
  rw [ZMod.val_natCast] at h8 h3
  simp only [ZMod.val_natCast] at h5
  exact ⟨by omega, h5⟩

private theorem fibPeriod30 (n : ℕ) :
    (Nat.fib (n + 120) : ZMod 30) = (Nat.fib n : ZMod 30) := by
  have h119 : (Nat.fib 119 : ZMod 30) = 1 := by decide
  have h120 : (Nat.fib 120 : ZMod 30) = 0 := by decide
  rw [show n + 120 = n + 119 + 1 by omega, Nat.fib_add]
  push_cast
  rw [h119, h120]
  simp

private theorem fibResidue30 (n : ℕ) :
    (Nat.fib n : ZMod 30) = (Nat.fib (n % 120) : ZMod 30) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 120
    · rw [Nat.mod_eq_of_lt hn]
    · calc
        (Nat.fib n : ZMod 30) = (Nat.fib (n - 120 + 120) : ZMod 30) := by
          rw [show n - 120 + 120 = n by omega]
        _ = (Nat.fib (n - 120) : ZMod 30) := fibPeriod30 _
        _ = (Nat.fib ((n - 120) % 120) : ZMod 30) := ih _ (by omega)
        _ = (Nat.fib (n % 120) : ZMod 30) := by
          rw [show (n - 120) % 120 = n % 120 by omega]

private theorem fibResidueTable : ∀ i : Fin 120,
    Nat.fib i.val % 6 = 0 →
    (Nat.fib i.val % 5 = 0 ∨ Nat.fib i.val % 5 = 1 ∨ Nat.fib i.val % 5 = 4) →
    i.val % 60 = 0 ∨ i.val % 60 = 12 ∨ i.val % 60 = 48 := by
  decide

private theorem admissibleIndex {n : ℕ} (h : IsPythagorean (Nat.fib n)) :
    n % 60 = 0 ∨ n % 60 = 12 ∨ n % 60 = 48 := by
  obtain ⟨h6, h5⟩ := areaResidues h
  have he := congrArg ZMod.val (fibResidue30 n)
  simp only [ZMod.val_natCast] at he
  have h6' : Nat.fib (n % 120) % 6 = 0 := by omega
  have h5' : Nat.fib (n % 120) % 5 = 0 ∨ Nat.fib (n % 120) % 5 = 1 ∨
      Nat.fib (n % 120) % 5 = 4 := by omega
  have ht := fibResidueTable ⟨n % 120, Nat.mod_lt _ (by decide)⟩ h6' h5'
  change (n % 120) % 60 = 0 ∨ (n % 120) % 60 = 12 ∨ (n % 120) % 60 = 48 at ht
  omega

private theorem triangleParity : ∀ a b c : ZMod 2,
    a ^ 2 + b ^ 2 = c ^ 2 → a + b + c = 0 := by
  decide

private theorem areaDivisorCriterion {N : ℕ} (hN : 0 < N) :
    IsPythagorean N ↔ ∃ p q d : ℤ,
      0 < q ∧ q < p ∧ p * q = (N : ℤ) ∧
      (p + q) ^ 2 = d ^ 2 + 8 * (N : ℤ) ∧ (p + q + d) % 2 = 0 := by
  constructor
  · rintro ⟨_, a, b, c, ha, hb, hc, htri, hab⟩
    have htriZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast htri
    have habZ : (a : ℤ) * (b : ℤ) = 2 * (N : ℤ) := by exact_mod_cast hab
    have htri2 : (a : ZMod 2) ^ 2 + (b : ZMod 2) ^ 2 = (c : ZMod 2) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_pow] using
        congrArg (fun x : ℕ => (x : ZMod 2)) htri
    have hp2 := triangleParity (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) htri2
    have hp2' : ((a + b + c : ℕ) : ZMod 2) = 0 := by simpa only [Nat.cast_add] using hp2
    have hper : (a + b + c) % 2 = 0 := by
      simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val hp2'
    have hc_lt : (c : ℤ) < (a : ℤ) + (b : ℤ) := by
      by_contra! h
      have hmul : 0 ≤ ((c : ℤ) - ((a : ℤ) + (b : ℤ))) *
          ((c : ℤ) + ((a : ℤ) + (b : ℤ))) := mul_nonneg (by omega) (by omega)
      have habpos : 0 < (a : ℤ) * (b : ℤ) := mul_pos (by omega) (by omega)
      nlinarith
    let p : ℤ := ((a : ℤ) + (b : ℤ) + (c : ℤ)) / 2
    let q : ℤ := ((a : ℤ) + (b : ℤ) - (c : ℤ)) / 2
    have hp : 2 * p = (a : ℤ) + (b : ℤ) + (c : ℤ) := by dsimp [p]; omega
    have hq : 2 * q = (a : ℤ) + (b : ℤ) - (c : ℤ) := by dsimp [q]; omega
    have hmul := congrArg₂ (· * ·) hp hq
    have hpq : p * q = (N : ℤ) := by nlinarith
    have hsum : p + q = (a : ℤ) + (b : ℤ) := by omega
    refine ⟨p, q, (a : ℤ) - (b : ℤ), by omega, by omega, hpq, ?_, ?_⟩
    · rw [hsum]
      nlinarith
    · rw [hsum]
      omega
  · rintro ⟨p, q, d, hq, hp, hpq, hsquare, hpar⟩
    have hnZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hsum : 0 < p + q := by omega
    have hd_upper : d < p + q := by
      by_contra! h
      have hmul : 0 ≤ (d - (p + q)) * (d + (p + q)) := mul_nonneg (by omega) (by omega)
      nlinarith
    have hd_lower : -(p + q) < d := by
      by_contra! h
      have hmul : 0 ≤ (-(p + q) - d) * (p + q - d) := mul_nonneg (by omega) (by omega)
      nlinarith
    let a : ℤ := (p + q + d) / 2
    let b : ℤ := (p + q - d) / 2
    have ha : 2 * a = p + q + d := by dsimp [a]; omega
    have hb : 2 * b = p + q - d := by dsimp [b]; omega
    have hapos : 0 < a := by omega
    have hbpos : 0 < b := by omega
    have hcpos : 0 < p - q := by omega
    have hmul := congrArg₂ (· * ·) ha hb
    have hab : a * b = 2 * (N : ℤ) := by nlinarith
    have habsum : a + b = p + q := by omega
    have hsum_sq := congrArg (fun x : ℤ => x ^ 2) habsum
    have htri : a ^ 2 + b ^ 2 = (p - q) ^ 2 := by nlinarith
    have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
    have hc' : ((p - q).toNat : ℤ) = p - q := Int.toNat_of_nonneg (by omega)
    refine ⟨hN, a.toNat, b.toNat, (p - q).toNat, by omega, by omega, by omega, ?_, ?_⟩
    · exact_mod_cast (show (a.toNat : ℤ) ^ 2 + (b.toNat : ℤ) ^ 2 = ((p - q).toNat : ℤ) ^ 2 by
        rw [ha', hb', hc']; exact htri)
    · exact_mod_cast (show (a.toNat : ℤ) * (b.toNat : ℤ) = 2 * (N : ℤ) by
        rw [ha', hb']; exact hab)

private theorem areaDivisorBounds {N p q d : ℤ}
    (hq : 0 < q) (hp : q < p) (hpq : p * q = N)
    (hsquare : (p + q) ^ 2 = d ^ 2 + 8 * N) (hpar : (p + q + d) % 2 = 0) :
    5 * q < p ∧ p ≤ 2 * q ^ 2 + 3 * q + 1 := by
  have hlower : 5 * q < p := by
    by_contra! h
    have hprod : 0 ≤ (p - q) * (5 * q - p) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg d, sq_pos_of_pos hq]
  have habs : |d| ^ 2 = d ^ 2 := sq_abs d
  have hdpar : (p + q + |d|) % 2 = 0 := by
    rcases le_or_gt 0 d with hd | hd
    · simpa [abs_of_nonneg hd] using hpar
    · rw [abs_of_neg hd]
      omega
  have hdelta : (p - 3 * q) ^ 2 = |d| ^ 2 + 8 * q ^ 2 := by nlinarith
  have hdlt : |d| < p - 3 * q := by
    by_contra! h
    have hprod : 0 ≤ (|d| - (p - 3 * q)) * (|d| + (p - 3 * q)) :=
      mul_nonneg (by omega) (by have := abs_nonneg d; omega)
    nlinarith [sq_pos_of_pos hq]
  let r : ℤ := (p - 3 * q - |d|) / 2
  have hr : 2 * r = p - 3 * q - |d| := by dsimp [r]; omega
  have hrpos : 1 ≤ r := by omega
  have hsum : p - 3 * q = |d| + 2 * r := by omega
  rw [hsum] at hdelta
  have hprod : r * (|d| + r) = 2 * q ^ 2 := by nlinarith
  have hnonneg : 0 ≤ (r - 1) * |d| := mul_nonneg (by omega) (abs_nonneg d)
  exact ⟨hlower, by nlinarith [sq_nonneg (r - 1)]⟩

private def prodFactors (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.1 ^ x.2).prod
private def certDivisors (l : List (ℕ × ℕ)) : List ℕ :=
  match l with
  | [] => [1]
  | (p,e) :: tl => (List.range (e+1)).flatMap fun i => (certDivisors tl).map fun d => p^i*d

private theorem memCertDivisors (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, Nat.Prime x.1)
    (q : ℕ) (hq : q ∣ prodFactors l) : q ∈ certDivisors l := by
  induction l generalizing q with
  | nil =>
    simp [prodFactors] at hq
    simp [certDivisors, hq]
  | cons pe l ih =>
    obtain ⟨p,e⟩ := pe
    have hp : Nat.Prime p := h (p,e) (by simp)
    have ht : ∀ x ∈ l, Nat.Prime x.1 := fun x hx => h x (by simp [hx])
    change q ∣ p^e * prodFactors l at hq
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hq
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    simp only [certDivisors,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨i, by omega, b, ih ht b hb, rfl⟩

private def passes (N q : ℕ) : Bool :=
  let p := N / q
  let D := (p+q)^2 - 8*N
  decide (5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ 8*N ≤ (p+q)^2 ∧ D.sqrt^2 = D)

private theorem certificate {N : ℕ} (l : List (ℕ × ℕ))
    (hprod : prodFactors l = N) (hprime : ∀ x ∈ l, Nat.Prime x.1)
    (hcheck : (certDivisors l).all (fun q => !passes N q) = true) :
    ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(N : ℤ) ∧
      (p+q)^2=d^2+8*(N : ℤ) ∧ (p+q+d)%2=0 := by
  rintro ⟨p,q,d,hq,hlo,hhi,hprodZ,hsq,_⟩
  have hp : 0 < p := by omega
  let P := p.toNat
  let Q := q.toNat
  let D := d.natAbs
  have hpZ : (P : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hqZ : (Q : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hdZ : (D : ℤ)^2 = d^2 := by simp [D, sq_abs]
  have hN : P*Q = N := by exact_mod_cast (show (P : ℤ)*(Q : ℤ) = (N : ℤ) by rw [hpZ,hqZ]; exact hprodZ)
  have hQpos : 0 < Q := by omega
  have hdiv : N / Q = P := by rw [← hN]; exact Nat.mul_div_cancel P hQpos
  have hdvd : Q ∣ prodFactors l := by rw [hprod,← hN]; exact dvd_mul_left Q P
  have hm := memCertDivisors l hprime Q hdvd
  have ht := List.all_eq_true.mp hcheck Q hm
  have hs : (P+Q)^2 = D^2+8*N := by
    exact_mod_cast (show ((P : ℤ)+(Q : ℤ))^2 = (D : ℤ)^2+8*(N : ℤ) by rw [hpZ,hqZ,hdZ]; exact hsq)
  have hlow : 5*Q < P := by exact_mod_cast (show 5*(Q : ℤ)<(P : ℤ) by rw [hpZ,hqZ]; exact hlo)
  have hhigh : P ≤ 2*Q^2+3*Q+1 := by exact_mod_cast (show (P : ℤ) ≤ 2*(Q : ℤ)^2+3*(Q : ℤ)+1 by rw [hpZ,hqZ]; exact hhi)
  have hdsq : (P+Q)^2-8*N = D^2 := by omega
  have hpass : passes N Q = true := by
    simp only [passes,hdiv,decide_eq_true_eq]
    rw [hdsq,Nat.sqrt_eq']
    exact ⟨hlow,hhigh,by omega,rfl⟩
  simp [hpass] at ht

private theorem cert12 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 12 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 12 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,4),(3,2)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  · decide +kernel

private theorem cert48 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 48 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 48 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,6),(3,2),(7,1),(23,1),(47,1),(1103,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem cert60 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 60 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 60 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,4),(3,2),(5,1),(11,1),(31,1),(41,1),(61,1),(2521,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem cert72 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 72 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 72 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,5),(3,3),(7,1),(17,1),(19,1),(23,1),(107,1),(103681,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem cert108 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 108 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 108 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,4),(3,4),(17,1),(19,1),(53,1),(107,1),(109,1),(5779,1),(11128427,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem cert120 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 120 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 120 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,5),(3,2),(5,1),(7,1),(11,1),(23,1),(31,1),(41,1),(61,1),(241,1),(2161,1),(2521,1),(20641,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem cert132 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 132 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 132 : ℤ) ∧ (p+q+d)%2=0 := by
  apply certificate [(2,4),(3,2),(43,1),(89,1),(199,1),(307,1),(9901,1),(19801,1),(261399601,1)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

namespace TreeCert

private def residueSquare (m mask D : ℕ) : Bool := mask.testBit (D % m)

private theorem residueSquare_of_square (m mask : ℕ) (hm : 0 < m)
    (hmask : ∀ i : Fin m, mask.testBit (i.val^2 % m) = true) (d : ℕ) :
    residueSquare m mask (d^2) = true := by
  unfold residueSquare
  rw [Nat.pow_mod]
  exact hmask ⟨d % m, Nat.mod_lt _ hm⟩

private def screen (D : ℕ) : Bool :=
  residueSquare 65 20863489977805260307 D &&
  residueSquare 11 571 D &&
  residueSquare 17 107287 D &&
  residueSquare 19 199411 D &&
  residueSquare 31 303908791 D &&
  residueSquare 37 96068509339 D &&
  residueSquare 41 1870503675703 D &&
  residueSquare 43 3678700564051 D &&
  residueSquare 47 4626135339999 D &&
  residueSquare 53 5310023542746835 D &&
  residueSquare 59 156326468341437115 D &&
  residueSquare 61 1662926210933060155 D &&
  residueSquare 67 61808106872519771731 D &&
  residueSquare 71 20052041432995567487 D &&
  residueSquare 73 9059857384996697084767 D &&
  residueSquare 79 89932533647391829339959 D

private theorem screenSquare (d : ℕ) : screen (d^2) = true := by
  unfold screen
  simp only [Bool.and_eq_true]
  repeat' constructor
  all_goals apply residueSquare_of_square <;> decide

private def passes (N q : ℕ) : Bool :=
  let p := N / q
  let D := (p+q)^2 - 8*N
  decide (5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ 8*N ≤ (p+q)^2 ∧ screen D = true ∧ D.sqrt^2 = D)

private def checkTree (N q : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  if N ≤ 5*q^2 ∨ 2*(q*prodFactors l)^3+3*(q*prodFactors l)^2+q*prodFactors l < N then true
  else match l with
    | [] => !passes N q
    | (p,e) :: tl => (List.range (e+1)).all fun i => checkTree N (q*p^i) tl

private theorem prodFactorsPos (l : List (ℕ × ℕ)) (hprime : ∀ x ∈ l, Nat.Prime x.1) :
    0 < prodFactors l := by
  induction l with
  | nil => simp [prodFactors]
  | cons x l ih =>
    have hx := (hprime x (by simp)).pos
    have hh : ∀ y ∈ l, Nat.Prime y.1 := fun y hy => hprime y (by simp [hy])
    change 0 < x.1^x.2*prodFactors l
    exact Nat.mul_pos (Nat.pow_pos hx) (ih hh)

private theorem notPruned (N q : ℕ) (l : List (ℕ × ℕ))
    (hprime : ∀ x ∈ l, Nat.Prime x.1) (d : ℕ) (hd : d ∣ prodFactors l)
    (hqd : q*d ∣ N) (hdpos : 0 < d) (hN : 0 < N)
    (hp : passes N (q*d) = true) :
    ¬ (N ≤ 5*q^2 ∨ 2*(q*prodFactors l)^3+3*(q*prodFactors l)^2+q*prodFactors l < N) := by
  have hpass := hp
  simp only [passes, decide_eq_true_eq] at hpass
  have hb₁ := hpass.1
  have hb₂ := hpass.2.1
  have hpos : 0 < q*d := Nat.pos_of_dvd_of_pos hqd hN
  have hmul := Nat.div_mul_cancel hqd
  have hqle : q ≤ q*d := by
    have := Nat.mul_le_mul_left q (show 1 ≤ d by omega)
    simpa using this
  have hprodpos := prodFactorsPos l hprime
  have hdle := Nat.le_of_dvd hprodpos hd
  have hupper : q*d ≤ q*prodFactors l := Nat.mul_le_mul_left _ hdle
  have hlo : 5*q^2 < N := by
    calc
      5*q^2 ≤ 5*(q*d)^2 := by gcongr
      _ < (N/(q*d))*(q*d) := by
        simpa [pow_two, mul_assoc] using Nat.mul_lt_mul_of_pos_right hb₁ hpos
      _ = N := hmul
  have hhi : N ≤ 2*(q*prodFactors l)^3+3*(q*prodFactors l)^2+q*prodFactors l := by
    calc
      N = N/(q*d)*(q*d) := hmul.symm
      _ ≤ (2*(q*d)^2+3*(q*d)+1)*(q*d) := Nat.mul_le_mul_right _ hb₂
      _ = 2*(q*d)^3+3*(q*d)^2+q*d := by ring
      _ ≤ _ := by gcongr
  omega

private theorem treeSound (N q : ℕ) (l : List (ℕ × ℕ))
    (hprime : ∀ x ∈ l, Nat.Prime x.1) (d : ℕ) (hd : d ∣ prodFactors l)
    (hqd : q*d ∣ N) (hdpos : 0 < d) (hN : 0 < N)
    (ht : checkTree N q l = true) (hp : passes N (q*d) = true) : False := by
  induction l generalizing q d with
  | nil =>
    have hnot := notPruned N q [] hprime d hd hqd hdpos hN hp
    simp [prodFactors] at hd
    subst d
    simp only [checkTree, if_neg hnot, Bool.not_eq_true'] at ht
    have hp' : passes N q = true := by simpa using hp
    simp [hp'] at ht
  | cons pe l ih =>
    have hnot := notPruned N q (pe::l) hprime d hd hqd hdpos hN hp
    obtain ⟨p,e⟩ := pe
    have hprimep := hprime (p,e) (by simp)
    have htail : ∀ x ∈ l, Nat.Prime x.1 := fun x hx => hprime x (by simp [hx])
    change d ∣ p^e * prodFactors l at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hprimep).mp ha
    simp only [checkTree, if_neg hnot, List.all_eq_true] at ht
    have hnext := ht i (List.mem_range.mpr (by omega))
    exact ih (q*p^i) htail b hb (by simpa [mul_assoc] using hqd)
      (Nat.pos_of_dvd_of_pos hb (prodFactorsPos l htail)) (hnext) (by simpa [mul_assoc] using hp)

private theorem certificate {N : ℕ} (l : List (ℕ × ℕ))
    (hprod : prodFactors l = N) (hprime : ∀ x ∈ l, Nat.Prime x.1)
    (hcheck : checkTree N 1 l = true) :
    ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(N : ℤ) ∧
      (p+q)^2=d^2+8*(N : ℤ) ∧ (p+q+d)%2=0 := by
  rintro ⟨p,q,d,hq,hlo,hhi,hprodZ,hsq,_⟩
  have hp : 0 < p := by omega
  let P := p.toNat
  let Q := q.toNat
  let D := d.natAbs
  have hpZ : (P : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hqZ : (Q : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hdZ : (D : ℤ)^2 = d^2 := by simp [D, sq_abs]
  have hN : P*Q = N := by exact_mod_cast (show (P : ℤ)*(Q : ℤ) = (N : ℤ) by rw [hpZ,hqZ]; exact hprodZ)
  have hQpos : 0 < Q := by omega
  have hdiv : N / Q = P := by rw [← hN]; exact Nat.mul_div_cancel P hQpos
  have hdvd : Q ∣ prodFactors l := by rw [hprod,← hN]; exact dvd_mul_left Q P
  have hs : (P+Q)^2 = D^2+8*N := by
    exact_mod_cast (show ((P : ℤ)+(Q : ℤ))^2 = (D : ℤ)^2+8*(N : ℤ) by rw [hpZ,hqZ,hdZ]; exact hsq)
  have hlow : 5*Q < P := by exact_mod_cast (show 5*(Q : ℤ)<(P : ℤ) by rw [hpZ,hqZ]; exact hlo)
  have hhigh : P ≤ 2*Q^2+3*Q+1 := by exact_mod_cast (show (P : ℤ) ≤ 2*(Q : ℤ)^2+3*(Q : ℤ)+1 by rw [hpZ,hqZ]; exact hhi)
  have hdsq : (P+Q)^2-8*N = D^2 := by omega
  have hpass : passes N Q = true := by
    simp only [passes,hdiv,decide_eq_true_eq]
    rw [hdsq,Nat.sqrt_eq']
    exact ⟨hlow,hhigh,by omega,screenSquare D,rfl⟩
  exact treeSound N 1 l hprime Q hdvd (by simpa [hprod] using hdvd) hQpos (by rw [← hN]; exact Nat.mul_pos (by omega) hQpos) hcheck (by simpa using hpass)

private theorem treeStep (N q p e : ℕ) (l : List (ℕ × ℕ))
    (h : ∀ i : ℕ, i ≤ e → checkTree N (q*p^i) l = true) :
    checkTree N q ((p,e)::l) = true := by
  rw [checkTree]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro i hi
    exact h i (by have := List.mem_range.mp hi; omega)

private theorem tq0 : checkTree 57602132235424755886206198685365216 1 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1 : checkTree 57602132235424755886206198685365216 167 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2 : checkTree 57602132235424755886206198685365216 1 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq0
  · exact tq1

private theorem tq3 : checkTree 57602132235424755886206198685365216 211 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4 : checkTree 57602132235424755886206198685365216 35237 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5 : checkTree 57602132235424755886206198685365216 211 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3
  · exact tq4

private theorem tq6 : checkTree 57602132235424755886206198685365216 1 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2
  · exact tq5

private theorem tq7 : checkTree 57602132235424755886206198685365216 281 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq8 : checkTree 57602132235424755886206198685365216 46927 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq9 : checkTree 57602132235424755886206198685365216 281 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7
  · exact tq8

private theorem tqa : checkTree 57602132235424755886206198685365216 59291 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqb : checkTree 57602132235424755886206198685365216 9901597 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqc : checkTree 57602132235424755886206198685365216 59291 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqa
  · exact tqb

private theorem tqd : checkTree 57602132235424755886206198685365216 281 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9
  · exact tqc

private theorem tqe : checkTree 57602132235424755886206198685365216 1 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6
  · exact tqd

private theorem tqf : checkTree 57602132235424755886206198685365216 421 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqg : checkTree 57602132235424755886206198685365216 70307 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqh : checkTree 57602132235424755886206198685365216 421 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf
  · exact tqg

private theorem tqi : checkTree 57602132235424755886206198685365216 88831 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqj : checkTree 57602132235424755886206198685365216 14834777 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqk : checkTree 57602132235424755886206198685365216 88831 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqi
  · exact tqj

private theorem tql : checkTree 57602132235424755886206198685365216 421 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh
  · exact tqk

private theorem tqm : checkTree 57602132235424755886206198685365216 118301 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqn : checkTree 57602132235424755886206198685365216 19756267 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqo : checkTree 57602132235424755886206198685365216 118301 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm
  · exact tqn

private theorem tqp : checkTree 57602132235424755886206198685365216 24961511 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqq : checkTree 57602132235424755886206198685365216 4168572337 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqr : checkTree 57602132235424755886206198685365216 24961511 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp
  · exact tqq

private theorem tqs : checkTree 57602132235424755886206198685365216 118301 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo
  · exact tqr

private theorem tqt : checkTree 57602132235424755886206198685365216 421 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tql
  · exact tqs

private theorem tqu : checkTree 57602132235424755886206198685365216 1 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqe
  · exact tqt

private theorem tqv : checkTree 57602132235424755886206198685365216 1427 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqw : checkTree 57602132235424755886206198685365216 238309 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqx : checkTree 57602132235424755886206198685365216 1427 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv
  · exact tqw

private theorem tqy : checkTree 57602132235424755886206198685365216 301097 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tqz : checkTree 57602132235424755886206198685365216 50283199 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq10 : checkTree 57602132235424755886206198685365216 301097 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy
  · exact tqz

private theorem tq11 : checkTree 57602132235424755886206198685365216 1427 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx
  · exact tq10

private theorem tq12 : checkTree 57602132235424755886206198685365216 400987 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq13 : checkTree 57602132235424755886206198685365216 66964829 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq14 : checkTree 57602132235424755886206198685365216 400987 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12
  · exact tq13

private theorem tq15 : checkTree 57602132235424755886206198685365216 84608257 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq16 : checkTree 57602132235424755886206198685365216 14129578919 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq17 : checkTree 57602132235424755886206198685365216 84608257 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15
  · exact tq16

private theorem tq18 : checkTree 57602132235424755886206198685365216 400987 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14
  · exact tq17

private theorem tq19 : checkTree 57602132235424755886206198685365216 1427 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11
  · exact tq18

private theorem tq1a : checkTree 57602132235424755886206198685365216 600767 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1b : checkTree 57602132235424755886206198685365216 100328089 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1c : checkTree 57602132235424755886206198685365216 600767 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a
  · exact tq1b

private theorem tq1d : checkTree 57602132235424755886206198685365216 126761837 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1e : checkTree 57602132235424755886206198685365216 21169226779 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1f : checkTree 57602132235424755886206198685365216 126761837 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1d
  · exact tq1e

private theorem tq1g : checkTree 57602132235424755886206198685365216 600767 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c
  · exact tq1f

private theorem tq1h : checkTree 57602132235424755886206198685365216 168815527 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1i : checkTree 57602132235424755886206198685365216 28192193009 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1j : checkTree 57602132235424755886206198685365216 168815527 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1h
  · exact tq1i

private theorem tq1k : checkTree 57602132235424755886206198685365216 35620076197 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1l : checkTree 57602132235424755886206198685365216 5948552724899 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1m : checkTree 57602132235424755886206198685365216 35620076197 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1k
  · exact tq1l

private theorem tq1n : checkTree 57602132235424755886206198685365216 168815527 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1j
  · exact tq1m

private theorem tq1o : checkTree 57602132235424755886206198685365216 600767 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1g
  · exact tq1n

private theorem tq1p : checkTree 57602132235424755886206198685365216 1427 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19
  · exact tq1o

private theorem tq1q : checkTree 57602132235424755886206198685365216 1 [(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu
  · exact tq1p

private theorem tq1r : checkTree 57602132235424755886206198685365216 14503 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1s : checkTree 57602132235424755886206198685365216 2422001 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1t : checkTree 57602132235424755886206198685365216 14503 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1r
  · exact tq1s

private theorem tq1u : checkTree 57602132235424755886206198685365216 3060133 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1v : checkTree 57602132235424755886206198685365216 511042211 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1w : checkTree 57602132235424755886206198685365216 3060133 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1u
  · exact tq1v

private theorem tq1x : checkTree 57602132235424755886206198685365216 14503 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1t
  · exact tq1w

private theorem tq1y : checkTree 57602132235424755886206198685365216 4075343 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq1z : checkTree 57602132235424755886206198685365216 680582281 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq20 : checkTree 57602132235424755886206198685365216 4075343 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1y
  · exact tq1z

private theorem tq21 : checkTree 57602132235424755886206198685365216 859897373 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq22 : checkTree 57602132235424755886206198685365216 143602861291 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq23 : checkTree 57602132235424755886206198685365216 859897373 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq21
  · exact tq22

private theorem tq24 : checkTree 57602132235424755886206198685365216 4075343 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq20
  · exact tq23

private theorem tq25 : checkTree 57602132235424755886206198685365216 14503 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1x
  · exact tq24

private theorem tq26 : checkTree 57602132235424755886206198685365216 6105763 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq27 : checkTree 57602132235424755886206198685365216 1019662421 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq28 : checkTree 57602132235424755886206198685365216 6105763 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq26
  · exact tq27

private theorem tq29 : checkTree 57602132235424755886206198685365216 1288315993 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2a : checkTree 57602132235424755886206198685365216 215148770831 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2b : checkTree 57602132235424755886206198685365216 1288315993 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq29
  · exact tq2a

private theorem tq2c : checkTree 57602132235424755886206198685365216 6105763 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq28
  · exact tq2b

private theorem tq2d : checkTree 57602132235424755886206198685365216 1715719403 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2e : checkTree 57602132235424755886206198685365216 286525140301 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2f : checkTree 57602132235424755886206198685365216 1715719403 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2d
  · exact tq2e

private theorem tq2g : checkTree 57602132235424755886206198685365216 362016794033 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2h : checkTree 57602132235424755886206198685365216 60456804603511 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2i : checkTree 57602132235424755886206198685365216 362016794033 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2g
  · exact tq2h

private theorem tq2j : checkTree 57602132235424755886206198685365216 1715719403 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2f
  · exact tq2i

private theorem tq2k : checkTree 57602132235424755886206198685365216 6105763 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2c
  · exact tq2j

private theorem tq2l : checkTree 57602132235424755886206198685365216 14503 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq25
  · exact tq2k

private theorem tq2m : checkTree 57602132235424755886206198685365216 20695781 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2n : checkTree 57602132235424755886206198685365216 3456195427 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2o : checkTree 57602132235424755886206198685365216 20695781 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2m
  · exact tq2n

private theorem tq2p : checkTree 57602132235424755886206198685365216 4366809791 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2q : checkTree 57602132235424755886206198685365216 729257235097 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2r : checkTree 57602132235424755886206198685365216 4366809791 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2p
  · exact tq2q

private theorem tq2s : checkTree 57602132235424755886206198685365216 20695781 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2o
  · exact tq2r

private theorem tq2t : checkTree 57602132235424755886206198685365216 5815514461 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2u : checkTree 57602132235424755886206198685365216 971190914987 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2v : checkTree 57602132235424755886206198685365216 5815514461 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2t
  · exact tq2u

private theorem tq2w : checkTree 57602132235424755886206198685365216 1227073551271 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2x : checkTree 57602132235424755886206198685365216 204921283062257 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq2y : checkTree 57602132235424755886206198685365216 1227073551271 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2w
  · exact tq2x

private theorem tq2z : checkTree 57602132235424755886206198685365216 5815514461 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2v
  · exact tq2y

private theorem tq30 : checkTree 57602132235424755886206198685365216 20695781 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2s
  · exact tq2z

private theorem tq31 : checkTree 57602132235424755886206198685365216 8712923801 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq32 : checkTree 57602132235424755886206198685365216 1455058274767 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq33 : checkTree 57602132235424755886206198685365216 8712923801 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq31
  · exact tq32

private theorem tq34 : checkTree 57602132235424755886206198685365216 1838426922011 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq35 : checkTree 57602132235424755886206198685365216 307017295975837 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq36 : checkTree 57602132235424755886206198685365216 1838426922011 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq34
  · exact tq35

private theorem tq37 : checkTree 57602132235424755886206198685365216 8712923801 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq33
  · exact tq36

private theorem tq38 : checkTree 57602132235424755886206198685365216 2448331588081 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq39 : checkTree 57602132235424755886206198685365216 408871375209527 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3a : checkTree 57602132235424755886206198685365216 2448331588081 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq38
  · exact tq39

private theorem tq3b : checkTree 57602132235424755886206198685365216 516597965085091 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3c : checkTree 57602132235424755886206198685365216 86271860169210197 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3d : checkTree 57602132235424755886206198685365216 516597965085091 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3b
  · exact tq3c

private theorem tq3e : checkTree 57602132235424755886206198685365216 2448331588081 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3a
  · exact tq3d

private theorem tq3f : checkTree 57602132235424755886206198685365216 8712923801 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq37
  · exact tq3e

private theorem tq3g : checkTree 57602132235424755886206198685365216 20695781 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq30
  · exact tq3f

private theorem tq3h : checkTree 57602132235424755886206198685365216 14503 [(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq2l
  · exact tq3g

private theorem tq3i : checkTree 57602132235424755886206198685365216 1 [(14503,1),(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1q
  · exact tq3h

private theorem tq3j : checkTree 57602132235424755886206198685365216 65740583 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3k : checkTree 57602132235424755886206198685365216 10978677361 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3l : checkTree 57602132235424755886206198685365216 65740583 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3j
  · exact tq3k

private theorem tq3m : checkTree 57602132235424755886206198685365216 13871263013 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3n : checkTree 57602132235424755886206198685365216 2316500923171 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3o : checkTree 57602132235424755886206198685365216 13871263013 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3m
  · exact tq3n

private theorem tq3p : checkTree 57602132235424755886206198685365216 65740583 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3l
  · exact tq3o

private theorem tq3q : checkTree 57602132235424755886206198685365216 18473103823 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3r : checkTree 57602132235424755886206198685365216 3085008338441 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3s : checkTree 57602132235424755886206198685365216 18473103823 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3q
  · exact tq3r

private theorem tq3t : checkTree 57602132235424755886206198685365216 3897824906653 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3u : checkTree 57602132235424755886206198685365216 650936759411051 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3v : checkTree 57602132235424755886206198685365216 3897824906653 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3t
  · exact tq3u

private theorem tq3w : checkTree 57602132235424755886206198685365216 18473103823 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3s
  · exact tq3v

private theorem tq3x : checkTree 57602132235424755886206198685365216 65740583 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3p
  · exact tq3w

private theorem tq3y : checkTree 57602132235424755886206198685365216 27676785443 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq3z : checkTree 57602132235424755886206198685365216 4622023168981 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq40 : checkTree 57602132235424755886206198685365216 27676785443 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3y
  · exact tq3z

private theorem tq41 : checkTree 57602132235424755886206198685365216 5839801728473 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq42 : checkTree 57602132235424755886206198685365216 975246888654991 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq43 : checkTree 57602132235424755886206198685365216 5839801728473 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq41
  · exact tq42

private theorem tq44 : checkTree 57602132235424755886206198685365216 27676785443 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq40
  · exact tq43

private theorem tq45 : checkTree 57602132235424755886206198685365216 7777176709483 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq46 : checkTree 57602132235424755886206198685365216 1298788510483661 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq47 : checkTree 57602132235424755886206198685365216 7777176709483 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq45
  · exact tq46

private theorem tq48 : checkTree 57602132235424755886206198685365216 1640984285700913 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq49 : checkTree 57602132235424755886206198685365216 274044375712052471 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4a : checkTree 57602132235424755886206198685365216 1640984285700913 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq48
  · exact tq49

private theorem tq4b : checkTree 57602132235424755886206198685365216 7777176709483 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq47
  · exact tq4a

private theorem tq4c : checkTree 57602132235424755886206198685365216 27676785443 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq44
  · exact tq4b

private theorem tq4d : checkTree 57602132235424755886206198685365216 65740583 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3x
  · exact tq4c

private theorem tq4e : checkTree 57602132235424755886206198685365216 93811811941 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4f : checkTree 57602132235424755886206198685365216 15666572594147 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4g : checkTree 57602132235424755886206198685365216 93811811941 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4e
  · exact tq4f

private theorem tq4h : checkTree 57602132235424755886206198685365216 19794292319551 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4i : checkTree 57602132235424755886206198685365216 3305646817365017 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4j : checkTree 57602132235424755886206198685365216 19794292319551 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4h
  · exact tq4i

private theorem tq4k : checkTree 57602132235424755886206198685365216 93811811941 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4g
  · exact tq4j

private theorem tq4l : checkTree 57602132235424755886206198685365216 26361119155421 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4m : checkTree 57602132235424755886206198685365216 4402306898955307 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4n : checkTree 57602132235424755886206198685365216 26361119155421 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4l
  · exact tq4m

private theorem tq4o : checkTree 57602132235424755886206198685365216 5562196141793831 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4p : checkTree 57602132235424755886206198685365216 928886755679569777 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4q : checkTree 57602132235424755886206198685365216 5562196141793831 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4o
  · exact tq4p

private theorem tq4r : checkTree 57602132235424755886206198685365216 26361119155421 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4n
  · exact tq4q

private theorem tq4s : checkTree 57602132235424755886206198685365216 93811811941 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4k
  · exact tq4r

private theorem tq4t : checkTree 57602132235424755886206198685365216 39494772827161 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4u : checkTree 57602132235424755886206198685365216 6595627062135887 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4v : checkTree 57602132235424755886206198685365216 39494772827161 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4t
  · exact tq4u

private theorem tq4w : checkTree 57602132235424755886206198685365216 8333397066530971 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4x : checkTree 57602132235424755886206198685365216 1391677310110672157 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq4y : checkTree 57602132235424755886206198685365216 8333397066530971 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4w
  · exact tq4x

private theorem tq4z : checkTree 57602132235424755886206198685365216 39494772827161 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4v
  · exact tq4y

private theorem tq50 : checkTree 57602132235424755886206198685365216 11098031164432241 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq51 : checkTree 57602132235424755886206198685365216 1853371204460184247 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq52 : checkTree 57602132235424755886206198685365216 11098031164432241 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq50
  · exact tq51

private theorem tq53 : checkTree 57602132235424755886206198685365216 2341684575695202851 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq54 : checkTree 57602132235424755886206198685365216 11098031164432241 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq52
  · exact tq53

private theorem tq55 : checkTree 57602132235424755886206198685365216 39494772827161 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4z
  · exact tq54

private theorem tq56 : checkTree 57602132235424755886206198685365216 93811811941 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4s
  · exact tq55

private theorem tq57 : checkTree 57602132235424755886206198685365216 65740583 [(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq4d
  · exact tq56

private theorem tq58 : checkTree 57602132235424755886206198685365216 953435675249 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq59 : checkTree 57602132235424755886206198685365216 159223757766583 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5a : checkTree 57602132235424755886206198685365216 953435675249 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq58
  · exact tq59

private theorem tq5b : checkTree 57602132235424755886206198685365216 201174927477539 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5c : checkTree 57602132235424755886206198685365216 33596212888749013 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5d : checkTree 57602132235424755886206198685365216 201174927477539 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5b
  · exact tq5c

private theorem tq5e : checkTree 57602132235424755886206198685365216 953435675249 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5a
  · exact tq5d

private theorem tq5f : checkTree 57602132235424755886206198685365216 267915424744969 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5g : checkTree 57602132235424755886206198685365216 44741875932409823 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5h : checkTree 57602132235424755886206198685365216 267915424744969 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5f
  · exact tq5g

private theorem tq5i : checkTree 57602132235424755886206198685365216 56530154621188459 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5j : checkTree 57602132235424755886206198685365216 9440535821738472653 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5k : checkTree 57602132235424755886206198685365216 56530154621188459 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5i
  · exact tq5j

private theorem tq5l : checkTree 57602132235424755886206198685365216 267915424744969 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5h
  · exact tq5k

private theorem tq5m : checkTree 57602132235424755886206198685365216 953435675249 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5e
  · exact tq5l

private theorem tq5n : checkTree 57602132235424755886206198685365216 401396419279829 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5o : checkTree 57602132235424755886206198685365216 67033202019731443 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5p : checkTree 57602132235424755886206198685365216 401396419279829 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5n
  · exact tq5o

private theorem tq5q : checkTree 57602132235424755886206198685365216 84694644468043919 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5r : checkTree 57602132235424755886206198685365216 14144005626163334473 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5s : checkTree 57602132235424755886206198685365216 84694644468043919 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5q
  · exact tq5r

private theorem tq5t : checkTree 57602132235424755886206198685365216 401396419279829 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5p
  · exact tq5s

private theorem tq5u : checkTree 57602132235424755886206198685365216 112792393817631949 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5v : checkTree 57602132235424755886206198685365216 401396419279829 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5t
  · exact tq5u

private theorem tq5w : checkTree 57602132235424755886206198685365216 953435675249 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5m
  · exact tq5v

private theorem tq5x : checkTree 57602132235424755886206198685365216 1360552708580323 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5y : checkTree 57602132235424755886206198685365216 227212302332913941 [(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq5z : checkTree 57602132235424755886206198685365216 1360552708580323 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5x
  · exact tq5y

private theorem tq60 : checkTree 57602132235424755886206198685365216 287076621510448153 [(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq61 : checkTree 57602132235424755886206198685365216 1360552708580323 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5z
  · exact tq60

private theorem tq62 : checkTree 57602132235424755886206198685365216 382315311111070763 [(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq63 : checkTree 57602132235424755886206198685365216 1360552708580323 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq61
  · exact tq62

private theorem tq64 : checkTree 57602132235424755886206198685365216 572792690312315983 [(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  decide +kernel

private theorem tq65 : checkTree 57602132235424755886206198685365216 1360552708580323 [(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq63
  · exact tq64

private theorem tq66 : checkTree 57602132235424755886206198685365216 953435675249 [(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq5w
  · exact tq65

private theorem tq67 : checkTree 57602132235424755886206198685365216 65740583 [(14503,1),(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq57
  · exact tq66

private theorem tree168 : checkTree 57602132235424755886206198685365216 1 [(65740583,1),(14503,1),(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq3i
  · exact tq67

private theorem cert168 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 168 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 168 : ℤ) ∧ (p+q+d)%2=0 := by
  rw [show Nat.fib 168 = 57602132235424755886206198685365216 by decide]
  apply certificate [(65740583,1),(14503,1),(1427,1),(421,1),(281,1),(211,1),(167,1),(83,1),(29,1),(23,1),(13,1),(7,2),(3,2),(2,5)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact tree168

private theorem tq68 : checkTree 18547707689471986212190138521399707760 1 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq69 : checkTree 18547707689471986212190138521399707760 107 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6a : checkTree 18547707689471986212190138521399707760 6527 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6b : checkTree 18547707689471986212190138521399707760 267607 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6c : checkTree 18547707689471986212190138521399707760 6527 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6a
  · exact tq6b

private theorem tq6d : checkTree 18547707689471986212190138521399707760 107 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq69
  · exact tq6c

private theorem tq6e : checkTree 18547707689471986212190138521399707760 1 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq68
  · exact tq6d

private theorem tq6f : checkTree 18547707689471986212190138521399707760 181 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6g : checkTree 18547707689471986212190138521399707760 11041 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6h : checkTree 18547707689471986212190138521399707760 452681 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6i : checkTree 18547707689471986212190138521399707760 11041 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6g
  · exact tq6h

private theorem tq6j : checkTree 18547707689471986212190138521399707760 181 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6f
  · exact tq6i

private theorem tq6k : checkTree 18547707689471986212190138521399707760 19367 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6l : checkTree 18547707689471986212190138521399707760 794047 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6m : checkTree 18547707689471986212190138521399707760 19367 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6k
  · exact tq6l

private theorem tq6n : checkTree 18547707689471986212190138521399707760 1181387 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6o : checkTree 18547707689471986212190138521399707760 48436867 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6p : checkTree 18547707689471986212190138521399707760 1181387 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6n
  · exact tq6o

private theorem tq6q : checkTree 18547707689471986212190138521399707760 19367 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6m
  · exact tq6p

private theorem tq6r : checkTree 18547707689471986212190138521399707760 181 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6j
  · exact tq6q

private theorem tq6s : checkTree 18547707689471986212190138521399707760 1 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6e
  · exact tq6r

private theorem tq6t : checkTree 18547707689471986212190138521399707760 541 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6u : checkTree 18547707689471986212190138521399707760 22181 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6v : checkTree 18547707689471986212190138521399707760 541 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6t
  · exact tq6u

private theorem tq6w : checkTree 18547707689471986212190138521399707760 33001 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6x : checkTree 18547707689471986212190138521399707760 1353041 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq6y : checkTree 18547707689471986212190138521399707760 33001 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6w
  · exact tq6x

private theorem tq6z : checkTree 18547707689471986212190138521399707760 541 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6v
  · exact tq6y

private theorem tq70 : checkTree 18547707689471986212190138521399707760 57887 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq71 : checkTree 18547707689471986212190138521399707760 2373367 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq72 : checkTree 18547707689471986212190138521399707760 57887 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq70
  · exact tq71

private theorem tq73 : checkTree 18547707689471986212190138521399707760 3531107 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq74 : checkTree 18547707689471986212190138521399707760 144775387 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq75 : checkTree 18547707689471986212190138521399707760 3531107 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq73
  · exact tq74

private theorem tq76 : checkTree 18547707689471986212190138521399707760 57887 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq72
  · exact tq75

private theorem tq77 : checkTree 18547707689471986212190138521399707760 541 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6z
  · exact tq76

private theorem tq78 : checkTree 18547707689471986212190138521399707760 97921 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq79 : checkTree 18547707689471986212190138521399707760 4014761 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7a : checkTree 18547707689471986212190138521399707760 97921 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq78
  · exact tq79

private theorem tq7b : checkTree 18547707689471986212190138521399707760 5973181 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7c : checkTree 18547707689471986212190138521399707760 244900421 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7d : checkTree 18547707689471986212190138521399707760 5973181 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7b
  · exact tq7c

private theorem tq7e : checkTree 18547707689471986212190138521399707760 97921 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7a
  · exact tq7d

private theorem tq7f : checkTree 18547707689471986212190138521399707760 10477547 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7g : checkTree 18547707689471986212190138521399707760 429579427 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7h : checkTree 18547707689471986212190138521399707760 10477547 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7f
  · exact tq7g

private theorem tq7i : checkTree 18547707689471986212190138521399707760 639130367 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7j : checkTree 18547707689471986212190138521399707760 26204345047 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7k : checkTree 18547707689471986212190138521399707760 639130367 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7i
  · exact tq7j

private theorem tq7l : checkTree 18547707689471986212190138521399707760 10477547 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7h
  · exact tq7k

private theorem tq7m : checkTree 18547707689471986212190138521399707760 97921 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7e
  · exact tq7l

private theorem tq7n : checkTree 18547707689471986212190138521399707760 541 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq77
  · exact tq7m

private theorem tq7o : checkTree 18547707689471986212190138521399707760 1 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq6s
  · exact tq7n

private theorem tq7p : checkTree 18547707689471986212190138521399707760 2521 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7q : checkTree 18547707689471986212190138521399707760 103361 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7r : checkTree 18547707689471986212190138521399707760 2521 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7p
  · exact tq7q

private theorem tq7s : checkTree 18547707689471986212190138521399707760 153781 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7t : checkTree 18547707689471986212190138521399707760 6305021 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7u : checkTree 18547707689471986212190138521399707760 153781 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7s
  · exact tq7t

private theorem tq7v : checkTree 18547707689471986212190138521399707760 2521 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7r
  · exact tq7u

private theorem tq7w : checkTree 18547707689471986212190138521399707760 269747 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7x : checkTree 18547707689471986212190138521399707760 11059627 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq7y : checkTree 18547707689471986212190138521399707760 269747 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7w
  · exact tq7x

private theorem tq7z : checkTree 18547707689471986212190138521399707760 16454567 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq80 : checkTree 18547707689471986212190138521399707760 674637247 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq81 : checkTree 18547707689471986212190138521399707760 16454567 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7z
  · exact tq80

private theorem tq82 : checkTree 18547707689471986212190138521399707760 269747 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7y
  · exact tq81

private theorem tq83 : checkTree 18547707689471986212190138521399707760 2521 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7v
  · exact tq82

private theorem tq84 : checkTree 18547707689471986212190138521399707760 456301 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq85 : checkTree 18547707689471986212190138521399707760 18708341 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq86 : checkTree 18547707689471986212190138521399707760 456301 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq84
  · exact tq85

private theorem tq87 : checkTree 18547707689471986212190138521399707760 27834361 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq88 : checkTree 18547707689471986212190138521399707760 1141208801 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq89 : checkTree 18547707689471986212190138521399707760 27834361 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq87
  · exact tq88

private theorem tq8a : checkTree 18547707689471986212190138521399707760 456301 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq86
  · exact tq89

private theorem tq8b : checkTree 18547707689471986212190138521399707760 48824207 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8c : checkTree 18547707689471986212190138521399707760 2001792487 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8d : checkTree 18547707689471986212190138521399707760 48824207 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8b
  · exact tq8c

private theorem tq8e : checkTree 18547707689471986212190138521399707760 2978276627 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8f : checkTree 18547707689471986212190138521399707760 122109341707 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8g : checkTree 18547707689471986212190138521399707760 2978276627 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8e
  · exact tq8f

private theorem tq8h : checkTree 18547707689471986212190138521399707760 48824207 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8d
  · exact tq8g

private theorem tq8i : checkTree 18547707689471986212190138521399707760 456301 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8a
  · exact tq8h

private theorem tq8j : checkTree 18547707689471986212190138521399707760 2521 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq83
  · exact tq8i

private theorem tq8k : checkTree 18547707689471986212190138521399707760 1363861 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8l : checkTree 18547707689471986212190138521399707760 55918301 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8m : checkTree 18547707689471986212190138521399707760 1363861 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8k
  · exact tq8l

private theorem tq8n : checkTree 18547707689471986212190138521399707760 83195521 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8o : checkTree 18547707689471986212190138521399707760 3411016361 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8p : checkTree 18547707689471986212190138521399707760 83195521 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8n
  · exact tq8o

private theorem tq8q : checkTree 18547707689471986212190138521399707760 1363861 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8m
  · exact tq8p

private theorem tq8r : checkTree 18547707689471986212190138521399707760 145933127 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8s : checkTree 18547707689471986212190138521399707760 5983258207 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8t : checkTree 18547707689471986212190138521399707760 145933127 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8r
  · exact tq8s

private theorem tq8u : checkTree 18547707689471986212190138521399707760 8901920747 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8v : checkTree 18547707689471986212190138521399707760 364978750627 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq8w : checkTree 18547707689471986212190138521399707760 8901920747 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8u
  · exact tq8v

private theorem tq8x : checkTree 18547707689471986212190138521399707760 145933127 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8t
  · exact tq8w

private theorem tq8y : checkTree 18547707689471986212190138521399707760 1363861 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8q
  · exact tq8x

private theorem tq8z : checkTree 18547707689471986212190138521399707760 246858841 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq90 : checkTree 18547707689471986212190138521399707760 10121212481 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq91 : checkTree 18547707689471986212190138521399707760 246858841 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8z
  · exact tq90

private theorem tq92 : checkTree 18547707689471986212190138521399707760 15058389301 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq93 : checkTree 18547707689471986212190138521399707760 617393961341 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq94 : checkTree 18547707689471986212190138521399707760 15058389301 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq92
  · exact tq93

private theorem tq95 : checkTree 18547707689471986212190138521399707760 246858841 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq91
  · exact tq94

private theorem tq96 : checkTree 18547707689471986212190138521399707760 26413895987 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq97 : checkTree 18547707689471986212190138521399707760 1082969735467 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq98 : checkTree 18547707689471986212190138521399707760 26413895987 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq96
  · exact tq97

private theorem tq99 : checkTree 18547707689471986212190138521399707760 1611247655207 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9a : checkTree 18547707689471986212190138521399707760 66061153863487 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9b : checkTree 18547707689471986212190138521399707760 1611247655207 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq99
  · exact tq9a

private theorem tq9c : checkTree 18547707689471986212190138521399707760 26413895987 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq98
  · exact tq9b

private theorem tq9d : checkTree 18547707689471986212190138521399707760 246858841 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq95
  · exact tq9c

private theorem tq9e : checkTree 18547707689471986212190138521399707760 1363861 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8y
  · exact tq9d

private theorem tq9f : checkTree 18547707689471986212190138521399707760 2521 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq8j
  · exact tq9e

private theorem tq9g : checkTree 18547707689471986212190138521399707760 1 [(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq7o
  · exact tq9f

private theorem tq9h : checkTree 18547707689471986212190138521399707760 109441 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9i : checkTree 18547707689471986212190138521399707760 4487081 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9j : checkTree 18547707689471986212190138521399707760 109441 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9h
  · exact tq9i

private theorem tq9k : checkTree 18547707689471986212190138521399707760 6675901 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9l : checkTree 18547707689471986212190138521399707760 273711941 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9m : checkTree 18547707689471986212190138521399707760 6675901 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9k
  · exact tq9l

private theorem tq9n : checkTree 18547707689471986212190138521399707760 109441 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9j
  · exact tq9m

private theorem tq9o : checkTree 18547707689471986212190138521399707760 11710187 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9p : checkTree 18547707689471986212190138521399707760 480117667 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9q : checkTree 18547707689471986212190138521399707760 11710187 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9o
  · exact tq9p

private theorem tq9r : checkTree 18547707689471986212190138521399707760 714321407 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9s : checkTree 18547707689471986212190138521399707760 29287177687 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9t : checkTree 18547707689471986212190138521399707760 714321407 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9r
  · exact tq9s

private theorem tq9u : checkTree 18547707689471986212190138521399707760 11710187 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9q
  · exact tq9t

private theorem tq9v : checkTree 18547707689471986212190138521399707760 109441 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9n
  · exact tq9u

private theorem tq9w : checkTree 18547707689471986212190138521399707760 19808821 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9x : checkTree 18547707689471986212190138521399707760 812161661 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tq9y : checkTree 18547707689471986212190138521399707760 19808821 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9w
  · exact tq9x

private theorem tq9z : checkTree 18547707689471986212190138521399707760 1208338081 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa0 : checkTree 18547707689471986212190138521399707760 49541861321 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa1 : checkTree 18547707689471986212190138521399707760 1208338081 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9z
  · exact tqa0

private theorem tqa2 : checkTree 18547707689471986212190138521399707760 19808821 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9y
  · exact tqa1

private theorem tqa3 : checkTree 18547707689471986212190138521399707760 2119543847 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa4 : checkTree 18547707689471986212190138521399707760 86901297727 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa5 : checkTree 18547707689471986212190138521399707760 2119543847 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqa3
  · exact tqa4

private theorem tqa6 : checkTree 18547707689471986212190138521399707760 129292174667 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa7 : checkTree 18547707689471986212190138521399707760 5300979161347 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqa8 : checkTree 18547707689471986212190138521399707760 129292174667 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqa6
  · exact tqa7

private theorem tqa9 : checkTree 18547707689471986212190138521399707760 2119543847 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqa5
  · exact tqa8

private theorem tqaa : checkTree 18547707689471986212190138521399707760 19808821 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqa2
  · exact tqa9

private theorem tqab : checkTree 18547707689471986212190138521399707760 109441 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9v
  · exact tqaa

private theorem tqac : checkTree 18547707689471986212190138521399707760 59207581 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqad : checkTree 18547707689471986212190138521399707760 2427510821 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqae : checkTree 18547707689471986212190138521399707760 59207581 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqac
  · exact tqad

private theorem tqaf : checkTree 18547707689471986212190138521399707760 3611662441 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqag : checkTree 18547707689471986212190138521399707760 148078160081 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqah : checkTree 18547707689471986212190138521399707760 3611662441 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqaf
  · exact tqag

private theorem tqai : checkTree 18547707689471986212190138521399707760 59207581 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqae
  · exact tqah

private theorem tqaj : checkTree 18547707689471986212190138521399707760 6335211167 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqak : checkTree 18547707689471986212190138521399707760 259743657847 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqal : checkTree 18547707689471986212190138521399707760 6335211167 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqaj
  · exact tqak

private theorem tqam : checkTree 18547707689471986212190138521399707760 386447881187 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqan : checkTree 18547707689471986212190138521399707760 15844363128667 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqao : checkTree 18547707689471986212190138521399707760 386447881187 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqam
  · exact tqan

private theorem tqap : checkTree 18547707689471986212190138521399707760 6335211167 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqal
  · exact tqao

private theorem tqaq : checkTree 18547707689471986212190138521399707760 59207581 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqai
  · exact tqap

private theorem tqar : checkTree 18547707689471986212190138521399707760 10716572161 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqas : checkTree 18547707689471986212190138521399707760 439379458601 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqat : checkTree 18547707689471986212190138521399707760 10716572161 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqar
  · exact tqas

private theorem tqau : checkTree 18547707689471986212190138521399707760 653710901821 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqav : checkTree 18547707689471986212190138521399707760 26802146974661 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqaw : checkTree 18547707689471986212190138521399707760 653710901821 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqau
  · exact tqav

private theorem tqax : checkTree 18547707689471986212190138521399707760 10716572161 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqat
  · exact tqaw

private theorem tqay : checkTree 18547707689471986212190138521399707760 1146673221227 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqaz : checkTree 18547707689471986212190138521399707760 47013602070307 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqb0 : checkTree 18547707689471986212190138521399707760 1146673221227 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqay
  · exact tqaz

private theorem tqb1 : checkTree 18547707689471986212190138521399707760 69947066494847 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqb2 : checkTree 18547707689471986212190138521399707760 2867829726288727 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqb3 : checkTree 18547707689471986212190138521399707760 69947066494847 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqb1
  · exact tqb2

private theorem tqb4 : checkTree 18547707689471986212190138521399707760 1146673221227 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqb0
  · exact tqb3

private theorem tqb5 : checkTree 18547707689471986212190138521399707760 10716572161 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqax
  · exact tqb4

private theorem tqb6 : checkTree 18547707689471986212190138521399707760 59207581 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqaq
  · exact tqb5

private theorem tqb7 : checkTree 18547707689471986212190138521399707760 109441 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqab
  · exact tqb6

private theorem tqb8 : checkTree 18547707689471986212190138521399707760 275900761 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqb9 : checkTree 18547707689471986212190138521399707760 11311931201 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqba : checkTree 18547707689471986212190138521399707760 275900761 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqb8
  · exact tqb9

private theorem tqbb : checkTree 18547707689471986212190138521399707760 16829946421 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbc : checkTree 18547707689471986212190138521399707760 690027803261 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbd : checkTree 18547707689471986212190138521399707760 16829946421 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbb
  · exact tqbc

private theorem tqbe : checkTree 18547707689471986212190138521399707760 275900761 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqba
  · exact tqbd

private theorem tqbf : checkTree 18547707689471986212190138521399707760 29521381427 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbg : checkTree 18547707689471986212190138521399707760 1210376638507 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbh : checkTree 18547707689471986212190138521399707760 29521381427 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbf
  · exact tqbg

private theorem tqbi : checkTree 18547707689471986212190138521399707760 1800804267047 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbj : checkTree 18547707689471986212190138521399707760 73832974948927 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbk : checkTree 18547707689471986212190138521399707760 1800804267047 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbi
  · exact tqbj

private theorem tqbl : checkTree 18547707689471986212190138521399707760 29521381427 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbh
  · exact tqbk

private theorem tqbm : checkTree 18547707689471986212190138521399707760 275900761 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbe
  · exact tqbl

private theorem tqbn : checkTree 18547707689471986212190138521399707760 49938037741 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbo : checkTree 18547707689471986212190138521399707760 2047459547381 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbp : checkTree 18547707689471986212190138521399707760 49938037741 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbn
  · exact tqbo

private theorem tqbq : checkTree 18547707689471986212190138521399707760 3046220302201 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbr : checkTree 18547707689471986212190138521399707760 124895032390241 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbs : checkTree 18547707689471986212190138521399707760 3046220302201 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbq
  · exact tqbr

private theorem tqbt : checkTree 18547707689471986212190138521399707760 49938037741 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbp
  · exact tqbs

private theorem tqbu : checkTree 18547707689471986212190138521399707760 5343370038287 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbv : checkTree 18547707689471986212190138521399707760 219078171569767 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbw : checkTree 18547707689471986212190138521399707760 5343370038287 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbu
  · exact tqbv

private theorem tqbx : checkTree 18547707689471986212190138521399707760 325945572335507 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqby : checkTree 18547707689471986212190138521399707760 13363768465755787 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqbz : checkTree 18547707689471986212190138521399707760 325945572335507 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbx
  · exact tqby

private theorem tqc0 : checkTree 18547707689471986212190138521399707760 5343370038287 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbw
  · exact tqbz

private theorem tqc1 : checkTree 18547707689471986212190138521399707760 49938037741 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbt
  · exact tqc0

private theorem tqc2 : checkTree 18547707689471986212190138521399707760 275900761 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqbm
  · exact tqc1

private theorem tqc3 : checkTree 18547707689471986212190138521399707760 149262311701 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqc4 : checkTree 18547707689471986212190138521399707760 6119754779741 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqc5 : checkTree 18547707689471986212190138521399707760 149262311701 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqc3
  · exact tqc4

private theorem tqc6 : checkTree 18547707689471986212190138521399707760 9105001013761 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqc7 : checkTree 18547707689471986212190138521399707760 373305041564201 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqc8 : checkTree 18547707689471986212190138521399707760 9105001013761 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqc6
  · exact tqc7

private theorem tqc9 : checkTree 18547707689471986212190138521399707760 149262311701 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqc5
  · exact tqc8

private theorem tqca : checkTree 18547707689471986212190138521399707760 15971067352007 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcb : checkTree 18547707689471986212190138521399707760 654813761432287 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcc : checkTree 18547707689471986212190138521399707760 15971067352007 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqca
  · exact tqcb

private theorem tqcd : checkTree 18547707689471986212190138521399707760 974235108472427 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqce : checkTree 18547707689471986212190138521399707760 39943639447369507 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcf : checkTree 18547707689471986212190138521399707760 974235108472427 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcd
  · exact tqce

private theorem tqcg : checkTree 18547707689471986212190138521399707760 15971067352007 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcc
  · exact tqcf

private theorem tqch : checkTree 18547707689471986212190138521399707760 149262311701 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqc9
  · exact tqcg

private theorem tqci : checkTree 18547707689471986212190138521399707760 27016478417881 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcj : checkTree 18547707689471986212190138521399707760 1107675615133121 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqck : checkTree 18547707689471986212190138521399707760 27016478417881 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqci
  · exact tqcj

private theorem tqcl : checkTree 18547707689471986212190138521399707760 1648005183490741 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcm : checkTree 18547707689471986212190138521399707760 67568212523120381 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcn : checkTree 18547707689471986212190138521399707760 1648005183490741 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcl
  · exact tqcm

private theorem tqco : checkTree 18547707689471986212190138521399707760 27016478417881 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqck
  · exact tqcn

private theorem tqcp : checkTree 18547707689471986212190138521399707760 2890763190713267 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcq : checkTree 18547707689471986212190138521399707760 118521290819243947 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcr : checkTree 18547707689471986212190138521399707760 2890763190713267 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcp
  · exact tqcq

private theorem tqcs : checkTree 18547707689471986212190138521399707760 176336554633509287 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqct : checkTree 18547707689471986212190138521399707760 7229798739973880767 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqcu : checkTree 18547707689471986212190138521399707760 176336554633509287 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcs
  · exact tqct

private theorem tqcv : checkTree 18547707689471986212190138521399707760 2890763190713267 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqcr
  · exact tqcu

private theorem tqcw : checkTree 18547707689471986212190138521399707760 27016478417881 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqco
  · exact tqcv

private theorem tqcx : checkTree 18547707689471986212190138521399707760 149262311701 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqch
  · exact tqcw

private theorem tqcy : checkTree 18547707689471986212190138521399707760 275900761 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqc2
  · exact tqcx

private theorem tqcz : checkTree 18547707689471986212190138521399707760 109441 [(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqb7
  · exact tqcy

private theorem tqd0 : checkTree 18547707689471986212190138521399707760 1 [(109441,1),(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq9g
  · exact tqcz

private theorem tqd1 : checkTree 18547707689471986212190138521399707760 10783342081 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqd2 : checkTree 18547707689471986212190138521399707760 442117025321 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqd3 : checkTree 18547707689471986212190138521399707760 10783342081 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd1
  · exact tqd2

private theorem tqd4 : checkTree 18547707689471986212190138521399707760 657783866941 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqd5 : checkTree 18547707689471986212190138521399707760 26969138544581 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqd6 : checkTree 18547707689471986212190138521399707760 657783866941 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd4
  · exact tqd5

private theorem tqd7 : checkTree 18547707689471986212190138521399707760 10783342081 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd3
  · exact tqd6

private theorem tqd8 : checkTree 18547707689471986212190138521399707760 1153817602667 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqd9 : checkTree 18547707689471986212190138521399707760 47306521709347 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqda : checkTree 18547707689471986212190138521399707760 1153817602667 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd8
  · exact tqd9

private theorem tqdb : checkTree 18547707689471986212190138521399707760 70382873762687 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdc : checkTree 18547707689471986212190138521399707760 2885697824270167 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdd : checkTree 18547707689471986212190138521399707760 70382873762687 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdb
  · exact tqdc

private theorem tqde : checkTree 18547707689471986212190138521399707760 1153817602667 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqda
  · exact tqdd

private theorem tqdf : checkTree 18547707689471986212190138521399707760 10783342081 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd7
  · exact tqde

private theorem tqdg : checkTree 18547707689471986212190138521399707760 1951784916661 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdh : checkTree 18547707689471986212190138521399707760 80023181583101 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdi : checkTree 18547707689471986212190138521399707760 1951784916661 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdg
  · exact tqdh

private theorem tqdj : checkTree 18547707689471986212190138521399707760 119058879916321 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdk : checkTree 18547707689471986212190138521399707760 4881414076569161 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdl : checkTree 18547707689471986212190138521399707760 119058879916321 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdj
  · exact tqdk

private theorem tqdm : checkTree 18547707689471986212190138521399707760 1951784916661 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdi
  · exact tqdl

private theorem tqdn : checkTree 18547707689471986212190138521399707760 208840986082727 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdo : checkTree 18547707689471986212190138521399707760 8562480429391807 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdp : checkTree 18547707689471986212190138521399707760 208840986082727 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdn
  · exact tqdo

private theorem tqdq : checkTree 18547707689471986212190138521399707760 12739300151046347 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdr : checkTree 18547707689471986212190138521399707760 522311306192900227 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqds : checkTree 18547707689471986212190138521399707760 12739300151046347 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdq
  · exact tqdr

private theorem tqdt : checkTree 18547707689471986212190138521399707760 208840986082727 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdp
  · exact tqds

private theorem tqdu : checkTree 18547707689471986212190138521399707760 1951784916661 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdm
  · exact tqdt

private theorem tqdv : checkTree 18547707689471986212190138521399707760 10783342081 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdf
  · exact tqdu

private theorem tqdw : checkTree 18547707689471986212190138521399707760 5833788065821 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdx : checkTree 18547707689471986212190138521399707760 239185310698661 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqdy : checkTree 18547707689471986212190138521399707760 5833788065821 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdw
  · exact tqdx

private theorem tqdz : checkTree 18547707689471986212190138521399707760 355861072015081 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe0 : checkTree 18547707689471986212190138521399707760 14590303952618321 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe1 : checkTree 18547707689471986212190138521399707760 355861072015081 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdz
  · exact tqe0

private theorem tqe2 : checkTree 18547707689471986212190138521399707760 5833788065821 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdy
  · exact tqe1

private theorem tqe3 : checkTree 18547707689471986212190138521399707760 624215323042847 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe4 : checkTree 18547707689471986212190138521399707760 25592828244756727 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe5 : checkTree 18547707689471986212190138521399707760 624215323042847 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqe3
  · exact tqe4

private theorem tqe6 : checkTree 18547707689471986212190138521399707760 38077134705613667 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe7 : checkTree 18547707689471986212190138521399707760 1561162522930160347 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqe8 : checkTree 18547707689471986212190138521399707760 38077134705613667 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqe6
  · exact tqe7

private theorem tqe9 : checkTree 18547707689471986212190138521399707760 624215323042847 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqe5
  · exact tqe8

private theorem tqea : checkTree 18547707689471986212190138521399707760 5833788065821 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqe2
  · exact tqe9

private theorem tqeb : checkTree 18547707689471986212190138521399707760 1055915639913601 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqec : checkTree 18547707689471986212190138521399707760 43292541236457641 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqed : checkTree 18547707689471986212190138521399707760 1055915639913601 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqeb
  · exact tqec

private theorem tqee : checkTree 18547707689471986212190138521399707760 64410854034729661 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqef : checkTree 18547707689471986212190138521399707760 2640845015423916101 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqeg : checkTree 18547707689471986212190138521399707760 64410854034729661 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqee
  · exact tqef

private theorem tqeh : checkTree 18547707689471986212190138521399707760 1055915639913601 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqed
  · exact tqeg

private theorem tqei : checkTree 18547707689471986212190138521399707760 112982973470755307 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqej : checkTree 18547707689471986212190138521399707760 4632301912300967587 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqek : checkTree 18547707689471986212190138521399707760 112982973470755307 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqei
  · exact tqej

private theorem tqel : checkTree 18547707689471986212190138521399707760 6891961381716073727 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqem : checkTree 18547707689471986212190138521399707760 112982973470755307 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqek
  · exact tqel

private theorem tqen : checkTree 18547707689471986212190138521399707760 1055915639913601 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqeh
  · exact tqem

private theorem tqeo : checkTree 18547707689471986212190138521399707760 5833788065821 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqea
  · exact tqen

private theorem tqep : checkTree 18547707689471986212190138521399707760 10783342081 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqdv
  · exact tqeo

private theorem tqeq : checkTree 18547707689471986212190138521399707760 27184805386201 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqer : checkTree 18547707689471986212190138521399707760 1114577020834241 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqes : checkTree 18547707689471986212190138521399707760 27184805386201 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqeq
  · exact tqer

private theorem tqet : checkTree 18547707689471986212190138521399707760 1658273128558261 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqeu : checkTree 18547707689471986212190138521399707760 67989198270888701 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqev : checkTree 18547707689471986212190138521399707760 1658273128558261 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqet
  · exact tqeu

private theorem tqew : checkTree 18547707689471986212190138521399707760 27184805386201 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqes
  · exact tqev

private theorem tqex : checkTree 18547707689471986212190138521399707760 2908774176323507 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqey : checkTree 18547707689471986212190138521399707760 119259741229263787 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqez : checkTree 18547707689471986212190138521399707760 2908774176323507 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqex
  · exact tqey

private theorem tqf0 : checkTree 18547707689471986212190138521399707760 177435224755733927 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqf1 : checkTree 18547707689471986212190138521399707760 7274844214985091007 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqf2 : checkTree 18547707689471986212190138521399707760 177435224755733927 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf0
  · exact tqf1

private theorem tqf3 : checkTree 18547707689471986212190138521399707760 2908774176323507 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqez
  · exact tqf2

private theorem tqf4 : checkTree 18547707689471986212190138521399707760 27184805386201 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqew
  · exact tqf3

private theorem tqf5 : checkTree 18547707689471986212190138521399707760 4920449774902381 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqf6 : checkTree 18547707689471986212190138521399707760 201738440770997621 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqf7 : checkTree 18547707689471986212190138521399707760 4920449774902381 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf5
  · exact tqf6

private theorem tqf8 : checkTree 18547707689471986212190138521399707760 300147436269045241 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqf9 : checkTree 18547707689471986212190138521399707760 12306044887030854881 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfa : checkTree 18547707689471986212190138521399707760 300147436269045241 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf8
  · exact tqf9

private theorem tqfb : checkTree 18547707689471986212190138521399707760 4920449774902381 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf7
  · exact tqfa

private theorem tqfc : checkTree 18547707689471986212190138521399707760 526488125914554767 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfd : checkTree 18547707689471986212190138521399707760 21586013162496745447 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfe : checkTree 18547707689471986212190138521399707760 526488125914554767 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfc
  · exact tqfd

private theorem tqff : checkTree 18547707689471986212190138521399707760 32115775680787840787 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfg : checkTree 18547707689471986212190138521399707760 526488125914554767 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfe
  · exact tqff

private theorem tqfh : checkTree 18547707689471986212190138521399707760 4920449774902381 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfb
  · exact tqfg

private theorem tqfi : checkTree 18547707689471986212190138521399707760 27184805386201 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqf4
  · exact tqfh

private theorem tqfj : checkTree 18547707689471986212190138521399707760 14706979713934741 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfk : checkTree 18547707689471986212190138521399707760 602986168271324381 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfl : checkTree 18547707689471986212190138521399707760 14706979713934741 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfj
  · exact tqfk

private theorem tqfm : checkTree 18547707689471986212190138521399707760 897125762550019201 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfn : checkTree 18547707689471986212190138521399707760 36782156264550787241 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfo : checkTree 18547707689471986212190138521399707760 897125762550019201 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfm
  · exact tqfn

private theorem tqfp : checkTree 18547707689471986212190138521399707760 14706979713934741 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfl
  · exact tqfo

private theorem tqfq : checkTree 18547707689471986212190138521399707760 1573646829391017287 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfr : checkTree 18547707689471986212190138521399707760 64519520005031708767 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfs : checkTree 18547707689471986212190138521399707760 1573646829391017287 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfq
  · exact tqfr

private theorem tqft : checkTree 18547707689471986212190138521399707760 95992456592852054507 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfu : checkTree 18547707689471986212190138521399707760 1573646829391017287 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfs
  · exact tqft

private theorem tqfv : checkTree 18547707689471986212190138521399707760 14706979713934741 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfp
  · exact tqfu

private theorem tqfw : checkTree 18547707689471986212190138521399707760 2661963328222188121 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqfx : checkTree 18547707689471986212190138521399707760 14706979713934741 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfv
  · exact tqfw

private theorem tqfy : checkTree 18547707689471986212190138521399707760 27184805386201 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfi
  · exact tqfx

private theorem tqfz : checkTree 18547707689471986212190138521399707760 10783342081 [(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqep
  · exact tqfy

private theorem tqg0 : checkTree 18547707689471986212190138521399707760 1180139740686721 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg1 : checkTree 18547707689471986212190138521399707760 48385729368155561 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg2 : checkTree 18547707689471986212190138521399707760 1180139740686721 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg0
  · exact tqg1

private theorem tqg3 : checkTree 18547707689471986212190138521399707760 71988524181889981 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg4 : checkTree 18547707689471986212190138521399707760 2951529491457489221 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg5 : checkTree 18547707689471986212190138521399707760 71988524181889981 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg3
  · exact tqg4

private theorem tqg6 : checkTree 18547707689471986212190138521399707760 1180139740686721 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg2
  · exact tqg5

private theorem tqg7 : checkTree 18547707689471986212190138521399707760 126274952253479147 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg8 : checkTree 18547707689471986212190138521399707760 5177273042392645027 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqg9 : checkTree 18547707689471986212190138521399707760 126274952253479147 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg7
  · exact tqg8

private theorem tqga : checkTree 18547707689471986212190138521399707760 7702772087462227967 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgb : checkTree 18547707689471986212190138521399707760 126274952253479147 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg9
  · exact tqga

private theorem tqgc : checkTree 18547707689471986212190138521399707760 1180139740686721 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqg6
  · exact tqgb

private theorem tqgd : checkTree 18547707689471986212190138521399707760 213605293064296501 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqge : checkTree 18547707689471986212190138521399707760 8757817015636156541 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgf : checkTree 18547707689471986212190138521399707760 213605293064296501 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgd
  · exact tqge

private theorem tqgg : checkTree 18547707689471986212190138521399707760 13029922876922086561 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgh : checkTree 18547707689471986212190138521399707760 213605293064296501 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgf
  · exact tqgg

private theorem tqgi : checkTree 18547707689471986212190138521399707760 22855766357879725607 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgj : checkTree 18547707689471986212190138521399707760 213605293064296501 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgh
  · exact tqgi

private theorem tqgk : checkTree 18547707689471986212190138521399707760 1180139740686721 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgc
  · exact tqgj

private theorem tqgl : checkTree 18547707689471986212190138521399707760 638455599711516061 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgm : checkTree 18547707689471986212190138521399707760 26176679588172158501 [(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgn : checkTree 18547707689471986212190138521399707760 638455599711516061 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgl
  · exact tqgm

private theorem tqgo : checkTree 18547707689471986212190138521399707760 38945791582402479721 [(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgp : checkTree 18547707689471986212190138521399707760 638455599711516061 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgn
  · exact tqgo

private theorem tqgq : checkTree 18547707689471986212190138521399707760 68314749169132218527 [(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgr : checkTree 18547707689471986212190138521399707760 638455599711516061 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgp
  · exact tqgq

private theorem tqgs : checkTree 18547707689471986212190138521399707760 115560463547784407041 [(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgt : checkTree 18547707689471986212190138521399707760 638455599711516061 [(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgr
  · exact tqgs

private theorem tqgu : checkTree 18547707689471986212190138521399707760 1180139740686721 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgk
  · exact tqgt

private theorem tqgv : checkTree 18547707689471986212190138521399707760 2975132286271223641 [(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  decide +kernel

private theorem tqgw : checkTree 18547707689471986212190138521399707760 1180139740686721 [(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgu
  · exact tqgv

private theorem tqgx : checkTree 18547707689471986212190138521399707760 10783342081 [(109441,1),(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqfz
  · exact tqgw

private theorem tree180 : checkTree 18547707689471986212190138521399707760 1 [(10783342081,1),(109441,1),(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqd0
  · exact tqgx

private def bitsValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2*bitsValue bs + if b then 1 else 0

private def bitsPower {m : ℕ} (a : ZMod m) : List Bool → ZMod m
  | [] => 1
  | b::bs => (bitsPower a bs)^2 * if b then a else 1

private theorem bitsPowerCorrect {m : ℕ} (a : ZMod m) (bs : List Bool) :
    bitsPower a bs = a^bitsValue bs := by
  induction bs with
  | nil => simp [bitsPower,bitsValue]
  | cons b bs ih => cases b <;> simp [bitsPower,bitsValue,ih,pow_add,pow_mul,mul_comm] <;> simp only [← pow_mul, Nat.mul_comm]

private theorem primeCert10783342081 : Nat.Prime 10783342081 := by
  apply lucas_primality (a := 37)
  · rw [show 10783342081-1 = bitsValue [false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, true, false, false, false, false, false, true, false, true] by decide, ← bitsPowerCorrect]
    decide +kernel
  · intro q hq hd
    have he : 10783342081-1 = 2^9*3^4*5*7*17*19*23 := by decide
    rw [he] at hd
    repeat rw [hq.dvd_mul] at hd
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
      rcases hd with ((((((h | h) | h) | h) | h) | h) | h)
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp h
        tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (10783342081-1)/2 = bitsValue [false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, true, false, false, false, false, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/3 = bitsValue [false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, true, false, true, true, true, true, true, false, false, false, true, true, false, true, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/5 = bitsValue [false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/7 = bitsValue [false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, true, false, true, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/17 = bitsValue [false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/19 = bitsValue [false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (10783342081-1)/23 = bitsValue [false, false, false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, false, false, false, true, true, true, true, true, true, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel

private theorem cert180 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 180 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 180 : ℤ) ∧ (p+q+d)%2=0 := by
  rw [show Nat.fib 180 = 18547707689471986212190138521399707760 by decide]
  apply certificate [(10783342081,1),(109441,1),(2521,1),(541,1),(181,1),(107,1),(61,1),(41,1),(31,1),(19,1),(17,1),(11,1),(5,1),(3,3),(2,4)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact primeCert10783342081 | norm_num
  · exact tree180

private theorem tqgy : checkTree 5972304273877744135569338397692020533504 1 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqgz : checkTree 5972304273877744135569338397692020533504 1087 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh0 : checkTree 5972304273877744135569338397692020533504 835903 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh1 : checkTree 5972304273877744135569338397692020533504 39287441 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh2 : checkTree 5972304273877744135569338397692020533504 835903 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh0
  · exact tqh1

private theorem tqh3 : checkTree 5972304273877744135569338397692020533504 1087 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgz
  · exact tqh2

private theorem tqh4 : checkTree 5972304273877744135569338397692020533504 1 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqgy
  · exact tqh3

private theorem tqh5 : checkTree 5972304273877744135569338397692020533504 1103 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh6 : checkTree 5972304273877744135569338397692020533504 848207 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh7 : checkTree 5972304273877744135569338397692020533504 39865729 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqh8 : checkTree 5972304273877744135569338397692020533504 848207 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh6
  · exact tqh7

private theorem tqh9 : checkTree 5972304273877744135569338397692020533504 1103 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh5
  · exact tqh8

private theorem tqha : checkTree 5972304273877744135569338397692020533504 1198961 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhb : checkTree 5972304273877744135569338397692020533504 56351167 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhc : checkTree 5972304273877744135569338397692020533504 1198961 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqha
  · exact tqhb

private theorem tqhd : checkTree 5972304273877744135569338397692020533504 922001009 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhe : checkTree 5972304273877744135569338397692020533504 43334047423 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhf : checkTree 5972304273877744135569338397692020533504 922001009 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhd
  · exact tqhe

private theorem tqhg : checkTree 5972304273877744135569338397692020533504 1198961 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhc
  · exact tqhf

private theorem tqhh : checkTree 5972304273877744135569338397692020533504 1103 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh9
  · exact tqhg

private theorem tqhi : checkTree 5972304273877744135569338397692020533504 1 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqh4
  · exact tqhh

private theorem tqhj : checkTree 5972304273877744135569338397692020533504 2207 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhk : checkTree 5972304273877744135569338397692020533504 1697183 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhl : checkTree 5972304273877744135569338397692020533504 79767601 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhm : checkTree 5972304273877744135569338397692020533504 1697183 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhk
  · exact tqhl

private theorem tqhn : checkTree 5972304273877744135569338397692020533504 2207 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhj
  · exact tqhm

private theorem tqho : checkTree 5972304273877744135569338397692020533504 2399009 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhp : checkTree 5972304273877744135569338397692020533504 112753423 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhq : checkTree 5972304273877744135569338397692020533504 2399009 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqho
  · exact tqhp

private theorem tqhr : checkTree 5972304273877744135569338397692020533504 1844837921 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhs : checkTree 5972304273877744135569338397692020533504 86707382287 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqht : checkTree 5972304273877744135569338397692020533504 1844837921 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhr
  · exact tqhs

private theorem tqhu : checkTree 5972304273877744135569338397692020533504 2399009 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhq
  · exact tqht

private theorem tqhv : checkTree 5972304273877744135569338397692020533504 2207 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhn
  · exact tqhu

private theorem tqhw : checkTree 5972304273877744135569338397692020533504 2434321 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhx : checkTree 5972304273877744135569338397692020533504 114413087 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqhy : checkTree 5972304273877744135569338397692020533504 2434321 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhw
  · exact tqhx

private theorem tqhz : checkTree 5972304273877744135569338397692020533504 1871992849 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi0 : checkTree 5972304273877744135569338397692020533504 87983663903 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi1 : checkTree 5972304273877744135569338397692020533504 1871992849 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhz
  · exact tqi0

private theorem tqi2 : checkTree 5972304273877744135569338397692020533504 2434321 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhy
  · exact tqi1

private theorem tqi3 : checkTree 5972304273877744135569338397692020533504 2646106927 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi4 : checkTree 5972304273877744135569338397692020533504 124367025569 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi5 : checkTree 5972304273877744135569338397692020533504 2646106927 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqi3
  · exact tqi4

private theorem tqi6 : checkTree 5972304273877744135569338397692020533504 2034856226863 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi7 : checkTree 5972304273877744135569338397692020533504 95638242662561 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqi8 : checkTree 5972304273877744135569338397692020533504 2034856226863 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqi6
  · exact tqi7

private theorem tqi9 : checkTree 5972304273877744135569338397692020533504 2646106927 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqi5
  · exact tqi8

private theorem tqia : checkTree 5972304273877744135569338397692020533504 2434321 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqi2
  · exact tqi9

private theorem tqib : checkTree 5972304273877744135569338397692020533504 2207 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhv
  · exact tqia

private theorem tqic : checkTree 5972304273877744135569338397692020533504 1 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqhi
  · exact tqib

private theorem tqid : checkTree 5972304273877744135569338397692020533504 3167 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqie : checkTree 5972304273877744135569338397692020533504 2435423 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqif : checkTree 5972304273877744135569338397692020533504 114464881 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqig : checkTree 5972304273877744135569338397692020533504 2435423 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqie
  · exact tqif

private theorem tqih : checkTree 5972304273877744135569338397692020533504 3167 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqid
  · exact tqig

private theorem tqii : checkTree 5972304273877744135569338397692020533504 3442529 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqij : checkTree 5972304273877744135569338397692020533504 161798863 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqik : checkTree 5972304273877744135569338397692020533504 3442529 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqii
  · exact tqij

private theorem tqil : checkTree 5972304273877744135569338397692020533504 2647304801 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqim : checkTree 5972304273877744135569338397692020533504 124423325647 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqin : checkTree 5972304273877744135569338397692020533504 2647304801 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqil
  · exact tqim

private theorem tqio : checkTree 5972304273877744135569338397692020533504 3442529 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqik
  · exact tqin

private theorem tqip : checkTree 5972304273877744135569338397692020533504 3167 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqih
  · exact tqio

private theorem tqiq : checkTree 5972304273877744135569338397692020533504 3493201 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqir : checkTree 5972304273877744135569338397692020533504 164180447 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqis : checkTree 5972304273877744135569338397692020533504 3493201 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqiq
  · exact tqir

private theorem tqit : checkTree 5972304273877744135569338397692020533504 2686271569 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqiu : checkTree 5972304273877744135569338397692020533504 126254763743 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqiv : checkTree 5972304273877744135569338397692020533504 2686271569 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqit
  · exact tqiu

private theorem tqiw : checkTree 5972304273877744135569338397692020533504 3493201 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqis
  · exact tqiv

private theorem tqix : checkTree 5972304273877744135569338397692020533504 3797109487 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqiy : checkTree 5972304273877744135569338397692020533504 178464145889 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqiz : checkTree 5972304273877744135569338397692020533504 3797109487 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqix
  · exact tqiy

private theorem tqj0 : checkTree 5972304273877744135569338397692020533504 2919977195503 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqj1 : checkTree 5972304273877744135569338397692020533504 137238928188641 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqj2 : checkTree 5972304273877744135569338397692020533504 2919977195503 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqj0
  · exact tqj1

private theorem tqj3 : checkTree 5972304273877744135569338397692020533504 3797109487 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqiz
  · exact tqj2

private theorem tqj4 : checkTree 5972304273877744135569338397692020533504 3493201 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqiw
  · exact tqj3

private theorem tqj5 : checkTree 5972304273877744135569338397692020533504 3167 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqip
  · exact tqj4

private theorem tqj6 : checkTree 5972304273877744135569338397692020533504 6989569 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqj7 : checkTree 5972304273877744135569338397692020533504 328509743 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqj8 : checkTree 5972304273877744135569338397692020533504 6989569 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqj6
  · exact tqj7

private theorem tqj9 : checkTree 5972304273877744135569338397692020533504 5374978561 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqja : checkTree 5972304273877744135569338397692020533504 252623992367 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjb : checkTree 5972304273877744135569338397692020533504 5374978561 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqj9
  · exact tqja

private theorem tqjc : checkTree 5972304273877744135569338397692020533504 6989569 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqj8
  · exact tqjb

private theorem tqjd : checkTree 5972304273877744135569338397692020533504 7597661503 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqje : checkTree 5972304273877744135569338397692020533504 357090090641 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjf : checkTree 5972304273877744135569338397692020533504 7597661503 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjd
  · exact tqje

private theorem tqjg : checkTree 5972304273877744135569338397692020533504 5842601695807 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjh : checkTree 5972304273877744135569338397692020533504 274602279702929 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqji : checkTree 5972304273877744135569338397692020533504 5842601695807 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjg
  · exact tqjh

private theorem tqjj : checkTree 5972304273877744135569338397692020533504 7597661503 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjf
  · exact tqji

private theorem tqjk : checkTree 5972304273877744135569338397692020533504 6989569 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjc
  · exact tqjj

private theorem tqjl : checkTree 5972304273877744135569338397692020533504 7709494607 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjm : checkTree 5972304273877744135569338397692020533504 362346246529 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjn : checkTree 5972304273877744135569338397692020533504 7709494607 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjl
  · exact tqjm

private theorem tqjo : checkTree 5972304273877744135569338397692020533504 5928601352783 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjp : checkTree 5972304273877744135569338397692020533504 278644263580801 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjq : checkTree 5972304273877744135569338397692020533504 5928601352783 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjo
  · exact tqjp

private theorem tqjr : checkTree 5972304273877744135569338397692020533504 7709494607 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjn
  · exact tqjq

private theorem tqjs : checkTree 5972304273877744135569338397692020533504 8380220637809 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjt : checkTree 5972304273877744135569338397692020533504 393870369977023 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqju : checkTree 5972304273877744135569338397692020533504 8380220637809 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjs
  · exact tqjt

private theorem tqjv : checkTree 5972304273877744135569338397692020533504 6444389670475121 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjw : checkTree 5972304273877744135569338397692020533504 302886314512330687 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqjx : checkTree 5972304273877744135569338397692020533504 6444389670475121 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjv
  · exact tqjw

private theorem tqjy : checkTree 5972304273877744135569338397692020533504 8380220637809 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqju
  · exact tqjx

private theorem tqjz : checkTree 5972304273877744135569338397692020533504 7709494607 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjr
  · exact tqjy

private theorem tqk0 : checkTree 5972304273877744135569338397692020533504 6989569 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqjk
  · exact tqjz

private theorem tqk1 : checkTree 5972304273877744135569338397692020533504 3167 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqj5
  · exact tqk0

private theorem tqk2 : checkTree 5972304273877744135569338397692020533504 1 [(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqic
  · exact tqk1

private theorem tqk3 : checkTree 5972304273877744135569338397692020533504 4481 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqk4 : checkTree 5972304273877744135569338397692020533504 3445889 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqk5 : checkTree 5972304273877744135569338397692020533504 161956783 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqk6 : checkTree 5972304273877744135569338397692020533504 3445889 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqk4
  · exact tqk5

private theorem tqk7 : checkTree 5972304273877744135569338397692020533504 4481 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqk3
  · exact tqk6

private theorem tqk8 : checkTree 5972304273877744135569338397692020533504 4870847 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqk9 : checkTree 5972304273877744135569338397692020533504 228929809 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqka : checkTree 5972304273877744135569338397692020533504 4870847 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqk8
  · exact tqk9

private theorem tqkb : checkTree 5972304273877744135569338397692020533504 3745681343 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkc : checkTree 5972304273877744135569338397692020533504 176047023121 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkd : checkTree 5972304273877744135569338397692020533504 3745681343 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkb
  · exact tqkc

private theorem tqke : checkTree 5972304273877744135569338397692020533504 4870847 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqka
  · exact tqkd

private theorem tqkf : checkTree 5972304273877744135569338397692020533504 4481 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqk7
  · exact tqke

private theorem tqkg : checkTree 5972304273877744135569338397692020533504 4942543 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkh : checkTree 5972304273877744135569338397692020533504 232299521 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqki : checkTree 5972304273877744135569338397692020533504 4942543 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkg
  · exact tqkh

private theorem tqkj : checkTree 5972304273877744135569338397692020533504 3800815567 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkk : checkTree 5972304273877744135569338397692020533504 178638331649 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkl : checkTree 5972304273877744135569338397692020533504 3800815567 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkj
  · exact tqkk

private theorem tqkm : checkTree 5972304273877744135569338397692020533504 4942543 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqki
  · exact tqkl

private theorem tqkn : checkTree 5972304273877744135569338397692020533504 5372544241 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqko : checkTree 5972304273877744135569338397692020533504 252509579327 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkp : checkTree 5972304273877744135569338397692020533504 5372544241 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkn
  · exact tqko

private theorem tqkq : checkTree 5972304273877744135569338397692020533504 4131486521329 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkr : checkTree 5972304273877744135569338397692020533504 194179866502463 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqks : checkTree 5972304273877744135569338397692020533504 4131486521329 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkq
  · exact tqkr

private theorem tqkt : checkTree 5972304273877744135569338397692020533504 5372544241 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkp
  · exact tqks

private theorem tqku : checkTree 5972304273877744135569338397692020533504 4942543 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkm
  · exact tqkt

private theorem tqkv : checkTree 5972304273877744135569338397692020533504 4481 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkf
  · exact tqku

private theorem tqkw : checkTree 5972304273877744135569338397692020533504 9889567 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqkx : checkTree 5972304273877744135569338397692020533504 464809649 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqky : checkTree 5972304273877744135569338397692020533504 9889567 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkw
  · exact tqkx

private theorem tqkz : checkTree 5972304273877744135569338397692020533504 7605077023 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql0 : checkTree 5972304273877744135569338397692020533504 357438620081 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql1 : checkTree 5972304273877744135569338397692020533504 7605077023 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkz
  · exact tql0

private theorem tql2 : checkTree 5972304273877744135569338397692020533504 9889567 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqky
  · exact tql1

private theorem tql3 : checkTree 5972304273877744135569338397692020533504 10749959329 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql4 : checkTree 5972304273877744135569338397692020533504 505248088463 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql5 : checkTree 5972304273877744135569338397692020533504 10749959329 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tql3
  · exact tql4

private theorem tql6 : checkTree 5972304273877744135569338397692020533504 8266718724001 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql7 : checkTree 5972304273877744135569338397692020533504 388535780028047 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tql8 : checkTree 5972304273877744135569338397692020533504 8266718724001 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tql6
  · exact tql7

private theorem tql9 : checkTree 5972304273877744135569338397692020533504 10749959329 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tql5
  · exact tql8

private theorem tqla : checkTree 5972304273877744135569338397692020533504 9889567 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tql2
  · exact tql9

private theorem tqlb : checkTree 5972304273877744135569338397692020533504 10908192401 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlc : checkTree 5972304273877744135569338397692020533504 512685042847 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqld : checkTree 5972304273877744135569338397692020533504 10908192401 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlb
  · exact tqlc

private theorem tqle : checkTree 5972304273877744135569338397692020533504 8388399956369 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlf : checkTree 5972304273877744135569338397692020533504 394254797949343 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlg : checkTree 5972304273877744135569338397692020533504 8388399956369 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqle
  · exact tqlf

private theorem tqlh : checkTree 5972304273877744135569338397692020533504 10908192401 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqld
  · exact tqlg

private theorem tqli : checkTree 5972304273877744135569338397692020533504 11857205139887 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlj : checkTree 5972304273877744135569338397692020533504 557288641574689 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlk : checkTree 5972304273877744135569338397692020533504 11857205139887 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqli
  · exact tqlj

private theorem tqll : checkTree 5972304273877744135569338397692020533504 9118190752573103 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlm : checkTree 5972304273877744135569338397692020533504 428554965370935841 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqln : checkTree 5972304273877744135569338397692020533504 9118190752573103 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqll
  · exact tqlm

private theorem tqlo : checkTree 5972304273877744135569338397692020533504 11857205139887 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlk
  · exact tqln

private theorem tqlp : checkTree 5972304273877744135569338397692020533504 10908192401 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlh
  · exact tqlo

private theorem tqlq : checkTree 5972304273877744135569338397692020533504 9889567 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqla
  · exact tqlp

private theorem tqlr : checkTree 5972304273877744135569338397692020533504 4481 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqkv
  · exact tqlq

private theorem tqls : checkTree 5972304273877744135569338397692020533504 14191327 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlt : checkTree 5972304273877744135569338397692020533504 666992369 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlu : checkTree 5972304273877744135569338397692020533504 14191327 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqls
  · exact tqlt

private theorem tqlv : checkTree 5972304273877744135569338397692020533504 10913130463 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlw : checkTree 5972304273877744135569338397692020533504 512917131761 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqlx : checkTree 5972304273877744135569338397692020533504 10913130463 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlv
  · exact tqlw

private theorem tqly : checkTree 5972304273877744135569338397692020533504 14191327 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlu
  · exact tqlx

private theorem tqlz : checkTree 5972304273877744135569338397692020533504 15425972449 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm0 : checkTree 5972304273877744135569338397692020533504 725020705103 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm1 : checkTree 5972304273877744135569338397692020533504 15425972449 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlz
  · exact tqm0

private theorem tqm2 : checkTree 5972304273877744135569338397692020533504 11862572813281 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm3 : checkTree 5972304273877744135569338397692020533504 557540922224207 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm4 : checkTree 5972304273877744135569338397692020533504 11862572813281 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm2
  · exact tqm3

private theorem tqm5 : checkTree 5972304273877744135569338397692020533504 15425972449 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm1
  · exact tqm4

private theorem tqm6 : checkTree 5972304273877744135569338397692020533504 14191327 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqly
  · exact tqm5

private theorem tqm7 : checkTree 5972304273877744135569338397692020533504 15653033681 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm8 : checkTree 5972304273877744135569338397692020533504 735692583007 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqm9 : checkTree 5972304273877744135569338397692020533504 15653033681 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm7
  · exact tqm8

private theorem tqma : checkTree 5972304273877744135569338397692020533504 12037182900689 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmb : checkTree 5972304273877744135569338397692020533504 565747596332383 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmc : checkTree 5972304273877744135569338397692020533504 12037182900689 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqma
  · exact tqmb

private theorem tqmd : checkTree 5972304273877744135569338397692020533504 15653033681 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm9
  · exact tqmc

private theorem tqme : checkTree 5972304273877744135569338397692020533504 17014847611247 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmf : checkTree 5972304273877744135569338397692020533504 799697837728609 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmg : checkTree 5972304273877744135569338397692020533504 17014847611247 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqme
  · exact tqmf

private theorem tqmh : checkTree 5972304273877744135569338397692020533504 13084417813048943 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmi : checkTree 5972304273877744135569338397692020533504 614967637213300321 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmj : checkTree 5972304273877744135569338397692020533504 13084417813048943 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmh
  · exact tqmi

private theorem tqmk : checkTree 5972304273877744135569338397692020533504 17014847611247 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmg
  · exact tqmj

private theorem tqml : checkTree 5972304273877744135569338397692020533504 15653033681 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmd
  · exact tqmk

private theorem tqmm : checkTree 5972304273877744135569338397692020533504 14191327 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqm6
  · exact tqml

private theorem tqmn : checkTree 5972304273877744135569338397692020533504 31320258689 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmo : checkTree 5972304273877744135569338397692020533504 1472052158383 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmp : checkTree 5972304273877744135569338397692020533504 31320258689 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmn
  · exact tqmo

private theorem tqmq : checkTree 5972304273877744135569338397692020533504 24085278931841 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmr : checkTree 5972304273877744135569338397692020533504 1132008109796527 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqms : checkTree 5972304273877744135569338397692020533504 24085278931841 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmq
  · exact tqmr

private theorem tqmt : checkTree 5972304273877744135569338397692020533504 31320258689 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmp
  · exact tqms

private theorem tqmu : checkTree 5972304273877744135569338397692020533504 34045121194943 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmv : checkTree 5972304273877744135569338397692020533504 1600120696162321 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmw : checkTree 5972304273877744135569338397692020533504 34045121194943 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmu
  · exact tqmv

private theorem tqmx : checkTree 5972304273877744135569338397692020533504 26180698198911167 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmy : checkTree 5972304273877744135569338397692020533504 1230492815348824849 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqmz : checkTree 5972304273877744135569338397692020533504 26180698198911167 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmx
  · exact tqmy

private theorem tqn0 : checkTree 5972304273877744135569338397692020533504 34045121194943 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmw
  · exact tqmz

private theorem tqn1 : checkTree 5972304273877744135569338397692020533504 31320258689 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmt
  · exact tqn0

private theorem tqn2 : checkTree 5972304273877744135569338397692020533504 34546245333967 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqn3 : checkTree 5972304273877744135569338397692020533504 1623673530696449 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqn4 : checkTree 5972304273877744135569338397692020533504 34546245333967 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn2
  · exact tqn3

private theorem tqn5 : checkTree 5972304273877744135569338397692020533504 26566062661820623 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqn6 : checkTree 5972304273877744135569338397692020533504 1248604945105569281 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqn7 : checkTree 5972304273877744135569338397692020533504 26566062661820623 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn5
  · exact tqn6

private theorem tqn8 : checkTree 5972304273877744135569338397692020533504 34546245333967 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn4
  · exact tqn7

private theorem tqn9 : checkTree 5972304273877744135569338397692020533504 37551768678022129 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqna : checkTree 5972304273877744135569338397692020533504 1764933127867040063 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnb : checkTree 5972304273877744135569338397692020533504 37551768678022129 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn9
  · exact tqna

private theorem tqnc : checkTree 5972304273877744135569338397692020533504 28877310113399017201 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnd : checkTree 5972304273877744135569338397692020533504 1357233575329753808447 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqne : checkTree 5972304273877744135569338397692020533504 28877310113399017201 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnc
  · exact tqnd

private theorem tqnf : checkTree 5972304273877744135569338397692020533504 37551768678022129 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnb
  · exact tqne

private theorem tqng : checkTree 5972304273877744135569338397692020533504 34546245333967 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn8
  · exact tqnf

private theorem tqnh : checkTree 5972304273877744135569338397692020533504 31320258689 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqn1
  · exact tqng

private theorem tqni : checkTree 5972304273877744135569338397692020533504 14191327 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqmm
  · exact tqnh

private theorem tqnj : checkTree 5972304273877744135569338397692020533504 4481 [(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqlr
  · exact tqni

private theorem tqnk : checkTree 5972304273877744135569338397692020533504 1 [(4481,1),(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqk2
  · exact tqnj

private theorem tqnl : checkTree 5972304273877744135569338397692020533504 11862575248703 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnm : checkTree 5972304273877744135569338397692020533504 557541036689041 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnn : checkTree 5972304273877744135569338397692020533504 11862575248703 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnl
  · exact tqnm

private theorem tqno : checkTree 5972304273877744135569338397692020533504 9122320366252607 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnp : checkTree 5972304273877744135569338397692020533504 428749057213872529 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnq : checkTree 5972304273877744135569338397692020533504 9122320366252607 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqno
  · exact tqnp

private theorem tqnr : checkTree 5972304273877744135569338397692020533504 11862575248703 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnn
  · exact tqnq

private theorem tqns : checkTree 5972304273877744135569338397692020533504 12894619295340161 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnt : checkTree 5972304273877744135569338397692020533504 606047106880987567 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnu : checkTree 5972304273877744135569338397692020533504 12894619295340161 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqns
  · exact tqnt

private theorem tqnv : checkTree 5972304273877744135569338397692020533504 9915962238116583809 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnw : checkTree 5972304273877744135569338397692020533504 466050225191479439023 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqnx : checkTree 5972304273877744135569338397692020533504 9915962238116583809 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnv
  · exact tqnw

private theorem tqny : checkTree 5972304273877744135569338397692020533504 12894619295340161 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnu
  · exact tqnx

private theorem tqnz : checkTree 5972304273877744135569338397692020533504 11862575248703 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnr
  · exact tqny

private theorem tqo0 : checkTree 5972304273877744135569338397692020533504 13084420499319409 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo1 : checkTree 5972304273877744135569338397692020533504 614967763468012223 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo2 : checkTree 5972304273877744135569338397692020533504 13084420499319409 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo0
  · exact tqo1

private theorem tqo3 : checkTree 5972304273877744135569338397692020533504 10061919363976625521 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo4 : checkTree 5972304273877744135569338397692020533504 472910210106901399487 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo5 : checkTree 5972304273877744135569338397692020533504 10061919363976625521 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo3
  · exact tqo4

private theorem tqo6 : checkTree 5972304273877744135569338397692020533504 13084420499319409 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo2
  · exact tqo5

private theorem tqo7 : checkTree 5972304273877744135569338397692020533504 14222765082760197583 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo8 : checkTree 5972304273877744135569338397692020533504 668469958889729286401 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqo9 : checkTree 5972304273877744135569338397692020533504 14222765082760197583 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo7
  · exact tqo8

private theorem tqoa : checkTree 5972304273877744135569338397692020533504 10937306348642591941327 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqob : checkTree 5972304273877744135569338397692020533504 14222765082760197583 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo9
  · exact tqoa

private theorem tqoc : checkTree 5972304273877744135569338397692020533504 13084420499319409 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqo6
  · exact tqob

private theorem tqod : checkTree 5972304273877744135569338397692020533504 11862575248703 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnz
  · exact tqoc

private theorem tqoe : checkTree 5972304273877744135569338397692020533504 26180703573887521 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqof : checkTree 5972304273877744135569338397692020533504 1230493067972713487 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqog : checkTree 5972304273877744135569338397692020533504 26180703573887521 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqoe
  · exact tqof

private theorem tqoh : checkTree 5972304273877744135569338397692020533504 20132961048319503649 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqoi : checkTree 5972304273877744135569338397692020533504 946249169271016671503 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqoj : checkTree 5972304273877744135569338397692020533504 20132961048319503649 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqoh
  · exact tqoi

private theorem tqok : checkTree 5972304273877744135569338397692020533504 26180703573887521 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqog
  · exact tqoj

private theorem tqol : checkTree 5972304273877744135569338397692020533504 28458424784815735327 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqom : checkTree 5972304273877744135569338397692020533504 1337545964886339560369 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqon : checkTree 5972304273877744135569338397692020533504 28458424784815735327 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqol
  · exact tqom

private theorem tqoo : checkTree 5972304273877744135569338397692020533504 21884528659523300466463 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqop : checkTree 5972304273877744135569338397692020533504 28458424784815735327 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqon
  · exact tqoo

private theorem tqoq : checkTree 5972304273877744135569338397692020533504 26180703573887521 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqok
  · exact tqop

private theorem tqor : checkTree 5972304273877744135569338397692020533504 28877316041997935663 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqos : checkTree 5972304273877744135569338397692020533504 1357233853973902976161 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqot : checkTree 5972304273877744135569338397692020533504 28877316041997935663 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqor
  · exact tqos

private theorem tqou : checkTree 5972304273877744135569338397692020533504 22206656036296412524847 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqov : checkTree 5972304273877744135569338397692020533504 28877316041997935663 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqot
  · exact tqou

private theorem tqow : checkTree 5972304273877744135569338397692020533504 31389642537651756065681 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqox : checkTree 5972304273877744135569338397692020533504 28877316041997935663 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqov
  · exact tqow

private theorem tqoy : checkTree 5972304273877744135569338397692020533504 26180703573887521 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqoq
  · exact tqox

private theorem tqoz : checkTree 5972304273877744135569338397692020533504 11862575248703 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqod
  · exact tqoy

private theorem tqp0 : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqp1 : checkTree 5972304273877744135569338397692020533504 1765732463194192847 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqp2 : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp0
  · exact tqp1

private theorem tqp3 : checkTree 5972304273877744135569338397692020533504 28890388599922006369 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqp4 : checkTree 5972304273877744135569338397692020533504 1357848264196334299343 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqp5 : checkTree 5972304273877744135569338397692020533504 28890388599922006369 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp3
  · exact tqp4

private theorem tqp6 : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp2
  · exact tqp5

private theorem tqp7 : checkTree 5972304273877744135569338397692020533504 40837259308342289887 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqp8 : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp6
  · exact tqp7

private theorem tqp9 : checkTree 5972304273877744135569338397692020533504 41438359721344568303 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpa : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqp8
  · exact tqp9

private theorem tqpb : checkTree 5972304273877744135569338397692020533504 82914288218501779007 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpc : checkTree 5972304273877744135569338397692020533504 37568775812642401 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpa
  · exact tqpb

private theorem tqpd : checkTree 5972304273877744135569338397692020533504 11862575248703 [(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqoz
  · exact tqpc

private theorem tqpe : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpf : checkTree 5972304273877744135569338397692020533504 2498341385403592721 [(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpg : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpe
  · exact tqpf

private theorem tqph : checkTree 5972304273877744135569338397692020533504 40877117561177931967 [(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpi : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpg
  · exact tqph

private theorem tqpj : checkTree 5972304273877744135569338397692020533504 57780789062419261441 [(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpk : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpi
  · exact tqpj

private theorem tqpl : checkTree 5972304273877744135569338397692020533504 58631288257450271729 [(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpm : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpk
  · exact tqpl

private theorem tqpn : checkTree 5972304273877744135569338397692020533504 117315732714589981601 [(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpo : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpm
  · exact tqpn

private theorem tqpp : checkTree 5972304273877744135569338397692020533504 168345684416450598881 [(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  decide +kernel

private theorem tqpq : checkTree 5972304273877744135569338397692020533504 53156199689438143 [(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpo
  · exact tqpp

private theorem tqpr : checkTree 5972304273877744135569338397692020533504 11862575248703 [(4481,1),(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpd
  · exact tqpq

private theorem tree192 : checkTree 5972304273877744135569338397692020533504 1 [(11862575248703,1),(4481,1),(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqnk
  · exact tqpr

private theorem primeCert11862575248703 : Nat.Prime 11862575248703 := by
  apply lucas_primality (a := 5)
  · rw [show 11862575248703-1 = bitsValue [false, true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, false, true, false, false, false, true, true, true, true, true, true, false, false, true, false, false, true, true, false, true, false, true] by decide, ← bitsPowerCorrect]
    decide +kernel
  · intro q hq hd
    have he : 11862575248703-1 = 2*199*9901*3010349 := by decide
    rw [he] at hd
    repeat rw [hq.dvd_mul] at hd
    have hcases : q = 2 ∨ q = 199 ∨ q = 9901 ∨ q = 3010349 := by
      rcases hd with (((h | h) | h) | h)
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 199)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 9901)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3010349)).mp h
        tauto
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [show (11862575248703-1)/2 = bitsValue [true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, false, true, false, false, false, true, true, true, true, true, true, false, false, true, false, false, true, true, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (11862575248703-1)/199 = bitsValue [false, true, false, false, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, true, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (11862575248703-1)/9901 = bitsValue [false, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, false, false, true, false, true, true, false, true, true, true, false, false, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (11862575248703-1)/3010349 = bitsValue [false, true, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, false, true, true, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel

private theorem cert192 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 192 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 192 : ℤ) ∧ (p+q+d)%2=0 := by
  rw [show Nat.fib 192 = 5972304273877744135569338397692020533504 by decide]
  apply certificate [(11862575248703,1),(4481,1),(3167,1),(2207,1),(1103,1),(1087,1),(769,1),(47,1),(23,1),(7,1),(3,2),(2,8)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact primeCert11862575248703 | norm_num
  · exact tree192

private theorem tqps : checkTree 199387062373213542599493807777207997205533596336 1 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqpt : checkTree 199387062373213542599493807777207997205533596336 9349 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqpu : checkTree 199387062373213542599493807777207997205533596336 7451153 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqpv : checkTree 199387062373213542599493807777207997205533596336 1706314037 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqpw : checkTree 199387062373213542599493807777207997205533596336 7451153 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpu
  · exact tqpv

private theorem tqpx : checkTree 199387062373213542599493807777207997205533596336 9349 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpt
  · exact tqpw

private theorem tqpy : checkTree 199387062373213542599493807777207997205533596336 1 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqps
  · exact tqpx

private theorem tqpz : checkTree 199387062373213542599493807777207997205533596336 26449 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq0 : checkTree 199387062373213542599493807777207997205533596336 21079853 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq1 : checkTree 199387062373213542599493807777207997205533596336 4827286337 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq2 : checkTree 199387062373213542599493807777207997205533596336 21079853 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqq0
  · exact tqq1

private theorem tqq3 : checkTree 199387062373213542599493807777207997205533596336 26449 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpz
  · exact tqq2

private theorem tqq4 : checkTree 199387062373213542599493807777207997205533596336 247271701 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq5 : checkTree 199387062373213542599493807777207997205533596336 56625219529 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq6 : checkTree 199387062373213542599493807777207997205533596336 247271701 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqq4
  · exact tqq5

private theorem tqq7 : checkTree 199387062373213542599493807777207997205533596336 197075545697 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq8 : checkTree 199387062373213542599493807777207997205533596336 45130299964613 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqq9 : checkTree 199387062373213542599493807777207997205533596336 197075545697 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqq7
  · exact tqq8

private theorem tqqa : checkTree 199387062373213542599493807777207997205533596336 247271701 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqq6
  · exact tqq9

private theorem tqqb : checkTree 199387062373213542599493807777207997205533596336 26449 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqq3
  · exact tqqa

private theorem tqqc : checkTree 199387062373213542599493807777207997205533596336 1 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqpy
  · exact tqqb

private theorem tqqd : checkTree 199387062373213542599493807777207997205533596336 54833 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqe : checkTree 199387062373213542599493807777207997205533596336 43701901 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqf : checkTree 199387062373213542599493807777207997205533596336 10007735329 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqg : checkTree 199387062373213542599493807777207997205533596336 43701901 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqe
  · exact tqqf

private theorem tqqh : checkTree 199387062373213542599493807777207997205533596336 54833 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqd
  · exact tqqg

private theorem tqqi : checkTree 199387062373213542599493807777207997205533596336 512633717 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqj : checkTree 199387062373213542599493807777207997205533596336 117393121193 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqk : checkTree 199387062373213542599493807777207997205533596336 512633717 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqi
  · exact tqqj

private theorem tqql : checkTree 199387062373213542599493807777207997205533596336 408569072449 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqm : checkTree 199387062373213542599493807777207997205533596336 93562317590821 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqn : checkTree 199387062373213542599493807777207997205533596336 408569072449 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqql
  · exact tqqm

private theorem tqqo : checkTree 199387062373213542599493807777207997205533596336 512633717 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqk
  · exact tqqn

private theorem tqqp : checkTree 199387062373213542599493807777207997205533596336 54833 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqh
  · exact tqqo

private theorem tqqq : checkTree 199387062373213542599493807777207997205533596336 1450278017 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqr : checkTree 199387062373213542599493807777207997205533596336 332113665893 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqs : checkTree 199387062373213542599493807777207997205533596336 1450278017 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqq
  · exact tqqr

private theorem tqqt : checkTree 199387062373213542599493807777207997205533596336 1155871579549 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqu : checkTree 199387062373213542599493807777207997205533596336 264694591716721 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqv : checkTree 199387062373213542599493807777207997205533596336 1155871579549 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqt
  · exact tqqu

private theorem tqqw : checkTree 199387062373213542599493807777207997205533596336 1450278017 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqs
  · exact tqqv

private theorem tqqx : checkTree 199387062373213542599493807777207997205533596336 13558649180933 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqy : checkTree 199387062373213542599493807777207997205533596336 3104930662433657 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqqz : checkTree 199387062373213542599493807777207997205533596336 13558649180933 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqx
  · exact tqqy

private theorem tqr0 : checkTree 199387062373213542599493807777207997205533596336 10806243397203601 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqr1 : checkTree 199387062373213542599493807777207997205533596336 2474629737959624629 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqr2 : checkTree 199387062373213542599493807777207997205533596336 10806243397203601 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqr0
  · exact tqr1

private theorem tqr3 : checkTree 199387062373213542599493807777207997205533596336 13558649180933 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqz
  · exact tqr2

private theorem tqr4 : checkTree 199387062373213542599493807777207997205533596336 1450278017 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqw
  · exact tqr3

private theorem tqr5 : checkTree 199387062373213542599493807777207997205533596336 54833 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqp
  · exact tqr4

private theorem tqr6 : checkTree 199387062373213542599493807777207997205533596336 1 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqqc
  · exact tqr5

private theorem tqr7 : checkTree 199387062373213542599493807777207997205533596336 95419 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqr8 : checkTree 199387062373213542599493807777207997205533596336 76048943 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqr9 : checkTree 199387062373213542599493807777207997205533596336 17415207947 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqra : checkTree 199387062373213542599493807777207997205533596336 76048943 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqr8
  · exact tqr9

private theorem tqrb : checkTree 199387062373213542599493807777207997205533596336 95419 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqr7
  · exact tqra

private theorem tqrc : checkTree 199387062373213542599493807777207997205533596336 892072231 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrd : checkTree 199387062373213542599493807777207997205533596336 204284540899 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqre : checkTree 199387062373213542599493807777207997205533596336 892072231 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrc
  · exact tqrd

private theorem tqrf : checkTree 199387062373213542599493807777207997205533596336 710981568107 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrg : checkTree 199387062373213542599493807777207997205533596336 162814779096503 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrh : checkTree 199387062373213542599493807777207997205533596336 710981568107 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrf
  · exact tqrg

private theorem tqri : checkTree 199387062373213542599493807777207997205533596336 892072231 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqre
  · exact tqrh

private theorem tqrj : checkTree 199387062373213542599493807777207997205533596336 95419 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrb
  · exact tqri

private theorem tqrk : checkTree 199387062373213542599493807777207997205533596336 2523737131 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrl : checkTree 199387062373213542599493807777207997205533596336 577935802999 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrm : checkTree 199387062373213542599493807777207997205533596336 2523737131 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrk
  · exact tqrl

private theorem tqrn : checkTree 199387062373213542599493807777207997205533596336 2011418493407 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqro : checkTree 199387062373213542599493807777207997205533596336 460614834990203 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrp : checkTree 199387062373213542599493807777207997205533596336 2011418493407 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrn
  · exact tqro

private theorem tqrq : checkTree 199387062373213542599493807777207997205533596336 2523737131 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrm
  · exact tqrp

private theorem tqrr : checkTree 199387062373213542599493807777207997205533596336 23594418437719 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrs : checkTree 199387062373213542599493807777207997205533596336 5403121822237651 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrt : checkTree 199387062373213542599493807777207997205533596336 23594418437719 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrr
  · exact tqrs

private theorem tqru : checkTree 199387062373213542599493807777207997205533596336 18804751494862043 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrv : checkTree 199387062373213542599493807777207997205533596336 4306288092323407847 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqrw : checkTree 199387062373213542599493807777207997205533596336 18804751494862043 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqru
  · exact tqrv

private theorem tqrx : checkTree 199387062373213542599493807777207997205533596336 23594418437719 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrt
  · exact tqrw

private theorem tqry : checkTree 199387062373213542599493807777207997205533596336 2523737131 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrq
  · exact tqrx

private theorem tqrz : checkTree 199387062373213542599493807777207997205533596336 95419 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrj
  · exact tqry

private theorem tqs0 : checkTree 199387062373213542599493807777207997205533596336 5232110027 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs1 : checkTree 199387062373213542599493807777207997205533596336 1198153196183 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs2 : checkTree 199387062373213542599493807777207997205533596336 5232110027 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs0
  · exact tqs1

private theorem tqs3 : checkTree 199387062373213542599493807777207997205533596336 4169991691519 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs4 : checkTree 199387062373213542599493807777207997205533596336 954928097357851 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs5 : checkTree 199387062373213542599493807777207997205533596336 4169991691519 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs3
  · exact tqs4

private theorem tqs6 : checkTree 199387062373213542599493807777207997205533596336 5232110027 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs2
  · exact tqs5

private theorem tqs7 : checkTree 199387062373213542599493807777207997205533596336 48914996642423 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs8 : checkTree 199387062373213542599493807777207997205533596336 11201534231114867 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqs9 : checkTree 199387062373213542599493807777207997205533596336 48914996642423 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs7
  · exact tqs8

private theorem tqsa : checkTree 199387062373213542599493807777207997205533596336 38985252324011131 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsb : checkTree 199387062373213542599493807777207997205533596336 8927622782198548999 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsc : checkTree 199387062373213542599493807777207997205533596336 38985252324011131 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsa
  · exact tqsb

private theorem tqsd : checkTree 199387062373213542599493807777207997205533596336 48914996642423 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs9
  · exact tqsc

private theorem tqse : checkTree 199387062373213542599493807777207997205533596336 5232110027 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqs6
  · exact tqsd

private theorem tqsf : checkTree 199387062373213542599493807777207997205533596336 138384078104123 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsg : checkTree 199387062373213542599493807777207997205533596336 31689953885844167 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsh : checkTree 199387062373213542599493807777207997205533596336 138384078104123 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsf
  · exact tqsg

private theorem tqsi : checkTree 199387062373213542599493807777207997205533596336 110292110248986031 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsj : checkTree 199387062373213542599493807777207997205533596336 25256893247017801099 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsk : checkTree 199387062373213542599493807777207997205533596336 110292110248986031 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsi
  · exact tqsj

private theorem tqsl : checkTree 199387062373213542599493807777207997205533596336 138384078104123 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsh
  · exact tqsk

private theorem tqsm : checkTree 199387062373213542599493807777207997205533596336 1293752746195445927 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsn : checkTree 199387062373213542599493807777207997205533596336 296269378878757117283 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqso : checkTree 199387062373213542599493807777207997205533596336 1293752746195445927 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsm
  · exact tqsn

private theorem tqsp : checkTree 199387062373213542599493807777207997205533596336 1031120938717770403819 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsq : checkTree 199387062373213542599493807777207997205533596336 236126694966369422474551 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsr : checkTree 199387062373213542599493807777207997205533596336 1031120938717770403819 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsp
  · exact tqsq

private theorem tqss : checkTree 199387062373213542599493807777207997205533596336 1293752746195445927 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqso
  · exact tqsr

private theorem tqst : checkTree 199387062373213542599493807777207997205533596336 138384078104123 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsl
  · exact tqss

private theorem tqsu : checkTree 199387062373213542599493807777207997205533596336 5232110027 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqse
  · exact tqst

private theorem tqsv : checkTree 199387062373213542599493807777207997205533596336 95419 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqrz
  · exact tqsu

private theorem tqsw : checkTree 199387062373213542599493807777207997205533596336 1 [(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqr6
  · exact tqsv

private theorem tqsx : checkTree 199387062373213542599493807777207997205533596336 29134601 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsy : checkTree 199387062373213542599493807777207997205533596336 6671823629 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqsz : checkTree 199387062373213542599493807777207997205533596336 29134601 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsx
  · exact tqsy

private theorem tqt0 : checkTree 199387062373213542599493807777207997205533596336 23220276997 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt1 : checkTree 199387062373213542599493807777207997205533596336 5317443432313 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt2 : checkTree 199387062373213542599493807777207997205533596336 23220276997 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqt0
  · exact tqt1

private theorem tqt3 : checkTree 199387062373213542599493807777207997205533596336 29134601 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsz
  · exact tqt2

private theorem tqt4 : checkTree 199387062373213542599493807777207997205533596336 272379384749 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt5 : checkTree 199387062373213542599493807777207997205533596336 62374879107521 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt6 : checkTree 199387062373213542599493807777207997205533596336 272379384749 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqt4
  · exact tqt5

private theorem tqt7 : checkTree 199387062373213542599493807777207997205533596336 217086369644953 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt8 : checkTree 199387062373213542599493807777207997205533596336 49712778648694237 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqt9 : checkTree 199387062373213542599493807777207997205533596336 217086369644953 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqt7
  · exact tqt8

private theorem tqta : checkTree 199387062373213542599493807777207997205533596336 272379384749 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqt6
  · exact tqt9

private theorem tqtb : checkTree 199387062373213542599493807777207997205533596336 29134601 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqt3
  · exact tqta

private theorem tqtc : checkTree 199387062373213542599493807777207997205533596336 770581061849 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtd : checkTree 199387062373213542599493807777207997205533596336 176463063163421 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqte : checkTree 199387062373213542599493807777207997205533596336 770581061849 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtc
  · exact tqtd

private theorem tqtf : checkTree 199387062373213542599493807777207997205533596336 614153106293653 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtg : checkTree 199387062373213542599493807777207997205533596336 140641061341246537 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqth : checkTree 199387062373213542599493807777207997205533596336 614153106293653 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtf
  · exact tqtg

private theorem tqti : checkTree 199387062373213542599493807777207997205533596336 770581061849 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqte
  · exact tqth

private theorem tqtj : checkTree 199387062373213542599493807777207997205533596336 7204162347226301 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtk : checkTree 199387062373213542599493807777207997205533596336 1649753177514822929 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtl : checkTree 199387062373213542599493807777207997205533596336 7204162347226301 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtj
  · exact tqtk

private theorem tqtm : checkTree 199387062373213542599493807777207997205533596336 5741717390739361897 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtn : checkTree 199387062373213542599493807777207997205533596336 1314853282479313874413 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqto : checkTree 199387062373213542599493807777207997205533596336 5741717390739361897 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtm
  · exact tqtn

private theorem tqtp : checkTree 199387062373213542599493807777207997205533596336 7204162347226301 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtl
  · exact tqto

private theorem tqtq : checkTree 199387062373213542599493807777207997205533596336 770581061849 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqti
  · exact tqtp

private theorem tqtr : checkTree 199387062373213542599493807777207997205533596336 29134601 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtb
  · exact tqtq

private theorem tqts : checkTree 199387062373213542599493807777207997205533596336 1597537576633 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtt : checkTree 199387062373213542599493807777207997205533596336 365836105048957 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtu : checkTree 199387062373213542599493807777207997205533596336 1597537576633 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqts
  · exact tqtt

private theorem tqtv : checkTree 199387062373213542599493807777207997205533596336 1273237448576501 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtw : checkTree 199387062373213542599493807777207997205533596336 291571375724018729 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqtx : checkTree 199387062373213542599493807777207997205533596336 1273237448576501 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtv
  · exact tqtw

private theorem tqty : checkTree 199387062373213542599493807777207997205533596336 1597537576633 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtu
  · exact tqtx

private theorem tqtz : checkTree 199387062373213542599493807777207997205533596336 14935378803941917 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu0 : checkTree 199387062373213542599493807777207997205533596336 3420201746102698993 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu1 : checkTree 199387062373213542599493807777207997205533596336 14935378803941917 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtz
  · exact tqu0

private theorem tqu2 : checkTree 199387062373213542599493807777207997205533596336 11903496906741707849 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu3 : checkTree 199387062373213542599493807777207997205533596336 2725900791643851097421 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu4 : checkTree 199387062373213542599493807777207997205533596336 11903496906741707849 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu2
  · exact tqu3

private theorem tqu5 : checkTree 199387062373213542599493807777207997205533596336 14935378803941917 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu1
  · exact tqu4

private theorem tqu6 : checkTree 199387062373213542599493807777207997205533596336 1597537576633 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqty
  · exact tqu5

private theorem tqu7 : checkTree 199387062373213542599493807777207997205533596336 42253271364366217 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu8 : checkTree 199387062373213542599493807777207997205533596336 9675999142439863693 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqu9 : checkTree 199387062373213542599493807777207997205533596336 42253271364366217 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu7
  · exact tqu8

private theorem tqua : checkTree 199387062373213542599493807777207997205533596336 33675857277399874949 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqub : checkTree 199387062373213542599493807777207997205533596336 7711771316524571363321 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquc : checkTree 199387062373213542599493807777207997205533596336 33675857277399874949 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqua
  · exact tqub

private theorem tqud : checkTree 199387062373213542599493807777207997205533596336 42253271364366217 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu9
  · exact tquc

private theorem tque : checkTree 199387062373213542599493807777207997205533596336 395025833985459762733 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquf : checkTree 199387062373213542599493807777207997205533596336 90460915982670285665857 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqug : checkTree 199387062373213542599493807777207997205533596336 395025833985459762733 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tque
  · exact tquf

private theorem tquh : checkTree 199387062373213542599493807777207997205533596336 314835589686411430898201 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqui : checkTree 199387062373213542599493807777207997205533596336 395025833985459762733 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqug
  · exact tquh

private theorem tquj : checkTree 199387062373213542599493807777207997205533596336 42253271364366217 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqud
  · exact tqui

private theorem tquk : checkTree 199387062373213542599493807777207997205533596336 1597537576633 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqu6
  · exact tquj

private theorem tqul : checkTree 199387062373213542599493807777207997205533596336 29134601 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqtr
  · exact tquk

private theorem tqum : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqun : checkTree 199387062373213542599493807777207997205533596336 636618738855551 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquo : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqum
  · exact tqun

private theorem tqup : checkTree 199387062373213542599493807777207997205533596336 2215655610776743 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquq : checkTree 199387062373213542599493807777207997205533596336 507385134867874147 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqur : checkTree 199387062373213542599493807777207997205533596336 2215655610776743 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqup
  · exact tquq

private theorem tqus : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tquo
  · exact tqur

private theorem tqut : checkTree 199387062373213542599493807777207997205533596336 25990168513364831 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquu : checkTree 199387062373213542599493807777207997205533596336 5951748589560546299 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquv : checkTree 199387062373213542599493807777207997205533596336 25990168513364831 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqut
  · exact tquu

private theorem tquw : checkTree 199387062373213542599493807777207997205533596336 20714164305151770307 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqux : checkTree 199387062373213542599493807777207997205533596336 4743543625879755400303 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tquy : checkTree 199387062373213542599493807777207997205533596336 20714164305151770307 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tquw
  · exact tqux

private theorem tquz : checkTree 199387062373213542599493807777207997205533596336 25990168513364831 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tquv
  · exact tquy

private theorem tqv0 : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqus
  · exact tquz

private theorem tqv1 : checkTree 199387062373213542599493807777207997205533596336 73528074340569731 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqv2 : checkTree 199387062373213542599493807777207997205533596336 16837929023990468399 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqv3 : checkTree 199387062373213542599493807777207997205533596336 73528074340569731 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv1
  · exact tqv2

private theorem tqv4 : checkTree 199387062373213542599493807777207997205533596336 58601875249434075607 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqv5 : checkTree 199387062373213542599493807777207997205533596336 13419829432120403314003 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqv6 : checkTree 199387062373213542599493807777207997205533596336 58601875249434075607 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv4
  · exact tqv5

private theorem tqv7 : checkTree 199387062373213542599493807777207997205533596336 73528074340569731 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv3
  · exact tqv6

private theorem tqv8 : checkTree 199387062373213542599493807777207997205533596336 687413967009986415119 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqv9 : checkTree 199387062373213542599493807777207997205533596336 157417798445286889062251 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqva : checkTree 199387062373213542599493807777207997205533596336 687413967009986415119 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv8
  · exact tqv9

private theorem tqvb : checkTree 199387062373213542599493807777207997205533596336 547868931706959172849843 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvc : checkTree 199387062373213542599493807777207997205533596336 687413967009986415119 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqva
  · exact tqvb

private theorem tqvd : checkTree 199387062373213542599493807777207997205533596336 73528074340569731 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv7
  · exact tqvc

private theorem tqve : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqv0
  · exact tqvd

private theorem tqvf : checkTree 199387062373213542599493807777207997205533596336 152435438024744227 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvg : checkTree 199387062373213542599493807777207997205533596336 34907715307666427983 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvh : checkTree 199387062373213542599493807777207997205533596336 152435438024744227 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvf
  · exact tqvg

private theorem tqvi : checkTree 199387062373213542599493807777207997205533596336 121491044105721148919 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvj : checkTree 199387062373213542599493807777207997205533596336 27821449100210143102451 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvk : checkTree 199387062373213542599493807777207997205533596336 121491044105721148919 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvi
  · exact tqvj

private theorem tqvl : checkTree 199387062373213542599493807777207997205533596336 152435438024744227 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvh
  · exact tqvk

private theorem tqvm : checkTree 199387062373213542599493807777207997205533596336 1425118910093333778223 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvn : checkTree 199387062373213542599493807777207997205533596336 326352230411373435213067 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvo : checkTree 199387062373213542599493807777207997205533596336 1425118910093333778223 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvm
  · exact tqvn

private theorem tqvp : checkTree 199387062373213542599493807777207997205533596336 1135819771344387021243731 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvq : checkTree 199387062373213542599493807777207997205533596336 1425118910093333778223 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvo
  · exact tqvp

private theorem tqvr : checkTree 199387062373213542599493807777207997205533596336 152435438024744227 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvl
  · exact tqvq

private theorem tqvs : checkTree 199387062373213542599493807777207997205533596336 4031764900316460059923 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvt : checkTree 199387062373213542599493807777207997205533596336 923274162172469353722367 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvu : checkTree 199387062373213542599493807777207997205533596336 4031764900316460059923 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvs
  · exact tqvt

private theorem tqvv : checkTree 199387062373213542599493807777207997205533596336 3213316625552218667758631 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvw : checkTree 199387062373213542599493807777207997205533596336 4031764900316460059923 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvu
  · exact tqvv

private theorem tqvx : checkTree 199387062373213542599493807777207997205533596336 37692970053058585100220127 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqvy : checkTree 199387062373213542599493807777207997205533596336 4031764900316460059923 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvw
  · exact tqvx

private theorem tqvz : checkTree 199387062373213542599493807777207997205533596336 152435438024744227 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqvr
  · exact tqvy

private theorem tqw0 : checkTree 199387062373213542599493807777207997205533596336 2779994492819 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqve
  · exact tqvz

private theorem tqw1 : checkTree 199387062373213542599493807777207997205533596336 29134601 [(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqul
  · exact tqw0

private theorem tqw2 : checkTree 199387062373213542599493807777207997205533596336 1 [(29134601,1),(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqsw
  · exact tqw1

private theorem tqw3 : checkTree 199387062373213542599493807777207997205533596336 212067587 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqw4 : checkTree 199387062373213542599493807777207997205533596336 48563477423 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqw5 : checkTree 199387062373213542599493807777207997205533596336 212067587 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqw3
  · exact tqw4

private theorem tqw6 : checkTree 199387062373213542599493807777207997205533596336 169017866839 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqw7 : checkTree 199387062373213542599493807777207997205533596336 38705091506131 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqw8 : checkTree 199387062373213542599493807777207997205533596336 169017866839 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqw6
  · exact tqw7

private theorem tqw9 : checkTree 199387062373213542599493807777207997205533596336 212067587 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqw5
  · exact tqw8

private theorem tqwa : checkTree 199387062373213542599493807777207997205533596336 1982619870863 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwb : checkTree 199387062373213542599493807777207997205533596336 454019950427627 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwc : checkTree 199387062373213542599493807777207997205533596336 1982619870863 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwa
  · exact tqwb

private theorem tqwd : checkTree 199387062373213542599493807777207997205533596336 1580148037077811 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwe : checkTree 199387062373213542599493807777207997205533596336 361853900490818719 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwf : checkTree 199387062373213542599493807777207997205533596336 1580148037077811 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwd
  · exact tqwe

private theorem tqwg : checkTree 199387062373213542599493807777207997205533596336 1982619870863 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwc
  · exact tqwf

private theorem tqwh : checkTree 199387062373213542599493807777207997205533596336 212067587 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqw9
  · exact tqwg

private theorem tqwi : checkTree 199387062373213542599493807777207997205533596336 5608975608563 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwj : checkTree 199387062373213542599493807777207997205533596336 1284455414360927 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwk : checkTree 199387062373213542599493807777207997205533596336 5608975608563 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwi
  · exact tqwj

private theorem tqwl : checkTree 199387062373213542599493807777207997205533596336 4470353560024711 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwm : checkTree 199387062373213542599493807777207997205533596336 1023710965245658819 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwn : checkTree 199387062373213542599493807777207997205533596336 4470353560024711 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwl
  · exact tqwm

private theorem tqwo : checkTree 199387062373213542599493807777207997205533596336 5608975608563 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwk
  · exact tqwn

private theorem tqwp : checkTree 199387062373213542599493807777207997205533596336 52438312964455487 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwq : checkTree 199387062373213542599493807777207997205533596336 12008373668860306523 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwr : checkTree 199387062373213542599493807777207997205533596336 52438312964455487 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwp
  · exact tqwq

private theorem tqws : checkTree 199387062373213542599493807777207997205533596336 41793335432671023139 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwt : checkTree 199387062373213542599493807777207997205533596336 9570673814081664298831 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwu : checkTree 199387062373213542599493807777207997205533596336 41793335432671023139 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqws
  · exact tqwt

private theorem tqwv : checkTree 199387062373213542599493807777207997205533596336 52438312964455487 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwr
  · exact tqwu

private theorem tqww : checkTree 199387062373213542599493807777207997205533596336 5608975608563 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwo
  · exact tqwv

private theorem tqwx : checkTree 199387062373213542599493807777207997205533596336 212067587 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwh
  · exact tqww

private theorem tqwy : checkTree 199387062373213542599493807777207997205533596336 11628301997971 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqwz : checkTree 199387062373213542599493807777207997205533596336 2662881157535359 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx0 : checkTree 199387062373213542599493807777207997205533596336 11628301997971 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwy
  · exact tqwz

private theorem tqx1 : checkTree 199387062373213542599493807777207997205533596336 9267756692382887 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx2 : checkTree 199387062373213542599493807777207997205533596336 2122316282555681123 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx3 : checkTree 199387062373213542599493807777207997205533596336 9267756692382887 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx1
  · exact tqx2

private theorem tqx4 : checkTree 199387062373213542599493807777207997205533596336 11628301997971 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx0
  · exact tqx3

private theorem tqx5 : checkTree 199387062373213542599493807777207997205533596336 108712995379030879 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx6 : checkTree 199387062373213542599493807777207997205533596336 24895275941798071291 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx7 : checkTree 199387062373213542599493807777207997205533596336 108712995379030879 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx5
  · exact tqx6

private theorem tqx8 : checkTree 199387062373213542599493807777207997205533596336 86644257317087610563 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqx9 : checkTree 199387062373213542599493807777207997205533596336 19841534925613062818927 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxa : checkTree 199387062373213542599493807777207997205533596336 86644257317087610563 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx8
  · exact tqx9

private theorem tqxb : checkTree 199387062373213542599493807777207997205533596336 108712995379030879 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx7
  · exact tqxa

private theorem tqxc : checkTree 199387062373213542599493807777207997205533596336 11628301997971 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqx4
  · exact tqxb

private theorem tqxd : checkTree 199387062373213542599493807777207997205533596336 307556959544334979 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxe : checkTree 199387062373213542599493807777207997205533596336 70430543735652710191 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxf : checkTree 199387062373213542599493807777207997205533596336 307556959544334979 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxd
  · exact tqxe

private theorem tqxg : checkTree 199387062373213542599493807777207997205533596336 245122896756834978263 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxh : checkTree 199387062373213542599493807777207997205533596336 56133143357315210022227 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxi : checkTree 199387062373213542599493807777207997205533596336 245122896756834978263 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxg
  · exact tqxh

private theorem tqxj : checkTree 199387062373213542599493807777207997205533596336 307556959544334979 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxf
  · exact tqxi

private theorem tqxk : checkTree 199387062373213542599493807777207997205533596336 2875350014779987718671 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxl : checkTree 199387062373213542599493807777207997205533596336 658455153384617187575659 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxm : checkTree 199387062373213542599493807777207997205533596336 2875350014779987718671 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxk
  · exact tqxl

private theorem tqxn : checkTree 199387062373213542599493807777207997205533596336 2291653961779650211780787 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxo : checkTree 199387062373213542599493807777207997205533596336 2875350014779987718671 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxm
  · exact tqxn

private theorem tqxp : checkTree 199387062373213542599493807777207997205533596336 307556959544334979 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxj
  · exact tqxo

private theorem tqxq : checkTree 199387062373213542599493807777207997205533596336 11628301997971 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxc
  · exact tqxp

private theorem tqxr : checkTree 199387062373213542599493807777207997205533596336 212067587 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqwx
  · exact tqxq

private theorem tqxs : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxt : checkTree 199387062373213542599493807777207997205533596336 4633878452225237 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxu : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxs
  · exact tqxt

private theorem tqxv : checkTree 199387062373213542599493807777207997205533596336 16127515835910541 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxw : checkTree 199387062373213542599493807777207997205533596336 3693201126423513889 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqxx : checkTree 199387062373213542599493807777207997205533596336 16127515835910541 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxv
  · exact tqxw

private theorem tqxy : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxu
  · exact tqxx

private theorem tqxz : checkTree 199387062373213542599493807777207997205533596336 189179605457876597 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy0 : checkTree 199387062373213542599493807777207997205533596336 43322129649853740713 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy1 : checkTree 199387062373213542599493807777207997205533596336 189179605457876597 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxz
  · exact tqy0

private theorem tqy2 : checkTree 199387062373213542599493807777207997205533596336 150776145549927647809 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy3 : checkTree 199387062373213542599493807777207997205533596336 34527737330933431348261 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy4 : checkTree 199387062373213542599493807777207997205533596336 150776145549927647809 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy2
  · exact tqy3

private theorem tqy5 : checkTree 199387062373213542599493807777207997205533596336 189179605457876597 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy1
  · exact tqy4

private theorem tqy6 : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxy
  · exact tqy5

private theorem tqy7 : checkTree 199387062373213542599493807777207997205533596336 535202843593472897 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy8 : checkTree 199387062373213542599493807777207997205533596336 122561451182905293413 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqy9 : checkTree 199387062373213542599493807777207997205533596336 535202843593472897 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy7
  · exact tqy8

private theorem tqya : checkTree 199387062373213542599493807777207997205533596336 426556666343997898909 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyb : checkTree 199387062373213542599493807777207997205533596336 97681476592775518850161 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyc : checkTree 199387062373213542599493807777207997205533596336 426556666343997898909 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqya
  · exact tqyb

private theorem tqyd : checkTree 199387062373213542599493807777207997205533596336 535202843593472897 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy9
  · exact tqyc

private theorem tqye : checkTree 199387062373213542599493807777207997205533596336 5003611384755378114053 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyf : checkTree 199387062373213542599493807777207997205533596336 1145827007108981588118137 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyg : checkTree 199387062373213542599493807777207997205533596336 5003611384755378114053 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqye
  · exact tqyf

private theorem tqyh : checkTree 199387062373213542599493807777207997205533596336 3987878273650036356900241 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyi : checkTree 199387062373213542599493807777207997205533596336 5003611384755378114053 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyg
  · exact tqyh

private theorem tqyj : checkTree 199387062373213542599493807777207997205533596336 535202843593472897 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyd
  · exact tqyi

private theorem tqyk : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqy6
  · exact tqyj

private theorem tqyl : checkTree 199387062373213542599493807777207997205533596336 1109560948344394849 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqym : checkTree 199387062373213542599493807777207997205533596336 254089457170866420421 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyn : checkTree 199387062373213542599493807777207997205533596336 1109560948344394849 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyl
  · exact tqym

private theorem tqyo : checkTree 199387062373213542599493807777207997205533596336 884320075830482694653 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyp : checkTree 199387062373213542599493807777207997205533596336 202509297365180537075537 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyq : checkTree 199387062373213542599493807777207997205533596336 884320075830482694653 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyo
  · exact tqyp

private theorem tqyr : checkTree 199387062373213542599493807777207997205533596336 1109560948344394849 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyn
  · exact tqyq

private theorem tqys : checkTree 199387062373213542599493807777207997205533596336 10373285306071747443301 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyt : checkTree 199387062373213542599493807777207997205533596336 2375482335090430164515929 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyu : checkTree 199387062373213542599493807777207997205533596336 10373285306071747443301 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqys
  · exact tqyt

private theorem tqyv : checkTree 199387062373213542599493807777207997205533596336 8267508388939182712310897 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyw : checkTree 199387062373213542599493807777207997205533596336 10373285306071747443301 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyu
  · exact tqyv

private theorem tqyx : checkTree 199387062373213542599493807777207997205533596336 1109560948344394849 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyr
  · exact tqyw

private theorem tqyy : checkTree 199387062373213542599493807777207997205533596336 29346777522760899361201 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqyz : checkTree 199387062373213542599493807777207997205533596336 6720412052712245953715029 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqz0 : checkTree 199387062373213542599493807777207997205533596336 29346777522760899361201 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyy
  · exact tqyz

private theorem tqz1 : checkTree 199387062373213542599493807777207997205533596336 23389381685640436790877197 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqz2 : checkTree 199387062373213542599493807777207997205533596336 29346777522760899361201 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqz0
  · exact tqz1

private theorem tqz3 : checkTree 199387062373213542599493807777207997205533596336 274363023060291648127868149 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqz4 : checkTree 199387062373213542599493807777207997205533596336 29346777522760899361201 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqz2
  · exact tqz3

private theorem tqz5 : checkTree 199387062373213542599493807777207997205533596336 1109560948344394849 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyx
  · exact tqz4

private theorem tqz6 : checkTree 199387062373213542599493807777207997205533596336 20235277083953 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqyk
  · exact tqz5

private theorem tqz7 : checkTree 199387062373213542599493807777207997205533596336 212067587 [(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqxr
  · exact tqz6

private theorem tqz8 : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqz9 : checkTree 199387062373213542599493807777207997205533596336 1414877537891613223 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqza : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqz8
  · exact tqz9

private theorem tqzb : checkTree 199387062373213542599493807777207997205533596336 4924268112225396239 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzc : checkTree 199387062373213542599493807777207997205533596336 1127657397699615738731 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzd : checkTree 199387062373213542599493807777207997205533596336 4924268112225396239 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzb
  · exact tqzc

private theorem tqze : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqza
  · exact tqzd

private theorem tqzf : checkTree 199387062373213542599493807777207997205533596336 57762838872265030663 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzg : checkTree 199387062373213542599493807777207997205533596336 13227690101748692021827 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzh : checkTree 199387062373213542599493807777207997205533596336 57762838872265030663 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzf
  · exact tqzg

private theorem tqzi : checkTree 199387062373213542599493807777207997205533596336 46036982581195229438411 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzj : checkTree 199387062373213542599493807777207997205533596336 10542469011093707541396119 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzk : checkTree 199387062373213542599493807777207997205533596336 46036982581195229438411 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzi
  · exact tqzj

private theorem tqzl : checkTree 199387062373213542599493807777207997205533596336 57762838872265030663 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzh
  · exact tqzk

private theorem tqzm : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqze
  · exact tqzl

private theorem tqzn : checkTree 199387062373213542599493807777207997205533596336 163415266374215188363 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzo : checkTree 199387062373213542599493807777207997205533596336 37422095999695278135127 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzp : checkTree 199387062373213542599493807777207997205533596336 163415266374215188363 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzn
  · exact tqzo

private theorem tqzq : checkTree 199387062373213542599493807777207997205533596336 130241967300249505125311 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzr : checkTree 199387062373213542599493807777207997205533596336 29825410511757136673696219 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzs : checkTree 199387062373213542599493807777207997205533596336 130241967300249505125311 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzq
  · exact tqzr

private theorem tqzt : checkTree 199387062373213542599493807777207997205533596336 163415266374215188363 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzp
  · exact tqzs

private theorem tqzu : checkTree 199387062373213542599493807777207997205533596336 1527769325332537796005687 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzv : checkTree 199387062373213542599493807777207997205533596336 163415266374215188363 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzt
  · exact tqzu

private theorem tqzw : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzm
  · exact tqzv

private theorem tqzx : checkTree 199387062373213542599493807777207997205533596336 338785939018387894571 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzy : checkTree 199387062373213542599493807777207997205533596336 77581980035210827856759 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tqzz : checkTree 199387062373213542599493807777207997205533596336 338785939018387894571 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzx
  · exact tqzy

private theorem tq100 : checkTree 199387062373213542599493807777207997205533596336 270012393397655151973087 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq101 : checkTree 199387062373213542599493807777207997205533596336 338785939018387894571 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzz
  · exact tq100

private theorem tq102 : checkTree 199387062373213542599493807777207997205533596336 3167309743882908426344279 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq103 : checkTree 199387062373213542599493807777207997205533596336 338785939018387894571 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq101
  · exact tq102

private theorem tq104 : checkTree 199387062373213542599493807777207997205533596336 8960549301097341423508379 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq105 : checkTree 199387062373213542599493807777207997205533596336 338785939018387894571 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq103
  · exact tq104

private theorem tq106 : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqzw
  · exact tq105

private theorem tq107 : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq108 : checkTree 199387062373213542599493807777207997205533596336 135006199788079842125437 [(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq109 : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq107
  · exact tq108

private theorem tq10a : checkTree 199387062373213542599493807777207997205533596336 469868739000435083729141 [(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq10b : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq109
  · exact tq10a

private theorem tq10c : checkTree 199387062373213542599493807777207997205533596336 5511672322352656960832797 [(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq10d : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10b
  · exact tq10c

private theorem tq10e : checkTree 199387062373213542599493807777207997205533596336 15592921302161239058409097 [(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq10f : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10d
  · exact tq10e

private theorem tq10g : checkTree 199387062373213542599493807777207997205533596336 32326615515195554512070249 [(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  decide +kernel

private theorem tq10h : checkTree 199387062373213542599493807777207997205533596336 589546723965414157753 [(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10f
  · exact tq10g

private theorem tq10i : checkTree 199387062373213542599493807777207997205533596336 6178504532277787 [(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq106
  · exact tq10h

private theorem tq10j : checkTree 199387062373213542599493807777207997205533596336 212067587 [(29134601,1),(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqz7
  · exact tq10i

private theorem tree228 : checkTree 199387062373213542599493807777207997205533596336 1 [(212067587,1),(29134601,1),(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tqw2
  · exact tq10j

private theorem primeCert29134601 : Nat.Prime 29134601 := by
  apply lucas_primality (a := 3)
  · rw [show 29134601-1 = bitsValue [false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true, true] by decide, ← bitsPowerCorrect]
    decide +kernel
  · intro q hq hd
    have he : 29134601-1 = 2^3*5^2*11*17*19*41 := by decide
    rw [he] at hd
    repeat rw [hq.dvd_mul] at hd
    have hcases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 19 ∨ q = 41 := by
      rcases hd with (((((h | h) | h) | h) | h) | h)
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp h
        tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (29134601-1)/2 = bitsValue [false, false, true, false, false, false, false, true, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (29134601-1)/5 = bitsValue [false, false, false, true, false, true, true, false, true, false, false, true, false, true, true, true, false, false, false, true, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (29134601-1)/11 = bitsValue [false, false, false, true, true, false, false, false, false, true, false, true, false, true, true, false, false, false, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (29134601-1)/17 = bitsValue [false, false, false, true, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (29134601-1)/19 = bitsValue [false, false, false, true, true, false, true, true, true, false, true, false, false, true, true, false, true, true, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (29134601-1)/41 = bitsValue [false, false, false, true, false, false, true, true, true, true, true, false, true, false, true, true, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel

private theorem primeCert212067587 : Nat.Prime 212067587 := by
  apply lucas_primality (a := 2)
  · rw [show 212067587-1 = bitsValue [false, true, false, false, false, false, false, false, true, false, true, false, false, true, true, true, true, true, false, false, false, true, false, true, false, false, true, true] by decide, ← bitsPowerCorrect]
    decide +kernel
  · intro q hq hd
    have he : 212067587-1 = 2*106033793 := by decide
    rw [he] at hd
    repeat rw [hq.dvd_mul] at hd
    have hcases : q = 2 ∨ q = 106033793 := by
      rcases hd with (h | h)
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 106033793)).mp h
        tauto
    rcases hcases with rfl | rfl
    · rw [show (212067587-1)/2 = bitsValue [true, false, false, false, false, false, false, true, false, true, false, false, true, true, true, true, true, false, false, false, true, false, true, false, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (212067587-1)/106033793 = bitsValue [false, true] by decide, ← bitsPowerCorrect]
      decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert228 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 228 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 228 : ℤ) ∧ (p+q+d)%2=0 := by
  rw [show Nat.fib 228 = 199387062373213542599493807777207997205533596336 by decide]
  apply certificate [(212067587,1),(29134601,1),(95419,1),(54833,1),(26449,1),(9349,1),(797,1),(229,1),(227,1),(113,1),(37,1),(3,2),(2,4)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact primeCert29134601 | exact primeCert212067587 | norm_num
  · exact tree228

private theorem tq10k : checkTree 64202014863723094126901777428873111802307548623680 1 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10l : checkTree 64202014863723094126901777428873111802307548623680 1103 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10m : checkTree 64202014863723094126901777428873111802307548623680 265823 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10n : checkTree 64202014863723094126901777428873111802307548623680 1103 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10l
  · exact tq10m

private theorem tq10o : checkTree 64202014863723094126901777428873111802307548623680 1 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10k
  · exact tq10n

private theorem tq10p : checkTree 64202014863723094126901777428873111802307548623680 1601 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10q : checkTree 64202014863723094126901777428873111802307548623680 385841 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10r : checkTree 64202014863723094126901777428873111802307548623680 1601 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10p
  · exact tq10q

private theorem tq10s : checkTree 64202014863723094126901777428873111802307548623680 1765903 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10t : checkTree 64202014863723094126901777428873111802307548623680 425582623 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10u : checkTree 64202014863723094126901777428873111802307548623680 1765903 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10s
  · exact tq10t

private theorem tq10v : checkTree 64202014863723094126901777428873111802307548623680 1601 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10r
  · exact tq10u

private theorem tq10w : checkTree 64202014863723094126901777428873111802307548623680 1 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10o
  · exact tq10v

private theorem tq10x : checkTree 64202014863723094126901777428873111802307548623680 2161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10y : checkTree 64202014863723094126901777428873111802307548623680 520801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq10z : checkTree 64202014863723094126901777428873111802307548623680 2161 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10x
  · exact tq10y

private theorem tq110 : checkTree 64202014863723094126901777428873111802307548623680 2383583 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq111 : checkTree 64202014863723094126901777428873111802307548623680 574443503 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq112 : checkTree 64202014863723094126901777428873111802307548623680 2383583 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq110
  · exact tq111

private theorem tq113 : checkTree 64202014863723094126901777428873111802307548623680 2161 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10z
  · exact tq112

private theorem tq114 : checkTree 64202014863723094126901777428873111802307548623680 3459761 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq115 : checkTree 64202014863723094126901777428873111802307548623680 833802401 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq116 : checkTree 64202014863723094126901777428873111802307548623680 3459761 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq114
  · exact tq115

private theorem tq117 : checkTree 64202014863723094126901777428873111802307548623680 3816116383 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq118 : checkTree 64202014863723094126901777428873111802307548623680 919684048303 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq119 : checkTree 64202014863723094126901777428873111802307548623680 3816116383 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq117
  · exact tq118

private theorem tq11a : checkTree 64202014863723094126901777428873111802307548623680 3459761 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq116
  · exact tq119

private theorem tq11b : checkTree 64202014863723094126901777428873111802307548623680 2161 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq113
  · exact tq11a

private theorem tq11c : checkTree 64202014863723094126901777428873111802307548623680 1 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq10w
  · exact tq11b

private theorem tq11d : checkTree 64202014863723094126901777428873111802307548623680 2521 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11e : checkTree 64202014863723094126901777428873111802307548623680 607561 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11f : checkTree 64202014863723094126901777428873111802307548623680 2521 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11d
  · exact tq11e

private theorem tq11g : checkTree 64202014863723094126901777428873111802307548623680 2780663 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11h : checkTree 64202014863723094126901777428873111802307548623680 670139783 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11i : checkTree 64202014863723094126901777428873111802307548623680 2780663 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11g
  · exact tq11h

private theorem tq11j : checkTree 64202014863723094126901777428873111802307548623680 2521 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11f
  · exact tq11i

private theorem tq11k : checkTree 64202014863723094126901777428873111802307548623680 4036121 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11l : checkTree 64202014863723094126901777428873111802307548623680 972705161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11m : checkTree 64202014863723094126901777428873111802307548623680 4036121 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11k
  · exact tq11l

private theorem tq11n : checkTree 64202014863723094126901777428873111802307548623680 4451841463 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11o : checkTree 64202014863723094126901777428873111802307548623680 1072893792583 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11p : checkTree 64202014863723094126901777428873111802307548623680 4451841463 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11n
  · exact tq11o

private theorem tq11q : checkTree 64202014863723094126901777428873111802307548623680 4036121 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11m
  · exact tq11p

private theorem tq11r : checkTree 64202014863723094126901777428873111802307548623680 2521 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11j
  · exact tq11q

private theorem tq11s : checkTree 64202014863723094126901777428873111802307548623680 5447881 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11t : checkTree 64202014863723094126901777428873111802307548623680 1312939321 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11u : checkTree 64202014863723094126901777428873111802307548623680 5447881 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11s
  · exact tq11t

private theorem tq11v : checkTree 64202014863723094126901777428873111802307548623680 6009012743 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11w : checkTree 64202014863723094126901777428873111802307548623680 1448172071063 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq11x : checkTree 64202014863723094126901777428873111802307548623680 6009012743 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11v
  · exact tq11w

private theorem tq11y : checkTree 64202014863723094126901777428873111802307548623680 5447881 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11u
  · exact tq11x

private theorem tq11z : checkTree 64202014863723094126901777428873111802307548623680 8722057481 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq120 : checkTree 64202014863723094126901777428873111802307548623680 2102015852921 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq121 : checkTree 64202014863723094126901777428873111802307548623680 8722057481 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11z
  · exact tq120

private theorem tq122 : checkTree 64202014863723094126901777428873111802307548623680 9620429401543 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq123 : checkTree 64202014863723094126901777428873111802307548623680 2318523485771863 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq124 : checkTree 64202014863723094126901777428873111802307548623680 9620429401543 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq122
  · exact tq123

private theorem tq125 : checkTree 64202014863723094126901777428873111802307548623680 8722057481 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq121
  · exact tq124

private theorem tq126 : checkTree 64202014863723094126901777428873111802307548623680 5447881 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11y
  · exact tq125

private theorem tq127 : checkTree 64202014863723094126901777428873111802307548623680 2521 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11r
  · exact tq126

private theorem tq128 : checkTree 64202014863723094126901777428873111802307548623680 1 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq11c
  · exact tq127

private theorem tq129 : checkTree 64202014863723094126901777428873111802307548623680 3041 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12a : checkTree 64202014863723094126901777428873111802307548623680 732881 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12b : checkTree 64202014863723094126901777428873111802307548623680 3041 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq129
  · exact tq12a

private theorem tq12c : checkTree 64202014863723094126901777428873111802307548623680 3354223 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12d : checkTree 64202014863723094126901777428873111802307548623680 808367743 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12e : checkTree 64202014863723094126901777428873111802307548623680 3354223 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12c
  · exact tq12d

private theorem tq12f : checkTree 64202014863723094126901777428873111802307548623680 3041 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12b
  · exact tq12e

private theorem tq12g : checkTree 64202014863723094126901777428873111802307548623680 4868641 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12h : checkTree 64202014863723094126901777428873111802307548623680 1173342481 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12i : checkTree 64202014863723094126901777428873111802307548623680 4868641 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12g
  · exact tq12h

private theorem tq12j : checkTree 64202014863723094126901777428873111802307548623680 5370111023 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12k : checkTree 64202014863723094126901777428873111802307548623680 1294196756543 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12l : checkTree 64202014863723094126901777428873111802307548623680 5370111023 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12j
  · exact tq12k

private theorem tq12m : checkTree 64202014863723094126901777428873111802307548623680 4868641 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12i
  · exact tq12l

private theorem tq12n : checkTree 64202014863723094126901777428873111802307548623680 3041 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12f
  · exact tq12m

private theorem tq12o : checkTree 64202014863723094126901777428873111802307548623680 6571601 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12p : checkTree 64202014863723094126901777428873111802307548623680 1583755841 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12q : checkTree 64202014863723094126901777428873111802307548623680 6571601 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12o
  · exact tq12p

private theorem tq12r : checkTree 64202014863723094126901777428873111802307548623680 7248475903 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12s : checkTree 64202014863723094126901777428873111802307548623680 1746882692623 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12t : checkTree 64202014863723094126901777428873111802307548623680 7248475903 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12r
  · exact tq12s

private theorem tq12u : checkTree 64202014863723094126901777428873111802307548623680 6571601 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12q
  · exact tq12t

private theorem tq12v : checkTree 64202014863723094126901777428873111802307548623680 10521133201 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12w : checkTree 64202014863723094126901777428873111802307548623680 2535593101441 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12x : checkTree 64202014863723094126901777428873111802307548623680 10521133201 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12v
  · exact tq12w

private theorem tq12y : checkTree 64202014863723094126901777428873111802307548623680 11604809920703 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq12z : checkTree 64202014863723094126901777428873111802307548623680 2796759190889423 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq130 : checkTree 64202014863723094126901777428873111802307548623680 11604809920703 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12y
  · exact tq12z

private theorem tq131 : checkTree 64202014863723094126901777428873111802307548623680 10521133201 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12x
  · exact tq130

private theorem tq132 : checkTree 64202014863723094126901777428873111802307548623680 6571601 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12u
  · exact tq131

private theorem tq133 : checkTree 64202014863723094126901777428873111802307548623680 3041 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq12n
  · exact tq132

private theorem tq134 : checkTree 64202014863723094126901777428873111802307548623680 7666361 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq135 : checkTree 64202014863723094126901777428873111802307548623680 1847593001 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq136 : checkTree 64202014863723094126901777428873111802307548623680 7666361 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq134
  · exact tq135

private theorem tq137 : checkTree 64202014863723094126901777428873111802307548623680 8455996183 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq138 : checkTree 64202014863723094126901777428873111802307548623680 2037895080103 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq139 : checkTree 64202014863723094126901777428873111802307548623680 8455996183 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq137
  · exact tq138

private theorem tq13a : checkTree 64202014863723094126901777428873111802307548623680 7666361 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq136
  · exact tq139

private theorem tq13b : checkTree 64202014863723094126901777428873111802307548623680 12273843961 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13c : checkTree 64202014863723094126901777428873111802307548623680 2957996394601 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13d : checkTree 64202014863723094126901777428873111802307548623680 12273843961 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13b
  · exact tq13c

private theorem tq13e : checkTree 64202014863723094126901777428873111802307548623680 13538049888983 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13f : checkTree 64202014863723094126901777428873111802307548623680 3262670023244903 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13g : checkTree 64202014863723094126901777428873111802307548623680 13538049888983 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13e
  · exact tq13f

private theorem tq13h : checkTree 64202014863723094126901777428873111802307548623680 12273843961 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13d
  · exact tq13g

private theorem tq13i : checkTree 64202014863723094126901777428873111802307548623680 7666361 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13a
  · exact tq13h

private theorem tq13j : checkTree 64202014863723094126901777428873111802307548623680 16567006121 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13k : checkTree 64202014863723094126901777428873111802307548623680 3992648475161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13l : checkTree 64202014863723094126901777428873111802307548623680 16567006121 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13j
  · exact tq13k

private theorem tq13m : checkTree 64202014863723094126901777428873111802307548623680 18273407751463 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13n : checkTree 64202014863723094126901777428873111802307548623680 4403891268102583 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13o : checkTree 64202014863723094126901777428873111802307548623680 18273407751463 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13m
  · exact tq13n

private theorem tq13p : checkTree 64202014863723094126901777428873111802307548623680 16567006121 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13l
  · exact tq13o

private theorem tq13q : checkTree 64202014863723094126901777428873111802307548623680 26523776799721 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13r : checkTree 64202014863723094126901777428873111802307548623680 6392230208732761 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13s : checkTree 64202014863723094126901777428873111802307548623680 26523776799721 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13q
  · exact tq13r

private theorem tq13t : checkTree 64202014863723094126901777428873111802307548623680 29255725810092263 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13u : checkTree 64202014863723094126901777428873111802307548623680 7050629920232235383 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq13v : checkTree 64202014863723094126901777428873111802307548623680 29255725810092263 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13t
  · exact tq13u

private theorem tq13w : checkTree 64202014863723094126901777428873111802307548623680 26523776799721 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13s
  · exact tq13v

private theorem tq13x : checkTree 64202014863723094126901777428873111802307548623680 16567006121 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13p
  · exact tq13w

private theorem tq13y : checkTree 64202014863723094126901777428873111802307548623680 7666361 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq13i
  · exact tq13x

private theorem tq13z : checkTree 64202014863723094126901777428873111802307548623680 3041 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq133
  · exact tq13y

private theorem tq140 : checkTree 64202014863723094126901777428873111802307548623680 1 [(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq128
  · exact tq13z

private theorem tq141 : checkTree 64202014863723094126901777428873111802307548623680 20641 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq142 : checkTree 64202014863723094126901777428873111802307548623680 4974481 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq143 : checkTree 64202014863723094126901777428873111802307548623680 20641 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq141
  · exact tq142

private theorem tq144 : checkTree 64202014863723094126901777428873111802307548623680 22767023 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq145 : checkTree 64202014863723094126901777428873111802307548623680 5486852543 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq146 : checkTree 64202014863723094126901777428873111802307548623680 22767023 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq144
  · exact tq145

private theorem tq147 : checkTree 64202014863723094126901777428873111802307548623680 20641 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq143
  · exact tq146

private theorem tq148 : checkTree 64202014863723094126901777428873111802307548623680 33046241 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq149 : checkTree 64202014863723094126901777428873111802307548623680 7964144081 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14a : checkTree 64202014863723094126901777428873111802307548623680 33046241 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq148
  · exact tq149

private theorem tq14b : checkTree 64202014863723094126901777428873111802307548623680 36450003823 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14c : checkTree 64202014863723094126901777428873111802307548623680 8784450921343 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14d : checkTree 64202014863723094126901777428873111802307548623680 36450003823 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14b
  · exact tq14c

private theorem tq14e : checkTree 64202014863723094126901777428873111802307548623680 33046241 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14a
  · exact tq14d

private theorem tq14f : checkTree 64202014863723094126901777428873111802307548623680 20641 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq147
  · exact tq14e

private theorem tq14g : checkTree 64202014863723094126901777428873111802307548623680 44605201 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14h : checkTree 64202014863723094126901777428873111802307548623680 10749853441 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14i : checkTree 64202014863723094126901777428873111802307548623680 44605201 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14g
  · exact tq14h

private theorem tq14j : checkTree 64202014863723094126901777428873111802307548623680 49199536703 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14k : checkTree 64202014863723094126901777428873111802307548623680 11857088345423 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14l : checkTree 64202014863723094126901777428873111802307548623680 49199536703 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14j
  · exact tq14k

private theorem tq14m : checkTree 64202014863723094126901777428873111802307548623680 44605201 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14i
  · exact tq14l

private theorem tq14n : checkTree 64202014863723094126901777428873111802307548623680 71412926801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14o : checkTree 64202014863723094126901777428873111802307548623680 17210515359041 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14p : checkTree 64202014863723094126901777428873111802307548623680 71412926801 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14n
  · exact tq14o

private theorem tq14q : checkTree 64202014863723094126901777428873111802307548623680 78768458261503 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14r : checkTree 64202014863723094126901777428873111802307548623680 18983198441022223 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14s : checkTree 64202014863723094126901777428873111802307548623680 78768458261503 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14q
  · exact tq14r

private theorem tq14t : checkTree 64202014863723094126901777428873111802307548623680 71412926801 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14p
  · exact tq14s

private theorem tq14u : checkTree 64202014863723094126901777428873111802307548623680 44605201 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14m
  · exact tq14t

private theorem tq14v : checkTree 64202014863723094126901777428873111802307548623680 20641 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14f
  · exact tq14u

private theorem tq14w : checkTree 64202014863723094126901777428873111802307548623680 52035961 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14x : checkTree 64202014863723094126901777428873111802307548623680 12540666601 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq14y : checkTree 64202014863723094126901777428873111802307548623680 52035961 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14w
  · exact tq14x

private theorem tq14z : checkTree 64202014863723094126901777428873111802307548623680 57395664983 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq150 : checkTree 64202014863723094126901777428873111802307548623680 13832355260903 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq151 : checkTree 64202014863723094126901777428873111802307548623680 57395664983 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14z
  · exact tq150

private theorem tq152 : checkTree 64202014863723094126901777428873111802307548623680 52035961 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14y
  · exact tq151

private theorem tq153 : checkTree 64202014863723094126901777428873111802307548623680 83309573561 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq154 : checkTree 64202014863723094126901777428873111802307548623680 20077607228201 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq155 : checkTree 64202014863723094126901777428873111802307548623680 83309573561 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq153
  · exact tq154

private theorem tq156 : checkTree 64202014863723094126901777428873111802307548623680 91890459637783 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq157 : checkTree 64202014863723094126901777428873111802307548623680 22145600772705703 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq158 : checkTree 64202014863723094126901777428873111802307548623680 91890459637783 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq156
  · exact tq157

private theorem tq159 : checkTree 64202014863723094126901777428873111802307548623680 83309573561 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq155
  · exact tq158

private theorem tq15a : checkTree 64202014863723094126901777428873111802307548623680 52035961 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq152
  · exact tq159

private theorem tq15b : checkTree 64202014863723094126901777428873111802307548623680 112449711721 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15c : checkTree 64202014863723094126901777428873111802307548623680 27100380524761 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15d : checkTree 64202014863723094126901777428873111802307548623680 112449711721 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15b
  · exact tq15c

private theorem tq15e : checkTree 64202014863723094126901777428873111802307548623680 124032032028263 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15f : checkTree 64202014863723094126901777428873111802307548623680 29891719718811383 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15g : checkTree 64202014863723094126901777428873111802307548623680 124032032028263 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15e
  · exact tq15f

private theorem tq15h : checkTree 64202014863723094126901777428873111802307548623680 112449711721 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15d
  · exact tq15g

private theorem tq15i : checkTree 64202014863723094126901777428873111802307548623680 180031988465321 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15j : checkTree 64202014863723094126901777428873111802307548623680 43387709220142361 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15k : checkTree 64202014863723094126901777428873111802307548623680 180031988465321 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15i
  · exact tq15j

private theorem tq15l : checkTree 64202014863723094126901777428873111802307548623680 198575283277249063 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15m : checkTree 64202014863723094126901777428873111802307548623680 47856643269817024183 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15n : checkTree 64202014863723094126901777428873111802307548623680 198575283277249063 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15l
  · exact tq15m

private theorem tq15o : checkTree 64202014863723094126901777428873111802307548623680 180031988465321 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15k
  · exact tq15n

private theorem tq15p : checkTree 64202014863723094126901777428873111802307548623680 112449711721 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15h
  · exact tq15o

private theorem tq15q : checkTree 64202014863723094126901777428873111802307548623680 52035961 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15a
  · exact tq15p

private theorem tq15r : checkTree 64202014863723094126901777428873111802307548623680 20641 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq14v
  · exact tq15q

private theorem tq15s : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15t : checkTree 64202014863723094126901777428873111802307548623680 15127396721 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15u : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15s
  · exact tq15t

private theorem tq15v : checkTree 64202014863723094126901777428873111802307548623680 69234516943 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15w : checkTree 64202014863723094126901777428873111802307548623680 16685518583263 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq15x : checkTree 64202014863723094126901777428873111802307548623680 69234516943 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15v
  · exact tq15w

private theorem tq15y : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15u
  · exact tq15x

private theorem tq15z : checkTree 64202014863723094126901777428873111802307548623680 100493618881 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq160 : checkTree 64202014863723094126901777428873111802307548623680 24218962150321 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq161 : checkTree 64202014863723094126901777428873111802307548623680 100493618881 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15z
  · exact tq160

private theorem tq162 : checkTree 64202014863723094126901777428873111802307548623680 110844461625743 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq163 : checkTree 64202014863723094126901777428873111802307548623680 26713515251804063 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq164 : checkTree 64202014863723094126901777428873111802307548623680 110844461625743 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq162
  · exact tq163

private theorem tq165 : checkTree 64202014863723094126901777428873111802307548623680 100493618881 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq161
  · exact tq164

private theorem tq166 : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15y
  · exact tq165

private theorem tq167 : checkTree 64202014863723094126901777428873111802307548623680 135644416241 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq168 : checkTree 64202014863723094126901777428873111802307548623680 32690304314081 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq169 : checkTree 64202014863723094126901777428873111802307548623680 135644416241 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq167
  · exact tq168

private theorem tq16a : checkTree 64202014863723094126901777428873111802307548623680 149615791113823 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16b : checkTree 64202014863723094126901777428873111802307548623680 36057405658431343 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16c : checkTree 64202014863723094126901777428873111802307548623680 149615791113823 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16a
  · exact tq16b

private theorem tq16d : checkTree 64202014863723094126901777428873111802307548623680 135644416241 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq169
  · exact tq16c

private theorem tq16e : checkTree 64202014863723094126901777428873111802307548623680 217166710401841 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16f : checkTree 64202014863723094126901777428873111802307548623680 52337177206843681 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16g : checkTree 64202014863723094126901777428873111802307548623680 217166710401841 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16e
  · exact tq16f

private theorem tq16h : checkTree 64202014863723094126901777428873111802307548623680 239534881573230623 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16i : checkTree 64202014863723094126901777428873111802307548623680 57727906459148580143 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16j : checkTree 64202014863723094126901777428873111802307548623680 239534881573230623 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16h
  · exact tq16i

private theorem tq16k : checkTree 64202014863723094126901777428873111802307548623680 217166710401841 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16g
  · exact tq16j

private theorem tq16l : checkTree 64202014863723094126901777428873111802307548623680 135644416241 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16d
  · exact tq16k

private theorem tq16m : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq166
  · exact tq16l

private theorem tq16n : checkTree 64202014863723094126901777428873111802307548623680 158241357401 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16o : checkTree 64202014863723094126901777428873111802307548623680 38136167133641 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16p : checkTree 64202014863723094126901777428873111802307548623680 158241357401 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16n
  · exact tq16o

private theorem tq16q : checkTree 64202014863723094126901777428873111802307548623680 174540217213303 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16r : checkTree 64202014863723094126901777428873111802307548623680 42064192348406023 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16s : checkTree 64202014863723094126901777428873111802307548623680 174540217213303 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16q
  · exact tq16r

private theorem tq16t : checkTree 64202014863723094126901777428873111802307548623680 158241357401 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16p
  · exact tq16s

private theorem tq16u : checkTree 64202014863723094126901777428873111802307548623680 253344413199001 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16v : checkTree 64202014863723094126901777428873111802307548623680 61056003580959241 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16w : checkTree 64202014863723094126901777428873111802307548623680 253344413199001 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16u
  · exact tq16v

private theorem tq16x : checkTree 64202014863723094126901777428873111802307548623680 279438887758498103 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16y : checkTree 64202014863723094126901777428873111802307548623680 67344771949798042823 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq16z : checkTree 64202014863723094126901777428873111802307548623680 279438887758498103 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16x
  · exact tq16y

private theorem tq170 : checkTree 64202014863723094126901777428873111802307548623680 253344413199001 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16w
  · exact tq16z

private theorem tq171 : checkTree 64202014863723094126901777428873111802307548623680 158241357401 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16t
  · exact tq170

private theorem tq172 : checkTree 64202014863723094126901777428873111802307548623680 341959573343561 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq173 : checkTree 64202014863723094126901777428873111802307548623680 82412257175798201 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq174 : checkTree 64202014863723094126901777428873111802307548623680 341959573343561 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq172
  · exact tq173

private theorem tq175 : checkTree 64202014863723094126901777428873111802307548623680 377181409397947783 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq176 : checkTree 64202014863723094126901777428873111802307548623680 90900719664905415703 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq177 : checkTree 64202014863723094126901777428873111802307548623680 377181409397947783 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq175
  · exact tq176

private theorem tq178 : checkTree 64202014863723094126901777428873111802307548623680 341959573343561 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq174
  · exact tq177

private theorem tq179 : checkTree 64202014863723094126901777428873111802307548623680 547477276923041161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17a : checkTree 64202014863723094126901777428873111802307548623680 131942023738452919801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17b : checkTree 64202014863723094126901777428873111802307548623680 547477276923041161 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq179
  · exact tq17a

private theorem tq17c : checkTree 64202014863723094126901777428873111802307548623680 603867436446114400583 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17d : checkTree 64202014863723094126901777428873111802307548623680 145532052183513570540503 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17e : checkTree 64202014863723094126901777428873111802307548623680 603867436446114400583 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17c
  · exact tq17d

private theorem tq17f : checkTree 64202014863723094126901777428873111802307548623680 547477276923041161 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17b
  · exact tq17e

private theorem tq17g : checkTree 64202014863723094126901777428873111802307548623680 341959573343561 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq178
  · exact tq17f

private theorem tq17h : checkTree 64202014863723094126901777428873111802307548623680 158241357401 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq171
  · exact tq17g

private theorem tq17i : checkTree 64202014863723094126901777428873111802307548623680 62769281 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq16m
  · exact tq17h

private theorem tq17j : checkTree 64202014863723094126901777428873111802307548623680 20641 [(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq15r
  · exact tq17i

private theorem tq17k : checkTree 64202014863723094126901777428873111802307548623680 1 [(20641,1),(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq140
  · exact tq17j

private theorem tq17l : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17m : checkTree 64202014863723094126901777428873111802307548623680 5720352009009361 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17n : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17l
  · exact tq17m

private theorem tq17o : checkTree 64202014863723094126901777428873111802307548623680 26180698198910063 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17p : checkTree 64202014863723094126901777428873111802307548623680 6309548265937325183 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17q : checkTree 64202014863723094126901777428873111802307548623680 26180698198910063 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17o
  · exact tq17p

private theorem tq17r : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17n
  · exact tq17q

private theorem tq17s : checkTree 64202014863723094126901777428873111802307548623680 38001176624165921 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17t : checkTree 64202014863723094126901777428873111802307548623680 9158283566423986961 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17u : checkTree 64202014863723094126901777428873111802307548623680 38001176624165921 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17s
  · exact tq17t

private theorem tq17v : checkTree 64202014863723094126901777428873111802307548623680 41915297816455010863 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17w : checkTree 64202014863723094126901777428873111802307548623680 10101586773765657617983 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq17x : checkTree 64202014863723094126901777428873111802307548623680 41915297816455010863 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17v
  · exact tq17w

private theorem tq17y : checkTree 64202014863723094126901777428873111802307548623680 38001176624165921 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17u
  · exact tq17x

private theorem tq17z : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17r
  · exact tq17y

private theorem tq180 : checkTree 64202014863723094126901777428873111802307548623680 51293280877465681 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq181 : checkTree 64202014863723094126901777428873111802307548623680 12361680691469229121 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq182 : checkTree 64202014863723094126901777428873111802307548623680 51293280877465681 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq180
  · exact tq181

private theorem tq183 : checkTree 64202014863723094126901777428873111802307548623680 56576488807844646143 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq184 : checkTree 64202014863723094126901777428873111802307548623680 13634933802690559720463 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq185 : checkTree 64202014863723094126901777428873111802307548623680 56576488807844646143 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq183
  · exact tq184

private theorem tq186 : checkTree 64202014863723094126901777428873111802307548623680 51293280877465681 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq182
  · exact tq185

private theorem tq187 : checkTree 64202014863723094126901777428873111802307548623680 82120542684822555281 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq188 : checkTree 64202014863723094126901777428873111802307548623680 19791050787042235822721 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq189 : checkTree 64202014863723094126901777428873111802307548623680 82120542684822555281 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq187
  · exact tq188

private theorem tq18a : checkTree 64202014863723094126901777428873111802307548623680 90578958581359278474943 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18b : checkTree 64202014863723094126901777428873111802307548623680 21829529018107586112461263 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18c : checkTree 64202014863723094126901777428873111802307548623680 90578958581359278474943 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18a
  · exact tq18b

private theorem tq18d : checkTree 64202014863723094126901777428873111802307548623680 82120542684822555281 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq189
  · exact tq18c

private theorem tq18e : checkTree 64202014863723094126901777428873111802307548623680 51293280877465681 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq186
  · exact tq18d

private theorem tq18f : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17z
  · exact tq18e

private theorem tq18g : checkTree 64202014863723094126901777428873111802307548623680 59838205040301241 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18h : checkTree 64202014863723094126901777428873111802307548623680 14421007414712599081 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18i : checkTree 64202014863723094126901777428873111802307548623680 59838205040301241 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18g
  · exact tq18h

private theorem tq18j : checkTree 64202014863723094126901777428873111802307548623680 66001540159452268823 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18k : checkTree 64202014863723094126901777428873111802307548623680 15906371178427996786343 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18l : checkTree 64202014863723094126901777428873111802307548623680 66001540159452268823 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18j
  · exact tq18k

private theorem tq18m : checkTree 64202014863723094126901777428873111802307548623680 59838205040301241 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18i
  · exact tq18l

private theorem tq18n : checkTree 64202014863723094126901777428873111802307548623680 95800966269522286841 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18o : checkTree 64202014863723094126901777428873111802307548623680 23088032870954871128681 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18p : checkTree 64202014863723094126901777428873111802307548623680 95800966269522286841 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18n
  · exact tq18o

private theorem tq18q : checkTree 64202014863723094126901777428873111802307548623680 105668465795283082385623 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18r : checkTree 64202014863723094126901777428873111802307548623680 25466100256663222854935143 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18s : checkTree 64202014863723094126901777428873111802307548623680 105668465795283082385623 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18q
  · exact tq18r

private theorem tq18t : checkTree 64202014863723094126901777428873111802307548623680 95800966269522286841 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18p
  · exact tq18s

private theorem tq18u : checkTree 64202014863723094126901777428873111802307548623680 59838205040301241 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18m
  · exact tq18t

private theorem tq18v : checkTree 64202014863723094126901777428873111802307548623680 129310361092090981801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18w : checkTree 64202014863723094126901777428873111802307548623680 31163797023193926614041 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18x : checkTree 64202014863723094126901777428873111802307548623680 129310361092090981801 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18v
  · exact tq18w

private theorem tq18y : checkTree 64202014863723094126901777428873111802307548623680 142629328284576352926503 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq18z : checkTree 64202014863723094126901777428873111802307548623680 34373668116582901055287223 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq190 : checkTree 64202014863723094126901777428873111802307548623680 142629328284576352926503 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18y
  · exact tq18z

private theorem tq191 : checkTree 64202014863723094126901777428873111802307548623680 129310361092090981801 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18x
  · exact tq190

private theorem tq192 : checkTree 64202014863723094126901777428873111802307548623680 207025888108437661863401 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq193 : checkTree 64202014863723094126901777428873111802307548623680 49893239034133476509079641 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq194 : checkTree 64202014863723094126901777428873111802307548623680 207025888108437661863401 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq192
  · exact tq193

private theorem tq195 : checkTree 64202014863723094126901777428873111802307548623680 228349554583606741035331303 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq196 : checkTree 64202014863723094126901777428873111802307548623680 207025888108437661863401 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq194
  · exact tq195

private theorem tq197 : checkTree 64202014863723094126901777428873111802307548623680 129310361092090981801 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq191
  · exact tq196

private theorem tq198 : checkTree 64202014863723094126901777428873111802307548623680 59838205040301241 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18u
  · exact tq197

private theorem tq199 : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq18f
  · exact tq198

private theorem tq19a : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19b : checkTree 64202014863723094126901777428873111802307548623680 17395590459397466801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19c : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19a
  · exact tq19b

private theorem tq19d : checkTree 64202014863723094126901777428873111802307548623680 79615503222885501583 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19e : checkTree 64202014863723094126901777428873111802307548623680 19187336276715405881503 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19f : checkTree 64202014863723094126901777428873111802307548623680 79615503222885501583 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19d
  · exact tq19e

private theorem tq19g : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19c
  · exact tq19f

private theorem tq19h : checkTree 64202014863723094126901777428873111802307548623680 115561578114088565761 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19i : checkTree 64202014863723094126901777428873111802307548623680 27850340325495344348401 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19j : checkTree 64202014863723094126901777428873111802307548623680 115561578114088565761 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19h
  · exact tq19i

private theorem tq19k : checkTree 64202014863723094126901777428873111802307548623680 127464420659839688034383 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19l : checkTree 64202014863723094126901777428873111802307548623680 30718925379021364816286303 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19m : checkTree 64202014863723094126901777428873111802307548623680 127464420659839688034383 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19k
  · exact tq19l

private theorem tq19n : checkTree 64202014863723094126901777428873111802307548623680 115561578114088565761 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19j
  · exact tq19m

private theorem tq19o : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19g
  · exact tq19n

private theorem tq19p : checkTree 64202014863723094126901777428873111802307548623680 155982867148373135921 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19q : checkTree 64202014863723094126901777428873111802307548623680 37591870982757925756961 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19r : checkTree 64202014863723094126901777428873111802307548623680 155982867148373135921 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19p
  · exact tq19q

private theorem tq19s : checkTree 64202014863723094126901777428873111802307548623680 172049102464655568920863 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19t : checkTree 64202014863723094126901777428873111802307548623680 41463833693981992109927983 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19u : checkTree 64202014863723094126901777428873111802307548623680 172049102464655568920863 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19s
  · exact tq19t

private theorem tq19v : checkTree 64202014863723094126901777428873111802307548623680 155982867148373135921 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19r
  · exact tq19u

private theorem tq19w : checkTree 64202014863723094126901777428873111802307548623680 249728570304545390609521 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19x : checkTree 64202014863723094126901777428873111802307548623680 60184585443395439136894561 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq19y : checkTree 64202014863723094126901777428873111802307548623680 249728570304545390609521 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19w
  · exact tq19x

private theorem tq19z : checkTree 64202014863723094126901777428873111802307548623680 275450613045913565842301663 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1a0 : checkTree 64202014863723094126901777428873111802307548623680 249728570304545390609521 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19y
  · exact tq19z

private theorem tq1a1 : checkTree 64202014863723094126901777428873111802307548623680 155982867148373135921 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19v
  · exact tq1a0

private theorem tq1a2 : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq19o
  · exact tq1a1

private theorem tq1a3 : checkTree 64202014863723094126901777428873111802307548623680 181967981527556073881 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1a4 : checkTree 64202014863723094126901777428873111802307548623680 43854283548141013805321 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1a5 : checkTree 64202014863723094126901777428873111802307548623680 181967981527556073881 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a3
  · exact tq1a4

private theorem tq1a6 : checkTree 64202014863723094126901777428873111802307548623680 200710683624894349490743 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1a7 : checkTree 64202014863723094126901777428873111802307548623680 48371274753599538227269063 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1a8 : checkTree 64202014863723094126901777428873111802307548623680 200710683624894349490743 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a6
  · exact tq1a7

private theorem tq1a9 : checkTree 64202014863723094126901777428873111802307548623680 181967981527556073881 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a5
  · exact tq1a8

private theorem tq1aa : checkTree 64202014863723094126901777428873111802307548623680 291330738425617274283481 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ab : checkTree 64202014863723094126901777428873111802307548623680 70210707960573763102318921 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ac : checkTree 64202014863723094126901777428873111802307548623680 291330738425617274283481 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1aa
  · exact tq1ab

private theorem tq1ad : checkTree 64202014863723094126901777428873111802307548623680 321337804483455853534679543 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ae : checkTree 64202014863723094126901777428873111802307548623680 291330738425617274283481 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ac
  · exact tq1ad

private theorem tq1af : checkTree 64202014863723094126901777428873111802307548623680 181967981527556073881 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a9
  · exact tq1ae

private theorem tq1ag : checkTree 64202014863723094126901777428873111802307548623680 393232808081048675656841 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ah : checkTree 64202014863723094126901777428873111802307548623680 94769106747532730833298681 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ai : checkTree 64202014863723094126901777428873111802307548623680 393232808081048675656841 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ag
  · exact tq1ah

private theorem tq1aj : checkTree 64202014863723094126901777428873111802307548623680 433735787313396689249495623 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ak : checkTree 64202014863723094126901777428873111802307548623680 393232808081048675656841 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ai
  · exact tq1aj

private theorem tq1al : checkTree 64202014863723094126901777428873111802307548623680 629565725737758929726602441 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1am : checkTree 64202014863723094126901777428873111802307548623680 393232808081048675656841 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ak
  · exact tq1al

private theorem tq1an : checkTree 64202014863723094126901777428873111802307548623680 181967981527556073881 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1af
  · exact tq1am

private theorem tq1ao : checkTree 64202014863723094126901777428873111802307548623680 72180873275508161 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1a2
  · exact tq1an

private theorem tq1ap : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq199
  · exact tq1ao

private theorem tq1aq : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ar : checkTree 64202014863723094126901777428873111802307548623680 118073785817962220401 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1as : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1aq
  · exact tq1ar

private theorem tq1at : checkTree 64202014863723094126901777428873111802307548623680 540395791523702610383 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1au : checkTree 64202014863723094126901777428873111802307548623680 130235385757212329102303 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1av : checkTree 64202014863723094126901777428873111802307548623680 540395791523702610383 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1at
  · exact tq1au

private theorem tq1aw : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1as
  · exact tq1av

private theorem tq1ax : checkTree 64202014863723094126901777428873111802307548623680 784382286699408775361 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ay : checkTree 64202014863723094126901777428873111802307548623680 189036131094557514862001 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1az : checkTree 64202014863723094126901777428873111802307548623680 784382286699408775361 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ax
  · exact tq1ay

private theorem tq1b0 : checkTree 64202014863723094126901777428873111802307548623680 865173662229447879223183 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1b1 : checkTree 64202014863723094126901777428873111802307548623680 208506852597296938892787103 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1b2 : checkTree 64202014863723094126901777428873111802307548623680 865173662229447879223183 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1b0
  · exact tq1b1

private theorem tq1b3 : checkTree 64202014863723094126901777428873111802307548623680 784382286699408775361 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1az
  · exact tq1b2

private theorem tq1b4 : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1aw
  · exact tq1b3

private theorem tq1b5 : checkTree 64202014863723094126901777428873111802307548623680 1058744610591769121521 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1b6 : checkTree 64202014863723094126901777428873111802307548623680 255157451152616358286561 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1b7 : checkTree 64202014863723094126901777428873111802307548623680 1058744610591769121521 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1b5
  · exact tq1b6

private theorem tq1b8 : checkTree 64202014863723094126901777428873111802307548623680 1167795305482721341037663 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1b9 : checkTree 64202014863723094126901777428873111802307548623680 281438668621335843190076783 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ba : checkTree 64202014863723094126901777428873111802307548623680 1167795305482721341037663 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1b8
  · exact tq1b9

private theorem tq1bb : checkTree 64202014863723094126901777428873111802307548623680 1058744610591769121521 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1b7
  · exact tq1ba

private theorem tq1bc : checkTree 64202014863723094126901777428873111802307548623680 1695050121557422363555121 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bd : checkTree 64202014863723094126901777428873111802307548623680 408507079295338789616784161 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1be : checkTree 64202014863723094126901777428873111802307548623680 1695050121557422363555121 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bc
  · exact tq1bd

private theorem tq1bf : checkTree 64202014863723094126901777428873111802307548623680 1869640284077836867001298463 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bg : checkTree 64202014863723094126901777428873111802307548623680 1695050121557422363555121 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1be
  · exact tq1bf

private theorem tq1bh : checkTree 64202014863723094126901777428873111802307548623680 1058744610591769121521 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bb
  · exact tq1bg

private theorem tq1bi : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1b4
  · exact tq1bh

private theorem tq1bj : checkTree 64202014863723094126901777428873111802307548623680 1235120390236857915481 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bk : checkTree 64202014863723094126901777428873111802307548623680 297664014047082757630921 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bl : checkTree 64202014863723094126901777428873111802307548623680 1235120390236857915481 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bj
  · exact tq1bk

private theorem tq1bm : checkTree 64202014863723094126901777428873111802307548623680 1362337790431254280775543 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bn : checkTree 64202014863723094126901777428873111802307548623680 328323407493932281666905863 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bo : checkTree 64202014863723094126901777428873111802307548623680 1362337790431254280775543 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bm
  · exact tq1bn

private theorem tq1bp : checkTree 64202014863723094126901777428873111802307548623680 1235120390236857915481 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bl
  · exact tq1bo

private theorem tq1bq : checkTree 64202014863723094126901777428873111802307548623680 1977427744769209522685081 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1br : checkTree 64202014863723094126901777428873111802307548623680 476560086489379494967104521 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bs : checkTree 64202014863723094126901777428873111802307548623680 1977427744769209522685081 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bq
  · exact tq1br

private theorem tq1bt : checkTree 64202014863723094126901777428873111802307548623680 2181102802480438103521644343 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bu : checkTree 64202014863723094126901777428873111802307548623680 1977427744769209522685081 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bs
  · exact tq1bt

private theorem tq1bv : checkTree 64202014863723094126901777428873111802307548623680 1235120390236857915481 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bp
  · exact tq1bu

private theorem tq1bw : checkTree 64202014863723094126901777428873111802307548623680 2669095163301849955354441 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1bx : checkTree 64202014863723094126901777428873111802307548623680 643251934355745839240420281 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1by : checkTree 64202014863723094126901777428873111802307548623680 2669095163301849955354441 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bw
  · exact tq1bx

private theorem tq1bz : checkTree 64202014863723094126901777428873111802307548623680 2944011965121940500755948423 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1c0 : checkTree 64202014863723094126901777428873111802307548623680 2669095163301849955354441 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1by
  · exact tq1bz

private theorem tq1c1 : checkTree 64202014863723094126901777428873111802307548623680 4273221356446261778522460041 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1c2 : checkTree 64202014863723094126901777428873111802307548623680 2669095163301849955354441 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c0
  · exact tq1c1

private theorem tq1c3 : checkTree 64202014863723094126901777428873111802307548623680 1235120390236857915481 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bv
  · exact tq1c2

private theorem tq1c4 : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1bi
  · exact tq1c3

private theorem tq1c5 : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1c6 : checkTree 64202014863723094126901777428873111802307548623680 359062382672423112239441 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1c7 : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c5
  · exact tq1c6

private theorem tq1c8 : checkTree 64202014863723094126901777428873111802307548623680 1643343602023579638174703 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1c9 : checkTree 64202014863723094126901777428873111802307548623680 396045808087682692800103423 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ca : checkTree 64202014863723094126901777428873111802307548623680 1643343602023579638174703 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c8
  · exact tq1c9

private theorem tq1cb : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c7
  · exact tq1ca

private theorem tq1cc : checkTree 64202014863723094126901777428873111802307548623680 2385306533852902085872801 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1cd : checkTree 64202014863723094126901777428873111802307548623680 574858874658549402695345041 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ce : checkTree 64202014863723094126901777428873111802307548623680 2385306533852902085872801 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1cc
  · exact tq1cd

private theorem tq1cf : checkTree 64202014863723094126901777428873111802307548623680 2630993106839751000717699503 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1cg : checkTree 64202014863723094126901777428873111802307548623680 2385306533852902085872801 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ce
  · exact tq1cf

private theorem tq1ch : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1cb
  · exact tq1cg

private theorem tq1ci : checkTree 64202014863723094126901777428873111802307548623680 3219642360809569898545361 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1cj : checkTree 64202014863723094126901777428873111802307548623680 775933808955106345549432001 [(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1ck : checkTree 64202014863723094126901777428873111802307548623680 3219642360809569898545361 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ci
  · exact tq1cj

private theorem tq1cl : checkTree 64202014863723094126901777428873111802307548623680 3551265523972955598095533183 [(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1cm : checkTree 64202014863723094126901777428873111802307548623680 3219642360809569898545361 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ck
  · exact tq1cl

private theorem tq1cn : checkTree 64202014863723094126901777428873111802307548623680 5154647419656121407571122961 [(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1co : checkTree 64202014863723094126901777428873111802307548623680 3219642360809569898545361 [(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1cm
  · exact tq1cn

private theorem tq1cp : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ch
  · exact tq1co

private theorem tq1cq : checkTree 64202014863723094126901777428873111802307548623680 3756001106710284920977721 [(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  decide +kernel

private theorem tq1cr : checkTree 64202014863723094126901777428873111802307548623680 1489885405279763951201 [(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1cp
  · exact tq1cq

private theorem tq1cs : checkTree 64202014863723094126901777428873111802307548623680 489932721236357761 [(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1c4
  · exact tq1cr

private theorem tq1ct : checkTree 64202014863723094126901777428873111802307548623680 23735900452321 [(20641,1),(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq1ap
  · exact tq1cs

private theorem tree240 : checkTree 64202014863723094126901777428873111802307548623680 1 [(23735900452321,1),(20641,1),(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)] = true := by
  apply treeStep
  intro i hi
  interval_cases i
  · exact tq17k
  · exact tq1ct

private theorem primeCert23735900452321 : Nat.Prime 23735900452321 := by
  apply lucas_primality (a := 17)
  · rw [show 23735900452321-1 = bitsValue [false, false, false, false, false, true, true, true, true, false, true, false, true, true, false, false, false, true, false, true, false, true, true, true, true, false, false, false, true, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, true] by decide, ← bitsPowerCorrect]
    decide +kernel
  · intro q hq hd
    have he : 23735900452321-1 = 2^5*3^3*5*7^2*23*47^2*2207 := by decide
    rw [he] at hd
    repeat rw [hq.dvd_mul] at hd
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 23 ∨ q = 47 ∨ q = 2207 := by
      rcases hd with ((((((h | h) | h) | h) | h) | h) | h)
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp h
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow h)
        tauto
      · have hh := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2207)).mp h
        tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (23735900452321-1)/2 = bitsValue [false, false, false, false, true, true, true, true, false, true, false, true, true, false, false, false, true, false, true, false, true, true, true, true, false, false, false, true, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/3 = bitsValue [false, false, false, false, false, true, false, true, false, false, true, true, true, true, false, true, false, false, false, true, true, true, true, true, true, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false, true, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/5 = bitsValue [false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/7 = bitsValue [false, false, false, false, false, true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/23 = bitsValue [false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, true, true, false, true, true, true, true, false, false, false, true, false, false, false, false, false, true, true, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/47 = bitsValue [false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, true, true, true, true, false, true, false, true, false, true, false, false, true, true, false, true, false, true, true, true] by decide, ← bitsPowerCorrect]
      decide +kernel
    · rw [show (23735900452321-1)/2207 = bitsValue [false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true] by decide, ← bitsPowerCorrect]
      decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cert240 : ¬ ∃ p q d : ℤ,
      0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib 240 : ℤ) ∧
      (p+q)^2=d^2+8*(Nat.fib 240 : ℤ) ∧ (p+q+d)%2=0 := by
  rw [show Nat.fib 240 = 64202014863723094126901777428873111802307548623680 by decide]
  apply certificate [(23735900452321,1),(20641,1),(3041,1),(2521,1),(2161,1),(1601,1),(1103,1),(241,1),(61,1),(47,1),(41,1),(31,1),(23,1),(11,1),(7,1),(5,1),(3,2),(2,6)]
  · decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact primeCert23735900452321 | norm_num
  · exact tree240

end TreeCert

namespace RigidPrime

private theorem areaParam {N : ℕ} (h : IsPythagorean N) :
    ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧
      N = k ^ 2 * u * v * (u-v) * (u+v) := by
  obtain ⟨hN,a,b,c,ha,hb,hc,ht,hab⟩ := h
  have htZ : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show a*a+b*b=c*c by simpa [pow_two] using ht)
  obtain ⟨k,m,n,hlegs,_⟩ := PythagoreanTriple.classification.mp htZ
  have hprod : (N : ℤ) = k^2*m*n*(m^2-n^2) := by
    have hz : (a : ℤ)*(b : ℤ) = 2*(N : ℤ) := by exact_mod_cast hab
    rcases hlegs with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx,hy] at hz <;> nlinarith
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hprodA := congrArg (fun x : ℤ => |x|) hprod
  simp only [abs_mul, abs_pow, Nat.abs_cast] at hprodA
  rw [← sq_abs m, ← sq_abs n] at hprodA
  have hk : 0 < |k| := by
    by_contra! hh
    have hz : |k| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hm : 0 < |m| := by
    by_contra! hh
    have hz : |m| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hn : 0 < |n| := by
    by_contra! hh
    have hz : |n| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hne : |m| ≠ |n| := by
    intro he
    rw [he] at hprodA
    simp at hprodA
    omega
  have aux (u v : ℤ) (huv : v < u) (hv : 0 < v)
      (hp : (N : ℤ) = |k|^2*u*v*|u^2-v^2|) :
      ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧
        N = k ^ 2 * u * v * (u-v) * (u+v) := by
    have hu : 0 < u := lt_trans hv huv
    have hdiff : 0 ≤ u^2-v^2 := by
      nlinarith [mul_nonneg (show 0 ≤ u-v by omega) (show 0 ≤ u+v by omega)]
    rw [abs_of_nonneg hdiff, show u^2-v^2=(u-v)*(u+v) by ring] at hp
    have hk' : (|k|.toNat : ℤ) = |k| := Int.toNat_of_nonneg (abs_nonneg _)
    have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (le_of_lt hu)
    have hv' : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    have huv' : v.toNat < u.toNat := by omega
    refine ⟨|k|.toNat,u.toNat,v.toNat,by omega,by omega,huv',?_⟩
    exact_mod_cast (show (N : ℤ) = (|k|.toNat : ℤ)^2 * (u.toNat : ℤ) * (v.toNat : ℤ) *
        ((u.toNat-v.toNat : ℕ) : ℤ) * ((u.toNat+v.toNat : ℕ) : ℤ) by
      push_cast [Nat.le_of_lt huv']
      rw [hk',hu',hv']
      nlinarith only [hp])
  rcases lt_or_gt_of_ne hne with hh | hh
  · apply aux |n| |m| hh hm
    rw [abs_sub_comm (|n|^2) (|m|^2)]
    nlinarith only [hprodA]
  · exact aux |m| |n| hh hn hprodA

private theorem areaParamCubic {N k u v : ℕ} (hk : 0 < k) (hv : 0 < v) (huv : v < u)
    (he : N = k^2*u*v*(u-v)*(u+v)) : (u+v)^3 ≤ 4*N+(u+v) := by
  have heZ : (N : ℤ) = (k : ℤ)^2*(u : ℤ)*(v : ℤ)*((u : ℤ)-v)*((u : ℤ)+v) := by
    have hh := congrArg (fun x : ℕ => (x : ℤ)) he
    push_cast [Nat.le_of_lt huv] at hh
    exact hh
  let U : ℤ := u
  let V : ℤ := v
  let K : ℤ := k
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hV : 1 ≤ V := by dsimp [V]; omega
  have hT : 1 ≤ U-V := by dsimp [U,V]; omega
  have hU : 1 ≤ U := by omega
  change (N : ℤ) = K^2*U*V*(U-V)*(U+V) at heZ
  have hUV : U ≤ U*V := by nlinarith [mul_nonneg (show 0 ≤ U by omega) (show 0 ≤ V-1 by omega)]
  have hprod : 0 ≤ (U-V-1)*(4*U*V-(U-V)-1) :=
    mul_nonneg (by omega) (by nlinarith only [hUV,hU,hV])
  have hb : (U+V)^2-1 ≤ 4*U*V*(U-V) := by nlinarith only [hprod]
  have hmul := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ U+V by omega)
  have hK2 : 0 ≤ K^2-1 := by nlinarith [sq_nonneg (K-1)]
  have hnon : 0 ≤ U*V*(U-V)*(U+V) := by positivity
  have hscale := mul_nonneg hK2 hnon
  have hc : (U+V)^3 ≤ 4*(N : ℤ)+(U+V) := by nlinarith only [heZ,hmul,hscale]
  dsimp [U,V] at hc
  exact_mod_cast hc

private theorem fibTripleEven (m : ℕ) (hm : Even m) (hmpos : 0 < m) :
    Nat.fib (3*m) = Nat.fib m * (2*Nat.fib (m+1)-Nat.fib m-1) *
      (2*Nat.fib (m+1)-Nat.fib m+1) := by
  let M : ℤ := m
  let A : ℤ := Int.fib M
  let B : ℤ := Int.fib (M+1)
  let C : ℤ := Int.fib (M-1)
  have hrec : C+B*0+A=B := by
    dsimp [A,B,C]
    have hh := Int.fib_add_two (M-1)
    rw [show M-1+2=M+1 by ring, show M-1+1=M by ring] at hh
    linarith
  have hcas : B*C-A^2=1 := by
    have hh := Int.fib_succ_mul_fib_pred_sub_fib_sq M
    have hm' : M.natAbs=m := by simp [M]
    rw [hm'] at hh
    obtain ⟨j,hj⟩ := hm
    rw [hj, ← two_mul, pow_mul] at hh
    norm_num at hh
    exact hh
  have hdouble : Int.fib (2*M)=A*(2*B-A) := by
    exact Int.fib_two_mul M
  have hprev : Int.fib (2*M-1)=C^2+A^2 := by
    have hh := Int.fib_two_mul_add_one (M-1)
    rw [show 2*(M-1)+1=2*M-1 by ring, show M-1+1=M by ring] at hh
    dsimp [C,A]
    rw [hh]
    ring
  have htrip : Int.fib (3*M)=A*(2*B-A-1)*(2*B-A+1) := by
    rw [show 3*M=2*M+M by ring,Int.fib_add,hprev,hdouble]
    change (C^2+A^2)*A+(A*(2*B-A))*B = _
    calc
      _ = A*((2*B-A-1)*(2*B-A+1)) + A*(1-(B*C-A^2)) + A*(C+B*0+A-B)*(C+2*B-A) := by
        ring_nf
      _ = _ := by rw [hcas,hrec]; ring
  have hAB : A ≤ B := by
    dsimp [A,B,M]
    rw [← Nat.cast_one, ← Nat.cast_add]
    change (Nat.fib m : ℤ) ≤ (Nat.fib (m+1) : ℤ)
    exact_mod_cast (Nat.fib_le_fib_succ (n:=m))
  have hA : 1 ≤ A := by
    dsimp [A,M]
    exact_mod_cast (Nat.fib_pos.mpr hmpos)
  have hA' : A = (Nat.fib m : ℤ) := by simp [A,M]
  have hB' : B = (Nat.fib (m+1) : ℤ) := by
    dsimp [B,M]
    rw [← Nat.cast_one, ← Nat.cast_add]
    rfl
  have hL : Nat.fib m ≤ 2*Nat.fib (m+1) := by omega
  have hL1 : 1 ≤ 2*Nat.fib (m+1)-Nat.fib m := by omega
  rw [hA',hB'] at htrip
  have htrip' : Int.fib (3*M) = ((Nat.fib m * (2*Nat.fib (m+1)-Nat.fib m-1) *
      (2*Nat.fib (m+1)-Nat.fib m+1) : ℕ) : ℤ) := by
    push_cast [hL,hL1]
    exact htrip
  rw [show 3*M = ((3*m : ℕ) : ℤ) by push_cast [M]; rfl, Int.fib_natCast] at htrip'
  exact_mod_cast htrip'

private theorem cubicMonoZ (p s c : ℤ) (hp : 2 ≤ p) (hps : p ≤ s)
    (hc : c ≤ 4) : p^3-c*p ≤ s^3-c*s := by
  have hpp : 4 ≤ p^2 := by nlinarith [sq_nonneg (p-2)]
  have hsp : 0 ≤ s*p := mul_nonneg (by omega) (by omega)
  have hh := mul_nonneg (sub_nonneg.mpr hps)
    (show 0 ≤ s^2+s*p+p^2-c by nlinarith [sq_nonneg s])
  nlinarith only [hh]

private theorem areaParamRefined {N k u v : ℕ} (hk : 0 < k) (hv : 0 < v) (huv : v < u)
    (he : N = k^2*u*v*(u-v)*(u+v)) :
    (u : ℤ)^3-(u : ℤ) ≤ N ∧
    (2 ≤ u-v → ((u : ℤ)+v)^3-4*((u : ℤ)+v) ≤ 2*(N : ℤ)) := by
  let U : ℤ := u
  let V : ℤ := v
  let K : ℤ := k
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hV : 1 ≤ V := by dsimp [V]; omega
  have hR : 1 ≤ U-V := by dsimp [U,V]; omega
  have hU : 2 ≤ U := by omega
  have heZ : (N : ℤ) = K^2*U*V*(U-V)*(U+V) := by
    have hh := congrArg (fun x : ℕ => (x : ℤ)) he
    push_cast [Nat.le_of_lt huv] at hh
    exact hh
  have hscale : U*V*(U-V)*(U+V) ≤ (N : ℤ) := by
    have h := mul_nonneg (show 0 ≤ K^2-1 by nlinarith [sq_nonneg (K-1)])
      (show 0 ≤ U*V*(U-V)*(U+V) by positivity)
    nlinarith only [heZ,h]
  constructor
  · change U^3-U ≤ (N : ℤ)
    have h₁ := mul_nonneg (show 0 ≤ V-1 by omega) (show 0 ≤ U-V-1 by omega)
    have h₂ := mul_nonneg (show 0 ≤ V*(U-V)-(U-1) by nlinarith only [h₁])
      (show 0 ≤ U*(U+V) by positivity)
    have h₃ := mul_nonneg (show 0 ≤ U*(U-1) by exact mul_nonneg (by omega) (by omega)) (show 0 ≤ V-1 by omega)
    nlinarith only [h₂,h₃,hscale]
  · intro hr
    change (U+V)^3-4*(U+V) ≤ 2*(N : ℤ)
    have hrZ : 2 ≤ U-V := by dsimp [U,V]; omega
    have h₁ := mul_nonneg (show 0 ≤ V-1 by omega) (show 0 ≤ U by omega)
    have h₂ := mul_nonneg (show 0 ≤ U-V-2 by omega)
      (show 0 ≤ (U+V)^2-(U-V)^2-2*(U-V)-4 by nlinarith only [h₁,hV,hrZ])
    have h₃ := mul_nonneg (show 0 ≤ (U-V)*((U+V)^2-(U-V)^2)-2*((U+V)^2-4) by nlinarith only [h₂])
      (show 0 ≤ U+V by omega)
    nlinarith only [h₃,hscale]

private theorem largePrimeRigid {N p : ℕ} (hp : p.Prime) (hd : p ∣ N)
    (hs : ¬ p^2 ∣ N) (hlarge : 2*N+4*p < p^3) (h : IsPythagorean N) :
    ∃ k : ℕ, 0 < k ∧ 4*(N : ℤ) = (k : ℤ)^2*p*((p : ℤ)^2-1) := by
  obtain ⟨k,u,v,hk,hv,huv,he⟩ := areaParam h
  have hpk : ¬ p ∣ k := by
    intro hpk
    obtain ⟨a,ha⟩ := hpk
    apply hs
    refine ⟨a^2*u*v*(u-v)*(u+v),?_⟩
    rw [he,ha]
    ring
  have hpk2 : ¬ p ∣ k^2 := fun hh => hpk (hp.dvd_of_dvd_pow hh)
  have hd' : p ∣ u ∨ p ∣ v ∨ p ∣ u-v ∨ p ∣ u+v := by
    rw [he] at hd
    repeat rw [hp.dvd_mul] at hd
    tauto
  have hbigZ : 2*(N : ℤ)+4*(p : ℤ) < (p : ℤ)^3 := by exact_mod_cast hlarge
  have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨hu,hr⟩ := areaParamRefined hk hv huv he
  have hpu : ¬ p ≤ u := by
    intro hpu
    have hpuZ : (p : ℤ) ≤ u := by exact_mod_cast hpu
    have hm := cubicMonoZ (p : ℤ) (u : ℤ) 1 hpZ hpuZ (by norm_num)
    omega
  have hps : p ∣ u+v := by
    rcases hd' with h₁ | h₂ | h₃ | h₄
    · exact (hpu (Nat.le_of_dvd (by omega) h₁)).elim
    · exact (hpu (le_trans (Nat.le_of_dvd hv h₂) (by omega))).elim
    · exact (hpu (le_trans (Nat.le_of_dvd (by omega) h₃) (by omega))).elim
    · exact h₄
  obtain ⟨a,ha⟩ := hps
  have ha1 : 0 < a := by
    by_contra! hh
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have hS : u+v = p := by
    by_contra hn
    have ha2 : 2 ≤ a := by
      by_contra! hh
      have : a = 1 := by omega
      simp [this] at ha
      exact hn ha
    have hle : 2*p ≤ u+v := by rw [ha]; nlinarith
    have hleZ : 2*(p : ℤ) ≤ (u : ℤ)+v := by exact_mod_cast hle
    have hm := cubicMonoZ (2*(p : ℤ)) ((u : ℤ)+v) 1 (by omega) hleZ (by norm_num)
    have hc := areaParamCubic hk hv huv he
    have hcZ : ((u : ℤ)+v)^3 ≤ 4*(N : ℤ)+((u : ℤ)+v) := by exact_mod_cast hc
    nlinarith only [hm,hcZ,hbigZ,hpZ]
  have hdiff : u-v = 1 := by
    by_contra hn
    have hd2 : 2 ≤ u-v := by omega
    have hh := hr hd2
    have hSZ : (u : ℤ)+v = p := by exact_mod_cast hS
    rw [hSZ] at hh
    omega
  refine ⟨k,hk,?_⟩
  have heZ : (N : ℤ) = (k : ℤ)^2*(u : ℤ)*(v : ℤ)*((u : ℤ)-v)*((u : ℤ)+v) := by
    have hh := congrArg (fun x : ℕ => (x : ℤ)) he
    push_cast [Nat.le_of_lt huv] at hh
    exact hh
  have hSZ : (u : ℤ)+v = p := by exact_mod_cast hS
  have hdZ : (u : ℤ)-v = 1 := by omega
  rw [hSZ,hdZ] at heZ
  calc
    4*(N : ℤ) = (k : ℤ)^2*p*(4*(u : ℤ)*v) := by rw [heZ]; ring
    _ = _ := by congr 1; nlinarith only [congrArg (fun x : ℤ => x^2) hSZ, congrArg (fun x : ℤ => x^2) hdZ]

private theorem rigidFactorObstruction (A p : ℕ) (hA : 0 < A) (hp : p.Prime)
    (hlo : 2*A+3 ≤ p) (hhi : p ≤ 3*A) : ¬ IsPythagorean (A*p*(p+2)) := by
  let N := A*p*(p+2)
  have hpA : ¬ p ∣ A := by intro hd; have := Nat.le_of_dvd hA hd; omega
  have hp2 : ¬ p ∣ p+2 := by
    intro hd
    have hh := Nat.dvd_sub hd (dvd_refl p)
    have he : p+2-p=2 := by omega
    rw [he] at hh
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have hs : ¬ p^2 ∣ N := by
    intro hd
    have hd' : p*p ∣ p*(A*(p+2)) := by simpa [N,pow_two,mul_comm,mul_left_comm,mul_assoc] using hd
    have hh : p ∣ A*(p+2) := by
      obtain ⟨b,hb⟩ := hd'
      refine ⟨b,?_⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa [mul_assoc] using hb
    exact (hp.dvd_mul.mp hh).elim hpA hp2
  have hAZ : (0 : ℤ) < A := by exact_mod_cast hA
  have hloZ : 2*(A : ℤ)+3 ≤ p := by exact_mod_cast hlo
  have hhiZ : (p : ℤ) ≤ 3*(A : ℤ) := by exact_mod_cast hhi
  have hpZ : (5 : ℤ) ≤ p := by omega
  have hlarge : 2*N+4*p < p^3 := by
    have hh : 0 < (p : ℤ)^2-2*(A : ℤ)*((p : ℤ)+2)-4 := by
      have ht := mul_nonneg (show 0 ≤ (p : ℤ)-2*(A : ℤ)-3 by omega) (show 0 ≤ (p : ℤ) by omega)
      nlinarith only [ht,hloZ,hAZ]
    have ht := mul_pos hh (show 0 < (p : ℤ) by omega)
    have hz : (2*(N : ℤ)+4*(p : ℤ)) < (p : ℤ)^3 := by push_cast [N]; nlinarith only [ht]
    exact_mod_cast hz
  intro h
  have hd : p ∣ N := ⟨A*(p+2), by dsimp [N]; ring⟩
  obtain ⟨k,hk,he⟩ := largePrimeRigid hp hd hs hlarge h
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hp' : (p : ℤ) ≠ 0 := by omega
  have he' : 4*(A : ℤ)*((p : ℤ)+2) = (k : ℤ)^2*((p : ℤ)^2-1) := by
    apply mul_right_cancel₀ hp'
    push_cast [N] at he
    nlinarith only [he]
  have hlo' : (p : ℤ)^2-1 < 4*(A : ℤ)*((p : ℤ)+2) := by
    have ht := mul_nonneg (show 0 ≤ 3*(A : ℤ)-p by omega) (show 0 ≤ (p : ℤ) by omega)
    have ht2 : 0 ≤ (A : ℤ)*p := mul_nonneg (by omega) (by omega)
    nlinarith only [ht,ht2,hAZ]
  have hhi' : (A : ℤ)*((p : ℤ)+2) < (p : ℤ)^2-1 := by
    have ht := mul_nonneg (show 0 ≤ (p : ℤ)-2*(A : ℤ)-3 by omega) (show 0 ≤ (p : ℤ) by omega)
    have ht2 := mul_nonneg (show 0 ≤ (A : ℤ) by omega) (show 0 ≤ (p : ℤ)-2 by omega)
    nlinarith only [ht,ht2,hpZ]
  by_cases hk1 : k = 1
  · subst k
    norm_num at he'
    omega
  · have hk2 : (2 : ℤ) ≤ k := by omega
    have ht := mul_nonneg (show 0 ≤ (k : ℤ)^2-4 by nlinarith [sq_nonneg ((k : ℤ)-2)])
      (show 0 ≤ (p : ℤ)^2-1 by nlinarith [sq_nonneg ((p : ℤ)-1)])
    nlinarith only [ht,he',hhi']

private theorem fibLucasPrimeObstruction (k : ℕ) (hk : 2 ≤ k)
    (hp : (2*Nat.fib (4*k+1)-Nat.fib (4*k)-1).Prime) :
    ¬ IsPythagorean (Nat.fib (12*k)) := by
  let m := 4*k
  let A := Nat.fib m
  let B := Nat.fib (m+1)
  let L := 2*B-A
  have hm : 0 < m := by dsimp [m]; omega
  have hm8 : 8 ≤ m := by dsimp [m]; omega
  have hA21 : 21 ≤ A := by
    have hh := Nat.fib_mono hm8
    change Nat.fib 8 ≤ A at hh
    have : Nat.fib 8 = 21 := by decide
    omega
  have hAB : A ≤ B := Nat.fib_le_fib_succ
  have hB2 : B ≤ 2*A := by
    have he := Nat.fib_add_one (n:=m) (by omega)
    have hh := Nat.fib_mono (show m-1 ≤ m by omega)
    change B = Nat.fib (m-1)+A at he
    change Nat.fib (m-1) ≤ A at hh
    omega
  have hL : A ≤ L := by dsimp [L]; omega
  have hL3 : L ≤ 3*A := by dsimp [L]; omega
  have hcas : (L : ℤ)^2 = 5*(A : ℤ)^2+4 := by
    have hrec := Int.fib_add_two ((m : ℤ)-1)
    rw [show (m : ℤ)-1+2=(m : ℤ)+1 by ring, show (m : ℤ)-1+1=(m : ℤ) by ring] at hrec
    have hA' : Int.fib (m : ℤ) = (A : ℤ) := by simp [A]
    have hB' : Int.fib ((m : ℤ)+1) = (B : ℤ) := by
      rw [← Nat.cast_one,← Nat.cast_add,Int.fib_natCast]
    have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (m : ℤ)
    have hsign : (-1 : ℤ)^((m : ℤ).natAbs) = 1 := by
      rw [Int.natAbs_natCast,show m=2*(2*k) by dsimp [m]; omega,pow_mul]
      norm_num
    rw [hsign,hA',hB'] at hc
    rw [hA',hB'] at hrec
    have hL' : (L : ℤ)=2*(B : ℤ)-(A : ℤ) := by push_cast [L,show A ≤ 2*B by omega]; ring
    rw [hL']
    have he : Int.fib ((m : ℤ)-1) = (B : ℤ)-(A : ℤ) := by omega
    rw [he] at hc
    nlinarith only [hc]
  have hLlower : 2*A+4 ≤ L := by
    by_contra! hbad
    have hAZ : (21 : ℤ) ≤ A := by exact_mod_cast hA21
    have hLZ : (0 : ℤ) ≤ L := by positivity
    have hbadZ : (L : ℤ) < 2*(A : ℤ)+4 := by exact_mod_cast hbad
    have ht := mul_pos (show 0 < 2*(A : ℤ)+4-(L : ℤ) by omega)
      (show 0 < 2*(A : ℤ)+4+(L : ℤ) by omega)
    have ht2 := mul_nonneg (show 0 ≤ (A : ℤ)-21 by omega) (show 0 ≤ (A : ℤ)+5 by omega)
    nlinarith only [ht,ht2,hcas,hAZ]
  have hp' : (L-1).Prime := hp
  have hN : Nat.fib (12*k) = A*(L-1)*(L-1+2) := by
    have hh := fibTripleEven m (show Even m from ⟨2*k, by dsimp [m]; omega⟩) hm
    change Nat.fib (3*m) = A*(L-1)*(L+1) at hh
    rw [show 3*m=12*k by dsimp [m]; omega] at hh
    rw [hh,show L-1+2=L+1 by omega]
  rw [hN]
  exact rigidFactorObstruction A (L-1) (by omega) hp' (by omega) (by omega)

end RigidPrime

namespace FibDescent

private theorem areaParam {N : ℕ} (h : IsPythagorean N) :
    ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧
      N = k ^ 2 * u * v * (u-v) * (u+v) := by
  obtain ⟨hN,a,b,c,ha,hb,hc,ht,hab⟩ := h
  have htZ : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show a*a+b*b=c*c by simpa [pow_two] using ht)
  obtain ⟨k,m,n,hlegs,_⟩ := PythagoreanTriple.classification.mp htZ
  have hprod : (N : ℤ) = k^2*m*n*(m^2-n^2) := by
    have hz : (a : ℤ)*(b : ℤ) = 2*(N : ℤ) := by exact_mod_cast hab
    rcases hlegs with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx,hy] at hz <;> nlinarith
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hprodA := congrArg (fun x : ℤ => |x|) hprod
  simp only [abs_mul, abs_pow, Nat.abs_cast] at hprodA
  rw [← sq_abs m, ← sq_abs n] at hprodA
  have hk : 0 < |k| := by
    by_contra! hh
    have hz : |k| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hm : 0 < |m| := by
    by_contra! hh
    have hz : |m| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hn : 0 < |n| := by
    by_contra! hh
    have hz : |n| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hne : |m| ≠ |n| := by
    intro he
    rw [he] at hprodA
    simp at hprodA
    omega
  have aux (u v : ℤ) (huv : v < u) (hv : 0 < v)
      (hp : (N : ℤ) = |k|^2*u*v*|u^2-v^2|) :
      ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧
        N = k ^ 2 * u * v * (u-v) * (u+v) := by
    have hu : 0 < u := lt_trans hv huv
    have hdiff : 0 ≤ u^2-v^2 := by
      nlinarith [mul_nonneg (show 0 ≤ u-v by omega) (show 0 ≤ u+v by omega)]
    rw [abs_of_nonneg hdiff, show u^2-v^2=(u-v)*(u+v) by ring] at hp
    have hk' : (|k|.toNat : ℤ) = |k| := Int.toNat_of_nonneg (abs_nonneg _)
    have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (le_of_lt hu)
    have hv' : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    have huv' : v.toNat < u.toNat := by omega
    refine ⟨|k|.toNat,u.toNat,v.toNat,by omega,by omega,huv',?_⟩
    exact_mod_cast (show (N : ℤ) = (|k|.toNat : ℤ)^2 * (u.toNat : ℤ) * (v.toNat : ℤ) *
        ((u.toNat-v.toNat : ℕ) : ℤ) * ((u.toNat+v.toNat : ℕ) : ℤ) by
      push_cast [Nat.le_of_lt huv']
      rw [hk',hu',hv']
      nlinarith only [hp])
  rcases lt_or_gt_of_ne hne with hh | hh
  · apply aux |n| |m| hh hm
    rw [abs_sub_comm (|n|^2) (|m|^2)]
    nlinarith only [hprodA]
  · exact aux |m| |n| hh hn hprodA

private theorem signedDivisor {M p : ℕ} (hM : 0 < M)
    (h : ∀ q : ℕ, q.Prime → q ∣ M → (q : ZMod p)=1 ∨ (q : ZMod p)=-1)
    (b : ℕ) (hb : b ∣ M) : (b : ZMod p)=1 ∨ (b : ZMod p)=-1 := by
  induction b using Nat.recOnMul with
  | zero => simp at hb; omega
  | one => exact Or.inl (by simp)
  | prime q hq => exact h q hq hb
  | mul a b ha hb' =>
    have h1 := ha (dvd_trans (dvd_mul_right a b) hb)
    have h2 := hb' (dvd_trans (dvd_mul_left b a) hb)
    rw [Nat.cast_mul]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1,h2]

private theorem signedRepresentative {a b d p : ℕ} (he : d=a*b)
    (hb : (b : ZMod p)=1 ∨ (b : ZMod p)=-1) :
    ∃ z : ℤ, |z|=(a : ℤ) ∧ (z : ZMod p)=(d : ZMod p) := by
  rcases hb with hb | hb
  · exact ⟨a,by simp,by simp [he,hb]⟩
  · exact ⟨-(a : ℤ),by simp,by simp [he,hb]⟩

private theorem exactSmallCast {p N : ℕ} (hp : 3*N < p) (z : ℤ)
    (hz : |z| ≤ 3*(N : ℤ)) (h : (z : ZMod p)=0) : z=0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h)
  have hz' : ((z.natAbs : ℕ) : ℤ) ≤ 3*(N : ℤ) := by simpa only [← Int.abs_eq_natAbs] using hz
  simp only [Int.natAbs_natCast]
  omega

private theorem descent {N M p : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hcop : N.Coprime M) (hp : 3*N < p)
    (hnew : ∀ q : ℕ, q.Prime → q ∣ M → (q : ZMod p)=1 ∨ (q : ZMod p)=-1)
    (h : IsPythagorean (N*M)) : IsPythagorean N := by
  obtain ⟨k,u,v,hk,hv,huv,he⟩ := areaParam h
  have hr : 0<u-v := Nat.sub_pos_of_lt huv
  have hu : 0<u := by omega
  have hs : 0<u+v := by omega
  have hkD : k ∣ N*M := ⟨k*u*v*(u-v)*(u+v),by rw [he]; ring⟩
  have huD : u ∣ N*M := ⟨k^2*v*(u-v)*(u+v),by rw [he]; ring⟩
  have hvD : v ∣ N*M := ⟨k^2*u*(u-v)*(u+v),by rw [he]; ring⟩
  have hrD : u-v ∣ N*M := ⟨k^2*u*v*(u+v),by rw [he]; ring⟩
  have hsD : u+v ∣ N*M := ⟨k^2*u*v*(u-v),by rw [he]; ring⟩
  obtain ⟨l,L,hl,hL,hek⟩ := exists_dvd_and_dvd_of_dvd_mul hkD
  obtain ⟨a,A,ha,hA,heu⟩ := exists_dvd_and_dvd_of_dvd_mul huD
  obtain ⟨b,B,hb,hB,hev⟩ := exists_dvd_and_dvd_of_dvd_mul hvD
  obtain ⟨c,C,hc,hC,her⟩ := exists_dvd_and_dvd_of_dvd_mul hrD
  obtain ⟨d,D,hd,hD,hes⟩ := exists_dvd_and_dvd_of_dvd_mul hsD
  have hlpos := Nat.pos_of_dvd_of_pos hl hN
  have hapos := Nat.pos_of_dvd_of_pos ha hN
  have hbpos := Nat.pos_of_dvd_of_pos hb hN
  have hcpos := Nat.pos_of_dvd_of_pos hc hN
  have hdpos := Nat.pos_of_dvd_of_pos hd hN
  let X := l^2*a*b*c*d
  let Y := L^2*A*B*C*D
  have hXY : N*M=X*Y := by
    rw [he,her,hes,hek,heu,hev]
    dsimp [X,Y]
    ring
  have hXC : X.Coprime M := by
    dsimp [X]
    exact (((((hcop.of_dvd_left hl).pow_left 2).mul_left (hcop.of_dvd_left ha)).mul_left
      (hcop.of_dvd_left hb)).mul_left (hcop.of_dvd_left hc)).mul_left (hcop.of_dvd_left hd)
  have hYC : Y.Coprime N := by
    dsimp [Y]
    exact (((((hcop.symm.of_dvd_left hL).pow_left 2).mul_left (hcop.symm.of_dvd_left hA)).mul_left
      (hcop.symm.of_dvd_left hB)).mul_left (hcop.symm.of_dvd_left hC)).mul_left (hcop.symm.of_dvd_left hD)
  have hXD : X∣N := hXC.dvd_of_dvd_mul_right ⟨Y,hXY⟩
  have hYD : Y∣M := hYC.dvd_of_dvd_mul_left ⟨X,by rw [hXY]; ring⟩
  have hXle := Nat.le_of_dvd hN hXD
  have hYle := Nat.le_of_dvd hM hYD
  have hXeq : X=N := by
    by_contra hne
    have hlt : X<N := lt_of_le_of_ne hXle hne
    have hbad : X*Y < N*M := calc
      X*Y ≤ X*M := Nat.mul_le_mul_left X hYle
      _ < N*M := Nat.mul_lt_mul_of_pos_right hlt hM
    omega
  obtain ⟨U,hUabs,hU⟩ := signedRepresentative heu (signedDivisor hM hnew A hA)
  obtain ⟨V,hVabs,hV⟩ := signedRepresentative hev (signedDivisor hM hnew B hB)
  obtain ⟨R,hRabs,hR⟩ := signedRepresentative her (signedDivisor hM hnew C hC)
  obtain ⟨S,hSabs,hS⟩ := signedRepresentative hes (signedDivisor hM hnew D hD)
  have hUa : |U| ≤ (N : ℤ) := by rw [hUabs]; exact_mod_cast Nat.le_of_dvd hN ha
  have hVa : |V| ≤ (N : ℤ) := by rw [hVabs]; exact_mod_cast Nat.le_of_dvd hN hb
  have hRa : |R| ≤ (N : ℤ) := by rw [hRabs]; exact_mod_cast Nat.le_of_dvd hN hc
  have hSa : |S| ≤ (N : ℤ) := by rw [hSabs]; exact_mod_cast Nat.le_of_dvd hN hd
  have hsum : S=U+V := by
    have hz : ((S-U-V : ℤ) : ZMod p)=0 := by
      push_cast
      rw [hS,hU,hV,Nat.cast_add]
      ring
    have hzero := exactSmallCast hp (S-U-V) (by
      have hh := abs_le.mp hUa
      have hi := abs_le.mp hVa
      have hj := abs_le.mp hSa
      exact abs_le.mpr ⟨by linarith,by linarith⟩) hz
    omega
  have hdiff : R=U-V := by
    have hz : ((R-U+V : ℤ) : ZMod p)=0 := by
      push_cast
      rw [hR,hU,hV,Nat.cast_sub huv.le]
      ring
    have hzero := exactSmallCast hp (R-U+V) (by
      have hh := abs_le.mp hUa
      have hi := abs_le.mp hVa
      have hj := abs_le.mp hRa
      exact abs_le.mpr ⟨by linarith,by linarith⟩) hz
    omega
  have hcd : (c : ℤ)*d = |(a : ℤ)^2-(b : ℤ)^2| := by
    calc
      (c : ℤ)*d = |R| * |S| := by rw [hRabs,hSabs]
      _ = |R*S| := (abs_mul R S).symm
      _ = |U^2-V^2| := by rw [hsum,hdiff]; congr 1; ring
      _ = |(a : ℤ)^2-(b : ℤ)^2| := by rw [← sq_abs U,← sq_abs V,hUabs,hVabs]
  have hcdSq : ((c : ℤ)*d)^2 = ((a : ℤ)^2-(b : ℤ)^2)^2 := by rw [hcd,sq_abs]
  have hNZ : (N : ℤ) = (l : ℤ)^2*a*b*c*d := by
    exact_mod_cast hXeq.symm
  refine ⟨hN,l*c*d,2*l*a*b,l*(a^2+b^2),by positivity,by positivity,by positivity,?_,?_⟩
  · apply Int.natCast_inj.mp
    push_cast
    calc
      ((l : ℤ)*c*d)^2+(2*(l : ℤ)*a*b)^2 =
          (l : ℤ)^2*(((c : ℤ)*d)^2+4*(a : ℤ)^2*(b : ℤ)^2) := by ring
      _ = ((l : ℤ)*((a : ℤ)^2+(b : ℤ)^2))^2 := by rw [hcdSq]; ring
  · apply Int.natCast_inj.mp
    push_cast
    rw [hNZ]
    ring

open Matrix

private def fibMat (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  !![1,1;1,0]

private theorem fibMatPow (R : Type*) [Semiring R] (n : ℕ) :
    fibMat R ^ (n+1) =
      !![(Nat.fib (n+2) : R),(Nat.fib (n+1) : R);
          (Nat.fib (n+1) : R),(Nat.fib n : R)] := by
  induction n with
  | zero => simp [fibMat]
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two (n:=n+1), Nat.fib_add_two (n:=n)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ac_rfl

private theorem primeRankBound (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    q ∣ Nat.fib (q^2-1) := by
  letI : Fact q.Prime := ⟨hq⟩
  let A := fibMat (ZMod q)
  let B : Matrix (Fin 2) (Fin 2) (ZMod q) := 2*A-1
  have hB : B^2 = (5 : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,A,fibMat,pow_two,Matrix.mul_apply,Fin.sum_univ_two, Matrix.ofNat_apply] <;> norm_num
  have hodd : q%2=1 := by
    rcases hq.eq_two_or_odd with h | h
    · contradiction
    · omega
  have h5 : (5 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 q).mp (by exact_mod_cast h)
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hd)
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hqpos := hq.pos
  have hq2pos : 0 < q^2 := by positivity
  have hf5 : (5 : ZMod q)^(q-1)=1 := by
    simpa using ZMod.pow_card_sub_one_eq_one h5
  have hf2 : (2 : ZMod q)^q=2 := ZMod.pow_card _
  have he : q^2=2*((q-1)*((q+1)/2))+1 := by
    have hh : 2*((q+1)/2)=q+1 := by omega
    calc
      q^2=(q-1)*(q+1)+1 := by
        have h : q-1+1=q := by omega
        nlinarith
      _=2*((q-1)*((q+1)/2))+1 := by calc
        (q-1)*(q+1)+1 = (q-1)*(2*((q+1)/2))+1 := by rw [hh]
        _ = _ := by ring
  let f : ZMod q →+* Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.scalar (Fin 2)
  have hF : (5 : Matrix (Fin 2) (Fin 2) (ZMod q)) ^ (q-1)=1 := by
    have hh := congrArg f hf5
    simpa only [map_pow,map_one,map_ofNat] using hh
  have hBpow : B^(q^2)=B := by
    calc
      B^(q^2) = (B^2)^((q-1)*((q+1)/2))*B := by rw [he,pow_succ,pow_mul]
      _=B := by rw [hB,pow_mul,hF,one_pow,one_mul]
  have hBplus : B+1=2*A := by simp [B]
  have hpow : (2*A)^(q^2) = 2*A := by
    rw [← hBplus,add_pow_char_pow_of_commute q 2 (Commute.one_right B),hBpow,one_pow]
  have hf2' : (2 : ZMod q)^(q^2)=2 := by rw [pow_two,pow_mul,hf2,hf2]
  have hf2M : (2 : Matrix (Fin 2) (Fin 2) (ZMod q))^(q^2)=2 := by
    have hh := congrArg f hf2'
    simpa only [map_pow,map_ofNat] using hh
  rw [(Commute.ofNat_left (2 : ℕ) A).mul_pow, hf2M] at hpow
  have hcancel : A^(q^2)=A := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M i j) hpow
    have hn (M : Matrix (Fin 2) (Fin 2) (ZMod q)) : ((2 : Matrix (Fin 2) (Fin 2) (ZMod q))*M) i j=2*M i j := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.ofNat_apply]
    rw [hn,hn] at hh
    exact mul_left_cancel₀ h2 hh
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => M 1 1) hcancel
  rw [show q^2=(q^2-1)+1 by omega] at hentry
  change (fibMat (ZMod q) ^ (q^2-1+1)) 1 1 = (fibMat (ZMod q)) 1 1 at hentry
  rw [fibMatPow] at hentry
  have hz : (Nat.fib (q^2-1) : ZMod q)=0 := by simpa [fibMat] using hentry
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private theorem fibCoeff (m q : ℕ) (hm : 0 < m) (hq : q ∣ Nat.fib m) (t : ℕ) :
    ∃ C : ℕ, Nat.fib (m*t)=Nat.fib m*C ∧
      (C : ZMod q)*(Nat.fib (m+1) : ZMod q)=(t : ZMod q)*(Nat.fib (m+1) : ZMod q)^t ∧
      (Nat.fib (m*t+1) : ZMod q)=(Nat.fib (m+1) : ZMod q)^t := by
  let B : ZMod q := Nat.fib (m+1)
  have hN0 : (Nat.fib m : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  have hprev : (Nat.fib (m-1) : ZMod q)=B := by
    have hh := Nat.fib_add_one (n:=m) (by omega)
    have hZ := congrArg (fun n : ℕ => (n : ZMod q)) hh
    push_cast at hZ
    rw [hN0,add_zero] at hZ
    exact hZ.symm
  induction t with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨C,hC,hCB,hB⟩ := ih
    let D := C*Nat.fib (m-1)+Nat.fib (m*t+1)
    have hF := Nat.fib_add (m*t) (m-1)
    rw [show m*t+(m-1)+1 = m*(t+1) by rw [Nat.mul_succ]; omega,
      show m-1+1=m by omega,hC] at hF
    have hG := Nat.fib_add (m*t) m
    rw [show m*t+m+1=m*(t+1)+1 by rw [Nat.mul_succ],hC] at hG
    have hC' : (Nat.fib (m*t+1) : ZMod q)=B^t := hB
    have hCB' : (C : ZMod q)*B=(t : ZMod q)*B^t := hCB
    refine ⟨D,?_,?_,?_⟩
    · rw [hF]
      dsimp [D]
      ring
    · change (D : ZMod q)*B=(↑(t+1) : ZMod q)*B^(t+1)
      push_cast [D]
      rw [hprev,hC',pow_succ]
      calc
        ((C : ZMod q)*B+B^t)*B = ((t : ZMod q)*B^t+B^t)*B := by rw [hCB']
        _ = _ := by ring
    · change (Nat.fib (m*(t+1)+1) : ZMod q)=B^(t+1)
      rw [hG]
      push_cast
      rw [hN0,hC',pow_succ]
      change 0*(C : ZMod q)*0+B^t*B=_
      ring

private theorem quotientCoprime {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (htc : (Nat.fib m).Coprime t) :
    ∃ M : ℕ, 0 < M ∧ Nat.fib (m*t)=Nat.fib m*M ∧ (Nat.fib m).Coprime M := by
  have hN := Nat.fib_pos.mpr hm
  obtain ⟨M,hM⟩ := Nat.fib_dvd m (m*t) (dvd_mul_right m t)
  have hMpos : 0 < M := by
    have hpos := Nat.fib_pos.mpr (Nat.mul_pos hm ht)
    rw [hM] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  refine ⟨M,hMpos,hM,?_⟩
  apply Nat.coprime_of_dvd
  intro q hq hqN hqM
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨C,hC,hCB,hB⟩ := fibCoeff m q hm hqN t
  have heq : C=M := by
    rw [hM] at hC
    exact (Nat.mul_left_cancel (Nat.fib_pos.mpr hm) hC).symm
  subst C
  have hM0 : (M : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqM
  rw [hM0,zero_mul] at hCB
  rcases mul_eq_zero.mp hCB.symm with ht0 | hb0
  · have hqt := (ZMod.natCast_eq_zero_iff _ _).mp ht0
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqN hqt) htc
  · have hb : (Nat.fib (m+1) : ZMod q)=0 := (pow_eq_zero_iff (by omega : t ≠ 0)).mp hb0
    have hqb := (ZMod.natCast_eq_zero_iff _ _).mp hb
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqN hqb) (Nat.fib_coprime_fib_succ m)

private theorem gcdDvdBase (m p e r : ℕ) (hp : p.Prime) (hr : ¬ p∣r) :
    Nat.gcd (m*p^e) r ∣ m := by
  have hc : r.Coprime (p^e) := hp.coprime_pow_of_not_dvd hr
  have hcg := hc.of_dvd_left (Nat.gcd_dvd_right (m*p^e) r)
  exact hcg.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (m*p^e) r)

private theorem fibPrimeCommon {m p e r q : ℕ} (hp : p.Prime) (hr : ¬ p∣r)
    (h1 : q∣Nat.fib (m*p^e)) (h2 : q∣Nat.fib r) : q∣Nat.fib m := by
  have hh : q∣Nat.fib (Nat.gcd (m*p^e) r) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h1 h2
  exact hh.trans (Nat.fib_dvd _ _ (gcdDvdBase m p e r hp hr))

private theorem newPrimeSigned {m p e M : ℕ} (hp : p.Prime) (hp5 : 5<p)
    (he : Nat.fib (m*p^e)=Nat.fib m*M)
    (hc : (Nat.fib m).Coprime M) :
    ∀ q : ℕ, q.Prime → q∣M → (q : ZMod p)=1 ∨ (q : ZMod p)=-1 := by
  intro q hq hqM
  have hqN : q∣Nat.fib (m*p^e) := by rw [he]; exact dvd_mul_of_dvd_right hqM _
  have hqold : ¬ q∣Nat.fib m := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqM) hc
  have hq2 : q≠2 := by
    intro heq
    subst q
    apply hqold
    apply fibPrimeCommon hp (r:=3) _ hqN (by decide)
    intro hh
    have := Nat.le_of_dvd (by decide : 0<3) hh
    omega
  have hq5 : q≠5 := by
    intro heq
    subst q
    apply hqold
    apply fibPrimeCommon hp (r:=5) _ hqN (by decide)
    intro hh
    have := Nat.le_of_dvd (by decide : 0<5) hh
    omega
  have hd : p∣q^2-1 := by
    by_contra hn
    exact hqold (fibPrimeCommon hp hn hqN (primeRankBound q hq hq2 hq5))
  letI : Fact p.Prime := ⟨hp⟩
  have hZ : ((q^2-1 : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hqle : 1 ≤ q^2 := Nat.one_le_pow _ _ hq.pos
  push_cast [hqle] at hZ
  have heq : (q : ZMod p)^2=(1 : ZMod p)^2 := by simpa using sub_eq_zero.mp hZ
  exact eq_or_eq_neg_of_sq_eq_sq _ _ heq

private theorem fibonacciDescent {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp5 : 5 < p) (hbig : 3*Nat.fib m < p)
    (h : IsPythagorean (Nat.fib (m*p^e))) : IsPythagorean (Nat.fib m) := by
  have hpos := Nat.fib_pos.mpr hm
  have hc : (Nat.fib m).Coprime (p^e) := hp.coprime_pow_of_not_dvd (fun hh => by
    have := Nat.le_of_dvd hpos hh
    omega)
  obtain ⟨M,hM,he,hcop⟩ := quotientCoprime hm (pow_pos hp.pos _) hc
  rw [he] at h
  exact descent hpos hM hcop hbig (newPrimeSigned hp hp5 he hcop) h

private theorem primitiveParams {N : ℕ} (h : IsPythagorean N) :
    ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ (u+v)%2=1 ∧
      N = k ^ 2 * u * v * (u-v) * (u+v) := by
  obtain ⟨hN,a,b,c,ha,hb,hc,ht,hab⟩ := h
  have htZ : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show a*a+b*b=c*c by simpa [pow_two] using ht)
  have hgc : 0 < Int.gcd (a : ℤ) (b : ℤ) := by
    simp only [Int.gcd_natCast_natCast]
    exact Nat.gcd_pos_of_pos_left _ ha
  have hn := htZ.normalize
  have hc : Int.gcd ((a : ℤ) / Int.gcd (a : ℤ) (b : ℤ))
      ((b : ℤ) / Int.gcd (a : ℤ) (b : ℤ)) = 1 :=
    Int.gcd_div_gcd_div_gcd hgc
  obtain ⟨m,n,hl,hcop,hpar⟩ := hn.isPrimitiveClassified_of_coprime hc
  let k : ℤ := Int.gcd (a : ℤ) (b : ℤ)
  have ha0 : (a : ℤ) = k*((a : ℤ)/k) := by
    rw [Int.mul_ediv_cancel']
    exact Int.gcd_dvd_left ..
  have hb0 : (b : ℤ) = k*((b : ℤ)/k) := by
    rw [Int.mul_ediv_cancel']
    exact Int.gcd_dvd_right ..
  have hlegs : ((a : ℤ)=k*(m^2-n^2) ∧ (b : ℤ)=k*(2*m*n)) ∨
      ((a : ℤ)=k*(2*m*n) ∧ (b : ℤ)=k*(m^2-n^2)) := by
    rcases hl with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; constructor
      · rw [ha0,h1]
      · rw [hb0,h2]
    · right; constructor
      · rw [ha0,h1]
      · rw [hb0,h2]
  have hcopabs : Nat.Coprime (|m|.toNat) (|n|.toNat) := by
    simpa only [Int.abs_eq_natAbs, Int.toNat_natCast, Nat.Coprime, Int.gcd] using hcop
  have hparabs : (|m|.toNat+|n|.toNat)%2=1 := by
    have hm : (|m|.toNat : ℤ)=|m| := Int.toNat_of_nonneg (abs_nonneg _)
    have hn' : (|n|.toNat : ℤ)=|n| := Int.toNat_of_nonneg (abs_nonneg _)
    rcases abs_choice m with h1 | h1 <;> rcases abs_choice n with h2 | h2 <;>
      rw [h1] at hm <;> rw [h2] at hn' <;> omega
  have hprod : (N : ℤ) = k^2*m*n*(m^2-n^2) := by
    have hz : (a : ℤ)*(b : ℤ) = 2*(N : ℤ) := by exact_mod_cast hab
    rcases hlegs with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [hx,hy] at hz <;> nlinarith
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hprodA := congrArg (fun x : ℤ => |x|) hprod
  simp only [abs_mul, abs_pow, Nat.abs_cast] at hprodA
  rw [← sq_abs m, ← sq_abs n] at hprodA
  have hk : 0 < |k| := by
    by_contra! hh
    have hz : |k| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hm : 0 < |m| := by
    by_contra! hh
    have hz : |m| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hn : 0 < |n| := by
    by_contra! hh
    have hz : |n| = 0 := le_antisymm hh (abs_nonneg _)
    rw [hz] at hprodA
    simp at hprodA
    omega
  have hne : |m| ≠ |n| := by
    intro he
    rw [he] at hprodA
    simp at hprodA
    omega
  have aux (u v : ℤ) (huv : v < u) (hv : 0 < v)
      (hc : Nat.Coprime u.toNat v.toNat) (hpa : (u.toNat+v.toNat)%2=1)
      (hp : (N : ℤ) = |k|^2*u*v*|u^2-v^2|) :
      ∃ k u v : ℕ, 0 < k ∧ 0 < v ∧ v < u ∧ Nat.Coprime u v ∧ (u+v)%2=1 ∧
        N = k ^ 2 * u * v * (u-v) * (u+v) := by
    have hu : 0 < u := lt_trans hv huv
    have hdiff : 0 ≤ u^2-v^2 := by
      nlinarith [mul_nonneg (show 0 ≤ u-v by omega) (show 0 ≤ u+v by omega)]
    rw [abs_of_nonneg hdiff, show u^2-v^2=(u-v)*(u+v) by ring] at hp
    have hk' : (|k|.toNat : ℤ) = |k| := Int.toNat_of_nonneg (abs_nonneg _)
    have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (le_of_lt hu)
    have hv' : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    have huv' : v.toNat < u.toNat := by omega
    refine ⟨|k|.toNat,u.toNat,v.toNat,by omega,by omega,huv',hc,hpa,?_⟩
    exact_mod_cast (show (N : ℤ) = (|k|.toNat : ℤ)^2 * (u.toNat : ℤ) * (v.toNat : ℤ) *
        ((u.toNat-v.toNat : ℕ) : ℤ) * ((u.toNat+v.toNat : ℕ) : ℤ) by
      push_cast [Nat.le_of_lt huv']
      rw [hk',hu',hv']
      nlinarith only [hp])
  rcases lt_or_gt_of_ne hne with hh | hh
  · apply aux |n| |m| hh hm hcopabs.symm (by simpa [Nat.add_comm] using hparabs)
    rw [abs_sub_comm (|n|^2) (|m|^2)]
    nlinarith only [hprodA]
  · exact aux |m| |n| hh hn hcopabs hparabs hprodA

private theorem euclidCoprime {u v : ℕ} (h : Nat.Coprime u v)
    (huv : v ≤ u) (hp : (u+v)%2=1) :
    Nat.Coprime u v ∧ Nat.Coprime u (u-v) ∧ Nat.Coprime u (u+v) ∧
    Nat.Coprime v (u-v) ∧ Nat.Coprime v (u+v) ∧ Nat.Coprime (u-v) (u+v) := by
  have h1 : Nat.Coprime u (u-v) := (Nat.coprime_self_sub_right huv).2 h
  have h2 : Nat.Coprime u (u+v) := Nat.coprime_self_add_right.mpr h
  have h3 : Nat.Coprime v (u-v) := (Nat.coprime_sub_self_right huv).2 h.symm
  have h4 : Nat.Coprime v (u+v) := Nat.coprime_add_self_right.mpr h.symm
  have h5 : Nat.Coprime (u-v) (u+v) := by
    apply Nat.coprime_of_dvd
    intro p hprime hpa hpb
    have hdiff : p ∣ 2*v := by
      have hh := Nat.dvd_sub hpb hpa
      rwa [show u+v-(u-v)=2*v by omega] at hh
    rcases hprime.dvd_mul.mp hdiff with htwo | hv
    · have hp2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp htwo
      subst p
      omega
    · exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hv hpa) h3
  exact ⟨h,h1,h2,h3,h4,h5⟩

private def baseDivisors : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,36,48,72,144]
private def oddBaseDivisors : List ℕ := [1,3,9]
private def signs (a : ℕ) : List ℤ := [a,-(a : ℤ)]

private theorem baseDivisorsComplete (a : ℕ) (ha : a∣144) : a ∈ baseDivisors := by
  have hle := Nat.le_of_dvd (by decide : 0 < 144) ha
  have ht : ∀ i : Fin 145, i.val∣144 → i.val∈baseDivisors := by decide +kernel
  exact ht ⟨a,by omega⟩ ha

private theorem oddBaseDivisorsComplete (a : ℕ) (ha : a∣144) (ho : a%2=1) :
    a ∈ oddBaseDivisors := by
  have hle := Nat.le_of_dvd (by decide : 0 < 144) ha
  have ht : ∀ i : Fin 145, i.val∣144 → i.val%2=1 → i.val∈oddBaseDivisors := by decide +kernel
  exact ht ⟨a,by omega⟩ ha ho

private theorem signsComplete (U : ℤ) (a : ℕ) (h : |U|=(a : ℤ)) : U ∈ signs a := by
  rcases abs_choice U with h1 | h1
  · have he : U=(a : ℤ) := h1.symm.trans h
    simp [signs,he]
  · have he : U=-(a : ℤ) := by omega
    simp [signs,he]

private def validBaseTuple (a b c d : ℕ) : Prop :=
  a.Coprime b ∧ a.Coprime c ∧ a.Coprime d ∧ b.Coprime c ∧ b.Coprime d ∧ c.Coprime d ∧
  (a+b)%2=1 ∧ (144/(a*b*c*d)).sqrt^2*(a*b*c*d)=144

private instance (a b c d : ℕ) : Decidable (validBaseTuple a b c d) := by
  unfold validBaseTuple
  infer_instance

private def checkBaseTuple (a b c d : ℕ) : Bool :=
  if validBaseTuple a b c d then
    (signs a).all fun U => (signs b).all fun V =>
      (signs c).all fun R => (signs d).all fun S =>
        decide (Nat.gcd (R-U+V).natAbs (S-U-V).natAbs ∣ 144)
  else true

private def checkBaseRow (a : ℕ) : Bool :=
  baseDivisors.all fun b => oddBaseDivisors.all fun c => oddBaseDivisors.all fun d =>
    checkBaseTuple a b c d

private theorem baseRows : baseDivisors.all checkBaseRow = true := by decide +kernel

private theorem finiteBaseGcd (a b c d l : ℕ) (ha : a∣144) (hb : b∣144)
    (hc : c∣144) (hd : d∣144) (hcodd : c%2=1) (hdodd : d%2=1) (hpar : (a+b)%2=1)
    (hAB : a.Coprime b) (hAC : a.Coprime c) (hAD : a.Coprime d)
    (hBC : b.Coprime c) (hBD : b.Coprime d) (hCD : c.Coprime d)
    (he : l^2*a*b*c*d=144) (U V R S : ℤ)
    (hU : |U|=(a : ℤ)) (hV : |V|=(b : ℤ)) (hR : |R|=(c : ℤ)) (hS : |S|=(d : ℤ)) :
    Nat.gcd (R-U+V).natAbs (S-U-V).natAbs∣144 := by
  have hprod : l^2*(a*b*c*d)=144 := by simpa only [mul_assoc] using he
  have hpos : 0 < a*b*c*d := by
    by_contra! h
    have hz : a*b*c*d=0 := by omega
    rw [hz,mul_zero] at hprod
    contradiction
  have hdiv : 144/(a*b*c*d)=l^2 := by
    rw [← hprod]
    exact Nat.mul_div_cancel (l^2) hpos
  have hvalid : validBaseTuple a b c d := by
    refine ⟨hAB,hAC,hAD,hBC,hBD,hCD,hpar,?_⟩
    rw [hdiv,Nat.sqrt_eq',hprod]
  have hrow := List.all_eq_true.mp baseRows a (baseDivisorsComplete a ha)
  unfold checkBaseRow at hrow
  have hrow := List.all_eq_true.mp hrow b (baseDivisorsComplete b hb)
  have hrow := List.all_eq_true.mp hrow c (oddBaseDivisorsComplete c hc hcodd)
  have hrow := List.all_eq_true.mp hrow d (oddBaseDivisorsComplete d hd hdodd)
  simp only [checkBaseTuple,if_pos hvalid] at hrow
  have hrow := List.all_eq_true.mp hrow U (signsComplete U a hU)
  have hrow := List.all_eq_true.mp hrow V (signsComplete V b hV)
  have hrow := List.all_eq_true.mp hrow R (signsComplete R c hR)
  have hrow := List.all_eq_true.mp hrow S (signsComplete S d hS)
  exact of_decide_eq_true hrow

private theorem oddOfDvd {r s : ℕ} (h : r∣s) (hs : s%2=1) : r%2=1 := by
  obtain ⟨k,rfl⟩ := h
  by_contra! hbad
  have hz : r%2=0 := by omega
  rw [Nat.mul_mod,hz,zero_mul,Nat.zero_mod] at hs
  contradiction

private theorem primeNotDvd144 {p : ℕ} (hp : p.Prime) (hp5 : 5<p) : ¬ p∣144 := by
  intro h
  rw [show 144=2^4*3^2 by decide,hp.dvd_mul] at h
  rcases h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega

private theorem base144Obstruction {M p : ℕ} (hM : 0 < M) (hcop : (144 : ℕ).Coprime M)
    (hp : p.Prime) (hp5 : 5<p)
    (hnew : ∀ q : ℕ, q.Prime → q ∣ M → (q : ZMod p)=1 ∨ (q : ZMod p)=-1) :
    ¬ IsPythagorean (144*M) := by
  intro h
  let N : ℕ := 144
  have hN : 0 < N := by decide
  change N.Coprime M at hcop
  change IsPythagorean (N*M) at h
  obtain ⟨k,u,v,hk,hv,huv,hprim,hpar,he⟩ := primitiveParams h
  have hr : 0<u-v := Nat.sub_pos_of_lt huv
  have hu : 0<u := by omega
  have hs : 0<u+v := by omega
  have hkD : k ∣ N*M := ⟨k*u*v*(u-v)*(u+v),by rw [he]; ring⟩
  have huD : u ∣ N*M := ⟨k^2*v*(u-v)*(u+v),by rw [he]; ring⟩
  have hvD : v ∣ N*M := ⟨k^2*u*(u-v)*(u+v),by rw [he]; ring⟩
  have hrD : u-v ∣ N*M := ⟨k^2*u*v*(u+v),by rw [he]; ring⟩
  have hsD : u+v ∣ N*M := ⟨k^2*u*v*(u-v),by rw [he]; ring⟩
  obtain ⟨l,L,hl,hL,hek⟩ := exists_dvd_and_dvd_of_dvd_mul hkD
  obtain ⟨a,A,ha,hA,heu⟩ := exists_dvd_and_dvd_of_dvd_mul huD
  obtain ⟨b,B,hb,hB,hev⟩ := exists_dvd_and_dvd_of_dvd_mul hvD
  obtain ⟨c,C,hc,hC,her⟩ := exists_dvd_and_dvd_of_dvd_mul hrD
  obtain ⟨d,D,hd,hD,hes⟩ := exists_dvd_and_dvd_of_dvd_mul hsD
  have hlpos := Nat.pos_of_dvd_of_pos hl hN
  have hapos := Nat.pos_of_dvd_of_pos ha hN
  have hbpos := Nat.pos_of_dvd_of_pos hb hN
  have hcpos := Nat.pos_of_dvd_of_pos hc hN
  have hdpos := Nat.pos_of_dvd_of_pos hd hN
  let X := l^2*a*b*c*d
  let Y := L^2*A*B*C*D
  have hXY : N*M=X*Y := by
    rw [he,her,hes,hek,heu,hev]
    dsimp [X,Y]
    ring
  have hXC : X.Coprime M := by
    dsimp [X]
    exact (((((hcop.of_dvd_left hl).pow_left 2).mul_left (hcop.of_dvd_left ha)).mul_left
      (hcop.of_dvd_left hb)).mul_left (hcop.of_dvd_left hc)).mul_left (hcop.of_dvd_left hd)
  have hYC : Y.Coprime N := by
    dsimp [Y]
    exact (((((hcop.symm.of_dvd_left hL).pow_left 2).mul_left (hcop.symm.of_dvd_left hA)).mul_left
      (hcop.symm.of_dvd_left hB)).mul_left (hcop.symm.of_dvd_left hC)).mul_left (hcop.symm.of_dvd_left hD)
  have hXD : X∣N := hXC.dvd_of_dvd_mul_right ⟨Y,hXY⟩
  have hYD : Y∣M := hYC.dvd_of_dvd_mul_left ⟨X,by rw [hXY]; ring⟩
  have hXle := Nat.le_of_dvd hN hXD
  have hYle := Nat.le_of_dvd hM hYD
  have hXeq : X=N := by
    by_contra hne
    have hlt : X<N := lt_of_le_of_ne hXle hne
    have hbad : X*Y < N*M := calc
      X*Y ≤ X*M := Nat.mul_le_mul_left X hYle
      _ < N*M := Nat.mul_lt_mul_of_pos_right hlt hM
    omega
  obtain ⟨U,hUabs,hU⟩ := signedRepresentative heu (signedDivisor hM hnew A hA)
  obtain ⟨V,hVabs,hV⟩ := signedRepresentative hev (signedDivisor hM hnew B hB)
  obtain ⟨R,hRabs,hR⟩ := signedRepresentative her (signedDivisor hM hnew C hC)
  obtain ⟨S,hSabs,hS⟩ := signedRepresentative hes (signedDivisor hM hnew D hD)
  have hM2 : M%2=1 := by
    by_contra! hh
    have hd2 : 2∣M := by omega
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by decide : 2∣N) hd2) hcop
  have hparA : u%2=a%2 := by rw [heu,Nat.mul_mod,oddOfDvd hA hM2,mul_one,Nat.mod_mod]
  have hparB : v%2=b%2 := by rw [hev,Nat.mul_mod,oddOfDvd hB hM2,mul_one,Nat.mod_mod]
  have hparC : (u-v)%2=c%2 := by rw [her,Nat.mul_mod,oddOfDvd hC hM2,mul_one,Nat.mod_mod]
  have hparD : (u+v)%2=d%2 := by rw [hes,Nat.mul_mod,oddOfDvd hD hM2,mul_one,Nat.mod_mod]
  obtain ⟨hAB,hAC,hAD,hBC,hBD,hCD⟩ := euclidCoprime hprim huv.le hpar
  have hG := finiteBaseGcd a b c d l ha hb hc hd (by omega) (by omega) (by omega)
    (hAB.of_dvd (by rw [heu]; exact dvd_mul_right _ _) (by rw [hev]; exact dvd_mul_right _ _))
    (hAC.of_dvd (by rw [heu]; exact dvd_mul_right _ _) (by rw [her]; exact dvd_mul_right _ _))
    (hAD.of_dvd (by rw [heu]; exact dvd_mul_right _ _) (by rw [hes]; exact dvd_mul_right _ _))
    (hBC.of_dvd (by rw [hev]; exact dvd_mul_right _ _) (by rw [her]; exact dvd_mul_right _ _))
    (hBD.of_dvd (by rw [hev]; exact dvd_mul_right _ _) (by rw [hes]; exact dvd_mul_right _ _))
    (hCD.of_dvd (by rw [her]; exact dvd_mul_right _ _) (by rw [hes]; exact dvd_mul_right _ _))
    hXeq U V R S hUabs hVabs hRabs hSabs
  have hRzero : ((R-U+V : ℤ) : ZMod p)=0 := by
    push_cast
    rw [hR,hU,hV,Nat.cast_sub huv.le]
    ring
  have hSzero : ((S-U-V : ℤ) : ZMod p)=0 := by
    push_cast
    rw [hS,hU,hV,Nat.cast_add]
    ring
  have hRdiv : p∣(R-U+V).natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hRzero)
  have hSdiv : p∣(S-U-V).natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hSzero)
  exact primeNotDvd144 hp hp5 ((Nat.dvd_gcd hRdiv hSdiv).trans hG)

private theorem fibPrimePowerObstruction (p e : ℕ) (hp : p.Prime) (hp5 : 5<p) :
    ¬ IsPythagorean (Nat.fib (12*p^e)) := by
  have hc : (Nat.fib 12).Coprime (p^e) := hp.coprime_pow_of_not_dvd (by
    rw [show Nat.fib 12=144 by decide]
    exact primeNotDvd144 hp hp5)
  obtain ⟨M,hM,he,hcop⟩ := quotientCoprime (by decide : 0 < 12) (pow_pos hp.pos _) hc
  have hnew := newPrimeSigned hp hp5 he hcop
  rw [show Nat.fib 12=144 by decide] at he hcop
  rw [he]
  exact base144Obstruction hM hcop hp hp5 hnew

end FibDescent

namespace OMA.R_mse_5153990_R2

def H1 : Prop := ∀ n : ℕ, 252 ≤ n → n % 60 = 0 →
    ¬ (2*Nat.fib (4*(n/12)+1)-Nat.fib (4*(n/12))-1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 5 < p ∧ n = 12*p^e) →
    (¬ ∃ m p e : ℕ, 0 < m ∧ m < n ∧ p.Prime ∧ 5 < p ∧ 3*Nat.fib m < p ∧ n = m*p^e) →
    ¬ ∃ p q d : ℤ, 0 < q ∧ 5 * q < p ∧ p ≤ 2 * q ^ 2 + 3 * q + 1 ∧ p * q = (Nat.fib n : ℤ) ∧
      (p + q) ^ 2 = d ^ 2 + 8 * (Nat.fib n : ℤ) ∧ (p + q + d) % 2 = 0

def H2 : Prop := ∀ n : ℕ, 252 ≤ n → n % 60 = 12 →
    ¬ (2*Nat.fib (4*(n/12)+1)-Nat.fib (4*(n/12))-1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 5 < p ∧ n = 12*p^e) →
    (¬ ∃ m p e : ℕ, 0 < m ∧ m < n ∧ p.Prime ∧ 5 < p ∧ 3*Nat.fib m < p ∧ n = m*p^e) →
    ¬ ∃ p q d : ℤ, 0 < q ∧ 5 * q < p ∧ p ≤ 2 * q ^ 2 + 3 * q + 1 ∧ p * q = (Nat.fib n : ℤ) ∧
      (p + q) ^ 2 = d ^ 2 + 8 * (Nat.fib n : ℤ) ∧ (p + q + d) % 2 = 0

def H3 : Prop := ∀ n : ℕ, 252 ≤ n → n % 60 = 48 →
    ¬ (2*Nat.fib (4*(n/12)+1)-Nat.fib (4*(n/12))-1).Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 5 < p ∧ n = 12*p^e) →
    (¬ ∃ m p e : ℕ, 0 < m ∧ m < n ∧ p.Prime ∧ 5 < p ∧ 3*Nat.fib m < p ∧ n = m*p^e) →
    ¬ ∃ p q d : ℤ, 0 < q ∧ 5 * q < p ∧ p ≤ 2 * q ^ 2 + 3 * q + 1 ∧ p * q = (Nat.fib n : ℤ) ∧
      (p + q) ^ 2 = d ^ 2 + 8 * (Nat.fib n : ℤ) ∧ (p + q + d) % 2 = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_5153990.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases hpp : ∃ p e : ℕ, p.Prime ∧ 5 < p ∧ n=12*p^e
    · obtain ⟨p,e,hprime,hp5,he⟩ := hpp
      rw [he] at h
      exact FibDescent.fibPrimePowerObstruction p e hprime hp5 h
    by_cases hdes : ∃ m p e : ℕ, 0 < m ∧ m < n ∧ p.Prime ∧ 5 < p ∧
        3*Nat.fib m < p ∧ n=m*p^e
    · obtain ⟨m,p,e,hm,hmn,hprime,hp5,hbig,he⟩ := hdes
      apply ih m hmn
      apply FibDescent.fibonacciDescent (e:=e) hm hprime hp5 hbig
      rwa [← he]
    obtain ⟨p, q, d, hq, hp, hpq, hsq, hpar⟩ := (areaDivisorCriterion h.1).mp h
    obtain ⟨hlo, hhi⟩ := areaDivisorBounds hq hp hpq hsq hpar
    have hidx := admissibleIndex h
    have hpos := Nat.fib_pos.mp h.1
    have hw : ∃ p q d : ℤ,
        0 < q ∧ 5*q < p ∧ p ≤ 2*q^2+3*q+1 ∧ p*q=(Nat.fib n : ℤ) ∧
        (p+q)^2=d^2+8*(Nat.fib n : ℤ) ∧ (p+q+d)%2=0 :=
      ⟨p, q, d, hq, hlo, hhi, hpq, hsq, hpar⟩
    by_cases hn : 252 ≤ n
    · have hdiv : n = 12*(n/12) := by omega
      by_cases hprime : (2*Nat.fib (4*(n/12)+1)-Nat.fib (4*(n/12))-1).Prime
      · have hk : 2 ≤ n/12 := by omega
        have hh := RigidPrime.fibLucasPrimeObstruction (n/12) hk hprime
        rw [← hdiv] at hh
        exact hh h
      · rcases hidx with h0 | h12 | h48
        · exact h1 n hn h0 hprime hpp hdes hw
        · exact h2 n hn h12 hprime hpp hdes hw
        · exact h3 n hn h48 hprime hpp hdes hw
    · have hc : n = 12 ∨ n = 48 ∨ n = 60 ∨ n = 72 ∨ n = 108 ∨ n = 120 ∨ n = 132 ∨ n = 168 ∨ n = 180 ∨ n = 192 ∨ n = 228 ∨ n = 240 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert12 hw
      · exact cert48 hw
      · exact cert60 hw
      · exact cert72 hw
      · exact cert108 hw
      · exact cert120 hw
      · exact cert132 hw
      · exact TreeCert.cert168 hw
      · exact TreeCert.cert180 hw
      · exact TreeCert.cert192 hw
      · exact TreeCert.cert228 hw
      · exact TreeCert.cert240 hw

end OMA.R_mse_5153990_R2
