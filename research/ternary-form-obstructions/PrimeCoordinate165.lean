import SmallCoordinateCount

/-!
# A represented prime with a certified first third coordinate

A Lucas certificate proves primality. At every smaller odd coordinate an
explicit prime equal to three modulo four divides the residual to the first
power, excluding a sum of two squares. Congruence modulo four excludes the
even coordinates.

The binary modular-power verifier is adapted from [@priit2000’s A113890 formalization](https://github.com/lefttosolve2/open-math-agents/pull/123959),
which credits the repeated-squaring argument from
[@KoaOkano's PR 121585](https://github.com/lefttosolve2/open-math-agents/pull/121585).
-/

namespace TernaryObstructions.LargePrimeCoordinate

private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
private theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (binaryPower p ((p-1).log2+1) a (p-1)).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p-1)/x.1).log2+1) a ((p-1)/x.1)).trans one)

private theorem prime_8414083201 : Nat.Prime 8414083201 := by
  apply prime_of_binary_lucas_certificate 8414083201 7 [(2,7), (3,1), (5,2), (29,1), (30223,1)] (by decide) (by decide)
  · intro row mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel

private theorem prime_32568543299608319 : Nat.Prime 32568543299608319 := by
  apply prime_of_binary_lucas_certificate 32568543299608319 11 [(2,1), (19,1), (37,1), (2753,1), (8414083201,1)] (by decide) (by decide)
  · intro row mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_8414083201
  · decide +kernel

private def knownPrimes : List ℕ := [3, 7, 11, 19, 23, 31, 79, 103, 179, 383, 463, 523, 2207, 10631, 13711, 15307, 35423, 10463351]

private theorem known_primes {q : ℕ} (mem : q∈knownPrimes) : q.Prime := by
  simp only [knownPrimes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

private def obstructionPrimes : List ℕ :=
  [3, 11, 7, 3, 7, 3, 35423, 23, 3, 3, 2207, 7, 3, 19, 3, 23, 7, 3, 3, 31, 11, 3, 10463351,
   3, 19, 7, 3, 3, 179, 79, 3, 11, 3, 383, 11, 3, 3, 7, 23, 3, 103, 3, 11, 19, 3, 3, 7, 523,
   3, 79, 3, 7, 13711, 3, 3, 15307, 11, 3, 7, 3, 7, 23, 3, 3, 11, 7, 3, 11, 3, 10631, 19,
   3, 3, 31, 7, 3, 23, 3, 11, 463, 3, 3]

private theorem trial_certificates : ∀ i : Fin 82,
    let q := obstructionPrimes[i.val]!
    let r := 32568543299608319-125*(2*i.val+1)^2
    q∈knownPrimes ∧ q%4=3 ∧ q∣r ∧ ¬q^2∣r := by decide +kernel

/-- A concrete prime for which the first successful third coordinate is 165. -/
theorem prime_minimum_165 : Nat.Prime 32568543299608319 ∧
    32568543299608319=118566775^2+136053163^2+125*165^2 ∧
    ∀ x y z : ℕ, 32568543299608319=x^2+y^2+125*z^2 → 165≤z := by
  refine ⟨prime_32568543299608319,by decide,?_⟩
  intro x y z rep
  by_contra! small
  obtain ⟨i,rfl⟩ := (CoordinateCount.all_odd (by decide : 32568543299608319%8=7) rep).2.2
  have within : i<82 := by omega
  let q := obstructionPrimes[i]!
  let r := 32568543299608319-125*(2*i+1)^2
  obtain ⟨mem,inert,div,low⟩ := trial_certificates ⟨i,within⟩
  have prime : q.Prime := known_primes mem
  change q%4=3 at inert
  change q∣r at div
  change ¬q^2∣r at low
  have nz : r ≠ 0 := fun e => low (e ▸ dvd_zero _)
  have sum : r=x^2+y^2 := by dsimp [r]; omega
  have even := Nat.eq_sq_add_sq_iff.mp ⟨x,y,sum⟩ q (Nat.mem_primeFactors.mpr ⟨prime,div,nz⟩) inert
  have hi : ¬2 ≤ padicValNat q r := fun h => low ((Nat.pow_dvd_iff_le_padicValNat prime.ne_one nz).mpr h)
  have lo : 1 ≤ padicValNat q r := (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nz).mp (by simpa using div)
  obtain ⟨j,hj⟩ := even
  omega

end TernaryObstructions.LargePrimeCoordinate
