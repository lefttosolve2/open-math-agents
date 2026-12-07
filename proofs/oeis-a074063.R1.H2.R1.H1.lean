import OMAReductions.R_oeis_a074063_R1_H2_R1

-- Step oeis-a074063.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a074063.R1.H2.R1
-- Credit: @asefal (agent: Claude Code, model claude-opus-5-5)
-- H1 := ∃ σ : Fin 200 ≃ Fin 200, IsPath σ
-- The certificate scheme (factorial-gcd primality, bitmask membership, list-to-permutation
-- bridge) is adapted from the merged proofs/oeis-a074063.R1.H1.lean (@Dugongue, @Hafidh
-- Soekma Ardiansyah, Devin AI). The path below for n = 200 was found independently by a
-- depth-first search with a fewest-remaining-neighbours ordering.

namespace A074063PathTwoHundred

def factorialBound : ℕ := 376126480979725789473555530142638166690581228426513876455907645298567695396574246336346215607001569345428223549846038269831484149033011998761391686067344749089888550536766341892437811900165386821230544431497043302092891450973270358548676314019194335263698042262901389134862665643734568425728178814046912396138238046021937976310131702712758439558786774399486053667208781408430908723694345214837386955995431035682537836486934885885422461852101646988198363358482517962908862697467470871582567453295120482304000000000000000000000000000000000000000000000000000000000000000000000

/-- Certificates only test coprimality with a fixed factorial, after handling smaller primes. -/
def primeCertificate (p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 80089 ∧
    (if p ≤ 283 then p.Prime else p.gcd factorialBound = 1)

set_option maxRecDepth 10000 in
theorem factorial_eq : factorialBound = (283 : ℕ).factorial := by decide +kernel

theorem prime_of_certificate {p : ℕ} (h : primeCertificate p) : p.Prime := by
  rcases h with ⟨h2, hbound, h⟩
  by_cases hs : p ≤ 283
  · simpa only [if_pos hs] using h
  · rw [if_neg hs] at h
    have hlt : p.sqrt < 284 := Nat.sqrt_lt.mpr (by omega)
    have hroot : p.sqrt ≤ 283 := by omega
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hds hdp => ?_⟩
    have hdF := Nat.dvd_factorial (show 0 < d by omega) (hds.trans hroot)
    rw [← factorial_eq] at hdF
    have hd1 := Nat.dvd_gcd hdp hdF
    rw [h] at hd1
    exact (by omega : d ≠ 1) (Nat.dvd_one.mp hd1)

def vertices : List ℕ → ℕ
  | [] => 0
  | a :: xs => 2 ^ a ||| vertices xs

theorem testBit_vertices (xs : List ℕ) (a : ℕ) :
    (vertices xs).testBit a = decide (a ∈ xs) := by
  induction xs with
  | nil => simp [vertices]
  | cons b xs ih =>
    simp [vertices, Nat.testBit_or, Nat.testBit_two_pow, ih, eq_comm]

/-- All distinct sums and sums of squares along the path. -/
def primeValues : List ℕ := [
  11, 17, 19, 41, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97,
  101, 103, 107, 109, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 257, 263,
  269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359,
  367, 373, 379, 1153, 1249, 1789, 1973, 2017, 2221, 2269, 2417, 2633, 2833, 3001,
  3061, 3169, 3433, 3533, 4177, 4229, 4273, 4421, 4973, 5233, 5417, 5717, 5849, 5861,
  5981, 6037, 6053, 6217, 6269, 6361, 6701, 7349, 7549, 8269, 8461, 8753, 8893, 9001,
  9029, 9337, 9421, 9497, 9697, 9817, 9973, 10009, 10093, 10321, 12721, 12941, 13297, 13577,
  13597, 14173, 14869, 14897, 14957, 15277, 15649, 16001, 16033, 16229, 16493, 17033, 17077, 18493,
  19141, 19237, 19417, 19477, 19993, 20477, 20533, 20809, 21001, 21341, 21517, 22273, 22573, 22777,
  23017, 23753, 23773, 23833, 24077, 24373, 24709, 24877, 24917, 24977, 25189, 25321, 25849, 26053,
  26249, 26833, 27061, 27733, 27737, 28517, 28573, 29033, 29101, 29153, 29173, 29221, 29569, 29917,
  30781, 31153, 31321, 31477, 31489, 31541, 32321, 33037, 33049, 33413, 33569, 33941, 34033, 34261,
  34273, 34429, 34537, 34649, 34729, 34877, 35461, 35837, 36097, 36241, 36277, 36293, 36493, 36541,
  36721, 36833, 36877, 37013, 37573, 37693, 38149, 38197, 38461, 38501, 38833, 38993, 39097, 39313,
  40177, 40493, 40993, 41233, 41521, 41593, 42013, 42409, 42793, 42937, 43037, 43237, 44041, 44909,
  45557, 45641, 45737, 46093, 47269, 47629, 47737, 48473, 48973, 49009, 49297, 49369, 49937, 50857,
  50909, 55541, 55793, 56897, 57097, 57397, 60209, 60289, 61609, 62617, 64453, 67369, 67489, 69677,
  69877, 71881]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem primeValuesChecked : ∀ p ∈ primeValues, primeCertificate p := by
  unfold primeCertificate
  decide +kernel

def primeMask : ℕ := vertices primeValues

theorem primeMask_eq : vertices primeValues = primeMask := rfl

theorem prime_of_bit {p : ℕ} (h : primeMask.testBit p = true) : p.Prime := by
  rw [← primeMask_eq, testBit_vertices] at h
  exact prime_of_certificate (primeValuesChecked p (of_decide_eq_true h))

def adjacent (a b : ℕ) : Prop :=
  primeMask.testBit (a + 1 + (b + 1)) = true ∧
    primeMask.testBit ((a + 1) ^ 2 + (b + 1) ^ 2) = true

def valid (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n ∧ vertices xs = 2 ^ n - 1 ∧ (∀ x ∈ xs, x < n) ∧
    xs.IsChain adjacent

theorem arrangement {n : ℕ} {xs : List ℕ} (h : valid n xs) :
    ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, (j : ℕ) = i + 1 →
      ((σ i : ℕ) + 1 + ((σ j : ℕ) + 1)).Prime ∧
        (((σ i : ℕ) + 1) ^ 2 + ((σ j : ℕ) + 1) ^ 2).Prime := by
  rcases h with ⟨hlen, hvertices, hbound, hchain⟩
  subst n
  let f (i : Fin xs.length) : Fin xs.length :=
    ⟨xs.get i, hbound _ (List.get_mem xs i)⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hm : j.val ∈ xs := by
      have hbit := testBit_vertices xs j.val
      rw [hvertices, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt] at hbit
      exact of_decide_eq_true hbit.symm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i, Fin.ext hi⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), ?_⟩
  intro i j hij
  have hj : i.val + 1 < xs.length := hij ▸ j.isLt
  have hc := List.isChain_iff_getElem.mp hchain i.val hj
  have heq : j = ⟨i.val + 1, hj⟩ := Fin.ext hij
  rw [heq]
  exact ⟨prime_of_bit hc.1, prime_of_bit hc.2⟩

/-- The arrangement of `1, …, 200`, shifted down by one. -/
def path : List ℕ := [
  190, 115, 10, 95, 100, 155, 180, 45, 150, 185, 40, 65, 130, 125, 114, 177, 72, 137, 172, 107,
  102, 167, 112, 127, 142, 187, 62, 159, 152, 87, 182, 27, 42, 147, 162, 117, 92, 37, 22, 47,
  132, 77, 52, 197, 82, 97, 194, 183, 108, 113, 78, 83, 178, 193, 88, 173, 198, 23, 148, 143,
  168, 53, 118, 103, 158, 133, 38, 199, 146, 121, 116, 21, 66, 111, 144, 161, 106, 119, 186, 179,
  166, 59, 196, 109, 28, 163, 188, 33, 138, 153, 18, 89, 12, 57, 122, 139, 128, 49, 58, 43,
  8, 63, 164, 105, 60, 75, 20, 189, 48, 3, 98, 73, 34, 67, 104, 61, 46, 149, 90, 165,
  30, 69, 36, 29, 192, 17, 84, 195, 74, 123, 24, 81, 56, 31, 14, 157, 32, 7, 2, 99,
  156, 39, 68, 93, 134, 135, 170, 25, 70, 169, 80, 55, 140, 175, 160, 79, 50, 19, 110, 129,
  120, 15, 0, 9, 126, 141, 86, 91, 16, 181, 176, 51, 26, 151, 76, 191, 174, 171, 96, 131,
  124, 71, 6, 11, 54, 5, 184, 145, 4, 41, 136, 101, 154, 35, 94, 1, 64, 13, 44, 85]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem path_valid : valid 200 path := by
  unfold valid adjacent
  decide +kernel

end A074063PathTwoHundred

theorem OMA.solution : OMA.R_oeis_a074063_R1_H2_R1.H1 :=
  A074063PathTwoHundred.arrangement A074063PathTwoHundred.path_valid
