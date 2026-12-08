import Research.UniformBlockDensity
import Research.IdonealLocalCounts

/-!
# Uniform upper density of the idoneal square sieve

Each odd prime q rules out residue classes of n for which n²+s²=1 has a
nonzero ordinate modulo q. Distinct primes act independently on a complete
block by the Chinese remainder theorem. For q ≥ 9 each retains at most two
thirds of the residues. The density bound applies to all integer bases that
pass the tests, without assuming either primality or idoneality.
-/

open Finset UniformBlockDensity
open scoped Function BigOperators

namespace IdonealSquare

/-- On every interval of length equal to the product of the moduli, each
admissible tuple of residues occurs at most once. -/
theorem crt_block_bound {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (cop : Pairwise (Nat.Coprime on q)) (a : ∀ i, Finset (ZMod (q i)))
    (F : Set ℕ) (b : ℕ) (pass : ∀ n ∈ F, b ≤ n → ∀ i, (n : ZMod (q i)) ∈ a i) :
    count F b (∏ i, q i) ≤ ∏ i, (a i).card := by
  classical
  let L := ∏ i, q i
  let A := (range L).filter fun j => b + j ∈ F
  let residues (v : A) (i : ι) : a i :=
    ⟨((b + v.val : ℕ) : ZMod (q i)), pass _ (mem_filter.mp v.2).2 (by omega) i⟩
  have inj : Function.Injective residues := by
    intro v w eq
    have z : ((b + v.val : ℕ) : ZMod L) = ((b + w.val : ℕ) : ZMod L) := by
      apply (ZMod.prodEquivPi q cop).injective
      funext i
      simpa only [ZMod.prodEquivPi_apply, map_natCast] using
        (congrArg Subtype.val (congrFun eq i))
    simp only [Nat.cast_add, add_right_inj] at z
    have hv := mem_range.mp (mem_filter.mp v.2).1
    have hw := mem_range.mp (mem_filter.mp w.2).1
    apply Subtype.ext
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] using z
  simpa [A, L, count] using Fintype.card_le_of_injective residues inj

private theorem product_bound {s : ℕ} (q c : Fin s → ℕ)
    (hq : ∀ i, 0 < q i) (ratio : ∀ i, 3 * c i ≤ 2 * q i) :
    ((∏ i, c i : ℕ) : ℝ) / (∏ i, q i : ℕ) ≤ (2/3 : ℝ)^s := by
  have hL := Finset.prod_pos (s := univ) (fun i _ => hq i)
  rw [div_le_iff₀ (by exact_mod_cast hL)]
  push_cast
  have prod : (2/3 : ℝ)^s = ∏ _ : Fin s, (2/3 : ℝ) := by simp [div_pow]
  rw [prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro i _
  have h : 3 * (c i : ℝ) ≤ 2 * (q i : ℝ) := by exact_mod_cast ratio i
  linarith

/-- Removing the initial integers through a cutoff costs at most the cutoff
plus one in any translated interval. -/
private theorem count_prefix (F : Set ℕ) (D b N : ℕ) :
    count F b N ≤ D + 1 + count {n | n ∈ F ∧ D < n} b N := by
  classical
  let A := (range N).filter fun j => b + j ∈ F
  let B := (range N).filter fun j => b + j ∈ F ∧ D < b + j
  have sub : A ⊆ range (D+1) ∪ B := by
    intro j hj
    obtain ⟨hjN, hjF⟩ := mem_filter.mp hj
    by_cases h : D < b+j
    · exact mem_union_right _ (mem_filter.mpr ⟨hjN, hjF, h⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  simpa [A, B, count] using (card_le_card sub).trans (card_union_le ..)

private noncomputable def modulus (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 7)

private theorem prime_modulus (i : ℕ) : (modulus i).Prime := Nat.prime_nth_prime _

private theorem large_modulus (i : ℕ) : 9 ≤ modulus i := by
  dsimp [modulus]
  have := Nat.add_two_le_nth_prime (i+7)
  omega

/-- A condition at q is only required for candidates larger than q.
Uniformly retaining at most two thirds of the residues at each prime q ≥ 9
forces zero density in every sequence of long translated intervals. -/
theorem zero_density_of_local_tests (F : Set ℕ)
    (a : ∀ q : ℕ, q.Prime → Finset (ZMod q))
    (ratio : ∀ q (hp : q.Prime), 9 ≤ q → 3 * (a q hp).card ≤ 2 * q)
    (pass : ∀ n ∈ F, ∀ q (hp : q.Prime), 9 ≤ q → q < n → (n : ZMod q) ∈ a q hp) :
    ZeroDensity F := by
  classical
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2/3 : ℝ)) (by norm_num)
  obtain ⟨s, hs⟩ := (ht.eventually_lt_const (show (0:ℝ) < ε/4 by positivity)).exists
  let q (i : Fin s) := modulus i
  let L := ∏ i, q i
  let C := ∏ i : Fin s, (a (q i) (prime_modulus i)).card
  let D := modulus s
  have cop : Pairwise (Nat.Coprime on q) := by
    intro i j hij
    apply (Nat.coprime_primes (prime_modulus i) (prime_modulus j)).2
    intro eq
    apply hij
    apply Fin.ext
    have h := (Nat.nth_injective Nat.infinite_setOfPred_prime) eq
    omega
  have qD (i : Fin s) : q i ≤ D :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime) (by omega)
  have hL : 0 < L := Finset.prod_pos (fun i _ => (prime_modulus i).pos)
  have hreal : (C : ℝ) / L ≤ (2/3 : ℝ)^s :=
    product_bound q _ (fun i => (prime_modulus i).pos)
      (fun i => ratio _ (prime_modulus i) (large_modulus i))
  let G : Set ℕ := {n | n ∈ F ∧ D < n}
  have block (b : ℕ) : count G b L ≤ C :=
    crt_block_bound q cop (fun i => a (q i) (prime_modulus i)) G b
      (fun n hn _ i => pass n hn.1 _ (prime_modulus i) (large_modulus i) ((qD i).trans_lt hn.2))
  obtain ⟨M, hM⟩ := exists_nat_gt (((D+1:ℕ) : ℝ) / (ε/2))
  refine ⟨max L M, fun b N hN => ?_⟩
  have hb := from_one_block hL block b N ((le_max_left ..).trans hN)
  have hnM : (M : ℝ) ≤ N := by exact_mod_cast ((le_max_right L M).trans hN)
  have hprefix : ((D+1 : ℕ) : ℝ) ≤ ε/2*N := by
    have h1 := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hM
    nlinarith [mul_le_mul_of_nonneg_right hnM (show 0 ≤ ε/2 by positivity)]
  have hr : 2 * ((C : ℝ) / L) ≤ ε/2 := by linarith [hreal.trans hs.le]
  have h := count_prefix F D b N
  have hsum : (count F b N : ℝ) ≤ ((D+1:ℕ) : ℝ) + count G b N := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)]

/-- The sieve alone defines these candidates. In particular, bases may be composite. -/
def squareBaseCandidates : Set ℕ :=
  {n | ∀ q (hp : q.Prime), 2 < q → q < n → (n : ZMod q) ∈ @survivingResidues q ⟨hp⟩}

private theorem two_thirds {q : ℕ} (hp : q.Prime) (hq : 9 ≤ q) :
    3 * (@survivingResidues q ⟨hp⟩).card ≤ 2 * q := by
  let _ : Fact q.Prime := ⟨hp⟩
  rw [surviving_residues_card (by omega : 2 < q)]
  split_ifs <;> omega

/-- An explicit bound in any complete period above s distinct sieve primes. -/
theorem square_sieve_block {s : ℕ} (q : Fin s → ℕ) (hinj : Function.Injective q)
    (hp : ∀ i, (q i).Prime) (hq : ∀ i, 9 ≤ q i) (b : ℕ) (hb : ∀ i, q i < b) :
    (count squareBaseCandidates b (∏ i, q i) : ℝ) ≤ (2/3 : ℝ)^s * (∏ i, q i : ℕ) := by
  let a (i : Fin s) := @survivingResidues (q i) ⟨hp i⟩
  have cop : Pairwise (Nat.Coprime on q) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).2 (fun e => h (hinj e))
  have hc := crt_block_bound q cop a squareBaseCandidates b
    (fun n hn hb' i => hn _ (hp i) (by have := hq i; omega) ((hb i).trans_le hb'))
  have hratio := product_bound q (fun i => (a i).card) (fun i => (hp i).pos)
    (fun i => two_thirds (hp i) (hq i))
  have hL : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => (hp i).pos)
  exact le_trans (by exact_mod_cast hc) ((div_le_iff₀ (by exact_mod_cast hL)).mp hratio)

/-- Even among the classes coprime to the primorial L, at most the fraction
(2/3)ˢ can survive the quadratic tests at s distinct primes at least 13. -/
theorem square_sieve_coprime_block {s : ℕ} (q : Fin s → ℕ) (hinj : Function.Injective q)
    (hp : ∀ i, (q i).Prime) (hq : ∀ i, 13 ≤ q i) (b : ℕ) (hb : ∀ i, q i < b) :
    (count squareBaseCandidates b (∏ i, q i) : ℝ) ≤ (2/3 : ℝ)^s * (∏ i, q i).totient := by
  let a (i : Fin s) := @survivingResidues (q i) ⟨hp i⟩
  have cop : Pairwise (Nat.Coprime on q) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).2 (fun e => h (hinj e))
  have hφ (t : Finset (Fin s)) : (∏ i ∈ t, q i).totient = ∏ i ∈ t, (q i - 1) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have h := Nat.coprime_prod_right_iff.mpr (fun j (hj : j ∈ t) =>
        show (q i).Coprime (q j) from cop (fun e => hi (e ▸ hj)))
      rw [prod_insert hi, Nat.totient_mul h, Nat.totient_prime (hp i), ih, prod_insert hi]
  have hc := crt_block_bound q cop a squareBaseCandidates b
    (fun n hn hb' i => hn _ (hp i) (by have := hq i; omega) ((hb i).trans_le hb'))
  have localRatio (i : Fin s) : 3 * (a i).card ≤ 2 * (q i - 1) := by
    let _ : Fact (q i).Prime := ⟨hp i⟩
    have h := hq i
    dsimp [a]
    rw [surviving_residues_card (by omega : 2 < q i)]
    split_ifs <;> omega
  have hratio := product_bound (fun i => q i - 1) (fun i => (a i).card)
    (fun i => by have := hq i; omega) localRatio
  have hL : 0 < ∏ i, (q i - 1) := Finset.prod_pos (fun i _ => by have := hq i; omega)
  rw [hφ univ]
  exact le_trans (by exact_mod_cast hc) ((div_le_iff₀ (by exact_mod_cast hL)).mp hratio)

/-- The unrestricted set of sieve survivors has zero upper Banach density. -/
theorem square_sieve_zero_density : ZeroDensity squareBaseCandidates :=
  zero_density_of_local_tests _ (fun q hp => @survivingResidues q ⟨hp⟩)
    (fun _ hp hq => two_thirds hp hq) (fun _ hn q hp hq => hn q hp (by omega))

theorem idoneal_square_subset_sieve : {p : ℕ | IsIdoneal (p^2-1)} ⊆ squareBaseCandidates := by
  intro p hid q hp hq hqp
  let _ : Fact q.Prime := ⟨hp⟩
  exact idoneal_survives hid hq hqp

#print axioms square_sieve_block
#print axioms square_sieve_coprime_block
#print axioms square_sieve_zero_density
#print axioms idoneal_square_subset_sieve

end IdonealSquare
