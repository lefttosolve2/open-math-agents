import Research.CubefullExponentDensity
import Research.PolynomialSimplePrimeDensity

/-! For every fixed positive d the values a^d+1 with only boundedly many
primes of multiplicity one occur on a set of uniform upper density zero.
This controls cubefull successors without a parity restriction as long as the
power of two dividing the exponent is bounded. -/

open Finset
namespace CubeCheck.Density

def powerSuccessorCandidates (d k : ℕ) : Set ℕ :=
  {a | ∃ P : Finset ℕ, P.card≤k ∧ SquarefullAway P (a^d+1)}

theorem power_successor_zero_density {d : ℕ} (hd : 0<d) (k : ℕ) :
    UniformBlockDensity.ZeroDensity (powerSuccessorCandidates d k) := by
  apply few_simple_values_zero_density (fun a => a^d+1) k {p | p.val % (2*d) = 1}
    (PrimeProductDecay.exists_one_mod_mass (2*d) (by omega))
  exact fun p hp => PolynomialSieve.pow_add_one_forbidden_classes p.property hd hp

private theorem zero_union {F G : Set ℕ} (hf : UniformBlockDensity.ZeroDensity F)
    (hg : UniformBlockDensity.ZeroDensity G) : UniformBlockDensity.ZeroDensity (F ∪ G) := by
  classical
  intro ε ep
  obtain ⟨a,ha⟩ := hf (ε/2) (half_pos ep)
  obtain ⟨c,hc⟩ := hg (ε/2) (half_pos ep)
  refine ⟨max a c,fun b N size => ?_⟩
  have h : UniformBlockDensity.count (F ∪ G) b N ≤ UniformBlockDensity.count F b N + UniformBlockDensity.count G b N := by
    unfold UniformBlockDensity.count
    calc
      _ ≤ ((range N).filter (fun i => b+i∈F) ∪ (range N).filter (fun i => b+i∈G)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, Set.mem_union] at hi
        obtain ⟨inside,hit⟩ := hi
        exact hit.elim (fun f => mem_union_left _ (mem_filter.mpr ⟨inside,f⟩)) (fun g => mem_union_right _ (mem_filter.mpr ⟨inside,g⟩))
      _ ≤ _ := card_union_le _ _
  have v : (UniformBlockDensity.count (F ∪ G) b N:ℝ) ≤ (UniformBlockDensity.count F b N:ℝ)+UniformBlockDensity.count G b N := by exact_mod_cast h
  linarith only [v,ha b N ((le_max_left _ _).trans size),hc b N ((le_max_right _ _).trans size)]

private theorem zero_finite_union (D : Finset ℕ) (F : ℕ → Set ℕ)
    (h : ∀ d ∈ D, UniformBlockDensity.ZeroDensity (F d)) :
    UniformBlockDensity.ZeroDensity {a | ∃ d∈D, a∈F d} := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro ε ep; refine ⟨0,fun b N _ => ?_⟩
    simp [UniformBlockDensity.count]; positivity
  | @insert d D fresh ih =>
    have eq : {a | ∃ z∈insert d D, a∈F z} = F d ∪ {a | ∃ z∈D, a∈F z} := by ext; simp
    rw [eq]
    exact zero_union (h d (mem_insert_self _ _)) (ih (fun z hz => h z (mem_insert_of_mem hz)))

/-- Bases of powers with a cubefull successor, for exponents whose 2-part is at
most D and with at most k distinct primes that divide the exponent twice. -/
def boundedTwoPartBases (D k : ℕ) : Set ℕ := {a | 2≤a ∧ ∃ m : ℕ, 0 < m ∧
  2^(m.factorization 2)≤D ∧ (repeatedPrimes m).card≤k ∧ Cubefull (a^m+1)}

theorem bounded_two_part_zero_density (D k : ℕ) :
    UniformBlockDensity.ZeroDensity (boundedTwoPartBases D k) := by
  let S := Icc 1 D
  have union := zero_finite_union S (fun d => powerSuccessorCandidates d k)
    (fun d h => power_successor_zero_density (mem_Icc.mp h).1 k)
  have sub : boundedTwoPartBases D k ⊆ {a | ∃ d∈S, a∈powerSuccessorCandidates d k} := by
    rintro a ⟨lo,m,mp,size,count,full⟩
    let d := 2^(m.factorization 2)
    let h := m/d
    have dp : 0<d := pow_pos (by decide) _
    have fac : d*h=m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have odd : Odd h := by
      have z : ¬2∣h := Nat.not_dvd_ordCompl Nat.prime_two mp.ne'
      exact Nat.odd_iff.mpr (by omega)
    have support : ∀ q, q.Prime → q^2∣h → q∈repeatedPrimes m := by
      intro q prime div
      have inM : q^2∣m := fac ▸ dvd_mul_of_dvd_right div d
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2≠0)).trans inM,mp.ne'⟩,inM⟩
    have high : Cubefull ((a^d)^h+1) := by simpa only [← pow_mul,fac] using full
    exact ⟨d,mem_Icc.mpr ⟨dp,size⟩,repeatedPrimes m,count,
      squarefull_away_above _ (one_lt_pow₀ lo dp.ne') odd support high⟩
  intro ε pos
  obtain ⟨N,hn⟩ := union ε pos
  refine ⟨N, fun b n long => ?_⟩
  have step := UniformBlockDensity.count_mono_set sub b n
  exact (Nat.cast_le.mpr step).trans (hn b n long)

/-- There are arbitrarily long intervals arbitrarily far out in which no
exponent under these bounds gives a cubefull successor. -/
theorem bounded_two_part_gaps (D k L lower : ℕ) :
    ∃ b ≥ lower, ∀ j < L, b + j ∉ boundedTwoPartBases D k :=
  UniformBlockDensity.gaps_of_zero_density (bounded_two_part_zero_density D k) L lower

end CubeCheck.Density
#print axioms CubeCheck.Density.power_successor_zero_density
#print axioms CubeCheck.Density.bounded_two_part_zero_density
#print axioms CubeCheck.Density.bounded_two_part_gaps
