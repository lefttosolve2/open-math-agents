import OMAReductions.R_oeis_a295124_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination

-- Credit: @John2305

/-- Each divisor of a squarefree number is determined by its subset of prime factors. -/
private theorem factorPairBound (k : ℕ) (hk : Squarefree k) :
    k.divisorsAntidiagonal.card ≤ 2 ^ k.primeFactorsList.length := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]
  calc
    k.divisors.card ≤ k.primeFactors.powerset.card := by
      apply Finset.card_le_card_of_injOn Nat.primeFactors
      · intro d hd
        exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hk.ne_zero)
      · intro a ha b hb h
        have sa := hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
        have sb := hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
        rw [← Nat.prod_primeFactors_of_squarefree sa, ← Nat.prod_primeFactors_of_squarefree sb, h]
    _ = 2 ^ k.primeFactorsList.length := by
      rw [Finset.card_powerset, Nat.primeFactors, List.toFinset_card_of_nodup hk.nodup_primeFactorsList]

private lemma linearRoot {F : Type*} [Field F] {a b z : F}
    (hn : ¬ (a = 0 ∧ b = 0)) (h : a + b * z = 0) : z = -a / b := by
  have hb : b ≠ 0 := fun hb => hn ⟨by simpa [hb] using h, hb⟩
  apply (eq_div_iff hb).2
  linear_combination h

/-- Squarefreeness prevents both coefficients of either linear form from vanishing. -/
private lemma factorPairRootsMod {k l d e : ℕ} [hl : Fact l.Prime] (hk : Squarefree k)
    (hde : k = d * e) (hl2 : l ≠ 2) (z : ZMod l) :
    (2 * (d : ZMod l) + (e : ZMod l) * z = 0 → z = -(2 * (d : ZMod l)) / (e : ZMod l)) ∧
    (2 * (d : ZMod l) * z + (e : ZMod l) = 0 → z = -(e : ZMod l) / (2 * (d : ZMod l))) := by
  have htwo : (2 : ZMod l) ≠ 0 := by
    intro h
    apply hl2
    exact (Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h))
  have hn : ¬ (2 * (d : ZMod l) = 0 ∧ (e : ZMod l) = 0) := by
    rintro ⟨hd, he⟩
    have hld := (ZMod.natCast_eq_zero_iff d l).mp ((mul_eq_zero.mp hd).resolve_left htwo)
    have hle := (ZMod.natCast_eq_zero_iff e l).mp he
    exact Nat.squarefree_iff_prime_squarefree.mp hk l hl.out (hde ▸ Nat.mul_dvd_mul hld hle)
  refine ⟨linearRoot hn, fun h => linearRoot (fun hh => hn hh.symm) ?_⟩
  rwa [add_comm]

private lemma factorPairRoots {k l d e : ℕ} [Fact l.Prime] (hk : Squarefree k)
    (hde : k = d * e) (hl2 : l ≠ 2) (t : ℕ) :
    (l ∣ 2 * d + e * t → (t : ZMod l) = -(2 * (d : ZMod l)) / (e : ZMod l)) ∧
    (l ∣ 2 * d * t + e → (t : ZMod l) = -(e : ZMod l) / (2 * (d : ZMod l))) := by
  have h := factorPairRootsMod hk hde hl2 (t : ZMod l)
  constructor
  · intro hdiv
    apply h.1
    simpa using (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
  · intro hdiv
    apply h.2
    simpa using (ZMod.natCast_eq_zero_iff _ l).mpr hdiv

namespace A295Avoid

/-- Count the two images and zero, with repetitions allowed among forbidden classes. -/
theorem exists_residue_avoiding {l : ℕ} [Fact l.Prime] {ι : Type*}
    (s : Finset ι) (f g : ι → ZMod l) (h : 2 * s.card + 1 < l) :
    ∃ z : ZMod l, z ≠ 0 ∧ ∀ i ∈ s, z ≠ f i ∧ z ≠ g i := by
  classical
  let bad := insert (0 : ZMod l) (s.image f ∪ s.image g)
  have hcard : bad.card ≤ 2 * s.card + 1 := by
    have hf : (s.image f).card ≤ s.card := Finset.card_image_le
    have hg : (s.image g).card ≤ s.card := Finset.card_image_le
    have hu := Finset.card_union_le (s.image f) (s.image g)
    have hi := Finset.card_insert_le (0 : ZMod l) (s.image f ∪ s.image g)
    dsimp [bad]
    omega
  have hlt : bad.card < (Finset.univ : Finset (ZMod l)).card := by
    simpa only [Finset.card_univ, ZMod.card] using hcard.trans_lt h
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨z, ?_, ?_⟩
  · exact fun hzero => hz (by simp [bad, hzero])
  · intro i hi
    have hf := Finset.mem_image_of_mem f hi
    have hg := Finset.mem_image_of_mem g hi
    exact ⟨fun heq => hz (by simp [bad, heq, hf]), fun heq => hz (by simp [bad, heq, hg])⟩

end A295Avoid

theorem OMA.solution : OMA.R_oeis_a295124_R1.H1 := by
  intro k _ hk l hl hbound
  let : Fact l.Prime := ⟨hl⟩
  let f (p : ℕ × ℕ) : ZMod l := -(2 * (p.1 : ZMod l)) / (p.2 : ZMod l)
  let g (p : ℕ × ℕ) : ZMod l := -(p.2 : ZMod l) / (2 * (p.1 : ZMod l))
  have hcard := factorPairBound k hk
  have hpos : 0 < 2 ^ k.primeFactorsList.length := Nat.two_pow_pos _
  rw [pow_succ] at hbound
  have hl2 : l ≠ 2 := by omega
  obtain ⟨z, hz, avoid⟩ := A295Avoid.exists_residue_avoiding
    k.divisorsAntidiagonal f g (by omega)
  refine ⟨z.val, ?_, ?_⟩
  · intro h
    exact hz ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 h))
  · intro d e hde
    have hmem : (d, e) ∈ k.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hde.symm, hk.ne_zero⟩
    obtain ⟨hf, hg⟩ := avoid (d, e) hmem
    obtain ⟨hr₁, hr₂⟩ := factorPairRoots hk hde hl2 z.val
    exact ⟨fun h => hf ((ZMod.natCast_zmod_val z).symm.trans (hr₁ h)),
      fun h => hg ((ZMod.natCast_zmod_val z).symm.trans (hr₂ h))⟩
