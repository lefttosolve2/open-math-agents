import Research.MultiplePrimeShifts
import Research.LongSophieGermainProgressions

/-!
# The six residue classes in the Sophie Germain cutoff problem

After 2 and 3, every genuine Sophie Germain prime is five modulo six. Counting
first occurrences of offsets handles the possibility that the prime list ends.
-/

namespace A066818
open Finset

private abbrev good (p : ℕ) := p.Prime ∧ (2*p+1).Prime

private theorem sg_mod_six {i : ℕ} (hi : 2 ≤ i) (hn : sg i ≠ 0) : sg i % 6 = 5 := by
  have c : Nat.count good (sg i) = i :=
    Nat.count_nth (p := good) (Nat.lt_card_toFinset_of_nth_ne_zero hn)
  have h := Nat.nth_mem_of_ne_zero (p := good) hn
  change (sg i).Prime ∧ (2*sg i+1).Prime at h
  have big : 3 < sg i := by
    have ht := h.1.two_le
    by_contra! small
    have cases : sg i = 2 ∨ sg i = 3 := by omega
    have c2 : Nat.count good 2 = 0 := by decide
    have c3 : Nat.count good 3 = 1 := by decide
    rcases cases with h|h
    · rw [h,c2] at c; omega
    · rw [h,c3] at c; omega
  have htwo : ¬ 2 ∣ sg i := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h.1).mp hd
    omega
  have hp : ¬3 ∣ sg i := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp hd
    omega
  have hq : ¬3 ∣ 2*sg i+1 := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.2).mp hd
    omega
  by_contra! bad
  have cases : sg i%6=0 ∨ sg i%6=1 ∨ sg i%6=2 ∨ sg i%6=3 ∨ sg i%6=4 := by omega
  rcases cases with h|h|h|h|h
  · exact hp ⟨2*(sg i/6),by omega⟩
  · exact hq ⟨4*(sg i/6)+1,by omega⟩
  · exact htwo ⟨3*(sg i/6)+1,by omega⟩
  · exact hp ⟨2*(sg i/6)+1,by omega⟩
  · exact htwo ⟨3*(sg i/6)+2,by omega⟩

/-- On every genuine prefix of length at least two, adding its length to the
partial sum gives one modulo six. -/
theorem partialSum_add_index_mod_six {k : ℕ} (hk : 2 ≤ k) (hn : sg (k-1) ≠ 0) :
    (partialSum k + k) % 6 = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := partialSum_longPrefix (0+1 : Fin 153)
    change partialSum 2 = 5 at h
    rw [h]
  | succ k hk ih =>
    have hlast : sg k ≠ 0 := by simpa using hn
    have hprev := Nat.nth_mem_anti (p:=good) (Nat.sub_le k 1)
      (Nat.nth_mem_of_ne_zero (p:=good) hlast)
    have hne : sg (k-1) ≠ 0 := hprev.1.ne_zero
    have hstep := sg_mod_six hk hlast
    have hold := ih hne
    have eq : partialSum (k+1) = partialSum k + sg k := by simp [partialSum, sum_range_succ]
    omega

private theorem genuine_representative (k : ℕ) (hk : 0 < k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ partialSum j = partialSum k ∧ (j=1 ∨ sg (j-1) ≠ 0) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k; exact ⟨1,by decide,le_rfl,rfl,Or.inl rfl⟩
    by_cases hz : sg k = 0
    · obtain ⟨j,hj,hjk,e,v⟩ := ih (by omega)
      exact ⟨j,hj,by omega,by simpa [partialSum, sum_range_succ, hz] using e,v⟩
    · exact ⟨k+1,by omega,le_rfl,rfl,Or.inr (by simpa using hz)⟩

/-- In any class whose modulus is divisible by six, only two index classes
can furnish a new coprime shift after the exceptional first summands. -/
theorem available_index_mod_six {a d j : ℕ} (h6 : 6 ∣ d) (hj : 2 ≤ j)
    (realTerm : sg (j-1) ≠ 0) (free : (a+partialSum j).Coprime d) :
    j%6 = a%6 ∨ j%6 = (a+2)%6 := by
  have table : ∀ u t k : Fin 6, (t.val+k.val)%6 = 1 →
      ¬2 ∣ u.val+t.val → ¬3 ∣ u.val+t.val → k.val = u.val ∨ k.val = (u.val+2)%6 := by
    decide +kernel
  let x := partialSum j
  let reduce := fun n : ℕ => (⟨n%6,Nat.mod_lt _ (by decide)⟩ : Fin 6)
  have eqr : a%6+x%6 ≡ a+x [MOD 6] := (Nat.mod_modEq a 6).add (Nat.mod_modEq x 6)
  have no (p : ℕ) (hp : p.Prime) (h : p ∣ 6) : ¬ p ∣ a%6+x%6 := fun hit =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(eqr.dvd_iff h).mp hit,h.trans h6⟩) free
  have hclasses := table (reduce a) (reduce x) (reduce j)
    ((Nat.add_mod x j 6).symm.trans (partialSum_add_index_mod_six hj realTerm))
    (no 2 Nat.prime_two (by decide)) (no 3 Nat.prime_three (by decide))
  simpa only [reduce,Nat.add_mod a 2 6] using hclasses

/-- In a progression of modulus divisible by six, each two additional prime
factors available in the uniform cutoff remove six indices from its tail.
The first two summands are retained to cover the exceptional primes 2 and 3. -/
theorem early_shift_of_six_dvd {r s K d a : ℕ}
    (cutoff : ProgressionCutoff (r+2*s) K) (hd : 0 < d) (h6 : 6 ∣ d)
    (hr : d.primeFactors.card ≤ r) :
    ∃ j, 0 < j ∧ j ≤ max 2 (K-6*s) ∧ (a+partialSum j).Coprime d := by
  classical
  have many := many_available_offsets (a:=a) (d:=d) (s:=2*s) cutoff hd
    (Nat.add_le_add_right hr (2*s))
  let slots := fun (u : ℕ) => (range s).image fun q =>
    partialSum (K-6*q-((K+6-u%6)%6))
  by_contra! none
  have sub : ((offsetSet K).filter fun t => (a+t).Coprime d) ⊆ slots a ∪ slots (a+2) := by
    intro x hx
    obtain ⟨mem,free⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    obtain ⟨j,jpos,hji,e,genuine⟩ := genuine_representative (i+1) (by omega)
    rw [← e] at free
    have early : max 2 (K-6*s) < j := by by_contra! h; exact none j jpos h free
    have hjK : j ≤ K := by have := mem_range.mp hi; omega
    have hclass := available_index_mod_six h6 (by omega : 2 ≤ j)
      (genuine.resolve_left (by omega)) free
    have belongs (u : ℕ) (hu : j%6=u%6) : partialSum (i+1) ∈ slots u := by
      refine mem_image.mpr ⟨(K-j)/6,mem_range.mpr (by omega),?_⟩
      have h : K-6*((K-j)/6)-((K+6-u%6)%6)=j := by omega
      simpa only [h] using e
    exact mem_union.mpr (hclass.imp (belongs _) (belongs _))
  have hc (u : ℕ) : (slots u).card ≤ s := card_image_le.trans_eq (card_range s)
  have hle := (card_le_card sub).trans (card_union_le _ _)
  have h1 := hc a
  have h2 := hc (a+2)
  omega

/-- Adjoining 2 and 3 costs at most two prime factors. After that, every two
additional factors reduce the cutoff by six indices, for arbitrary moduli. -/
theorem cutoff_drop_six {r s K : ℕ} (cutoff : ProgressionCutoff (r+2+2*s) K) :
    ProgressionCutoff r (max 2 (K-6*s)) := by
  apply progressionCutoff_of_escape
  intro d a hd hr
  have hprod : (d*6).primeFactors.card ≤ r+2 := by
    rw [Nat.primeFactors_mul hd.ne' (by decide)]
    have h6 : (6:ℕ).primeFactors.card = 2 := by
      rw [show (6:ℕ)=2*3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨j,hj,hbound,hfree⟩ := early_shift_of_six_dvd (a:=a) cutoff
    (Nat.mul_pos hd (by decide)) (dvd_mul_left 6 d) hprod
  exact ⟨j,hj,hbound,Nat.Coprime.of_dvd_right (dvd_mul_right d 6) hfree⟩

private def wheelIndex (i : ℕ) : ℕ := 153 + 6*(i/2) + 4*(i%2)

private theorem few_twelve_wheel {s K : ℕ} (hsmall : K < 153+6*(s/2)+4*(s%2)) :
    ((offsetSet K).filter fun t => (129582926692429+t).Coprime 156745784665470).card ≤ s := by
  classical
  let a := 129582926692429
  let d := 156745784665470
  have hd : 0 < d := by decide
  have ex := first_prime_index_153.2
  have early : ∀ j, 0 < j → j < 153 → ¬ (a+partialSum j).Coprime d :=
    ((firstAvailableIndex_iff hd).mp ⟨fun n _ hr => ex.1 n hr,ex.2⟩).2.2
  let U := (range s).image fun i => partialSum (wheelIndex i)
  have sub : ((offsetSet K).filter fun t => (a+t).Coprime d) ⊆ U := by
    intro x hx
    obtain ⟨mem,free⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    obtain ⟨j,jpos,hji,e,genuine⟩ := genuine_representative (i+1) (by omega)
    rw [← e] at free
    have large : 153 ≤ j := by by_contra! h; exact early j jpos h free
    have hclass : j % 6 = 3 ∨ j % 6 = 1 := by
      have h := available_index_mod_six (by decide : 6 ∣ d) (by omega : 2 ≤ j)
        (genuine.resolve_left (by omega)) free
      norm_num [a] at h
      exact h.symm
    have ji := mem_range.mp hi
    let q := (j-153)/6
    rcases hclass with h|h
    · refine mem_image.mpr ⟨2*q,mem_range.mpr (by dsimp [q]; omega),?_⟩
      suffices wheelIndex (2*q)=j by rw [this,e]
      dsimp [wheelIndex,q]; omega
    · refine mem_image.mpr ⟨2*q+1,mem_range.mpr (by dsimp [q]; omega),?_⟩
      suffices wheelIndex (2*q+1)=j by rw [this,e]
      dsimp [wheelIndex,q]; omega
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range s))

/-- The twelve-prime obstruction extends by four indices with its first fresh
prime and by another two with its second. Each following pair adds six indices. -/
theorem cutoff_ge_twelve_wheel {s K : ℕ} (cutoff : ProgressionCutoff (12+s) K) :
    153 + 6*(s/2) + 4*(s%2) ≤ K := by
  have many := many_available_offsets (a:=129582926692429) (d:=156745784665470)
    (s:=s) cutoff (by decide) (Nat.add_le_add_right first_prime_index_153.1.le s)
  by_contra! hsmall
  exact (not_lt_of_ge (few_twelve_wheel hsmall)) many

/-- Any prescribed fresh primes can realize the entire obstruction in one
subclass of the extremal twelve-prime progression. -/
theorem twelve_wheel_refinement (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ 156745784665470) :
    let d := 156745784665470 * ∏ p ∈ P, p
    ∃ b < d, b ≡ 129582926692429 [MOD 156745784665470] ∧
      ∀ j, 0 < j → j < 153 + 6*(P.card/2) + 4*(P.card%2) → ¬(b+partialSum j).Coprime d := by
  let k := 153 + 6*(P.card/2) + 4*(P.card%2)
  have hk : k-1 < 153 + 6*(P.card/2) + 4*(P.card%2) := by dsimp [k]; omega
  obtain ⟨b,hb,cong,block⟩ := PrimeShiftCover.extend_with_prescribed_primes
    (offsetSet (k-1)) id 156745784665470 129582926692429 (by decide) P hP (few_twelve_wheel hk)
  refine ⟨b,hb,cong,?_⟩
  intro j hpos hlt
  have mem : partialSum j ∈ offsetSet (k-1) := by
    refine mem_image.mpr ⟨j-1,mem_range.mpr (by dsimp [k]; omega),?_⟩
    rw [Nat.sub_add_cancel hpos]
  exact block _ mem

end A066818

#print axioms A066818.partialSum_add_index_mod_six
#print axioms A066818.available_index_mod_six
#print axioms A066818.early_shift_of_six_dvd
#print axioms A066818.cutoff_drop_six
#print axioms A066818.cutoff_ge_twelve_wheel
#print axioms A066818.twelve_wheel_refinement
