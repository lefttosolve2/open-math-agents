import OMAReductions.R_oeis_a378233_R1

-- Credit: @chaselario
-- If multiples of m stop occurring, there is a multiple C of m so large that
-- no multiple of C ever occurs. Thus p*C always competes in the greedy minimum
-- when the selected prime is p. Every term has cofactor at most C, so two
-- consecutive terms cannot cover three distinct primes larger than C.
open OMA.S_oeis_a378233 PrimeGap378233

namespace NovelMultiple

/-- No new prime beyond the third test prime can be selected if the product
has at most two prime factors above C, both already within the bound. -/
lemma bounded_choice {C p q r u v x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (cp : C < p) (pq : p < q) (qr : q < r) (hx : 0 < x)
    (hu : u ≤ r) (hv : v ≤ r)
    (factors : ∀ z : ℕ, z.Prime → z ∣ x → C < z → z = u ∨ z = v) :
    thePrime x ≤ r := by
  by_cases hk : PrimorialKernel x
  · by_contra! large
    have divides (z : ℕ) (hz : z.Prime) (le : z ≤ r) : z ∣ x := by
      by_contra no
      have := (kernel_isLeast hx hk).2 (show z ∈ _ from ⟨hz,no⟩)
      omega
    have d1 := factors p hp (divides _ hp (by omega)) cp
    have d2 := factors q hq (divides _ hq qr.le) (by omega)
    have d3 := factors r hr (divides _ hr le_rfl) (by omega)
    omega
  · apply (gap_isGreatest hx hk).1.2.1.le.trans
    apply Finset.sup_le
    intro z hz
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hz
    change z ≤ r
    by_cases large : C < z
    · have := factors z prime dvd large
      omega
    · omega

/-- One permanently missing divisibility class bounds the whole sequence. -/
lemma bounded {C : ℕ} (hc : 2 ≤ C) (miss : ∀ i : ℕ, 1 ≤ i → ¬ C ∣ a i) :
    ∃ B : ℕ, ∀ i : ℕ, 1 ≤ i → a i ≤ B := by
  obtain ⟨p,cp,hp⟩ := Nat.exists_infinite_primes (C+1)
  obtain ⟨q,pq,hq⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,qr,hr⟩ := Nat.exists_infinite_primes (q+1)
  have invariant (i : ℕ) (hi : 1 ≤ i) :
      a i ≤ r*C ∧ ∃ u ≤ r, ∀ z : ℕ, z.Prime → z ∣ a i → C < z → z = u := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i ≤ 2
      · have little : a i ≤ C := by
          interval_cases i <;> simp only [a_one,a_two] <;> omega
        refine ⟨little.trans (Nat.le_mul_of_pos_left _ hr.pos),0,Nat.zero_le _,?_⟩
        intro z _ dvd high
        have := Nat.le_of_dvd (all_pos i hi) dvd
        omega
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = k+3 := ⟨i-3,by omega⟩
      obtain ⟨_,u,hu,fu⟩ := ih (k+1) (by omega) (by omega)
      obtain ⟨_,v,hv,fv⟩ := ih (k+2) (by omega) (by omega)
      let t := thePrime (a (k+1)*a (k+2))
      have le : t ≤ r := by
        apply bounded_choice hp hq hr cp pq qr
          (Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))) hu hv
        intro z hz dvd high
        exact (hz.dvd_mul.mp dvd).imp (fun h => fu z hz h high) (fun h => fv z hz h high)
      obtain ⟨prime,least⟩ := output_spec k
      have unused : t*C ∉ terms k := by
        intro mem
        obtain ⟨j,hj,_,eq⟩ := history_index mem
        exact miss j hj (by rw [eq]; exact dvd_mul_left _ _)
      have upper : a (k+3) ≤ t*C :=
        least.2 (show t*C ∈ _ from ⟨Nat.mul_pos prime.pos (by omega),unused,dvd_mul_right ..⟩)
      refine ⟨upper.trans (Nat.mul_le_mul_right _ le),t,le,?_⟩
      intro z hz dvd high
      obtain ⟨d,ed⟩ := least.1.2.2
      change a (k+3) = t*d at ed
      rw [ed] at upper dvd
      have dpos : 0 < d := by
        have h := all_pos (k+3) (by omega)
        rw [ed] at h
        exact Nat.pos_of_mul_pos_left h
      have dsmall := Nat.le_of_mul_le_mul_left upper prime.pos
      rcases hz.dvd_mul.mp dvd with ht|hd
      · exact (Nat.prime_dvd_prime_iff_eq hz prime).mp ht
      · have := Nat.le_of_dvd dpos hd
        omega
  exact ⟨r*C,fun i hi => (invariant i hi).1⟩

end NovelMultiple

theorem OMA.solution : OMA.R_oeis_a378233_R1.H1 := by
  intro m hm N
  by_contra! stop
  let M := (Finset.range (N+1)).sup a
  let C := m*(M+2)
  have high : M+2 ≤ C := Nat.le_mul_of_pos_left _ hm
  have absent (i : ℕ) (hi : 1 ≤ i) : ¬ C ∣ a i := by
    intro hd
    by_cases hn : N < i
    · exact stop i hn ((dvd_mul_right m (M+2)).trans hd)
    · have hle : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
      have := Nat.le_of_dvd (all_pos _ hi) hd
      omega
  obtain ⟨B,bound⟩ := NovelMultiple.bounded (by omega) absent
  obtain ⟨n,large⟩ := eventually_large B
  exact (large (n+1) (by omega)).not_ge (bound (n+1) (by omega))
