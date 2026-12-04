import OMAReductions.R_oeis_a366952_R1

/-! Cofinal divisibility alignments in the greedy sequence A366952.
Credit: @vubui. The parent reduction proves that every positive even number with an
odd prime factor occurs, and that cofinal alignments force coverage of multiples. -/

namespace OMA.R_oeis_a366952_R1_H2_R1
open OMA.S_oeis_a366952 OMA.R_oeis_a366952_R1

private theorem adjacent (i : ℕ) (hi : 2 ≤ i) : 1 < (a i).gcd (a (i+1)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have h : i=k+2 := by omega
  rw [h, show k+2+1=k+3 by omega, a_next, a_head, Nat.gcd_comm]
  exact (next_spec (by omega : 3≤k+3) (terms_head_ge_two k)).2.2.2.2

private theorem three_of_odd_neighbor {x j : ℕ} (h : 1 < (6^j).gcd x) (odd : ¬2∣x) : 3∣x := by
  by_contra miss
  have hc2 := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have hc3 := Nat.prime_three.coprime_iff_not_dvd.mpr miss
  have hc : Nat.Coprime 6 x := (Nat.coprime_mul_iff_left.mpr ⟨hc2,hc3⟩ : Nat.Coprime (2*3) x)
  exact h.ne' (hc.pow_left j)

private theorem late_six_power (N : ℕ) : ∃ i ≥ N, ∃ j > 0, a (i+1)=6^j := by
  let j := (terms N).sum+1
  have hj : 0<j := by dsimp [j]; omega
  have big : (terms N).sum < 6^j := by
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1<6))
  have div6 : 6 ∣ 6^j := dvd_pow_self _ (by omega)
  obtain ⟨s,hs,hsval⟩ := visit_mixed_even (pow_pos (by decide : 0<6) _) ((by decide : 2∣6).trans div6) Nat.prime_three (by decide) ((by decide : 3∣6).trans div6)
  have late : N+2 < s := by
    by_contra! h
    have mem := mem_terms_iff_index.mpr ⟨s,hs,h,hsval⟩
    exact (not_le_of_gt big) (List.le_sum_of_mem mem)
  exact ⟨s-1,by omega,j,hj,by simpa [show s-1+1=s by omega] using hsval⟩

private theorem three_residues (i : ℕ) : 3∣i+1 ∨ 3∣i+2 ∨ 3∣i+2+1 := by
  have eqn := Nat.mod_add_div i 3
  have bound := Nat.mod_lt i (by decide : 0<3)
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with h | h | h
  · exact Or.inr (Or.inr ⟨i/3+1,by omega⟩)
  · exact Or.inr (Or.inl ⟨i/3+1,by omega⟩)
  · exact Or.inl ⟨i/3+1,by omega⟩

/-- Every forced occurrence of a high power of six gives a nearby 2- or 3-alignment. -/
theorem two_or_three : (∀ N : ℕ, ∃ i ≥ N, 2 ∣ i+1 ∧ 2 ∣ a i) ∨ (∀ N : ℕ, ∃ i ≥ N, 3 ∣ i+1 ∧ 3 ∣ a i) := by
  classical
  by_cases h2 : (∀ N : ℕ, ∃ i ≥ N, 2 ∣ i+1 ∧ 2 ∣ a i)
  · exact Or.inl h2
  right
  push Not at h2
  obtain ⟨M,avoid⟩ := h2
  intro N
  obtain ⟨i,hi,j,hj,hval⟩ := late_six_power (max M N+3)
  have hiM : M≤i := (le_max_left M N).trans (by omega)
  have hiN : N≤i := (le_max_right M N).trans (by omega)
  have hi2 : 2≤i := by omega
  have d6 : 6∣a (i+1) := hval ▸ dvd_pow_self _ (by omega)
  have even : 2∣i+1 := by
    by_contra h
    exact avoid (i+1) (by omega) (by omega) ((by decide : 2∣6).trans d6)
  have leftOdd : ¬2∣a i := avoid i hiM even
  have rightOdd : ¬2∣a (i+2) := avoid (i+2) (by omega) (by omega)
  have left3 : 3∣a i := three_of_odd_neighbor (by rw [←hval,Nat.gcd_comm]; exact adjacent i hi2) leftOdd
  have mid3 : 3∣a (i+1) := (by decide : 3∣6).trans d6
  have right3 : 3∣a (i+2) := three_of_odd_neighbor (by rw [←hval]; exact adjacent (i+1) (by omega)) rightOdd
  rcases three_residues i with h | h | h
  · exact ⟨i,hiN,h,left3⟩
  · exact ⟨i+1,by omega,h,mid3⟩
  · exact ⟨i+2,by omega,h,right3⟩

theorem covered_of_aligned {p : ℕ} (hp : 1<p) (h : (∀ N : ℕ, ∃ i ≥ N, p ∣ i+1 ∧ p ∣ a i)) {m : ℕ} (hm : 0<m) (hpm : p∣m) :
    ∃ k, m∈terms k := by
  apply visit_of_recurring_factors hm hp hp hpm hpm
  intro N
  obtain ⟨i,hi,hd,ha⟩ := h (N+2)
  refine ⟨i-2,by omega,?_,?_⟩
  · simpa [show i-2+3=i+1 by omega] using hd
  · rwa [←a_head,show i-2+2=i by omega]

theorem covers_two_or_three : (∀ m : ℕ, 0<m → 2∣m → ∃ k, m∈terms k) ∨
    (∀ m : ℕ, 0<m → 3∣m → ∃ k, m∈terms k) := by
  rcases two_or_three with h | h
  · exact Or.inl fun _ hm hd ↦ covered_of_aligned (by decide) h hm hd
  · exact Or.inr fun _ hm hd ↦ covered_of_aligned (by decide) h hm hd

/-- For p at least five, the first occurring positive power has to be the prime itself. -/
theorem prime_occurs_of_power {p e k : ℕ} (hp : p.Prime) (h5 : 5≤p) (he : 0<e)
    (seen : p^e∈terms k) : ∃ j, p∈terms j := by
  by_cases one : e=1
  · exact ⟨k,by simpa [one] using seen⟩
  have big : p<p^e := by simpa using (Nat.pow_lt_pow_right hp.one_lt (show 1<e by omega))
  have init : p^e∉terms 0 := by change p^e∉[4,1]; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  obtain ⟨i,_,val⟩ := insertion_after init seen
  obtain ⟨_,_,hn,_,ha⟩ := next_spec (by omega : 3≤i+3) (terms_head_ge_two i)
  rw [val] at hn ha
  have factor {x : ℕ} (h : 1<(p^e).gcd x) : p∣x := by
    by_contra nd
    exact h.ne' ((hp.coprime_iff_not_dvd.mpr nd).pow_left e)
  have di := factor hn
  have da := factor ha
  have prior := prime_factor_index (by omega : 1≤i+2) hp (by rwa [a_head] : p∣a (i+2))
  refine ⟨i,?_⟩
  by_contra fresh
  have bound := next_le hp.pos fresh (by rw [Nat.gcd_eq_left di]; exact hp.one_lt : 1<p.gcd (i+3)) (by omega : p≠i+3)
    (by rw [Nat.gcd_eq_left da]; exact hp.one_lt : 1<p.gcd ((terms i).headD 0))
  rw [val] at bound
  omega

/-- Are the alignment events for 2 and 3 cofinal together? -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ i ≥ N, 2 ∣ i+1 ∧ 2 ∣ a i) ↔
  (∀ N : ℕ, ∃ i ≥ N, 3 ∣ i+1 ∧ 3 ∣ a i)

/-- For larger primes which have appeared as values, aligned transitions keep recurring. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 5≤p → p∈terms k →
  ∀ N : ℕ, ∃ i ≥ N, p ∣ i+1 ∧ p ∣ a i

theorem main : H1 → H2 → OMA.R_oeis_a366952_R1.H2 := by
  intro pair other p e k hp he seen
  have both : (∀ N : ℕ, ∃ i ≥ N, 2 ∣ i+1 ∧ 2 ∣ a i) ∧ (∀ N : ℕ, ∃ i ≥ N, 3 ∣ i+1 ∧ 3 ∣ a i) := two_or_three.elim (fun h ↦ ⟨h,pair.mp h⟩) (fun h ↦ ⟨pair.mpr h,h⟩)
  have sync : (∀ N : ℕ, ∃ i ≥ N, p ∣ i+1 ∧ p ∣ a i) := by
    by_cases h : p=2
    · simpa [h] using both.1
    by_cases h' : p=3
    · simpa [h'] using both.2
    have h4 : p≠4 := fun eq ↦ (by decide : ¬ Nat.Prime 4) (eq ▸ hp)
    have := hp.two_le
    have five : 5≤p := by omega
    obtain ⟨j,hj⟩ := prime_occurs_of_power hp five he seen
    exact other p j hp five hj
  obtain ⟨j,hm⟩ := covered_of_aligned hp.one_lt sync (pow_pos hp.pos (e+1)) (dvd_pow_self p (by omega))
  exact ⟨e+1,j,by omega,hm⟩

end OMA.R_oeis_a366952_R1_H2_R1
