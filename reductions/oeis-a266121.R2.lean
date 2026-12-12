import OMAStatements.S_oeis_a266121

/-!
# Two sparse tests for the greedy fibbinary permutation

For each c in {1, 3}, form probes (4 v₂(j) + c) 4^(4^j).
Surjectivity is equivalent to finding arbitrarily long intervals of indices
in each family whose probes occur in the walk. The two intervals can be
chosen independently, and the visits within an interval can be in any order.

Two base-four repunits equal modulo x give a positive multiple of x
with no adjacent binary ones. Removing powers of two gives an odd
multiplier q. Indices with v₂(j) = q / 4 have bounded gaps. Hence long
intervals in the appropriate family force visits to arbitrarily large
neighbors of x. If x were missing, the least-unused rule would send each
such visit to a distinct positive number at most x.
-/

namespace OMA.R_oeis_a266121_R2
open OMA.S_oeis_a266121

lemma appendDigit (n : ℕ) (b : Bool) (hn : Fibbinary n) :
    Fibbinary (4*n+b.toNat) := by
  have h := Nat.land_bit b (Nat.bit false n) false (Nat.bit b (2*n))
  simp only [Nat.land_bit false n b (2*n), Bool.false_and, Bool.and_false] at h
  rw [show n &&& (2*n) = 0 from hn] at h
  cases b <;> simpa [Fibbinary, Nat.bit_false, Nat.bit_true, show n &&& (2*n) = 0 from hn,
    Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

lemma scale (i n : ℕ) (hn : Fibbinary n) : Fibbinary (4^i*n) := by
  induction i with
  | zero => simpa using hn
  | succ i ih => simpa [pow_succ', mul_assoc] using appendDigit (4^i*n) false ih

lemma exists_block (x : ℕ) (hx : 0<x) :
    ∃ q : ℕ, 0<q ∧ Fibbinary (q*x) := by
  let f : ℕ → ℕ := Nat.rec 0 (fun _ v => 4*v+1)
  have step (i : ℕ) : f (i+1) = 4*f i+1 := rfl
  have add (i k : ℕ) : f (i+k) = f i+4^i*f k := by
    induction i with
    | zero => simp [f]
    | succ i ih => rw [Nat.succ_add, step, step, ih, pow_succ]; ring
  have valid (i : ℕ) : Fibbinary (f i) := by
    induction i with
    | zero => change (0:ℕ) &&& 0 = 0; decide
    | succ i ih => simpa [step] using appendDigit (f i) true ih
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio x).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => f n % x) (fun n => Nat.mod_lt _ hx)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hh : f i ≡ f (i+(k+1)) [MOD x] := by simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [add] at hh
  have dvd := hh.dvd'
  simp only [Nat.add_sub_cancel_left] at dvd
  obtain ⟨q,hq⟩ := dvd
  have pos : 0 < 4^i*f (k+1) := Nat.mul_pos (by positivity) (by rw [step]; omega)
  rw [hq] at pos
  have hqpos : 0<q := by cases q <;> simp_all
  exact ⟨q, hqpos, by rw [Nat.mul_comm q, ← hq]; exact scale i (f (k+1)) (valid (k+1))⟩

lemma many (x : ℕ) (hx : 0<x) (N : ℕ) :
    ∃ k : ℕ, N<k ∧ Fibbinary (1+k*x) := by
  obtain ⟨q,hq,h⟩ := exists_block x hx
  refine ⟨4^(N+1)*q, ?_, ?_⟩
  · have hh : N+1 ≤ 4^(N+1) := by exact Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<4))
    nlinarith [Nat.mul_le_mul_left (4^(N+1)) hq]
  · convert appendDigit (4^N*(q*x)) true (scale _ _ h) using 1; simp [pow_succ']; ring

lemma length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma head_eq (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  unfold a
  rw [List.getD_reverse _ (by rw [length]; omega), length]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  cases n <;> rfl

lemma head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by cases n <;> simp [terms]

lemma extends_terms {i n : ℕ} (h : i ≤ n) {x : ℕ} (hx : x ∈ terms i) : x ∈ terms n := by
  induction n, h using Nat.le_induction with
  | base => exact hx
  | succ n h ih => exact List.mem_cons_of_mem _ ih

lemma mem_head {x n : ℕ} (h : x ∈ terms n) : ∃ i ≤ n, (terms i).headD 0 = x := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [terms, eq_comm] using h⟩
  | succ n ih =>
    rcases List.mem_cons.mp h with e|hm
    · exact ⟨n+1,le_rfl,e.symm⟩
    · obtain ⟨i,hi,he⟩ := ih hm
      exact ⟨i,by omega,he⟩

lemma choices (n : ℕ) : 0 < (terms n).headD 0 ∧
    next (terms n) ∉ terms n ∧ 0 < next (terms n) := by
  induction n with
  | zero =>
    have h : ({k : ℕ | 0<k ∧ k∉terms 0 ∧ Fibbinary (1+k*(terms 0).headD 0)} : Set ℕ).Nonempty := by
      obtain ⟨k,hk,h⟩ := many 1 (by decide) 1
      exact ⟨k,by omega,by simpa [terms] using (by omega : k ≠ 1),h⟩
    exact ⟨by decide,(Nat.sInf_mem h).2.1,(Nat.sInf_mem h).1⟩
  | succ n ih =>
    have hp : 0 < (terms (n+1)).headD 0 := ih.2.2
    obtain ⟨k,hk,hf⟩ := many _ hp (terms (n+1)).sum
    have h : ({j : ℕ | 0<j ∧ j∉terms (n+1) ∧ Fibbinary (1+j*(terms (n+1)).headD 0)} : Set ℕ).Nonempty :=
      ⟨k, by omega, fun hm => (Nat.not_le_of_lt hk) (List.le_sum_of_mem hm), hf⟩
    exact ⟨hp,(Nat.sInf_mem h).2.1,(Nat.sInf_mem h).1⟩

lemma head_inj : Function.Injective (fun i => (terms i).headD 0) := by
  intro i j h
  have rule (b c : ℕ) (hbc : b<c) : (terms b).headD 0 ≠ (terms c).headD 0 := by
    cases c with
    | zero => omega
    | succ c =>
      intro he
      apply (choices c).2.1
      change (terms b).headD 0 = next (terms c) at he
      exact he ▸ extends_terms (by omega : b ≤ c) (head_mem b)
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (rule _ _ hlt h).elim
  · exact he
  · exact (rule _ _ hgt h.symm).elim

lemma forced (m : ℕ) (hm : 0 < m)
    (recurs : ∀ N : ℕ, ∃ n, N < (terms n).headD 0 ∧ Fibbinary (1+m*(terms n).headD 0)) :
    ∃ i, (terms i).headD 0 = m := by
  by_contra missed
  have hj : Function.Injective (fun i : ℕ => (terms (i+1)).headD 0) :=
    fun _ _ h => Nat.succ.inj (head_inj h)
  obtain ⟨B,hB⟩ := ((Set.finite_Iic m).preimage hj.injOn).bddAbove
  obtain ⟨n,hn,hf⟩ := recurs (terms B).sum
  have hlt : B<n := by
    by_contra! h
    exact (Nat.not_le_of_lt hn) (List.le_sum_of_mem (extends_terms h (head_mem n)))
  have hm' : m ∉ terms n := fun h => missed (let ⟨i,_,hi⟩ := mem_head h; ⟨i,hi⟩)
  have le : next (terms n) ≤ m := Nat.sInf_le (s := {k : ℕ | 0<k ∧ k∉terms n ∧ Fibbinary (1+k*(terms n).headD 0)}) ⟨hm,hm',hf⟩
  exact (Nat.not_le_of_lt hlt) (hB (show n ∈ (fun i : ℕ => (terms (i+1)).headD 0) ⁻¹' Set.Iic m from le))

lemma unshift (n : ℕ) (h : Fibbinary (2*n)) : Fibbinary n := by
  have e := Nat.land_bit false n false (2*n)
  simp only [Bool.false_and,Nat.bit_false] at e
  change 2*n &&& (2*(2*n)) = 0 at h
  rw [e] at h
  change n &&& (2*n) = 0
  omega

lemma odd_block (x : ℕ) (hx : 0 < x) : ∃ q, Odd q ∧ Fibbinary (q*x) := by
  obtain ⟨q,hq,h⟩ := exists_block x hx
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases Nat.even_or_odd q with ⟨p,hp⟩|ho
    · have ep : q=2*p := by omega
      have hpx : Fibbinary (2*(p*x)) := by simpa [ep, Nat.mul_assoc] using h
      exact ih p (by omega) (by omega) (unshift _ hpx)
    · exact ⟨q,ho,h⟩

lemma valuation_window (s t : ℕ) : ∃ j, s ≤ j ∧ j < s+4*2^t ∧ j.factorization 2=t := by
  let d := 2^t
  let k := s/(2*d)
  have hd : 0<d := by dsimp [d]; positivity
  have eq : s%(2*d)+(2*d)*k=s := Nat.mod_add_div _ _
  have hmod : s%(2*d)<2*d := Nat.mod_lt _ (by omega)
  refine ⟨d*(2*k+3), ?_, ?_, ?_⟩
  · have : d*(2*k+3) = (2*d)*k+3*d := by ring
    omega
  · change d*(2*k+3) < s+4*d
    have : d*(2*k+3) = (2*d)*k+3*d := by ring
    omega
  · have hodd : ¬2 ∣ 2*k+3 := by omega
    simp [d, Nat.factorization_mul (by positivity : 2^t ≠ 0) (by omega : 2*k+3 ≠ 0),
      Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hodd]

lemma probes_force (c t m : ℕ) (hm : 0 < m) (hc : 0 < c)
    (hfit : Fibbinary ((4*t+c)*m))
    (runs : ∀ L : ℕ, ∃ T : ℕ, ∀ j, T ≤ j → j < T+L →
      ∃ i : ℕ, 1 ≤ i ∧ a i = (4*(j.factorization 2)+c)*4^(4^j)) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  suffices ∃ i, (terms i).headD 0 = m by
    obtain ⟨i,hi⟩ := this
    exact ⟨i+1,by omega,(head_eq i).trans hi⟩
  apply forced m hm
  intro N
  obtain ⟨T,hT⟩ := runs (N+1+4*2^t)
  obtain ⟨j,hj,hj',hv⟩ := valuation_window (T+N+1) t
  obtain ⟨i,hi,he⟩ := hT j (by omega) (by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [head_eq, hv] at he
  refine ⟨b,?_,?_⟩ <;> rw [he]
  · have h₀ : j < 4^j := Nat.lt_pow_self (by decide)
    have h₁ : 4^j < 4^(4^j) := Nat.lt_pow_self (by decide)
    have h₂ := Nat.mul_le_mul_right (4^(4^j)) (show 1 ≤ 4*t+c by omega)
    omega
  · obtain ⟨e,ee⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 4^j ≠ 0)
    rw [ee]
    convert appendDigit (4^e*((4*t+c)*m)) true (scale e _ hfit) using 1; simp [pow_succ']; ring

/-- There are arbitrarily long runs of indices whose class-1 probes all occur. -/
def H1 : Prop := ∀ L : ℕ, ∃ T : ℕ, ∀ j, T ≤ j → j < T+L →
  ∃ i : ℕ, 1 ≤ i ∧ a i = (4*(j.factorization 2)+1)*4^(4^j)

/-- There are arbitrarily long runs of indices whose class-3 probes all occur. -/
def H2 : Prop := ∀ L : ℕ, ∃ T : ℕ, ∀ j, T ≤ j → j < T+L →
  ∃ i : ℕ, 1 ≤ i ∧ a i = (4*(j.factorization 2)+3)*4^(4^j)

lemma probe_coverage_of_surjective
    (h : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) : H1 ∧ H2 := by
  constructor <;> intro L <;> refine ⟨0, fun j _ _ => h ?_⟩ <;>
    change 0 < _ <;> positivity

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266121.main := by
  intro h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hi)
    change 1 ≤ a (j+1)
    rw [head_eq]
    exact (choices j).1
  · intro i hi j hj e
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hi)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hj)
    simp only [head_eq] at e
    exact congrArg Nat.succ (head_inj e)
  · intro m hm
    obtain ⟨q,⟨u,hu⟩,hq⟩ := odd_block m hm
    rcases (show q=4*(q/4)+1 ∨ q=4*(q/4)+3 by omega) with e|e
    · exact probes_force 1 (q/4) m hm (by decide) (e ▸ hq) h₁
    · exact probes_force 3 (q/4) m hm (by decide) (e ▸ hq) h₂

end OMA.R_oeis_a266121_R2
