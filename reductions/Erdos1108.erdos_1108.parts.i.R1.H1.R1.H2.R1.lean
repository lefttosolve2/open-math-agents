import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand

/-!
A longer factorial prefix forces extra local conditions on square sums.
The finite table accounts for every support below index 19.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

private theorem factorial_split (S : Finset ℕ) (k : ℕ) :
    (∑ n ∈ S, n.factorial) =
      (∑ n ∈ S.filter (· < k), n.factorial) + ∑ n ∈ S.filter (k ≤ ·), n.factorial := by
  simpa only [not_lt] using
    (Finset.sum_filter_add_sum_filter_not (s := S) (· < k) Nat.factorial).symm

private theorem prefix_interval (S : Finset ℕ) {k l : ℕ} (hkl : k ≤ l) :
    ∃ T : Finset (Fin (l-k)),
      (∑ n ∈ S.filter (· < l), n.factorial) =
        (∑ n ∈ S.filter (· < k), n.factorial) + ∑ i ∈ T, (k+i.val).factorial := by
  let T := univ.filter (fun i : Fin (l-k) => k+i.val ∈ S)
  let e : Fin (l-k) ↪ ℕ := ⟨fun i => k+i.val, fun a b h => by
    change k+a.val=k+b.val at h
    exact Fin.ext (Nat.add_left_cancel h)⟩
  have hmap : T.map e = S.filter (fun n => n < l ∧ k ≤ n) := by
    ext n
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      have hn : k+i.val ∈ S := (mem_filter.mp hi).2
      have hib := i.isLt
      exact mem_filter.mpr ⟨hn, by change k+i.val<l ∧ k≤k+i.val; omega⟩
    · intro h
      have hv := mem_filter.mp h
      let i : Fin (l-k) := ⟨n-k,by omega⟩
      have he : e i=n := by
        change k+(n-k)=n
        omega
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,by change e i ∈ S; rw [he]; exact hv.1⟩, he⟩
  have hsmall : (S.filter (· < l)).filter (· < k) = S.filter (· < k) := by
    ext n
    simp only [mem_filter]
    grind
  have hmid : (S.filter (· < l)).filter (k ≤ ·) = S.filter (fun n => n < l ∧ k ≤ n) := by
    ext n
    simp [and_assoc]
  refine ⟨T,?_⟩
  rw [factorial_split (S.filter (· < l)) k,hsmall,hmid,←hmap,sum_map]
  rfl

private theorem tail_divisible (S : Finset ℕ) {k M : ℕ} (div : M ∣ k.factorial) :
    M ∣ ∑ n ∈ S.filter (k ≤ ·), n.factorial := by
  exact Finset.dvd_sum fun n hn => div.trans (Nat.factorial_dvd_factorial (mem_filter.mp hn).2)

private theorem square_prefix (S : Finset ℕ) {m k M : ℕ} (hpos : 0 < M)
    (div : M ∣ k.factorial) (square : m^2 = ∑ n ∈ S, n.factorial) :
    ∃ x : Fin M, (x.val^2)%M = (∑ n ∈ S.filter (· < k), n.factorial)%M := by
  obtain ⟨t,ht⟩ := tail_divisible S div
  have heq := square.trans (factorial_split S k)
  rw [ht] at heq
  have hres : m^2%M = (∑ n ∈ S.filter (· < k), n.factorial)%M := by
    rw [heq,Nat.add_mod]
    simp
  exact ⟨⟨m%M,Nat.mod_lt _ hpos⟩,((Nat.mod_modEq m M).pow 2).trans hres⟩

private theorem next_index_of_nonsquare (S : Finset ℕ) {m k p : ℕ}
    (hp : 0 < p) (hkp : k ≤ p) (square : m^2 = ∑ n ∈ S, n.factorial)
    (fail : ∀ x : Fin p, (x.val^2)%p ≠ (∑ n ∈ S.filter (· < k), n.factorial)%p) :
    ∃ n ∈ S, k ≤ n ∧ n < p := by
  by_contra! no
  have same : S.filter (· < p) = S.filter (· < k) := by
    ext n
    simp only [mem_filter]
    constructor
    · intro h
      exact ⟨h.1, lt_of_not_ge fun hn => h.2.not_ge (no n h.1 hn)⟩
    · exact fun h => ⟨h.1,h.2.trans_le hkp⟩
  obtain ⟨x,hx⟩ := square_prefix S (k := p) hp (Nat.dvd_factorial hp le_rfl) square
  exact fail x (same ▸ hx)


/-- The apparent residue 865 forces both 7! and 8! into the prefix, and excludes 9!. -/
theorem prefix865 (S : Finset ℕ) {m : ℕ} (square : m^2=∑ n ∈ S,n.factorial)
    (small : (∑ n ∈ S.filter (· < 7), n.factorial) = 865) :
    (∑ n ∈ S.filter (· < 10), n.factorial) = 46225 := by
  have table :
      ∀ T : Finset (Fin 3), let c := 865+∑ i ∈ T,(7+i.val).factorial
        (∃ x : Fin 25, x.val^2%25 = c%25) → c=46225 := by decide +kernel
  obtain ⟨T,hT⟩ := prefix_interval S (k := 7) (l := 10) (by decide)
  rw [small] at hT
  have test := square_prefix S (k := 10) (M := 25) (by decide) (by decide) square
  exact hT.trans (table T (by simpa only [hT] using test))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem prefix721_list (S : Finset ℕ) {m : ℕ} (square : m^2=∑ n ∈ S,n.factorial)
    (small : (∑ n ∈ S.filter (· < 7), n.factorial) = 721) :
    (∑ n ∈ S.filter (· < 14), n.factorial) ∈
      ({518959441,6230650321,6267306241,6267341521,6749971921} : Finset ℕ) := by
  have table : ∀ T : Finset (Fin 7), let c := 721+∑ i ∈ T,(7+i.val).factorial
      (∃ x : Fin 11, x.val^2%11=c%11) →
      (∃ x : Fin 13, x.val^2%13=c%13) →
      (∃ x : Fin 49, x.val^2%49=c%49) →
      c ∈ ({518959441,6230650321,6267306241,6267341521,6749971921} : Finset ℕ) := by
    decide +kernel
  obtain ⟨T,hT⟩ := prefix_interval S (k := 7) (l := 14) (by decide)
  rw [small] at hT
  rw [hT]
  apply table T
  · simpa only [hT] using square_prefix S (k := 14) (M := 11) (by decide) (by decide) square
  · simpa only [hT] using square_prefix S (k := 14) (M := 13) (by decide) (by decide) square
  · simpa only [hT] using square_prefix S (k := 14) (M := 49) (by decide) (by decide) square

/-- The five surviving prefixes of 721 each force a further small factorial. -/
theorem prefix721 (S : Finset ℕ) {m : ℕ} (square : m^2=∑ n ∈ S,n.factorial)
    (small : (∑ n ∈ S.filter (· < 7), n.factorial) = 721) :
    ∃ p : ℕ, ((∑ n ∈ S.filter (· < 14),n.factorial),p) ∈
      ({(518959441,19),(6230650321,17),(6267306241,37),(6267341521,17),(6749971921,17)} :
        Finset (ℕ × ℕ)) ∧ ∃ n ∈ S, 14≤n ∧ n<p := by
  have possible := prefix721_list S square small
  simp only [mem_insert,mem_singleton] at possible
  rcases possible with h|h|h|h|h
  · refine ⟨19,by simp [h],next_index_of_nonsquare S (by decide) (by decide) square ?_⟩
    rw [h]
    decide
  · refine ⟨17,by simp [h],next_index_of_nonsquare S (by decide) (by decide) square ?_⟩
    rw [h]
    decide
  · refine ⟨37,by simp [h],next_index_of_nonsquare S (by decide) (by decide) square ?_⟩
    rw [h]
    decide
  · refine ⟨17,by simp [h],next_index_of_nonsquare S (by decide) (by decide) square ?_⟩
    rw [h]
    decide
  · refine ⟨17,by simp [h],next_index_of_nonsquare S (by decide) (by decide) square ?_⟩
    rw [h]
    decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem squares_below19 (S : Finset ℕ) {m : ℕ} (square : m^2=∑ n ∈ S,n.factorial)
    (bounded : ∀ n ∈ S, n < 19)
    (small : (∑ n ∈ S.filter (· < 7), n.factorial) ∈
      ({0,1,9,25,121,144,721,729,841,865} : Finset ℕ)) :
    m^2 ∈ ({0,1,9,25,121,144,729,841,5041,5184,45369,46225,363609,403225,3674889,1401602635449} :
      Finset ℕ) := by
  have table :
      ∀ c ∈ ({0,1,9,25,121,144,721,729,841,865} : Finset ℕ), ∀ T : Finset (Fin 12),
        let n := c+∑ i ∈ T,(7+i.val).factorial
        n.sqrt^2=n →
        n ∈ ({0,1,9,25,121,144,729,841,5041,5184,45369,46225,363609,403225,3674889,1401602635449} :
          Finset ℕ) := by decide +kernel
  obtain ⟨T,equation⟩ := prefix_interval S (k := 7) (l := 19) (by decide)
  have same : S.filter (· < 19) = S := filter_true_of_mem bounded
  rw [same,← square] at equation
  rw [equation]
  apply table _ small T
  rw [← equation,Nat.sqrt_eq']

/-- A prime in the upper half of the factorial occurs exactly once. -/
private theorem factorial_not_square {n m : ℕ} (hn : 2 ≤ n) (square : m^2=n.factorial) : False := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hpn : p ≤ n := by omega
  have hnp : n < 2*p := by omega
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) (by
    rw [pow_two]
    exact hnp.trans_le (Nat.mul_le_mul_right p hp.two_le))
  have hr₁ : 1 ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpn)
  have hr₂ : n/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hnp
  have hv : n.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog,show Ico 1 2 = ({1} : Finset ℕ) by decide]
    simp only [sum_singleton,pow_one]
    omega
  rw [←square,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hv
  omega

/-- A positive square prefix turns the suffix into adjacent factors at distance 2r.
Every prime power in the suffix with prime not dividing 2r lies in one factor. -/
theorem factor_square_tail (S : Finset ℕ) {r k m : ℕ}
    (hprefix : (∑ n ∈ S.filter (· < k), n.factorial) = r^2)
    (square : m^2=∑ n ∈ S,n.factorial) :
    ∃ x : ℕ, m=x+r ∧ (∑ n ∈ S.filter (k ≤ ·), n.factorial)=x*(x+2*r) ∧
      ∀ p e : ℕ, p.Prime → ¬ p ∣ 2*r →
        p^e ∣ (∑ n ∈ S.filter (k ≤ ·), n.factorial) → p^e ∣ x ∨ p^e ∣ x+2*r := by
  have hsum := square.trans (factorial_split S k)
  rw [hprefix] at hsum
  have hrm : r ≤ m := by
    by_contra! bad
    have hpow := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    omega
  let x := m-r
  have hx : m=x+r := (Nat.sub_add_cancel hrm).symm
  rw [hx] at hsum
  have identity : (x+r)^2 = r^2+x*(x+2*r) := by ring
  have tail := Nat.add_left_cancel (hsum.symm.trans identity)
  refine ⟨x,hx,tail,?_⟩
  intro p e hp hnot hdiv
  rw [tail] at hdiv
  by_cases hx' : p ∣ x
  · have hn : ¬ p ∣ x+2*r := by
      intro h
      exact hnot (by simpa using Nat.dvd_sub h hx')
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_right hdiv)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hx').pow_left e).dvd_of_dvd_mul_left hdiv)

/-- Zero small part, after excluding singleton supports and the finite window. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | ∃ S : Finset ℕ,
    (∀ n ∈ S, 7≤n) ∧ 2≤S.card ∧ (∃ n ∈ S,19≤n) ∧
    a=∑ n ∈ S,n.factorial ∧ ∃ m : ℕ,m^2=a}

/-- A positive square prefix, with the suffix written as a constrained product. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ (S : Finset ℕ) (r k x : ℕ),
    (∀ n ∈ S, 0<n) ∧ (∃ n ∈ S,19≤n) ∧
    (r,k) ∈ ({(1,7),(3,7),(5,7),(11,7),(12,7),(27,7),(29,7),(215,10)} : Finset (ℕ × ℕ)) ∧
    (∑ n ∈ S.filter (· < k),n.factorial)=r^2 ∧
    a=∑ n ∈ S,n.factorial ∧ a=(x+r)^2 ∧
    (∑ n ∈ S.filter (k ≤ ·), n.factorial)=x*(x+2*r) ∧
    ∀ p e : ℕ, p.Prime → ¬ p ∣ 2*r →
      p^e ∣ (∑ n ∈ S.filter (k ≤ ·), n.factorial) → p^e ∣ x ∨ p^e ∣ x+2*r}

/-- Only five prefixes below index 14 survive from 721, each with a forced next index. -/
def H3 : Prop :=
  Set.Finite {a : ℕ | ∃ (S : Finset ℕ) (p : ℕ),
    (∀ n ∈ S,0<n) ∧ a=∑ n ∈ S,n.factorial ∧ (∃ m : ℕ,m^2=a) ∧
    (∑ n ∈ S.filter (· < 7),n.factorial)=721 ∧
    ((∑ n ∈ S.filter (· < 14),n.factorial),p) ∈
      ({(518959441,19),(6230650321,17),(6267306241,37),(6267341521,17),(6749971921,17)} :
        Finset (ℕ × ℕ)) ∧
    (∃ n ∈ S,14≤n ∧ n<p) ∧ (∃ n ∈ S,19≤n)}

theorem main : H1 → H2 → H3 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1.H2 := by
  classical
  intro zeroPart squarePart rarePart
  let done : Finset ℕ :=
    {0,1,9,25,121,144,729,841,5041,5184,45369,46225,363609,403225,3674889,1401602635449}
  refine ((((done.finite_toSet.union zeroPart).union squarePart).union rarePart).subset ?_)
  rintro a ⟨S,hpos,ha,small,m,hm⟩
  have square : m^2=∑ n ∈ S,n.factorial := hm.trans ha
  by_cases bounded : ∀ n ∈ S,n<19
  · exact Or.inl (Or.inl (Or.inl (hm ▸ squares_below19 S square bounded small)))
  have high : ∃ n ∈ S,19≤n := by push Not at bounded; exact bounded
  let c := ∑ n ∈ S.filter (· < 7),n.factorial
  change c ∈ ({0,1,9,25,121,144,721,729,841,865} : Finset ℕ) at small
  by_cases hzero : c=0
  · have large : ∀ n ∈ S,7≤n := by
      intro n hn
      by_contra! h
      have hb : n.factorial ≤ c := single_le_sum
        (fun i _ => Nat.zero_le i.factorial) (mem_filter.mpr ⟨hn,h⟩)
      have hpos := Nat.factorial_pos n
      omega
    have hcard : 2≤S.card := by
      by_contra! low
      have nonempty : S.Nonempty := ⟨high.choose,high.choose_spec.1⟩
      have hcard1 : S.card=1 := by have := card_pos.mpr nonempty; omega
      obtain ⟨n,hn⟩ := card_eq_one.mp hcard1
      have hn7 := large n (hn.symm ▸ mem_singleton_self n)
      rw [hn,sum_singleton] at square
      exact factorial_not_square (by omega) square
    exact Or.inl (Or.inl (Or.inr ⟨S,large,hcard,high,ha,m,hm⟩))
  by_cases h721 : c=721
  · obtain ⟨p,hp,required⟩ := prefix721 S square h721
    exact Or.inr ⟨S,p,hpos,ha,⟨m,hm⟩,h721,hp,required,high⟩
  have positivePrefix :
      ∃ r k : ℕ,
        (r,k) ∈ ({(1,7),(3,7),(5,7),(11,7),(12,7),(27,7),(29,7),(215,10)} : Finset (ℕ × ℕ)) ∧
        (∑ n ∈ S.filter (· < k),n.factorial)=r^2 := by
    by_cases h865 : c=865
    · exact ⟨215,10,by decide,(prefix865 S square h865).trans (by decide)⟩
    simp only [mem_insert,mem_singleton] at small
    rcases small with h|h|h|h|h|h|h|h|h|h
    · exact (hzero h).elim
    · exact ⟨1,7,by decide,h.trans (by decide)⟩
    · exact ⟨3,7,by decide,h.trans (by decide)⟩
    · exact ⟨5,7,by decide,h.trans (by decide)⟩
    · exact ⟨11,7,by decide,h.trans (by decide)⟩
    · exact ⟨12,7,by decide,h.trans (by decide)⟩
    · exact (h721 h).elim
    · exact ⟨27,7,by decide,h.trans (by decide)⟩
    · exact ⟨29,7,by decide,h.trans (by decide)⟩
    · exact (h865 h).elim
  obtain ⟨r,k,kind,hprefix⟩ := positivePrefix
  obtain ⟨x,hx,tail,primes⟩ := factor_square_tail S hprefix square
  exact Or.inl (Or.inr ⟨S,r,k,x,hpos,high,kind,hprefix,ha,by rw [←hm,hx],tail,primes⟩)

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1_H2_R1
