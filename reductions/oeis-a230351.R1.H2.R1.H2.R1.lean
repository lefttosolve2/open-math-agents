import OMAReductions.R_oeis_a230351_R1_H2_R1

-- Credit: @ordinarybob

namespace OMA.R_oeis_a230351_R1_H2_R1_H2_R1

open Finset

theorem quadratic_roots {F : Type*} [Field F] {r : F} (root : 2*r^2=1) (x : F) :
    2*x^2=1 ↔ x=r ∨ x=-r := by
  have two : (2:F)≠0 := by intro h; rw [h,zero_mul] at root; exact zero_ne_one root
  constructor
  · intro h
    have same := mul_left_cancel₀ two (h.trans root.symm)
    have zero : (x-r)*(x+r)=0 := by linear_combination same
    rcases mul_eq_zero.mp zero with left | right
    · exact Or.inl (sub_eq_zero.mp left)
    · exact Or.inr (by linear_combination right)
  · rintro (rfl|rfl) <;> simpa using root

private theorem forbidden_iff {F : Type*} [Field F] [DecidableEq F] (n r x : F) (root : 2*r^2=1) :
    (x≠0 ∧ 2*x^2-1≠0 ∧ 2*(n-x)^2-1≠0) ↔ x ∉ ({0,r,-r,n+r,n-r} : Finset F) := by
  have shift1 : n-x=r ↔ x=n-r := ⟨fun h => by linear_combination -h,fun h => by linear_combination -h⟩
  have shift2 : n-x=-r ↔ x=n+r := ⟨fun h => by linear_combination -h,fun h => by linear_combination -h⟩
  simp only [ne_eq,sub_eq_zero,quadratic_roots root,shift1,shift2,Finset.mem_insert,Finset.mem_singleton]
  tauto

set_option maxHeartbeats 1500000 in
theorem forbidden_count {F : Type*} [Field F] [DecidableEq F] (n r : F) (nr : r≠0)
    (char2 : (2:F)≠0) (char3 : (3:F)≠0) :
    ({0,r,-r,n+r,n-r} : Finset F).card = if n=0 then 3 else if n=r ∨ n=-r ∨ n=2*r ∨ n=-(2*r) then 4 else 5 := by
  let base : Finset F := {0,r,-r}
  have two := mul_ne_zero char2 nr
  have three := mul_ne_zero char3 nr
  have four : (4:F)*r≠0 := by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero (mul_ne_zero char2 char2) nr
  have pm : r≠-r := fun h => two (by linear_combination h)
  have apart : n+r≠n-r := fun h => two (by linear_combination h)
  have baseSize : base.card=3 := by simp [base,nr,Ne.symm nr,pm]
  have plus : n+r∈base ↔ n=0 ∨ n=-r ∨ n=-(2*r) := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton]
    constructor <;> rintro (h|h|h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr (by linear_combination h))
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr (by linear_combination h))
  have minus : n-r∈base ↔ n=0 ∨ n=r ∨ n=2*r := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton]
    constructor <;> rintro (h|h|h)
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination h))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr (by linear_combination h))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (by linear_combination h))
  have rearrange : ({0,r,-r,n+r,n-r} : Finset F)=insert (n+r) (insert (n-r) base) := by
    ext x; simp only [base,Finset.mem_insert,Finset.mem_singleton,or_assoc,or_left_comm,or_comm]
  have count : ({0,r,-r,n+r,n-r} : Finset F).card = 3+(if n+r∈base then 0 else 1)+(if n-r∈base then 0 else 1) := by
    rw [rearrange]
    by_cases left : n+r∈base <;> by_cases right : n-r∈base <;>
      simp [apart,left,right,baseSize]
  rw [count]
  by_cases zero : n=0
  · have left := plus.mpr (Or.inl zero); have right := minus.mpr (Or.inl zero)
    rw [if_pos left,if_pos right,if_pos zero]
  · have special : (n+r∈base ∨ n-r∈base) ↔ n=r ∨ n=-r ∨ n=2*r ∨ n=-(2*r) := by
      rw [plus,minus]; simp only [zero,false_or,or_assoc,or_left_comm,or_comm]
    by_cases left : n+r∈base <;> by_cases right : n-r∈base
    · rcases (plus.mp left).resolve_left zero with first|first <;> rcases (minus.mp right).resolve_left zero with last|last
      · exact (two (by linear_combination first-last)).elim
      · exact (three (by linear_combination first-last)).elim
      · exact (three (by linear_combination first-last)).elim
      · exact (four (by linear_combination first-last)).elim
    · rw [if_pos left,if_neg right,if_neg zero,if_pos (special.mp (Or.inl left))]
    · rw [if_neg left,if_pos right,if_neg zero,if_pos (special.mp (Or.inr right))]
    · have neither : ¬(n=r ∨ n=-r ∨ n=2*r ∨ n=-(2*r)) := fun h => (special.mpr h).elim left right
      rw [if_neg left,if_neg right,if_neg zero,if_neg neither]

theorem local_count {modulus : ℕ} [Fact modulus.Prime] (big : 5 < modulus) (n r : ZMod modulus)
    (root : 2*r^2=1) :
    ((univ : Finset (ZMod modulus)).filter fun x => x≠0 ∧ 2*x^2-1≠0 ∧ 2*(n-x)^2-1≠0).card =
    modulus-(if n=0 then 3 else if n=r ∨ n=-r ∨ n=2*r ∨ n=-(2*r) then 4 else 5) := by
  have nr : r≠0 := by intro h; simp [h] at root
  have nonzero (k : ℕ) (hk : 0 < k) (lt : k < modulus) : (k : ZMod modulus)≠0 := by
    intro h; have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k modulus).mp h); omega
  have eq : (univ.filter fun x : ZMod modulus => x≠0 ∧ 2*x^2-1≠0 ∧ 2*(n-x)^2-1≠0) =
      ({0,r,-r,n+r,n-r} : Finset (ZMod modulus))ᶜ := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_compl,forbidden_iff n r x root]
  rw [eq,card_compl,ZMod.card,forbidden_count n r nr (nonzero 2 (by decide) (by omega)) (nonzero 3 (by decide) (by omega))]

theorem local_no_root {modulus : ℕ} [Fact modulus.Prime] (n : ZMod modulus)
    (absent : ¬ ∃ r : ZMod modulus, 2*r^2=1) :
    ((univ : Finset (ZMod modulus)).filter fun x => x≠0 ∧ 2*x^2-1≠0 ∧ 2*(n-x)^2-1≠0).card = modulus-1 := by
  have nonroot (x : ZMod modulus) : 2*x^2-1≠0 := fun h => absent ⟨x,sub_eq_zero.mp h⟩
  have eq : (univ.filter fun x : ZMod modulus => x≠0 ∧ 2*x^2-1≠0 ∧ 2*(n-x)^2-1≠0) = ({0} : Finset (ZMod modulus))ᶜ := by
    ext x; simp [nonroot]
  rw [eq,card_compl,ZMod.card,card_singleton]

theorem small_no_root : (¬ ∃ r : ZMod 2, 2*r^2=1) ∧ (¬ ∃ r : ZMod 3, 2*r^2=1) ∧
    (¬ ∃ r : ZMod 5, 2*r^2=1) := by decide +kernel

theorem wheel_coordinates (row : Fin 7) (col : Fin 17) :
    let residue := (119+204*row.val+154*col.val)%238
    residue%2=1 ∧ residue%7=row.val ∧ residue%17=col.val := by
  revert row col; decide +kernel

theorem wheel_roundtrip (residue : Fin 238) (odd : residue.val%2=1) :
    (119+204*(residue.val%7)+154*(residue.val%17))%238=residue.val := by
  revert residue; decide +kernel

private theorem root_dvd {modulus x r : ℕ} (hm : 1 < modulus) (pos : 0 < x)
    (residue : x%modulus=r) (root : (2*r^2)%modulus=1) : modulus ∣ 2*x^2-1 := by
  have congr := ((Nat.mod_modEq x modulus).symm.pow 2).mul_left 2
  change (2*x^2)%modulus=(2*(x%modulus)^2)%modulus at congr
  rw [residue,root] at congr
  have one : 1 ≡ 2*x^2 [MOD modulus] := by change 1%modulus=(2*x^2)%modulus; rw [Nat.mod_eq_of_lt hm,congr]
  have positive : 0 < x^2 := pow_pos pos 2
  exact (Nat.modEq_iff_dvd' (by omega)).mp one

private theorem polynomial_residues (x : ℕ) (pos : 0 < x) (notTwo : x≠2) (notThree : x≠3)
    (prime : (2*x^2-1).Prime) : x%7≠2 ∧ x%7≠5 ∧ x%17≠3 ∧ x%17≠14 := by
  have different : 2*x^2-1≠7 ∧ 2*x^2-1≠17 := by
    by_cases small : x≤3
    · interval_cases x <;> norm_num at *
    · have bound := Nat.pow_le_pow_left (by omega : 4≤x) 2
      norm_num at bound; constructor <;> omega
  have d7 : ¬ 7 ∣ 2*x^2-1 := fun d => different.1 (((prime.eq_one_or_self_of_dvd 7 d).resolve_left (by decide)).symm)
  have d17 : ¬ 17 ∣ 2*x^2-1 := fun d => different.2 (((prime.eq_one_or_self_of_dvd 17 d).resolve_left (by decide)).symm)
  exact ⟨fun h => d7 (root_dvd (by decide) pos h (by decide)),fun h => d7 (root_dvd (by decide) pos h (by decide)),
    fun h => d17 (root_dvd (by decide) pos h (by decide)),fun h => d17 (root_dvd (by decide) pos h (by decide))⟩

theorem regular_coordinates {p q n : ℕ} (hq : 0 < q) (sum : p+q=n) (prime : p.Prime)
    (left : (2*p^2-1).Prime) (right : (2*q^2-1).Prime) (regularP : p ∉ ({2,3,7,17} : Finset ℕ))
    (regularQ : q ∉ ({2,3} : Finset ℕ)) :
    ∃ block : Fin (n/238+1), ∃ row : Fin 7, ∃ col : Fin 17,
      row.val ∉ ({0,2,5,(n+2)%7,(n+5)%7} : Finset ℕ) ∧ col.val ∉ ({0,3,14,(n+3)%17,(n+14)%17} : Finset ℕ) ∧
      238*block.val+(119+204*row.val+154*col.val)%238=p := by
  have ep : p≠2 ∧ p≠3 ∧ p≠7 ∧ p≠17 := by simpa only [mem_insert,mem_singleton,not_or] using regularP
  have eq : q≠2 ∧ q≠3 := by simpa only [mem_insert,mem_singleton,not_or] using regularQ
  obtain ⟨p72,p75,p173,p1714⟩ := polynomial_residues p prime.pos ep.1 ep.2.1 left
  obtain ⟨q72,q75,q173,q1714⟩ := polynomial_residues q hq eq.1 eq.2 right
  have nz (m : ℕ) (large : 1 < m) (ne : p≠m) : p%m≠0 := by
    intro h; exact ne (((prime.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm)
  have odd : p%2=1 := by have := nz 2 (by decide) ep.1; omega
  have table7 : ∀ i j : Fin 7, i.val≠0 → i.val≠2 → i.val≠5 → j.val≠2 → j.val≠5 →
      i.val ∉ ({0,2,5,(i.val+j.val+2)%7,(i.val+j.val+5)%7} : Finset ℕ) := by decide +kernel
  have table17 : ∀ i j : Fin 17, i.val≠0 → i.val≠3 → i.val≠14 → j.val≠3 → j.val≠14 →
      i.val ∉ ({0,3,14,(i.val+j.val+3)%17,(i.val+j.val+14)%17} : Finset ℕ) := by decide +kernel
  have align (m extra : ℕ) : (p%m+q%m+extra)%m=(n+extra)%m := by
    rw [←Nat.mod_add_mod (p%m+q%m) m extra,←Nat.add_mod,Nat.mod_add_mod,sum]
  have c7 := table7 ⟨p%7,Nat.mod_lt _ (by decide)⟩ ⟨q%7,Nat.mod_lt _ (by decide)⟩
    (nz 7 (by decide) ep.2.2.1) p72 p75 q72 q75
  have c17 := table17 ⟨p%17,Nat.mod_lt _ (by decide)⟩ ⟨q%17,Nat.mod_lt _ (by decide)⟩
    (nz 17 (by decide) ep.2.2.2) p173 p1714 q173 q1714
  dsimp only at c7 c17; simp only [align] at c7 c17
  have le := Nat.div_le_div_right (c:=238) (by omega : p≤n)
  refine ⟨⟨p/238,by omega⟩,⟨p%7,Nat.mod_lt _ (by decide)⟩,⟨p%17,Nat.mod_lt _ (by decide)⟩,c7,c17,?_⟩
  dsimp only
  have re := wheel_roundtrip ⟨p%238,Nat.mod_lt _ (by decide)⟩ (by
    change p%238%2=1; rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 238),odd])
  dsimp only at re
  rw [Nat.mod_mod_of_dvd p (by decide : 7 ∣ 238),Nat.mod_mod_of_dvd p (by decide : 17 ∣ 238)] at re
  rw [re,Nat.div_add_mod]

theorem seven_count (n : ℕ) :
    ((univ : Finset (Fin 7)).filter fun row => row.val ∉ ({0,2,5,(n+2)%7,(n+5)%7} : Finset ℕ)).card =
    if n%7=0 then 4 else if n%7 ∈ ({2,3,4,5} : Finset ℕ) then 3 else 2 := by
  have table : ∀ j : Fin 7,
      ((univ : Finset (Fin 7)).filter fun row => row.val ∉ ({0,2,5,(j.val+2)%7,(j.val+5)%7} : Finset ℕ)).card =
      if j.val=0 then 4 else if j.val ∈ ({2,3,4,5} : Finset ℕ) then 3 else 2 := by decide +kernel
  simpa only [Nat.mod_add_mod] using table ⟨n%7,Nat.mod_lt _ (by decide)⟩

theorem seventeen_count (n : ℕ) :
    ((univ : Finset (Fin 17)).filter fun col => col.val ∉ ({0,3,14,(n+3)%17,(n+14)%17} : Finset ℕ)).card =
    if n%17=0 then 14 else if n%17 ∈ ({3,6,11,14} : Finset ℕ) then 13 else 12 := by
  have table : ∀ j : Fin 17,
      ((univ : Finset (Fin 17)).filter fun col => col.val ∉ ({0,3,14,(j.val+3)%17,(j.val+14)%17} : Finset ℕ)).card =
      if j.val=0 then 14 else if j.val ∈ ({3,6,11,14} : Finset ℕ) then 13 else 12 := by decide +kernel
  simpa only [Nat.mod_add_mod] using table ⟨n%17,Nat.mod_lt _ (by decide)⟩

theorem wheel_frequencies :
    let weight := fun n : ℕ => (if n%7=0 then 4 else if n%7 ∈ ({2,3,4,5} : Finset ℕ) then 3 else 2)*
      (if n%17=0 then 14 else if n%17 ∈ ({3,6,11,14} : Finset ℕ) then 13 else 12)
    let freq := fun k : ℕ => ((univ : Finset (Fin 119)).filter fun j => weight j.val=k).card
    [freq 24,freq 26,freq 28,freq 36,freq 39,freq 42,freq 48,freq 52,freq 56] = [24,8,2,48,16,4,12,4,1] := by
  decide +kernel

private theorem count_witness {α : Type*} (domain : Finset α) (value : α → ℕ) (n total : ℕ)
    (size : domain.card=total)
    (below : (domain.filter fun z => ¬ (value z < n ∧ (value z).Prime ∧ (2*(value z)^2-1).Prime ∧
      (2*(n-value z)^2-1).Prime)).card < total) :
    ∃ p q : ℕ, 0 < q ∧ p+q=n ∧ p.Prime ∧ (2*p^2-1).Prime ∧ (2*q^2-1).Prime := by
  by_contra none
  have all (z : α) (_ : z ∈ domain) : ¬ (value z < n ∧ (value z).Prime ∧
      (2*(value z)^2-1).Prime ∧ (2*(n-value z)^2-1).Prime) := by
    rintro ⟨lt,prime,left,right⟩
    exact none ⟨value z,n-value z,by omega,by omega,prime,left,right⟩
  rw [Finset.filter_true_of_mem all,size] at below
  exact (Nat.lt_irrefl _) below


private theorem prime_from_multiple {number bound multiple : ℕ} (large : 1 < number) (size : number ≤ bound^2)
    (allDiv : ∀ d : ℕ, 0 < d → d ≤ bound → d ∣ multiple) (cop : Nat.Coprime number multiple) : number.Prime := by
  by_contra composite
  have prime := Nat.minFac_prime (by omega : number≠1)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < number) composite
  have small := (Nat.le_sqrt'.mpr sq).trans (Nat.sqrt_le_sqrt size)
  have limit : number.minFac ≤ bound := by simpa using small
  have divides := Nat.dvd_gcd (Nat.minFac_dvd number) (allDiv number.minFac prime.pos limit)
  rw [cop.gcd_eq_one] at divides; exact prime.ne_one (Nat.dvd_one.mp divides)

private theorem inverse_coprime (number multiple inverse : ℕ) (eq : (inverse*(multiple%number))%number=1) :
    Nat.Coprime number multiple := by
  let common := Nat.gcd number multiple
  have dn : common ∣ number := Nat.gcd_dvd_left _ _
  have dm : common ∣ multiple := Nat.gcd_dvd_right _ _
  have rem := (Nat.dvd_mod_iff dn).mpr dm
  have product := dvd_mul_of_dvd_right rem inverse
  have one := (Nat.dvd_mod_iff dn).mpr product
  rw [eq] at one; exact Nat.dvd_one.mp one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem finite_banks :
    (∀ i : Fin 167, let p := (#[2,3,7,11,13,17,41,43,59,73,109,113,127,137,157,179,181,197,199,211,251,263,277,293,311,353,367,379,409,419,433,487,
    563,571,577,617,619,659,701,739,743,757,797,811,827,829,839,857,937,941,1009,1039,1063,1093,1103,1109,1123,1163,1301,1327,1373,1429,1439,1483,
    1511,1543,1579,1597,1607,1609,1621,1637,1721,1823,1847,1879,1973,2017,2029,2087,2099,2113,2239,2269,2297,2311,2339,2351,2381,2423,2467,2503,2579,2593,2617,2647,
    2663,2671,2719,2789,2803,2909,2939,2971,3041,3049,3079,3121,3163,3181,3203,3209,3221,3319,3457,3469,3517,3529,3557,3581,3583,3613,3767,3793,3823,3847,3863,3877,
    3917,3923,4001,4019,4021,4159,4201,4229,4259,4271,4283,4397,4409,4421,4441,4463,4483,4493,4523,4603,4721,4817,4889,4957,4969,4999,5081,5099,5107,5209,5309,5333,
    5351,5417,5449,5503,5531,5657,5821] : Array ℕ)[i.val]!; p.Prime ∧ (2*p^2-1).Prime) ∧
    (∀ i : Fin 109, let q := (#[3,18,21,56,62,91,112,140,183,245,448,542,546,602,690,721,739,867,882,910,1001,1015,1046,1154,1200,1232,1250,1282,1373,1407,1434,1445,
    1491,1495,1498,1501,1565,1589,1599,1623,1666,1715,1791,1827,1838,1845,1855,1869,1870,1905,1919,1928,1961,1966,1970,1974,2005,2008,2013,2016,2047,2051,2057,2066,
    2078,2082,2099,2100,2117,2150,2170,2188,2209,2219,2253,2254,2262,2269,2296,2351,2356,2358,2373,2384,2387,2395,2409,2430,2442,2449,2503,2526,2527,2576,2584,2614,
    2671,2678,2698,2898,2962,2996,3013,3237,3245,3377,3606,3759,3917] : Array ℕ)[i.val]!; 0 < q ∧ (2*q^2-1).Prime) := by
  let lefts : Array ℕ := #[2,3,7,11,13,17,41,43,59,73,109,113,127,137,157,179,181,197,199,211,251,263,277,293,311,353,367,379,409,419,433,487,
    563,571,577,617,619,659,701,739,743,757,797,811,827,829,839,857,937,941,1009,1039,1063,1093,1103,1109,1123,1163,1301,1327,1373,1429,1439,1483,
    1511,1543,1579,1597,1607,1609,1621,1637,1721,1823,1847,1879,1973,2017,2029,2087,2099,2113,2239,2269,2297,2311,2339,2351,2381,2423,2467,2503,2579,2593,2617,2647,
    2663,2671,2719,2789,2803,2909,2939,2971,3041,3049,3079,3121,3163,3181,3203,3209,3221,3319,3457,3469,3517,3529,3557,3581,3583,3613,3767,3793,3823,3847,3863,3877,
    3917,3923,4001,4019,4021,4159,4201,4229,4259,4271,4283,4397,4409,4421,4441,4463,4483,4493,4523,4603,4721,4817,4889,4957,4969,4999,5081,5099,5107,5209,5309,5333,
    5351,5417,5449,5503,5531,5657,5821]
  let rights : Array ℕ := #[3,18,21,56,62,91,112,140,183,245,448,542,546,602,690,721,739,867,882,910,1001,1015,1046,1154,1200,1232,1250,1282,1373,1407,1434,1445,
    1491,1495,1498,1501,1565,1589,1599,1623,1666,1715,1791,1827,1838,1845,1855,1869,1870,1905,1919,1928,1961,1966,1970,1974,2005,2008,2013,2016,2047,2051,2057,2066,
    2078,2082,2099,2100,2117,2150,2170,2188,2209,2219,2253,2254,2262,2269,2296,2351,2356,2358,2373,2384,2387,2395,2409,2430,2442,2449,2503,2526,2527,2576,2584,2614,
    2671,2678,2698,2898,2962,2996,3013,3237,3245,3377,3606,3759,3917]
  let linearInverses : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,84,80,59,81,92,98,138,110,77,40,212,134,139,99,165,173,60,211,89,27,116,172,
    460,293,369,74,518,363,72,23,197,278,750,240,439,659,762,81,294,305,288,176,176,915,733,736,33,1078,515,425,1207,887,831,652,
    1002,1445,1272,1417,241,1070,75,800,299,952,363,1022,1461,1282,890,1547,1443,787,87,1090,1815,1281,1208,1522,1423,2270,2199,1067,714,60,1788,1922,
    1164,1775,2552,1957,2149,1246,2046,2824,776,1718,1237,436,1669,547,2719,2361,2492,835,1926,1405,1379,2029,493,3480,2678,1700,2193,229,2507,1815,3334,537,
    3189,1238,1655,1716,315,2580,591,3565,3330,1974,2115,1961,3689,2040,1791,2113,710,3614,4275,1215,240,4622,1907,3255,3514,306,4300,1607,3075,4934,3004,4009,
    2014,4340,4865,5057,180,2231,3316]
  let leftInverses : Array ℕ := #[0,0,0,88,299,369,410,2276,1690,7754,17925,18526,18454,17052,11452,14024,46062,21669,4380,73760,79073,18484,91742,122799,160046,80184,14810,25008,77272,155615,305532,400730,
    581330,424527,224487,364108,492715,495392,919174,88558,179392,263009,897432,160799,1136496,960449,767325,1357417,568294,9642,418273,77592,183145,914684,1173741,1773854,1434248,759839,2107406,1778138,2586245,1370012,2094189,1698289,
    2193218,3518468,774249,2502022,4075563,229302,1167263,2390029,2263204,5231757,3775634,4435180,109660,630470,6015576,5730550,6097715,6574744,9175467,6349188,6404038,2204493,1288009,9382396,4850931,4520595,9661399,11090064,1610376,8260034,6893461,1738842,
    6687650,5782060,2691936,8663372,4912818,11300393,13618527,9456458,5187339,8080347,179575,7095332,15371370,10619129,16120132,4005260,6505482,18816928,22315476,12397482,20757495,972740,15263171,18113040,24292556,1162391,3469758,25542469,2288677,9797452,15071456,16516273,
    15453736,29280431,26552603,30064145,24723264,21310831,10136896,13423287,35895555,18275678,21644547,12380580,38216873,7471150,3967393,23399568,23358429,25929308,10934231,9195466,2067240,12814731,6703771,1063246,21437816,42375939,34916180,40603427,15214041,6815963,7538184,5316799,
    34842910,47111487,3097166,24209498,44851406,53616316,594234]
  let rightInverses : Array ℕ := #[0,91,456,345,4523,1608,20807,20191,56967,49829,1739,514512,552591,131748,610174,41624,88558,40265,556728,741300,1419554,1753695,1681886,1709850,849716,357261,1884017,2847582,2586245,2284155,1197413,3250956,
    1347363,157826,425397,116828,210007,4266872,3811405,970249,132278,4955496,6081401,2177914,737854,769577,6572508,952257,2604507,5917688,141949,7160907,3504297,3899681,3666691,4468860,7606844,1648840,2203856,7769199,6089390,301777,2437684,8166091,
    6215607,100859,6097715,5265211,5668351,1405812,7742223,8044568,6918832,7422281,3216082,3473514,5607638,6349188,8527001,9382396,1035767,5336828,9621236,9718739,6452847,2625907,4387664,3997035,465542,10259963,11090064,3551300,134295,8446838,7925673,1880471,
    5782060,4976308,8413227,11632808,5734703,14004083,6035344,12855758,9785956,3434598,16422601,13723831,15453736]
  let multiple : ℕ := 0x18b60a77514a1099f6ae2ffa117b681bf4d9fcb20ad88700ebefdc6f79815acbaa0c11298a51db8d1d95758e0a5d8d3e9a3884f3262376be80f3ef8d9f847dcaf7ebfa040fa933bc405811122acecd802bc66c4f189586e83e2dd67744a57932efc3cd5a9d2236c72a144c860153736a59c515dd80176898916ce26a87c8c62b3d07a3c55b1bfa1d79f34b6d6be7f572dea211e2312bcc57cfa1b27f329014e8047481d04fe979535af5fc33b0e2358fa49746c0550df50e8e38a10a0d5436a1ae1253df4e13d063b47f99d43a68779087a3ed45de09d0e61bb9b6854395bde382661968085b0858a473701cd509ccf487bf8827a7124a886f0470f1879b9f0a72217bdcafa7e5af52214243b5f118dfada233a22eec342f29cf53d3302f7a125aa707e775d22064f86b31edcf6a0aba0fb1e26c144f6f242095a836ed9ffe3dbfc0a53a5521a52db639d68d244a44edbd78efbdb36d8cee08f56227939764b328abe4b41934b0f7129ede4791d2c34017091be44df77321fc69bd845c316f71d3c6aea01ec5c28128f7f428f79ca0b6bfe4b8e7ffff8c5aa46ec8616cd71c36e3f62b900d76de6f3e344ed9a48ddfbfecdf39e7b24d49c685b60fbdf606053ed4416cfe5ca6a22cabcccbdf3378a4c91e6dc20575ed48abbe2e3528502eb1e6c55786273f0ed2742d77d5b42b06ba2aa6db49535e76eb6ad0b820685876a513491a65c62b1899194b66077cea303df59487bfce242db754a3a7e322902e6fb04e9f566c3447d1c6b1d204bd5d052718b4a9e9c46fc1541c93261c1f77e266dd264d8d0f371937e15acad75db5f743160a3f35fc146c6fe242f112f7493721cc0ce8e4d31e92945f56779bc748cd5232a619e16c562e071e888f5ff137f9996cb17440b7ac21ac75a2a12a7ce7c09e081f6b7e120c5a8e2626ad0c03f8d54d0a2b981f5e5c6bb84fc91594afa0cb828d02576db876ff875f6e3e72e0d9192801bf71fb6bdf3629c168ec2aaa1c32d962a3ce138d5f926b20af96fa9a8b2a4ed04f595cab3d4cefe75ea8614a57da5e160e377413cf74b177032a593bb85efdfc1ae3f39c2c4fcddea2850e5e50b4ec8a647ab8662d081e431dc6deb1b0f3effc7fcb0e2aae54d47fab8322cb2db5422889fbf9c7f5d3934fda6f817121206772e1fb25abdb36c07ee35bcf61b1bc0bdaa772c07651ed5e517b2c6f536aea3f9793967e8ff50c98c5bf4a78c49ef10fc9d1f930cf4c0d229b6e57516af0457912bd6b5f4df3e1a89dfb26c135bf9cd53afe3614447d91ad596bcb9fbec84090644991a375a232ddf554701c0a86255e03edd58b4dfe3c9c0365b05042750473c582911fd386fc7a60dd95e04232dd83e3467328894f244b5fefef0f3e8dfe08f98c33c01fb296d4f64a063025a25d1251a6a153fd42441e42bbc5ce148b4785dd448b74aa891d8c6632705331ea78ea2debe015093b571843ab405401b6089e24b3ecf2dce834925ef0ad88bcc308fd19e51b892a6d5851d8a0fd8c29320caa955df53b30b12fcfe10a35d0eee604371cdbfcc4b615db681e0466ed03224c28995fb30316724805c05b927291a17a84fbd8d4afbbcdca3f3bc7e4d21e6f580b960d652c46f81ecf06e45a45684159c263897cca7a4ee942c2e320b19cc628f59fb0663f5106c33e4020ab48945322688fcdc3eddb15e3b525bd258ca7a2e0fc617d0374f794cb21873d8a383f2643b50093d757eb5275037b900a64483f53ba6035c113e0cc9ea00cadf2198224253803ff8a66c6e9cf691dff74e7fe41f2016f9a1f32899e610529867c55096e80036e6e5590715ea60a22f0666b38b54c1c8023e4409b5ca971e581b1986b04940d41a7d40a9794b30eec25b1727a62eea6b30367f7bbcc4bc767c0283fd680b0b971233b04dfab603a19f176444b92974dfc1a1e66797e905306e7135bd361bd1e7dd5668bf0cfa99866612e84939bc26eccc26b823541a3cd2ca582908b30d2c85c99451692fb0d164b696d1303d1796855bcd2ce8f39a8859110235b0eaea11f5e80f2b9088b7f285efe19c27a9346d6b6d742c4e9be62d1f82963163542f8ce386d3db4d6e238f45bafc883c157a5209d34bae598f53f2e66e76230989ddac717743826aa000
  let pages : Array ℕ := #[0xcce3c7d6c0f418730ed656fd0b0ed388c0,0x2a637d13b11df5d994ff157461700617d3dab7b913fab93ce2634fd7397064e6985891f4380,0x3b3ae250a235c09a9bf049063e3ed8cef1c36260e7a8cafc94201719824114946390514ff104aed7560a900,0x4a63f4790fbc4c850889f8fb28b9b87fbbf2be80953991c63de9c704c3c396ac415f17cfc6bae46d445003ea602e5880518b68480,0x19bbd79bc2c569459e4d1087fc4705d6fac6876af3f6242e59390aa20ee6731c09ec001db7ba340d69c5aab597d02defbefab3e9f40,0x19b26aee2f3533b49244980aa9248070ab0cd605607c66e0b4909174d86c36407732c996fb189a2da72db685660b24ad19adad9376f9d80d1b0c37a00,0x212446a14afa8d4b1948216bf3de2e3268dc5296115421aebca779c7a4905ca44c6f3140d5462fd09a589f0d4e75b821de468198be03c619883e86b859c4c80,0xc1becf1b4cede3c093fea1a7915f4fc42d73d26039419a33d14ada1bed3c73276ee7a603ee74a5f857c9c09b59d535ec1628c4e27afe221a7a2b2849cc81100,0x1cca4326cc251fdb037672e5ee0d604e0c9a5d3b666e85198ba5742fd322a68db180bb5da80ff29e01620f37ff965bf40aaf4e38c39396243c5c6f6c42e90c4453d80,0x261d4f444e848f10cf54293ee01fb9c568406fa55f846e528ead4cf0b31b620e0eeb8c85b41190d9c2abb26246da6774df7272194a6a11c3b08ac9179022f383119888a74c0,0x33beba7d6c41fc586833ff4ed371d7815d6c1920a46e3c9b3985a51d1b7be29c1d066727b4bd91b687b4df5a1b7bc8943f7cc1bb4b487ee469bf01b5f01369ed311cf24f585a400,0x185247b83088c661966d51c73d8871e6290c7fb526034a07f8887b8a798962a76be67506504767e2cd7093439f2711b34f4ce174f1400f3101d8e4f61918c5923b16e4bbbfd40580,0xa38a6fcf49c42b075d1287c685be5ae9351febc33e4639d98563b6b6213ab45e1a3e0621daba09799a48274b55e351c261579b1939f4cabdcbec388c2255994f1ab7385dfa367b4b100,0xe2f3a73f9f3b37a8fd4f8eda33ad08f1eb485e3b313a09148df8960ecb562cb96546c57dfd4193796f2da1adee14f622f29c4a567a58d998847a3df4e79ff61d95b9ace51ae8919082b497d040,0x9d1a7aa88fdc8744f52c78d55d4f1be05b520c549650114989f71808792a615309a553975392745fe26d2e7889270616e978839757d935bc198b616bb1e1cad5c93d774b91a1b2a6e7e6080,0x74deddb0d15620554711c89a7b076901cd8c9ea44ebb352765b7d0d0fa020c0b33bb0f40ca64df7a16de8e0504916340ab8bb8c61e36ab02bb1ec986357c5b385e67058f1258c2b285eea00,0x946688c161ac9445b81c5018965fa42c26906b9dbf528dda2973d62ae1e48e5ab93c4d9b3429d54762f2a5cd2e4d19cf58c910959a6e338d0da3b0b2e5eab548ccbd517ed0a3ed75dca8d8d9587d4bb8080,0xedbe45a8d537b0d7726abd1c8dbc2e612afd660f3cd2e05be7498df9b63f31fd2098aea11c87761d2242392d1821a369d027fdf5c973f9f4f10b4c1615c4e9a707b06d5971d9b7ea5def997ea1ffd00,0x5dc4d9edce57f148414dc1e761cc0ef5c0b631c9c190578fa7c0ad3e70dcd32b78ebbaecbd63599480be3eee5a446da782e2f18c4d0f33aa2019c4764ee88e86307d376d3911dbdc18e4999dee2c40,0xd3bd7d9b3816877d7fb1ab3832f09a2029822a67eff775d68beb6fd16840521362a4892e4e037afea0d78676648e22c1771d9ec2f6be5edac5e381896f7e8eb6663261d2510d0efcba6fddba3d1cea60e0bd7780,0x176789ad42aa339ff26c98d8be2b3a1ad729a70147256011cc67c23958e307a8319fb0e0fadda00e6684b63b397539ed070be876cf882fa045456b56fff767d8df765c4eb08444812ba3d1a5915a39ba42b800,0x8f3c6cde5746ce194e89a1559137cbae9a1219447303d09d7d4919ea507b6a79dd0f9d16de12e6662a33ceceeda235428e959c0f352bbde1e699a82593bc2abeb673c6b85db79e36aab5d54f8d3ebc6fcaca080,0x2b3ca6007d9219d2e826d585951c01bfb97c55f80b166caf878504ebc5c0987c8eadd5906be61c141a9530d31375ff1c0389cb63ea069af1d00bc4f91147c902666d788f9f1a520a1ddbf315a243dac2b6ee2c0,0x4f4d1f52493b88f7400f4f3d3fcd8260f38b2327b05aaf3b2c1ba8f9e96fb0502805436ccc20f38e25114fdc44e2f3e874181898dfe6dc9897f2f99777098c1939486136fbfbc8befcb45d4b71c089e01bd8c75e39cb00,0x56e94b96c909dbba649dc3e4e57e941bc98143bddd73cc1bcf38bd5b5624d800226ba07bf7aa84452429b093edd7e54e60990d2d4c6a21f441862db3ee4dafb77a66c1bedd89d7d61973dfc8274298048e0b80,0x42a815e81e5df07c5dfffa539e638e56b6dc65110ece1cae9d158ea44a6a32d8b4b9b8e8ad3fd3cdd8b24b5a53922a8793dafda97b441e4df1f351ac058c46f13f617d7f6b70d4a91266064f479a84f7c8b8eb855695ea00,0xd859be1815e1feb7f75fa184b881abc208fe66455d2d0dd4a72d527d807627af86e4a7457a840622200b48d39414739db8993a39f0c04b56be0840447885b345687e4926499a56f7307b98dac63980702e9d26466804780,0x85de39ef2aa960115120c6165b727b284cfbfcab4ff999b90f7fbaffd043ed57d73ac43bb9b220686fd2919d10bf4395686d65f673c8ce12682705a34692fb73b2a58ad137f07aeb7173e1e7b844679459f962210e1867fc0,0x419238f22ceb653c8b0e2635754713154dd7bbc6bab5df4e36029ff8cf65f845fb75760a308e1003b257a275f401c167b7c34cfefa8ede6e4eaafe42fc11c55df4b7bb03156b1652622999f598d7aca355c87034e37d097700,0x1bd469caa4a3db9ba8e1e3cd87c6cd1c20c51c37742e263e0d863c6a998d16f33d75c7d9ec53602f4e9692a718ce3058be0e98a65833f6b19bdab67a10381d73d1b2b25797387b231b4fe0a4de90ff03b60a1d96bcb45228c80,0x1fdb5544f05ce7cb45f9c406c22d1337701917df921e759d31992fa2dba4132bb0b03d75ea689359116a4c534fc0e4a3cbbf9de0cde0b5323bb7c79a2eb353abef796b8333147ecce27cfb34a0259d3db3f3c809e5e9d60923400,0xcb9f927393775b35a6b54775c8c336297f302e6f9762b25ef1a2f1c975357efc5d2905e105a6a70da161f93f33841b79dba0839955f17d978e1eb2e847beeaa3be45b676f29b30cfda7641d2851157059be01bb5ceabdd380,
    0x18ddcb6a6fbec7b20329873e7c3a2f80b64f57a6977afec3865235321a632b1704a6ee8d8c9173d99e99e31a957b9881e9a3c9a7eb2eb4fb4ccaf88930621dccae162366afda0716dacfc9345b94d6f362a872c08661845f84fd40,0xf53851c1c733d594d4dc226485ffe9f269e272aed3eb57b413c0ad673692efd7f3d61a7e3f98330bdf654a1108a95b97eeb864063802f3b694bceca1975155a75a00cff35c17c88a2e7f2ce519b0c2675ef94709200d083120d8549b00,0x206dff61f873aa31720ca222dcc94ffdc2d8b926e0e9b5d39ba3cdf2db1a0cada338507682ff843eef8779b46c85820f39488acaecae079cee3065e52f19d601d3d1a9150c4e63aaea5a1871182a74c42f12ce7a53f1147cffe80,0x2ae29813eedf6740dd584b9ca95e3c5c0c4d3df062c1156e0f41309080f2e075cd11b7cad67cbab17c28f7ddd9b2e10cc107896dd441bf7df94828f3e1c7b37e460c12eec820e939a799004ad0241c6ad93c4ace3bfad2e290c41796200,0x7edd5056bad5cfdd2f42eec783234cf01241fbd3cd2f1b2070fb3019c53a5e9455921974d10019c7453934edb387336aaad64712843d138ffed5aea12c7b60be49362437a4dd9e34ed3666125fa6325056975c4758cc41f13185c32eb940,0x1acb77e112e707d1eaa6eb460102174b2ae79512b43ab1a916333d0805a8bef9dfaaaa219147a00d24c1dd9d9dc1cffd914176020f145c08aa15b069ec1ddea203b92f50240a2a1493adb6689347a5dba6a17007dc888b8f353ee8ed380,0x5461c4510d702e49b1bbcef2d4e783a1a61c6fc2289fceaa167e98e57140edab78b5dc8bbcef01e72605cd60461dbfa5499e6fe4e2b4a65c745e021ce88ec0e6938b3ad21b7c735d058f448b765637e251d11cbca81890ddb388f194a4f100,0x675a732443106ae4ec80ef751da5acca82bb1f349388f7f7a5668e00d52cc13b0cb4e8bab5d3a0aaaeaee77137a03955f3d0a7ad50d68b498b518f6cfa2022770f606de7859314bbf24e78026fbe137cb7fd12864b8d9ae449e9b9aadf80,0x2d35720648f3a2a060158f395ae9284c7ccda910d8843528facf4aa8f2dfb6c1754bda4707742a729288efc0d6d408439a692a5e349fd60dfff7b0c96d613870fbd6cb0fbacaa0702aa6e6c8a535a6d81b6eed78a25b2f1bec9759b51000,0x171c6c8e191bf8e97529acf8380de42e6f8835ea869a7a88b01986bb7dddb1e003a662ad66ae997d277ccf36626ad0bd55941a4669eeefd81eb3564be58bb99cd16a07a7823bbd529d3ef8710b6ec11003e777ae9903dbe2b88cab2927e3b9c0,0x7475e4c0cc779551bda4c1b15dde76a715109487df706e90b270f7c95efc66484a7074f5f8270d235a718b0fce023e0299121f80558e37d821341438c09756ce95105b4077734cf1c40cd0ec1cc5390234f93ec86560e6df72ca5b94c2b7563c380,0x52da39bac5b9cfbe0dde6543e64975da23e6085527a601bf5e6653f6ba13c357d57d76feae6cb5bcb38168b9a0f647da1f144d16887c62ada9bbfcd43a9e3646d7ca290b8d9069699ad37ce035269f62cf88f1b8c486cef0f247df0c07ae5300,0x12ac81394234a3924d78475ea834c78316fe225f6e5989350cc9cfaf1e98aed7a986cc8f5a6a08ba9bc01144475d9e82dd456d47d8d681ada15efe2f9d19a80dfa7331b870348b590060d4e9bd8fbc8078751a1767dd5c97bd4945bf78a33f75f80,0x22cdf9bbbee65ae9d199b838d98a8b04c07510e320d74fbe7d9eba75691abe946a2d32506472cdb6dba4b9ea0813de82bc24a12e9d08c7c543d5aa471fde846d7550e09348c481cd43a588ba7a9c9ff8394a5ecb3ea1564985a389cd4aa9681a40,0x58524693d4143a6f4da51daba3e98f54e81f1b0fd431dde9bdcabe517de76178a0a6f1b3181c3c7247a88ad4219064f8646714ce2f9262d16724a08c64be7c098b776aaf085242745a66e4ad8aa40ccb7aa34d0c7c77c837417694abcb4daa00,0x3e189d985d85a8bbd21b1b7c017470bdca0bcd87d34d7c2991d7b1008fc22c0ac2f6ca63b197adbc82f4039be89ab681664b53c39fc7d5ad5373216fe3b12c93c22e7ceeee602047eb08964bdb002b4d72e3c7262b2bcdf167f3376a96b9bcf4ade012680,0x4ae8bc08651c286b999b1fa0f5c36541a85f2e420f9851e605a92bc594113be6ea301222c8af88899c7cd64e9648c6b404bca2074f4bb0155e7561135368c8f616261c0ed272519268b4cee2e7e3cdd574d23a363b83c37c5d5ac5a069d00,0x2a5cac5f6e7ce411bc8bc5eb1fa40785e7a96f6052c6ae8a577ae55b3167625960087dee22c8d6e84b43392da94820903af8643bd5e92d85e4062710a62bbc8011242e278c39df4936abf542b43efdf689e8d36b30b6155ab696f5bd6d3506916f678b780,0x6f039602c955fb9a2d57de1259a69c1c8a84e57baf05c9dc5894e4c37970005334170671ec1cfa8abc8b9aa0197cb181e427871ae73a8bdb9f2551c3d206f520f648132304c4e02511c8eee36dc28185721a0bc6b0dbb49b35fb873464499ee30ac79de40,0x31246431ab5a0a38408d78cb4ee3519ac37ffe166e1e12804c5c68438db6d1ce655b78d5a9edd1419f1cf9a2bc5df8e3cdab6d8126a5af8636dafaff32324c27cd6f5a813186cc87f4a44f20e58f2321116ec3aa04b06384e2e516985d927e2916fc00,0x11ef05b66f7606bc27526723d8fa89e6e7f37fcaae5e8ee4bfb35bf2a4ec423661a29443e00a48da7e6619b5c8dcc464241a3ae4fc6cd55350bc084c3623fcbc26abde32195c3abb8a4aca23b71196b6c41712ca78623bf975182ebc521d579b098f53d780,0x16e2a33dc9965c8a15c280d17b3df7a90849dd87d664213da9e03cd54ececc6b7f8accaff18fb14c0f21dcfe563eafdde6fe2d52d367429e875638d5d7e65932dc8b8bb114862cb8d33fc831e86cdceb9b607a492c23088f2bd9529ac1840d8132d66500,0x56c759575c94ab5c4c205cbaa1970d993c228379543d6235ed97961f4ffd7cf74948be1a8e547066519ef37ccec933dfc1d5a12bcbe202b08e5ac94d38827d7d93b6b6feb3e19ddcc245568fa8dca9dfbf6a351b94b22c0c1b9947ef44e232325a8e40,0xb0c10bafa8445bcbfbedb6bc010cde528427892a4894cd1e20c03837e032cbdfffdbb2da013713a2deb533685151e366da273168eae04c96e76286c5a7cc358de8d8bf362ceda22990a354eaea0e62f2a57aa27221e9f96fc76d58bd926e43b2f2ce724196080,0x38d76f46d6128755df49826577868d0a1bffa4807d735045b10191c4928a28b9da560ea9f3a2f288694bdc28d557e67f6013fad1fc558c4d15fb75c3ed789cb09cd18e0b3282ae697e0f969281178cf09708fcaceb41569d4602761716678184e600,0x926f6d5a0cf3913b278f81328fbc35fc23cc9a5f96001f0127a4611e0ae1c7015fb99819424f62a76e2af32f35f2ba0573043e7b8ea30b7fe02b77239b1349b4e023edf5f3ce32d9ac793a6da52b24223550827957470432cebb3a1385a58d643d1aafcf3e980,0x724f1042d057e7bdd0a8c2a62503515ffc9e861d85980f1e3b2c7de3657e59115973ab99f10de89908b95be45e95076589723b5c0dbad79e9414d3bf8b60e2d9fce3758141d5bf3ecbec8e328e17a620a79ee5cdb61bc59c693bf3ad8248a6faa7ede8964b00,0x8a76a6b266a75a29595c513aeb566e8c1c348dfa8efb99c1cf478b2cb7b386c33af916ae5a3ee9593a8dadaae1de3d0fadbcb538404602a66483f60ce928f4cedcaf1f146696fb676f8283960815105cb284a1b53e20a96c77a78d92c0e23ee89a14519bcd1bc0,0x74c25078c72b13d8c9f87b814b19941b178c4d35f63eb73ac6432aa32885e7a58d697c5f4d88c0e2f82548eef52ac14b5c393b29181d4e8b76425c78b090437d4359f9f7b463ea41e38007f4ab3ef34a794d1db0ba75b8e3e036e6c0144cc86ebc78e46c6b80,0x3c129e236fa4b5f412e1b7f132775bf830fe12d67376c98223242252ce1b4cf41ce6b76fae677f1f01fc0b63c0368c9309a84f821c9a221eec6b15a304b306d3aeb69de772e914daf7dc8221efed548c00792cfeb35e479534337862a97d237616a890dd9fc74800,0x1002e671f7f992030c0e7ec2023bc32151a5e0c315135313e868452771890033dfea351d6787c9d8661c57de6e8ee067701bf10249473cf2f410fdaeb685f68e876a123d689a13440d6b8f96200dd9c6b38410e408d0b328e3d8495f74a3193bb43f171f6cc80,0x77650ba5a204f84d8061c32c7b1b07225bb5959d6dd8f3ab8fe850e9e64388cdff95a0d61c6b55decc209cd39b4ebc5830281af926c82ddcd02cc52082933e6ad2c562085b0d656156c06068ff0748916809b779ae951ee88446da9040ff0be4ad418260e0700,
    0x41515a66f4dc367057cb88e0475d4543700e8f381885d1f998d2b9743082e7b973ebbdac2d6cb4966021de8118dd8ea1ad9609071f1693f6d26fed874d69827612466e3b582106bbd8b14a7c96d0d245fbae4cf109d79a691f8315116dcd9f7a03302696c0,0x218151aa525685b3d7d0d3ef95456411633c328b5e40737114e7d6d9002e89b3fbb95c45856a9ae60eadb3525b9e36b12c4b08ace5e124e078c892093a6c484c284a11e0a8da9698da6269789837fa9b1fd0969f08d15ab93645fabd673a61ccb12272f2a73aab3662380,0xf37c7efd85ea07f06a8bd681276397338299e838af53643426d1856723e3ce0ef2c847f6449ea0bffcbdd2bcfdc5c654727646e1d2dbfa48e94dfc252a5579f231790edbf325c8ade5a263cca17c26a51cd79815f541d0df81919c6e7d45e54d4e80f7dacfe00,0x1abea744508caf22b6fe88acc278e662168fdae302c53447428816b72423f9f515cdb3addb9640e6f9fc7d039f2079ecfee02786491f96c9de6ef33eae43cecf18536afbb797e4189131e471097ea7f0d5688c624505172db1188e14cbb57f8690eaf1027efba5ac80,0x1c8a7aef482dc40b70edc19880892fd8f6d728b76bb437be57be5bba3d9a55edf426e3c9365ab299017270dff770cc040a46ef7282042998cdedede6ff505e437396d74edabf5143b14efdf936dc2b1b4ee1f75ab40cfec9ab99f22f172f85168703f0e2c2c4127440,0x26ceba0a1ee808e00fd7e27dffe6186784c492567c29daade152a886286d7c910c7eb4e94cb73316ff9983018b2638a85bfac5e3ca70e2f97343a162177281c802a1fc795579d66887c5e7d765395acd34df47979d730c8e71a200b1fefb1f8223bc6356171764133700,0x105627b62f4e7b5e8e9175cd9f79960c60108aadd81e5caf0ebf0ddf9841f40cf29c5e43c46d3ab8ba2e01fbe5891a41cbde8f758c1d5da49a3a2e7f40ed93390997095ec0e789a3b458951d6565a46faf4433963e0076493c719adfc0a6dd435ae03e4a1aa054e780,0x3ddb534e9c2b6831ed8a8c92b9ebd787a64b2e7a4c3f65c962cd5d04128581c5d2a8750d70ebb5b3dc1b9e39db4eb40d62ada5dda466d4bba30d582fedbd1e58fcb1487e611d398b2ea2cd9792eeee9f45d5e5cec356a967869dc7d6a6d7391efa1b0de0c6ca8fc00,0x118af3e783fc5220c8d5975ab197d2297728cef5933e7144a60b75117245d3c811802f56bb5e8337dee9b697130a42beefffc4015936ebf1b6d53d81c662f18e3fe0e98bd3b646f4788b10693f5f80c0abfddfba91d1d0a85426a6e4fb776bae49dcf176153e3f6541d80,0xca8154b6fb99e12b5ae255939067c8339a334a67e44554c0d2ba7efc635deda1a365de1985384a2e1a734fddd61bde42ace27ed6ae452e7d4db5afe8532160acb4ed5cd3b98047d1039f3c6902e8e4e1233bae081f106680d4300c977978c4d126ceed1c83121c0,0x5585bc03b94c5f956bcaada1b55142b5c19234d6364eac9bb1320f0e763426299cfb5af3d9c7ae7fbef91d3b9a9893145d5dcf9758c777653e7d22cd80348fbbb52dc8570c79ddd23cc960da98d27c1f7ee34a5ae9f3a3dcb63f5fda07f16638fdfba74cb24ac45d8ce84728b00,0x6de9eecc344ae02616808c21db929036c6004d0568672e0c3f5fed293e91f68f09a4917564552410879b9b2604a89dde07b5029a889c57d3a5d3207d1f16e10df0225ddcbcd81ae268fe5991fe8f60ab5e94e956fa9366ceef1191cee6c561cb902526802a1b880,0x6a535e6c185a5516a7e9ac5942ae9f211284d8bbde251e9099ba41c1b7203402c712b26726e2484139d9bd4632097a09427433607b98881f740dea7355b9b49d724e76a99e536fca85eb5f3556f10de30720111a6bcbd0bf5a46dc4ff37d2b8b33e2d1faacb0bd8b2d76e00,0x1fc4497ce5099af5dd097c4bc3077cd743912a0f60668606d46b185e886d962caf333ac392d9db0bc77a151d391fc15f56dcfae7ff85ba15a2ce9c15933fce3717e11c0db87c268627879c19c555bf546f00a6445b8e15b1fd1822e99f1bd538fb07840167143e1fba11ef040,0x37a486d6518b097318a20d5fe8f50d038e02ba8b37a8d8ef389640eb5cea220aaec4a269dae837e02b448d1c04d30d5a0d2a70cf4abfa35b4b92b80134e615d324503087abfc67c7f2dd3f4847ce791f2293a423df19ee7646ee92670b835076ce12792d8b04ab5f8b80,0x46ea3e1dc0e3012d54d2dab0f5110caedcdf29d29684d32cae2a481b29d26a24704ef538c81b2ecd1a1c4b72bc2376334d3b5d3dad0ca5223643d25e3d1fe9f08bb44d79ba5de3a1d3e5c98e687410f21e52791e67845604eddadfed1240191772883903bcc5c8d05f100,0x3988d7407f410c9c86253c6cf07da92e04a488545fbcd7f400d61f30bdbc3ddd4ce1f7121171b6c4f54852a7c734753ef47a873beaa34421b242865ba5261c7604eef10ac2b9976f89d3e261242f9b36b2219ad5201035574c7b3ac473feea205bf39fc1103f95326f20a80,0x30e03ad632839c73a626dc4450015e7ef5d9f2deb909abfbb33a56481de3461831df0c2fa90d3c1f18564b12b989ae697d1026b881a0c931695c2f21bf600388e779e7e6f944eed7c33629ccc75d62404baea3a546ab14b6c554464d358663df681e652274d8b5e3e4312e6000,0x1ce5026329e51f82e30b9da6d1ac79263b18ad4c85a5d8640b9c7b24e1918e1cf196d2b6321172e43222ed33b3ed3f9e588c3319ea9eb1b7548e20c4d4022c7775141ebb0b58696aa4e6a94daf88d6507c4e84f831507878d818c024fc706d0d55a4f11db468b45bd00b6c0,0x1e2c496dc92effd0290a3c32f3280c245702d7e512e20808519d2a5356549df7c3538893e35758cb5ad66413b134cf30e35581dd468727b97e35caebf7599ab8d94329ccaa15a0c982b733801f398724dac4a30245392d5fdd245268debc4280469250a04a1131c3bd1580,0x60c4e66ecc5437304ce08b9f57a9a13fe00a414c8a1fc425f13b3623b5488be5e95ea5fbde8e2cf635c66a3b97d00389e578023c71c4505c83124ba8346cc45ed9f57efcabb992dbc6e09bc1228d3026e9167a7e4755a797b351c7ecfb60e2b989f038d51c9bca7dab7429124d00]
  have pageCheck : ∀ row : Fin 85, multiple%(pages[row.val]!)=0 := by
    dsimp only [multiple,pages]; decide +kernel
  have within (row : Fin 85) : ∀ col : Fin 100, pages[row.val]!%(100*row.val+col.val+1)=0 := by
    fin_cases row <;> dsimp only [pages] <;> decide +kernel
  have allDiv (d : ℕ) (pos : 0 < d) (small : d ≤ 8500) : d ∣ multiple := by
    let row : Fin 85 := ⟨(d-1)/100,by omega⟩
    have rem := within row ⟨(d-1)%100,Nat.mod_lt _ (by decide)⟩
    change (pages[row.val]!)%(100*((d-1)/100)+(d-1)%100+1)=0 at rem
    rw [Nat.div_add_mod,Nat.sub_add_cancel (by omega : 1≤d)] at rem
    exact (Nat.dvd_of_mod_eq_zero rem).trans (Nat.dvd_of_mod_eq_zero (pageCheck row))
  have smallDiv (d : ℕ) (pos : 0 < d) (small : d ≤ 100) : d ∣ pages[0]! := by
    have rem := within 0 ⟨d-1,by omega⟩
    change pages[0]!%(100*0+(d-1)+1)=0 at rem
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_add_cancel (by omega : 1≤d),Nat.dvd_iff_mod_eq_zero] using rem
  let checked := fun z inverse : ℕ => if z ≤ 100 then z.Prime else if z ≤ 10000 then
    (inverse*((pages[0]!)%z))%z=1 else z ≤ 8500^2 ∧ (inverse*(multiple%z))%z=1
  have sound (z inverse : ℕ) (ok : checked z inverse) : z.Prime := by
    dsimp only [checked] at ok
    split at ok
    · exact ok
    · split at ok
      · exact prime_from_multiple (by omega) (by omega) smallDiv (inverse_coprime _ _ _ ok)
      · exact prime_from_multiple (by omega) ok.1 allDiv (inverse_coprime _ _ _ ok.2)
  have leftTest : ∀ i : Fin 167, let p := lefts[i.val]!; checked p linearInverses[i.val]! ∧ checked (2*p^2-1) leftInverses[i.val]! := by
    dsimp only [lefts,linearInverses,leftInverses,checked,multiple,pages]; decide +kernel
  have rightTest : ∀ i : Fin 109, let q := rights[i.val]!; 0 < q ∧ checked (2*q^2-1) rightInverses[i.val]! := by
    dsimp only [rights,rightInverses,checked,multiple,pages]; decide +kernel
  constructor
  · intro i; exact ⟨sound _ _ (leftTest i).1,sound _ _ (leftTest i).2⟩
  · intro i; exact ⟨(rightTest i).1,sound _ _ (rightTest i).2⟩













set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem verified_window (n : ℕ) (lo : 2001 ≤ n) (hi : n ≤ 6000) :
    ∃ p q : ℕ, 0 < q ∧ p+q=n ∧ p.Prime ∧ (2*p^2-1).Prime ∧ (2*q^2-1).Prime := by
  let lefts : Array ℕ := #[2,3,7,11,13,17,41,43,59,73,109,113,127,137,157,179,181,197,199,211,251,263,277,293,311,353,367,379,409,419,433,487,
    563,571,577,617,619,659,701,739,743,757,797,811,827,829,839,857,937,941,1009,1039,1063,1093,1103,1109,1123,1163,1301,1327,1373,1429,1439,1483,
    1511,1543,1579,1597,1607,1609,1621,1637,1721,1823,1847,1879,1973,2017,2029,2087,2099,2113,2239,2269,2297,2311,2339,2351,2381,2423,2467,2503,2579,2593,2617,2647,
    2663,2671,2719,2789,2803,2909,2939,2971,3041,3049,3079,3121,3163,3181,3203,3209,3221,3319,3457,3469,3517,3529,3557,3581,3583,3613,3767,3793,3823,3847,3863,3877,
    3917,3923,4001,4019,4021,4159,4201,4229,4259,4271,4283,4397,4409,4421,4441,4463,4483,4493,4523,4603,4721,4817,4889,4957,4969,4999,5081,5099,5107,5209,5309,5333,
    5351,5417,5449,5503,5531,5657,5821]
  let rights : Array ℕ := #[3,18,21,56,62,91,112,140,183,245,448,542,546,602,690,721,739,867,882,910,1001,1015,1046,1154,1200,1232,1250,1282,1373,1407,1434,1445,
    1491,1495,1498,1501,1565,1589,1599,1623,1666,1715,1791,1827,1838,1845,1855,1869,1870,1905,1919,1928,1961,1966,1970,1974,2005,2008,2013,2016,2047,2051,2057,2066,
    2078,2082,2099,2100,2117,2150,2170,2188,2209,2219,2253,2254,2262,2269,2296,2351,2356,2358,2373,2384,2387,2395,2409,2430,2442,2449,2503,2526,2527,2576,2584,2614,
    2671,2678,2698,2898,2962,2996,3013,3237,3245,3377,3606,3759,3917]
  let tickets : Array (Array ℕ) := #[#[8526,8690,3226,8691,5043,7862,9352,9353,8858,9519,9520,9354,9025,8193,9521,9355,9192,9356,9522,9688,9523,9357,9855,9689,9524,9690,9856,8360,9026,9691,2232,8195,
    9193,8693,7365,7698,7366,7200,8860,3391,8528,8196,9027,7533,1737,9358,9194,9359,9525,10021,9526,7699,10187,9692,8529,9693,9859,10189,10354,10355,4385,10190,2398,9360],
    #[8530,7866,9527,10357,10522,10358,4221,9694,10523,10359,9861,8364,10524,9361,10525,7868,9528,6873,9195,10855,10856,9695,9196,10026,10857,10027,10692,10193,10858,10194,10859,7535,
    9030,10360,10860,10361,9197,11189,11190,8201,246,10028,10527,5379,10528,10195,9198,5546,11193,9362,7370,10362,9529,9363,2399,10029,9530,9696,10861,10196,10862,9697,9032,11359],
    #[9864,10363,9199,9364,8037,11361,9531,6045,4056,7205,10530,9698,10863,9365,11196,7039,9532,7871,8867,7705,9033,9699,9034,11523,9200,5548,10864,10030,11525,8701,11197,10197,
    11526,9366,11527,10198,9533,10364,9035,8204,9036,9700,9202,11690,9203,10032,10531,6380,11692,10199,10532,7873,11693,8205,11694,9367,9204,9368,9534,10200,9535,11857,10865,9701],
    #[10533,9702,10866,5549,9869,8206,11860,6547,11861,9369,10534,9370,9536,7208,9537,10201,10867,9703,11696,9704,11697,10368,9871,9371,7375,1579,9538,12027,9038,12028,10535,9705,
    9205,12029,11201,10036,11698,10202,11864,10203,9039,5384,10702,10369,9206,10370,10869,6548,4225,6549,11699,10037,10536,10038,10537,10204,8043,10205,9207,12031,1250,10371,12358,9372],
    #[11203,10039,9539,12197,10870,10206,10871,9706,10539,12362,9208,9373,12694,12363,9540,8708,12695,7711,12696,9707,10540,12199,10872,11038,10873,9374,11701,8210,9541,8376,11536,5386,
    4393,9708,5057,12200,10874,12364,8543,12365,11702,9375,13027,6384,9542,10207,12698,6051,12699,9709,11703,10374,13030,10041,11208,12366,13031,10208,11869,9376,10541,12034,9543,10375],
    #[12700,12035,9043,9710,11870,12367,9210,10209,10542,5390,11539,12202,10875,10376,12701,12036,9044,8213,13033,10043,9211,7713,10543,10210,10876,12037,11540,5391,11705,10377,11706,5558,
    9212,13194,13034,12204,8047,9377,10877,13527,9544,10211,11210,13197,13529,9711,11707,10378,11708,8712,12702,9378,13365,3400,9545,12205,10545,2903,9046,9712,11709,5225,9213,9379],
    #[11874,13861,9546,12039,9047,12040,13863,9713,10879,8714,13864,6388,13865,12206,11876,10045,13866,14197,9048,10212,13036,12041,9215,12042,13037,10379,14362,14363,11544,9380,13368,14364,
    9547,10213,10546,14365,11710,9714,13038,9381,13867,14367,9548,5392,13369,10214,13536,9715,10547,12374,10880,10381,14531,9382,11877,7882,9549,5894,13869,14696,10548,9716,11712,8715],
    #[10881,14368,11878,14369,13040,14203,7383,10048,13870,6887,12709,10215,10882,6559,11713,12377,11879,10382,13537,14370,13371,10216,13538,12045,12711,7718,10549,10383,13042,13205,11216,10050,
    11714,14371,13372,10217,10550,12046,8051,7885,3239,10384,10883,9383,13871,1421,9550,12213,13872,3570,10551,9717,10884,12047,11548,14205,15030,15031,13045,14206,11217,15032,13873,12214],
    #[12712,15033,10885,15034,11549,14372,11218,12048,13874,14373,11715,8716,12713,3571,4067,7886,11550,5395,3243,8717,9050,10051,13375,14374,9217,10218,12714,15368,13875,1587,8885,10385,
    9218,14375,9052,13210,11717,13211,9219,14209,10552,5396,11883,7720,13545,5563,13047,6561,1751,12049,13876,12382,13877,14376,11884,9384,10886,7887,9551,12216,12716,14210,2247,9385],
    #[7387,8719,9552,8720,13878,9386,13879,9719,9553,12217,9053,14377,11719,9720,9220,14212,9221,5398,13880,1590,11885,12218,14710,5399,15703,13213,11720,5566,4235,14379,11886,14380,
    13547,10052,14545,15040,8056,10219,12717,15041,15537,12052,15538,10386,11887,9387,14712,9388,9554,7890,9555,10387,10553,9721,15870,9722,9222,10388,13881,15374,10554,12220,14713,15043],
    #[12719,12054,10555,13216,10887,14215,13882,8223,13051,14049,13550,12221,10888,5401,15871,7226,11721,14216,10889,14382,13883,8722,13052,9389,7392,10056,9556,10222,13551,10223,9056,9723,
    15873,10389,9223,10390,13884,16034,4403,7892,12721,15045,10556,15046,10557,14384,15874,14218,15542,2912,16203,6399,14716,7728,13885,12055,15709,7894,10890,8723,10891,14385,15543,8724],
    #[13054,9390,2415,7895,9557,10224,13552,7729,9224,9724,13055,10391,9225,8725,11225,14386,11556,6402,15875,15381,10558,7896,9059,7062,13056,13220,9226,8227,11722,8228,13387,3579,
    13886,15383,8560,12389,10892,14886,4073,9391,1754,6569,9558,9392,12723,2583,9559,9725,14720,15050,15546,9726,15547,10392,11890,13221,4406,9393,13888,7229,9560,15051,10559,7230],
    #[11559,9727,9227,12056,15548,14222,15549,14388,13556,15384,7397,12057,9061,12223,10893,13223,9228,12058,11725,14389,11726,10226,13557,5402,13889,10227,15881,10393,9062,16044,9063,10394,
    9229,9394,9230,10061,9561,7897,11893,10228,10561,9728,15882,4738,9231,10395,16212,9395,13891,14390,9562,15387,10894,5570,10562,9729,10895,12059,9065,14391,11727,12392,9232,9396],
    #[12725,9397,9563,12226,9564,12227,10896,9730,2253,9731,11229,9398,13558,8232,9565,10229,14558,16047,11561,9732,15553,10396,9899,15055,11230,10063,13058,8399,14725,9399,10563,5404,
    9566,7232,13059,10397,15554,9733,13892,12394,13060,10064,14726,10065,10564,10231,10897,10232,12728,15057,3249,10398,2090,10399,15555,12895,11895,10233,15887,1598,10898,15390,10566,10400],
    #[11231,8732,2255,7069,7400,8733,8899,10067,10567,15391,9066,10234,10899,12062,10900,15058,11730,10401,9234,1600,14560,7734,13392,5405,10901,15059,10568,5572,15889,11066,11731,13227,
    13560,5406,11897,7901,13394,5573,13561,15060,8567,11068,10902,5907,7402,9400,15557,8234,9567,9401,13893,12063,9568,9734,15724,12064,9901,9735,13894,11069,11236,12230,2421,15394],
    #[13895,12231,12730,7737,16701,12065,11732,13228,16702,8734,4414,14394,13395,5407,13562,12232,13563,7904,9068,14395,11733,8402,9235,10068,11899,14396,2422,10235,11569,15061,8569,10236,
    15892,10402,15560,12398,11734,10403,11735,8735,13896,5408,10569,4910,12732,12066,10570,8237,11736,12399,16544,14230,9236,9402,11901,12233,9569,7739,10903,12067,8570,9736,10904,8736],
    #[9903,14397,11737,14398,8903,12234,8571,7906,9070,5409,13065,12068,9237,12069,13066,11071,11238,8406,13898,9403,11904,12235,9570,12070,14565,12400,8573,9737,13067,8737,9904,10070,
    13398,12237,12734,10237,14732,6575,9071,8738,1764,10404,9238,9404,8905,5410,9571,17042,9072,15063,10571,9738,9239,2758,9073,15064,12569,12403,9240,8740,13899,10071,11571,5411],
    #[12736,10238,10905,12404,9074,13233,13399,10405,9241,9405,13400,5413,9572,5579,15231,15398,10572,9739,11738,9406,11239,14400,9573,5414,13401,9407,13568,9740,9574,7073,12739,10406,
    10906,9741,13900,8741,11905,17045,13901,9408,10573,14068,9575,5582,9075,14234,13072,9742,9242,14235,15563,10073,13902,6411,14734,10240,10907,12072,15564,14401,3255,10407,3089,14402],
    #[13073,10241,13569,10075,2428,16063,10574,10408,15732,15067,11241,7074,7407,10409,13403,9409,10575,10076,9576,7574,4084,10243,10908,9743,15897,13237,11740,10410,13903,7741,13404,1605,
    10909,15401,13572,14902,10577,12406,10910,14237,15566,12407,13904,7908,11907,14071,12740,7241,15733,6579,12741,15068,10911,14404,3257,13240,11741,10077,13905,5416,13906,10244,13574,5583],
    #[4085,12074,2265,10411,3258,14239,13907,14240,16721,14074,11908,12241,10578,6581,15900,8242,11742,14241,15568,14406,13075,14407,17201,17202,13908,15069,11576,17203,10912,15070,16887,14408,
    3259,17205,11909,14242,11577,17206,8576,7242,14573,12242,11578,15071,3260,8742,11743,17054,2267,14409,7409,5250,14740,15404,9076,12076,11744,7077,9243,17055,15569,17207,11745,17208],
    #[11910,12243,2431,15405,15736,1607,4087,8743,16890,16068,11911,12409,11746,7744,13575,17209,9077,7910,13576,15072,9244,12077,6751,17376,13076,9410,2432,7911,9577,17210,11913,12078,
    11580,9744,15570,12410,9911,12079,15571,6418,13909,12245,15737,15406,13910,3592,15738,12246,16726,15074,16563,9411,11747,8744,9578,14244,4421,5418,8911,9745,15739,12247,9078,8245],
    #[4256,14410,9245,10078,7412,14411,11914,10245,15904,15408,12745,12412,15905,10412,13078,15077,2435,12413,4423,17213,12746,15410,10579,2600,4588,5419,12747,12081,15573,10079,16894,12414,
    3263,9412,14744,7913,9579,12248,10913,10413,12748,9746,15574,8246,13079,8745,2270,17061,10580,17215,13411,3595,13578,7747,9079,8746,11247,8413,9246,14245,13081,7247,5086,1611],
    #[10914,16071,15907,7914,9247,13245,15577,12415,7414,14412,13082,10080,13579,17062,13912,10247,12749,1612,11248,7085,16897,10414,1115,17063,15578,9413,7415,17219,9580,3596,10581,15078,
    15909,9747,15910,9414,7416,6586,9581,14413,13413,17544,13580,9748,9081,13247,10915,17387,9248,14247,13083,13248,13581,7750,15245,5420,13415,7916,13582,15413,4091,6587,11748,14414],
    #[11249,13249,7419,10081,13914,7918,13416,10248,9082,3597,16898,8249,9249,10415,13915,9415,11915,10249,9582,7753,13916,4922,10582,9749,11749,14249,9916,17222,4258,14415,3266,8749,
    10583,7920,13917,5421,8916,12082,10916,14416,9083,17223,11916,9416,9250,14417,9583,5422,10917,17390,11583,9750,8584,8253,9917,8419,11250,10083,783,14418,14583,10250,14749,12083],
    #[8586,11084,11251,10417,2273,15081,11750,5257,14750,12250,13918,9417,10584,14085,9584,14917,9251,12416,15914,9751,3268,10084,7420,118,11917,10251,12750,1616,10918,15082,9085,10418,
    1777,8753,9252,14419,3269,17552,8920,7754,10585,5423,9087,12417,9253,12084,9254,9418,15581,2937,9585,17554,12751,10085,9088,9752,10919,10252,9255,15083,13084,8755,11751,10419],
    #[4429,9419,8922,5425,9586,15084,9089,5592,10586,9753,9256,9420,9920,9421,9587,17228,9588,3434,17706,9754,16737,9755,13085,17395,10920,9422,11919,17555,9589,10253,4430,3601,
    11586,9756,12752,10420,9923,12085,15583,17556,16573,9423,11254,10087,9590,17229,15750,10254,8589,9757,2276,13251,11753,10421,16574,10089,13418,10255,13585,10256,10921,3602,10588,10422],
    #[17710,10423,4098,10090,13086,17231,11920,10257,10589,7255,10590,4926,15917,10424,10922,16082,11754,8756,13419,10091,13919,3604,10591,10258,10923,15421,10924,12087,11588,10425,9257,14253,
    11256,6426,11921,13753,12754,12254,10925,4927,16740,7256,11257,11091,11258,14420,13920,6427,11755,1618,17712,7923,15919,4928,10926,12088,11259,14254,15920,17232,13087,9424,16578,8256],
    #[9591,5426,11922,17399,17714,9758,13088,14421,11260,11426,15588,5927,16251,8423,14754,17561,12755,4929,11590,7924,11756,14921,8590,12089,4433,11427,16580,17562,13921,4930,11592,5427,
    17869,12256,17716,12422,2279,8424,11757,10092,14755,17872,11593,10259,12756,1620,8591,17874,11758,10426,11759,13254,16253,14422,2280,8757,11924,17563,10593,12090,8924,13255,11760,5595],
    #[9091,16088,11925,12423,9258,12257,10760,17233,16255,5429,10927,15088,12757,12091,11761,8758,11927,17565,7424,5930,13922,17235,14756,12092,9092,12093,3274,7092,9259,14923,13923,14256,
    11928,12259,15255,9425,4434,12094,9592,12424,12591,14257,16581,9759,5764,14423,13091,8759,12758,5431,4435,7258,8926,12095,4103,14424,9093,12425,12592,9426,9260,17236,9593,12262],
    #[17722,1624,12759,9760,12593,12427,9927,17566,2117,12926,13924,17879,12760,10093,12761,5432,3939,10260,13092,15090,15589,14258,4270,10427,14758,5933,12762,9427,15756,7926,9594,14925,
    10594,12429,11762,9761,13093,10094,13925,17238,4437,10261,12763,15424,13592,2614,13094,10428,10928,14259,16583,2943,11929,4934,15757,5267,10595,5433,15923,17883,13096,5600,4106,14426],
    #[2284,8260,11262,3608,7427,10095,13926,18039,10929,10262,3111,15091,13097,8760,13426,10429,13593,14260,8927,12263,15924,15092,9094,7595,10596,11096,9261,13260,15591,17082,7429,14427,
    13427,7762,13594,7928,8595,5434,3278,13262,10930,5601,13927,11430,13595,15426,13596,7929,4440,17888,16750,13263,11596,14261,12597,17240,13430,9428,13597,17241,9595,7930,12764,14095],
    #[14761,9762,9095,14428,9929,8762,9262,14262,13930,5435,13598,17571,11597,5602,9096,4936,16587,14263,9263,14264,13931,14429,16588,14098,2451,15427,11930,1625,15759,15094,15593,14430,
    11764,14431,297,10096,13932,9429,15760,10263,9596,18046,8597,14929,11598,9763,3280,12097,9930,9430,11931,17572,9597,15428,10597,2618,8598,9764,15926,16092,9931,14433,6768,8763],
    #[11765,3445,14765,17892,15927,4938,10931,12098,9097,14932,15594,8764,9264,5271,14766,10097,8931,12265,11932,10264,9098,5436,2286,13265,9265,10431,2121,10098,13432,17573,13599,10265,
    5105,15096,10598,5437,12765,10432,9266,12099,16920,6603,3282,9431,17733,17248,9598,7264,15928,12266,10932,9765,12599,7099,9932,9432,13933,15430,9599,5438,12766,15098,10933,9766],
    #[3283,7598,9933,14267,11266,9433,13099,17575,9600,1630,11599,15100,15929,9767,15763,11100,11267,14434,3285,12433,12600,10099,7432,15433,16428,10266,4110,15101,12767,5606,11766,10433,
    5773,10100,2452,15434,7433,10267,14601,7766,10600,5440,15597,10434,15930,5607,2289,10101,11933,5441,14768,10268,10601,7933,11600,1632,10934,10435,4111,7102,15598,17249,13101,17091],
    #[7434,17250,10602,7934,10935,12100,15599,7601,15600,11101,11767,17578,7435,2620,15766,12267,15931,7768,10936,3616,15601,13267,11768,8766,3119,8267,13434,17579,11934,7769,13934,7935,
    9100,5442,15932,11103,9267,5609,2292,8268,11935,14268,7436,7936,15933,3452,15934,15102,8601,12101,12601,18060,3286,8767,13935,14435,3947,17582,12768,12268,13602,12102,9101,6607],
    #[4112,14269,9268,9434,6772,17251,9601,12269,11603,7937,15936,9768,14602,17418,9935,14436,11769,8768,6773,6276,7437,6442,13936,1634,14769,1635,9102,16099,11770,12435,9269,8769,
    2458,9435,11936,17252,9602,7771,12769,5443,9103,9769,11771,5610,9270,10102,11937,14437,14770,10269,12770,7938,8105,5444,1795,10436,15603,5611,4447,8770,11938,9436,2459,5945],
    #[9603,12270,17740,12104,9104,9770,1796,8771,9271,17583,16270,9437,8938,12271,9604,10270,10937,12105,16926,9771,9272,10437,9938,8272,13436,17254,13603,12272,805,3620,10604,7939,
    16595,11104,11271,12437,7439,8772,5111,9438,17741,17256,9605,10271,12771,15104,10938,9772,4282,10438,9273,9439,13937,10105,9606,17257,12772,10272,10605,9773,1798,12439,9940,10439],
    #[11272,7106,4449,7940,13437,15438,12773,17904,10606,17905,10939,13271,4117,14438,13105,8773,13438,9440,13605,6445,9607,10273,16761,16104,10940,9774,13106,10440,9274,10107,15604,5445,
    13938,10274,4118,5612,10607,15439,15771,10441,11772,11107,11274,14272,13939,11440,14772,17586,10608,17906,11606,7274,10941,8441,15605,14273,2295,14439,11939,9441,10775,5446,9608,10275],
    #[10942,5613,17747,9775,9108,10442,11773,17587,9275,17095,13439,7275,13606,1637,10609,12106,2296,13273,11276,17096,4452,7110,15606,4948,11940,12273,14773,17907,11608,5447,10943,8775,
    2297,5614,11774,11443,13441,10109,13940,9442,9109,10276,9609,15106,9276,12107,2298,9776,11775,14274,13941,8275,11941,7943,8110,12274,10610,7277,3292,12440,15940,14275,16600,14441],
    #[13942,8276,11942,15440,12774,7777,3788,1639,10944,12108,8609,9443,11776,7112,9610,8443,2462,10110,3789,9777,14608,10277,9944,12109,11777,14443,11278,10444,2300,7779,11943,1641,
    14775,12276,12775,5448,10611,18071,13108,5615,2463,17259,11944,5449,14776,5949,17750,15441,8611,7279,17751,12110,10945,10111,11778,8278,9277,10278,14777,15442,7446,12277,12776,10445],
    #[1310,6615,9111,12443,13109,8445,9278,8279,10612,5450,16769,3625,12777,5617,8612,8280,16441,8778,647,7113,10779,8446,8945,9444,10946,17913,9611,7947,8114,12112,9279,9778,
    11779,6616,13442,3626,13609,9445,8614,12279,9612,15110,11280,12445,15609,9779,13111,8779,9946,17261,11946,5451,12779,15443,17752,15111,9113,17428,16605,13276,9280,9446,13943,8780],
    #[9613,10112,13610,3628,8947,9780,15942,12113,9114,14277,13112,10446,9281,8448,15278,10113,9115,12280,12780,10280,9282,1479,13113,14444,1804,10447,16275,9447,13944,5452,9614,14111,
    4122,7948,10614,9781,10947,13278,15610,10114,815,17262,13445,9448,13612,13778,9615,5453,11781,10448,10948,9449,13114,14445,9616,8782,13945,5954,10615,9783,12781,12281,9950,16109],
    #[9116,13279,11948,14279,9283,10115,13946,17917,13613,10282,10949,5455,15944,13280,3296,10449,2137,14446,13447,8283,13614,10116,14779,12115,10616,10283,17757,5623,11283,10117,13115,10450,
    16606,10284,13947,9450,10783,4956,9617,10451,10950,7116,8617,9784,3297,14281,13948,7282,10618,1648,13615,2636,14614,15112,11616,6620,10951,14282,11284,14448,11782,8783,4624,6287],
    #[10952,7616,8950,12449,3298,16111,9117,14449,2304,7117,9284,8784,13949,10118,11949,1649,8951,10285,11286,15113,9118,13282,2139,10452,9285,7950,13449,17266,11950,3629,4128,16113,
    10619,6621,11784,12116,4293,14450,16280,6289,14783,9451,15280,15447,9618,12283,13117,15114,10953,9785,2305,6622,11951,17596,13950,9452,7451,5457,9619,12284,11619,15115,15613,9786],
    #[11785,14284,11287,6458,11620,17921,13450,15448,13617,12118,3301,8451,2142,14951,2306,14451,11786,17268,11952,10119,8618,15449,3797,10286,11787,15116,16941,17269,15614,10453,12618,1650,
    2471,10120,13951,17922,15947,10287,10620,12119,1810,17271,11954,10454,13618,14285,4463,4957,14785,12286,8619,7285,10621,8785,10954,12120,15615,17272,13118,14452,15284,15451,9119,12121],
    #[15782,12287,9286,15118,10955,7619,13952,17599,11788,12288,2472,3634,3799,7620,15783,7786,14619,14286,8620,8786,12620,11122,11289,7787,8953,7287,11955,15452,9120,7953,15949,14453,
    9287,9453,15617,12454,9620,7954,2473,17600,3963,9787,15784,12455,12788,15119,15618,12122,3304,13285,3305,8787,12789,7788,13452,4960,13619,12289,11622,16115,9121,6626,13121,9454],
    #[9288,8287,9621,5458,13453,15453,13620,9788,11623,8288,9955,10121,15619,17273,11789,10288,2475,5293,13953,5626,15952,10455,13123,13287,8621,15120,1816,12456,11790,14287,10622,9455,
    13954,485,9622,14121,12790,16117,1979,9789,16612,10122,9956,14454,16284,10289,10956,2642,4131,15454,15953,10456,16613,12123,15620,7125,13955,14455,13455,14122,10623,15121,8623,5460],
    #[11290,8789,9122,12124,16944,13289,9289,3637,4464,10123,9123,5461,10957,10290,9290,5628,16945,14456,13457,10457,13624,15455,13956,7957,8124,3638,14789,7791,10624,11124,11291,8790,
    7458,14290,15621,13791,8957,9456,13957,5462,9623,7958,12791,5629,10958,9457,13958,14457,9624,14291,11624,17274,16780,9791,4134,7793,12792,14292,3806,8291,3306,13291,11292,14458],
    #[4466,5464,13458,5630,13625,7960,11791,14459,15955,8791,16946,9458,13125,8292,9625,10124,11625,7961,9125,9792,14625,16121,9292,10125,11958,10458,13126,10292,14626,155,13959,5465,
    14792,10459,10625,5632,11792,7127,3307,17114,14793,14293,10626,17276,15956,12125,15290,15124,11626,8460,10959,8792,2317,9459,11959,14460,9626,10293,10960,17929,9126,9793,6795,10460],
    #[9293,16122,3308,13292,11793,8793,15291,15458,10627,7294,13626,12126,11294,15125,9127,6630,2481,13293,9294,6464,7461,12293,11960,3473,10961,12459,15790,8794,16456,15126,4470,9460,
    15624,8795,9627,10294,13960,15127,8962,9794,9295,10461,9129,12127,3310,8796,9296,14294,17768,9461,10628,7962,9628,12294,9130,12460,15625,9795,9297,11462,9962,14461,11628,17608],
    #[12794,1654,10962,6632,13127,6633,15958,9462,16618,10128,9629,14462,2484,9463,17771,9796,9630,17444,11795,10462,11296,9797,15626,12461,9964,9464,17772,10129,9631,4967,15959,10296,
    12795,9798,13128,6634,11962,10463,15627,12962,10796,17932,17773,1656,10963,15462,10630,7128,11796,12128,4472,17116,4307,10297,15795,10131,16291,12129,16784,10464,15960,5633,10964,16125],
    #[13461,10465,11963,10132,10631,17933,11630,10299,16785,3643,10632,2979,15961,10466,16621,8797,11298,17117,4639,5467,10965,3644,10633,12130,9131,13295,10966,15129,9298,12462,15629,7296,
    13629,12297,10800,992,16786,12463,10967,14296,3810,15130,7463,7130,11964,17118,12797,7796,11631,5468,15296,15463,3811,14463,3313,7131,11301,13296,13963,9465,16294,7963,9632,6968],
    #[13630,12131,11632,9799,11798,14297,9966,17281,13130,5469,14630,12298,12798,5636,16788,1658,13131,18097,16954,14464,16296,17282,11799,1659,11633,5470,13964,7298,5139,5637,11634,2984,
    16462,8297,2153,17121,15630,10133,7465,5471,11966,10300,11635,12132,11800,12465,13132,10467,16955,5972,11801,14465,14798,12299,12799,7799,10634,7965,15798,8465,660,12133,11802,13297],
    #[3317,17612,7466,17940,11968,7966,13631,12300,10968,7633,15964,7135,13465,17613,13632,5472,11969,7301,2486,12134,14799,5473,5806,12466,13133,12135,11302,14966,7468,12301,8965,3647,
    13965,7967,9132,12302,4143,12136,9299,12967,13966,12467,13466,14299,13633,7802,9133,12303,4642,15132,9300,14300,8633,6637,1823,8467,1327,14466,7469,7969,17776,1660,3814,12468],
    #[8634,14467,13134,16131,4310,9466,13967,17614,9633,15466,16298,7803,11636,9800,12803,13300,9967,9467,12637,17283,9634,8800,13634,17941,16299,9801,12804,17450,15632,8302,9134,14468,
    11803,8801,9301,5474,15799,3485,8968,5641,15300,15467,9135,6640,16466,8470,9302,10134,13968,17284,11970,10301,8636,5475,8637,5476,3320,10468,15633,10135,13138,8802,13468,10302],
    #[13635,9468,10635,3486,9635,10469,9136,12137,1824,9802,9303,13302,9969,9469,10636,13802,9636,12304,10969,6641,8638,9803,6807,8804,9970,6642,13969,17286,8971,14136,10970,15135,
    9138,13303,9304,11136,9305,14303,13470,13304,13637,9470,14803,10136,9637,4976,13638,10303,11304,9804,2323,14470,9971,10470,16959,10137,13472,1662,13639,10304,12805,15136,10637,7137],
    #[15968,9471,9306,9472,9638,14471,9639,17126,13972,9805,10638,9806,9972,14305,10971,6476,2324,4811,3154,10138,13973,15470,11637,10305,4148,16134,10972,14472,16961,10472,13139,14307,
    15635,9473,11638,7304,9640,7804,10639,15137,15636,9807,11804,10139,11306,14474,7471,10306,15803,10307,17780,7971,8138,10473,10973,10474,4150,6644,16962,6645,11971,17618,10640,15471],
    #[10641,5477,14807,14973,4316,5644,15637,11140,11972,14974,4482,10141,7472,7972,10974,10308,10975,12138,11639,7141,16469,10475,4483,8305,4317,17619,13473,12305,13640,12139,10642,11141,
    11308,11142,11309,15139,7473,8472,11806,12306,2491,15472,4484,5478,15971,1665,10976,5645,15638,8306,11807,11476,7474,7807,13974,17291,11973,15140,11641,15473,2327,12472,12639,15141],
    #[11310,14308,7475,7974,11974,7808,12806,5479,8640,12473,4154,15142,4320,12140,11808,14475,15307,15474,12807,7975,11643,6978,15972,12307,9140,12141,15639,17292,9307,8474,4487,7309,
    11975,7976,15806,12308,14642,5480,11809,8308,11810,8807,7476,2989,15640,17623,8974,5981,7477,5481,9141,18110,13141,12142,9308,8309,11976,12474,11977,9474,4488,5482,9641,12309],
    #[15973,5649,12808,9808,1829,12475,11811,8808,15642,7977,15808,17947,8975,12143,12809,12144,9142,4817,15974,8477,9309,9475,3323,12310,9642,12311,4155,4982,8644,9809,16634,8809,
    9976,12476,2328,7146,13142,10142,13641,17293,9143,10309,12810,13308,9310,12145,15976,10476,13143,12977,13642,9476,8977,17294,9643,12312,10643,12477,15977,9810,9311,8811,7478,10143],
    #[13975,8479,12811,10310,12812,15477,9145,7313,10977,10477,9312,9477,13976,17295,9644,7812,7479,17949,10644,9811,16474,17462,9978,14310,1831,14476,11311,9478,16636,10144,9645,17950,
    13476,10311,10978,9812,13145,14477,13146,10478,16309,9479,8979,8813,9646,5319,9146,5483,10645,9813,9313,5650,9147,10145,15644,4822,9314,10312,14810,5484,13977,1668,15811,10479],
    #[10979,8313,16477,17298,13147,10146,14811,5485,10646,10313,13645,5652,11645,14978,16478,10480,4156,9480,11313,10147,9647,14478,5155,9481,10980,9814,9648,5486,15978,10481,2330,9815,
    11812,14479,13646,8482,13979,5987,10648,14146,10981,11147,11314,2993,8649,7147,1833,14313,2331,5487,11979,17299,17789,5654,10982,15144,1335,8814,11813,10148,13980,14480,13981,10315],
    #[13481,10149,9148,15145,11647,10482,9315,12146,11316,14315,1834,10483,11980,8816,10649,5489,8982,12313,8983,5656,10650,14481,9150,14482,9316,17629,9317,15479,13982,17951,10983,14149]]
  let pick := fun index : ℕ => (tickets[index/64]!)[index%64]!
  have leftOk : ∀ i : Fin 167, let p := lefts[i.val]!; p.Prime ∧ (2*p^2-1).Prime := finite_banks.1
  have rightOk : ∀ i : Fin 109, let q := rights[i.val]!; 0 < q ∧ (2*q^2-1).Prime := finite_banks.2
  have grid : ∀ block : Fin 63, ∀ slot : Fin 64, let index := 64*block.val+slot.val; index < 4000 →
      let code := pick index; code/167 < 109 ∧ lefts[code%167]! + rights[code/167]! = 2001+index := by
    dsimp only [pick,tickets,lefts,rights]; decide +kernel
  let offset : Fin 4000 := ⟨n-2001,by omega⟩
  let code := pick offset.val
  have entry := grid ⟨offset.val/64,by have := offset.isLt; omega⟩ ⟨offset.val%64,Nat.mod_lt _ (by decide)⟩
  dsimp only at entry; rw [Nat.div_add_mod] at entry
  have covered : code/167 < 109 ∧ lefts[code%167]! + rights[code/167]! = 2001+offset.val := entry offset.isLt
  obtain ⟨pl,ql⟩ := leftOk ⟨code%167,Nat.mod_lt _ (by decide)⟩
  obtain ⟨pos,qr⟩ := rightOk ⟨code/167,covered.1⟩
  refine ⟨lefts[code%167]!,rights[code/167]!,pos,?_,pl,ql,qr⟩
  rw [covered.2]; dsimp only [offset]; omega

def H1 : Prop := ∀ n : ℕ, 6000 < n → n%7 ∉ ({0,2,3,4,5} : Finset ℕ) →
  n%17 ∉ ({0,3,6,11,14} : Finset ℕ) →
  let rows := (univ : Finset (Fin 7)).filter (fun i => i.val ∉ ({0,2,5,(n+2)%7,(n+5)%7} : Finset ℕ))
  let cols := (univ : Finset (Fin 17)).filter (fun j => j.val ∉ ({0,3,14,(n+3)%17,(n+14)%17} : Finset ℕ))
  let domain := (univ : Finset (Fin (n/238+1))) ×ˢ (rows ×ˢ cols)
  let value := fun z : Fin (n/238+1) × (Fin 7 × Fin 17) => 238*z.1.val+(119+204*z.2.1.val+154*z.2.2.val)%238
  (∃ p q : ℕ, 0 < q ∧ p+q=n ∧ (p ∈ ({2,3,7,17} : Finset ℕ) ∨ q ∈ ({2,3} : Finset ℕ)) ∧
    p.Prime ∧ (2*p^2-1).Prime ∧ (2*q^2-1).Prime) ∨
  (domain.filter fun z => ¬ (value z < n ∧ (value z).Prime ∧ (2*(value z)^2-1).Prime ∧
    (2*(n-value z)^2-1).Prime)).card < (n/238+1)*24

def H2 : Prop := ∀ n : ℕ, 6000 < n →
  (n%7 ∈ ({0,2,3,4,5} : Finset ℕ) ∨ n%17 ∈ ({0,3,6,11,14} : Finset ℕ)) →
  let rows := (univ : Finset (Fin 7)).filter (fun i => i.val ∉ ({0,2,5,(n+2)%7,(n+5)%7} : Finset ℕ))
  let cols := (univ : Finset (Fin 17)).filter (fun j => j.val ∉ ({0,3,14,(n+3)%17,(n+14)%17} : Finset ℕ))
  let domain := (univ : Finset (Fin (n/238+1))) ×ˢ (rows ×ˢ cols)
  let value := fun z : Fin (n/238+1) × (Fin 7 × Fin 17) => 238*z.1.val+(119+204*z.2.1.val+154*z.2.2.val)%238
  (∃ p q : ℕ, 0 < q ∧ p+q=n ∧ (p ∈ ({2,3,7,17} : Finset ℕ) ∨ q ∈ ({2,3} : Finset ℕ)) ∧
    p.Prime ∧ (2*p^2-1).Prime ∧ (2*q^2-1).Prime) ∨
  (domain.filter fun z => ¬ (value z < n ∧ (value z).Prime ∧ (2*(value z)^2-1).Prime ∧
    (2*(n-value z)^2-1).Prime)).card < (n/238+1)*
    ((if n%7=0 then 4 else if n%7 ∈ ({2,3,4,5} : Finset ℕ) then 3 else 2)*
      (if n%17=0 then 14 else if n%17 ∈ ({3,6,11,14} : Finset ℕ) then 13 else 12))

theorem main : H1 → H2 → OMA.R_oeis_a230351_R1_H2_R1.H2 := by
  intro sparse dense n _ _ large
  by_cases small : n ≤ 6000
  · exact verified_window n (by omega) small
  have tail : 6000 < n := by omega
  let rows := (univ : Finset (Fin 7)).filter (fun i => i.val ∉ ({0,2,5,(n+2)%7,(n+5)%7} : Finset ℕ))
  let cols := (univ : Finset (Fin 17)).filter (fun j => j.val ∉ ({0,3,14,(n+3)%17,(n+14)%17} : Finset ℕ))
  let domain := (univ : Finset (Fin (n/238+1))) ×ˢ (rows ×ˢ cols)
  let value := fun z : Fin (n/238+1) × (Fin 7 × Fin 17) => 238*z.1.val+(119+204*z.2.1.val+154*z.2.2.val)%238
  have size : domain.card = (n/238+1)*((if n%7=0 then 4 else if n%7 ∈ ({2,3,4,5} : Finset ℕ) then 3 else 2)*
      (if n%17=0 then 14 else if n%17 ∈ ({3,6,11,14} : Finset ℕ) then 13 else 12)) := by
    dsimp only [domain,rows,cols]; rw [card_product,card_product,card_univ,Fintype.card_fin,seven_count,seventeen_count]
  by_cases special : n%7 ∈ ({0,2,3,4,5} : Finset ℕ) ∨ n%17 ∈ ({0,3,6,11,14} : Finset ℕ)
  · rcases dense n tail special with ⟨p,q,hq,add,_,prime,left,right⟩ | bound
    · exact ⟨p,q,hq,add,prime,left,right⟩
    · exact count_witness domain value n _ size bound
  · have h7 : n%7 ∉ ({0,2,3,4,5} : Finset ℕ) := fun h => special (Or.inl h)
    have h17 : n%17 ∉ ({0,3,6,11,14} : Finset ℕ) := fun h => special (Or.inr h)
    rcases sparse n tail h7 h17 with ⟨p,q,hq,add,_,prime,left,right⟩ | bound
    · exact ⟨p,q,hq,add,prime,left,right⟩
    · have zero7 : n%7≠0 := fun h => h7 (by simp [h])
      have zero17 : n%17≠0 := fun h => h17 (by simp [h])
      have other7 : n%7 ∉ ({2,3,4,5} : Finset ℕ) := fun h => h7 (Finset.mem_insert_of_mem h)
      have other17 : n%17 ∉ ({3,6,11,14} : Finset ℕ) := fun h => h17 (Finset.mem_insert_of_mem h)
      rw [if_neg zero7,if_neg other7,if_neg zero17,if_neg other17] at size
      exact count_witness domain value n _ size bound

end OMA.R_oeis_a230351_R1_H2_R1_H2_R1
