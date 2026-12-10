import Research.WeirdSubsetExtensions

/-! An exact pseudoperfectness criterion for a squarefree two-prime extension
of 1155 in the lower range. -/

namespace WeirdSubsetExtensions
open Finset

private def covers (S : Finset ℕ) (upper : ℕ) :=
  ∀ k, 3 ≤ k → k ≤ upper → SumFrom S k

private def placed (prev hi : ℕ) : List ℕ → Prop
  | [] => True
  | d::tail => prev < d ∧ d+2 ≤ hi ∧ placed d (hi+d) tail

private theorem extend_covers (ds : List ℕ) {S : Finset ℕ} {prev hi : ℕ}
    (small : ∀ e ∈ S, e ≤ prev) (cover : covers S hi) (steps : placed prev hi ds) :
    covers (S ∪ ds.toFinset) (hi+ds.sum) := by
  induction ds generalizing S prev hi with
  | nil => simpa using cover
  | cons d rest ih =>
    obtain ⟨after,within,tail⟩ := steps
    have fresh : d ∉ S := fun h => (small d h).not_gt after
    have extend : covers (insert d S) (hi+d) := by
      intro k hk last
      by_cases le : k ≤ hi
      · obtain ⟨W,sub,tot⟩ := cover k hk le
        exact ⟨W,sub.trans (subset_insert _ _),tot⟩
      · obtain ⟨W,sub,tot⟩ := cover (k-d) (by omega) (by omega)
        refine ⟨insert d W, insert_subset_insert _ sub,?_⟩
        rw [sum_insert (fun h=>fresh (sub h)),tot]; omega
    have bound : ∀ e ∈ insert d S, e ≤ d := by
      intro e he
      rcases mem_insert.mp he with rfl | a
      · exact le_rfl
      · exact (small e a).trans after.le
    simpa [List.sum_cons,Finset.insert_union, Nat.add_assoc] using ih bound extend tail

private theorem small_base : covers (1155:ℕ).properDivisors 1146 := by
  intro k kl ku
  have h : admissible k := by
    simp only [admissible,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega
  obtain ⟨S,sub,total⟩ := core_sum h
  refine ⟨S,?_,total⟩
  intro e he
  have dvd := Nat.dvd_of_mem_divisors (sub he)
  have term : e ≤ ∑ z ∈ S,z := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) he
  exact Nat.mem_properDivisors.mpr ⟨dvd, by omega⟩

private def digits (p : ℕ) : List ℕ :=
  [p,1155,3*p,5*p,7*p,11*p,15*p,21*p,33*p,35*p,55*p,77*p,105*p,165*p,231*p,385*p]

set_option maxRecDepth 4096 in
private theorem digits_placed {p : ℕ} (lo : 389≤p) (hi : p≤1144) :
    placed 385 1146 (digits p) := by
  simp only [digits, placed]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega

/-- All central sums of the proper divisors of 1155p are attained. -/
theorem proper_interval_1155_mul {p k : ℕ} (lo : 389≤p) (hi : p≤1144)
    (kl : 3≤k) (ku : k≤2301+1149*p) : SumFrom (1155*p).properDivisors k := by
  have small : ∀ e∈(1155:ℕ).properDivisors, e≤385 := by decide +kernel
  have wr := digits_placed lo hi
  have size : 1146+(digits p).sum = 2301+1149*p := by simp [digits]; ring
  obtain ⟨S,sub,total⟩ := extend_covers (digits p) small small_base wr k kl (size ▸ ku)
  refine ⟨S,sub.trans ?_,total⟩
  apply union_subset
  · intro e he
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp he
    exact Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _),by omega⟩
  · have each (x : ℕ) (dv : x∣1155) (lt : x<1155) : x*p∈(1155*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv _,Nat.mul_lt_mul_of_pos_right lt (by omega)⟩
    have pdiv : p∈(1155*p).properDivisors := by simpa using each 1 (one_dvd _) (by decide)
    have base : 1155∈(1155*p).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by omega⟩
    intro e he
    simp only [digits,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
      first | exact pdiv | exact base | exact each _ (by decide) (by decide)

private theorem avoids_base {p : ℕ} (hp : p.Prime) (lo : 11<p) : ¬p∣1155 := by
  intro dv
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dv,(by decide : 1155≠0)⟩
  have fac : (1155:ℕ).primeFactors={3,5,7,11}:=by decide +kernel
  rw [fac] at mem; simp at mem; omega

private theorem prime_sum {p : ℕ} (hp : p.Prime) : (∑ e ∈ p.divisors, e) = p+1 := by
  rw [Nat.Prime.divisors hp]; simp [Ne.symm hp.ne_one,Nat.add_comm]

private theorem sigma_1155p {p : ℕ} (hp : p.Prime) (lo : 11<p) :
    (∑ e ∈ (1155*p).divisors,e)=2304*(p+1) := by
  have cop : Nat.Coprime 1155 p := (hp.coprime_iff_not_dvd.mpr (avoids_base hp lo)).symm
  rw [cop.sum_divisors_mul,prime_sum hp]
  have fix : (∑ e∈(1155:ℕ).divisors,e)=2304 := by decide +kernel
  rw [fix]

private theorem sigma_proper_1155p {p : ℕ} (hp : p.Prime) (lo : 11<p) :
    (∑ e ∈ (1155*p).properDivisors,e)=2304+1149*p := by
  have eq := sigma_1155p hp lo
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  omega

private theorem full_from_proper {m k : ℕ} (h : SumFrom m.properDivisors k) :
    SumFrom m.divisors k := by
  obtain ⟨S,sub,s⟩ := h
  exact ⟨S,sub.trans Nat.properDivisors_subset_divisors,s⟩

private theorem add_self {m k : ℕ} (pos : 0 < m) (h : SumFrom m.properDivisors k) :
    SumFrom m.divisors (m+k) := by
  obtain ⟨S,sub,s⟩ := h
  have out : m∉S := fun h => (Nat.mem_properDivisors.mp (sub h)).2.false
  exact ⟨insert m S,insert_subset (Nat.mem_divisors_self _ pos.ne') (sub.trans Nat.properDivisors_subset_divisors),
    by rw [sum_insert out,s]⟩

private theorem proper_digit_lift {m q x y : ℕ} (pos : 0 < m) (big : 1<q) (nd : ¬q∣m)
    (left : SumFrom m.divisors x) (right : SumFrom m.properDivisors y) :
    SumFrom (m*q).properDivisors (x+y*q) := by
  obtain ⟨A,subA,sA⟩ := left; obtain ⟨B,subB,sB⟩ := right
  let f := fun z : ℕ => z*q
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  have dis : Disjoint A (B.image f) := by
    refine disjoint_left.mpr ?_
    intro z az bz; obtain ⟨b,_,rfl⟩ := mem_image.mp bz
    exact nd ((dvd_mul_left q b).trans (Nat.dvd_of_mem_divisors (subA az)))
  refine ⟨A ∪ B.image f,union_subset ?_ ?_,?_⟩
  · intro z hz; have dv := Nat.dvd_of_mem_divisors (subA hz)
    exact Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _),(Nat.le_of_dvd pos dv).trans_lt (by nlinarith)⟩
  · intro z hz; obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (subB hb)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv _,Nat.mul_lt_mul_of_pos_right lt (by omega)⟩
  · rw [sum_union dis,sum_image (fun _ _ _ _ h=>inj h),sA]
    simp only [f,←Finset.sum_mul,sB]

/-- A nondeficient two-prime extension has a proper-divisor sum equal to
itself. The correction in the central gap omits 7q from the high digits. -/
theorem two_prime_threshold {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (hi : p≤1144) (pq : p<q)
    (bound : (6*p-2304)*q ≤ 2304*(p+1)) : (1155*p*q).Pseudoperfect := by
  let M := 1155*p
  let P := 2304+1149*p
  let D := 6*p-2304
  let R := D*q
  let T := 2304*(p+1)
  have mpos : 0<M := by dsimp [M]; omega
  have qnd : ¬q∣M := fun h => (hq.dvd_mul.mp h).elim (avoids_base hq (by omega))
    (fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm)
  have Dlo : 30≤D := by dsimp [D]; omega
  have balance : P+D=M := by dsimp [M,P,D]; omega
  have sigma : M+P=T := by dsimp [M,P,T]; omega
  have sums : (∑ e∈M.properDivisors,e)=P := sigma_proper_1155p hp (by omega)
  have small : R≤T := bound
  have Rlo : 30*q ≤ R := Nat.mul_le_mul_right q Dlo
  have split : R=T ∨ R+6≤T := by
    have dr : 6∣R := by
      have h : D=6*(p-384) := by dsimp [D]; omega
      exact ⟨(p-384)*q,by dsimp [R]; rw [h]; ring⟩
    have dt : 6∣T := ⟨384*(p+1),by dsimp [T]; ring⟩
    obtain ⟨a,ha⟩ := dr; obtain ⟨b,hb⟩ := dt; omega
  have proper (k : ℕ) (three : 3≤k) (last : k+3≤P) : SumFrom M.properDivisors k :=
    proper_interval_1155_mul lo hi three (by dsimp [P] at last; omega)
  have highFull (k : ℕ) (first : M+3≤k) (last : k+3≤T) : SumFrom M.divisors k := by
    have h := add_self mpos (proper (k-M) (by omega) (by omega))
    rwa [show M+(k-M)=k by omega] at h
  have finish (x y : ℕ) (left : SumFrom M.divisors x) (right : SumFrom M.properDivisors y)
      (eq : x+y*q=M*q) : (M*q).Pseudoperfect := by
    obtain ⟨S,sub,sum⟩ := proper_digit_lift mpos hq.one_lt qnd left right
    exact ⟨Nat.mul_pos mpos hq.pos,S,sub,sum.trans eq⟩
  have standard (left : SumFrom M.divisors R) : (M*q).Pseudoperfect := by
    apply finish R P left ⟨_,Subset.rfl,sums⟩
    dsimp [R]; rw [← Nat.add_mul]; rw [add_comm D,balance]
  rcases split with eq | reduced
  · apply standard
    exact ⟨_,Subset.rfl,(sigma_1155p hp (by omega)).trans eq.symm⟩
  by_cases bottom : R+3≤P
  · exact standard (full_from_proper (proper R (by omega) bottom))
  by_cases top : M+3≤R
  · exact standard (highFull R top (by omega))
  have unshift : 7*q+5≤P := by
    dsimp [M] at top; dsimp [P]; omega
  have shift : M+3≤R+7*q := by
    have six : D≤6*p := Nat.sub_le _ _
    omega
  have left := highFull (R+7*q) shift (by omega)
  have member : 7∈M.properDivisors := Nat.mem_properDivisors.mpr
    ⟨(by decide : 7∣1155).trans (dvd_mul_right _ _), by dsimp [M]; omega⟩
  have right : SumFrom M.properDivisors (P-7) := by
    refine ⟨M.properDivisors.erase 7,erase_subset _ _,?_⟩
    have rem := sum_erase_add M.properDivisors (fun z=>z) member
    rw [sums] at rem; omega
  apply finish (R+7*q) (P-7) left right
  have ad : 7+(P-7)=P := by omega
  calc
    R+7*q+(P-7)*q = R+(7+(P-7))*q := by ring
    _ = M*q := by rw [ad]; dsimp [R]; rw [←Nat.add_mul,add_comm D,balance]

/-- Nondeficiency is exactly the arithmetic threshold, independently of
the subset-sum construction. -/
theorem two_prime_nondeficient_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (pq : p<q) :
    ¬(1155*p*q).Deficient ↔ (6*p-2304)*q ≤ 2304*(p+1) := by
  unfold Nat.Deficient
  rw [not_lt]
  have nd : ¬q∣1155*p := fun h => (hq.dvd_mul.mp h).elim (avoids_base hq (by omega))
    (fun d => pq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm)
  have cop := (hq.coprime_iff_not_dvd.mpr nd).symm
  have allsum := cop.sum_divisors_mul
  rw [sigma_1155p hp (by omega),prime_sum hq,Nat.sum_divisors_eq_sum_properDivisors_add_self] at allsum
  have d : 2304+(6*p-2304)=6*p := by omega
  constructor <;> intro h <;>
    nlinarith only [h,allsum,congrArg (fun x : ℕ=>x*q) d]

/-- In the stated range every nondeficient two-prime extension is pseudoperfect. -/
theorem two_prime_pseudoperfect_iff_nondeficient {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (hi : p≤1144) (pq : p<q) :
    (1155*p*q).Pseudoperfect ↔ ¬(1155*p*q).Deficient := by
  refine ⟨?_,fun h => two_prime_threshold hp hq lo hi pq ((two_prime_nondeficient_iff hp hq lo pq).mp h)⟩
  rintro ⟨_,S,sub,sum⟩
  have le : ∑ z∈S,z ≤ ∑ z∈(1155*p*q).properDivisors,z :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum] at le
  exact not_lt.mpr le

/-- Exact arithmetic characterization of pseudoperfectness. -/
theorem two_prime_threshold_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 389≤p) (hi : p≤1144) (pq : p<q) :
    (1155*p*q).Pseudoperfect ↔ (6*p-2304)*q ≤ 2304*(p+1) :=
  (two_prime_pseudoperfect_iff_nondeficient hp hq lo hi pq).trans (two_prime_nondeficient_iff hp hq lo pq)

end WeirdSubsetExtensions

#print axioms WeirdSubsetExtensions.proper_interval_1155_mul
#print axioms WeirdSubsetExtensions.two_prime_threshold
#print axioms WeirdSubsetExtensions.two_prime_threshold_iff
#print axioms WeirdSubsetExtensions.two_prime_pseudoperfect_iff_nondeficient
