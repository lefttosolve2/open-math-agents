import OMAStatements.S_oeis_a283225

/-! A pointwise equivalence, a certified finite region, and an exact remaining
two-prime short-interval conjecture for A283225. Counting starting primes
between consecutive squares gives an unconditional sparsity bound. The CRT
observations in notes #874715 and #931194 are used in the arithmetic lemmas. -/

namespace OMA.A283225Gap
open Finset

theorem following_le {i p : ℕ} (hp : p.Prime) (h : Nat.nth Nat.Prime i < p) :
    Nat.nth Nat.Prime (i+1) ≤ p := by
  by_contra! h'
  exact (not_le_of_gt h) (Nat.le_nth_of_lt_nth_succ h' hp)

theorem second_le {i u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hu' : Nat.nth Nat.Prime i < u) (huv : u < v) : Nat.nth Nat.Prime (i+2) ≤ v :=
  following_le hv (lt_of_le_of_lt (following_le hu hu') huv)

-- uses note #931194
theorem square_residues {p q : ℕ} (hpq : p ≤ q) :
    p^2 % q = (q-p)^2 % q ∧ q^2 % p = (q-p)^2 % p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [Nat.add_sub_cancel_left]
  constructor
  · have eq : p^2 + (2*d)*(p+d) = d^2 + p*(p+d) + d*(p+d) := by ring
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod] using congrArg (· % (p+d)) eq
  · have eq : (p+d)^2 = (p+2*d)*p + d^2 := by ring
    rw [eq,Nat.mul_add_mod_self_right]

theorem equal_of_short {p q : ℕ} (hpq : p ≤ q) (small : (q-p)^2 < p) :
    p^2 % q = q^2 % p := by
  obtain ⟨l,r⟩ := square_residues hpq
  rw [l,r,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (small.trans_le hpq)]

-- uses note #874715
theorem same_iff_short {p q : ℕ} (hpq : p ≤ q) (hc : p.Coprime q) (narrow : (q-p)^2 < p*q) :
    p^2 % q = q^2 % p ↔ (q-p)^2 < p := by
  refine ⟨?_,equal_of_short hpq⟩
  intro eq
  let d := (q-p)^2
  have pp : 0 < p := by
    by_contra! h
    have z : p = 0 := by omega
    simp [z] at narrow
  have qq : 0 < q := pp.trans_le hpq
  have dp : d % p < p := Nat.mod_lt _ pp
  obtain ⟨l,r⟩ := square_residues hpq
  have same : d % q = d % p := l.symm.trans (eq.trans r)
  have pq : d ≡ d%p [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨by simp [Nat.ModEq],by change d % q = d % p % q;rw [same,Nat.mod_eq_of_lt (dp.trans_le hpq)]⟩
  change d % (p*q) = (d%p) % (p*q) at pq
  rw [Nat.mod_eq_of_lt narrow, Nat.mod_eq_of_lt (dp.trans_le (Nat.le_mul_of_pos_right p qq))] at pq
  exact pq.trans_lt dp

theorem equal_of_pair {i u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hu' : Nat.nth Nat.Prime i < u) (huv : u < v)
    (window : (v-Nat.nth Nat.Prime i)^2 < Nat.nth Nat.Prime i) :
    (Nat.nth Nat.Prime i)^2 % Nat.nth Nat.Prime (i+2) =
      (Nat.nth Nat.Prime (i+2))^2 % Nat.nth Nat.Prime i := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply equal_of_short (mono.monotone (by omega))
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right (second_le hu hv hu' huv) _) 2) window

/-- Each interval of width D contains at most two starting indices whose
two-step gap is at least D. This holds for every strictly increasing sequence. -/
theorem at_most_two {a : ℕ → ℕ} (ha : StrictMono a) (S : Finset ℕ) {lo D : ℕ}
    (spec : ∀ i ∈ S, lo ≤ a i ∧ a i < lo+D ∧ a i+D ≤ a (i+2)) : S.card ≤ 2 := by
  classical
  by_cases nonempty : S.Nonempty
  · let m := S.min' nonempty
    have hmem : m ∈ S := S.min'_mem nonempty
    have hm := spec m hmem
    have subset : S ⊆ {m,m+1} := by
      intro i hi
      have hmi : m ≤ i := S.min'_le i hi
      have hi' := spec i hi
      have hlt : i < m+2 := by
        by_contra! beyond
        have := ha.monotone beyond
        omega
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    exact (Finset.card_le_card subset).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- Split a range of starting values into intervals of width D. -/
theorem sparse_large_gaps {a : ℕ → ℕ} (ha : StrictMono a) (S : Finset ℕ) (A D N : ℕ)
    (hD : 0 < D) (spec : ∀ i ∈ S, A ≤ a i ∧ a i < A+N*D ∧ a i+D ≤ a (i+2)) :
    S.card ≤ 2*N := by
  classical
  let block (i : ℕ) := (a i-A)/D
  have toRange (i : ℕ) (hi : i ∈ S) : block i ∈ range N := by
    have h := spec i hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (by omega))
  have fiber (j : ℕ) : ({i ∈ S | block i = j}).card ≤ 2 := by
    apply at_most_two (a := a) ha _ (lo := A+j*D) (D := D)
    intro i hi
    obtain ⟨hS,hj⟩ := mem_filter.mp hi
    have h := spec i hS
    have low := Nat.div_mul_le_self (a i-A) D
    have high := Nat.lt_mul_div_succ (a i-A) hD
    change (a i-A)/D = j at hj
    rw [hj] at low high
    rw [Nat.mul_comm D,Nat.add_mul,one_mul] at high
    omega
  simpa [mul_comm] using Finset.card_le_mul_card_image_of_maps_to toRange 2 (fun j _ => fiber j)

theorem prime_not_square (p t : ℕ) (hp : p.Prime) : p ≠ t^2 := by
  intro eq
  rw [eq, sq] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨prime,one⟩ | ⟨one,prime⟩ <;> simp_all <;> exact Nat.not_prime_one hp

/-- At most four exceptional starting primes lie strictly between any two
consecutive squares. Each half of the interval contains at most two. -/
theorem four_between_squares (S : Finset ℕ) (t : ℕ)
    (spec : ∀ i ∈ S, let p := Nat.nth Nat.Prime i
        let q := Nat.nth Nat.Prime (i+2)
        t^2 ≤ p ∧ p < (t+1)^2 ∧ p^2%q ≠ q^2%p) : S.card ≤ 4 := by
  let a := Nat.nth Nat.Prime
  have mono : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply (sparse_large_gaps mono S (t^2) (t+1) 2 (by omega) ?_).trans (by decide)
  intro i hi
  obtain ⟨low,high,bad⟩ := spec i hi
  have lo : t^2 < a i := lt_of_le_of_ne low (Ne.symm (prime_not_square _ _ (Nat.prime_nth_prime i)))
  have incr : a i ≤ a (i+2) := mono.monotone (by omega)
  have big : a i ≤ (a (i+2)-a i)^2 := le_of_not_gt (fun h => bad (equal_of_short incr h))
  have diff : t+1 ≤ a (i+2)-a i := by
    by_contra! small
    have h := Nat.pow_le_pow_left (show a (i+2)-a i ≤ t by omega) 2
    omega
  refine ⟨low,?_,by omega⟩
  change a i < (t+1)^2 at high
  nlinarith

/-- A uniform counting bound in terms of the size of the primes. -/
theorem initial_count (S : Finset ℕ) (X : ℕ)
    (spec : ∀ i ∈ S, let p := Nat.nth Nat.Prime i
        let q := Nat.nth Nat.Prime (i+2)
        p ≤ X ∧ p^2%q ≠ q^2%p) : S.card ≤ 4*X.sqrt := by
  let box (i : ℕ) := (Nat.nth Nat.Prime i).sqrt
  have toBox (i : ℕ) (hi : i ∈ S) : box i ∈ Icc 1 X.sqrt := by
    have hp := Nat.prime_nth_prime i
    exact mem_Icc.mpr ⟨Nat.le_sqrt.mpr (by have := hp.two_le;omega),Nat.sqrt_le_sqrt (spec i hi).1⟩
  have each (t : ℕ) : ({i ∈ S | box i = t}).card ≤ 4 := by
    apply four_between_squares _ t
    intro i hi
    obtain ⟨his,hei⟩ := mem_filter.mp hi
    have hb : (Nat.nth Nat.Prime i).sqrt = t := hei
    exact ⟨(by rw [←hb,sq];exact Nat.sqrt_le _),
      (by rw [←hb,sq];exact Nat.lt_succ_sqrt _),(spec i his).2⟩
  simpa [Nat.card_Icc,mul_comm] using
    Finset.card_le_mul_card_image_of_maps_to toBox 4 (fun t _ => each t)

end OMA.A283225Gap

namespace OMA.R_oeis_a283225_R2
open OMA.S_oeis_a283225 OMA.A283225Gap

/-- All small two-step exceptions and two-prime windows after the last one. -/
def H1 : Prop :=
  (∀ i : ℕ, let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+2)
    p < 1331 → (p ≤ (q-p)^2 ↔ p ∈ ({2,3,5,7,11,13,17,19,23,29,31,43,47,53,59,61,73,79,83,89,
      109,113,137,139,199,211,241,283,293,313,317,523,1321,1327} : Finset ℕ))) ∧
  ∀ x : ℕ, 1331 ≤ x → x < 100000000 →
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ x < u ∧ u < v ∧ (v-x)^2 < x

/-- Pointwise sharpness of the residue test. A coarse two-prime theorem gives
the product bound needed for the reverse direction of the CRT calculation. -/
def H2 : Prop :=
  ∀ i : ℕ, let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i+2)
    p^2%q = q^2%p ↔ (q-p)^2 < p

/-- At every remaining integer start there are two primes strictly before the
square-root-distance endpoint. -/
def H3 : Prop :=
  ∀ x : ℕ, 100000000 ≤ x →
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ x < u ∧ u < v ∧ (v-x)^2 < x

theorem prime_bracket (x : ℕ) (hx : 2 ≤ x) :
    ∃ i, Nat.nth Nat.Prime i ≤ x ∧ x < Nat.nth Nat.Prime (i+1) := by
  let a := Nat.nth Nat.Prime
  have mono : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have high : ∃ i, x < a i := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self x) (mono.id_le (x+1))⟩
  have large := Nat.find_spec high
  have nz : Nat.find high ≠ 0 := by
    intro e
    change x < a (Nat.find high) at large
    rw [e] at large
    exact (not_lt_of_ge hx) (by simpa [a,Nat.nth_prime_zero_eq_two] using large)
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  refine ⟨i,le_of_not_gt (Nat.find_min high (m := i) (by omega)),?_⟩
  simpa [eq,a] using large

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283225.main := by
  intro finite sharp tail k hk bad
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+2)
  change p^2%q ≠ q^2%p at bad
  by_cases small : p < 1331
  · exact (finite.1 i small).mp (le_of_not_gt (fun h => bad ((sharp i).mpr h)))
  · have pair := if h : p < 100000000 then finite.2 p (by omega) h else tail p (by omega)
    obtain ⟨u,v,hu,hv,lo,mid,win⟩ := pair
    exact (bad (equal_of_pair hu hv lo mid win)).elim

/-- The sliding-window statement at integer starts is also necessary. Testing
at primes suffices because both witnesses stay ahead of every integer up to
the next prime and the permissible distance only increases. -/
theorem window_necessary (sharp : H2) (allElements : type_of% @OMA.S_oeis_a283225.main) : H3 := by
  intro x hx
  obtain ⟨i,lo,hi⟩ := prime_bracket x (by omega)
  let p := Nat.nth Nat.Prime i
  let r := Nat.nth Nat.Prime (i+1)
  let q := Nat.nth Nat.Prime (i+2)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have large : 1361 ≤ p := Nat.le_nth_of_lt_nth_succ (lt_of_le_of_lt (by omega : 1361 ≤ x) hi) (by norm_num)
  have equal : p^2%q = q^2%p := by
    by_contra het
    have list := allElements (i+1) (by omega) het
    change p ∈ _ at list
    simp only [Finset.mem_insert,Finset.mem_singleton] at list
    omega
  have short : (q-p)^2 < p := (sharp i).mp equal
  have bound := Nat.pow_le_pow_left (Nat.sub_le_sub_left lo q) 2
  exact ⟨r,q,Nat.prime_nth_prime _,Nat.prime_nth_prime _,hi,mono (by omega),
    (bound.trans_lt short).trans_le lo⟩

theorem original_iff_windows (finite : H1) (sharp : H2) :
    (type_of% @OMA.S_oeis_a283225.main) ↔ H3 :=
  ⟨window_necessary sharp,main finite sharp⟩

/-- A table of maximal single prime gaps transfers to double-gap residue
tests. For example, the published bounds 1476 below 4·10^18 and 1854 below
1.445·10^20 are each small enough for the finite certificate. -/
theorem from_gap_table (finite : H1) (sharp : H2) {L G : ℕ} (threshold : (2*G)^2 < 100000000)
    (record : ∀ i, Nat.nth Nat.Prime i < L →
      Nat.nth Nat.Prime (i+1) ≤ Nat.nth Nat.Prime i+G) (i : ℕ)
    (limit : Nat.nth Nat.Prime i+G < L)
    (exception : (Nat.nth Nat.Prime i)^2 % Nat.nth Nat.Prime (i+2) ≠
      (Nat.nth Nat.Prime (i+2))^2 % Nat.nth Nat.Prime i) :
    Nat.nth Nat.Prime i ∈ ({2,3,5,7,11,13,17,19,23,29,31,43,47,53,59,61,73,79,83,89,
      109,113,137,139,199,211,241,283,293,313,317,523,1321,1327} : Finset ℕ) := by
  let p := Nat.nth Nat.Prime i
  let r := Nat.nth Nat.Prime (i+1)
  let q := Nat.nth Nat.Prime (i+2)
  by_cases small : p < 1331
  · exact (finite.1 i small).mp (le_of_not_gt (fun s => exception ((sharp i).mpr s)))
  by_cases cert : p < 100000000
  · obtain ⟨a,b,pa,pb,alo,ab,win⟩ := finite.2 p (by omega) cert
    exact (exception (equal_of_pair pa pb alo ab win)).elim
  have one : r ≤ p+G := record i (by dsimp [p] at *;omega)
  have two : q ≤ r+G := record (i+1) (one.trans_lt limit)
  have short : (q-p)^2 < p := (Nat.pow_le_pow_left (show q-p ≤ 2*G by omega) 2).trans_lt (by omega)
  exact (exception ((sharp i).mpr short)).elim

/-- The short-interval formulation gives two primes in each half of every
square interval from n=18 onwards. The first half at n=17 contains only 293. -/
theorem two_in_each_half (finite : H1) (tail : H3) (n : ℕ) (hn : 18 ≤ n) :
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ n^2 < u ∧ u < v ∧ v < n^2+n) ∧
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ n^2+n < u ∧ u < v ∧ v < (n+1)^2) := by
  by_cases small : n < 37
  · interval_cases n
    · exact ⟨⟨331,337,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨347,349,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨367,373,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨383,389,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨401,409,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨421,431,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨443,449,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨463,467,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨487,491,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨509,521,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨541,547,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨557,563,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨577,587,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨601,607,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨631,641,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨653,659,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨677,683,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨709,719,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨733,739,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨757,761,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨787,797,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨821,823,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨853,857,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨877,881,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨907,911,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨937,941,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨967,971,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨997,1009,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨1031,1033,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨1061,1063,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨1091,1093,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨1123,1129,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨1163,1171,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨1193,1201,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨1229,1231,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨1277,1279,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
    · exact ⟨⟨1297,1301,by norm_num,by norm_num,by decide,by decide,by decide⟩,
        ⟨1361,1367,by norm_num,by norm_num,by decide,by decide,by decide⟩⟩
  · have win (x : ℕ) (hx : 1331 ≤ x) :
        ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ x < u ∧ u < v ∧ (v-x)^2 < x := by
      by_cases under : x < 100000000
      · exact finite.2 x hx under
      · exact tail x (by omega)
    have start : 1331 ≤ n^2 := (by decide : 1331 ≤ 37^2).trans
      (Nat.pow_le_pow_left (by omega) 2)
    obtain ⟨u,v,pu,pv,lo,uv,w⟩ := win (n^2) start
    obtain ⟨a,b,pa,pb,ha,ab,h⟩ := win (n^2+n) (by omega)
    have left : v-n^2 < n := by
      by_contra! bad
      exact (not_le_of_gt w) (Nat.pow_le_pow_left bad 2)
    have right : b-(n^2+n) < n+1 := by
      by_contra! bad
      have hsq := Nat.pow_le_pow_left bad 2
      nlinarith
    exact ⟨⟨u,v,pu,pv,lo,uv,by omega⟩,⟨a,b,pa,pb,ha,ab,by nlinarith [Nat.sub_add_cancel (ha.trans ab).le]⟩⟩

end OMA.R_oeis_a283225_R2

