import OMAReductions.R_oeis_a260577_R1

namespace OMA.DivisorMajority
open OMA.S_oeis_a260577

private instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

/-- Initial values also tabulated by Peter J. C. Moses (OEIS A260577). -/
private def terms : List ℕ :=
  [4,15,16,20,21,24,27,28,30,32,33,36,39,42,45,48,52,54,55,56,57,63,64,66,68]

private def term (i : ℕ) : ℕ := terms[i]?.getD 0

private theorem ranks : ∀ i : Fin 25, P (term i) ∧ Nat.count P (term i) = i.val := by
  decide +kernel

private theorem nth_prefix {i : ℕ} (hi : i < 25) : Nat.nth P i = term i := by
  obtain ⟨hp,rank⟩ := ranks ⟨i,hi⟩
  have h := Nat.nth_count hp
  simpa only [rank] using h

private theorem majority : ∀ x : Fin 26, 6 ≤ x.val →
    x.val ≤ 2 * ((Finset.range x.val).filter fun i => 3 ∣ term i).card := by
  decide +kernel

/-- In every prefix of lengths six through twenty-five, at least half the
entries are divisible by three. -/
theorem finite_majority : OMA.R_oeis_a260577_R1.H1 := by
  intro x hx h25
  have eq : ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i) =
      ((Finset.range x).filter fun i => 3 ∣ term i) := by
    apply Finset.filter_congr
    intro i hi
    rw [nth_prefix (lt_of_lt_of_le (Finset.mem_range.mp hi) h25)]
  rw [eq]
  exact majority ⟨x,by omega⟩ hx

end OMA.DivisorMajority

namespace OMA.DivisorMajority
open OMA.S_oeis_a260577

private theorem d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by
  simp [d,hp.divisors,hp.ne_one.symm]

private theorem four_divisors {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    4 ≤ d (a*b) := by
  have ax : a < a*b := by nlinarith
  have bx : b < a*b := by nlinarith
  have cx : 1 < a*b := by omega
  have h : ({1,a,b,a*b} : Finset ℕ) ⊆ (a*b).divisors := by
    intro n hn
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp
  have card : ({1,a,b,a*b} : Finset ℕ).card = 4 := by
    simp [hab,ne_of_lt ha,ne_of_lt hb,ne_of_lt cx,ne_of_lt ax,ne_of_lt bx]
  exact card ▸ Finset.card_le_card h

/-- A composite number with fewer than four divisors is the square of a prime. -/
private theorem small_composite {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hd : d n < 4) :
    ∃ r, r.Prime ∧ n = r*r := by
  let r := n.minFac
  have pr : r.Prime := Nat.minFac_prime (by omega)
  have lt : r < n := (Nat.not_prime_iff_minFac_lt hn).mp hc
  obtain ⟨s,fac⟩ := Nat.minFac_dvd n
  change n = r*s at fac
  have hs : 1 < s := by by_contra! le; interval_cases s <;> simp_all
  have er : r=s := by
    by_contra ne
    exact (not_lt_of_ge (four_divisors pr.one_lt hs ne)) (fac ▸ hd)
  exact ⟨r,pr,by simpa only [← er] using fac⟩

private theorem two_primes_factors {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (ha : 1 < a) (ab : a < b) (h : a*b=p*q) : a=p ∧ b=q := by
  have div : p ∣ a*b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp div with ⟨c,ac⟩ | ⟨c,bc⟩
  · have h' : c*b=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h,ac]; ring)
    have db : b ∣ q := h' ▸ dvd_mul_left b c
    have eq := (hq.eq_one_or_self_of_dvd b db).resolve_left (by omega)
    subst b
    exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos h,rfl⟩
  · have h' : a*c=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h,bc]; ring)
    have da : a ∣ q := h' ▸ dvd_mul_right a c
    have eq := (hq.eq_one_or_self_of_dvd a da).resolve_left (by omega)
    subst a
    have ep : b = p := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [Nat.mul_comm] using h)
    omega

/-- Among products of two distinct primes, the only member for which adding
four gives a composite is 21, where it gives 25. -/
theorem semiprime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q) :
    P (p*q) ↔ (p*q+4).Prime ∨ (p=3 ∧ q=7) := by
  have dd : d (p*q)=4 := by
    change (p*q).divisors.card = 4
    rw [(Nat.coprime_primes hp hq).mpr (by omega) |>.card_divisors_mul]
    change d p * d q = 4
    rw [d_prime hp,d_prime hq]
  change (0 < p*q ∧ d (p*q + d (p*q)) < d (p*q)) ↔ _
  rw [dd]
  constructor
  · rintro ⟨_,hd⟩
    by_cases prime : (p*q+4).Prime
    · exact Or.inl prime
    obtain ⟨r,hr,sq⟩ := small_composite (by omega) prime hd
    have p2 := hp.two_le
    have q2 := hq.two_le
    have r4 : 4 ≤ r := by
      by_contra! h
      interval_cases r <;> nlinarith
    have diff : (r-2)*(r+2) = p*q := by
      have e : r-2+2=r := by omega
      nlinarith only [sq, congrArg (fun v : ℕ => v*(r+2)) e]
    obtain ⟨left,right⟩ := two_primes_factors hp hq pq (by omega) (by omega) diff
    have cover : 3 ∣ p ∨ 3 ∣ r ∨ 3 ∣ q := by omega
    have toThree {s : ℕ} (pr : s.Prime) (div : 3∣s) : s=3 :=
      ((pr.eq_one_or_self_of_dvd 3 div).resolve_left (by decide)).symm
    rcases cover with a | b | c
    · have eq := toThree hp a
      exact Or.inr ⟨eq,by omega⟩
    · have := toThree hr b
      omega
    · have := toThree hq c
      omega
  · rintro (prime | ⟨rfl,rfl⟩)
    · exact ⟨Nat.mul_pos hp.pos hq.pos,by rw [d_prime prime]; decide⟩
    · decide +kernel

end OMA.DivisorMajority

namespace OMA.DivisorMajority
open OMA.S_oeis_a260577 Finset

/-- Products of two distinct primes at most the given cutoff. -/
noncomputable def semiprimesLE (X : ℕ) : Finset ℕ := by
  classical exact (range (X+1)).filter fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p*q=n

private theorem mem_semiprimesLE {n X : ℕ} :
    n ∈ semiprimesLE X ↔ n ≤ X ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p*q=n := by
  classical simp [semiprimesLE]

noncomputable def semiprimeTermsLE (X : ℕ) : Finset ℕ := by
  classical exact (semiprimesLE X).filter P

/-- Except for 21, translation by four injects the semiprime terms into primes. -/
theorem semiprime_terms_le_prime_count (X : ℕ) :
    (semiprimeTermsLE X).card ≤ (X+4).primeCounting + 1 := by
  classical
  let A := semiprimeTermsLE X
  have s : (A.erase 21).image (·+4) ⊆ (X+4).primesLE := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    obtain ⟨hne,hm⟩ := mem_erase.mp hn
    obtain ⟨hn,hP⟩ := mem_filter.mp (show n∈(semiprimesLE X).filter P from hm)
    obtain ⟨le,p,q,hp,hq,lt,rfl⟩ := mem_semiprimesLE.mp hn
    refine Nat.mem_primesLE.mpr ⟨by omega,?_⟩
    rcases (semiprime_iff hp hq lt).mp hP with r|⟨rfl,rfl⟩
    · exact r
    · contradiction
  have h := card_le_card s
  rw [card_image_of_injective _ (fun a b h => Nat.add_right_cancel h),
    Nat.primesLE_card_eq_primeCounting] at h
  by_cases inA : 21 ∈ A
  · change A.card ≤ _
    rw [←card_erase_add_one inA]
    omega
  · simpa [erase_eq_of_notMem inA,A] using h.trans (Nat.le_add_right _ 1)

private def fibre (p : Nat.Primes) (X : ℕ) : Finset ℕ :=
  (((X/p.val).primesLE) \ (p.val.primesLE)).image (p.val * ·)

private theorem fibre_spec {p : Nat.Primes} {n X : ℕ} :
    n ∈ fibre p X ↔ ∃ q : ℕ, q.Prime ∧ p.val<q ∧ p.val*q=n ∧ n≤X := by
  simp only [fibre,mem_image,mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨q,⟨⟨le,hq⟩,hne⟩,rfl⟩
    exact ⟨q,hq,by grind,rfl,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le p.prop.pos).mp le⟩
  · rintro ⟨q,hq,lt,rfl,le⟩
    exact ⟨q,⟨⟨(Nat.le_div_iff_mul_le p.prop.pos).mpr (by simpa [Nat.mul_comm] using le),hq⟩,by grind⟩,rfl⟩

private theorem fibres_bound (s : Finset Nat.Primes) (X : ℕ) :
    (∑ p∈s, (fibre p X).card) ≤ (semiprimesLE X).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro n hn
    obtain ⟨p,_,hn⟩ := mem_biUnion.mp hn
    obtain ⟨q,hq,lt,eq,le⟩ := fibre_spec.mp hn
    exact mem_semiprimesLE.mpr ⟨le,p,q,p.prop,hq,lt,eq⟩
  · intro p _ t _ neq
    apply disjoint_left.mpr
    intro n hp ht
    obtain ⟨q,hq,lq,eq,_⟩ := fibre_spec.mp hp
    obtain ⟨u,hu,lu,eq',_⟩ := fibre_spec.mp ht
    exact neq (Subtype.ext (OMA.DivisorMajority.two_primes_factors t.prop hu lu p.prop.one_lt lq (eq.trans eq'.symm)).1)

private theorem fibre_count (p : Nat.Primes) (X : ℕ) :
    (X/p.val).primeCounting ≤ (fibre p X).card + p.val.primeCounting := by
  have h := le_card_sdiff (p.val.primesLE) ((X/p.val).primesLE)
  simp only [Nat.primesLE_card_eq_primeCounting] at h
  rw [fibre,card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left p.prop.pos h)]
  omega


open Filter Real Topology

/-- A fixed number of discarded primes does not change Chebyshev's lower bound
up to a constant factor. -/
private theorem pi_floor_lower (C : ℕ) : ∀ᶠ x : ℝ in atTop,
    (log 2 / 2) * x ≤ ((⌊x⌋₊.primeCounting:ℝ) - C) * log x := by
  have pos : 0 < log (2:ℝ) := log_pos (by norm_num)
  have fac : 0 < (C:ℝ)+1 := by positivity
  have tiny := isLittleO_log_id_atTop.bound (show 0 < log 2 / (4*((C:ℝ)+1)) by positivity)
  filter_upwards [tiny, eventually_ge_atTop (8:ℝ)] with x hx hx8
  have x1 : 1<x := by linarith
  have lx := log_pos x1
  simp only [Real.norm_eq_abs,abs_of_pos lx, id_eq, abs_of_pos (by linarith : 0<x)] at hx
  have cut : log x * (4*((C:ℝ)+1)) ≤ log 2 * x := by
    simpa [div_mul_eq_mul_div] using (le_div_iff₀ (by positivity : 0<4*((C:ℝ)+1))).mp
      (show log x ≤ (log 2*x)/(4*((C:ℝ)+1)) by simpa [div_mul_eq_mul_div] using hx)
  have shift : log (x+2) ≤ log 2 + log x := by
    rw [←log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have low := (div_le_iff₀ lx).mp (Chebyshev.pi_ge' x1)
  nlinarith only [cut,shift,low,mul_nonneg (sub_nonneg.mpr hx8) pos.le]

private theorem fibre_weight (p : Nat.Primes) : ∀ᶠ N : ℕ in atTop,
    (log 2/2)*(N:ℝ)*(1/(p.val:ℝ)) ≤ ((fibre p N).card:ℝ)*log N := by
  have pp : 0<(p.val:ℝ) := by exact_mod_cast p.prop.pos
  have p1 : 1≤(p.val:ℝ) := by exact_mod_cast p.prop.one_le
  have tends : Tendsto (fun N : ℕ => (N:ℝ) / p.val) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const pp
  filter_upwards [tends.eventually (pi_floor_lower p.val.primeCounting),
    tends.eventually (eventually_gt_atTop (1:ℝ))] with N h big
  simp only [Nat.floor_div_natCast,Nat.floor_natCast] at h
  have cmp : ((N/p.val).primeCounting:ℝ) ≤ (fibre p N).card + (p.val.primeCounting:ℝ) :=
    by exact_mod_cast fibre_count p N
  have lx := (log_pos big).le
  have lc := log_le_log (zero_lt_one.trans big)
    (div_le_self (Nat.cast_nonneg N) p1)
  calc
    _ = (log 2/2)*((N:ℝ)/p.val) := by ring
    _ ≤ _ := h
    _ ≤ ((fibre p N).card:ℝ) * log ((N:ℝ)/p.val) :=
      mul_le_mul_of_nonneg_right (by linarith only [cmp]) lx
    _ ≤ _ := mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg _)

private theorem terms_weight : ∀ᶠ N : ℕ in atTop,
    ((semiprimeTermsLE N).card:ℝ)*log N ≤ (2*(log 4+1)+1)*(N:ℝ) := by
  have t : Tendsto (fun N : ℕ => (N:ℝ)+4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [t.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 4] with N h n4
  have r4 : (4:ℝ) ≤ N := by exact_mod_cast n4
  have n1 : (1:ℝ)<N := by linarith
  have nl := (log_pos n1).le
  have lp := log_pos (by linarith : (1:ℝ)<(N:ℝ)+4)
  have le := (le_div_iff₀ lp).mp h
  rw [show (N:ℝ)+4=((N+4:ℕ):ℝ) by norm_num, Nat.floor_natCast] at le
  push_cast at le
  have cmp : ((semiprimeTermsLE N).card:ℝ) ≤ ((N+4).primeCounting:ℝ)+1 :=
    by exact_mod_cast semiprime_terms_le_prime_count N
  have cl := log_le_log (by linarith : (0:ℝ)<N) (by linarith : (N:ℝ)≤N+4)
  have e := mul_le_mul_of_nonneg_left cl (Nat.cast_nonneg ((N+4).primeCounting) : 0≤ (Nat.primeCounting (N+4):ℝ))
  have lpos : 0 ≤ log (4:ℝ)+1 := by positivity
  have sh := mul_nonneg lpos (sub_nonneg.mpr r4)
  nlinarith only [mul_le_mul_of_nonneg_right cmp nl,le,e,sh,log_le_sub_one_of_pos (by linarith : (0:ℝ)<N)]

/-- The fraction of all products of two distinct primes up to N that belong to
A260577 tends to zero. The denominator counts each product once. -/
theorem semiprime_relative_density_zero :
    Tendsto (fun N : ℕ => ((semiprimeTermsLE N).card:ℝ)/(semiprimesLE N).card) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := 2*(log 4+1)+1
  let c := log 2/2
  have cp : 0<c := by dsimp [c]; positivity
  have Cp : 0<C := by dsimp [C]; positivity
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, C/(ε*c)< ∑ p∈s, (1/(p.val:ℝ)) := by
    by_contra! bounded
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) bounded)
  have per := (eventually_all_finset s).mpr fun p _ => fibre_weight p
  filter_upwards [per,terms_weight,eventually_ge_atTop 2] with N hp hn n2
  have n1 : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have npos := zero_lt_one.trans n1
  have nl := log_pos n1
  have w : c*(N:ℝ)*(∑ p∈s, (1/(p.val:ℝ))) ≤ ((semiprimesLE N).card:ℝ)*log N := by
    calc
      _ = ∑ p∈s, c*(N:ℝ)*(1/(p.val:ℝ)) := mul_sum ..
      _ ≤ ∑ p∈s, ((fibre p N).card:ℝ)*log N := sum_le_sum hp
      _ = ((∑ p∈s, (fibre p N).card:ℕ):ℝ)*log N := by rw [Nat.cast_sum, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fibres_bound s N) nl.le
  have hh := (div_lt_iff₀ (mul_pos he cp)).mp hs
  have strict : C*(N:ℝ) < ε*(((semiprimesLE N).card:ℝ)*log N) := by
    calc
      _ < ((∑ p∈s, (1/(p.val:ℝ)))*(ε*c))*(N:ℝ) := mul_lt_mul_of_pos_right hh npos
      _ = ε*(c*(N:ℝ)*(∑ p∈s, (1/(p.val:ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w he.le
  have small : ((semiprimeTermsLE N).card:ℝ) < ε*((semiprimesLE N).card:ℝ) := by
    apply lt_of_mul_lt_mul_right (a := log N) _ nl.le
    simpa only [mul_assoc] using lt_of_le_of_lt hn strict
  have den : 0<((semiprimesLE N).card:ℝ) := by
    by_contra! nz
    have := mul_nonpos_of_nonneg_of_nonpos he.le nz
    linarith [Nat.cast_nonneg (semiprimeTermsLE N).card (α:=ℝ)]
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) den.le)] using
    (div_lt_iff₀ den).mpr small

end OMA.DivisorMajority

namespace Shevelev
open Finset

private theorem allowed_card {l p : ℕ} (hl : l.Prime) (ho : 2<l) (cp : ¬l∣p) :
    letI : NeZero l := ⟨hl.ne_zero⟩
    ((univ : Finset (ZMod l)).filter fun x => x≠0 ∧ (p : ZMod l)*x+4≠0).card = l-2 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  let : Fact l.Prime := ⟨hl⟩
  have hp : (p : ZMod l) ≠ 0 := fun eq => cp ((ZMod.natCast_eq_zero_iff p l).mp eq)
  have h4 : (4 : ZMod l) ≠ 0 := by
    intro z
    have dv : l ∣ (4:ℕ) := (ZMod.natCast_eq_zero_iff 4 l).mp z
    rcases hl.dvd_mul.mp (show l ∣ 2*2 from dv) with h|h <;>
      exact (not_le.mpr ho) (Nat.le_of_dvd (by decide) h)
  let y := -(4:ZMod l)/p
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr h4) hp
  have zero (x : ZMod l) : (p:ZMod l)*x+4=0 ↔ x=y := by
    change (p : ZMod l)*x+4=0 ↔ x= -(4:ZMod l)/p
    rw [eq_div_iff hp]; constructor <;> intro h <;> linear_combination h
  have sets : (univ.filter fun x : ZMod l => x≠0 ∧ (p:ZMod l)*x+4≠0) = (univ.erase 0).erase y := by
    ext x; simp [zero, and_comm]
  rw [sets, card_erase_of_mem (by simpa using hy),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

/-- Exact number of reduced candidate classes when sieving a fixed factor p together
with its companion p*q+4 at a finite family of odd primes. -/
theorem companion_crt_count (P : Finset ℕ) {p : ℕ}
    (good : ∀ l∈P, l.Prime ∧ 2<l ∧ ¬l∣p) :
    let M := ∏ l∈P,l
    ((range M).filter fun q => ∀ l∈P, ¬l∣q ∧ ¬l∣p*q+4).card = ∏ l∈P, (l-2) := by
  classical
  intro M
  let m (i : P) := i.val
  have hi (i : P) := good i.val i.property
  have (i : P) : NeZero (m i) := ⟨(hi i).1.ne_zero⟩
  have cp : Pairwise (fun i j : P => (m i).Coprime (m j)) := by
    intro i j neq
    exact (Nat.coprime_primes (hi i).1 (hi j).1).mpr (fun h => neq (Subtype.ext h))
  let K := ∏ i : P, m i
  have hk : K=M := by exact Finset.prod_attach P id
  have : NeZero K := ⟨(prod_pos fun i _ => (hi i).1.pos).ne'⟩
  let φ := ZMod.prodEquivPi m cp
  let box (i : P) := (univ : Finset (ZMod (m i))).filter fun x => x≠0 ∧ (p : ZMod (m i))*x+4≠0
  let A := Fintype.piFinset box
  have map_q (q : ℕ) (i : P) : φ (q : ZMod K) i = (q : ZMod (m i)) := by
    rw [ZMod.prodEquivPi_apply,map_natCast]
  have allowed (q : ℕ) : φ (q : ZMod K) ∈ A ↔ ∀ l∈P, ¬l∣q ∧ ¬l∣p*q+4 := by
    simp only [A,Fintype.mem_piFinset,box,mem_filter,mem_univ,true_and,map_q]
    have at_i (i : P) : ((q : ZMod (m i))≠0 ∧ (p : ZMod (m i))*q+4≠0) ↔
        ¬m i∣q ∧ ¬m i∣p*q+4 := by
      rw [←ZMod.natCast_eq_zero_iff q (m i),←ZMod.natCast_eq_zero_iff (p*q+4) (m i)]
      simp
    simp only [at_i,Subtype.forall,m]
  calc
    _ = A.card := by
      refine card_bij (fun q _ => φ (q : ZMod K)) ?_ ?_ ?_
      · intro q hq; exact (allowed q).mpr (mem_filter.mp hq).2
      · intro q hq r hr eq
        have e := (ZMod.natCast_eq_natCast_iff q r K).mp (φ.injective eq)
        exact e.eq_of_lt_of_lt (hk ▸ mem_range.mp (mem_filter.mp hq).1) (hk ▸ mem_range.mp (mem_filter.mp hr).1)
      · intro v hv
        let x := φ.symm v
        have e : φ (x.val : ZMod K)=v := by rw [ZMod.natCast_zmod_val]; exact φ.apply_symm_apply v
        exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (hk ▸ x.val_lt), (allowed _).mp (e ▸ hv)⟩,e⟩
    _ = ∏ i : P, (m i-2) := by
      rw [Fintype.card_piFinset]
      exact prod_congr rfl (fun i _ => allowed_card (hi i).1 (hi i).2.1 (hi i).2.2)
    _ = _ := Finset.prod_attach P (fun l => l-2)

end Shevelev

open Filter Finset Topology

namespace Shevelev

private theorem small_product {p : ℕ} (hp : 0<p) {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀ l∈P, l.Prime ∧ 2<l ∧ ¬l∣p) ∧
      (∏ l∈P, ((l-2:ℕ):ℝ)/(l-1:ℕ)) < ε := by
  classical
  let f (l : ℕ) : ℝ := if l.Prime ∧ p+2<l then 1/l else 0
  have div : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    apply hs.congr_atTop
    filter_upwards [eventually_gt_atTop (p+2)] with l hl
    by_cases h : l.Prime <;> simp [f,Set.indicator,h,hl]
  obtain ⟨N,hN⟩ : ∃ N : ℕ, -Real.log ε < ∑ l ∈ range N, f l := by
    by_contra! bd
    exact div (summable_of_sum_range_le (fun l => by dsimp [f]; split_ifs <;> positivity) bd)
  let P := (range N).filter fun l => l.Prime ∧ p+2<l
  have prime (l) (hl : l∈P) := (mem_filter.mp hl).2
  refine ⟨P,fun l hl => ⟨(prime l hl).1,by have := (prime l hl).2; omega,
    fun dv => by have := Nat.le_of_dvd hp dv; have := (prime l hl).2; omega⟩,?_⟩
  have mass : - Real.log ε < ∑ l∈P,(1:ℝ)/l := by simpa [P,sum_filter,f] using hN
  calc
    _ ≤ ∏ l∈P, Real.exp (-(1/(l:ℝ))) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro l hl
      have hl3 : 3≤l := by have := (prime l hl).2; omega
      have H : (3:ℝ) ≤ l := by exact_mod_cast hl3
      rw [Nat.cast_sub (by omega : 2≤l),Nat.cast_sub (by omega : 1≤l),Nat.cast_one,Nat.cast_ofNat]
      apply le_trans _ (Real.add_one_le_exp _)
      have hpos : (0:ℝ)<l := by linarith
      have hsub : (0:ℝ)<(l:ℝ)-1 := by linarith
      apply (div_le_iff₀ hsub).mpr
      field_simp
      nlinarith
    _ = Real.exp (-(∑ l∈P,(1:ℝ)/l)) := by rw [←Real.exp_sum,sum_neg_distrib]
    _ < ε := by rw [←Real.exp_log hε]; exact Real.exp_lt_exp.mpr (by linarith)

private theorem totient_primes (P : Finset ℕ) (prime : ∀ l∈P,l.Prime) :
    (∏ l∈P,l).totient = ∏ l∈P,(l-1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert l S fresh ih =>
    have hl := prime l (mem_insert_self l S)
    have hs (q : ℕ) (hq : q∈S) := prime q (mem_insert_of_mem hq)
    have cop : l.Coprime (∏ q∈S,q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hl (hs q hq)).mpr (fun e => fresh (e ▸ hq)))
    rw [prod_insert fresh,prod_insert fresh,Nat.totient_mul cop, Nat.totient_prime hl,ih hs]

/-- Under the usual prime number theorem in fixed arithmetic progressions, the
primes q with p*q+4 prime have relative density zero for every positive coefficient p.
Including q≤7 allows either ordering of the exceptional Shevelev semiprime 21. The equidistribution
hypothesis is exactly the public A269844.pnt_ap_ratio theorem. -/
theorem fixed_factor_relative_density
    (pnt_ap : ∀ {m a : ℕ}, 0 < m → a.Coprime m →
      Tendsto (fun X : ℕ => (((X+1).primesBelow.filter fun q => q%m=a%m).card:ℝ)/X.primeCounting)
        atTop (𝓝 (1/(m.totient:ℝ))))
    {p : ℕ} (hp : 0<p) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter fun q => (p*q+4).Prime ∨ q≤7).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨P,good,small⟩ := small_product hp (half_pos pos)
  let M := ∏ l∈P,l
  have mp : 0<M := prod_pos (fun l hl => (good l hl).1.pos)
  let A := (range M).filter fun q => ∀l∈P,¬l∣q ∧ ¬l∣p*q+4
  have aa : (A.card:ℝ) / M.totient < ε/2 := by
    have card : A.card=∏l∈P,(l-2) := companion_crt_count P good
    rw [card,show M.totient = ∏ l∈P,(l-1) from totient_primes _ (fun l hl => (good l hl).1),
      Nat.cast_prod,Nat.cast_prod,←prod_div_distrib]
    exact small
  have each (a : ℕ) (ha : a∈A) :
      Tendsto (fun X : ℕ => ((X.primesLE.filter fun q => q%M=a).card:ℝ)/X.primeCounting)
        atTop (𝓝 (1/(M.totient:ℝ))) := by
    have cop : a.Coprime M := Nat.coprime_prod_right_iff.mpr
      (fun l hl => ((good l hl).1.coprime_iff_not_dvd.mpr (((mem_filter.mp ha).2 l hl).1)).symm)
    simpa only [Nat.primesLE,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)] using pnt_ap mp cop
  let H (X : ℕ) := (X.primesLE.filter fun q => q%M∈A).card
  have lim : Tendsto (fun X : ℕ => (H X:ℝ)/X.primeCounting) atTop (𝓝 ((A.card:ℝ)/M.totient)) := by
    convert tendsto_finsetSum A each using 1
    · funext X
      rw [←sum_div,←Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter]
    · simp [div_eq_mul_inv]
  have limsmall : Tendsto (fun X : ℕ => ((M+8:ℕ):ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  have upper := (limsmall.add lim).eventually (gt_mem_nhds (by linarith : 0+(A.card:ℝ)/M.totient<ε))
  filter_upwards [upper] with X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hX
  have sub : (X.primesLE.filter fun q => (p*q+4).Prime ∨ q≤7) ⊆
      range (M+8) ∪ (X.primesLE.filter fun q => q%M∈A) := by
    intro q hq
    obtain ⟨inX,pr⟩ := mem_filter.mp hq
    by_cases sm : q<M+8
    · exact mem_union_left _ (mem_range.mpr sm)
    have prime := Nat.prime_of_mem_primesLE inX
    have companion := pr.resolve_right (by omega)
    apply mem_union_right _ (mem_filter.mpr ⟨inX,?_⟩)
    apply mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q mp),?_⟩
    intro l hl
    have lm : l∣M := dvd_prod_of_mem id hl
    have hle := Nat.le_of_dvd mp lm
    have qbig : l<q := by omega
    have cbig : l<p*q+4 := by have h := Nat.mul_le_mul_right q hp; omega
    have first : ¬l∣q := fun dv => by
      have eq := (prime.eq_one_or_self_of_dvd l dv).resolve_left (good l hl).1.ne_one
      omega
    have last : ¬l∣p*q+4 := fun dv => by
      have eq := (companion.eq_one_or_self_of_dvd l dv).resolve_left (good l hl).1.ne_one
      omega
    have mod := Nat.mod_modEq q M
    exact ⟨fun dv => first ((mod.dvd_iff lm).mp dv),
      fun dv => last ((((mod.mul_left p).add_right 4).dvd_iff lm).mp dv)⟩
  have count := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at count
  change _ ≤ ((M+8:ℕ):ℝ)/X.primeCounting+(H X:ℝ)/X.primeCounting
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

end Shevelev


namespace OMA.DivisorMajority
open Finset Filter Topology OMA.S_oeis_a260577

/-- For each fixed prime p, the distinct semiprime terms p*q have relative
density zero as q ranges over primes.  The hypothesis is the prime number
theorem in fixed progressions, in the form of upstream A269844.pnt_ap_ratio. -/
theorem fixed_prime_relative_density_zero
    (pnt_ap : ∀ {m a : ℕ}, 0 < m → a.Coprime m →
      Tendsto (fun X : ℕ => (((X+1).primesBelow.filter fun q => q%m=a%m).card:ℝ)/X.primeCounting)
        atTop (𝓝 (1/(m.totient:ℝ))))
    {p : ℕ} (hp : p.Prime) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter fun q => q≠p ∧ P (p*q)).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  classical
  apply squeeze_zero (fun _ => by positivity) _ (Shevelev.fixed_factor_relative_density pnt_ap hp.pos)
  intro X
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hm,ne,term⟩ := mem_filter.mp hq
  have prime := Nat.prime_of_mem_primesLE hm
  refine mem_filter.mpr ⟨hm,?_⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [Nat.mul_comm] at term ⊢
    rcases (semiprime_iff prime hp lt).mp term with k|⟨rfl,rfl⟩
    · exact Or.inl k
    · decide
  · rcases (semiprime_iff hp prime gt).mp term with k|⟨rfl,rfl⟩
    · exact Or.inl k
    · decide

end OMA.DivisorMajority

theorem OMA.solution : OMA.R_oeis_a260577_R1.H1 := OMA.DivisorMajority.finite_majority
