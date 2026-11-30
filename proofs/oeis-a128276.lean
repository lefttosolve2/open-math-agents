import OMAStatements.S_oeis_a128276

namespace PrimeGenerating
open OMA.S_oeis_a128276

/-- At every prime there is one input that simultaneously avoids all factor-pair forms. -/
theorem local_input {N : ℕ} (evenN : 2 ∣ N) (sf : Squarefree N)
    {p : ℕ} (hp : p.Prime) :
    ∃ x : ℕ, ¬p ∣ x ∧ ∀ d e : ℕ, d*e=N → ¬p ∣ d*x+e := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases divides : p ∣ N
  · refine ⟨1, hp.not_dvd_one, ?_⟩
    intro d e h bad
    rw [mul_one] at bad
    have hc := Nat.coprime_of_squarefree_mul (h ▸ sf)
    have both : p ∣ d ∧ p ∣ e := by
      rcases hp.dvd_mul.mp (h ▸ divides) with hd | he
      · exact ⟨hd,(Nat.dvd_add_iff_right hd).mpr bad⟩
      · exact ⟨(Nat.dvd_add_iff_left he).mpr bad,he⟩
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd both.1 both.2)
  · have char_ne : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      rintro rfl
      exact divides evenN
    obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare char_ne
    have hn : (N : ZMod p) ≠ 0 := fun h => divides ((ZMod.natCast_eq_zero_iff _ _).mp h)
    let x : ZMod p := -z / N
    have eqx : (N : ZMod p)*x = -z := by dsimp [x]; field_simp
    refine ⟨x.val, ?_, ?_⟩
    · intro h
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ZMod.natCast_zmod_val] at hh
      apply hz
      have zz : z = 0 := by rw [hh,mul_zero] at eqx; exact neg_eq_zero.mp eqx.symm
      rw [zz]; exact IsSquare.zero
    · intro d e h bad
      have he : (d : ZMod p)*e=N := by rw [← Nat.cast_mul,h]
      have hb := (ZMod.natCast_eq_zero_iff _ _).mpr bad
      push_cast at hb
      rw [ZMod.natCast_zmod_val] at hb
      refine hz ⟨(e : ZMod p), ?_⟩
      linear_combination eqx + x * he - (e : ZMod p)*hb

/-- Dickson applies with any finite indexing type. -/
private theorem tuple {ι : Type} [Fintype ι] (hyp : PrimeKTuple)
    (a b : ι → ℕ) (ha : ∀ i, 0 < a i)
    (loc : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i, ¬p ∣ a i*x+b i) :
    Set.Infinite {x : ℕ | ∀ i, (a i*x+b i).Prime} := by
  classical
  let E := Fintype.equivFin ι
  have hh := hyp _ (fun j => a (E.symm j)) (fun j => b (E.symm j))
    (fun j => ha _) (by
      intro p hp
      obtain ⟨x,hx⟩ := loc p hp
      refine ⟨x,?_⟩
      intro h
      obtain ⟨j,_,hj⟩ := (Nat.prime_iff.mp hp |>.dvd_finsetProd_iff _).mp h
      exact hx _ hj)
  exact hh.mono (fun x h i => by simpa using h (E i))

/-- Every even squarefree base has arbitrarily large prime extensions under Dickson. -/
theorem extensions (hyp : PrimeKTuple) {N : ℕ} (hn : 0 < N) (evenN : 2 ∣ N)
    (sf : Squarefree N) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ ∀ d e : ℕ, d*e = N*q → (d+e).Prime := by
  classical
  let D := {d // d ∈ N.divisors}
  let a : Option D → ℕ := fun i => i.elim 1 (fun d => d.val)
  let b : Option D → ℕ := fun i => i.elim 0 (fun d => N/d.val)
  have h := tuple hyp a b (by
    intro i
    cases i with
    | none => exact Nat.zero_lt_one
    | some d => exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.prop).1 hn)
    (by
      intro p hp
      obtain ⟨x,hx,hl⟩ := local_input evenN sf hp
      refine ⟨x,?_⟩
      intro i
      cases i with
      | none => simpa [a,b] using hx
      | some d => exact hl _ _ (Nat.mul_div_cancel' (Nat.mem_divisors.mp d.prop).1))
  obtain ⟨q,hq,hgt⟩ := h.exists_gt bound
  have qp : q.Prime := by simpa [a,b] using hq none
  refine ⟨q,hgt,qp,?_⟩
  have form : ∀ t u : ℕ, t*u=N → (t*q+u).Prime := by
    intro t u htu
    have htd : t ∣ N := ⟨u,htu.symm⟩
    have hpart := hq (some ⟨t,Nat.mem_divisors.mpr ⟨htd,hn.ne'⟩⟩)
    change (t*q+N/t).Prime at hpart
    rwa [← htu,Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos htd hn)] at hpart
  intro d e heq
  have hdq : q ∣ d*e := heq ▸ Nat.dvd_mul_left _ _
  rcases qp.dvd_mul.mp hdq with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have hh : (t*e)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t] using form t e (Nat.mul_right_cancel qp.pos hh)
  · have hh : (t*d)*q=N*q := by simpa only [mul_comm,mul_left_comm,mul_assoc] using heq
    simpa only [mul_comm q t,add_comm d] using form t d (Nat.mul_right_cancel qp.pos hh)

theorem conditional (hyp : PrimeKTuple) :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, OddPrimeProduct n m ∧ Good m := by
  have all : ∀ n : ℕ, ∃ m : ℕ, Odd m ∧ m.primeFactorsList.length = n ∧
      Squarefree (2*m) ∧ Good m := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by decide, by simp, by simpa using Nat.squarefree_two, ?_⟩
      intro d hd
      have hh := Nat.prime_two.eq_one_or_self_of_dvd d (by simpa using hd)
      rcases hh with rfl | rfl <;> decide
    | succ n ih =>
      obtain ⟨m,oddm,len,sf,_⟩ := ih
      have hm : 0 < m := by obtain ⟨j,hj⟩ := oddm; omega
      obtain ⟨q,hq,qp,forms⟩ := extensions hyp (by omega : 0 < 2*m) (dvd_mul_right 2 m) sf (2*m)
      have cop := (qp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hq) (Nat.le_of_dvd (by omega) h))).symm
      refine ⟨m*q,oddm.mul (qp.odd_of_ne_two (by omega)), ?_, ?_, ?_⟩
      · rw [(Nat.perm_primeFactorsList_mul hm.ne' qp.ne_zero).length_eq,
          List.length_append,Nat.primeFactorsList_prime qp,len]
        rfl
      · rw [← mul_assoc, Nat.squarefree_mul cop]
        exact ⟨sf,(Nat.prime_iff.mp qp).squarefree⟩
      · intro d hd
        apply forms
        rw [mul_assoc]
        exact Nat.mul_div_cancel' hd
  intro n _
  obtain ⟨m,h1,h2,_,h3⟩ := all n
  exact ⟨m,⟨h1,h2⟩,h3⟩

end PrimeGenerating

namespace A128276Factorization
open OMA.S_oeis_a128276

theorem squarefree_of_good {m : ℕ} (hm : 0 < m) (h : Good m) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  rintro p hp ⟨k,hk⟩
  have hkpos : 0 < k := by by_contra! h0; simp [show k=0 by omega] at hk; omega
  have eq : p*(2*p*k)=2*m := by rw [hk]; ring
  have dvd : p ∣ 2*m := ⟨_,eq.symm⟩
  have pp := h p dvd
  rw [← Nat.eq_div_of_mul_eq_right hp.ne_zero eq] at pp
  have pd : p ∣ p+(2*p*k) := dvd_add (dvd_refl p) (by use 2*k; ring)
  rcases pp.eq_one_or_self_of_dvd p pd with bad | bad
  · exact hp.ne_one bad
  · have hp0 := hp.pos
    have hpos : 0 < 2*p*k := by positivity
    omega

/-- The three smallest odd prime factors are 3, 5 and 7. -/
def H1 : Prop := ∀ r q : ℕ, r.Prime → q.Prime → 7 < r → r < q →
  105*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=210*r*q ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

/-- All other strictly increasing five-tuples of odd primes. -/
def H2 : Prop := ∀ a b c r q : ℕ, a.Prime → b.Prime → c.Prime → r.Prime → q.Prime →
  3 ≤ a → a < b → b < c → c < r → r < q → (a ≠ 3 ∨ b ≠ 5 ∨ c ≠ 7) →
  a*b*c*r*q ≤ 2*10^9 → ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128276.main := by
  intro first rest
  refine ⟨?_,PrimeGenerating.conditional⟩
  intro m bound oddprod good
  obtain ⟨oddm,hl⟩ := oddprod
  have hm : 0 < m := by obtain ⟨z,hz⟩ := oddm; omega
  have sf := squarefree_of_good hm good
  have distinct := (Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp sf
  have sorted := (Nat.primeFactorsList_sorted m).pairwise
  have product := Nat.prod_primeFactorsList hm.ne'
  have plist : ∀ u ∈ m.primeFactorsList, Nat.Prime u := fun u h => Nat.prime_of_mem_primeFactorsList h
  obtain ⟨a,l₁,ha,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨b,l₂,hb,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c,l₃,hc,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨r,l₄,hr,hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨q,l₅,hq,hl⟩ := List.length_eq_succ_iff.mp hl
  have hnil := List.length_eq_zero_iff.mp hl
  rw [← ha,← hb,← hc,← hr,← hq,hnil] at distinct sorted product plist
  simp [List.pairwise_cons] at distinct sorted
  have pa := plist a (by simp)
  have pb := plist b (by simp)
  have pc := plist c (by simp)
  have pr := plist r (by simp)
  have pq := plist q (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one] at product
  have eqm : a*b*c*r*q=m := by simpa only [mul_assoc] using product
  have na : a ≠ 2 := by
    rintro rfl
    obtain ⟨z,hz⟩ := oddm
    omega
  have age : 3 ≤ a := by have := pa.two_le; omega
  have ord : a<b ∧ b<c ∧ c<r ∧ r<q := by grind
  have obs : ∃ d e t : ℕ, d*e=2*m ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
    by_cases special : a=3 ∧ b=5 ∧ c=7
    · obtain ⟨rfl,rfl,rfl⟩ := special
      have eqm' : 105*r*q=m := eqm
      rw [← eqm'] at bound ⊢
      convert first r q pr pq ord.2.2.1 ord.2.2.2 bound using 1
      ring_nf
    · rw [← eqm] at bound ⊢
      exact rest a b c r q pa pb pc pr pq age ord.1 ord.2.1 ord.2.2.1 ord.2.2.2
        (by tauto) bound
  obtain ⟨d,e,t,hde,ht,_,hlt,hdiv⟩ := obs
  have hd : d ≠ 0 := by rintro rfl; simp at hde; omega
  have pp := good d ⟨e,hde.symm⟩
  rw [← Nat.eq_div_of_mul_eq_right hd hde] at pp
  rcases pp.eq_one_or_self_of_dvd t hdiv with ht'|ht' <;> omega

end A128276Factorization

/-!
A modular sieve with one bit for each possible product of the two largest primes.
Byte-packed inverses propose residue classes. Each class is explicitly tested
against its linear form before the sieve removes it.
-/
namespace ThreePrimeSieve

private abbrev Pair := ℕ × ℕ
private abbrev Table := ℕ × ℕ

private def strike (p : ℕ) (inverse : ℕ) (de : Pair) : ℕ :=
  let j := (p - (de.2 * ((inverse >>> (8*(de.1%p))) % 256)) % p) % p
  if (de.1*j+de.2) % p = 0 then 2^j else 0

private def bad (cut p : ℕ) (inverse : ℕ) (ds : List Pair) : ℕ :=
  ds.foldr (fun de acc => strike p inverse de ||| acc) (if p ≤ cut then 1 else 0)

private theorem strike_false {p q : ℕ} (tab : ℕ) {de : Pair}
    (no : ¬p ∣ de.1*q+de.2) : (strike p tab de).testBit (q%p) = false := by
  unfold strike
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_two_pow]
    apply decide_eq_false
    intro he
    rw [he] at h
    have eq := ((Nat.mod_modEq q p).mul_left de.1).add (Nat.ModEq.refl de.2)
    exact no (Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm eq) h))
  · simp

private theorem bad_false {cut p q : ℕ} (tab : ℕ)
    (nonzero : p ≤ cut → ¬p ∣ q) (ds : List Pair)
    (no : ∀ de ∈ ds, ¬p ∣ de.1*q+de.2) :
    (bad cut p tab ds).testBit (q%p) = false := by
  induction ds with
  | nil =>
    by_cases small : p ≤ cut
    · have nz : q%p ≠ 0 := fun h => nonzero small (Nat.dvd_of_mod_eq_zero h)
      change (if p ≤ cut then 1 else 0 : ℕ).testBit (q%p) = false
      rw [if_pos small]
      change (2^0 : ℕ).testBit (q%p) = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm nz)
    · simp [bad,small]
  | cons x xs ih =>
    change ((strike p tab x) ||| bad cut p tab xs).testBit _ = false
    rw [Nat.testBit_or,strike_false tab (no _ (by simp)),ih (by simp_all)]
    rfl

/-- Replicate one period by a single integer division and multiplication. -/
private def tiled (bits w n : ℕ) : ℕ :=
  ((2^(w*n)-1)/(2^w-1)) * (bits % 2^w)

private def geom (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^w*geom w n+1

private theorem geom_spec (w n : ℕ) :
    (2^w-1)*geom w n+1=2^(w*n) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,show w*(n+1)=w*n+w by ring,pow_add]
    have h : 1 ≤ (2:ℕ)^w := Nat.one_le_pow _ _ (by decide)
    calc
      _ = (2^w)*((2^w-1)*geom w n)+((2^w-1)+1) := by ring
      _ = (2^w)*((2^w-1)*geom w n+1) := by rw [Nat.sub_add_cancel h]; ring
      _ = _ := by rw [ih]; ring

private theorem tiled_keeps {bits w q n : ℕ} (hw : 0<w) (bound : q<w*n)
    (on : bits.testBit (q%w) = true) : (tiled bits w n).testBit q = true := by
  let b := bits % 2^w
  have hb : b < 2^w := Nat.mod_lt _ (by positivity)
  have p : 0 < 2^w-1 := by have := Nat.one_lt_two_pow hw.ne'; omega
  have eq := geom_spec w n
  have det : (2^w-1)*geom w n = 2^(w*n)-1 := by omega
  change (((2^(w*n)-1)/(2^w-1))*b).testBit q = true
  rw [← det,Nat.mul_div_cancel_left _ p]
  have bOn : b.testBit (q%w) = true := by
    simp [b,Nat.testBit_mod_two_pow,Nat.mod_lt q hw,on]
  clear on eq det
  induction n generalizing q with
  | zero => simp at bound
  | succ n ih =>
    rw [geom,add_mul,one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hb]
    split <;> rename_i h
    · simpa [Nat.mod_eq_of_lt h] using bOn
    · apply ih
      · rw [Nat.mul_succ] at bound; omega
      · rwa [← Nat.mod_eq_sub_mod (by omega : w ≤ q)]

private def stage (cut off : ℕ) (ds : List Pair) (hi : ℕ) (row : Table) (acc : ℕ) : ℕ :=
  let p := row.1
  let k := (hi+off%p)/p+1
  if 2 ≤ p ∧ p ≤ 229 ∧ hi+off%p < p*k then
    let permitted := (2^p-1) ^^^ bad cut p row.2 ds
    acc &&& (tiled permitted p k >>> (off%p))
  else acc

private theorem stage_keeps {cut off i hi acc : ℕ} (ds : List Pair) (row : Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (stage cut off ds hi row acc).testBit i = true := by
  unfold stage
  dsimp only
  split <;> rename_i h
  · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    refine ⟨alive,tiled_keeps (by omega : 0<row.1) (by omega) ?_⟩
    have hs : (off%row.1+i)%row.1=(off+i)%row.1 := by simp [Nat.add_mod]
    rw [hs]
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
        bad_false row.2 (unit _ h.1) ds (no _ h.1 h.2.1)]
    simp [Nat.mod_lt _ (by omega : 0 < row.1)]
  · exact alive

private def sieve (cut off : ℕ) (ds : List Pair) (hi : ℕ) : List Table → ℕ → ℕ
  | [], acc => acc
  | row::rows, acc =>
    sieve cut off ds hi rows (stage cut off ds hi row acc)

private theorem sieve_keeps {cut off i hi acc : ℕ} (ds : List Pair) (rows : List Table)
    (unit : ∀ p : ℕ, 2 ≤ p → p ≤ cut → ¬p ∣ (off+i)) (le : i ≤ hi) (alive : acc.testBit i = true)
    (no : ∀ p : ℕ, 2 ≤ p → p ≤ 229 → ∀ de ∈ ds, ¬p ∣ de.1*(off+i)+de.2) :
    (sieve cut off ds hi rows acc).testBit i = true := by
  induction rows generalizing acc with
  | nil => exact alive
  | cons r rs ih =>
    simp only [sieve]
    exact ih (stage_keeps ds r unit le alive no)

private def pairs : List ℕ → List Pair
  | [] => [(1,1)]
  | f::fs => (pairs fs).flatMap fun (d,e) => [(f*d,e),(d,f*e)]

private theorem pairs_sound (fs : List ℕ) : ∀ de ∈ pairs fs, de.1*de.2=fs.prod := by
  induction fs with
  | nil => simp [pairs]
  | cons f fs ih =>
    intro de h
    obtain ⟨⟨d,e⟩,hd,he⟩ := List.mem_flatMap.mp h
    have eq := ih _ hd
    change d*e = fs.prod at eq
    simp at he
    rcases he with rfl|rfl <;> simp [mul_left_comm,mul_assoc,eq]

private def tables : List Table := [
  (2, 0x100),
  (3, 0x20100),
  (5, 0x402030100),
  (7, 0x6030205040100),
  (11, 0xa05070802090304060100),
  (13, 0xc06040305020b080a09070100),
  (17, 0x10080b040a0e0c020f0503070d06090100),
  (19, 0x1209060e0f03080702110c0b1004050d0a0100),
  (23, 0x160b0f1109130d14051002150712030a040e06080c0100),
  (29, 0x1c0e130717180412101a150c14021b091108030d0b190506160a0f0100),
  (31, 0x1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100),
  (37, 0x24120c0916061517040b0a03111d201e0d02231807050814221b1a210e101f0f1c19130100),
  (41, 0x28141b0a0822230509041a1116261e170c191c02270d101d120b0313180f2520240607211f0e150100),
  (43, 0x2a150e2011070610131e271921031408051f090f02291c220c262317280a12040d181b25241a0b1d160100),
  (47, 0x2e171f231c2714291a0e112b120a192c0b0d2a072620022d0f09280522240316251d041e2115061b08130c10180100),
  (53, 0x341a230d152c0f212f2518160422072b1c32272d050c170b240233112a1e2930080e03190a2e13311f1d10061426092028121b0100),
  (59, 0x3a1d272c2f312a160d3510360915370b34241f380e08291b2122182802391323191a2012332d031c170730042632052b062e25110a0c0f141e0100),
  (61, 0x3c1e140f0c0a1a261b060b050e0d04132b2c10031d2435212707092515023b28183436161c0819203a2d11122a39302f38323722172333312e291f0100),
  (67, 0x42211632280b131934140627242b3a2e3f1a070a3303203508123e371e1d361702412c0d26250c05313b0e234010393c29041509181f1c3d2f0f2a30381b112d220100),
  (71, 0x46232f350e3b0a3e3f073a413c05341f194338271b1d2544111e1526161a10332b300245171c14372d312132293603222a2c200f042e2813420b060d4008093d0c391218240100),
  (73, 0x482418121d0c3409083335061c1a22291e04173e423f1303230e1b0d051128392a0f190247303a1f102138443c2e3b2646360a070b32452b20272f2d4314164140153d2c3731250100),
  (79, 0x4e271a3b3f0d2d4523472b2e063e154a4139364b0f3d18173c03261f31321c2543480944201b024d342f0b46070c2a331d1e30294c13383712400419160e053a11492124082c0a2242101435280100),
  (83, 0x5229373e2145471f2e3a0f4c334d0b392717301d4f31122649432b50142f0846053d40354a18113802511b423b091e13164e0d4b243f0328100a2d41220436233c2c1a48062007441925340c0e32151c2a0100),
  (89, 0x582c3b16474a260b4f5008252913533244540e2848043a3f204138362e5642193e223d2a0c0749140d243c02571d354c4510524d2f1c371b4017032b232118391a1f5511314b0515270646303451090a4e330f12431e2d0100),
  (97, 0x603020183a10530c2b1d2c08525a54063946333f3c163b041f294f2d0a2a19032f4d24234c4a5c501a1e090b1c4e21025f40134556584347110517153e3d14325e483757341238425d264b25222e1b285b0d070f59354436550e51274941310100),
  (101, 0x643243191454483f380a372a1f244a525f1c5505184e4f15044256125e250d2934624b0e1e5d2c35200c36275c5a3a3d44026321282b0b093e2f594530390847571a03313c584007530f23615016174d60104906131b41463b2e5b2d261d11514c22330100),
  (103, 0x6633224d29112c5a50481c3c5f16302d06284124310e5e1e46633d0b47185d4a4e03321440544212054c5b07102f2e0f15230265445258393857600c1b6255251327533564191d0a4f205c2a04214909593643263f613a3751082b4b1f170d3b563e1a45340100),
  (107, 0x6a35475040593d285f2044624a5439142c652d1038225d314d25672a3b52450a5e1637681a4c60083c1c66111364424e185c5648026923150f531d2907585a054f2f630b1f510334550d612619304104461e3a0e49335b3e063f5732172109274b0c432e122b1b24360100),
  (109, 0x6c36241b57121f440c62630943461d222006563153685a3b3d5804230f45071121101c03352b5f4f656026342e2d335414552f2c25026b48413e1859193a403f39470d081e0e42386a515d4c5c66285e4a6915303213051a3c17674d4b50272a640a0b61294e5b165249370100),
  (113, 0x70384b1c2d5e100e194f292f1a080f075d456b602b4d3650090d2e044a40333c5967475b3a6e54300b4e155f051b0c28533d1f3f51174c026f255a203252341e4965566c125c2366411d0337162a0a18353e31276d436468213b244611062c146a62695742482258636113445526390100),
  (127, 0x7e3f2a5f4c15126f0e26174a27096e7770071413064b0b2542532f442337567b32381d43180a0d4960033e654f451b5239217a6973571e223151635b662b027d5419241c2e4e5d61280c16055e462d643a301a417c1f367275673c62474d0429485c3b502c3d5a7434796c6b780f0811765835685971106d6a332055400100),
  (131, 0x824157621a6d38311d0d77780a1c605a4d503e486a7d4a3c6e05610e0930262d7f6874282e1f2f24733543802025271e083771442a7232076c466f1849134f5802812b34703a6b143d177c5111593f124c7b655c5e6303404e105f5464555b0f1b04565d537a75227e15473906193b453336292367790b0c7666524b1669212c420100),
  (137, 0x88445b22527227114c2970391558494d082624590d3883617e4f472c5569356b53045a13251207710a4b561c468666757b3f5e6c1f6884160c6f4179805f327a3b6e5c02872d1b4e0f572a0910481a7d7305216a1d2b4a0e142303436d333e7f18827764762f85361e5420345d423a0b2806517c306563813c4031745019603d78621737672e450100),
  (139, 0x8a452e686f1777346c7d65512081251a313675845678066e321024867358820d505e871b0f8039423d2b2a3c6903443711196d0876123043277f6a2c29414b4c3e28382f02895c53634d3f404a625f210c64485b7915831e727a544788224f61604e49520b7c70042d3b7e09331805677b591d8513350716555a71660a6b3a260e1f5714741c235d460100),
  (149, 0x944a6325777c555d21861b3e7e758b79235b2f434e58881f8f3f0b8571901887095c117804622a6c6d27612c6044135a4c926f6a6850418d738365487f0c1a8e374f142e5f53803c64029331591542366781465e077b89164d3012220854452d2b2603493b82513569346e28296b33911d84398c0e7d0524108a5606760d3d4752663a721c0a2017577a0f743840191e70324b0100),
  (151, 0x964b32711e192b84430f60583a610a42476d8f537330692c061d7b7c1a057021206f4582669378755185071868806a1672034a5a5e898c3e620d574e63388b5c48100983236e11415b330295643c56862974148e874f3b0c5f3449408a35590b0e393d4d9425812d172f7f901246221f0431155228777627927d1b1c7a916b2e672444082a50558d365d3f378854136c7e7926654c0100),
  (157, 0x9c4e34275e1a70627a2f390d0c388831783d21668e6b745571065d1c5c445167133c946d8c5f043386474984963a0a79108728034d7d890e0b2e9522127798828058521e5b4a2a852b465a7e35029b681f435772187353427f4b451d1b05268b7b086f928f1420509a75168d24936307195456176a993e113009618a364c59418140972c4829320f377c60256c15659190646e233b2d833f76694f0100),
  (163, 0xa251367a411b5d3d12724a5f19804c7073093c391f2555810d5e0640762615384f8b9556161e756e9f614864867c34929958932f7b035020143b3a13085c771c05795a97899c652b600b710f7f8c213702a16c82172494329843783e071a0c492a9e872c479b9069688f8353a02874104b0a116f271d3f5b4204352e858d4d0e18546b8e7d2d639d4596224e7e846a679a303357238a4459319166468862296d520100),
  (167, 0xa6536f7d648b8f9225325b994d9b59496c667b199f811da0147a44a11780467856363e330991896039a342948d6287505c0a243d3f2255a4295f96403423353c952ba21b791f7f6d1058769c0d985d30867002a53721774a0f9a0b314f973a28882e8c057c126b7284736711487e035285686a839d4b5720451a1365046e471e169e746971512f61279006632d93078a26088e2c413b5e4e0c5a0e4c758215181c432a38540100),
  (173, 0xac56732b45904a6c60796e48852517363d305b938c370f2453992069a7626a1b987554180e8466a0874604727b5e5c123c804ea33e10168b58aa81311135a264a54c8e91052a860c6d078f42a4337f507e9a19237402ab398a94132f5d2e7a096b1ea640a12783a81c1f6108490b789c7c2c035522979d6f0a5f2d719b514f323ba967260d47299f9559381592434b06448d145a899e76211a527d7077968828653f344d41631d68823a570100),
  (179, 0xb25977868f9533439fa141a43773a77b15a971aa117a46528875359325ad7f978d642eae1d924e5530629a3daf236329544407941b740da39d6c5bb02c997da50ba00832531779574c6869495627918489184531284d487802b13b6b668b826e9b2a2f228c5d6a4a4b675c3a9c6081ab13a80e361a870358471610a63f981fac6f5f8a509004761951835e65219605854f261c34068e207e3e2b616d39a209420a9e380c407c0f72121470801e242d3c5a0100),
  (181, 0xb45a3c2d241e9b711412940fa7a80c93950a1309704a766298ae43549c0623a4aaa51f052c64745f80386525043b4d31304c6e578c7c662a7f4e2e03596c9e528e551bada06a825d77166f322f3a7e8a8f409d1c428d346d3d02b37848812873991875262b377b8683469f3e58334b15089a60276317495cb28767368b4f39295e47698584687ab190507d3556415189b096100b1192af196172071d533f6b45aca2ab2022a90d0ea621a3a1441a979188795b0100),
  (191, 0xbe5f7f8f269f6da76a1334af2c968cb392350a69641a53b75416634b4f469ab951493c7aa0058e94b132970dae8941bb982ab00b12917d8543877b23484d61bc2f8839849b1e4e3d22501c623e471d4a21b81719b6ab5a666757aaa4738002bd3f4c1b15685859651409a6a8079e75a278815da36f9d8271a1243b863790035e72779c44387c3a422eadb40f9527047e3611b2288d0e2b31ba1f4583766e06257970745ca96b086ca55b56b58a2d0c332993108bac55185220993040600100),
  (193, 0xc06040304d20371896872310597c5a0c224b84a493729708368d323ead2d38064c110b8649425e5250aab8391eac4e043f1b8ca78e19071f2cb79d77ae1c31035f264869b3666a4325851221052fab2951285d55545c7a7d0d0f7b5653274102bf809a6e6b46b2b44447656d6c649970981692bca0af3c9c7e575b0e58799b62be90a5134a240a95a2baa8331a35a682bd7315a3880917716f637f783bb6b075bb899414838f348bb92a4f2e1d3d769fb5674568b19e3a2ba98aa1749181610100),
  (197, 0xc462833176a41c7baf3bb3526a0e69a08bba72804bbc89293f357c07a3976c50bfa82d5db539654018888e5e23a758770482707d1a3e9a6626b40aae9b36192864c29354b1795691aabd157f6e95c0206b0cb2449247782fa674b8b6242c8d9e8402c341273899a10f0d511f964d7e338113b95aa505305746b0081b346f4c14713203619dac8f2a17bb119f5f2b87ab485543c14e6d1ea267373dad85608c1068981d0675592e22be4990869c3c097a45530b3a255cb75b73128a164aa9214f9442630100),
  (199, 0xc66342959f218eae16b3127499473557750bb2bdb409ad3abfb08c87307e4d8f069e6c692b5933c2a55a256854ba7f1d86c327580f467ba7c018ac3f898a3cab9603624f7c360e98a97982901f7d446171b6bb2d67761034262aa45d5ca39b72504302c58477552c246b6a239da193b751609a0c115666834aa837454e1e2fb9914b7865c4311c8b3d3e881baf07204c81b86fa00441aa480d735fa26d2205946e9c5e5b29c1387a4997403b17088d1abe130a15bc527092802e53b514b11939a6283285640100),
  (211, 0xd269469e2a231e4fa415737b920f0e913e526f740aa337a787497d71500722b2b31f062939a1773a24059dbb4b85cabd9bad5b8ecfa817a22528766d53119059c6c394799f03687e1a862dba89a5081d70123d6c8bb861c7408f33ac9865bfc857b782c05e977f4702d18c543c7513511c7c0b146e3b27a044930c721b486796c163b6cb2e4a19a64db9556bd0345a3f100d7a43c280665dabae31bc2b044578263816094e881836ceaf995c329aaacdb42021b1cc8362568a4c2c9c30c95f64819542c5c4415860be2f84b5b0a9358d6a0100),
  (223, 0xde6f4aa75925bfc3639c518278cf68d176a1b04e8a987e416b3c21d77b34bbd81b3bacc00658282757458c4c6d3fcc905ba5bc1e7a8096db85ad221a6acd2e6c187dd58d2a56c960a8036e2c8b14af830b9bb492ca46292605a6318fd366a948c89d09c2aa5ed20fce3d19402d4b02dd94b29fc6a211d00d81351dd642179736790c50ae39dab9b699154d2b44d45c30cb54b371dc377f1689b5520a62c773b11275c5bd325a04495f65c1233a844f13a07293539a88b8b787d91f33a4c40724ab6408bea3749e614755912f3e690e7710675d8e437c1c20ba863895700100),
  (227, 0xe27197aa88bda2557e44a5d0c051799c283fd72236c4946876602a9ab4aecd4e3714d6915cdd40119b1b5f62744ac634583b5930c515214ddf5a3257a0d81227dc8da60a7d6bd3bac72e73e03820cc7a0ebf867f08a13c31333ade2590632b1a752c5e8fda9e771893d4467cca82b69802e14b2d6119679d0f50cb6c45095485b76ec9b88053be05a9b0b2a742db645d24d56917c3ab0370b51c29107866d93d5607bcd10b438cb1890496c2ce1eb38aa88baf1d996f8184c848d2a30687520dcfac9516352f49b9836d7b4f1fadc10ca4bb476a9223133e9f658e41265b394c720100),
  (229, 0xe4724c39b726628fb2ce681358313dbaca590c676d34db7cae2cd48b9691605d6f659d9f6306b6a643a9d51aade0be3e0e57dc166c6accb8044ba3bb0f30bda19baa29a549c181c245a43a03715bc853939450c784dd320d12c94e70205f5e1f9007259e226e140bcd366b351566215c4d02e39889c47fd0b07aaf18dad177c347c0de55c68786c575971cd3d8b308611e955152921d8a74e2ab41a02364249c40bc3b4a4428b5d62a429ae12d197b79cf098ed7a7270538cb103ca23f2fdf82464880768885544f5a11b937690ab1787ed98c1b2ba8b48dd27d17335683bf2eac99730100)]
-- Trial division is defined by structural recursion so that it reduces in the kernel.
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, i =>
    if n < i*i then n else if n%i=0 then i else trial n fuel (i+1)

private theorem trial_factor {n r : ℕ} (dvd : r ∣ n)
    (minimal : ∀ j : ℕ, 2≤j → j<r → ¬j ∣ n) (large : r*r ≤ n)
    (fuel i : ℕ) (lo : 2 ≤ i) (le : i ≤ r) (room : r < i+fuel) : trial n fuel i=r := by
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
    have fits : i*i ≤ n := (Nat.mul_le_mul le le).trans large
    simp only [trial,not_lt.mpr fits,if_false]
    by_cases eq : i=r
    · subst i
      simp [Nat.mod_eq_zero_of_dvd dvd]
    · rw [if_neg (fun h => minimal i lo (by omega) (Nat.dvd_of_mod_eq_zero h))]
      exact ih (i+1) (by omega) (by omega) (by omega)

private theorem trial_prime {p : ℕ} (prime : p.Prime) (fuel i : ℕ) (lo : 2 ≤ i) :
    trial p fuel i=p := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [trial]
    split
    · rfl
    · split
      · rename_i hd
        exact (prime.eq_one_or_self_of_dvd i (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by omega)
      · exact ih (i+1) (by omega)


private def excluded (fs : List ℕ) (cut x : ℕ) : Bool :=
  let r := trial x x 2
  let q := x/r
  if r ≤ cut ∨ q ≤ r ∨ trial q q 2 ≠ q then true else
    (pairs (r::fs)).any fun de => tables.any fun row =>
      decide (2 ≤ row.1 ∧ row.1 ≤ 229 ∧ (de.1*q+de.2)%row.1=0)

private def selected : ℕ → List Table → List Table
  | _, [] => []
  | n, row::rows =>
    if n=0 then [] else if n%2=1 then row::selected (n/2) rows else selected (n/2) rows

private def exceptions (off hi : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => if off≤x ∧ x≤off+hi then 2^(x-off) ||| m else m) 0

private theorem no_exception {off hi i : ℕ} (xs : List ℕ) (absent : off+i ∉ xs) :
    (exceptions off hi xs).testBit i = false := by
  induction xs with
  | nil => simp [exceptions]
  | cons x xs ih =>
    have tail : off+i ∉ xs := by simp_all
    have different : off+i ≠ x := by simp_all
    change (if off≤x ∧ x≤off+hi then 2^(x-off) ||| exceptions off hi xs else exceptions off hi xs).testBit i=false
    split <;> rename_i h
    · rw [Nat.testBit_or,ih tail,Nat.testBit_two_pow,decide_eq_false (by omega : x-off≠i)]
      rfl
    · exact ih tail

private def blockSize : ℕ := 524288

private def tripleCheck (a b c selection : ℕ) (xs : List ℕ) : Bool :=
  let fs := [2,a,b,c]
  let top := 2000000000/(a*b*c)
  let start := c*c+1
  let rows := selected selection tables
  xs.all (excluded fs c) && (List.range ((top-start)/blockSize+1)).all fun k =>
    let off := start+k*blockSize
    let hi := min (blockSize-1) (top-off)
    let full := 2^(hi+1)-1
    let live := sieve c off (pairs fs) hi rows full
    (live &&& (full ^^^ exceptions off hi xs)) == 0

private theorem minFac_pair {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (lt : r < q) :
    (r*q).minFac = r := by
  have pos := rp.two_le
  have qpos := qp.two_le
  have pp := Nat.minFac_prime (show r*q ≠ 1 by nlinarith)
  have low := Nat.minFac_le_of_dvd rp.two_le (dvd_mul_right r q)
  have hd := pp.dvd_mul.mp (Nat.minFac_dvd (r*q))
  rcases hd with hd|hd
  · exact (rp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
  · have e := (qp.eq_one_or_self_of_dvd _ hd).resolve_left pp.ne_one
    omega

private theorem triple_sound {a b c r q : ℕ} (rp : r.Prime) (qp : q.Prime)
    (cr : c<r) (rq : r<q) (abc : 0<a*b*c) (bound : a*b*c*r*q ≤ 2000000000)
    (size : 229^2 < 4*(2*(a*b*c*r*q))) {selection : ℕ} {xs : List ℕ}
    (checked : tripleCheck a b c selection xs = true) :
    ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2 ≤ t ∧ t ≤ 229 ∧ t < d+e ∧ t ∣ d+e := by
  let fs := [2,a,b,c]
  let x := r*q
  let hi := 2000000000/(a*b*c)
  have eqx : x.minFac = r := minFac_pair rp qp rq
  have eqtrial : trial x x 2 = r := by
    have rle : r*r ≤ x := Nat.mul_le_mul_left r (Nat.le_of_lt rq)
    have minimal : ∀ j : ℕ, 2 ≤ j → j < r → ¬j ∣ x := by
      intro j two small hd
      have h := Nat.minFac_le_of_dvd two hd
      omega
    have h := Nat.le_mul_of_pos_right r qp.pos
    exact trial_factor (dvd_mul_right r q) minimal rle x 2 (by decide) rp.two_le (by dsimp [x]; omega)
  have eqdiv : x/r = q := Nat.mul_div_cancel_left _ rp.pos
  have xle : x ≤ hi := (Nat.le_div_iff_mul_le abc).mpr (by dsimp [x]; nlinarith only [bound])
  have xlt : c*c < x := by dsimp [x]; exact Nat.mul_lt_mul_of_lt_of_lt cr (lt_trans cr rq)
  have unit : ∀ p : ℕ, 2 ≤ p → p ≤ c → ¬p ∣ x := by
    intro p two small hd
    have h := Nat.minFac_le_of_dvd two hd
    omega
  by_contra! bad
  have free : ∀ d e : ℕ, d*e=2*(a*b*c*r*q) → ∀ p : ℕ, 2≤p → p≤229 → ¬p ∣ d+e := by
    intro d e he p hp ht
    apply bad _ _ p he hp ht
    by_contra! hh
    have sq := Nat.mul_self_le_mul_self (show d+e≤229 by omega)
    have am : 4*(d*e) ≤ (d+e)*(d+e) := by simpa only [pow_two,mul_assoc] using four_mul_le_sq_add d e
    rw [he] at am
    omega
  have no : ∀ p : ℕ, 2≤p → p≤229 → ∀ de ∈ pairs fs, ¬p ∣ de.1*x+de.2 := by
    intro p hp hb de hde
    have he := pairs_sound fs de hde
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at he
    apply free _ _ _ p hp hb
    dsimp [x]
    calc
      _ = (de.1*de.2)*(r*q) := by ring
      _ = _ := by rw [he]; ring
  have last : excluded fs c x = false := by
    simp only [excluded,eqtrial,eqdiv,not_le.mpr cr,not_le.mpr rq,trial_prime qp q 2 (by decide),ne_self_iff_false,
      false_or,if_false,List.any_eq_false]
    intro de hd found
    obtain ⟨row,_,truth⟩ := List.any_eq_true.mp found
    obtain ⟨two,small,h⟩ := of_decide_eq_true truth
    have eq := pairs_sound (r::fs) de hd
    simp only [fs,List.prod_cons,List.prod_nil,mul_one] at eq
    apply free (de.1*q) de.2 _ row.1 two small (Nat.dvd_of_mod_eq_zero h)
    calc
      _ = (de.1*de.2)*q := by ring
      _ = _ := by rw [eq]; ring
  let k := (x-(c*c+1))/blockSize
  let off := c*c+1+k*blockSize
  let i := (x-(c*c+1))%blockSize
  have splitx : off+i=x := by dsimp [off,k,i,blockSize]; omega
  have ile : i ≤ min (blockSize-1) (hi-off) := by
    apply le_min
    · dsimp [i,blockSize]; omega
    · omega
  have ibit : (2^(min (blockSize-1) (hi-off)+1)-1 : ℕ).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  obtain ⟨xsok,blocksok⟩ := Bool.and_eq_true_iff.mp checked
  have absent : x ∉ xs := by
    intro hx
    have hh := List.all_eq_true.mp xsok x hx
    rw [last] at hh
    contradiction
  have all := List.all_eq_true.mp blocksok k (by
    apply List.mem_range.mpr
    change k < (hi-(c*c+1))/blockSize+1
    dsimp [k,blockSize]; omega)
  let hh := min (blockSize-1) (hi-off)
  let live := sieve c off (pairs fs) hh (selected selection tables) (2^(hh+1)-1)
  have alive : live.testBit i = true := sieve_keeps (pairs fs) (selected selection tables)
    (off:=off) (i:=i) (by simpa [splitx] using unit) ile ibit (by simpa [splitx] using no)
  have nx := no_exception (hi:=hh) (i:=i) xs (by simpa [splitx] using absent : off+i ∉ xs)
  have dead : live &&& ((2^(hh+1)-1) ^^^ exceptions off hh xs) = 0 := by
    exact eq_of_beq all
  have evaluated := congrArg (fun z : ℕ => z.testBit i) dead
  simp [Nat.testBit_and,Nat.testBit_xor,alive,nx,show (2^(hh+1)-1 : ℕ).testBit i=true from ibit] at evaluated

private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private def rightPrimes (a b : ℕ) : List ℕ :=
  primes.filter fun c => b<c ∧ a*b*c^3≤2000000000

private def leftPairs : List (ℕ × ℕ) :=
  primes.flatMap fun a => ((primes.filter fun b =>
    a<b ∧ a*b^4≤2000000000 ∧ !(rightPrimes a b).isEmpty).map fun b => (a,b))

private theorem primeValues :
    (List.range 512).filter (fun z => decide (3 ≤ z) && (trial z z 2 == z)) = primes := by
  decide +kernel

private theorem prime_mem {v : ℕ} (lo : 3 ≤ v) (hi : v < 512) (p : v.Prime) : v ∈ primes := by
  rw [← primeValues]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [lo,trial_prime p v 2 (by decide)]⟩

private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Group := ℕ × ℕ × List Row
private def rowPass (a b : ℕ) (v : Row) := tripleCheck a b v.1 v.2.1 v.2.2
private def groupPass (g : Group) : Bool :=
  (g.2.2.map Prod.fst == rightPrimes g.1 g.2.1) && g.2.2.all (rowPass g.1 g.2.1)
private def g3_5p0 : List Row := [(7,0x3ffffffffffff,[18941719,18651737,18112301,18085093,17306927,17207399,17106989,15758339,15719471,15126791,14924519,14808011,14301197,14159861,13789229,13716043,13472107,13344659,13241537,13091543,12750013,12536599,12529423,12510521,12389689,12151723,12016213,11859797,11518159,11040901,10560187,10271629,9826961,9548543,9373859,9256351,8920861,8852869,8815057,8594161,8468287,7845347,7747333,7654271,6675409,6644741,6294469,5746217,5655677,5608573,5432839,5057959,4888469,4766303,4632793,4494649,4307053,3939287,3725293,3578249,3553463,3542851,3478973,3288431,2695859,2472493,2422729,2269787,2231623,2119987,2064841,2064089,1534361,1425671,1389001,888079]),
  (11,0x3ffffffffffff,[11928491,11825017,11718121,11588677,11547649,11269931,10460381,10199851,10151857,9917833,9725759,9460567,9449441,9276913,9117781,9117593,8990501,8820067,8796251,8638057,8302037,7744031,7737599,7072433,6641051,6566639,6410959,6271469,5767147,5569183,4496209,3984187,3787319,3522353,3307669,2120563,1407961,411161]),
  (13,0x3ffffffffffff,[10108717,9334219,9315871,8956589,8943049,8500133,7874359,6924811,6734237,6533719,6284543,6189683,5937559,5827163,5809543,5524643,5264209,5149021,4393247,4390291,4094971,3192509,3109991,2869639,2402921,2101279,1993729,1654229,1476467,1306583,910727,709019,695203,417763,205561,84283,48137]),
  (17,0x37fffffffffff,[7392157,7255099,7117949,7000453,6249563,6086723,5676751,5588581,5438557,5423333,5335181,5240581,3612227,3387187,3106823,3024481,2952227,2898811,2275817,2184073,1356529,1297147,1045883,986173,873893,566977,444293,202711,165301]),
  (19,0x3efffffffffff,[6402581,6271849,6160573,6051841,5834533,5810843,5216137,4954673,4777601,4226143,3890813,3709627,3672343,3546401,3398443,3279433,3237419,3182611,3132457,2835563,2831293,2686337,2605651,2588459,2382901,2376947,2269459,1307953,1282979,1086881,1020211,644671,324047,135463,117263,31321]),
  (23,0x1fff7fffffeff,[4685689,4529753,3440201,3246821,2748943,1901027,1503091,1308287,1074119,800951,749029,421649,122623,54919]),
  (29,0x3ddf7fffffdff,[4466389,2659717,2078147,1936729,1849703,1732333,1693763,1572547,1316309,1196281,1028567,766747,339931]),
  (31,0x3f7fffffffbff,[4207297,3361783,2978093,2234909,2103163,1044889,879163]),
  (37,0x3ebf7ffffffff,[3471511,2773481,2077721,672487]),
  (41,0x239efbfffefff,[3233299,2976923,2582551,2341069,2178797,2145289,1617643,1595383]),
  (43,0x1cc3fafffffff,[3014243,2800141,2027551,1726883,1488173,944497,814669,733819,327919,110489,53111,7373]),
  (47,0xa3f4ffffffff,[2646283,2089909,1797743,1642681,1590833,371929])]
private def g3_5p1 : List Row := [(53,0x1289fbfff7fff,[1970161,1521167,223241]),
  (59,0x58dfeffeffff,[1948579,1637039,1582129,1084333,920477,485449,377989,77899]),
  (61,0x213bbffdffff,[1842833,1667209,1629323,1620041,647681,165119]),
  (67,0xd1377bfbffff,[1787587,1636307,1495831,1141687,636451]),
  (71,0x36e7eadefffff,[1142093,1048891,212263]),
  (73,0x60406fefffff,[728381,536903]),
  (79,0x30125bedfffff,[1498711,1020559]),
  (83,0x18a973dbfffff,[1528099,1527419,1455067,1172989,305119,239977]),
  (89,0x11c8fd5ffffff,[667567]),
  (97,0x9016c7ffffb,[]),
  (101,0x11337f97bffff,[1164001,547207]),
  (103,0x248edbfffff,[1085719,997457,839233,616579])]
private def g3_5p2 : List Row := [(107,0xc0e0a6ffffff,[769871,396181]),
  (109,0x46857ffffff,[543503]),
  (113,0x22c0bfbffff,[100979]),
  (127,0x28128fffffff,[]),
  (131,0x9083dcfffff,[959887,886891,678767]),
  (137,0x2948e3ad7ffff,[725383]),
  (139,0x118f7fffff,[81647]),
  (149,0xad0befffffb,[]),
  (151,0xcdefffff,[765209,692077,581123]),
  (157,0x507fdfffff,[816857]),
  (163,0x112aaf7ffff,[638303,302143]),
  (167,0x804dbdfffff,[52937])]
private def g3_5p3 : List Row := [(173,0x807871effffb,[]),
  (179,0x848a29bffff,[]),
  (181,0xa9d77fffb,[530197,529583,195271]),
  (191,0x20a298efffff,[621653]),
  (193,0x201bc3ffffb,[620491,153409]),
  (197,0x41210fffffb,[641579]),
  (199,0x2811affffff,[427789]),
  (211,0x12157ff7ffb,[]),
  (223,0x6821be3bffff,[]),
  (227,0x821111ffffff,[]),
  (229,0x51909fffffb,[534707,471301,64763]),
  (233,0x19210fbffdff,[196879])]
private def g3_5p4 : List Row := [(239,0x200b5e9ffff,[]),
  (241,0x40494dcffffb,[]),
  (251,0x8231077ffff,[416401]),
  (257,0x1020436effff,[]),
  (263,0x10030147ffffb,[279689,276763]),
  (269,0x2335bfffb,[]),
  (271,0x8080fc33ffff,[]),
  (277,0x108634fffff,[461609]),
  (281,0x200001ebbbfff,[253969]),
  (283,0x1104071ffff,[]),
  (293,0x20412137ffff,[]),
  (307,0x40110b7dfffb,[])]
private def g3_5p5 : List Row := [(311,0x200077ffff,[]),
  (313,0x13021b327fff,[]),
  (317,0x40a0209f7fff,[]),
  (331,0x102253afbfff,[]),
  (337,0x201469fffb,[]),
  (347,0x80901d1f7ffb,[]),
  (349,0x21005617dfff,[]),
  (353,0x20418357ffff,[307193]),
  (359,0x800403bafffb,[]),
  (367,0x4018afcfffb,[322363]),
  (373,0x800051dfbbff,[]),
  (379,0x208008843fffb,[])]
private def g3_5p6 : List Row := [(383,0x2c682fffb,[]),
  (389,0x421f7fff,[]),
  (397,0x720293fffb,[]),
  (401,0x894bfffb,[]),
  (409,0x10361a3ffff,[246557]),
  (419,0x42089ffff,[]),
  (421,0x1141b7ffb,[]),
  (431,0x800467fff,[]),
  (433,0x480002acfffb,[]),
  (439,0x1026dffff,[]),
  (443,0x2050397bfff,[236293]),
  (449,0x87bffff,[])]
private def g3_5p7 : List Row := [(457,0x2065ffff,[]),
  (461,0x2017fdfb,[]),
  (463,0x621fffb,[]),
  (467,0x400a7fff,[]),
  (479,0x402b2ffb,[]),
  (487,0x20484fff,[]),
  (491,0x225affb,[250583]),
  (499,0x225fff,[]),
  (503,0x804207ff,[]),
  (509,0x21ef9,[])]
private def g3_5 : List Row := g3_5p0 ++ g3_5p1 ++ g3_5p2 ++ g3_5p3 ++ g3_5p4 ++ g3_5p5 ++ g3_5p6 ++ g3_5p7
private def g3_7p0 : List Row := [(11,0x3ffffffffffff,[8629351,8580521,8229481,7926539,7171271,6723649,6227251,6163079,5590679,5575879,5471051,5468711,4993511,4927961,4746629,3895541,3302809,3237719,2426089,2147339,2000479,1885139,1732019,1518491,1026779,586351,256801,236899]),
  (13,0x3ffffffffffff,[7026137,6911497,6749173,6533207,6432973,5729963,5473927,5364707,5275553,5240087,5090417,4944353,4882063,4832687,4711387,4705087,4072207,3885857,3881803,3629903,2554273,2145083,1902787,1834073,1279627,1026863,782447,749867,36247]),
  (17,0x3fffbffffffff,[5493287,5333957,5081897,4405783,3882533,3878353,3873227,3818627,3715447,3112247,2992117,2754967,2668993,2663383,2617843,2512837,2456933,2403253,2197967,1793017,1126483,1055203,132943]),
  (19,0x27fbfdfffff7f,[3659171,3585391,3118231,3106451,2999179,2854991,2633549,2603149,2396671,2234509,2209819,2141801,943829,388079]),
  (23,0x17feffffffeff,[3540883,3433753,2935783,2645723,1470737,1392367,1103897,343897,272933]),
  (29,0x2d8b7fffffdff,[3123089,2904871,2454289,2200811,1894141,1505369,1488671,1312079,1162039,896309,884509,271499]),
  (31,0x379fffffffbff,[2699779,2606371,2200631,1959929,1784539,1561561,1197629,1086251,766379,673201,615059,584809,507901]),
  (37,0xc2f8fffff7ff,[2120273,1930813,1814003,1340057,1121987,845953,701167,653977,87517]),
  (41,0x2cfb4f6ffefff,[2134261,1928629,1770031,1100479,723269]),
  (43,0x119f2fbffdfff,[1987477,1683677]),
  (47,0x306df27efbfff,[1847257,1561277,908543,480307,377173,304093]),
  (53,0x1b85ff3ff7fff,[1467107,995993,749677])]
private def g3_7p1 : List Row := [(59,0x18892fffeffff,[1211461,1044079,885091,691861]),
  (61,0x32e83ffdffff,[1560851,1463681,617359,391151,260761]),
  (67,0x2b71ffbfff7,[1314413,270703]),
  (71,0x204e2b5a7ffff,[1160591,1002719]),
  (73,0x35120fefffff,[244877]),
  (79,0x4609df5fffff,[1006081,175031]),
  (83,0x520cddbfffff,[684427,610873]),
  (89,0x2053cf7fffff,[839029]),
  (97,0x21401a43ffff7,[]),
  (101,0x228ab9ffffff,[65141]),
  (103,0x15010dbfffff7,[]),
  (107,0x42005d7fffff,[393257,324937,41257])]
private def g3_7p2 : List Row := [(109,0x22104a27ffff7,[]),
  (113,0x6388bffffff,[]),
  (127,0x520023fffff7,[]),
  (131,0x1005658fbffff,[]),
  (137,0x200a29effff7,[652523,157147,89963]),
  (139,0x7167edfff7,[]),
  (149,0x3802f7ffff7,[527141,357881]),
  (151,0x3300adffff7,[90089]),
  (157,0xae00b61fffff,[373943,357547]),
  (163,0x8410fbeffff,[450893]),
  (167,0x201a1ef7ff7,[109357]),
  (173,0x20605d1fdfff,[])]
private def g3_7p3 : List Row := [(179,0xc005237ffff7,[]),
  (181,0x100928875ffff,[]),
  (191,0x210422dfffff,[350551,173479]),
  (193,0x2880586dfff7,[]),
  (197,0x72effff7,[465163]),
  (199,0xa00612fffff,[]),
  (211,0x681034fbfff,[]),
  (223,0x42abbffff,[418597,371957]),
  (227,0x282001c1ffff7,[]),
  (229,0x80a0afefff7,[267721]),
  (233,0x221377fff7,[170123]),
  (239,0x8400266fffff,[])]
private def g3_7p4 : List Row := [(241,0x50776fff7,[]),
  (251,0x2403effff7,[]),
  (257,0x30ed9fff7,[]),
  (263,0x2062f7fff,[]),
  (269,0x20040996efff7,[220889]),
  (271,0x4400855ffff,[112921]),
  (277,0x300077dfff,[]),
  (281,0x10246dfff7,[]),
  (283,0x2a34f7dff7,[83597]),
  (293,0x200104c8bfff7,[]),
  (307,0x208a137ffff,[]),
  (311,0x1c000297ffff,[166259])]
private def g3_7p5 : List Row := [(313,0x64c3ffff,[]),
  (317,0x8000098b7fff,[]),
  (331,0x4123006ffff,[]),
  (337,0x828459dfff,[]),
  (347,0x864dac5ff7,[]),
  (349,0x40000467bfff,[]),
  (353,0x4400096bff7,[]),
  (359,0x130bdff7,[]),
  (367,0x4c9fff7,[]),
  (373,0x2031002cee7f7,[]),
  (379,0x41005bfff7,[]),
  (383,0x144b15fff,[])]
private def g3_7p6 : List Row := [(389,0x104e7ff7,[]),
  (397,0x1400047ff7,[]),
  (401,0x100030437ff7,[]),
  (409,0x2a96ff7,[]),
  (419,0x210fff7,[]),
  (421,0x467ff7,[]),
  (431,0x10255bf7,[]),
  (433,0x3b9ff7,[]),
  (439,0x28b7f5,[]),
  (443,0x800000dfff,[]),
  (449,0x21ff7,[])]
private def g3_7 : List Row := g3_7p0 ++ g3_7p1 ++ g3_7p2 ++ g3_7p3 ++ g3_7p4 ++ g3_7p5 ++ g3_7p6
private def g3_11p0 : List Row := [(13,0x377f7ffffffff,[4299341,4169279,3952561,3415169,3253079,3080029,2980331,2781809,2708729,2559299,2355809,2320579,1834669,1777129,1492339,1417109,1382131,1129781,908951,611269]),
  (17,0x3f5ffdfffffbf,[3321599,3150401,3002101,2757259,2512339,2511709,2364091,1899181,1765831,1754761,1568911,1301099,1291721,965581,721219,663401,365311,347041]),
  (19,0x2ffdfffffff7f,[3130513,3000167,2590457,2499163,2427097,2222243,1902707,1732327,1479097,1408313,1199683,1009667,922723,437753,387773,343547]),
  (23,0x2a7eafdffffff,[2473729,2196449,2180639,2165131,2029529,1731061,1646959,1125109,1095499,849691,844409,416671,299449,59239]),
  (29,0x15237bbfffdff,[1683307,1679893,1406173,1214153,609097,90823,5143]),
  (31,0xcfffefffbef,[1798553,1786243,1516727,984047,976637,697733,383093,242537]),
  (37,0x388463fbfffff,[1536289,964339,597841,516179,319541,229661]),
  (41,0x87a9ffd7efef,[872533,780257]),
  (43,0x90fffffdfef,[1379341,1037879,577939,575749,507461,487261,118229]),
  (47,0x12455f7fbfff,[881351,786179,771499,632711,511541]),
  (53,0x121abfff7fef,[1105411,849721,366449]),
  (59,0x1d45177effff,[944147,688297,450493,93493])]
private def g3_11p1 : List Row := [(61,0x8918fffdffef,[460987,183047,106537]),
  (67,0x20687cf7bffef,[]),
  (71,0x300d8dfa7ffff,[310567]),
  (73,0x21b052aefffff,[780469,586499,71551]),
  (79,0x120fdedfffef,[613373]),
  (83,0x200849cbbffef,[720619]),
  (89,0x18a42a3cffef,[540437,492293]),
  (97,0x24030a2dffff,[]),
  (101,0x214b011bfffef,[465887]),
  (103,0x110649f7ffef,[138209]),
  (107,0x1000882fe7fff,[19801]),
  (109,0x21120fffffff,[447823])]
private def g3_11p2 : List Row := [(113,0xad77fffef,[490951,159451,33389]),
  (127,0x802227bdffff,[]),
  (131,0x730977ffef,[]),
  (137,0x20241befffef,[419429,92231]),
  (139,0x961dfffef,[260527]),
  (149,0x200d1bbf7ff,[149033]),
  (151,0x1050155fdfef,[]),
  (157,0x1044acffffef,[]),
  (163,0x20200077dffef,[]),
  (167,0x8383effef,[]),
  (173,0x112144ebffef,[]),
  (179,0x400c37ffef,[111187])]
private def g3_11p3 : List Row := [(181,0x29a08fffef,[]),
  (191,0xc80ef7fff,[]),
  (193,0x80021cbb7fff,[67591]),
  (197,0x1082001dcfbff,[302041,112181,57119]),
  (199,0x84cf2dfef,[]),
  (211,0x21aeddffef,[]),
  (223,0x410a403affef,[]),
  (227,0x2020059bffff,[]),
  (229,0x893bffef,[]),
  (233,0x4041fdffef,[170441]),
  (239,0x1000056db7fef,[]),
  (241,0x800140af7fff,[])]
private def g3_11p4 : List Row := [(251,0x2379ffef,[]),
  (257,0x1002155bffef,[]),
  (263,0x4093f7fef,[]),
  (269,0x3043dffff,[]),
  (271,0x451bffed,[]),
  (277,0x210497ffef,[]),
  (281,0x8007f3fef,[]),
  (283,0x42200923ffed,[]),
  (293,0x410054e3fef,[126961]),
  (307,0x200243af7ff,[121879]),
  (311,0x440110effed,[]),
  (313,0x50d7b7ef,[])]
private def g3_11p5 : List Row := [(317,0x1089bbfff,[]),
  (331,0x2000004173fef,[]),
  (337,0x18effef,[]),
  (347,0x9d7fef,[170341]),
  (349,0x4414135def,[]),
  (353,0x20751fef,[]),
  (359,0x1f7ef,[]),
  (367,0x200081d7fef,[]),
  (373,0x1183fef,[]),
  (379,0x400100023eef,[]),
  (383,0x35bef,[]),
  (389,0x1063ed,[])]
private def g3_11 : List Row := g3_11p0 ++ g3_11p1 ++ g3_11p2 ++ g3_11p3 ++ g3_11p4 ++ g3_11p5
private def g3_13p0 : List Row := [(17,0x13abdffffffbf,[2542517,2475373,2206343,2029067,1923367,1827493,1554493,1029563,930487,237613]),
  (19,0x3f27fffffffdf,[2460919,2324299,2180881,1956379,1793791,1722881,1601969,1577309,1000061]),
  (23,0x2a635fffffedf,[2192653,2130263,1803673,1760543,1450073,1315297,1017787,370913,132577,48427]),
  (29,0x6b8f3ffffdff,[1752319,1571389,1026761,873671,340771,134681,19139]),
  (31,0xf0fe7ffffbdf,[1283341,1233629,1066099,992729,710911,640121,587459,334519,184309]),
  (37,0x340cad3fff7df,[837797,237623]),
  (41,0x2c22a8fffffdf,[1065809,291451]),
  (43,0x44ab7effdfdf,[697237,475217,292993]),
  (47,0x8e72ffffbfdf,[871183,812993,468733,45323]),
  (53,0x9809bfbf7fdf,[646837,443543]),
  (59,0xea8fffeffdf,[456349]),
  (61,0x20025efbdffff,[335719,118411,48319])]
private def g3_13p1 : List Row := [(67,0x210ad6bbbffdf,[]),
  (71,0x834257f7ffdf,[]),
  (73,0x1540e9efffdf,[642127,541147,265537,145207,140423,102317]),
  (79,0x8f01fdeffdf,[33349]),
  (83,0x188afbfffdf,[504677]),
  (89,0x107b7fffdf,[483839]),
  (97,0x1032b248fffdf,[]),
  (101,0x4b119ffffdf,[171811]),
  (103,0x564bf7ffff,[443953]),
  (107,0x4102a3b77fff,[101173,14753]),
  (109,0x602c75bffdf,[262679]),
  (113,0x51797ffdf,[])]
private def g3_13p2 : List Row := [(127,0x814255dffdf,[115397]),
  (131,0x80021effffff,[302189]),
  (137,0x2000009dfffdf,[]),
  (139,0x610056ffffdf,[294059,164911]),
  (149,0x101a3fffdf,[192529]),
  (151,0x403944fffdf,[]),
  (157,0x280318caffff,[]),
  (163,0x251cdefdf,[]),
  (167,0xb117ffdf,[]),
  (173,0x8002297ffddf,[140993]),
  (179,0x9066affdf,[]),
  (181,0x100400edffdf,[277919])]
private def g3_13p3 : List Row := [(191,0x1008e2367bfff,[180811]),
  (193,0x404181fffdf,[]),
  (197,0x40104937ffff,[125897]),
  (199,0x10d241f7fdd,[]),
  (211,0x22361e7fdf,[]),
  (223,0x20041baffdf,[119783]),
  (227,0x3000099dffdf,[89393]),
  (229,0x20003125fffdf,[]),
  (233,0x163a09efdf,[]),
  (239,0x40017bfdf,[]),
  (241,0x440000d7bfdf,[]),
  (251,0x20006022fbfdf,[])]
private def g3_13p4 : List Row := [(257,0x200c04affff,[179063]),
  (263,0x6804456bfff,[]),
  (269,0x1335bbfdf,[]),
  (271,0x103a2dfdf,[]),
  (277,0x1010c3ffff,[]),
  (281,0x32280abfdf,[]),
  (283,0x73efdf,[]),
  (293,0x1008002447fff,[]),
  (307,0x40000b86fdf,[]),
  (311,0xfdfdf,[]),
  (313,0x40047ffdd,[]),
  (317,0x10000204efff,[])]
private def g3_13p5 : List Row := [(331,0x21009ffdf,[]),
  (337,0x80a5fdd,[]),
  (347,0x84096fdf,[]),
  (349,0x200020114fdf,[]),
  (353,0x2000038bfdf,[]),
  (359,0x26fdf,[]),
  (367,0xcc27df,[])]
private def g3_13 : List Row := g3_13p0 ++ g3_13p1 ++ g3_13p2 ++ g3_13p3 ++ g3_13p4 ++ g3_13p5
private def g3_17p0 : List Row := [(19,0x2bfffffffff,[1779091,1759621,1409701,1317049,199349,31741]),
  (23,0x2c63effffffff,[1616983,1239527,709927]),
  (29,0x1aa76ff7ffdbf,[1289989,1107311,730109]),
  (31,0x9ecbdfffbbf,[714811,595549,258061]),
  (37,0x199bffbf7bf,[622087,247097,94543]),
  (41,0x648c7effefbf,[585499,584491,53149]),
  (43,0x100d37fffdfbf,[]),
  (47,0x112643fffbfff,[]),
  (53,0x20e5c67b7fbf,[709853,654767]),
  (59,0x1605567effbf,[406789]),
  (61,0x24560aedffbf,[570701]),
  (67,0x18f0dfbffbf,[27773])]
private def g3_17p1 : List Row := [(71,0x113d05e7ffff,[324361]),
  (73,0x99595efffbf,[368227,217927]),
  (79,0x2200fdfffbf,[458761,310969]),
  (83,0x2040024ffffff,[]),
  (89,0x22440167ffff,[]),
  (97,0x30a9afffff,[21587]),
  (101,0x3028c6affbf,[]),
  (103,0x12843f7ffbf,[]),
  (107,0x430919e7fbf,[]),
  (109,0x807a96fffbf,[351331]),
  (113,0x491177ffbf,[]),
  (127,0x4801318fffbf,[])]
private def g3_17p2 : List Row := [(131,0x420243fdffbf,[]),
  (137,0x4cb3ffbf,[]),
  (139,0x472ffffbf,[]),
  (149,0x8809967f7bf,[]),
  (151,0x8014a1fffbf,[]),
  (157,0x995fffbf,[]),
  (163,0x8013af2fbf,[]),
  (167,0x1000261bffbf,[156943]),
  (173,0x105a4bffbf,[184747]),
  (179,0x363ffbf,[47609]),
  (181,0x1040a57fbf,[]),
  (191,0x118c8affbd,[])]
private def g3_17p3 : List Row := [(193,0x220022f7fbf,[]),
  (197,0x4005cc7fff,[]),
  (199,0x45fffff,[]),
  (211,0x1820b67fff,[167309]),
  (223,0x1800613f7ff,[]),
  (227,0x20204bdbfbf,[]),
  (229,0x801010cadfbf,[]),
  (233,0x4836ffbf,[]),
  (239,0x3854bfff,[75979]),
  (241,0xc020018ffbf,[]),
  (251,0x3457bfff,[130199]),
  (257,0x81003b7fbf,[])]
private def g3_17p4 : List Row := [(263,0x200029a7fbf,[]),
  (269,0xa0148bfbf,[]),
  (271,0x7087fff,[]),
  (277,0x857bebf,[]),
  (281,0x8000077fbf,[136879]),
  (283,0x8305bfbd,[]),
  (293,0x100041400ffbf,[]),
  (307,0x140363fbf,[]),
  (311,0x808bbbf,[]),
  (313,0x411abbf,[]),
  (317,0x100967bf,[]),
  (331,0x4430fbf,[])]
private def g3_17p5 : List Row := [(337,0x22bf,[])]
private def g3_17 : List Row := g3_17p0 ++ g3_17p1 ++ g3_17p2 ++ g3_17p3 ++ g3_17p4 ++ g3_17p5
private def g3_19p0 : List Row := [(23,0x18c35bfffffff,[1217309,1194559,1163779,1140661,1046039,929791,920749,298589]),
  (29,0x2707cdf7ffd7f,[1168213,711223,706763]),
  (31,0x3274679ffff7f,[672857,599647,578483]),
  (37,0x3577f7f7ff,[131849]),
  (41,0x10003bbffff7f,[632057,413377]),
  (43,0x3604efffdfff,[]),
  (47,0x65a3f3b7bf7f,[745111,528631,272611]),
  (53,0x3a955e7f7f,[349589,164201]),
  (59,0x401c797cffff,[]),
  (61,0x12357b7dff7f,[163313]),
  (67,0x69016bffff7f,[520381,311221,62969]),
  (71,0x20e82f2b7ffff,[130153])]
private def g3_19p1 : List Row := [(73,0xad7cfffff,[11821]),
  (79,0xa2003ad7ff7f,[]),
  (83,0x20055389fff7f,[]),
  (89,0x1f5b7abf7f,[]),
  (97,0x1008ffff7f,[286529]),
  (101,0x1044d1feff7f,[]),
  (103,0x20829987fffff,[318671]),
  (107,0x44465fffff,[113761]),
  (109,0x1864bdff77f,[]),
  (113,0x485bef7ff,[34651]),
  (127,0x1892151f7f7f,[]),
  (131,0x4010b59ff7f,[])]
private def g3_19p2 : List Row := [(137,0x405aafff7f,[]),
  (139,0x8000e11eff7f,[]),
  (149,0x230e3ff7f,[]),
  (151,0x100ddef77f,[]),
  (157,0xa001c992f7ff,[]),
  (163,0x800771ddf7f,[106661]),
  (167,0x206173f77f,[]),
  (173,0x14005057fdff,[]),
  (179,0x21237df7f,[]),
  (181,0x1217bff7f,[]),
  (191,0x2040677df7f,[]),
  (193,0x84101033ffff,[])]
private def g3_19p3 : List Row := [(197,0x1c9777ff,[]),
  (199,0x22001d17f7f,[]),
  (211,0x40b086ef7f,[]),
  (223,0x10080592fe77f,[]),
  (227,0xa4115df7f,[]),
  (229,0x8004103eff7f,[]),
  (233,0xbefd7f,[]),
  (239,0x315e4fff,[]),
  (241,0x244a3ff7f,[]),
  (251,0x40800246ff7f,[]),
  (257,0x20010237df7f,[]),
  (263,0x42687d7f,[])]
private def g3_19p4 : List Row := [(269,0x953777f,[]),
  (271,0x10000109f77f,[]),
  (277,0x1033bf7d,[]),
  (281,0x1002047bb7f,[]),
  (283,0x425a2f7f,[]),
  (293,0x44f77f,[]),
  (307,0x90bf7f,[]),
  (311,0x4040de7f,[102367]),
  (313,0x80000089f7f,[]),
  (317,0x80377f,[])]
private def g3_19 : List Row := g3_19p0 ++ g3_19p1 ++ g3_19p2 ++ g3_19p3 ++ g3_19p4
private def g3_23p0 : List Row := [(29,0x20739be7ffdff,[855221,719291,466709]),
  (31,0x46fa6dfffaff,[642839,188099,126029,31039]),
  (37,0xa145f7ffeff,[653957,187393,109163]),
  (41,0xd2b6edffeeff,[375211,96779]),
  (43,0x248a4b5fbdeff,[]),
  (47,0x210905f77beff,[169177,110833]),
  (53,0x41c9bfd7eff,[]),
  (59,0x851027efeff,[190471]),
  (61,0x6002f2bafeff,[255271,174469]),
  (67,0x400c7bbffff,[355087,34877]),
  (71,0x22997e7feff,[]),
  (73,0x2a01916ffeff,[])]
private def g3_23p1 : List Row := [(79,0xde4cffeff,[349691]),
  (83,0x20208d3ffeff,[]),
  (89,0x2dc74dfeff,[]),
  (97,0x8867ffeff,[260047]),
  (101,0x889fb7deff,[215279]),
  (103,0x4937beff,[]),
  (107,0x800041ef7eff,[]),
  (109,0x4466ffffff,[198131]),
  (113,0x802802bf7eff,[247607]),
  (127,0x128f7eff,[]),
  (131,0x10182ff7ff,[115259]),
  (137,0x84adffeff,[])]
private def g3_23p2 : List Row := [(139,0x3346feff,[]),
  (149,0x2000301f7eff,[]),
  (151,0x23de3feff,[85781]),
  (157,0x5c51feff,[]),
  (163,0x96feff,[]),
  (167,0x20000eb2feff,[]),
  (173,0x40e57beff,[]),
  (179,0x2007feff,[]),
  (181,0xc587eff,[]),
  (191,0x800cf7eff,[]),
  (193,0x2000a3feff,[]),
  (197,0xad7beff,[])]
private def g3_23p3 : List Row := [(199,0x2499fefd,[]),
  (211,0x1006beff,[]),
  (223,0x412eb6ff,[]),
  (227,0x19b7eff,[]),
  (229,0x575eff,[]),
  (233,0x100000915bcff,[]),
  (239,0x14835eff,[]),
  (241,0x800000f33eff,[]),
  (251,0x800031deff,[]),
  (257,0x2801f6ff,[]),
  (263,0x114084c1eff,[79693]),
  (269,0x401beff,[])]
private def g3_23p4 : List Row := [(271,0x8000041ebeff,[]),
  (277,0xc003aff,[]),
  (281,0x400101eff,[]),
  (283,0x1536fd,[]),
  (293,0x20001efd,[]),
  (307,0x8ad,[])]
private def g3_23 : List Row := g3_23p0 ++ g3_23p1 ++ g3_23p2 ++ g3_23p3 ++ g3_23p4
private def g3_29p0 : List Row := [(31,0x243018b7ff9ff,[365887,342197,210527,68863]),
  (37,0x201128ffff5ff,[]),
  (41,0x340ff7ffdff,[530107,515873]),
  (43,0x12009a3fddff,[35741]),
  (47,0x449444ffbdff,[480019,245711]),
  (53,0xa1afc7fff,[373019,144401]),
  (59,0x110312aefdff,[]),
  (61,0x24487ebdfdff,[6133]),
  (67,0x285a4f9fdff,[187309]),
  (71,0x10001c8b77dff,[274333]),
  (73,0x100672ffdff,[]),
  (79,0x21219017bdff,[221693])]
private def g3_29p1 : List Row := [(83,0x41116aafdff,[175141]),
  (89,0xa9666ffff,[]),
  (97,0x109223afdff,[]),
  (101,0x203001b5ffff,[]),
  (103,0x221bffdff,[]),
  (107,0x41004be7dff,[]),
  (109,0x2000aacfdff,[80153]),
  (113,0x808df7fdff,[]),
  (127,0x80b02addff,[]),
  (131,0x2001467fdff,[]),
  (137,0x84280cefdff,[]),
  (139,0x410003b6fdff,[])]
private def g3_29p2 : List Row := [(149,0x40014fdf7ff,[]),
  (151,0xa4cd5dff,[29167]),
  (157,0x4b87fdff,[]),
  (163,0x11526fdff,[]),
  (167,0x22060fdff,[]),
  (173,0x401cfdff,[]),
  (179,0x42e7dff,[]),
  (181,0x4081e75dff,[]),
  (191,0x309a1bcdff,[]),
  (193,0x55ddff,[]),
  (197,0x18008fdff,[]),
  (199,0x200103ddff,[109547])]
private def g3_29p3 : List Row := [(211,0x8000248fdff,[]),
  (223,0x2000008491dff,[]),
  (227,0x10ef9ff,[]),
  (229,0x200009cbdff,[]),
  (233,0x400038fdfd,[]),
  (239,0x187dff,[]),
  (241,0x2000080408fff,[]),
  (251,0x2000001cdff,[]),
  (257,0x404203dff,[]),
  (263,0x18fdff,[]),
  (269,0x82797f,[]),
  (271,0x4003a5fd,[])]
private def g3_29p4 : List Row := [(277,0x1e0fd,[]),
  (281,0x18ff,[]),
  (283,0x400217f,[])]
private def g3_29 : List Row := g3_29p0 ++ g3_29p1 ++ g3_29p2 ++ g3_29p3 ++ g3_29p4
private def g3_31p0 : List Row := [(37,0x491dbffff3ff,[558301,521231,304301]),
  (41,0x62685dffebff,[360517,253993]),
  (43,0x20501ef7fdbff,[337891]),
  (47,0xa163f5bbbff,[426401]),
  (53,0x94df7bff,[361159]),
  (59,0x20de77e7bff,[153347]),
  (61,0x303803f8fbff,[59447]),
  (67,0x10a5d226bfbff,[213641]),
  (71,0x232657fbff,[]),
  (73,0x120052547fbff,[108359]),
  (79,0x8a45df7bff,[]),
  (83,0x100060bfbbff,[15601])]
private def g3_31p1 : List Row := [(89,0x25a60dffff,[]),
  (97,0x4000286ffbff,[]),
  (101,0x1400109edfbff,[]),
  (103,0x10b1ffbbff,[]),
  (107,0x1c41bbbff,[]),
  (109,0x8401effbff,[195413]),
  (113,0x8021a6ffbff,[]),
  (127,0x2c012dffff,[99691]),
  (131,0x900dcfbff,[110753]),
  (137,0xc800058fbff,[]),
  (139,0x32005c6fbff,[]),
  (149,0x901ef3ff,[])]
private def g3_31p2 : List Row := [(151,0x1046fdd3ff,[]),
  (157,0xa218fbff,[]),
  (163,0x84bdabff,[]),
  (167,0x2002e01fbff,[]),
  (173,0xa0f5f3ff,[]),
  (179,0x69475b3ff,[]),
  (181,0x440a4f3ff,[]),
  (191,0x20042efbff,[]),
  (193,0x200000babbff,[71789]),
  (197,0x102a493ff,[]),
  (199,0x8496bbff,[]),
  (211,0xe01283bfd,[])]
private def g3_31p3 : List Row := [(223,0x200042bbff,[]),
  (227,0x38fbff,[]),
  (229,0x2040126bbff,[]),
  (233,0x404a6e9ff,[]),
  (239,0x4519bff,[]),
  (241,0x24090b3ff,[]),
  (251,0x13733fd,[]),
  (257,0x100019223ff,[]),
  (263,0x405bff,[]),
  (269,0x41aff,[]),
  (271,0x2133bd,[]),
  (277,0x9025d,[])]
private def g3_31 : List Row := g3_31p0 ++ g3_31p1 ++ g3_31p2 ++ g3_31p3
private def g3_37p0 : List Row := [(41,0x1bfffc7ff,[]),
  (43,0x122d8c7fd7ff,[167303]),
  (47,0x13e2fbfff,[287407]),
  (53,0x2a04094ef77ff,[]),
  (59,0x1100607d7f7ff,[254459]),
  (61,0x1035c7df7ff,[274019]),
  (67,0x180183d73f7ff,[]),
  (71,0x52457f7ff,[]),
  (73,0x10047f7ff,[]),
  (79,0x10136df77ff,[144241]),
  (83,0x2088237f7ff,[207167]),
  (89,0x88443112f7ff,[])]
private def g3_37p1 : List Row := [(97,0x15029f7ff,[]),
  (101,0x5705df7ff,[45329,22639]),
  (103,0x2202006fffff,[]),
  (107,0x20080b3a77ff,[112643]),
  (109,0x1027f7ff,[]),
  (113,0x10042d2f7ff,[]),
  (127,0x3315f57ff,[]),
  (131,0x8020c7f7ff,[]),
  (137,0x48bf7ff,[]),
  (139,0x40000467f7ff,[]),
  (149,0x104000ac7fff,[]),
  (151,0x2002031ffff,[])]
private def g3_37p2 : List Row := [(157,0x4002422f7fd,[]),
  (163,0x24ee7ff,[]),
  (167,0x209af7ff,[]),
  (173,0x8610f7ff,[]),
  (179,0x2810277fd,[]),
  (181,0x282006b7fd,[]),
  (191,0x400419b7ff,[]),
  (193,0x71f7ff,[]),
  (197,0x4028846c7ff,[]),
  (199,0x102b7ff,[]),
  (211,0x10004d77ff,[]),
  (223,0x600b7ff,[])]
private def g3_37p3 : List Row := [(227,0x200063177f,[]),
  (229,0x86d7ff,[]),
  (233,0x28605ff,[]),
  (239,0x4009e7ff,[]),
  (241,0x80f7fd,[]),
  (251,0x200017fd,[]),
  (257,0x1837f,[])]
private def g3_37 : List Row := g3_37p0 ++ g3_37p1 ++ g3_37p2 ++ g3_37p3
private def g3_41p0 : List Row := [(43,0x480707d7cfff,[325921]),
  (47,0x111efafff,[75949]),
  (53,0x823029f6fff,[]),
  (59,0x10100157eefff,[204517,60217]),
  (61,0x9035f1ffff,[24923]),
  (67,0x40080ad9efff,[]),
  (71,0x1972013afff,[]),
  (73,0x164ebefff,[]),
  (79,0x204924944fff,[]),
  (83,0x20024225efff,[]),
  (89,0x401624efff,[]),
  (97,0x1202a8b4fff,[])]
private def g3_41p1 : List Row := [(101,0x2024e4ffff,[]),
  (103,0xa9eefff,[]),
  (107,0x2001a7cfff,[119191]),
  (109,0xa6556fff,[]),
  (113,0x175afff,[]),
  (127,0x400424cfff,[]),
  (131,0x405bcfff,[44117]),
  (137,0x2000053bfff,[]),
  (139,0x43dcafff,[]),
  (149,0x41adcfff,[88937]),
  (151,0x10000201dcfff,[]),
  (157,0x400211cefff,[69061])]
private def g3_41p2 : List Row := [(163,0xa0efff,[]),
  (167,0x1902fff,[]),
  (173,0x2000615c7ff,[]),
  (179,0x40b0fff,[]),
  (181,0x10de7ff,[]),
  (191,0x107efff,[]),
  (193,0x4000b6fff,[]),
  (197,0x2004058fff,[]),
  (199,0x2000c54bff,[]),
  (211,0xc8fff,[]),
  (223,0xae7ff,[]),
  (227,0x400000cbff,[])]
private def g3_41p3 : List Row := [(229,0x4842fff,[]),
  (233,0x200100e3ff,[]),
  (239,0x10010000ffd,[]),
  (241,0x4087ff,[]),
  (251,0x83bd,[])]
private def g3_41 : List Row := g3_41p0 ++ g3_41p1 ++ g3_41p2 ++ g3_41p3
private def g3_43p0 : List Row := [(47,0x8080e9f9fff,[]),
  (53,0x80121f7fff,[]),
  (59,0x121cce2dfff,[]),
  (61,0x875addfff,[235421]),
  (67,0x200211b62dfff,[25147]),
  (71,0x90b5dfff,[]),
  (73,0x400046bdfff,[]),
  (79,0x39edfff,[]),
  (83,0x327dfff,[]),
  (89,0x1030fcfff,[]),
  (97,0x100c6dfff,[]),
  (101,0x2101004bdfff,[])]
private def g3_43p1 : List Row := [(103,0x88675fff,[]),
  (107,0xa2a6d7ff,[]),
  (109,0x404775fff,[]),
  (113,0x22000042dfff,[]),
  (127,0x40096dfff,[119237]),
  (131,0x101055dfff,[]),
  (137,0x3121bfff,[]),
  (139,0x1000002dddfff,[]),
  (149,0x84265fff,[]),
  (151,0x141efff,[]),
  (157,0x10003dfff,[]),
  (163,0x50fc7fd,[])]
private def g3_43p2 : List Row := [(167,0x200501fa4fff,[]),
  (173,0x80000401d7ff,[]),
  (179,0x2fcfff,[]),
  (181,0x40d97ff,[]),
  (191,0x822e9fff,[]),
  (193,0x20ecdfd,[]),
  (197,0x6dfff,[]),
  (199,0x21004a9fff,[]),
  (211,0x494ffd,[]),
  (223,0x288fff,[]),
  (227,0x20405fff,[]),
  (229,0x1000000308fff,[])]
private def g3_43p3 : List Row := [(233,0x44097fd,[]),
  (239,0x20000016ff,[]),
  (241,0x147ff,[])]
private def g3_43 : List Row := g3_43p0 ++ g3_43p1 ++ g3_43p2 ++ g3_43p3
private def g3_47p0 : List Row := [(53,0x410c4f3fff,[113717,112417,55673]),
  (59,0x1110240cebfff,[]),
  (61,0x40255e4bfff,[95441]),
  (67,0x408c82bfff,[59263]),
  (71,0x15e13fff,[15089]),
  (73,0x10048047bfff,[84803,43343]),
  (79,0x20001041b3fff,[]),
  (83,0x10003217afff,[48907]),
  (89,0xa0577bfff,[]),
  (97,0x8708d3fff,[]),
  (101,0x40040833bfff,[]),
  (103,0x4101205c2fff,[])]
private def g3_47p1 : List Row := [(107,0x1008026bfff,[]),
  (109,0x200009f3fff,[103349]),
  (113,0x804106bfff,[]),
  (127,0x1000025423fff,[]),
  (131,0x4473afff,[]),
  (137,0xf61fff,[]),
  (139,0xb73eff,[70621]),
  (149,0x2000d3bffd,[]),
  (151,0x101313eff,[]),
  (157,0x2041806baff,[]),
  (163,0x15a1bfff,[]),
  (167,0x810a3eff,[])]
private def g3_47p2 : List Row := [(173,0x90cbdff,[]),
  (179,0x20caffd,[]),
  (181,0x808c63efd,[]),
  (191,0xc0bfff,[]),
  (193,0x14bfff,[]),
  (197,0x53bff,[57457]),
  (199,0x6043fff,[]),
  (211,0x200342aff,[]),
  (223,0x841bff,[]),
  (227,0x8000153a7f,[]),
  (229,0x227107f,[]),
  (233,0x1003aff,[])]
private def g3_47p3 : List Row := [(239,0x4011ff,[]),
  (241,0x247d,[])]
private def g3_47 : List Row := g3_47p0 ++ g3_47p1 ++ g3_47p2 ++ g3_47p3
private def g3_53p0 : List Row := [(59,0x887f67fff,[]),
  (61,0x52a97fff,[]),
  (67,0x704020b7ffd,[36847]),
  (71,0x4100573fff,[]),
  (73,0x204a47fff,[83323]),
  (79,0x41c37fff,[]),
  (83,0x2372fff,[]),
  (89,0x100401016ffff,[140939]),
  (97,0x8f3fff,[]),
  (101,0x21177ffd,[]),
  (103,0x940473fff,[]),
  (107,0x81100125fff,[])]
private def g3_53p1 : List Row := [(109,0x20217fff,[]),
  (113,0x401b977ff,[]),
  (127,0x800127fff,[]),
  (131,0x52f3fff,[]),
  (137,0x127ffd,[]),
  (139,0x400193fff,[81181,39209]),
  (149,0x84e3ffd,[]),
  (151,0x90097dff,[]),
  (157,0x400104642fff,[]),
  (163,0x40000847fff,[]),
  (167,0x1800477ff,[]),
  (173,0x801957ff,[])]
private def g3_53p2 : List Row := [(179,0x1141dff,[]),
  (181,0x53fdf,[]),
  (191,0x400c242dfd,[]),
  (193,0x2111fff,[]),
  (197,0x827bff,[]),
  (199,0x90ffd,[]),
  (211,0x4000020bfd,[]),
  (223,0x37fd,[]),
  (227,0x19ff,[]),
  (229,0x22ff,[])]
private def g3_53 : List Row := g3_53p0 ++ g3_53p1 ++ g3_53p2
private def g3_59p0 : List Row := [(61,0x8096cfdff,[]),
  (67,0x180e980ffff,[]),
  (71,0x1000444bfff,[134507]),
  (73,0x21a00ef7ff,[]),
  (79,0x44b5704ffff,[]),
  (83,0x4010a6fbff,[132499]),
  (89,0x405effff,[]),
  (97,0xae3fff,[]),
  (101,0xa98a87dff,[103577,65033]),
  (103,0x111147fff,[]),
  (107,0x126bfff,[]),
  (109,0x85d86fff,[])]
private def g3_59p1 : List Row := [(113,0x10000196275ff,[]),
  (127,0x400032f5ff,[]),
  (131,0x44527fff,[]),
  (137,0x340a9145fff,[]),
  (139,0x216fdff,[]),
  (149,0x406bdff,[]),
  (151,0x6fdff,[]),
  (157,0x54efff,[]),
  (163,0x4008106ffd,[]),
  (167,0x2000810adff,[]),
  (173,0x1170ddff,[]),
  (179,0x1183bff,[])]
private def g3_59p2 : List Row := [(181,0x4042fffd,[]),
  (191,0x2103004fff,[]),
  (193,0x22c7fd,[]),
  (197,0x800008f9fd,[]),
  (199,0x1000044ffd,[]),
  (211,0x209ff,[]),
  (223,0x82fd,[])]
private def g3_59 : List Row := g3_59p0 ++ g3_59p1 ++ g3_59p2
private def g3_61p0 : List Row := [(67,0x882ca1fffd,[78409,48899]),
  (71,0x8215c1ffff,[]),
  (73,0x8102d04e3ff,[]),
  (79,0x20000818defff,[123503]),
  (83,0xd61ccbff,[]),
  (89,0x81501dfff,[]),
  (97,0x222896bfff,[]),
  (101,0x3015cdffd,[]),
  (103,0x202838fdfd,[]),
  (107,0x8200517fff,[77281]),
  (109,0x80024260bbff,[]),
  (113,0xd87fff,[])]
private def g3_61p1 : List Row := [(127,0x200000902fbff,[]),
  (131,0x2042c93fff,[]),
  (137,0x8448fffd,[75821]),
  (139,0x200061efff,[]),
  (149,0x20850d3ff,[]),
  (151,0x80a0bfff,[]),
  (157,0x48007fff,[]),
  (163,0x1643bff,[]),
  (167,0x80000001afff,[]),
  (173,0x1004414d7ff,[]),
  (179,0x3007fff,[]),
  (181,0x200ebff,[])]
private def g3_61p2 : List Row := [(191,0x1002483ff,[]),
  (193,0x60d1ff,[]),
  (197,0x1000174ff,[]),
  (199,0x580a3ff,[]),
  (211,0x841049fd,[])]
private def g3_61 : List Row := g3_61p0 ++ g3_61p1 ++ g3_61p2
private def g3_67p0 : List Row := [(71,0x80080567ffff,[]),
  (73,0x30022ffff,[]),
  (79,0x50004407ffff,[]),
  (83,0x4069a7bff,[]),
  (89,0x10000a3a4fff,[]),
  (97,0x2200216fff,[]),
  (101,0x40040511dfbf,[]),
  (103,0x2000381ffbf,[20897]),
  (107,0x2000000835fff,[]),
  (109,0x61ffff,[]),
  (113,0x24042ffff,[]),
  (127,0x1069d7ff,[])]
private def g3_67p1 : List Row := [(131,0x1141bfff,[]),
  (137,0x8417fbf,[]),
  (139,0x99bffd,[]),
  (149,0x1004ffff,[]),
  (151,0x38ffff,[]),
  (157,0x1000cfff,[]),
  (163,0x80127bff,[40127]),
  (167,0x1000001cfff,[]),
  (173,0x40000062fdff,[]),
  (179,0xeffd,[]),
  (181,0x83bff,[]),
  (191,0x5103ff,[])]
private def g3_67p2 : List Row := [(193,0x4000426dbd,[]),
  (197,0x8099ff,[]),
  (199,0x8002093ff,[]),
  (211,0xbfd,[])]
private def g3_67 : List Row := g3_67p0 ++ g3_67p1 ++ g3_67p2
private def g3_71p0 : List Row := [(73,0x84012837fff,[]),
  (79,0x5c73fff,[]),
  (83,0x1005ffff,[]),
  (89,0x30157fff,[]),
  (97,0x20004063bffd,[]),
  (101,0x106ffff,[]),
  (103,0x8000eb73fff,[]),
  (107,0x957fff,[]),
  (109,0x22877bff,[]),
  (113,0x42063ffff,[69779]),
  (127,0x2200177ff,[]),
  (131,0x2114fff,[])]
private def g3_71p1 : List Row := [(137,0x11efff,[]),
  (139,0x1000018337fd,[]),
  (149,0x6037ff,[]),
  (151,0x208026fff,[]),
  (157,0x103fff,[]),
  (163,0x2e6ff,[]),
  (167,0x100012097fd,[]),
  (173,0x52197ff,[]),
  (179,0x2040067ff,[]),
  (181,0x100400b7ff,[]),
  (191,0x102027ff,[]),
  (193,0x201dfd,[])]
private def g3_71p2 : List Row := [(197,0x40156fd,[]),
  (199,0x40000a5fd,[])]
private def g3_71 : List Row := g3_71p0 ++ g3_71p1 ++ g3_71p2
private def g3_73p0 : List Row := [(79,0xc04b7fff,[]),
  (83,0x822ef3ff,[]),
  (89,0x1862f7ff,[]),
  (97,0x100000086d7ff,[]),
  (101,0x20100902ffff,[]),
  (103,0x8908bf7ff,[36853]),
  (107,0x4404ffff,[]),
  (109,0x2c74fff,[77359]),
  (113,0x1047fbff,[45593]),
  (127,0x245d3ff,[]),
  (131,0x1000afdff,[]),
  (137,0x2000c10677fd,[])]
private def g3_73p1 : List Row := [(139,0x682bbff,[]),
  (149,0x345f5fd,[]),
  (151,0x2cd5ff,[]),
  (157,0x8013fff,[]),
  (163,0x10006c7ff,[]),
  (167,0x2bdfd,[]),
  (173,0x1000023fff,[]),
  (179,0x200800137ff,[]),
  (181,0x3977d,[]),
  (191,0x800a3ff,[]),
  (193,0x100817ff,[]),
  (197,0x20613ff,[])]
private def g3_73p2 : List Row := [(199,0x287fd,[])]
private def g3_73 : List Row := g3_73p0 ++ g3_73p1 ++ g3_73p2
private def g3_79p0 : List Row := [(83,0x100032fff,[]),
  (89,0x88008dfff,[]),
  (97,0x801ebffd,[]),
  (101,0x21097fff,[71023]),
  (103,0x803b7bfff,[17161]),
  (107,0x8000500dfff,[]),
  (109,0x2a426fff,[]),
  (113,0x10400affff,[]),
  (127,0x9415fff,[]),
  (131,0x1010dfff,[]),
  (137,0x1000000147fff,[]),
  (139,0x88ffff,[])]
private def g3_79p1 : List Row := [(149,0x80008a7ff,[]),
  (151,0x851efff,[]),
  (157,0x907bfd,[]),
  (163,0x2034227ff,[]),
  (167,0x27fbf,[]),
  (173,0x100424fff,[]),
  (179,0x46cdfd,[]),
  (181,0x1000000927fd,[]),
  (191,0x240bfd,[]),
  (193,0xbfd,[]),
  (197,0x40086ff,[]),
  (199,0x4097f,[])]
private def g3_79 : List Row := g3_79p0 ++ g3_79p1
private def g3_83p0 : List Row := [(89,0x20000040dffff,[]),
  (97,0x80009e7ff,[]),
  (101,0x21297ffd,[15319]),
  (103,0x287dfff,[]),
  (107,0x1000757fd,[]),
  (109,0x4000409abff,[]),
  (113,0x20000080effff,[]),
  (127,0x200a5bff,[]),
  (131,0x100000106fff,[]),
  (137,0xe4fff,[]),
  (139,0xd066fff,[]),
  (149,0x30094ffd,[])]
private def g3_83p1 : List Row := [(151,0x2a004bff,[]),
  (157,0x11fff,[]),
  (163,0x4010fff,[]),
  (167,0x81237fd,[]),
  (173,0xb0dff,[]),
  (179,0x4bff,[]),
  (181,0x97ff,[]),
  (191,0x200b7f,[]),
  (193,0x9fff,[]),
  (197,0x7fc,[]),
  (199,0x1087d,[])]
private def g3_83 : List Row := g3_83p0 ++ g3_83p1
private def g3_89p0 : List Row := [(97,0x4220093ffd,[]),
  (101,0x1008000366fff,[]),
  (103,0x800002a6fff,[]),
  (107,0x122005fff,[]),
  (109,0x23b5fff,[]),
  (113,0x4020001bfff,[]),
  (127,0x41d0ffd,[]),
  (131,0x2003021fff,[]),
  (137,0x804cfff,[]),
  (139,0x6cfff,[]),
  (149,0x100277ff,[]),
  (151,0x40006cdb7f,[])]
private def g3_89p1 : List Row := [(157,0x80009ffd,[]),
  (163,0x16fff,[]),
  (167,0xfdff,[]),
  (173,0x101004ffd,[]),
  (179,0x47ff,[]),
  (181,0x800016e7f,[]),
  (191,0x819fd,[]),
  (193,0x4057f,[])]
private def g3_89 : List Row := g3_89p0 ++ g3_89p1
private def g3_97p0 : List Row := [(101,0x20000049fbff,[]),
  (103,0x401000187ffd,[]),
  (107,0x4239ffd,[32377]),
  (109,0x4080a6fff,[]),
  (113,0x100c3fff,[]),
  (127,0x40400010cbff,[]),
  (131,0x827ffd,[]),
  (137,0x221bfff,[]),
  (139,0x931eff,[]),
  (149,0xcb77d,[]),
  (151,0x28cfff,[]),
  (157,0x20437fd,[])]
private def g3_97p1 : List Row := [(163,0x2bff,[]),
  (167,0xffd,[]),
  (173,0x8000000027fd,[]),
  (179,0xe5fd,[]),
  (181,0x136df,[])]
private def g3_97 : List Row := g3_97p0 ++ g3_97p1
private def g3_101p0 : List Row := [(103,0x400045efff,[]),
  (107,0x40057ffd,[]),
  (109,0x20c1006fff,[]),
  (113,0x8100027fff,[]),
  (127,0x400a36f7d,[]),
  (131,0x800001ff7f,[]),
  (137,0x10237fbd,[]),
  (139,0xb2bfff,[]),
  (149,0x84317fd,[]),
  (151,0x998f7f,[]),
  (157,0x1009dff,[33199]),
  (163,0x80102bff,[])]
private def g3_101p1 : List Row := [(167,0xafbf,[]),
  (173,0x10020cd7d,[]),
  (179,0x1000001b7f,[]),
  (181,0x505ff,[])]
private def g3_101 : List Row := g3_101p0 ++ g3_101p1
private def g3_103p0 : List Row := [(107,0x257ffd,[]),
  (109,0x702fff,[]),
  (113,0x40013efff,[]),
  (127,0x56fff,[27283]),
  (131,0x2200f7ff,[]),
  (137,0x934fbf,[]),
  (139,0x100000003febf,[]),
  (149,0x48a407ff,[]),
  (151,0x3ffd,[]),
  (157,0x8837fd,[]),
  (163,0x66efd,[]),
  (167,0x212ffd,[])]
private def g3_103p1 : List Row := [(173,0x8002069ff,[]),
  (179,0x7bfd,[]),
  (181,0x100fdf,[])]
private def g3_103 : List Row := g3_103p0 ++ g3_103p1
private def g3_107p0 : List Row := [(109,0xc11fff,[]),
  (113,0x43efff,[]),
  (127,0x1b3bfd,[]),
  (131,0x205fff,[]),
  (137,0x915fff,[]),
  (139,0x21007fff,[]),
  (149,0x100247ff,[]),
  (151,0x24317ff,[]),
  (157,0x82b3fd,[]),
  (163,0x101bff,[]),
  (167,0x10046ff,[]),
  (173,0x4aff,[])]
private def g3_107p1 : List Row := [(179,0x8000842fd,[]),
  (181,0x810ff,[])]
private def g3_107 : List Row := g3_107p0 ++ g3_107p1
private def g3_109p0 : List Row := [(113,0x77ff,[]),
  (127,0x1019fff,[]),
  (131,0x8c8fff,[]),
  (137,0x28236ff,[]),
  (139,0x40e09eff,[]),
  (149,0x2443bfd,[]),
  (151,0x80efff,[]),
  (157,0x40007bfd,[]),
  (163,0x800024107fd,[]),
  (167,0x220eff,[]),
  (173,0x7ff,[]),
  (179,0x3fd,[])]
private def g3_109p1 : List Row := [(181,0x12fd,[])]
private def g3_109 : List Row := g3_109p0 ++ g3_109p1
private def g3_113 : List Row := [(127,0x128dfff,[]),
  (131,0x48abf7f,[]),
  (137,0x89a0fff,[]),
  (139,0x904beff,[]),
  (149,0x27f7f,[]),
  (151,0x9f7fd,[]),
  (157,0x1083ff,[]),
  (163,0x97fd,[]),
  (167,0xb4ff,[]),
  (173,0x10000000405bd,[]),
  (179,0x203bd,[])]
private def g3_127 : List Row := [(131,0x800021fff,[]),
  (137,0x121fff,[]),
  (139,0x7efd,[]),
  (149,0x100057fd,[]),
  (151,0x6a0bff,[]),
  (157,0x20a80bfd,[]),
  (163,0xfff,[]),
  (167,0x3ff,[]),
  (173,0x905d,[])]
private def g3_131 : List Row := [(137,0xa37ff,[]),
  (139,0x800000101bff,[]),
  (149,0x1097ff,[]),
  (151,0x80000314ff,[]),
  (157,0x217ff,[]),
  (163,0xeafd,[]),
  (167,0x201ff,[])]
private def g3_137 : List Row := [(139,0x3028fff,[]),
  (149,0xaa7ff,[]),
  (151,0xeeff,[]),
  (157,0x80aefd,[]),
  (163,0x10000002fd,[]),
  (167,0x102fd,[])]
private def g3_139 : List Row := [(149,0x43907fd,[]),
  (151,0x22967f,[]),
  (157,0x5bfd,[]),
  (163,0x29fd,[]),
  (167,0x44bd,[])]
private def g3_149 : List Row := [(151,0x1015ff,[]),
  (157,0x4012fd,[]),
  (163,0x4fd,[])]
private def g3_151 : List Row := [(157,0x5ff,[]),
  (163,0x17d,[])]
private def g5_7p0 : List Row := [(11,0x3ffefffffffef,[5173727,5113193,5056421,4837337,4832501,4575257,4495907,4182293,4022861,3828911,3778853,3672563,3331421,2466449,2206157,2025707,1386647,986849,716099,678353,435077,115667,98183,8159]),
  (13,0x23feffdffffff,[4327003,3624763,3577213,3415297,3208651,2995009,2852869,2611309,2482471,2272639,2146663,2105377,2035417,1963903,1849249,975097,624109]),
  (17,0x1f7f5dfffffff,[3100943,2794193,2708339,2423669,2404211,2244293,1660247,1637297,1216661,944693,444443]),
  (19,0x286ffffffffff,[2943793,2798479,2751283,2014069,1960879,1385863,1338829,1041289,860683,782437,763531,491233,210559,5029]),
  (23,0x93dfffffffff,[2315069,2021933,1990283,1650191,980171,202877,50339]),
  (29,0x1abefffffdff,[1688387,1307591,935633,504599,493247]),
  (31,0x29c853ddffff7,[967921,452281,236281,14653]),
  (37,0x11679affffff7,[1343659,1116637,909577,743581,270961]),
  (41,0x20033fdffefff,[1292519,1281821,226211,71147]),
  (43,0x30611b7ffdff7,[1142371,714793]),
  (47,0x14c499fffbfff,[1179557,561023,388733,282341,209939]),
  (53,0xc5b667ff7ff7,[931199,463901,402011])]
private def g5_7p1 : List Row := [(59,0x210666ffeffff,[502517,308111,89681]),
  (61,0xa60febdffff,[828109,715909,536689,479749,120793]),
  (67,0x800d77bbffff,[601621,434479,169657]),
  (71,0x144448fd7fff7,[614021,278699]),
  (73,0x107b5eff7ff,[51409]),
  (79,0x50c7ccffffb,[600181,218737]),
  (83,0x2000576bffff7,[]),
  (89,0x102b67fffff,[347609,115373]),
  (97,0x24e6fffff3,[489439]),
  (101,0xc22268ffffff,[175361,127331]),
  (103,0x20210efffff,[16459]),
  (107,0x80047fffff,[375311,264827,225917])]
private def g5_7p2 : List Row := [(109,0x402307dbfffb,[]),
  (113,0x700c7fffff,[]),
  (127,0x91c8eaffff7,[253579]),
  (131,0x20984487afff7,[355559]),
  (137,0x418803ffffff,[68687]),
  (139,0x8c10212ffff7,[286633]),
  (149,0x802ad7df7f7,[284369]),
  (151,0x92002ffffff,[94789]),
  (157,0x2005c71ffff7,[]),
  (163,0x4001fff7ff,[]),
  (167,0xd58dfff3,[]),
  (173,0x109093ffff3,[277703,203033])]
private def g5_7p3 : List Row := [(179,0x109dedfff7,[120431]),
  (181,0x2476f7ff7,[172327]),
  (191,0x84466dfffb,[228713]),
  (193,0x99d7fffb,[]),
  (197,0x804c9f7ff7,[110723]),
  (199,0x100588129fff7,[242917,236083]),
  (211,0x28402bbffff,[]),
  (223,0x800b0b7fffb,[]),
  (227,0x420bfffff,[]),
  (229,0x14497ffff3,[]),
  (233,0x4108cbfff3,[150323]),
  (239,0x18825dfff3,[])]
private def g5_7p4 : List Row := [(241,0x40500bbdff3,[]),
  (251,0x276fff3,[]),
  (257,0x11001092ffff7,[]),
  (263,0x1015249edfff,[]),
  (269,0x403fffb,[]),
  (271,0x81c19ffff,[110563]),
  (277,0x1c43fff7,[]),
  (281,0x18010007fbff7,[]),
  (283,0x1286bfff,[]),
  (293,0x1b1fffb,[]),
  (307,0x10535dff7,[]),
  (311,0x200080458fffb,[154727])]
private def g5_7p5 : List Row := [(313,0x40167ffb,[]),
  (317,0x11e1bfff,[]),
  (331,0xadfff7,[]),
  (337,0x327ff3,[]),
  (347,0x2000062fff3,[]),
  (349,0x40eeff7,[]),
  (353,0x453dff,[]),
  (359,0x2807ff3,[]),
  (367,0x8296efb,[]),
  (373,0x8677f3,[]),
  (379,0x5df7,[]),
  (383,0x1a3b3,[])]
private def g5_7 : List Row := g5_7p0 ++ g5_7p1 ++ g5_7p2 ++ g5_7p3 ++ g5_7p4 ++ g5_7p5
private def g5_11p0 : List Row := [(13,0x3f1ff9fffffff,[2787773,2681417,2363981,1636247,1487663,1221263,1167209,945653,918143,444077,149321]),
  (17,0x3aecbdfffffef,[1774327,1683553,1484701,1395811,333103,326713,263719,247927]),
  (19,0x1eaa7ffffffff,[1680491,1487999,1440077,1062293,1048247]),
  (23,0x108e5b7ffffef,[1535533,1157131,648007,294493,252199,83173]),
  (29,0xb87ffeffdef,[285613]),
  (31,0x40931bffffef,[849647,592811,151859]),
  (37,0x101edf7fff7ef,[650999,643781,375653]),
  (41,0x477fffefef,[705373,423109,131503]),
  (43,0x181b5fdedfff,[577043]),
  (47,0x102bdbffbfff,[690397,666661,644737,430021,329149,204367]),
  (53,0x11a5073db7fef,[487009,407833]),
  (59,0x18068feffff,[561607,495727,208891,199543,195631,180601])]
private def g5_11p1 : List Row := [(61,0x5fbddffef,[200183,84743]),
  (67,0x200087eebffff,[466451,90599]),
  (71,0x2f153c75ffef,[]),
  (73,0x881815afffef,[]),
  (79,0x234d9cfffef,[329507,61493]),
  (83,0x885bfffef,[]),
  (89,0x40516bffff,[322249]),
  (97,0x80108c7bffef,[]),
  (101,0x20011d7fffef,[]),
  (103,0x122125fffff,[280361]),
  (107,0x200c343a3dfef,[]),
  (109,0x11084547ffef,[317687,151247])]
private def g5_11p2 : List Row := [(113,0x13218fdffef,[229423]),
  (127,0x3231d9dfef,[]),
  (131,0x1104efffef,[83197]),
  (137,0x20020f7ffef,[]),
  (139,0x1018b6bffef,[]),
  (149,0x90821effff,[]),
  (151,0x820001f6ffef,[]),
  (157,0x10000103f7fef,[]),
  (163,0x2ecfffef,[100523]),
  (167,0x10002031fffb,[]),
  (173,0x1800a024b7fef,[]),
  (179,0x4440200dffff,[])]
private def g5_11p3 : List Row := [(181,0x10014cffeb,[]),
  (191,0x10004a67fef,[]),
  (193,0x37c7fef,[]),
  (197,0x8c07ffef,[]),
  (199,0x410042e6dfef,[]),
  (211,0x2000d77ffef,[]),
  (223,0x251b7feb,[]),
  (227,0x20200834fffb,[]),
  (229,0x4000047feef,[]),
  (233,0x108113d3feb,[]),
  (239,0x400418d5fef,[]),
  (241,0x880affeb,[])]
private def g5_11p4 : List Row := [(251,0x200407ffef,[]),
  (257,0x4004005b6feb,[]),
  (263,0x10008522bfeb,[]),
  (269,0x200000818ffeb,[]),
  (271,0x40000035ffeb,[]),
  (277,0x40617b7ef,[]),
  (281,0x68cf7ef,[]),
  (283,0x158f7ef,[]),
  (293,0x24fbeb,[]),
  (307,0x40842fef,[]),
  (311,0x10a37eb,[105673]),
  (313,0x20400073ffb,[])]
private def g5_11p5 : List Row := [(317,0x20093feb,[]),
  (331,0x56b,[])]
private def g5_11 : List Row := g5_11p0 ++ g5_11p1 ++ g5_11p2 ++ g5_11p3 ++ g5_11p4 ++ g5_11p5
private def g5_13p0 : List Row := [(17,0x15dfafdffffbf,[1175033,814439]),
  (19,0xa0fbfdffff5f,[1466197,1438267,1138387,573751,356641,96241]),
  (23,0xd15bb5fffedf,[1062527,248669,103217]),
  (29,0x262137ffffddf,[1052669,848201,761903,742991,118553]),
  (31,0xab2ffdfbdf,[748159,739303,422239]),
  (37,0x263365ffdf7df,[430039,266113]),
  (41,0x205392abfefdf,[597071]),
  (43,0x41463ffdfff,[]),
  (47,0x906372ffbfff,[31883]),
  (53,0x2041457f7fff,[]),
  (59,0x44120ebeffdf,[419807,206639]),
  (61,0x20355649dffff,[292003,134221])]
private def g5_13p1 : List Row := [(67,0x2000415bbffdf,[]),
  (71,0x105b07ffff,[9629]),
  (73,0x1c0b8fffdf,[]),
  (79,0x30114ffffb,[305971]),
  (83,0x60419b9ffdf,[268817]),
  (89,0x4010027dbfdf,[8039]),
  (97,0x81002ad77fdf,[213211]),
  (101,0x200014abffff,[]),
  (103,0x100010f7ffdf,[]),
  (107,0x5000464fffdf,[]),
  (109,0x1004cfdffdf,[194707]),
  (113,0x840814a6ffdf,[])]
private def g5_13p2 : List Row := [(127,0x893fffdb,[]),
  (131,0x202010df7efdb,[]),
  (137,0x10106b2dffdb,[]),
  (139,0x8018b3ffdb,[104851,43441]),
  (149,0x200001d6affdf,[]),
  (151,0x72f7fff,[]),
  (157,0x540977fdb,[]),
  (163,0x60414c37fdb,[]),
  (167,0x100b5ffdf,[]),
  (173,0x100000079ffdb,[164771,63311]),
  (179,0x92a0b7fdf,[]),
  (181,0x101006bdfdf,[])]
private def g5_13p3 : List Row := [(191,0x21c32dfdf,[]),
  (193,0x154fbfdb,[139057]),
  (197,0x2203affdb,[]),
  (199,0x110b5bfdf,[]),
  (211,0x40d67fdf,[]),
  (223,0x406418ffdf,[]),
  (227,0x8400002dbfdf,[75407]),
  (229,0x80000fdffb,[]),
  (233,0xc53bffb,[]),
  (239,0x2123ffdb,[]),
  (241,0x2408035fff,[]),
  (251,0x10284ffdb,[])]
private def g5_13p4 : List Row := [(257,0x8013fff,[]),
  (263,0x14813bfdf,[93059]),
  (269,0x4607fdf,[]),
  (271,0x20511fdb,[]),
  (277,0x2224bfdb,[]),
  (281,0x3c77fb,[]),
  (283,0x440b7db,[]),
  (293,0x8011fdb,[]),
  (307,0x28043db,[]),
  (311,0x1016db,[]),
  (313,0x40025b,[])]
private def g5_13 : List Row := g5_13p0 ++ g5_13p1 ++ g5_13p2 ++ g5_13p3 ++ g5_13p4
private def g5_17p0 : List Row := [(19,0x6368f7ffffbf,[1206761,1109741,1105103,1030223,687881,508829,160859,88997]),
  (23,0x297fb9bffffbf,[752299,606013,467149,280477]),
  (29,0x3bd3ffffdbb,[735247,722443,605431,255301]),
  (31,0x215437bffbbf,[]),
  (37,0x8ae73dff7bf,[577721,338627,298307,143537]),
  (41,0x2d7b73efbf,[]),
  (43,0x430fedfffbf,[262217,244367]),
  (47,0x2282e1ffaffbf,[491371,420313,407707,40351]),
  (53,0x321b203f7fbf,[259807,147337]),
  (59,0x9024b5bcffff,[]),
  (61,0x17a5bdffbf,[241793]),
  (67,0x10103abbdfbf,[])]
private def g5_17p1 : List Row := [(71,0x4a0677ffbb,[283501,170041]),
  (73,0xa0107e7dfff,[]),
  (79,0x10003b86ffbf,[78509]),
  (83,0x5afffbb,[]),
  (89,0x896a04e7fbf,[196993]),
  (97,0x810101fffbf,[]),
  (101,0x8000691bffbf,[]),
  (103,0x84005fdfbf,[]),
  (107,0x80fdffbf,[]),
  (109,0xa2afffbf,[]),
  (113,0x801810b77fbf,[]),
  (127,0x80000c1d5fbf,[])]
private def g5_17p2 : List Row := [(131,0x10002749ff7bf,[]),
  (137,0x8a67f7bf,[]),
  (139,0x200401a73ffbb,[]),
  (149,0x808147f7bb,[107839]),
  (151,0x500837ffbf,[]),
  (157,0x8002001fffbb,[]),
  (163,0x400040fbfff,[109433]),
  (167,0x10217dfbf,[133363]),
  (173,0x20500080fddfb,[]),
  (179,0x100913ffbb,[]),
  (181,0x100009eefbb,[]),
  (191,0x768b7dbb,[])]
private def g5_17p3 : List Row := [(193,0x2c3dfff,[]),
  (197,0x21089ffbf,[]),
  (199,0x1308cffbb,[]),
  (211,0x10200317fbf,[]),
  (223,0x2435fbf,[52121]),
  (227,0x11857ffb,[]),
  (229,0x100a04ffbb,[]),
  (233,0x810053cfbf,[]),
  (239,0x100000cf7bb,[]),
  (241,0x806bdfbb,[]),
  (251,0xa0077fbb,[]),
  (257,0x40415fbb,[83341])]
private def g5_17p4 : List Row := [(263,0x4c5fbf,[]),
  (269,0x10108fbf,[]),
  (271,0x5000497bb,[]),
  (277,0x4001ffb,[]),
  (281,0x1b7bb,[]),
  (283,0x20065bb,[])]
private def g5_17 : List Row := g5_17p0 ++ g5_17p1 ++ g5_17p2 ++ g5_17p3 ++ g5_17p4
private def g5_19p0 : List Row := [(23,0x42acdfffffff,[810209,768947,746771,683939,572027,394403,91589]),
  (29,0x1493b13fffdff,[196037]),
  (31,0x140133ffdffff,[588229,493057,151651]),
  (37,0x777fff77f,[353299]),
  (41,0x204025bffef7f,[]),
  (43,0x1249a9bfdfff,[]),
  (47,0x4ca57fbf7f,[110771,43223]),
  (53,0x5020062f7fff,[]),
  (59,0x1047c25eff7f,[222311]),
  (61,0x16b7e5ff7f,[49033,21493]),
  (67,0x81ddbdf7f,[284299,141331]),
  (71,0x48004447ff7f,[])]
private def g5_19p1 : List Row := [(73,0x4a85c4ff7b,[68911]),
  (79,0x5095f377f,[]),
  (83,0x1002dbfff7b,[]),
  (89,0x2965fbf7f,[188849]),
  (97,0x200010057ff7f,[205159]),
  (101,0x80330bbfffb,[]),
  (103,0x2800a9fff7f,[]),
  (107,0x80c40ebbf7b,[]),
  (109,0x82295ff7b,[]),
  (113,0x800411733f7f,[]),
  (127,0xd37ff7b,[117937]),
  (131,0x1084007ff7f,[75521])]
private def g5_19p2 : List Row := [(137,0x90141eff7b,[]),
  (139,0x1000001abbf7f,[]),
  (149,0x6238ffff,[]),
  (151,0x10000021f6f7b,[]),
  (157,0x8000a4dff7f,[]),
  (163,0x1001019dff7b,[]),
  (167,0x828f9f7f,[]),
  (173,0x2864417f7f,[]),
  (179,0x40010840df7f,[]),
  (181,0x8001405df7b,[]),
  (191,0x2028908df7f,[]),
  (193,0x20bbf7f,[])]
private def g5_19p3 : List Row := [(197,0x422bf7f,[39089]),
  (199,0x41081bb7b,[]),
  (211,0x997df7b,[]),
  (223,0x1027b77b,[]),
  (227,0x6beb7b,[]),
  (229,0x20000009ff7f,[]),
  (233,0x309ed7f,[]),
  (239,0x2000100431f7b,[]),
  (241,0x40002777f,[]),
  (251,0x42086f7f,[]),
  (257,0x3bf7b,[]),
  (263,0x8001c5b7b,[])]
private def g5_19p4 : List Row := [(269,0x4000937b,[]),
  (271,0x24d7b,[])]
private def g5_19 : List Row := g5_19p0 ++ g5_19p1 ++ g5_19p2 ++ g5_19p3 ++ g5_19p4
private def g5_23p0 : List Row := [(29,0x11c147beffcff,[416827,111499]),
  (31,0xb5d5137ffbff,[466223]),
  (37,0x70062feff6ff,[]),
  (41,0x18291bbeeff,[288577]),
  (43,0x14463ffdeff,[321509]),
  (47,0x4a0424ffbeff,[]),
  (53,0x2008257f7eff,[]),
  (59,0xd09f3efefb,[66739]),
  (61,0x2299799feff,[183269]),
  (67,0x181111d1fffb,[]),
  (71,0x464bd7befb,[]),
  (73,0x100218eff6ff,[102257])]
private def g5_23p1 : List Row := [(79,0x100248f7eff,[]),
  (83,0x2025603fbfff,[15271]),
  (89,0x20e17bbefb,[]),
  (97,0x8012181bfefb,[]),
  (101,0x100019bd3eff,[]),
  (103,0x1013bfeff,[15017]),
  (107,0x2000154b7eff,[]),
  (109,0x37affff,[]),
  (113,0x100dabfeff,[]),
  (127,0x208049feefb,[]),
  (131,0x2000123e3eefb,[]),
  (137,0x4bafefb,[])]
private def g5_23p2 : List Row := [(139,0x60bfeff,[]),
  (149,0x8019feff,[]),
  (151,0x10028a93beff,[]),
  (157,0x200914feff,[]),
  (163,0x8114fcefb,[]),
  (167,0x2000834dbefb,[]),
  (173,0x10000bdddff,[95803,61609]),
  (179,0x12040fdfb,[]),
  (181,0x6cbfeff,[]),
  (191,0xa0e3eff,[]),
  (193,0xb49efb,[]),
  (197,0xaa4b2efb,[])]
private def g5_23p3 : List Row := [(199,0x241beff,[]),
  (211,0x57bcfb,[]),
  (223,0x822aeff,[]),
  (227,0x1123cff,[]),
  (229,0x20b6ff,[]),
  (233,0x4cbdfb,[]),
  (239,0x1420eff,[]),
  (241,0x86eff,[]),
  (251,0x8001000e47b,[]),
  (257,0x127f,[])]
private def g5_23 : List Row := g5_23p0 ++ g5_23p1 ++ g5_23p2 ++ g5_23p3
private def g5_29p0 : List Row := [(31,0x14880eeff9ff,[159779]),
  (37,0x421113fff5ff,[305471]),
  (41,0x10a91bfedfb,[]),
  (43,0x28303b66dfff,[284213]),
  (47,0x2000f9eebdff,[]),
  (53,0x30000043f7fff,[]),
  (59,0x2025a8efdff,[]),
  (61,0x201005f9fdff,[]),
  (67,0x1110855affff,[136601]),
  (71,0x800485c6bdff,[31573]),
  (73,0x41004ffdff,[]),
  (79,0x844111cfdff,[74549])]
private def g5_29p1 : List Row := [(83,0x425158fedfb,[]),
  (89,0x88002ffdfb,[]),
  (97,0x408001bfdff,[]),
  (101,0x8002207e7dff,[]),
  (103,0x2001816bbdff,[]),
  (107,0x1080000db75ff,[]),
  (109,0x20042a4fdff,[]),
  (113,0x20145afdff,[]),
  (127,0xeffdff,[]),
  (131,0x119247dfb,[]),
  (137,0xe6efdff,[]),
  (139,0xc015f9ff,[])]
private def g5_29p2 : List Row := [(149,0x100203b75ff,[]),
  (151,0x8418067dfb,[]),
  (157,0x209a71fb,[]),
  (163,0x1053fdfb,[38351]),
  (167,0x202af5ff,[]),
  (173,0xc06ddfb,[]),
  (179,0x23f9fb,[]),
  (181,0x80127cdfb,[]),
  (191,0x100000779ff,[]),
  (193,0x100405adfb,[]),
  (197,0x4020887d7f,[]),
  (199,0x4c4b5ff,[])]
private def g5_29p3 : List Row := [(211,0x1204329ff,[]),
  (223,0x2000385fb,[]),
  (227,0x80757a,[56053]),
  (229,0x103617b,[]),
  (233,0x291fb,[]),
  (239,0x1247a,[])]
private def g5_29 : List Row := g5_29p0 ++ g5_29p1 ++ g5_29p2 ++ g5_29p3
private def g5_31p0 : List Row := [(37,0x2020dfdef3ff,[242677]),
  (41,0x14307cf6bff,[]),
  (43,0x2408ebf7dffb,[]),
  (47,0x60070bdebbff,[]),
  (53,0x20001bfd7bfb,[]),
  (59,0x2101a326fbfb,[]),
  (61,0x8389dfbff,[]),
  (67,0x999bfbff,[]),
  (71,0x254441bbff,[140081]),
  (73,0x88707ebff,[]),
  (79,0x8012d077bff,[]),
  (83,0x200078c7bfb,[101051])]
private def g5_31p1 : List Row := [(89,0x1045efbfb,[]),
  (97,0x205011fbff,[]),
  (101,0x8100c3fbfb,[]),
  (103,0xaffbff,[]),
  (107,0x1050045fbff,[96671]),
  (109,0x80e7b3ff,[]),
  (113,0x1ca2ebff,[]),
  (127,0x90297bff,[]),
  (131,0x440222fbfb,[]),
  (137,0x717bfb,[]),
  (139,0x80065fbfb,[]),
  (149,0x80000071bbff,[])]
private def g5_31p2 : List Row := [(151,0x142405f9ff,[]),
  (157,0x800d83bff,[]),
  (163,0x803000c6bfb,[]),
  (167,0x221dbfb,[]),
  (173,0x10000157bfb,[]),
  (179,0x7f3fb,[]),
  (181,0xc57bfb,[]),
  (191,0x1383bff,[]),
  (193,0x82000569ff,[]),
  (197,0x164bff,[]),
  (199,0x15abfb,[]),
  (211,0x10003bfb,[])]
private def g5_31p3 : List Row := [(223,0x200443fb,[]),
  (227,0x1033ff,[]),
  (229,0x170db,[]),
  (233,0x8115b,[])]
private def g5_31 : List Row := g5_31p0 ++ g5_31p1 ++ g5_31p2 ++ g5_31p3
private def g5_37p0 : List Row := [(41,0x84006bc7f7ff,[191249,187049,181031]),
  (43,0x2024a37c7c7fb,[175783]),
  (47,0x100102fbfb7ff,[]),
  (53,0x6006145c7ffb,[]),
  (59,0xc0971ff7ff,[133421]),
  (61,0x518110b8f7fb,[139759,105109]),
  (67,0x36f3f7ff,[]),
  (71,0x2020085d7b7ff,[]),
  (73,0xa0406df7ff,[]),
  (79,0x28893f7fb,[]),
  (83,0x8002cff7ff,[]),
  (89,0x80103a77fb,[111143])]
private def g5_37p1 : List Row := [(97,0x850025f7ff,[]),
  (101,0x8a3b7ff,[]),
  (103,0x1ce77ff,[]),
  (107,0x640051c77ff,[]),
  (109,0x2140024c77fb,[]),
  (113,0x204e1de7ff,[92153]),
  (127,0x80301b57ff,[]),
  (131,0x100094be7ff,[]),
  (137,0x400286bf7ff,[]),
  (139,0x2000019b7fb,[]),
  (149,0x1800000ff3fb,[]),
  (151,0x100029b7ff,[])]
private def g5_37p2 : List Row := [(157,0x8373ff,[]),
  (163,0x20050e7fb,[]),
  (167,0x4001008b57ff,[]),
  (173,0xa8717ff,[]),
  (179,0x1000108a76ff,[]),
  (181,0x122777b,[]),
  (191,0x102073ff,[]),
  (193,0x4897fb,[]),
  (197,0x20000227fb,[]),
  (199,0x1400817fb,[]),
  (211,0x13ff,[])]
private def g5_37 : List Row := g5_37p0 ++ g5_37p1 ++ g5_37p2
private def g5_41p0 : List Row := [(43,0x901a437cfff,[49739]),
  (47,0x12a61aaafff,[]),
  (53,0xd1bc6fff,[]),
  (59,0xc22485defff,[79831]),
  (61,0x600bdebff,[29741]),
  (67,0x28913efff,[]),
  (71,0xb2000058fff,[]),
  (73,0x100001881effb,[]),
  (79,0x40614efff,[]),
  (83,0x4800180fffff,[]),
  (89,0x208226efff,[]),
  (97,0x1011037e7ff,[])]
private def g5_41p1 : List Row := [(101,0x40b6efff,[]),
  (103,0x8016f4fff,[]),
  (107,0x80d1814fff,[]),
  (109,0x8002dae7fb,[]),
  (113,0x1276ffb,[]),
  (127,0x716eeff,[]),
  (131,0x1000017effb,[]),
  (137,0x2211effb,[]),
  (139,0x1000000a4afff,[]),
  (149,0x803cfff,[]),
  (151,0x15affb,[]),
  (157,0xa022dff,[])]
private def g5_41p2 : List Row := [(163,0x11aeff,[]),
  (167,0x10403cffb,[]),
  (173,0x410080169ff,[]),
  (179,0x8086efb,[]),
  (181,0x10afff,[]),
  (191,0xc0001069fb,[]),
  (193,0x3edfb,[]),
  (197,0x6bff,[]),
  (199,0xabfb,[]),
  (211,0x208fb,[])]
private def g5_41 : List Row := g5_41p0 ++ g5_41p1 ++ g5_41p2
private def g5_43p0 : List Row := [(47,0x100200d5fdfff,[]),
  (53,0x10013f5ffb,[]),
  (59,0x100aedfff,[]),
  (61,0x21000039cffff,[150103]),
  (67,0x12c007b5ffb,[6319]),
  (71,0x2133efff,[95681]),
  (73,0x400010fcfff,[45553]),
  (79,0xa00100d9fff,[]),
  (83,0x60004064dffb,[]),
  (89,0x200a16dfff,[24413]),
  (97,0x5a12dffb,[50527]),
  (101,0x10106161dffb,[])]
private def g5_43p1 : List Row := [(103,0x802000814fff,[]),
  (107,0x8a3428ffb,[]),
  (109,0x6188479ffb,[]),
  (113,0x104031dffb,[]),
  (127,0x1008644fff,[]),
  (131,0x6000082dffb,[69353]),
  (137,0x40013dbfb,[42689]),
  (139,0x2000800158ffb,[]),
  (149,0x120d7ff,[]),
  (151,0x200080341dfb,[]),
  (157,0x8100004547ff,[]),
  (163,0x280e8fff,[])]
private def g5_43p2 : List Row := [(167,0x5dffb,[]),
  (173,0x215dfb,[]),
  (179,0x205dff,[]),
  (181,0x1311bff,[]),
  (191,0x81447ff,[]),
  (193,0x800400bfb,[]),
  (197,0x44feb,[]),
  (199,0x1d9fb,[41647])]
private def g5_43 : List Row := g5_43p0 ++ g5_43p1 ++ g5_43p2
private def g5_47p0 : List Row := [(53,0x10000c0bf7fff,[]),
  (59,0x8400d776b7ff,[]),
  (61,0x9f5bfff,[]),
  (67,0x21bbfff,[121571]),
  (71,0x224350bffb,[]),
  (73,0x808e1c2b7fb,[58169]),
  (79,0x29f9ffb,[63977]),
  (83,0xafbefb,[54367]),
  (89,0x88818bffb,[]),
  (97,0x1fbffb,[]),
  (101,0x8142befb,[]),
  (103,0x936bffb,[])]
private def g5_47p1 : List Row := [(107,0x1093fff,[]),
  (109,0x20001d89ffb,[]),
  (113,0x900000b13fff,[]),
  (127,0x905bffb,[]),
  (131,0x1fbefb,[]),
  (137,0x400034bfff,[]),
  (139,0x3163bff,[]),
  (149,0x830a6ff,[]),
  (151,0x1903fff,[39461]),
  (157,0x52bfff,[]),
  (163,0x19b86fb,[]),
  (167,0xa020fff,[])]
private def g5_47p2 : List Row := [(173,0x1339fb,[]),
  (179,0x200d9efb,[]),
  (181,0x2002bb7b,[]),
  (191,0x8ffb,[]),
  (193,0x216fb,[]),
  (197,0x10099fb,[]),
  (199,0x2a7b,[])]
private def g5_47 : List Row := g5_47p0 ++ g5_47p1 ++ g5_47p2
private def g5_53p0 : List Row := [(59,0x503587fff,[]),
  (61,0x22557bff,[]),
  (67,0xa00087b77ff,[]),
  (71,0x100083777fb,[]),
  (73,0x4000e5055fff,[]),
  (79,0x10006165ffb,[]),
  (83,0x14005927fff,[]),
  (89,0x303123fff,[]),
  (97,0x2800263fff,[]),
  (101,0x28997ffb,[]),
  (103,0x212347fbf,[]),
  (107,0x8000015ffb,[])]
private def g5_53p1 : List Row := [(109,0x11086877ff,[32261]),
  (113,0x47fff,[]),
  (127,0x20386fff,[]),
  (131,0x800637fff,[]),
  (137,0x28c7ffb,[51817]),
  (139,0xe23dfb,[]),
  (149,0x1001237fb,[]),
  (151,0x2026fff,[]),
  (157,0x186dff,[]),
  (163,0x10001407fb,[]),
  (167,0x37ff,[]),
  (173,0x79fb,[])]
private def g5_53p2 : List Row := [(179,0x800027ff,[]),
  (181,0xa4bfb,[]),
  (191,0x400d7b,[]),
  (193,0x80217b,[])]
private def g5_53 : List Row := g5_53p0 ++ g5_53p1 ++ g5_53p2
private def g5_59p0 : List Row := [(61,0x1041080cffff,[]),
  (67,0x2c4a9ffff,[]),
  (71,0x80000520ffff,[]),
  (73,0x906c8bffb,[]),
  (79,0x100000ab7ff,[]),
  (83,0x100401e6ffb,[]),
  (89,0x200004fffb,[]),
  (97,0x200000026fffb,[]),
  (101,0x410006bdfb,[]),
  (103,0x80effff,[60623]),
  (107,0x4002a25dff,[]),
  (109,0x118f7fb,[])]
private def g5_59p1 : List Row := [(113,0x8000093cddfb,[]),
  (127,0x40060effb,[]),
  (131,0x80072ed7b,[]),
  (137,0x4000212cffb,[]),
  (139,0xa2fff,[]),
  (149,0x110007dfb,[]),
  (151,0xcbdfb,[]),
  (157,0x2050f5fb,[]),
  (163,0x1075ff,[]),
  (167,0x4000020035fb,[]),
  (173,0x10cd7b,[]),
  (179,0x811fb,[])]
private def g5_59p2 : List Row := [(181,0x41fb,[])]
private def g5_59 : List Row := g5_59p0 ++ g5_59p1 ++ g5_59p2
private def g5_61p0 : List Row := [(67,0x1021d08ebff,[36943]),
  (71,0xeafbff,[]),
  (73,0x80106c77ff,[]),
  (79,0x4004019bfff,[]),
  (83,0x4002060effb,[]),
  (89,0x1081ffff,[]),
  (97,0x49bbfb,[]),
  (101,0x20897bff,[]),
  (103,0x21001dfff,[]),
  (107,0x1208c6ffb,[]),
  (109,0x8001011bfff,[]),
  (113,0x140c842ffb,[])]
private def g5_61p1 : List Row := [(127,0x9853bfb,[]),
  (131,0xa99ffb,[]),
  (137,0x11ffff,[]),
  (139,0x4898ffb,[]),
  (149,0x1040465fb,[]),
  (151,0x200bdfb,[]),
  (157,0x4079ff,[]),
  (163,0x42047fb,[]),
  (167,0xaffb,[]),
  (173,0x1a9fb,[]),
  (179,0x25ff,[]),
  (181,0x1bfb,[])]
private def g5_61 : List Row := g5_61p0 ++ g5_61p1
private def g5_67p0 : List Row := [(71,0x2947ffff,[]),
  (73,0x21000a1bfff,[]),
  (79,0x200415fff,[]),
  (83,0x1abebfb,[]),
  (89,0x80c193ffb,[]),
  (97,0x7aefff,[42697]),
  (101,0x1037fff,[]),
  (103,0x22327fff,[]),
  (107,0x400835fbb,[]),
  (109,0x848dffb,[31387]),
  (113,0x28bffb,[]),
  (127,0x204897ff,[])]
private def g5_67p1 : List Row := [(131,0x442bfff,[]),
  (137,0xa12dbfb,[]),
  (139,0x4000297fb,[]),
  (149,0x933fb,[39917]),
  (151,0x16fbf,[]),
  (157,0x20073fb,[]),
  (163,0x2efbb,[]),
  (167,0xf33b,[]),
  (173,0x95cbb,[]),
  (179,0x7bb,[]),
  (181,0x1ba,[])]
private def g5_67 : List Row := g5_67p0 ++ g5_67p1
private def g5_71p0 : List Row := [(73,0x214097fb,[]),
  (79,0x1001bffb,[]),
  (83,0x5effb,[]),
  (89,0x4000945ffb,[]),
  (97,0x4000a002fffb,[]),
  (101,0x4040ffff,[]),
  (103,0x45042bffb,[]),
  (107,0x1027dfb,[]),
  (109,0x212dffb,[]),
  (113,0x20001b7ff,[]),
  (127,0x246ffb,[]),
  (131,0x8412ffb,[])]
private def g5_71p1 : List Row := [(137,0x417fff,[]),
  (139,0x41dff,[]),
  (149,0x1037fb,[]),
  (151,0x4011ffb,[]),
  (157,0x977f,[]),
  (163,0x400ffb,[]),
  (167,0x9fbb,[]),
  (173,0x6fb,[])]
private def g5_71 : List Row := g5_71p0 ++ g5_71p1
private def g5_73p0 : List Row := [(79,0x800041d7fb,[]),
  (83,0x208100eeffb,[]),
  (89,0x80000218fff,[]),
  (97,0x200820b7ff,[]),
  (101,0x1a1d5fb,[]),
  (103,0x2440000a3b7fb,[]),
  (107,0x42c5ffb,[]),
  (109,0x4000094277db,[]),
  (113,0x1e3ff,[]),
  (127,0x2080e7ff,[]),
  (131,0x40212305fb,[]),
  (137,0x200420b7bf,[])]
private def g5_73p1 : List Row := [(139,0x8c147fb,[]),
  (149,0x20000001d5fb,[]),
  (151,0x6bfdb,[]),
  (157,0x1002fdf,[]),
  (163,0x100000037fb,[]),
  (167,0x15fb,[]),
  (173,0xff,[])]
private def g5_73 : List Row := g5_73p0 ++ g5_73p1
private def g5_79p0 : List Row := [(83,0x40835fff,[]),
  (89,0x21004affb,[]),
  (97,0x93b6fb,[]),
  (101,0x1400efff,[]),
  (103,0x888bffb,[28351]),
  (107,0x4727fb,[]),
  (109,0x6bffb,[]),
  (113,0x2032ffb,[]),
  (127,0x1001000055ff,[]),
  (131,0x40407bff,[]),
  (137,0x29efb,[]),
  (139,0x400c35fb,[])]
private def g5_79p1 : List Row := [(149,0x20000a6fb,[]),
  (151,0x435ff,[]),
  (157,0x8525db,[]),
  (163,0x4000100104fa,[]),
  (167,0x13fa,[])]
private def g5_79 : List Row := g5_79p0 ++ g5_79p1
private def g5_83p0 : List Row := [(89,0x80228f7fb,[]),
  (97,0x400a32eff,[]),
  (101,0x4020002a5ffb,[]),
  (103,0x208fffb,[]),
  (107,0x10420da7fb,[]),
  (109,0x2a000357fb,[12959]),
  (113,0xaba7fb,[]),
  (127,0x20d7fb,[]),
  (131,0x2002006fff,[]),
  (137,0x2000810efb,[]),
  (139,0x2000009efb,[]),
  (149,0x401a2ff,[])]
private def g5_83p1 : List Row := [(151,0x4c57f,[]),
  (157,0x1663db,[]),
  (163,0x64fb,[]),
  (167,0x9fa,[])]
private def g5_83 : List Row := g5_83p0 ++ g5_83p1
private def g5_89p0 : List Row := [(97,0xdbdfb,[]),
  (101,0xbf7ff,[]),
  (103,0x203ffb,[23201]),
  (107,0x627fb,[]),
  (109,0xed7ff,[]),
  (113,0x80011b7fb,[]),
  (127,0x200000dffb,[]),
  (131,0x104bdeb,[]),
  (137,0x37fb,[]),
  (139,0x18cff,[]),
  (149,0x35fb,[]),
  (151,0x419ff,[])]
private def g5_89p1 : List Row := [(157,0x213fa,[]),
  (163,0x2ef,[])]
private def g5_89 : List Row := g5_89p0 ++ g5_89p1
private def g5_97 : List Row := [(101,0x20097afb,[]),
  (103,0x85dfff,[]),
  (107,0x800225ffb,[]),
  (109,0x400000077ffb,[]),
  (113,0x40cff7b,[]),
  (127,0x5072ff,[]),
  (131,0x8219ffb,[]),
  (137,0x20002bcbf,[]),
  (139,0x8e4fb,[]),
  (149,0x50007fb,[]),
  (151,0x505fb,[]),
  (157,0xa000117a,[])]
private def g5_101 : List Row := [(103,0x2d8efb,[]),
  (107,0x1000090bff,[]),
  (109,0x89f9fb,[]),
  (113,0x200000020fcfb,[]),
  (127,0x400210016ff,[]),
  (131,0x825dbb,[]),
  (137,0x10167bf,[]),
  (139,0x808efb,[]),
  (149,0x20085fb,[]),
  (151,0x920ff,[]),
  (157,0x87a,[])]
private def g5_103 : List Row := [(107,0x2000010257fb,[]),
  (109,0x801ffdb,[]),
  (113,0x1fffb,[]),
  (127,0x200012ffb,[]),
  (131,0x234fbb,[]),
  (137,0x109bfb,[]),
  (139,0x84ffb,[]),
  (149,0x10006fb,[]),
  (151,0x47fb,[]),
  (157,0x9b,[])]
private def g5_107 : List Row := [(109,0x100200205bbb,[]),
  (113,0x20217ff,[]),
  (127,0x84bfb,[]),
  (131,0x11bff,[]),
  (137,0x224007bb,[]),
  (139,0x8017fb,[]),
  (149,0x4efb,[]),
  (151,0x157b,[])]
private def g5_109 : List Row := [(113,0x29bfb,[]),
  (127,0xc9bfb,[]),
  (131,0x2b7fb,[]),
  (137,0x527bb,[]),
  (139,0x219ff,[]),
  (149,0x417bb,[]),
  (151,0x8037b,[])]
private def g5_113 : List Row := [(127,0x428ffb,[]),
  (131,0xc7fb,[]),
  (137,0x4406fb,[]),
  (139,0x877f,[]),
  (149,0x177a,[]),
  (151,0x8fb,[])]
private def g5_127 : List Row := [(131,0x1000a05fb,[]),
  (137,0x48ff,[]),
  (139,0x2031fb,[])]
private def g5_131 : List Row := [(137,0x202167b,[]),
  (139,0x201cfb,[])]
private def g5_137 : List Row := [(139,0x302fb,[])]
private def g7_11p0 : List Row := [(13,0x151fbffffffff,[1944559,1536109,1399579,849439,209899,191179,87781,69331]),
  (17,0x2071dffffffff,[618251,595139,454169]),
  (19,0x2b8df7ffbffff,[1268143,944653,893017,580663,558787,503257,477133,34873]),
  (23,0x2b217bfffeff,[595349,219899,204671]),
  (29,0x2212626fffdff,[803897,154937,33023]),
  (31,0x1433285fffbff,[481483,366283]),
  (37,0x19488bbcff7ef,[620419,436321,217999,13681]),
  (41,0x9001579fefe7,[87977]),
  (43,0x811236ffdfef,[]),
  (47,0x4221fffbfef,[353399]),
  (53,0x80241eef7fef,[262679]),
  (59,0x8011e7befff7,[])]
private def g7_11p1 : List Row := [(61,0x22a538fffe7,[422497,61777,38977,17203]),
  (67,0x14c906bffff,[]),
  (71,0x494c8e3ffef,[]),
  (73,0x2331a63ffff,[]),
  (79,0x110121ffffef,[]),
  (83,0x1084183fffef,[]),
  (89,0x82808f7ffef,[85853]),
  (97,0x200723fffe7,[]),
  (101,0x2049859ffe7,[]),
  (103,0x14287fffe7,[]),
  (107,0x401053ffffef,[]),
  (109,0x304b1fbfef,[])]
private def g7_11p2 : List Row := [(113,0x18dfffef,[199079]),
  (127,0x80027effef,[]),
  (131,0x900c2337ffe7,[]),
  (137,0x218c31fffef,[90131]),
  (139,0x36dffff,[]),
  (149,0x480202cfefe7,[]),
  (151,0x2000048975fef,[]),
  (157,0x381bffe7,[]),
  (163,0x100080c957ff7,[]),
  (167,0x10010029bffe7,[]),
  (173,0x100521b7fef,[]),
  (179,0x920024ffe7,[])]
private def g7_11p3 : List Row := [(181,0x4142207ffef,[]),
  (191,0x104208477fe7,[96737]),
  (193,0x1008d35fe7,[]),
  (197,0x357fef,[]),
  (199,0x4000219ffe7,[]),
  (211,0x1010808b7fef,[]),
  (223,0x10406ffef,[]),
  (227,0x1000003bffe7,[]),
  (229,0x40808aaffef,[]),
  (233,0x247fdf7,[]),
  (239,0xaa27fe7,[]),
  (241,0x24267ff7,[])]
private def g7_11p4 : List Row := [(251,0x409eff7,[]),
  (257,0x2159d7ef,[]),
  (263,0x16efe7,[]),
  (269,0x89efe7,[]),
  (271,0x8000237f7,[]),
  (277,0x8002017fe7,[]),
  (281,0x15b3e7,[]),
  (283,0x27fe6,[]),
  (293,0x81e67,[])]
private def g7_11 : List Row := g7_11p0 ++ g7_11p1 ++ g7_11p2 ++ g7_11p3 ++ g7_11p4
private def g7_13p0 : List Row := [(17,0x6ceff7ffff9f,[1261483,1014787,910237,782857,340033,291157]),
  (19,0x1159d6fffffdf,[922769,769949,686459,336659]),
  (23,0x1409ef77fffdf,[608593]),
  (29,0x7d0aefefddf,[461341,413689,245881]),
  (31,0x932b3bfffbf7,[674351,312659]),
  (37,0x110064ffffff,[320393,264923]),
  (41,0x10242cdfeff7,[510709,264379]),
  (43,0x2b7f6ddfdf,[103823]),
  (47,0x11820e9efbff7,[]),
  (53,0x8bf797fd7,[368323,55963]),
  (59,0x1000343effdf,[298861]),
  (61,0x10141d475ffff,[])]
private def g7_13p1 : List Row := [(67,0x2004a39bffd7,[]),
  (71,0x20804463fff7,[]),
  (73,0x794cdffdf,[93707]),
  (79,0x18001695bfff7,[]),
  (83,0x699bdefd7,[102103]),
  (89,0x903dffdf,[212791,103069]),
  (97,0x405833ffd7,[]),
  (101,0x80496cfff7,[]),
  (103,0x975ffd7,[]),
  (107,0x80017bffd7,[]),
  (109,0x1830bffd7,[]),
  (113,0x21014fffd7,[122767])]
private def g7_13p2 : List Row := [(127,0x4891bffdf,[]),
  (131,0x804d5fff7,[]),
  (137,0x8020ca7ffd7,[]),
  (139,0x20182dffd7,[]),
  (149,0x28b9f7df,[]),
  (151,0x8020163bedf,[]),
  (157,0x44389efd7,[]),
  (163,0x4a11ffd7,[]),
  (167,0x20001012ffdd7,[]),
  (173,0x200045033ffdf,[]),
  (179,0x401643ff7,[]),
  (181,0x8002301ffd7,[95279])]
private def g7_13p3 : List Row := [(191,0x18e9bfdf,[]),
  (193,0x200e7ff7,[]),
  (197,0x42022497fd7,[]),
  (199,0x400852ffd7,[]),
  (211,0x10945fdf,[]),
  (223,0x87fedf,[]),
  (227,0x1217fff,[]),
  (229,0x4267fd7,[]),
  (233,0x467bad7,[]),
  (239,0x11bfd7,[]),
  (241,0x5e02fd7,[]),
  (251,0x115fd7,[])]
private def g7_13p4 : List Row := [(257,0x25f3d7,[]),
  (263,0x28efd7,[]),
  (269,0x20127df,[]),
  (271,0x4087df,[]),
  (277,0x181d7,[])]
private def g7_13 : List Row := g7_13p0 ++ g7_13p1 ++ g7_13p2 ++ g7_13p3 ++ g7_13p4
private def g7_17p0 : List Row := [(19,0x10bcd5ffffff7,[649939,494959,190459]),
  (23,0x26c5277fffebf,[699233]),
  (29,0xb7ffffdbf,[361541,14939]),
  (31,0x250d1d4ffbbf,[211129]),
  (37,0x80237efffb7,[180157]),
  (41,0x2288d6dfefb7,[137219,91391]),
  (43,0x1061182dfffb7,[]),
  (47,0x41dbfffff,[353627,216347,158747,95807]),
  (53,0x208f56777fb7,[218327]),
  (59,0x9022feffbf,[15809]),
  (61,0x460a3fcfbb7,[]),
  (67,0x100ced67fbf,[126727])]
private def g7_17p1 : List Row := [(71,0x1ac7ffb7,[]),
  (73,0x4000057effbf,[]),
  (79,0x4a21ecffb7,[]),
  (83,0xb29dbfb7,[]),
  (89,0x8010516e6fb7,[]),
  (97,0x3022f7ff7,[]),
  (101,0x240003affb7,[]),
  (103,0x4200166ffff,[]),
  (107,0x500078dfbf,[]),
  (109,0x2028effbf,[]),
  (113,0x8789dffb7,[]),
  (127,0x80275efbf,[79003])]
private def g7_17p2 : List Row := [(131,0x1020008dcffbf,[126041]),
  (137,0x2011267fb7,[]),
  (139,0x4000221ffff,[]),
  (149,0x8397fbf,[]),
  (151,0x404281affb7,[]),
  (157,0x200058ffbf,[]),
  (163,0x8003ffff,[]),
  (167,0x917f7bf,[]),
  (173,0x8a337fbf,[]),
  (179,0x801a3fbf,[]),
  (181,0xa6ffb7,[]),
  (191,0x34ffb7,[])]
private def g7_17p3 : List Row := [(193,0x6fbbf,[]),
  (197,0x2608dfbf,[]),
  (199,0x537ff7,[]),
  (211,0x507fb7,[]),
  (223,0x10000049fb7,[]),
  (227,0x200377b7,[]),
  (229,0x8000187e37,[]),
  (233,0x66b7b7,[]),
  (239,0x8617b7,[]),
  (241,0x8fb7,[]),
  (251,0x1000001bb7,[])]
private def g7_17 : List Row := g7_17p0 ++ g7_17p1 ++ g7_17p2 ++ g7_17p3
private def g7_19p0 : List Row := [(23,0x5c0638fffeff,[528739,285841]),
  (29,0x72c55ddaff7f,[216373]),
  (31,0x10707fdff7f,[]),
  (37,0x10014afdbf7f7,[399911]),
  (41,0x31cd91ffef77,[]),
  (43,0xfa73bdf7f,[337769]),
  (47,0x49b56dbf77,[274831]),
  (53,0xb471fff7f,[]),
  (59,0x34820fcff77,[244723]),
  (61,0x82a03f5ff77,[204857]),
  (67,0x84b563ff7f,[199691,61379]),
  (71,0x65887ff7f,[])]
private def g7_19p1 : List Row := [(73,0x8daff77f,[95129]),
  (79,0xc94bfff7,[]),
  (83,0x4000011fdf77,[]),
  (89,0x20023fff77,[]),
  (97,0x10e44d7f7f,[]),
  (101,0x8dceff77,[]),
  (103,0x88183cffff,[]),
  (107,0x5b5f77f,[]),
  (109,0x2000000fff7f,[]),
  (113,0x80001833ff7f,[]),
  (127,0x10a10aff77,[]),
  (131,0x312eff7f,[])]
private def g7_19p2 : List Row := [(137,0x6497ff77,[]),
  (139,0x8024aff7f,[]),
  (149,0x112073bf77,[]),
  (151,0x498f3f77,[]),
  (157,0x917ff7f,[]),
  (163,0x1247ef77,[]),
  (167,0x824097f7f,[]),
  (173,0x1365ff7,[]),
  (179,0x40010297f77,[56767]),
  (181,0x280e07f77,[]),
  (191,0x202029f7f,[]),
  (193,0x100000dfb7f,[])]
private def g7_19p3 : List Row := [(197,0x800403f77,[]),
  (199,0x60041f577,[]),
  (211,0xa7f77,[]),
  (223,0xc0c777,[]),
  (227,0x882f7f,[]),
  (229,0x800d777,[]),
  (233,0x210448777,[]),
  (239,0x203f77,[]),
  (241,0xe377,[])]
private def g7_19 : List Row := g7_19p0 ++ g7_19p1 ++ g7_19p2 ++ g7_19p3
private def g7_23p0 : List Row := [(29,0x20262b07ffef7,[]),
  (31,0x864266ffaf7,[]),
  (37,0xa02abff36f7,[129847]),
  (41,0x904b71feef7,[212759]),
  (43,0x4019a9575ef7,[231853]),
  (47,0x8022234fbeff,[253907,230663]),
  (53,0x9127df7eff,[]),
  (59,0x28fcfeff,[123941,117209]),
  (61,0x20600003dfef7,[]),
  (67,0x214802b9fef7,[]),
  (71,0x520827fef7,[]),
  (73,0x840002aff6f7,[126733])]
private def g7_23p1 : List Row := [(79,0x201201a6fff,[136531]),
  (83,0x5adfeff,[111557]),
  (89,0x205433e7ef7,[]),
  (97,0x4200298beff,[]),
  (101,0x1cfeff,[64709]),
  (103,0x111deef7,[52903]),
  (107,0x1b27eff,[]),
  (109,0xb8feff,[]),
  (113,0x1000010abfef7,[]),
  (127,0x6fef7,[]),
  (131,0x410007b3ef7,[]),
  (137,0x80010983ef7,[])]
private def g7_23p2 : List Row := [(139,0x429fef7,[]),
  (149,0x20010376f7,[]),
  (151,0x42fbef7,[]),
  (157,0x201157ff7,[]),
  (163,0x4011a26ff,[]),
  (167,0x4337ef7,[]),
  (173,0x8625ef7,[]),
  (179,0x1071eff,[]),
  (181,0x11141aef7,[]),
  (191,0x20035ff7,[]),
  (193,0x10211ef7,[]),
  (197,0x2063ef7,[])]
private def g7_23p3 : List Row := [(199,0x4466ff,[]),
  (211,0x100000020ef7,[]),
  (223,0x2012af7,[]),
  (227,0x78f7,[]),
  (229,0x4027f,[])]
private def g7_23 : List Row := g7_23p0 ++ g7_23p1 ++ g7_23p2 ++ g7_23p3
private def g7_29p0 : List Row := [(31,0xe25bf79ff,[136837]),
  (37,0x1202441dff5f7,[]),
  (41,0xc029bf6df7,[]),
  (43,0x10109c1fdfff,[]),
  (47,0x40030d9fbdf7,[]),
  (53,0x10068067a7df7,[]),
  (59,0x190169fdf7,[15677]),
  (61,0x80143851ddff,[]),
  (67,0x28947bfdf7,[]),
  (71,0x41464fff7,[]),
  (73,0x211424fdf7,[]),
  (79,0x4bfdf7,[])]
private def g7_29p1 : List Row := [(83,0x10301ffdff,[28961,26339]),
  (89,0x1031fdff,[]),
  (97,0x404093cbdf7,[]),
  (101,0x200074ddff,[]),
  (103,0xddedff,[]),
  (107,0x145dfdff,[]),
  (109,0x2800326fdff,[]),
  (113,0x808067edf7,[]),
  (127,0x542ddff,[]),
  (131,0x4026fdf7,[]),
  (137,0x2436f9f7,[]),
  (139,0x47f9f7,[])]
private def g7_29p2 : List Row := [(149,0x80000067df7,[]),
  (151,0x10000979ff,[]),
  (157,0x80400113dff,[]),
  (163,0xc02ddf7,[]),
  (167,0x88000fdf7,[]),
  (173,0x100103cdf7,[]),
  (179,0x890f9f7,[]),
  (181,0x400395ff,[]),
  (191,0x20001df7,[]),
  (193,0x199f7,[]),
  (197,0x100006dff,[]),
  (199,0xbdf7,[])]
private def g7_29p3 : List Row := [(211,0x8005577,[])]
private def g7_29 : List Row := g7_29p0 ++ g7_29p1 ++ g7_29p2 ++ g7_29p3
private def g7_31p0 : List Row := [(37,0x1138bff3ff,[43409]),
  (41,0x20401b31cbff,[]),
  (43,0xca9993dbff,[105641]),
  (47,0x402208fbbff,[20431]),
  (53,0x1c01286b7bf7,[]),
  (59,0x20812a6fbf7,[]),
  (61,0x400235fbf7,[69317]),
  (67,0x1290323bbf7,[]),
  (71,0x2567bbff,[]),
  (73,0x242465bbf7,[]),
  (79,0x100000545fbff,[]),
  (83,0x48177bf7,[])]
private def g7_31p1 : List Row := [(89,0xa802bebff,[]),
  (97,0x11083bff7,[]),
  (101,0x80088aa39f7,[19153]),
  (103,0x4023043fbf7,[]),
  (107,0x480e51bff,[]),
  (109,0x4a5dbff,[]),
  (113,0x805fbff,[]),
  (127,0x20019dbf7,[]),
  (131,0x20005f9f7,[]),
  (137,0x303fbf7,[]),
  (139,0x2000000edbf7,[]),
  (149,0x260f3f7,[])]
private def g7_31p2 : List Row := [(151,0x34fbf7,[]),
  (157,0x8006bf7,[]),
  (163,0x14045f377,[]),
  (167,0x2859ff,[]),
  (173,0x10041bf7,[]),
  (179,0x4473f7,[]),
  (181,0x1000159ff,[]),
  (191,0x449bf7,[]),
  (193,0x1000048bf7,[]),
  (197,0x5b77,[]),
  (199,0x221f7,[])]
private def g7_31 : List Row := g7_31p0 ++ g7_31p1 ++ g7_31p2
private def g7_37p0 : List Row := [(41,0xd00004cff7ff,[185401]),
  (43,0x8000977d7ff,[142403]),
  (47,0x422d93b7ff,[]),
  (53,0x503cb57ff,[59497]),
  (59,0x10060060f7ff,[82549]),
  (61,0x1001026977ff,[]),
  (67,0x60a9bf7f7,[23087]),
  (71,0x80002c397f7,[]),
  (73,0x40008c88f5f7,[87977]),
  (79,0x140cf7ff,[21089]),
  (83,0x42543e7f7,[]),
  (89,0x80b61f7ff,[])]
private def g7_37p1 : List Row := [(97,0x1001043a7f7,[]),
  (101,0x83777ff,[17239]),
  (103,0x14080eb97ff,[]),
  (107,0x3062d7f7,[]),
  (109,0x8ddff7,[]),
  (113,0x28105b7f7,[]),
  (127,0x1010000031ff7,[]),
  (131,0x2af7f7,[]),
  (137,0x200001e37f7,[]),
  (139,0x2106a7ff,[]),
  (149,0x3675f7,[]),
  (151,0x10003d7ff,[])]
private def g7_37p2 : List Row := [(157,0x60dc3ff,[]),
  (163,0x200104001c7f7,[]),
  (167,0x2000e5f7,[]),
  (173,0x1040094ff,[]),
  (179,0x30a1012f7,[]),
  (181,0x41097d7,[]),
  (191,0x106ff,[]),
  (193,0x6f7,[]),
  (197,0x237,[])]
private def g7_37 : List Row := g7_37p0 ++ g7_37p1 ++ g7_37p2
private def g7_41p0 : List Row := [(43,0x208895acff7,[]),
  (47,0xc0947aff7,[103331]),
  (53,0x805243f2ff7,[]),
  (59,0x40001a4e6ff7,[]),
  (61,0x802c070eff7,[]),
  (67,0xa01acff7,[]),
  (71,0x400004efff,[]),
  (73,0x400a1efff,[]),
  (79,0x204095cfff,[]),
  (83,0xfeff7,[]),
  (89,0x27e7ff,[]),
  (97,0x1000018a0cff7,[])]
private def g7_41p1 : List Row := [(101,0x84112eff7,[]),
  (103,0x400807ebf7,[]),
  (107,0x4000011567f7,[]),
  (109,0xa211eff7,[]),
  (113,0x100036ff7,[]),
  (127,0x400013eff7,[]),
  (131,0x3214ff7,[35993]),
  (137,0x441032ef7,[]),
  (139,0x1003a7f7,[]),
  (149,0x5607ff,[]),
  (151,0x84200ff7,[]),
  (157,0x40aff7,[])]
private def g7_41p2 : List Row := [(163,0x404fff,[]),
  (167,0x2c7df,[]),
  (173,0x120cf7,[]),
  (179,0xcff7,[]),
  (181,0x2063f7,[]),
  (191,0x21,[])]
private def g7_41 : List Row := g7_41p0 ++ g7_41p1 ++ g7_41p2
private def g7_43p0 : List Row := [(47,0x1000078b9ff7,[]),
  (53,0x80004dd75ff7,[]),
  (59,0x6256ddff,[]),
  (61,0x41e9dfff,[]),
  (67,0x20a1adfff,[]),
  (71,0x816dfff,[]),
  (73,0x44ddff7,[]),
  (79,0x1020000ddfff,[]),
  (83,0x8815cdff,[]),
  (89,0x46dfff,[]),
  (97,0x438cfff,[]),
  (101,0x20000198cfff,[])]
private def g7_43p1 : List Row := [(103,0x100bcff7,[]),
  (107,0xcdff7,[]),
  (109,0x1305dff,[]),
  (113,0xaadff7,[]),
  (127,0x4281ff7,[49523]),
  (131,0x2431dff7,[]),
  (137,0x1c19bf7,[]),
  (139,0x481ff7,[]),
  (149,0x4000001dff7,[]),
  (151,0x414fff,[]),
  (157,0x11ff7,[]),
  (163,0x20e049f7,[])]
private def g7_43p2 : List Row := [(167,0x40c9f7,[]),
  (173,0x54df7,[]),
  (179,0x83ff,[]),
  (181,0x818ad7,[])]
private def g7_43 : List Row := g7_43p0 ++ g7_43p1 ++ g7_43p2
private def g7_47p0 : List Row := [(53,0x800031172ff7,[42773]),
  (59,0x9c2ebff7,[]),
  (61,0x402498bff7,[]),
  (67,0x106bbff7,[]),
  (71,0x800c05bff7,[]),
  (73,0x48000143bdff,[]),
  (79,0xf513ff7,[]),
  (83,0x100014bbf7,[]),
  (89,0x2011dbdf7,[]),
  (97,0x653ff7,[]),
  (101,0x200452ff7,[]),
  (103,0x10798ef7,[])]
private def g7_47p1 : List Row := [(107,0x420039fff,[]),
  (109,0x400024eff7,[]),
  (113,0xd52ef7,[]),
  (127,0xa9bff7,[]),
  (131,0x20643ff7,[]),
  (137,0x800032ef7,[]),
  (139,0x1003b6f7,[]),
  (149,0x10042adf7,[]),
  (151,0x200000211ff7,[]),
  (157,0x430bf7,[]),
  (163,0xaff7,[]),
  (167,0x87ff,[])]
private def g7_47p2 : List Row := [(173,0x1013f7,[]),
  (179,0x4010f7,[]),
  (181,0x10a57,[])]
private def g7_47 : List Row := g7_47p0 ++ g7_47p1 ++ g7_47p2
private def g7_53p0 : List Row := [(59,0x82ec7fff,[]),
  (61,0x80e2034bff7,[4219]),
  (67,0x801021237ff,[]),
  (71,0x200857ff7,[]),
  (73,0x210447bff,[]),
  (79,0x8082497ff7,[]),
  (83,0x40036ff7,[]),
  (89,0x120037ff7,[]),
  (97,0x287ff7,[]),
  (101,0x202b3df7,[]),
  (103,0x602b2fd7,[]),
  (107,0x30dff7,[])]
private def g7_53p1 : List Row := [(109,0x177ff,[]),
  (113,0x10017ff7,[]),
  (127,0x20eff7,[]),
  (131,0x20003016fd7,[]),
  (137,0x2014bff,[]),
  (139,0x817ef7,[]),
  (149,0x40133ff,[]),
  (151,0x357f7,[]),
  (157,0x5bdf,[]),
  (163,0x100002043f7,[]),
  (167,0x343d7,[]),
  (173,0x2014f7,[])]
private def g7_53 : List Row := g7_53p0 ++ g7_53p1
private def g7_59p0 : List Row := [(61,0x208022d0bbf7,[73603]),
  (67,0x4480412fff7,[]),
  (71,0xb863ff7,[]),
  (73,0x9b20e5f7,[]),
  (79,0x500c86dff,[]),
  (83,0x200080fff7,[]),
  (89,0x9807cdff,[]),
  (97,0xc85ff7,[]),
  (101,0x101ab7ff,[]),
  (103,0xc4dbf7,[]),
  (107,0x23dff,[]),
  (109,0x8fff7,[])]
private def g7_59p1 : List Row := [(113,0x11805bff,[24281]),
  (127,0x20001d5f7,[]),
  (131,0x402845cf7,[]),
  (137,0xc9dbf,[]),
  (139,0x1043ef7,[]),
  (149,0x8000023df7,[]),
  (151,0x227ff,[]),
  (157,0x42ddf,[]),
  (163,0x200000286b7,[]),
  (167,0x1f7,[])]
private def g7_59 : List Row := g7_59p0 ++ g7_59p1
private def g7_61p0 : List Row := [(67,0x125389bff,[]),
  (71,0x1200258bf7,[]),
  (73,0x100200e1b3ff,[]),
  (79,0x8285dbf7,[]),
  (83,0x380051bf7,[]),
  (89,0x40001525bf7,[]),
  (97,0x257bf7,[]),
  (101,0x2060ebf7,[]),
  (103,0x147ff7,[]),
  (107,0x106fff,[]),
  (109,0x4c3ff7,[]),
  (113,0x457bf7,[])]
private def g7_61p1 : List Row := [(127,0x158ff7,[]),
  (131,0x80000cbff7,[]),
  (137,0x450bbf,[]),
  (139,0x41480ef7,[]),
  (149,0x8a3fe,[]),
  (151,0x1017f7,[]),
  (157,0x63f7,[]),
  (163,0xbf6,[]),
  (167,0x8036,[])]
private def g7_61 : List Row := g7_61p0 ++ g7_61p1
private def g7_67p0 : List Row := [(71,0x20937ff7,[]),
  (73,0x8045010137f7,[10067]),
  (79,0x840442dbff,[]),
  (83,0x1a2fff,[]),
  (89,0x137ff7,[]),
  (97,0x51fff7,[]),
  (101,0x5008bdb7,[]),
  (103,0x207ff7,[]),
  (107,0x3bfb7,[]),
  (109,0xc0fff7,[]),
  (113,0x28014936f7,[]),
  (127,0x200804116f7,[])]
private def g7_67p1 : List Row := [(131,0x800417ff7,[]),
  (137,0x80dff7,[]),
  (139,0x82ff7,[]),
  (149,0x1007f7,[]),
  (151,0x1046f7,[]),
  (157,0x223d7,[])]
private def g7_67 : List Row := g7_67p0 ++ g7_67p1
private def g7_71p0 : List Row := [(73,0x10337f7,[]),
  (79,0x43dff7,[]),
  (83,0x156df7,[]),
  (89,0x102165df7,[]),
  (97,0x1eff7,[]),
  (101,0x2fff7,[]),
  (103,0x115fff,[]),
  (107,0x2044bf7,[]),
  (109,0x159ff7,[]),
  (113,0x9fff,[]),
  (127,0x42113f7,[]),
  (131,0x4391ff,[])]
private def g7_71p1 : List Row := [(137,0x800028fd7,[]),
  (139,0x11bf7,[]),
  (149,0x1027f7,[]),
  (151,0xf3f,[]),
  (157,0x408d7,[])]
private def g7_71 : List Row := g7_71p0 ++ g7_71p1
private def g7_73p0 : List Row := [(79,0x80800fff7,[]),
  (83,0xee7f7,[]),
  (89,0x80000001fdf7,[]),
  (97,0x805ff7,[]),
  (101,0x200008dff7,[]),
  (103,0x400007adb7,[]),
  (107,0x2e8b7f7,[]),
  (109,0x5013ff7,[]),
  (113,0x5b3f7,[]),
  (127,0x8875ff,[]),
  (131,0x400e5f7,[]),
  (137,0x1d3bf,[])]
private def g7_73p1 : List Row := [(139,0x2000003777,[]),
  (149,0x451f7,[]),
  (151,0x245f7,[]),
  (157,0x20f6,[])]
private def g7_73 : List Row := g7_73p0 ++ g7_73p1
private def g7_79p0 : List Row := [(83,0x3edff,[]),
  (89,0x100804147ff,[]),
  (97,0x95ff7,[]),
  (101,0x80d0fff,[]),
  (103,0x105ff7,[]),
  (107,0x39ff7,[]),
  (109,0x1000727ff,[]),
  (113,0x20000004afff,[]),
  (127,0x1000097f7,[]),
  (131,0x1006421bd7,[]),
  (137,0x38ef7,[]),
  (139,0x10113f7,[])]
private def g7_79p1 : List Row := [(149,0x90177,[]),
  (151,0x10477,[])]
private def g7_79 : List Row := g7_79p0 ++ g7_79p1
private def g7_83 : List Row := [(89,0x54df7,[]),
  (97,0x80e7ff,[]),
  (101,0x9a37f7,[]),
  (103,0x80efff,[]),
  (107,0x320ff7,[]),
  (109,0x140020ff7,[]),
  (113,0x1020000002fff,[]),
  (127,0x22203f7,[]),
  (131,0x148df7,[]),
  (137,0x4000c25b7,[]),
  (139,0x400000000ef7,[]),
  (149,0x17f,[])]
private def g7_89 : List Row := [(97,0x467ff,[]),
  (101,0x80000008b9f7,[]),
  (103,0x4ddf7,[]),
  (107,0x800044fff,[]),
  (109,0xda5ff,[]),
  (113,0x401b5f7,[]),
  (127,0x800000215f7,[]),
  (131,0x24dff,[]),
  (137,0x35f7,[]),
  (139,0x40019f7,[])]
private def g7_97 : List Row := [(101,0x3397f7,[]),
  (103,0x20186fdf,[]),
  (107,0x80009103f7,[]),
  (109,0x200006ff7,[]),
  (113,0xa0f77,[]),
  (127,0x37f6,[]),
  (131,0x89f37,[]),
  (137,0x12677,[]),
  (139,0x427e,[])]
private def g7_101 : List Row := [(103,0x200000803ff7,[]),
  (107,0x10d5f7,[]),
  (109,0x5011df7,[]),
  (113,0x6df7,[]),
  (127,0x23fb7,[]),
  (131,0x20000040bf7,[]),
  (137,0x8cf7,[]),
  (139,0x9f7,[])]
private def g7_103 : List Row := [(107,0x1126c3f7,[]),
  (109,0x9027f7,[]),
  (113,0x4010c6f7,[]),
  (127,0x6ff7,[]),
  (131,0x2ff7,[]),
  (137,0xfb7,[]),
  (139,0x100277,[])]
private def g7_107 : List Row := [(109,0x857f7,[]),
  (113,0x476f7,[]),
  (127,0xaff,[]),
  (131,0x600ab7,[]),
  (137,0x24b6,[])]
private def g7_109 : List Row := [(113,0x1f3f7,[]),
  (127,0x10ef7,[]),
  (131,0x7f7,[]),
  (137,0x4f6,[])]
private def g7_113 : List Row := [(127,0xa3f7,[]),
  (131,0x13f7,[])]
private def g7_127 : List Row := [(131,0x7,[])]
private def g11_13p0 : List Row := [(17,0x20615bfffffef,[611459]),
  (19,0x370d3f77ffdf,[471157]),
  (23,0x71135dffecf,[398219,257561,176279,142091]),
  (29,0x204666d7ffdcf,[240953,228857]),
  (31,0x80c86abdfbcf,[394423,177283]),
  (37,0x9037dfffff,[338089,226141]),
  (41,0x1684e3fefdf,[219983]),
  (43,0x8260ed7dfcf,[319819]),
  (47,0x14883cb7bfff,[]),
  (53,0x200241b77fcf,[212411]),
  (59,0x112ae4ffdf,[]),
  (61,0x157adffcf,[])]
private def g11_13p1 : List Row := [(67,0x5001425bffef,[]),
  (71,0x9757efdf,[]),
  (73,0x18d05c3ffcf,[75181]),
  (79,0x200035c9ffdf,[]),
  (83,0x4004bfffdf,[]),
  (89,0x100067ffcf,[]),
  (97,0x20102b5dfcf,[]),
  (101,0x290fdffcf,[]),
  (103,0xa213ffcf,[]),
  (107,0x477e77cf,[]),
  (109,0x42066bfcf,[]),
  (113,0x10011dffcf,[])]
private def g11_13p2 : List Row := [(127,0x1011006dfcf,[95791]),
  (131,0x3419adfcf,[]),
  (137,0x1a0201df6cf,[]),
  (139,0x80104bffcf,[]),
  (149,0x9260f7ff,[]),
  (151,0x20000303e5fcf,[]),
  (157,0x200808467fcf,[]),
  (163,0x100745e7df,[78781]),
  (167,0x22ffdf,[]),
  (173,0x8027ffcf,[]),
  (179,0x410cfef,[]),
  (181,0x41777cf,[])]
private def g11_13p3 : List Row := [(191,0x2011864ff4f,[]),
  (193,0x8194f7cf,[]),
  (197,0x60dfdf,[]),
  (199,0x20bdcf,[]),
  (211,0x1004405fcf,[61057]),
  (223,0x2000d7df,[]),
  (227,0x400917cf,[]),
  (229,0xa33ef,[]),
  (233,0x467cf,[]),
  (239,0x2000025cf,[])]
private def g11_13 : List Row := g11_13p0 ++ g11_13p1 ++ g11_13p2 ++ g11_13p3
private def g11_17p0 : List Row := [(19,0x508c7bfbffff,[529097,360467,138863]),
  (23,0x550b7f7feaf,[100189]),
  (29,0x1005ba9dffdbf,[]),
  (31,0x3401599fffbf,[335063,61343]),
  (37,0x8b40bff7af,[128729]),
  (41,0x24181bcfefff,[154543]),
  (43,0xa2420eedfaf,[7811]),
  (47,0x93995fbfef,[167449,28081]),
  (53,0xc000547b7fbf,[]),
  (59,0x100056472ffaf,[175387,108553]),
  (61,0x108bdffaf,[]),
  (67,0x1008082ffafaf,[88091])]
private def g11_17p1 : List Row := [(71,0x240a8b3ffaf,[83383]),
  (73,0x100140d87ffbf,[84449]),
  (79,0xa22f3bfef,[]),
  (83,0x2000025dafef,[66301]),
  (89,0x92effaf,[]),
  (97,0x6815ffaf,[]),
  (101,0x200003dffaf,[]),
  (103,0xd7ffaf,[]),
  (107,0x1805779faf,[69019]),
  (109,0x200600e7faf,[75773]),
  (113,0x10877ffbf,[]),
  (127,0x210013ffaf,[])]
private def g11_17p2 : List Row := [(131,0x4c6bffaf,[55213]),
  (137,0x109bffaf,[]),
  (139,0x9a60ffaf,[]),
  (149,0x5f7bf,[]),
  (151,0x483dfaf,[]),
  (157,0x607fdaf,[]),
  (163,0x42001bfbf,[]),
  (167,0x263faf,[]),
  (173,0x9804abfbf,[43591]),
  (179,0x4285faf,[]),
  (181,0x80000cbfaf,[]),
  (191,0x20097def,[])]
private def g11_17p3 : List Row := [(193,0x105faf,[]),
  (197,0x107baf,[]),
  (199,0xb0ebf,[]),
  (211,0xb2baf,[])]
private def g11_17 : List Row := g11_17p0 ++ g11_17p1 ++ g11_17p2 ++ g11_17p3
private def g11_19p0 : List Row := [(23,0x4002ef7feef,[345497,263357]),
  (29,0xc2f1dbfd7f,[157349]),
  (31,0x2001116fffb6f,[]),
  (37,0x820cff6f7ef,[]),
  (41,0x20842c27ef6f,[]),
  (43,0x44860876df6f,[]),
  (47,0x20898f3bfff,[]),
  (53,0x2501831ffff,[]),
  (59,0x200c01eff6f,[]),
  (61,0x22011f0cff7f,[150991]),
  (67,0x12157b6f7f,[133453,18913]),
  (71,0x2082bfff6f,[110291])]
private def g11_19p1 : List Row := [(73,0x80181027f77f,[]),
  (79,0x31fff6f,[31069]),
  (83,0x3b5af6f,[]),
  (89,0x80467ff7f,[]),
  (97,0x40001816ff6f,[]),
  (101,0x180071776f,[]),
  (103,0x34bff6f,[]),
  (107,0xa0407abf6f,[]),
  (109,0x2530ff6f,[]),
  (113,0x900aff6f,[]),
  (127,0x200009d776f,[]),
  (131,0x8203452df6f,[57899])]
private def g11_19p2 : List Row := [(137,0x24d3f66f,[]),
  (139,0x108177e6f,[]),
  (149,0x8825ef6f,[]),
  (151,0x10b9f6f,[]),
  (157,0x1061ff6f,[]),
  (163,0x80904b76f,[]),
  (167,0x40bff6f,[]),
  (173,0x100454797f,[]),
  (179,0x2d3b6f,[]),
  (181,0x40215f6f,[]),
  (191,0x60276f,[]),
  (193,0x2189d6f,[])]
private def g11_19p3 : List Row := [(197,0x1ae6f,[]),
  (199,0x40376f,[]),
  (211,0x196f,[])]
private def g11_19 : List Row := g11_19p0 ++ g11_19p1 ++ g11_19p2 ++ g11_19p3
private def g11_23p0 : List Row := [(29,0x2100cfe77fcef,[192823,64927]),
  (31,0x5081f2ffaff,[43553]),
  (37,0x4547ff7ef,[192971]),
  (41,0x2200088f6eef,[]),
  (43,0x24abfdfef,[]),
  (47,0x80051afbeff,[84241]),
  (53,0x603f3eff,[]),
  (59,0x1030cf8feef,[]),
  (61,0x89feff,[]),
  (67,0x20040027bbeff,[109979]),
  (71,0x2000145feff,[110587]),
  (73,0x40100ff6ef,[])]
private def g11_23p1 : List Row := [(79,0x1071b7eef,[]),
  (83,0xa40c053eef,[]),
  (89,0x1fbeef,[]),
  (97,0x10800093f6ef,[]),
  (101,0x240008161fef,[]),
  (103,0x40080240feff,[]),
  (107,0x10000727eef,[]),
  (109,0x2025beff,[]),
  (113,0x20822beff,[]),
  (127,0x249feef,[]),
  (131,0x2002feef,[]),
  (137,0x8110feef,[])]
private def g11_23p2 : List Row := [(139,0x1502deef,[]),
  (149,0x101b6ff,[]),
  (151,0x4000cdaff,[]),
  (157,0x2000feef,[]),
  (163,0x80c3eef,[]),
  (167,0x20000e6ef,[]),
  (173,0x4004212eef,[]),
  (179,0x20004dcef,[]),
  (181,0x9046ef,[]),
  (191,0x134ef,[]),
  (193,0x286ef,[]),
  (197,0x546f,[])]
private def g11_23p3 : List Row := [(199,0x6e,[])]
private def g11_23 : List Row := g11_23p0 ++ g11_23p1 ++ g11_23p2 ++ g11_23p3
private def g11_29p0 : List Row := [(31,0x1068008ebfbff,[]),
  (37,0x2587cf7ef,[]),
  (41,0x2000092beedef,[64489]),
  (43,0x21006005eddef,[]),
  (47,0x9e162bdff,[70573]),
  (53,0x110d17def,[]),
  (59,0x824647def,[]),
  (61,0xd85fdef,[65369,21419]),
  (67,0x2000c1afcef,[]),
  (71,0x10800156fcef,[39439]),
  (73,0x209405fdef,[]),
  (79,0x9167fef,[])]
private def g11_29p1 : List Row := [(83,0x380966def,[34453]),
  (89,0x280607def,[]),
  (97,0x8004007ddef,[]),
  (101,0x200755ef,[]),
  (103,0x483ab9ef,[]),
  (107,0x15001083def,[53617]),
  (109,0x8000773cff,[]),
  (113,0x4005473dff,[]),
  (127,0x8014957ef,[]),
  (131,0x513def,[]),
  (137,0x16beef,[]),
  (139,0x44002e9ef,[])]
private def g11_29p2 : List Row := [(149,0x800402055ff,[]),
  (151,0x10008ed7f,[]),
  (157,0x403231ff,[]),
  (163,0x1a25ef,[]),
  (167,0x8014ff,[]),
  (173,0x8041aef,[]),
  (179,0x800000005ef,[]),
  (181,0x547f,[])]
private def g11_29 : List Row := g11_29p0 ++ g11_29p1 ++ g11_29p2
private def g11_31p0 : List Row := [(37,0x87904ff3ff,[142033]),
  (41,0x4d1d6bef,[]),
  (43,0x2287fdbff,[]),
  (47,0x840224c53bef,[]),
  (53,0x800a2fbff,[]),
  (59,0x80000925f9ef,[]),
  (61,0x20002195bef,[]),
  (67,0x280083fbef,[]),
  (71,0x2808043bbef,[]),
  (73,0x18000e0fbef,[]),
  (79,0x6dd7bef,[]),
  (83,0x40082c0c7bef,[])]
private def g11_31p1 : List Row := [(89,0x40d7def,[]),
  (97,0x4235bef,[]),
  (101,0x2400013b9ef,[]),
  (103,0x4001bffef,[]),
  (107,0x4a559ff,[]),
  (109,0xc145bef,[]),
  (113,0x905fbef,[]),
  (127,0x2145f9ef,[]),
  (131,0x509bef,[]),
  (137,0x31c3bef,[]),
  (139,0x40baff,[]),
  (149,0x32f3ef,[])]
private def g11_31p2 : List Row := [(151,0x1051fef,[]),
  (157,0x205bef,[]),
  (163,0x103b2ef,[]),
  (167,0x10419ef,[]),
  (173,0x9aef,[]),
  (179,0x2ef,[])]
private def g11_31 : List Row := g11_31p0 ++ g11_31p1 ++ g11_31p2
private def g11_37p0 : List Row := [(41,0x5440c2ef7ef,[]),
  (43,0x215f57ff,[]),
  (47,0x20a04afd7ef,[54641,53861]),
  (53,0x1024de77ef,[]),
  (59,0x4d120f5ef,[82283]),
  (61,0x11069b7ef,[]),
  (67,0xe820fe7ef,[]),
  (71,0x20404023f7ef,[]),
  (73,0x2bb7ef,[]),
  (79,0x888a8bb7ef,[]),
  (83,0x251e97ef,[14411]),
  (89,0xcf7ef,[])]
private def g11_37p1 : List Row := [(97,0x100000412e7ef,[]),
  (101,0x40004df6bf,[]),
  (103,0x8000052efef,[]),
  (107,0x480014317ef,[]),
  (109,0x80000416a3ef,[]),
  (113,0x80007b7ef,[]),
  (127,0x40000df6ef,[]),
  (131,0xa567ef,[]),
  (137,0x104637af,[]),
  (139,0x4120f7ef,[]),
  (149,0x20004a064ef,[]),
  (151,0x8b76f,[])]
private def g11_37p2 : List Row := [(157,0x113ef,[]),
  (163,0x1000185ef,[]),
  (167,0x319f,[])]
private def g11_37 : List Row := g11_37p0 ++ g11_37p1 ++ g11_37p2
private def g11_41p0 : List Row := [(43,0x21acfef,[]),
  (47,0x20943faeef,[]),
  (53,0x801f6fef,[]),
  (59,0x41b046fef,[]),
  (61,0x804c44bff,[]),
  (67,0x8002340efef,[]),
  (71,0x40142efef,[]),
  (73,0x90ecfff,[]),
  (79,0x8d80ffef,[]),
  (83,0x100000020eeef,[]),
  (89,0x201100020fef,[]),
  (97,0x10002028fff,[])]
private def g11_41p1 : List Row := [(101,0x4084167ef,[]),
  (103,0x11b2fef,[]),
  (107,0x1e0bff,[]),
  (109,0x80001afef,[]),
  (113,0x2084fef,[]),
  (127,0x152fef,[]),
  (131,0x1414fef,[]),
  (137,0x801a87ef,[]),
  (139,0xa187ff,[]),
  (149,0x840eef,[]),
  (151,0xabef,[]),
  (157,0x8c9ef,[])]
private def g11_41p2 : List Row := [(163,0x1ee,[])]
private def g11_41 : List Row := g11_41p0 ++ g11_41p1 ++ g11_41p2
private def g11_43p0 : List Row := [(47,0x20106b9fef,[18749]),
  (53,0x1600b1fef,[]),
  (59,0x1004402ddff,[]),
  (61,0x899cfef,[]),
  (67,0x10008891cfef,[]),
  (71,0x10008169fff,[]),
  (73,0xc3d7ef,[]),
  (79,0x8000175fef,[]),
  (83,0x1000014cdef,[]),
  (89,0x10005fef,[]),
  (97,0x809c8fef,[]),
  (101,0x8000444fef,[])]
private def g11_43p1 : List Row := [(103,0x8000019cdef,[]),
  (107,0xc000ddff,[]),
  (109,0x264c7ff,[]),
  (113,0x10a0fef,[]),
  (127,0x45dff,[]),
  (131,0x30fef,[24797]),
  (137,0x80025fef,[]),
  (139,0x18fef,[]),
  (149,0x40803ef,[]),
  (151,0x20176f,[]),
  (157,0x40004ef,[])]
private def g11_43 : List Row := g11_43p0 ++ g11_43p1
private def g11_47p0 : List Row := [(53,0xa137fef,[26269]),
  (59,0xc00d05cbfef,[48043]),
  (61,0x1000000a57fef,[]),
  (67,0x20000002bbfef,[]),
  (71,0x8008ec19aff,[]),
  (73,0x107093def,[]),
  (79,0x1201ffef,[]),
  (83,0x6010afef,[]),
  (89,0x1000040baeef,[]),
  (97,0x599bef,[]),
  (101,0x9a3fef,[]),
  (103,0x2061fef,[])]
private def g11_47p1 : List Row := [(107,0x210085fff,[]),
  (109,0x1a593ef,[]),
  (113,0x1479aef,[]),
  (127,0x233bef,[]),
  (131,0x1493ff,[]),
  (137,0x281eef,[]),
  (139,0x202eef,[]),
  (149,0x214ef,[]),
  (151,0x20206ef,[])]
private def g11_47 : List Row := g11_47p0 ++ g11_47p1
private def g11_53p0 : List Row := [(59,0x1048cffef,[50503]),
  (61,0xa00053bef,[]),
  (67,0x2001012136fef,[]),
  (71,0x427fef,[]),
  (73,0x8177ef,[]),
  (79,0x101a77ef,[]),
  (83,0x100001867ef,[]),
  (89,0x27fff,[]),
  (97,0x2000615fef,[]),
  (101,0x303fef,[]),
  (103,0x155fdf,[]),
  (107,0x20003bef,[])]
private def g11_53p1 : List Row := [(109,0x40021fff,[]),
  (113,0x100005bef,[]),
  (127,0x944ef,[]),
  (131,0x51fcf,[17923]),
  (137,0x1027ef,[]),
  (139,0x316ef,[]),
  (149,0x5ce,[])]
private def g11_53 : List Row := g11_53p0 ++ g11_53p1
private def g11_59p0 : List Row := [(61,0x400058fbef,[]),
  (67,0x40407fef,[37217]),
  (71,0x200041900afff,[]),
  (73,0x2000476ef,[]),
  (79,0x448c9fef,[]),
  (83,0x10000902e9ef,[]),
  (89,0x100148def,[]),
  (97,0x2ffef,[]),
  (101,0x200001047ff,[]),
  (103,0x4202269ef,[]),
  (107,0x40144bff,[]),
  (109,0x1079ff,[])]
private def g11_59p1 : List Row := [(113,0x8000bfef,[]),
  (127,0xd0ff,[]),
  (131,0x100040fff,[]),
  (137,0x84015af,[]),
  (139,0x61ef,[])]
private def g11_59 : List Row := g11_59p0 ++ g11_59p1
private def g11_61p0 : List Row := [(67,0x80800017fef,[37327]),
  (71,0x84104afef,[]),
  (73,0x10200044bfff,[]),
  (79,0x49062bff,[]),
  (83,0x140fff,[]),
  (89,0x306eef,[]),
  (97,0x20000c9ef,[13477]),
  (101,0x21edef,[]),
  (103,0x406bef,[]),
  (107,0x2133ef,[]),
  (109,0xfbef,[]),
  (113,0x14006bef,[])]
private def g11_61p1 : List Row := [(127,0x42aef,[]),
  (131,0x8497ee,[]),
  (137,0x95ef,[]),
  (139,0x80080ef,[])]
private def g11_61 : List Row := g11_61p0 ++ g11_61p1
private def g11_67p0 : List Row := [(71,0x4480bfef,[]),
  (73,0x28015fef,[]),
  (79,0x800100b9faf,[]),
  (83,0x11000092dff,[]),
  (89,0x410025eff,[]),
  (97,0x2000220efef,[]),
  (101,0x33fbf,[]),
  (103,0x141cfaf,[]),
  (107,0x10000400027ef,[]),
  (109,0x100002a6ef,[]),
  (113,0x28eff,[]),
  (127,0x1cef,[])]
private def g11_67p1 : List Row := [(131,0x200000276f,[]),
  (137,0x240af,[]),
  (139,0xa2e,[])]
private def g11_67 : List Row := g11_67p0 ++ g11_67p1
private def g11_71 : List Row := [(73,0x8161eaef,[]),
  (79,0x803b7ff,[]),
  (83,0x22e7ef,[23623]),
  (89,0x200002f5ff,[]),
  (97,0x144fff,[]),
  (101,0xe7ff,[]),
  (103,0x20077aaf,[]),
  (107,0x245fef,[]),
  (109,0x36bef,[]),
  (113,0x102000a77ef,[]),
  (127,0x14ff,[]),
  (131,0x27ef,[])]
private def g11_73 : List Row := [(79,0x373ef,[]),
  (83,0x2001086bef,[]),
  (89,0x102237ef,[]),
  (97,0x400a7ef,[]),
  (101,0x20d5ef,[]),
  (103,0x200041a2ef,[]),
  (107,0x156ff,[]),
  (109,0x2055ef,[]),
  (113,0x1836ef,[]),
  (127,0x23ef,[]),
  (131,0x105ef,[])]
private def g11_79 : List Row := [(83,0x4012dff,[]),
  (89,0x80057ef,[]),
  (97,0xffcf,[]),
  (101,0x4265ff,[]),
  (103,0x2000000022fef,[]),
  (107,0x21def,[]),
  (109,0x1209ef,[]),
  (113,0x205aef,[]),
  (127,0x676f,[]),
  (131,0x91ce,[])]
private def g11_83 : List Row := [(89,0x20def,[]),
  (97,0x1147ef,[]),
  (101,0x122faf,[]),
  (103,0x109827ef,[]),
  (107,0x104fef,[]),
  (109,0x2dff,[]),
  (113,0x20e9ef,[]),
  (127,0x80ef,[])]
private def g11_89 : List Row := [(97,0x4fef,[]),
  (101,0x263ef,[]),
  (103,0x5fef,[]),
  (107,0x20476f,[]),
  (109,0x817ef,[]),
  (113,0x295ef,[])]
private def g11_97 : List Row := [(101,0xa87ef,[]),
  (103,0x863ef,[]),
  (107,0x8400005ef,[]),
  (109,0x4803ef,[]),
  (113,0x476f,[])]
private def g11_101 : List Row := [(103,0x14fbf,[]),
  (107,0x403ef,[]),
  (109,0x4008dee,[]),
  (113,0x3ff,[])]
private def g11_103 : List Row := [(107,0x5def,[14489]),
  (109,0x8eff,[]),
  (113,0x6a7f,[])]
private def g11_107 : List Row := [(109,0x20cef,[]),
  (113,0x640ef,[])]
private def g11_109 : List Row := [(113,0xdef,[])]
private def g13_17p0 : List Row := [(19,0x4803dfffff1f,[166519,130681]),
  (23,0x1804396fffe9f,[1943]),
  (29,0x1027effffbf,[270449]),
  (31,0x1445f7ffdf,[152941]),
  (37,0x1401a8ff79f,[105793]),
  (41,0x21c3b7efbf,[89351]),
  (43,0x69afdf9f,[]),
  (47,0x162fbfb79f,[]),
  (53,0x80c0835d6f9f,[41357]),
  (59,0x1085eff9f,[]),
  (61,0x2018591ff9f,[]),
  (67,0x26010b81ff9f,[])]
private def g13_17p1 : List Row := [(71,0x14b05ff9f,[]),
  (73,0x4890737df,[]),
  (79,0x3002080d7f9f,[105319]),
  (83,0x1028a7f9f,[]),
  (89,0xd63ffff,[]),
  (97,0x1050ffff,[]),
  (101,0x4af7bf,[]),
  (103,0x4009e65f9f,[87793]),
  (107,0x4002000f1f9f,[]),
  (109,0x6c1f7df,[]),
  (113,0x12fff9f,[]),
  (127,0xc00747f9f,[])]
private def g13_17p2 : List Row := [(131,0x11006d79f,[25409]),
  (137,0xc04233f9f,[]),
  (139,0x9057bf9f,[]),
  (149,0x8080003d7bf,[]),
  (151,0x135fbf,[]),
  (157,0x5ff9f,[]),
  (163,0x2000014ff9f,[]),
  (167,0x200082d7df,[]),
  (173,0x8100d79f,[]),
  (179,0x492f9f,[]),
  (181,0x42eb9f,[]),
  (191,0x405f1f,[])]
private def g13_17p3 : List Row := [(193,0x2047df,[]),
  (197,0x10a39f,[]),
  (199,0x339f,[])]
private def g13_17 : List Row := g13_17p0 ++ g13_17p1 ++ g13_17p2 ++ g13_17p3
private def g13_19p0 : List Row := [(23,0x2110ffffe7f,[]),
  (29,0x400827affdff,[]),
  (31,0x5302585ffb5f,[228227]),
  (37,0x80210f9ff5f,[]),
  (41,0x44808099efdf,[]),
  (43,0x2020a286fcf7f,[20771]),
  (47,0x143fbff5f,[30049]),
  (53,0x1010077cff5f,[]),
  (59,0x4c4dc4ffdf,[]),
  (61,0x975ff7f,[]),
  (67,0x8f05ff7f,[]),
  (71,0x500d3ff5f,[80137])]
private def g13_19p1 : List Row := [(73,0x1000440e7f75f,[]),
  (79,0x20800304ff5f,[]),
  (83,0x3cb96fdf,[]),
  (89,0x4600a7f5f,[]),
  (97,0xa063af5f,[55439]),
  (101,0xcbef1f,[]),
  (103,0xc85dff5f,[]),
  (107,0x440389ef5f,[]),
  (109,0x13f75f,[58403,43943]),
  (113,0x402baf7f,[]),
  (127,0x673ff1f,[]),
  (131,0xa6df5f,[])]
private def g13_19p2 : List Row := [(137,0x4826de75f,[]),
  (139,0x80001cbf5f,[]),
  (149,0x401af75f,[]),
  (151,0x100000ecf5f,[27017]),
  (157,0x8b126b1f,[36251]),
  (163,0x40826f5f,[]),
  (167,0x20baf5f,[48271]),
  (173,0x1d77f,[42859]),
  (179,0x464ab3f,[]),
  (181,0x3ee5f,[]),
  (191,0x6f5f,[]),
  (193,0x4675e,[])]
private def g13_19p3 : List Row := [(197,0xf5f,[]),
  (199,0x1a5f,[])]
private def g13_19 : List Row := g13_19p0 ++ g13_19p1 ++ g13_19p2 ++ g13_19p3
private def g13_23p0 : List Row := [(29,0x201114fefcdf,[]),
  (31,0x20100d77faff,[74251]),
  (37,0x20102011bf6df,[79567,16483]),
  (41,0x290018432eedf,[]),
  (43,0x8208209fdedf,[]),
  (47,0x101fbedf,[]),
  (53,0xc6ae7edf,[98717]),
  (59,0x100061ebddf,[]),
  (61,0x102f57eff,[]),
  (67,0x13afedf,[]),
  (71,0x100000697dedf,[]),
  (73,0x2100450716df,[])]
private def g13_23p1 : List Row := [(79,0x200018e7edf,[]),
  (83,0x1008004152edf,[]),
  (89,0x334a9edf,[]),
  (97,0x100a17edf,[]),
  (101,0x84133eedf,[]),
  (103,0x800014ffdf,[]),
  (107,0x2433edf,[]),
  (109,0x852dedf,[]),
  (113,0x20a7edf,[]),
  (127,0xf96df,[]),
  (131,0x4073bedf,[]),
  (137,0x109fedf,[])]
private def g13_23p2 : List Row := [(139,0x84219edf,[]),
  (149,0x1403edf,[]),
  (151,0x1f6df,[]),
  (157,0x30101edf,[]),
  (163,0x28827acf,[]),
  (167,0x1b6df,[]),
  (173,0x2906df,[]),
  (179,0x800aff,[]),
  (181,0x100000080ecf,[])]
private def g13_23 : List Row := g13_23p0 ++ g13_23p1 ++ g13_23p2
private def g13_29p0 : List Row := [(31,0x1192cf9df,[112603]),
  (37,0x11077fdff,[112789]),
  (41,0x35fbefdf,[]),
  (43,0x4e03fbddf,[]),
  (47,0x22008776bddf,[]),
  (53,0x1000a3c7dff,[]),
  (59,0x401507dff,[]),
  (61,0x2000000b8b9ff,[]),
  (67,0x4000825f5df,[]),
  (71,0x2423dddf,[]),
  (73,0x1050bf5ff,[]),
  (79,0x180000c7ddf,[])]
private def g13_29p1 : List Row := [(83,0x8001c07addf,[]),
  (89,0x102500bdff,[]),
  (97,0x634fddf,[]),
  (101,0x208e3ddf,[51137]),
  (103,0x1883ddf,[22051]),
  (107,0x8000138dff,[]),
  (109,0x2188b9df,[]),
  (113,0xb242ddf,[]),
  (127,0x100b5ddf,[]),
  (131,0x20090d5df,[]),
  (137,0x507cdf,[]),
  (139,0x20313ddf,[])]
private def g13_29p2 : List Row := [(149,0x121185df,[]),
  (151,0x10083ddf,[]),
  (157,0x59df,[]),
  (163,0xa9df,[]),
  (167,0x75df,[]),
  (173,0x195e,[])]
private def g13_29 : List Row := g13_29p0 ++ g13_29p1 ++ g13_29p2
private def g13_31p0 : List Row := [(37,0x1112df3ff,[10019]),
  (41,0x80040035efdf,[]),
  (43,0x30208f3dbff,[]),
  (47,0x10c40845b1bdf,[]),
  (53,0x212f7bdf,[]),
  (59,0x28006fbff,[]),
  (61,0x270fbff,[]),
  (67,0x10481dbdf,[]),
  (71,0x60c2fbdf,[]),
  (73,0x8c573df,[57041]),
  (79,0x11008983adf,[]),
  (83,0x62004ebdf,[])]
private def g13_31p1 : List Row := [(89,0x1af9df,[]),
  (97,0x20133bdf,[]),
  (101,0x200800057bdf,[]),
  (103,0x20161bff,[]),
  (107,0x8101f9df,[]),
  (109,0xc000048633df,[]),
  (113,0xaf3df,[]),
  (127,0x4016bdf,[]),
  (131,0x4200c1bdf,[]),
  (137,0x27bfe,[]),
  (139,0x100400003bdf,[]),
  (149,0x80e3df,[])]
private def g13_31p2 : List Row := [(151,0x8984b5f,[]),
  (157,0x103df,[]),
  (163,0x2009fe,[]),
  (167,0x1df,[28621])]
private def g13_31 : List Row := g13_31p0 ++ g13_31p1 ++ g13_31p2
private def g13_37p0 : List Row := [(41,0x223fe7df,[]),
  (43,0xc00101b57df,[]),
  (47,0x2000112cb7df,[]),
  (53,0x4002577df,[]),
  (59,0x20a0f7ff,[]),
  (61,0x101011f7df,[]),
  (67,0x4b2d7df,[12323]),
  (71,0x8001c3a7df,[]),
  (73,0x40cb7df,[]),
  (79,0x100877ff,[22769]),
  (83,0x23f7ff,[]),
  (89,0x4020b7df,[])]
private def g13_37p1 : List Row := [(97,0x204375df,[]),
  (101,0x40003e7df,[]),
  (103,0x92177df,[]),
  (107,0x2000000725df,[]),
  (109,0x220d3df,[]),
  (113,0x400e56df,[]),
  (127,0x177df,[]),
  (131,0x100c47df,[]),
  (137,0x105c2ff,[]),
  (139,0xcb4ff,[]),
  (149,0x443df,[]),
  (151,0x875f,[])]
private def g13_37p2 : List Row := [(157,0x401df,[])]
private def g13_37 : List Row := g13_37p0 ++ g13_37p1 ++ g13_37p2
private def g13_41p0 : List Row := [(43,0x81518cfdf,[]),
  (47,0x124198fdf,[]),
  (53,0x6830fdf,[]),
  (59,0x406418efff,[]),
  (61,0x78a7df,[]),
  (67,0x10636fdf,[]),
  (71,0x42eddf,[]),
  (73,0x80108347df,[]),
  (79,0x86fdf,[]),
  (83,0x91cfdf,[]),
  (89,0x50084fff,[]),
  (97,0xefff,[])]
private def g13_41p1 : List Row := [(101,0x8014fdf,[]),
  (103,0x208e3df,[]),
  (107,0x2003007df,[]),
  (109,0x50afdf,[]),
  (113,0x200000eedf,[]),
  (127,0x100011006bdf,[]),
  (131,0x22007df,[]),
  (137,0x24bdf,[]),
  (139,0x164bdf,[]),
  (149,0x100003df,[]),
  (151,0x7df,[])]
private def g13_41 : List Row := g13_41p0 ++ g13_41p1
private def g13_43p0 : List Row := [(47,0x200410ab9fdf,[]),
  (53,0x200203b1fdf,[]),
  (59,0x11806189fff,[41491]),
  (61,0x1015a4fff,[]),
  (67,0x140bcd9f,[]),
  (71,0x833dfdf,[]),
  (73,0x80020757df,[]),
  (79,0x57bdf,[]),
  (83,0x20002002fc7df,[]),
  (89,0x605fdf,[]),
  (97,0x2005fdf,[]),
  (101,0x10434fdf,[])]
private def g13_43p1 : List Row := [(103,0x80a1f9f,[]),
  (107,0x8001028eff,[]),
  (109,0x2049cfdf,[]),
  (113,0x2400040008bff,[]),
  (127,0x800015fdf,[]),
  (131,0x420cadf,[]),
  (137,0x1044b9f,[]),
  (139,0x2000020103df,[]),
  (149,0x1000045de,[]),
  (151,0x2119f,[])]
private def g13_43 : List Row := g13_43p0 ++ g13_43p1
private def g13_47p0 : List Row := [(53,0x401993fdf,[51473]),
  (59,0x40b00bfdf,[]),
  (61,0x20218afdf,[]),
  (67,0x202413fdf,[]),
  (71,0xa800bfdf,[]),
  (73,0x80428bfdf,[]),
  (79,0x1000004443eff,[31459]),
  (83,0x80002801afdf,[23603,17657]),
  (89,0x1002dbfbf,[]),
  (97,0x2c37df,[]),
  (101,0x20200363f9f,[]),
  (103,0x239f9f,[])]
private def g13_47p1 : List Row := [(107,0x20000081fdf,[]),
  (109,0x20000058bdf,[]),
  (113,0x40009bdf,[]),
  (127,0x487df,[]),
  (131,0x1407df,[]),
  (137,0x4008a4df,[]),
  (139,0x12e5f,[])]
private def g13_47 : List Row := g13_47p0 ++ g13_47p1
private def g13_53p0 : List Row := [(59,0x20404c6fff,[]),
  (61,0x8a5fff,[]),
  (67,0x1012441579f,[]),
  (71,0x707fdf,[]),
  (73,0x1894fdf,[]),
  (79,0x96fdf,[]),
  (83,0x20006f9f,[]),
  (89,0x40c5fdf,[]),
  (97,0x40000111fdf,[]),
  (101,0x8803fdf,[]),
  (103,0x2403fff,[]),
  (107,0x4258df,[])]
private def g13_53p1 : List Row := [(109,0x800045bcf,[]),
  (113,0x60fdf,[]),
  (127,0x47df,[]),
  (131,0x173df,[]),
  (137,0x4179f,[]),
  (139,0x100000df,[])]
private def g13_53 : List Row := g13_53p0 ++ g13_53p1
private def g13_59p0 : List Row := [(61,0x9187bdf,[]),
  (67,0x100044203bdf,[]),
  (71,0x8000022fdf,[]),
  (73,0xc82fdf,[]),
  (79,0x246a7ff,[31063]),
  (83,0x10eddf,[29501]),
  (89,0x100044df9f,[]),
  (97,0x57df,[]),
  (101,0x4024c5df,[]),
  (103,0x14000005ddf,[]),
  (107,0x1022ddf,[]),
  (109,0x285ff,[])]
private def g13_59p1 : List Row := [(113,0x20002007c5f,[]),
  (127,0x2001d9f,[]),
  (131,0x455f,[]),
  (137,0x20005f,[])]
private def g13_59 : List Row := g13_59p0 ++ g13_59p1
private def g13_61p0 : List Row := [(67,0x4405fdf,[]),
  (71,0x80bfdf,[]),
  (73,0x8dfdf,[]),
  (79,0x10053eff,[]),
  (83,0x4abdf,[]),
  (89,0x45027df,[]),
  (97,0x200da3df,[]),
  (101,0x200155ff,[]),
  (103,0x406fdf,[]),
  (107,0x60c85df,[]),
  (109,0x82bdf,[]),
  (113,0xc91df,[])]
private def g13_61p1 : List Row := [(127,0x82bde,[]),
  (131,0x83df,[])]
private def g13_61 : List Row := g13_61p0 ++ g13_61p1
private def g13_67p0 : List Row := [(71,0x208012eff,[]),
  (73,0x100f7df,[]),
  (79,0x40000007ddf,[]),
  (83,0x9202fdf,[]),
  (89,0x200213fdf,[]),
  (97,0x429cdf,[]),
  (101,0x891dbf,[]),
  (103,0x200481ddf,[]),
  (107,0x15d5f,[]),
  (109,0x4000023df,[]),
  (113,0x10004fdf,[]),
  (127,0x43df,[])]
private def g13_67p1 : List Row := [(131,0x114f,[])]
private def g13_67 : List Row := g13_67p0 ++ g13_67p1
private def g13_71 : List Row := [(73,0x40011fdf,[]),
  (79,0x1ebdf,[]),
  (83,0x1bfdf,[]),
  (89,0x200bbdf,[]),
  (97,0x83266ff,[]),
  (101,0x840ddf,[]),
  (103,0x80030edf,[]),
  (107,0x8067df,[]),
  (109,0x800000095df,[]),
  (113,0x475df,[]),
  (127,0x110257,[])]
private def g13_73 : List Row := [(79,0x400241675f,[]),
  (83,0x90005fdf,[]),
  (89,0x400281d7f,[]),
  (97,0x227df,[]),
  (101,0x2000495df,[]),
  (103,0x897df,[]),
  (107,0x1bdf,[]),
  (109,0x50ddf,[]),
  (113,0x2165f,[]),
  (127,0xdf,[])]
private def g13_79 : List Row := [(83,0x417df,[]),
  (89,0x1000deff,[]),
  (97,0x8ddf,[]),
  (101,0x8800077f,[]),
  (103,0xcddf,[]),
  (107,0x267df,[]),
  (109,0x8427df,[]),
  (113,0x412df,[])]
private def g13_83 : List Row := [(89,0x7fdf,[]),
  (97,0x50fdf,[]),
  (101,0x100001084cff,[]),
  (103,0x20fdf,[]),
  (107,0x107de,[]),
  (109,0x83df,[]),
  (113,0x33df,[])]
private def g13_89 : List Row := [(97,0x10bdf,[]),
  (101,0x40000006599f,[]),
  (103,0x3ddf,[]),
  (107,0x200cdf,[]),
  (109,0x12df,[]),
  (113,0xe15f,[])]
private def g13_97 : List Row := [(101,0x66df,[]),
  (103,0x1045df,[]),
  (107,0x4df,[]),
  (109,0x1df,[]),
  (113,0x455f,[])]
private def g13_101 : List Row := [(103,0x1879f,[]),
  (107,0x85df,[]),
  (109,0x19df,[]),
  (113,0x35f,[])]
private def g13_103 : List Row := [(107,0x48df,[]),
  (109,0x625f,[]),
  (113,0x49f,[])]
private def g13_107 : List Row := [(109,0x35e,[])]
private def g17_19p0 : List Row := [(23,0x1020027bfff3f,[64019]),
  (29,0x41422e77fd7f,[111533]),
  (31,0x2044900fdfb7f,[]),
  (37,0x4020303af7bf,[]),
  (41,0x9088fbefbf,[]),
  (43,0x2000702d7df3f,[]),
  (47,0x80078fbe3f,[]),
  (53,0x2110877f7f,[]),
  (59,0x210a7f3f,[]),
  (61,0x102020357f3f,[89533]),
  (67,0x80005bdf3f,[]),
  (71,0x8840023bf3f,[])]
private def g17_19p1 : List Row := [(73,0x2006e77ff,[]),
  (79,0x60084bfbf,[]),
  (83,0x20096f3f,[39581]),
  (89,0x8406a3f3f,[]),
  (97,0x100001bf3f,[]),
  (101,0x2000b1d53f,[]),
  (103,0x24ef7f,[]),
  (107,0x45f0f3f,[]),
  (109,0x20201ff3f,[]),
  (113,0x840451377f,[]),
  (127,0x2000481fff,[]),
  (131,0x1000008017fbf,[])]
private def g17_19p2 : List Row := [(137,0x202dae3f,[26699,18911]),
  (139,0x21ffbf,[]),
  (149,0x2002000c373f,[]),
  (151,0x105f3f,[]),
  (157,0x1429f3f,[]),
  (163,0x2020f3f,[]),
  (167,0x100003f7f,[]),
  (173,0x8000006253f,[]),
  (179,0xd3f,[]),
  (181,0x8063f,[])]
private def g17_19 : List Row := g17_19p0 ++ g17_19p1 ++ g17_19p2
private def g17_23p0 : List Row := [(29,0x14a29dffcbf,[]),
  (31,0x128080ffabf,[]),
  (37,0x4677f6ff,[]),
  (41,0x2221dceebf,[]),
  (43,0x100d5b9debf,[]),
  (47,0x28000201ebfbf,[]),
  (53,0x41777ebf,[]),
  (59,0x200044efebf,[]),
  (61,0x40b18f7bf,[]),
  (67,0x100c137ebf,[]),
  (71,0x80083bebf,[]),
  (73,0x2004187f4bf,[])]
private def g17_23p1 : List Row := [(79,0x4448bebf,[]),
  (83,0x38011dcebf,[]),
  (89,0x10001edebf,[]),
  (97,0x2677ebf,[]),
  (101,0xa6bebf,[]),
  (103,0x265bebf,[]),
  (107,0x80002a1eff,[29917]),
  (109,0x80048ffbf,[]),
  (113,0x8000028bebf,[]),
  (127,0x41286bf,[]),
  (131,0x203debf,[]),
  (137,0x102a6eaf,[])]
private def g17_23p2 : List Row := [(139,0x8049ebf,[]),
  (149,0x626bf,[]),
  (151,0x1033abf,[]),
  (157,0xa021c3f,[27017]),
  (163,0x40a3bf,[]),
  (167,0x128bf,[])]
private def g17_23 : List Row := g17_23p0 ++ g17_23p1 ++ g17_23p2
private def g17_29p0 : List Row := [(31,0x80022a8ef9bf,[]),
  (37,0x14e7fe5bf,[]),
  (41,0x200626cefff,[]),
  (43,0x5415053ddbf,[82421]),
  (47,0x200003fbdbf,[]),
  (53,0x820020766dbf,[]),
  (59,0x2000066edbf,[]),
  (61,0x83a5bdbf,[]),
  (67,0xfa7dbf,[]),
  (71,0x6a57dbf,[]),
  (73,0x44086fdbf,[]),
  (79,0x100109bdbf,[])]
private def g17_29p1 : List Row := [(83,0x41aaadbf,[]),
  (89,0x44c2dff,[35107,30223]),
  (97,0x1041cdbf,[]),
  (101,0x801d9bf,[]),
  (103,0xa57dbf,[]),
  (107,0xc0103dbf,[]),
  (109,0x1869dff,[]),
  (113,0x23f9bf,[]),
  (127,0x207dbf,[]),
  (131,0x924fbf,[]),
  (137,0x42dbf,[]),
  (139,0x800d5bf,[])]
private def g17_29p2 : List Row := [(149,0x815bf,[]),
  (151,0x811bf,[]),
  (157,0x287f,[])]
private def g17_29 : List Row := g17_29p0 ++ g17_29p1 ++ g17_29p2
private def g17_31p0 : List Row := [(37,0x40a47f3bf,[58171]),
  (41,0x14a19dbbf,[]),
  (43,0x140817ddfbf,[37759]),
  (47,0x800001e79bbf,[]),
  (53,0x20192bff,[]),
  (59,0x4124cd9bf,[]),
  (61,0x2561ebbf,[]),
  (67,0x10683bbf,[]),
  (71,0xa003bbbf,[]),
  (73,0x281fbbf,[]),
  (79,0x101fbbf,[]),
  (83,0x13ebff,[])]
private def g17_31p1 : List Row := [(89,0x22fbbf,[]),
  (97,0x12000fbbf,[]),
  (101,0x108e9bf,[]),
  (103,0xd73bf,[]),
  (107,0x93bf,[]),
  (109,0x100f3bf,[]),
  (113,0xbbff,[]),
  (127,0x405bbf,[]),
  (131,0xb2bbf,[]),
  (137,0x4bbf,[]),
  (139,0x100b8bf,[]),
  (149,0x2a0bf,[])]
private def g17_31p2 : List Row := [(151,0x80880bf,[])]
private def g17_31 : List Row := g17_31p0 ++ g17_31p1 ++ g17_31p2
private def g17_37p0 : List Row := [(41,0x100804671afff,[]),
  (43,0x2000182757bf,[]),
  (47,0x480866b7bf,[]),
  (53,0x2001400377bf,[]),
  (59,0x291010f53f,[]),
  (61,0xf4b7bf,[]),
  (67,0x464a773f,[]),
  (71,0x24f7bf,[]),
  (73,0x2477bf,[]),
  (79,0x90767bf,[]),
  (83,0x1004e7bf,[]),
  (89,0x80000517bf,[])]
private def g17_37p1 : List Row := [(97,0x80000007f3f,[]),
  (101,0x40511027bf,[]),
  (103,0xa8c7bf,[]),
  (107,0x80004437bf,[]),
  (109,0x7b3bf,[]),
  (113,0x400007073f,[]),
  (127,0x2395be,[]),
  (131,0x80127bf,[]),
  (137,0x4c3f,[]),
  (139,0x10080553e,[])]
private def g17_37 : List Row := g17_37p0 ++ g17_37p1
private def g17_41p0 : List Row := [(43,0x2a030fdbf,[]),
  (47,0x10000022f0fbf,[]),
  (53,0x6126fbf,[]),
  (59,0x80000c6cfbf,[]),
  (61,0x800017cdbf,[]),
  (67,0x348fbf,[]),
  (71,0x2a12edbf,[]),
  (73,0xa10561bf,[]),
  (79,0x84adbf,[]),
  (83,0x256bbf,[]),
  (89,0xefbf,[]),
  (97,0x4080000c5fbf,[])]
private def g17_41p1 : List Row := [(101,0x202a85ff,[]),
  (103,0x20004309bf,[]),
  (107,0x102c7bf,[]),
  (109,0x810fbf,[]),
  (113,0x2007103bf,[]),
  (127,0xfbf,[]),
  (131,0x69ff,[]),
  (137,0x4000053f,[]),
  (139,0x24bf,[])]
private def g17_41 : List Row := g17_41p0 ++ g17_41p1
private def g17_43p0 : List Row := [(47,0x1040f8fbf,[]),
  (53,0x8010080a7fbf,[]),
  (59,0x8149dbf,[]),
  (61,0x200000084cfff,[]),
  (67,0x28cebf,[]),
  (71,0x5717bf,[]),
  (73,0x9dbbf,[]),
  (79,0x805bbf,[]),
  (83,0xa80fbf,[]),
  (89,0x89fbf,[]),
  (97,0x102099bf,[]),
  (101,0x5fbf,[])]
private def g17_43p1 : List Row := [(103,0x880cebf,[]),
  (107,0x4000000155bf,[]),
  (109,0x48545bf,[]),
  (113,0x14fbf,[]),
  (127,0x7ff,[]),
  (131,0x50d6f,[]),
  (137,0x102af,[]),
  (139,0x40003f,[])]
private def g17_43 : List Row := g17_43p0 ++ g17_43p1
private def g17_47p0 : List Row := [(53,0x20070f2fbf,[]),
  (59,0xc0403fbf,[]),
  (61,0x2c5b3bf,[]),
  (67,0x10093fbf,[]),
  (71,0x8080013bebf,[]),
  (73,0x81b6bf,[]),
  (79,0xa3bff,[]),
  (83,0x14b7bf,[]),
  (89,0x80133bf,[]),
  (97,0x83027bf,[]),
  (101,0x9ebf,[]),
  (103,0x1023fbf,[])]
private def g17_47p1 : List Row := [(107,0x40000113bf,[]),
  (109,0x537bf,[]),
  (113,0x63f3f,[]),
  (127,0x486bf,[]),
  (131,0x8a23f,[])]
private def g17_47 : List Row := g17_47p0 ++ g17_47p1
private def g17_53p0 : List Row := [(59,0x8067f7f,[]),
  (61,0x1055c733f,[30689]),
  (67,0x2106fbf,[]),
  (71,0x84000820fbf,[]),
  (73,0x50a0fbf,[]),
  (79,0x200582bbf,[]),
  (83,0x280dbf,[]),
  (89,0x80c06bbf,[]),
  (97,0x147bf,[]),
  (101,0x104fbe,[]),
  (103,0x22044e9f,[]),
  (107,0x80024f3f,[])]
private def g17_53p1 : List Row := [(109,0x8410dbf,[]),
  (113,0x127bf,[]),
  (127,0x1ff,[])]
private def g17_53 : List Row := g17_53p0 ++ g17_53p1
private def g17_59p0 : List Row := [(61,0xc46b3f,[]),
  (67,0x800407dbf,[]),
  (71,0x1023fbf,[]),
  (73,0x40403dbf,[]),
  (79,0x140efbf,[]),
  (83,0x1101008dbf,[]),
  (89,0x80000689bf,[]),
  (97,0x4002000173f,[]),
  (101,0x40000088d7f,[]),
  (103,0x839bf,[]),
  (107,0x13bf,[]),
  (109,0x59bf,[])]
private def g17_59p1 : List Row := [(113,0x500893f,[])]
private def g17_59 : List Row := g17_59p0 ++ g17_59p1
private def g17_61 : List Row := [(67,0xc21a7bf,[]),
  (71,0x10eebf,[]),
  (73,0xf7dbf,[]),
  (79,0x1008033bf,[]),
  (83,0x105a3bf,[]),
  (89,0x1000163ff,[]),
  (97,0x6dbf,[]),
  (101,0xbbf,[]),
  (103,0x10003bbf,[]),
  (107,0x809abf,[]),
  (109,0x20b3bf,[]),
  (113,0x200fbf,[])]
private def g17_67 : List Row := [(71,0x80376bf,[]),
  (73,0x3d7bf,[]),
  (79,0x23fff,[]),
  (83,0x112bbf,[]),
  (89,0x7cbf,[]),
  (97,0x1008a63f,[]),
  (101,0x400273f,[]),
  (103,0x284cbf,[]),
  (107,0x11bbf,[]),
  (109,0x2013af,[]),
  (113,0x123f,[])]
private def g17_71 : List Row := [(73,0x103a7ff,[]),
  (79,0x807f9f,[]),
  (83,0x4000102cbbf,[]),
  (89,0x17bf,[]),
  (97,0x10002b3f,[]),
  (101,0x7be,[]),
  (103,0x40000384bf,[]),
  (107,0x20000dbf,[]),
  (109,0x43bf,[]),
  (113,0x80193f,[])]
private def g17_73 : List Row := [(79,0x4133bf,[]),
  (83,0x80afbf,[]),
  (89,0x40026e3f,[]),
  (97,0x801cbf,[]),
  (101,0x9d3f,[]),
  (103,0x402062bf,[]),
  (107,0x10000000bbe,[]),
  (109,0x412bf,[]),
  (113,0x10bf,[])]
private def g17_79 : List Row := [(83,0x69bf,[]),
  (89,0x2b3bf,[]),
  (97,0x1bbf,[]),
  (101,0x10000008133f,[]),
  (103,0x2199f,[]),
  (107,0x49bf,[]),
  (109,0x6bf,[]),
  (113,0x23f,[])]
private def g17_83 : List Row := [(89,0x97bf,[]),
  (97,0x7bf,[]),
  (101,0xe7f,[]),
  (103,0x80022ff,[]),
  (107,0x3ef,[]),
  (109,0x5af,[])]
private def g17_89 : List Row := [(97,0x545bf,[]),
  (101,0x613f,[]),
  (103,0x406bf,[]),
  (107,0x8004be,[]),
  (109,0xaf,[])]
private def g17_97 : List Row := [(101,0x63f,[]),
  (103,0x20c3f,[])]
private def g17_101 : List Row := [(103,0x19ae,[])]
private def g19_23p0 : List Row := [(29,0x2428b49efc7f,[]),
  (31,0x1024c36fa7f,[]),
  (37,0x25c9f67f,[]),
  (41,0x2204ae6eff,[]),
  (43,0x9069ddeff,[]),
  (47,0x20208b1be7f,[]),
  (53,0x40001367e7f,[]),
  (59,0x22c04fe7f,[]),
  (61,0x4ca97e7f,[]),
  (67,0x283deff,[]),
  (71,0x81be7f,[]),
  (73,0x8008bbe7f,[])]
private def g19_23p1 : List Row := [(79,0x1f7e7f,[]),
  (83,0x2000316e7f,[]),
  (89,0x2437e7f,[]),
  (97,0x4000004d67f,[]),
  (101,0xa13e7f,[20897]),
  (103,0x84002091767f,[]),
  (107,0xbfe7f,[]),
  (109,0xb767f,[]),
  (113,0x886ae7f,[34439]),
  (127,0x2b77f,[]),
  (131,0x2007cff,[]),
  (137,0x8040ab7f,[])]
private def g19_23p2 : List Row := [(139,0x48367f,[31627]),
  (149,0x8000167f,[]),
  (151,0x5a7f,[]),
  (157,0x46ff,[]),
  (163,0xe7f,[])]
private def g19_23 : List Row := g19_23p0 ++ g19_23p1 ++ g19_23p2
private def g19_29p0 : List Row := [(31,0x1a0871f9ff,[]),
  (37,0x800044ed757f,[]),
  (41,0x1d22ed7f,[56939]),
  (43,0x802007b9d7f,[]),
  (47,0x1000227fd7f,[]),
  (53,0x10006a8757f,[]),
  (59,0x40029cfd7f,[]),
  (61,0xefd7f,[]),
  (67,0x20042435dff,[]),
  (71,0x45bd7f,[]),
  (73,0x1029757f,[]),
  (79,0x45065d7f,[])]
private def g19_29p1 : List Row := [(83,0x800002ad7f,[]),
  (89,0x100cd57f,[]),
  (97,0x7d7f,[]),
  (101,0x52157f,[]),
  (103,0x803e7d7f,[]),
  (107,0x63d7f,[]),
  (109,0x10d517f,[]),
  (113,0x1021d47f,[]),
  (127,0x100002357f,[]),
  (131,0x47d7f,[]),
  (137,0x2204c7f,[]),
  (139,0x2517f,[])]
private def g19_29p2 : List Row := [(149,0x1000157f,[]),
  (151,0x17e,[])]
private def g19_29 : List Row := g19_29p0 ++ g19_29p1 ++ g19_29p2
private def g19_31p0 : List Row := [(37,0x10079f37f,[]),
  (41,0x2200182deb7f,[]),
  (43,0x400032fdb7f,[]),
  (47,0x20004121a3b7f,[]),
  (53,0x20303b7f,[]),
  (59,0x90f97f,[]),
  (61,0x28019b7f,[]),
  (67,0x33179ff,[]),
  (71,0x255937f,[]),
  (73,0x2c8f97f,[]),
  (79,0x22405b7f,[]),
  (83,0x104008a37f,[])]
private def g19_31p1 : List Row := [(89,0x267397f,[]),
  (97,0x3419ff,[]),
  (101,0x805b7f,[]),
  (103,0x2010059fb7f,[]),
  (107,0xeb7f,[]),
  (109,0x23237f,[]),
  (113,0x343b7f,[]),
  (127,0x34837f,[]),
  (131,0x24237f,[]),
  (137,0x8100937f,[]),
  (139,0x420117f,[]),
  (149,0x400016f,[])]
private def g19_31 : List Row := g19_31p0 ++ g19_31p1
private def g19_37p0 : List Row := [(41,0x805ee77f,[]),
  (43,0x200002401d77f,[]),
  (47,0x801013d77f,[]),
  (53,0x40000441777f,[]),
  (59,0xef77f,[]),
  (61,0x38637f,[]),
  (67,0x20088403fff,[]),
  (71,0x100000040b77f,[10057]),
  (73,0x100018002357f,[]),
  (79,0x48b77f,[]),
  (83,0x7a6ff,[]),
  (89,0x4010937f,[])]
private def g19_37p1 : List Row := [(97,0x4410677f,[]),
  (101,0x26637f,[]),
  (103,0x2150a73f,[]),
  (107,0x80002267f,[]),
  (109,0xc0000137f,[]),
  (113,0x10277f,[]),
  (127,0x4000000937f,[]),
  (131,0x4057f,[]),
  (137,0x400a035f,[]),
  (139,0x207f,[])]
private def g19_37 : List Row := g19_37p0 ++ g19_37p1
private def g19_41p0 : List Row := [(43,0x833cf7f,[37657]),
  (47,0x20040c5877f,[]),
  (53,0x8314f7f,[]),
  (59,0x20084006f7f,[]),
  (61,0x824ef7f,[]),
  (67,0x200030cb7f,[]),
  (71,0x54f7f,[]),
  (73,0x422c77f,[]),
  (79,0x20000c677f,[]),
  (83,0x85437f,[]),
  (89,0x452f7f,[]),
  (97,0x214f7f,[])]
private def g19_41p1 : List Row := [(101,0xafff,[]),
  (103,0x8081fff,[]),
  (107,0x2005477f,[]),
  (109,0x400000477f,[]),
  (113,0x1002077f,[]),
  (127,0x10887f,[]),
  (131,0x871f,[])]
private def g19_41 : List Row := g19_41p0 ++ g19_41p1
private def g19_43p0 : List Row := [(47,0x4005299f7f,[]),
  (53,0x10175f7f,[]),
  (59,0x402029fff,[]),
  (61,0x1000821c77f,[]),
  (67,0x100adf7f,[]),
  (71,0x447977f,[]),
  (73,0x8d77f,[]),
  (79,0xa00c77f,[]),
  (83,0x400cf7f,[]),
  (89,0x48129f3f,[]),
  (97,0x40081f7f,[]),
  (101,0x254f7f,[])]
private def g19_43p1 : List Row := [(103,0x40cb7f,[]),
  (107,0x80000204d7f,[]),
  (109,0x1557f,[]),
  (113,0x20012827f,[]),
  (127,0x42433f,[]),
  (131,0x8000100094f,[])]
private def g19_43 : List Row := g19_43p0 ++ g19_43p1
private def g19_47p0 : List Row := [(53,0x13c3f3f,[]),
  (59,0x28c377f,[]),
  (61,0x6a1a77f,[]),
  (67,0x300a003f7f,[]),
  (71,0x100080203e7f,[]),
  (73,0x69e7f,[]),
  (79,0x2002be7f,[]),
  (83,0xea73f,[]),
  (89,0x2000031373f,[]),
  (97,0x240210327f,[]),
  (101,0x100020267f,[]),
  (103,0x20000008977f,[])]
private def g19_47p1 : List Row := [(107,0x18f7f,[]),
  (109,0x8a7ff,[]),
  (113,0x10077f,[]),
  (127,0x63f,[])]
private def g19_47 : List Row := g19_47p0 ++ g19_47p1
private def g19_53p0 : List Row := [(59,0x10101c7f3f,[]),
  (61,0x804045f7f,[]),
  (67,0x1804465f7f,[]),
  (71,0x875f7f,[]),
  (73,0x80000c517f,[]),
  (79,0x200009375f,[]),
  (83,0x2000082f3f,[]),
  (89,0x800b373f,[]),
  (97,0x604f5f,[]),
  (101,0x106173f,[]),
  (103,0x1240177f,[]),
  (107,0x4077f,[])]
private def g19_53p1 : List Row := [(109,0x457f,[]),
  (113,0x210157e,[])]
private def g19_53 : List Row := g19_53p0 ++ g19_53p1
private def g19_59p0 : List Row := [(61,0xc86b7f,[]),
  (67,0x7903f7f,[]),
  (71,0x127d7f,[]),
  (73,0x41005d7f,[]),
  (79,0x757f,[]),
  (83,0x40087d3f,[]),
  (89,0x80000003f7f,[]),
  (97,0x8457f,[]),
  (101,0x480157f,[]),
  (103,0x8bd3f,[]),
  (107,0x10477e,[]),
  (109,0xf7f,[])]
private def g19_59p1 : List Row := [(113,0x2057e,[])]
private def g19_59 : List Row := g19_59p0 ++ g19_59p1
private def g19_61 : List Row := [(67,0x108885f7f,[]),
  (71,0x200020008f7f,[]),
  (73,0x100100db7f,[]),
  (79,0x8006b7f,[]),
  (83,0x43d7f,[]),
  (89,0x400092b7f,[]),
  (97,0x800e7f,[]),
  (101,0x2000018b3f,[]),
  (103,0x14e7f,[13037]),
  (107,0x47bf,[]),
  (109,0x573f,[]),
  (113,0x1020047f,[])]
private def g19_67 : List Row := [(71,0x4010577f,[]),
  (73,0x577f,[]),
  (79,0x12cf7f,[]),
  (83,0x88f7e,[]),
  (89,0x401673f,[]),
  (97,0x20100d3f,[]),
  (101,0x77f,[]),
  (103,0x5b7f,[]),
  (107,0x2147f,[]),
  (109,0x2000547f,[]),
  (113,0xd3f,[])]
private def g19_71 : List Row := [(73,0x1937f,[]),
  (79,0x400000f7f,[]),
  (83,0x23057f,[]),
  (89,0x40001000e7f,[]),
  (97,0x6d5f,[]),
  (101,0x137f,[]),
  (103,0x8004a43f,[]),
  (107,0xa7f,[]),
  (109,0x1023f,[]),
  (113,0x35e,[])]
private def g19_73 : List Row := [(79,0x61f7f,[]),
  (83,0x80002077f,[]),
  (89,0x357f,[]),
  (97,0x2477f,[]),
  (101,0x80413f,[]),
  (103,0x177e,[]),
  (107,0x4000047f,[]),
  (109,0x9ff,[])]
private def g19_79 : List Row := [(83,0x8a57e,[]),
  (89,0x44f5f,[]),
  (97,0x80002055f,[]),
  (101,0x77f,[]),
  (103,0x563f,[]),
  (107,0x35f,[]),
  (109,0x13f,[])]
private def g19_83 : List Row := [(89,0x887ff,[]),
  (97,0x217f,[]),
  (101,0x400000057f,[]),
  (103,0xc23f,[]),
  (107,0x25f,[])]
private def g19_89 : List Row := [(97,0x2215f,[]),
  (101,0x1233e,[]),
  (103,0x155f,[])]
private def g19_97 : List Row := [(101,0xc03f,[])]
private def g23_29p0 : List Row := [(31,0x10021ad78ff,[]),
  (37,0x438f6ff,[66971]),
  (41,0x4081376cff,[]),
  (43,0x10043479cff,[]),
  (47,0x800101f9dff,[]),
  (53,0x200d7cff,[]),
  (59,0x234bdff,[]),
  (61,0xa05fcff,[]),
  (67,0x427fcff,[]),
  (71,0x800000e34cff,[20857]),
  (73,0x80000255eff,[]),
  (79,0x17cff,[])]
private def g23_29p1 : List Row := [(83,0xa022f4ff,[]),
  (89,0x11dcff,[]),
  (97,0x10f8ff,[]),
  (101,0x40000033a8ff,[]),
  (103,0x210d8ff,[]),
  (107,0x24004cff,[]),
  (109,0x20dcff,[]),
  (113,0x8bcff,[]),
  (127,0x8000002cff,[]),
  (131,0x29c7f,[]),
  (137,0x100047f,[]),
  (139,0x507f,[])]
private def g23_29 : List Row := g23_29p0 ++ g23_29p1
private def g23_31p0 : List Row := [(37,0x4000701bb3ff,[]),
  (41,0x942b6aff,[]),
  (43,0x8dfd2ff,[]),
  (47,0x2003baff,[]),
  (53,0x4b51aff,[]),
  (59,0x22084eaff,[]),
  (61,0x68daff,[]),
  (67,0x812faff,[41149]),
  (71,0x100040daff,[]),
  (73,0x40032202b8ff,[]),
  (79,0x33aff,[]),
  (83,0x4808aaff,[])]
private def g23_31p1 : List Row := [(89,0x810b8ff,[]),
  (97,0x1000043aff,[]),
  (101,0x813bbf,[]),
  (103,0x66aff,[]),
  (107,0x13aff,[]),
  (109,0xb2ff,[]),
  (113,0x66abf,[]),
  (127,0x5afe,[]),
  (131,0x1c2ff,[]),
  (137,0x4000ef,[]),
  (139,0x8fe,[])]
private def g23_31 : List Row := g23_31p0 ++ g23_31p1
private def g23_37p0 : List Row := [(41,0x83a6ff,[]),
  (43,0x20100c5d6ff,[]),
  (47,0x1407b6ff,[]),
  (53,0x19176ff,[23993]),
  (59,0x20b67f,[]),
  (61,0x5936ff,[]),
  (67,0x1000081b3ff,[]),
  (71,0x81811eff,[]),
  (73,0x4c37ff,[]),
  (79,0x200936bf,[]),
  (83,0x3266ff,[]),
  (89,0x40d14ff,[])]
private def g23_37p1 : List Row := [(97,0x20000036ff,[]),
  (101,0x3026ff,[]),
  (103,0x557ff,[]),
  (107,0x434ff,[]),
  (109,0x26326f,[]),
  (113,0x4026bf,[]),
  (127,0x40467f,[]),
  (131,0x8043f,[])]
private def g23_37 : List Row := g23_37p0 ++ g23_37p1
private def g23_41p0 : List Row := [(43,0x2800248cff,[]),
  (47,0x400140eff,[]),
  (53,0x2390eff,[]),
  (59,0x4e6ff,[]),
  (61,0x848eff,[]),
  (67,0xbaeff,[]),
  (71,0x22ceff,[]),
  (73,0x4000a86ff,[]),
  (79,0x80000030eff,[]),
  (83,0x100000150cff,[]),
  (89,0xceff,[]),
  (97,0x20006ff,[])]
private def g23_41p1 : List Row := [(101,0x4102ff,[]),
  (103,0xa26ff,[]),
  (107,0x186ff,[]),
  (109,0x46ff,[]),
  (113,0x1062ff,[]),
  (127,0x7f,[])]
private def g23_41 : List Row := g23_41p0 ++ g23_41p1
private def g23_43p0 : List Row := [(47,0x100207196ff,[]),
  (53,0x30111eff,[20297]),
  (59,0x10004aeff,[]),
  (61,0x200800000deff,[]),
  (67,0x21aceef,[]),
  (71,0x4000030fff,[]),
  (73,0x2010686ff,[]),
  (79,0x4000100d6ff,[]),
  (83,0x1101dcef,[]),
  (89,0x219def,[]),
  (97,0x9967f,[]),
  (101,0xc3eff,[])]
private def g23_43p1 : List Row := [(103,0x10444ff,[]),
  (107,0xeff,[]),
  (109,0x10000502ff,[]),
  (113,0x1081e7f,[])]
private def g23_43 : List Row := g23_43p0 ++ g23_43p1
private def g23_47p0 : List Row := [(53,0x161eff,[]),
  (59,0x23aff,[]),
  (61,0x153aff,[]),
  (67,0x111b67f,[]),
  (71,0x222eff,[]),
  (73,0x203eff,[]),
  (79,0x8000002e7f,[]),
  (83,0x78eff,[]),
  (89,0x4101dff,[]),
  (97,0x100102ff,[]),
  (101,0x23adf,[]),
  (103,0x26ff,[])]
private def g23_47p1 : List Row := [(107,0x50cff,[]),
  (109,0x8d02ef,[]),
  (113,0x1c7f,[])]
private def g23_47 : List Row := g23_47p0 ++ g23_47p1
private def g23_53p0 : List Row := [(59,0x2043cff,[]),
  (61,0x20000013aff,[]),
  (67,0x191eff,[]),
  (71,0x4000201aff,[]),
  (73,0x3cff,[]),
  (79,0x10003edf,[]),
  (83,0x7eff,[]),
  (89,0x458ff,[]),
  (97,0x1056ff,[]),
  (101,0x2c04ef,[]),
  (103,0x400042bf,[]),
  (107,0x20ff,[])]
private def g23_53p1 : List Row := [(109,0x4000000187f,[]),
  (113,0x73f,[])]
private def g23_53 : List Row := g23_53p0 ++ g23_53p1
private def g23_59p0 : List Row := [(61,0x30a8ff,[]),
  (67,0x1423dff,[]),
  (71,0xa0bcff,[]),
  (73,0xbcff,[]),
  (79,0x30844ff,[]),
  (83,0x801239ff,[]),
  (89,0x20230ff,[]),
  (97,0x8000088ff,[]),
  (101,0x800afe,[]),
  (103,0x206ff,[]),
  (107,0x100002ff,[]),
  (109,0x90ff,[])]
private def g23_59p1 : List Row := [(113,0xc2e,[])]
private def g23_59 : List Row := g23_59p0 ++ g23_59p1
private def g23_61 : List Row := [(67,0x50083eef,[]),
  (71,0x100803aff,[]),
  (73,0x204026ff,[]),
  (79,0x7e7f,[]),
  (83,0x200000eff,[]),
  (89,0xc4aef,[]),
  (97,0x80018ff,[]),
  (101,0x800000afe,[]),
  (103,0x430ff,[]),
  (107,0x23f,[]),
  (109,0x20000010226e,[])]
private def g23_67 : List Row := [(71,0x812eff,[]),
  (73,0x2b2ff,[]),
  (79,0x476ff,[]),
  (83,0x16aff,[]),
  (89,0x404008ff,[]),
  (97,0x80002e7f,[]),
  (101,0x46ef,[]),
  (103,0x20ff,[]),
  (107,0xff,[]),
  (109,0xe,[])]
private def g23_71 : List Row := [(73,0x1256fe,[]),
  (79,0x28dbf,[]),
  (83,0xa0006ff,[]),
  (89,0x100aeef,[]),
  (97,0x20c7f,[]),
  (101,0x105bf,[]),
  (103,0x143f,[])]
private def g23_73 : List Row := [(79,0x3aff,[]),
  (83,0x20844ff,[]),
  (89,0x102004ef,[]),
  (97,0x20ff,[]),
  (101,0x2ff,[]),
  (103,0x4ff,[])]
private def g23_79 : List Row := [(83,0x10eff,[]),
  (89,0x106ff,[]),
  (97,0x100402cf,[]),
  (101,0x2ef,[]),
  (103,0x1f,[])]
private def g23_83 : List Row := [(89,0x627f,[]),
  (97,0x2ff,[]),
  (101,0x100020f,[])]
private def g23_89 : List Row := [(97,0x27e,[])]
private def g29_31p0 : List Row := [(37,0x80000bf1ff,[]),
  (41,0x1002802a9ff,[]),
  (43,0x2102409d1ff,[]),
  (47,0x3fb9ff,[]),
  (53,0xa429ff,[]),
  (59,0x200885dff,[]),
  (61,0x1f1ff,[]),
  (67,0x9219ff,[]),
  (71,0x84d1ff,[]),
  (73,0x100079ff,[]),
  (79,0x202800039ff,[]),
  (83,0x100289ff,[])]
private def g29_31p1 : List Row := [(89,0x6080419ff,[]),
  (97,0x69ff,[]),
  (101,0x8039ff,[]),
  (103,0x8079ff,[]),
  (107,0x461ff,[]),
  (109,0xc31ff,[]),
  (113,0x8000317f,[]),
  (127,0x1fe,[])]
private def g29_31 : List Row := g29_31p0 ++ g29_31p1
private def g29_37p0 : List Row := [(41,0x20000009c5ff,[]),
  (43,0x1002b705ff,[]),
  (47,0x903b5ff,[]),
  (53,0x40975ff,[]),
  (59,0x40000035ff,[]),
  (61,0x2875ff,[]),
  (67,0x4111657f,[]),
  (71,0x800271ff,[]),
  (73,0xa0577f,[13081]),
  (79,0x1c5ff,[]),
  (83,0x10235ff,[]),
  (89,0x810245ff,[])]
private def g29_37p1 : List Row := [(97,0x100051ff,[]),
  (101,0x951ff,[]),
  (103,0x20c021ff,[]),
  (107,0x100000050ff,[]),
  (109,0x800000017f,[]),
  (113,0x41117f,[])]
private def g29_37 : List Row := g29_37p0 ++ g29_37p1
private def g29_41p0 : List Row := [(43,0x2203cdff,[]),
  (47,0x23adff,[]),
  (53,0x26dff,[]),
  (59,0x28e89bf,[]),
  (61,0x1004089ff,[]),
  (67,0x1124dbf,[]),
  (71,0x80010bff7,[]),
  (73,0xc4bff,[]),
  (79,0x400400329ff,[]),
  (83,0xacbff,[]),
  (89,0x1c01ff,[]),
  (97,0x269ff,[])]
private def g29_41p1 : List Row := [(101,0x51e13f,[]),
  (103,0xc5bf,[]),
  (107,0x1002109fe,[]),
  (109,0x604ff,[]),
  (113,0x84ff,[])]
private def g29_41 : List Row := g29_41p0 ++ g29_41p1
private def g29_43p0 : List Row := [(47,0x2405c09ff,[]),
  (53,0x10034dff,[]),
  (59,0x10000000ddff,[]),
  (61,0x100000048cd7f,[]),
  (67,0x1000000404dff,[]),
  (71,0x49dff,[]),
  (73,0x55ff,[]),
  (79,0x15ff,[]),
  (83,0xcdff,[]),
  (89,0x24d7f,[]),
  (97,0xddb7,[]),
  (101,0x3048ff,[])]
private def g29_43p1 : List Row := [(103,0x85ff,[]),
  (107,0x55ff,[]),
  (109,0x9000441fe,[]),
  (113,0x97f,[])]
private def g29_43 : List Row := g29_43p0 ++ g29_43p1
private def g29_47p0 : List Row := [(53,0x524a2cff,[]),
  (59,0x17dff,[]),
  (61,0x4090b87f,[]),
  (67,0x80000803cff,[]),
  (71,0x221c7f,[]),
  (73,0x10004231ff,[]),
  (79,0x1605ff,[]),
  (83,0x2a5ff,[]),
  (89,0x1012987f,[]),
  (97,0x18997e,[]),
  (101,0x110ff,[]),
  (103,0x8317f,[])]
private def g29_47p1 : List Row := [(107,0x8ff,[]),
  (109,0x200000ff,[]),
  (113,0x2076,[])]
private def g29_47 : List Row := g29_47p0 ++ g29_47p1
private def g29_53p0 : List Row := [(59,0x875ff,[]),
  (61,0x8004009ff,[]),
  (67,0x80306cff,[]),
  (71,0x4259ff,[]),
  (73,0x80063ff,[]),
  (79,0x269ff,[]),
  (83,0xdff,[]),
  (89,0x10000405fe,[]),
  (97,0x40001ff,[]),
  (101,0x29de,[]),
  (103,0x2008211f,[]),
  (107,0x1df,[])]
private def g29_53p1 : List Row := [(109,0x8f,[])]
private def g29_53 : List Row := g29_53p0 ++ g29_53p1
private def g29_59 : List Row := [(61,0x20079ff,[]),
  (67,0xe9ff,[]),
  (71,0x4000429ff,[]),
  (73,0xedfe,[]),
  (79,0x20dff,[]),
  (83,0x1005ff,[]),
  (89,0x157f,[]),
  (97,0x60fe,[]),
  (101,0x8013f,[]),
  (103,0x10000080bf,[])]
private def g29_61 : List Row := [(67,0x2085ff,[]),
  (71,0x4441ff,[]),
  (73,0x10000060830ff,[]),
  (79,0x1000029ff,[]),
  (83,0x4197f,[]),
  (89,0x4029bf,[]),
  (97,0xa17f,[]),
  (101,0x40019f,[]),
  (103,0xbf,[])]
private def g29_67 : List Row := [(71,0x5cff,[]),
  (73,0x220024ff,[]),
  (79,0x91ff,[]),
  (83,0x800000085bf,[]),
  (89,0x10057f,[]),
  (97,0x5be,[])]
private def g29_71 : List Row := [(73,0x80025bf,[]),
  (79,0x15ff,[]),
  (83,0x202d7e,[]),
  (89,0x400001ff,[]),
  (97,0x40176,[])]
private def g29_73 : List Row := [(79,0x210ff,[]),
  (83,0x860bf,[]),
  (89,0x1d7f,[]),
  (97,0x3f,[])]
private def g29_79 : List Row := [(83,0x9ff,[]),
  (89,0xa0ff,[])]
private def g29_83 : List Row := [(89,0x8ff,[])]
private def g31_37p0 : List Row := [(41,0x40000461677f,[]),
  (43,0x880200953ff,[]),
  (47,0x28e23ff,[]),
  (53,0x6000223ff,[]),
  (59,0x80000a80b3ff,[]),
  (61,0xa933ff,[]),
  (67,0xb3ff,[]),
  (71,0x88411ff,[]),
  (73,0x2000415ff,[]),
  (79,0x2d1ff,[]),
  (83,0x80004003c1ff,[]),
  (89,0x311ff,[])]
private def g31_37p1 : List Row := [(97,0x40041237f,[]),
  (101,0x80c002ff,[]),
  (103,0x301ff,[]),
  (107,0x20081ff,[]),
  (109,0x41fe,[]),
  (113,0x80061fe,[])]
private def g31_37 : List Row := g31_37p0 ++ g31_37p1
private def g31_41p0 : List Row := [(43,0x141743ff,[]),
  (47,0x4cd2aff,[]),
  (53,0x40906bff,[]),
  (59,0x6bff,[]),
  (61,0x40cbff,[]),
  (67,0x26bbf,[]),
  (71,0x42fff,[]),
  (73,0x263ff,[]),
  (79,0x143ff,[]),
  (83,0x1805ff,[]),
  (89,0x40a97f,[]),
  (97,0x23ff,[])]
private def g31_41p1 : List Row := [(101,0x1029ff,[]),
  (103,0x3ff,[]),
  (107,0x9bf,[]),
  (109,0x413f,[]),
  (113,0x1fe,[])]
private def g31_41 : List Row := g31_41p0 ++ g31_41p1
private def g31_43p0 : List Row := [(47,0x10898bff,[]),
  (53,0x40275bff,[]),
  (59,0x30002449ff,[]),
  (61,0x4499ff,[]),
  (67,0x21d4c3ef,[]),
  (71,0x39bff,[]),
  (73,0x4002411ff,[]),
  (79,0x1048bff,[]),
  (83,0x40080851ff,[]),
  (89,0xe41ff,[]),
  (97,0x2004896f,[]),
  (101,0xc1ff,[])]
private def g31_43p1 : List Row := [(103,0x20000c1be,[]),
  (107,0x10001ff,[]),
  (109,0x90ef,[]),
  (113,0x100be,[])]
private def g31_43 : List Row := g31_43p0 ++ g31_43p1
private def g31_47p0 : List Row := [(53,0xa3bff,[]),
  (59,0x8239ff,[]),
  (61,0x200188ff,[]),
  (67,0x100882b7f,[]),
  (71,0x20079aff,[]),
  (73,0x4b2ff,[]),
  (79,0x1000002bdf,[]),
  (83,0x239ff,[]),
  (89,0x200000104a9fe,[]),
  (97,0x8000000103df,[]),
  (101,0x10ff,[]),
  (103,0x2ff,[])]
private def g31_47p1 : List Row := [(107,0x44017f,[]),
  (109,0xdf,[])]
private def g31_47 : List Row := g31_47p0 ++ g31_47p1
private def g31_53 : List Row := [(59,0xc71ff,[]),
  (61,0x179ff,[]),
  (67,0x2000000073ef,[]),
  (71,0xbff,[]),
  (73,0x471ff,[]),
  (79,0x4039df,[]),
  (83,0x1419df,[]),
  (89,0x161ef,[]),
  (97,0x3df,[]),
  (101,0x11be,[]),
  (103,0x39f,[])]
private def g31_59 : List Row := [(61,0x8bff,[]),
  (67,0x33ff,[]),
  (71,0x8013ff,[]),
  (73,0x4011ff,[]),
  (79,0x99ff,[]),
  (83,0x4000011ff,[]),
  (89,0x51bf,[]),
  (97,0x13fe,[]),
  (101,0x13e,[]),
  (103,0x82,[])]
private def g31_61 : List Row := [(67,0x92bff,[]),
  (71,0x9ff,[]),
  (73,0x23ff,[]),
  (79,0xbfe,[]),
  (83,0x4aff,[]),
  (89,0x440ff,[]),
  (97,0x2df,[]),
  (101,0x10000097,[])]
private def g31_67 : List Row := [(71,0x10020205aff,[]),
  (73,0x11040304ff,[]),
  (79,0x400bef,[]),
  (83,0x49bf,[]),
  (89,0x20010fe,[]),
  (97,0x4002cf,[])]
private def g31_71 : List Row := [(73,0x23ff,[]),
  (79,0x1000bfe,[]),
  (83,0x2041ff,[]),
  (89,0xbef,[])]
private def g31_73 : List Row := [(79,0x51fe,[]),
  (83,0xb0ff,[]),
  (89,0x10ff,[])]
private def g31_79 : List Row := [(83,0x9ff,[]),
  (89,0x10000000ef,[])]
private def g31_83 : List Row := [(89,0x8fe,[])]
private def g37_41p0 : List Row := [(43,0x11c07ff,[]),
  (47,0x120e877f,[]),
  (53,0x1247df,[]),
  (59,0x8080002e7ff,[]),
  (61,0x40000983ff,[]),
  (67,0x167ff,[]),
  (71,0x209dff,[]),
  (73,0xdeff,[]),
  (79,0x4c6ff,[]),
  (83,0x2142bf,[]),
  (89,0x4000085ff,[]),
  (97,0x80042fe,[])]
private def g37_41p1 : List Row := [(101,0x10c0ff,[]),
  (103,0x200024ff,[]),
  (107,0x17f,[]),
  (109,0x3f,[])]
private def g37_41 : List Row := g37_41p0 ++ g37_41p1
private def g37_43p0 : List Row := [(47,0x10008d17ff,[]),
  (53,0x147ff,[]),
  (59,0xc45ff,[]),
  (61,0x210109137f,[]),
  (67,0x8000009093ff,[]),
  (71,0x200105ff,[]),
  (73,0x102057f,[]),
  (79,0x8835ff,[]),
  (83,0x8000457f,[]),
  (89,0x1010003ff,[]),
  (97,0x51ff,[]),
  (101,0x2ff,[])]
private def g37_43p1 : List Row := [(103,0xb7e,[]),
  (107,0x405e,[])]
private def g37_43 : List Row := g37_43p0 ++ g37_43p1
private def g37_47 : List Row := [(53,0xa36ff,[]),
  (59,0x184031ff,[]),
  (61,0x1000000277f,[]),
  (67,0x37ff,[]),
  (71,0x1000036fe,[]),
  (73,0x177f,[]),
  (79,0x101317f,[]),
  (83,0x20135ff,[]),
  (89,0x8d7f,[]),
  (97,0xb07f,[]),
  (101,0x207f,[]),
  (103,0x16f,[])]
private def g37_53 : List Row := [(59,0x2577f,[]),
  (61,0x4105ff,[]),
  (67,0x402577f,[]),
  (71,0x481137f,[]),
  (73,0x1467f,[]),
  (79,0x47bf,[]),
  (83,0x100002ff,[]),
  (89,0x43ff,[]),
  (97,0x2007f,[])]
private def g37_59 : List Row := [(61,0x404003ff,[]),
  (67,0x8047ff,[]),
  (71,0xc00155f,[]),
  (73,0x87ff,[]),
  (79,0x80831ff,[]),
  (83,0x267f,[]),
  (89,0x11df,[]),
  (97,0xf,[])]
private def g37_61 : List Row := [(67,0x22ff,[]),
  (71,0x483ff,[]),
  (73,0x7ff,[]),
  (79,0x8405fe,[]),
  (83,0x3ff,[]),
  (89,0x100000fe,[])]
private def g37_67 : List Row := [(71,0x10a5bf,[]),
  (73,0x28037f,[]),
  (79,0x37bf,[]),
  (83,0x80000000217f,[]),
  (89,0x217f,[])]
private def g37_71 : List Row := [(73,0x103ff,[]),
  (79,0x200021df,[]),
  (83,0x82ff,[]),
  (89,0x864f,[])]
private def g37_73 : List Row := [(79,0x1ff,[]),
  (83,0x200ff,[]),
  (89,0x13f,[])]
private def g37_79 : List Row := [(83,0x4bf,[])]
private def g41_43p0 : List Row := [(47,0x4000008bff,[]),
  (53,0x180dff,[16931,16001]),
  (59,0xfff,[]),
  (61,0x801804dff,[]),
  (67,0x84dff,[]),
  (71,0x46ff,[]),
  (73,0xfff,[]),
  (79,0x1023ff,[]),
  (83,0x80209bf,[]),
  (89,0xc9fe,[]),
  (97,0x100577,[]),
  (101,0x46f,[])]
private def g41_43p1 : List Row := [(103,0x23f,[])]
private def g41_43 : List Row := g41_43p0 ++ g41_43p1
private def g41_47 : List Row := [(53,0x40002eff,[]),
  (59,0x1097ff,[]),
  (61,0x40000003ff,[]),
  (67,0x10010cff,[]),
  (71,0x544ff,[]),
  (73,0x101237f,[]),
  (79,0x206ff,[]),
  (83,0x80037f,[]),
  (89,0x4b7f,[]),
  (97,0xd7e,[]),
  (101,0x1000000e,[])]
private def g41_53 : List Row := [(59,0x4007ff,[10663]),
  (61,0x1069fe,[]),
  (67,0x8047df,[]),
  (71,0x23ff,[]),
  (73,0x121ff,[]),
  (79,0x23df,[]),
  (83,0x400201ff,[]),
  (89,0x1ff,[]),
  (97,0xd6,[])]
private def g41_59 : List Row := [(61,0x863ff,[]),
  (67,0x10a6df,[]),
  (71,0x4088008ff,[]),
  (73,0x20049df,[]),
  (79,0x17df,[]),
  (83,0x43ff,[]),
  (89,0x57f,[])]
private def g41_61 : List Row := [(67,0xcbbf,[]),
  (71,0x3ff,[]),
  (73,0x883ff,[]),
  (79,0x4000000001fe,[]),
  (83,0x100001ff,[]),
  (89,0x93f,[])]
private def g41_67 : List Row := [(71,0xe7f,[]),
  (73,0x2ff,[]),
  (79,0xe7f,[]),
  (83,0x61bf,[]),
  (89,0xa0f,[])]
private def g41_71 : List Row := [(73,0x103bf,[]),
  (79,0x3017f,[]),
  (83,0x401fe,[])]
private def g41_73 : List Row := [(79,0x77f,[]),
  (83,0x60be,[])]
private def g41_79 : List Row := [(83,0x36e,[])]
private def g43_47 : List Row := [(53,0xfff,[]),
  (59,0x411498bf,[]),
  (61,0xc9aff,[]),
  (67,0x1fff,[]),
  (71,0x1000204ff,[]),
  (73,0x807ff,[]),
  (79,0xcff,[]),
  (83,0x200bbe,[]),
  (89,0x85bf,[]),
  (97,0x8fe,[])]
private def g43_53 : List Row := [(59,0x8000fff,[]),
  (61,0x101aff,[]),
  (67,0x20477f,[]),
  (71,0x205ff,[]),
  (73,0x301ff,[]),
  (79,0x1241ef,[]),
  (83,0x7bf,[]),
  (89,0x2040ff,[])]
private def g43_59 : List Row := [(61,0x98ff,[]),
  (67,0x421bbf,[]),
  (71,0x87ff,[]),
  (73,0x57f,[]),
  (79,0x5ff,[]),
  (83,0xbbf,[]),
  (89,0x1cf,[])]
private def g43_61 : List Row := [(67,0x40000001dff,[]),
  (71,0x10aff,[]),
  (73,0x8001ff,[]),
  (79,0x10bef,[]),
  (83,0x82bf,[]),
  (89,0xdf,[])]
private def g43_67 : List Row := [(71,0x228eef,[]),
  (73,0xdbf,[]),
  (79,0x19cf,[]),
  (83,0xbaf,[])]
private def g43_71 : List Row := [(73,0x1ff,[]),
  (79,0x5ef,[]),
  (83,0x576,[])]
private def g43_73 : List Row := [(79,0x40df,[]),
  (83,0x17f,[])]
private def g43_79 : List Row := [(83,0x1080e,[])]
private def g47_53 : List Row := [(59,0x3f7f,[]),
  (61,0x40109ff,[]),
  (67,0x100026ff,[]),
  (71,0x20402bf,[]),
  (73,0x8809ff,[]),
  (79,0xdff,[]),
  (83,0x1000004071f,[]),
  (89,0x206be,[])]
private def g47_59 : List Row := [(61,0x2b7f,[]),
  (67,0x299ff,[]),
  (71,0x26ff,[]),
  (73,0x4000cff,[]),
  (79,0x4ff,[]),
  (83,0x20009bf,[]),
  (89,0x100003f,[])]
private def g47_61 : List Row := [(67,0x13cfe,[]),
  (71,0x8ff,[]),
  (73,0x3ff,[]),
  (79,0x3df,[]),
  (83,0x10025f,[])]
private def g47_67 : List Row := [(71,0xe7f,[]),
  (73,0x200002df,[]),
  (79,0x8a03f,[]),
  (83,0x2000ef,[])]
private def g47_71 : List Row := [(73,0x420bf,[]),
  (79,0x1dbe,[]),
  (83,0x202f,[])]
private def g47_73 : List Row := [(79,0x400007f,[]),
  (83,0x100006e,[])]
private def g53_59 : List Row := [(61,0x208637f,[]),
  (67,0x400030711f,[]),
  (71,0x15ff,[]),
  (73,0x2ff,[]),
  (79,0x2dde,[]),
  (83,0x16f,[])]
private def g53_61 : List Row := [(67,0x7ef,[]),
  (71,0x10235f,[]),
  (73,0x100000423f,[]),
  (79,0x10022df,[]),
  (83,0x85f,[])]
private def g53_67 : List Row := [(71,0x2d7f,[]),
  (73,0x10004bf,[]),
  (79,0x138f,[])]
private def g53_71 : List Row := [(73,0x100ff,[]),
  (79,0x85e,[])]
private def g53_73 : List Row := [(79,0xde,[])]
private def g59_61 : List Row := [(67,0x23ff,[]),
  (71,0x44ff,[]),
  (73,0x11ff,[]),
  (79,0x41de,[])]
private def g59_67 : List Row := [(71,0x4009ff,[]),
  (73,0x5be,[]),
  (79,0x9f,[])]
private def g59_71 : List Row := [(73,0x1df,[])]
private def g61_67 : List Row := [(71,0x200003fe,[]),
  (73,0xfe,[])]
private def g61_71 : List Row := [(73,0xdf,[])]
private def g67_71 : List Row := [(73,0x209f,[])]
private def entries : List Group := [
  (3,5,g3_5),
  (3,7,g3_7),
  (3,11,g3_11),
  (3,13,g3_13),
  (3,17,g3_17),
  (3,19,g3_19),
  (3,23,g3_23),
  (3,29,g3_29),
  (3,31,g3_31),
  (3,37,g3_37),
  (3,41,g3_41),
  (3,43,g3_43),
  (3,47,g3_47),
  (3,53,g3_53),
  (3,59,g3_59),
  (3,61,g3_61),
  (3,67,g3_67),
  (3,71,g3_71),
  (3,73,g3_73),
  (3,79,g3_79),
  (3,83,g3_83),
  (3,89,g3_89),
  (3,97,g3_97),
  (3,101,g3_101),
  (3,103,g3_103),
  (3,107,g3_107),
  (3,109,g3_109),
  (3,113,g3_113),
  (3,127,g3_127),
  (3,131,g3_131),
  (3,137,g3_137),
  (3,139,g3_139),
  (3,149,g3_149),
  (3,151,g3_151),
  (5,7,g5_7),
  (5,11,g5_11),
  (5,13,g5_13),
  (5,17,g5_17),
  (5,19,g5_19),
  (5,23,g5_23),
  (5,29,g5_29),
  (5,31,g5_31),
  (5,37,g5_37),
  (5,41,g5_41),
  (5,43,g5_43),
  (5,47,g5_47),
  (5,53,g5_53),
  (5,59,g5_59),
  (5,61,g5_61),
  (5,67,g5_67),
  (5,71,g5_71),
  (5,73,g5_73),
  (5,79,g5_79),
  (5,83,g5_83),
  (5,89,g5_89),
  (5,97,g5_97),
  (5,101,g5_101),
  (5,103,g5_103),
  (5,107,g5_107),
  (5,109,g5_109),
  (5,113,g5_113),
  (5,127,g5_127),
  (5,131,g5_131),
  (5,137,g5_137),
  (7,11,g7_11),
  (7,13,g7_13),
  (7,17,g7_17),
  (7,19,g7_19),
  (7,23,g7_23),
  (7,29,g7_29),
  (7,31,g7_31),
  (7,37,g7_37),
  (7,41,g7_41),
  (7,43,g7_43),
  (7,47,g7_47),
  (7,53,g7_53),
  (7,59,g7_59),
  (7,61,g7_61),
  (7,67,g7_67),
  (7,71,g7_71),
  (7,73,g7_73),
  (7,79,g7_79),
  (7,83,g7_83),
  (7,89,g7_89),
  (7,97,g7_97),
  (7,101,g7_101),
  (7,103,g7_103),
  (7,107,g7_107),
  (7,109,g7_109),
  (7,113,g7_113),
  (7,127,g7_127),
  (11,13,g11_13),
  (11,17,g11_17),
  (11,19,g11_19),
  (11,23,g11_23),
  (11,29,g11_29),
  (11,31,g11_31),
  (11,37,g11_37),
  (11,41,g11_41),
  (11,43,g11_43),
  (11,47,g11_47),
  (11,53,g11_53),
  (11,59,g11_59),
  (11,61,g11_61),
  (11,67,g11_67),
  (11,71,g11_71),
  (11,73,g11_73),
  (11,79,g11_79),
  (11,83,g11_83),
  (11,89,g11_89),
  (11,97,g11_97),
  (11,101,g11_101),
  (11,103,g11_103),
  (11,107,g11_107),
  (11,109,g11_109),
  (13,17,g13_17),
  (13,19,g13_19),
  (13,23,g13_23),
  (13,29,g13_29),
  (13,31,g13_31),
  (13,37,g13_37),
  (13,41,g13_41),
  (13,43,g13_43),
  (13,47,g13_47),
  (13,53,g13_53),
  (13,59,g13_59),
  (13,61,g13_61),
  (13,67,g13_67),
  (13,71,g13_71),
  (13,73,g13_73),
  (13,79,g13_79),
  (13,83,g13_83),
  (13,89,g13_89),
  (13,97,g13_97),
  (13,101,g13_101),
  (13,103,g13_103),
  (13,107,g13_107),
  (17,19,g17_19),
  (17,23,g17_23),
  (17,29,g17_29),
  (17,31,g17_31),
  (17,37,g17_37),
  (17,41,g17_41),
  (17,43,g17_43),
  (17,47,g17_47),
  (17,53,g17_53),
  (17,59,g17_59),
  (17,61,g17_61),
  (17,67,g17_67),
  (17,71,g17_71),
  (17,73,g17_73),
  (17,79,g17_79),
  (17,83,g17_83),
  (17,89,g17_89),
  (17,97,g17_97),
  (17,101,g17_101),
  (19,23,g19_23),
  (19,29,g19_29),
  (19,31,g19_31),
  (19,37,g19_37),
  (19,41,g19_41),
  (19,43,g19_43),
  (19,47,g19_47),
  (19,53,g19_53),
  (19,59,g19_59),
  (19,61,g19_61),
  (19,67,g19_67),
  (19,71,g19_71),
  (19,73,g19_73),
  (19,79,g19_79),
  (19,83,g19_83),
  (19,89,g19_89),
  (19,97,g19_97),
  (23,29,g23_29),
  (23,31,g23_31),
  (23,37,g23_37),
  (23,41,g23_41),
  (23,43,g23_43),
  (23,47,g23_47),
  (23,53,g23_53),
  (23,59,g23_59),
  (23,61,g23_61),
  (23,67,g23_67),
  (23,71,g23_71),
  (23,73,g23_73),
  (23,79,g23_79),
  (23,83,g23_83),
  (23,89,g23_89),
  (29,31,g29_31),
  (29,37,g29_37),
  (29,41,g29_41),
  (29,43,g29_43),
  (29,47,g29_47),
  (29,53,g29_53),
  (29,59,g29_59),
  (29,61,g29_61),
  (29,67,g29_67),
  (29,71,g29_71),
  (29,73,g29_73),
  (29,79,g29_79),
  (29,83,g29_83),
  (31,37,g31_37),
  (31,41,g31_41),
  (31,43,g31_43),
  (31,47,g31_47),
  (31,53,g31_53),
  (31,59,g31_59),
  (31,61,g31_61),
  (31,67,g31_67),
  (31,71,g31_71),
  (31,73,g31_73),
  (31,79,g31_79),
  (31,83,g31_83),
  (37,41,g37_41),
  (37,43,g37_43),
  (37,47,g37_47),
  (37,53,g37_53),
  (37,59,g37_59),
  (37,61,g37_61),
  (37,67,g37_67),
  (37,71,g37_71),
  (37,73,g37_73),
  (37,79,g37_79),
  (41,43,g41_43),
  (41,47,g41_47),
  (41,53,g41_53),
  (41,59,g41_59),
  (41,61,g41_61),
  (41,67,g41_67),
  (41,71,g41_71),
  (41,73,g41_73),
  (41,79,g41_79),
  (43,47,g43_47),
  (43,53,g43_53),
  (43,59,g43_59),
  (43,61,g43_61),
  (43,67,g43_67),
  (43,71,g43_71),
  (43,73,g43_73),
  (43,79,g43_79),
  (47,53,g47_53),
  (47,59,g47_59),
  (47,61,g47_61),
  (47,67,g47_67),
  (47,71,g47_71),
  (47,73,g47_73),
  (53,59,g53_59),
  (53,61,g53_61),
  (53,67,g53_67),
  (53,71,g53_71),
  (53,73,g53_73),
  (59,61,g59_61),
  (59,67,g59_67),
  (59,71,g59_71),
  (61,67,g61_67),
  (61,71,g61_71),
  (67,71,g67_71)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p0Pass : g3_5p0.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p1Pass : g3_5p1.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p2Pass : g3_5p2.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p3Pass : g3_5p3.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p4Pass : g3_5p4.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p5Pass : g3_5p5.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p6Pass : g3_5p6.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5p7Pass : g3_5p7.all (rowPass 3 5) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_5OK : groupPass (3,5,g3_5) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_5,List.all_append,g3_5p0Pass,g3_5p1Pass,g3_5p2Pass,g3_5p3Pass,g3_5p4Pass,g3_5p5Pass,g3_5p6Pass,g3_5p7Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p0Pass : g3_7p0.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p1Pass : g3_7p1.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p2Pass : g3_7p2.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p3Pass : g3_7p3.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p4Pass : g3_7p4.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p5Pass : g3_7p5.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7p6Pass : g3_7p6.all (rowPass 3 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_7OK : groupPass (3,7,g3_7) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_7,List.all_append,g3_7p0Pass,g3_7p1Pass,g3_7p2Pass,g3_7p3Pass,g3_7p4Pass,g3_7p5Pass,g3_7p6Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p0Pass : g3_11p0.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p1Pass : g3_11p1.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p2Pass : g3_11p2.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p3Pass : g3_11p3.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p4Pass : g3_11p4.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11p5Pass : g3_11p5.all (rowPass 3 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_11OK : groupPass (3,11,g3_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_11,List.all_append,g3_11p0Pass,g3_11p1Pass,g3_11p2Pass,g3_11p3Pass,g3_11p4Pass,g3_11p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p0Pass : g3_13p0.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p1Pass : g3_13p1.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p2Pass : g3_13p2.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p3Pass : g3_13p3.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p4Pass : g3_13p4.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13p5Pass : g3_13p5.all (rowPass 3 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_13OK : groupPass (3,13,g3_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_13,List.all_append,g3_13p0Pass,g3_13p1Pass,g3_13p2Pass,g3_13p3Pass,g3_13p4Pass,g3_13p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p0Pass : g3_17p0.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p1Pass : g3_17p1.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p2Pass : g3_17p2.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p3Pass : g3_17p3.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p4Pass : g3_17p4.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17p5Pass : g3_17p5.all (rowPass 3 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_17OK : groupPass (3,17,g3_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_17,List.all_append,g3_17p0Pass,g3_17p1Pass,g3_17p2Pass,g3_17p3Pass,g3_17p4Pass,g3_17p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p0Pass : g3_19p0.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p1Pass : g3_19p1.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p2Pass : g3_19p2.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p3Pass : g3_19p3.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19p4Pass : g3_19p4.all (rowPass 3 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_19OK : groupPass (3,19,g3_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_19,List.all_append,g3_19p0Pass,g3_19p1Pass,g3_19p2Pass,g3_19p3Pass,g3_19p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p0Pass : g3_23p0.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p1Pass : g3_23p1.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p2Pass : g3_23p2.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p3Pass : g3_23p3.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23p4Pass : g3_23p4.all (rowPass 3 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_23OK : groupPass (3,23,g3_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_23,List.all_append,g3_23p0Pass,g3_23p1Pass,g3_23p2Pass,g3_23p3Pass,g3_23p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p0Pass : g3_29p0.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p1Pass : g3_29p1.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p2Pass : g3_29p2.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p3Pass : g3_29p3.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29p4Pass : g3_29p4.all (rowPass 3 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_29OK : groupPass (3,29,g3_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_29,List.all_append,g3_29p0Pass,g3_29p1Pass,g3_29p2Pass,g3_29p3Pass,g3_29p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p0Pass : g3_31p0.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p1Pass : g3_31p1.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p2Pass : g3_31p2.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31p3Pass : g3_31p3.all (rowPass 3 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_31OK : groupPass (3,31,g3_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_31,List.all_append,g3_31p0Pass,g3_31p1Pass,g3_31p2Pass,g3_31p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p0Pass : g3_37p0.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p1Pass : g3_37p1.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p2Pass : g3_37p2.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37p3Pass : g3_37p3.all (rowPass 3 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_37OK : groupPass (3,37,g3_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_37,List.all_append,g3_37p0Pass,g3_37p1Pass,g3_37p2Pass,g3_37p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p0Pass : g3_41p0.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p1Pass : g3_41p1.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p2Pass : g3_41p2.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41p3Pass : g3_41p3.all (rowPass 3 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_41OK : groupPass (3,41,g3_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_41,List.all_append,g3_41p0Pass,g3_41p1Pass,g3_41p2Pass,g3_41p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p0Pass : g3_43p0.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p1Pass : g3_43p1.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p2Pass : g3_43p2.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43p3Pass : g3_43p3.all (rowPass 3 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_43OK : groupPass (3,43,g3_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_43,List.all_append,g3_43p0Pass,g3_43p1Pass,g3_43p2Pass,g3_43p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p0Pass : g3_47p0.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p1Pass : g3_47p1.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p2Pass : g3_47p2.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47p3Pass : g3_47p3.all (rowPass 3 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_47OK : groupPass (3,47,g3_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_47,List.all_append,g3_47p0Pass,g3_47p1Pass,g3_47p2Pass,g3_47p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p0Pass : g3_53p0.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p1Pass : g3_53p1.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53p2Pass : g3_53p2.all (rowPass 3 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_53OK : groupPass (3,53,g3_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_53,List.all_append,g3_53p0Pass,g3_53p1Pass,g3_53p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p0Pass : g3_59p0.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p1Pass : g3_59p1.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59p2Pass : g3_59p2.all (rowPass 3 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_59OK : groupPass (3,59,g3_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_59,List.all_append,g3_59p0Pass,g3_59p1Pass,g3_59p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p0Pass : g3_61p0.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p1Pass : g3_61p1.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61p2Pass : g3_61p2.all (rowPass 3 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_61OK : groupPass (3,61,g3_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_61,List.all_append,g3_61p0Pass,g3_61p1Pass,g3_61p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p0Pass : g3_67p0.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p1Pass : g3_67p1.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67p2Pass : g3_67p2.all (rowPass 3 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_67OK : groupPass (3,67,g3_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_67,List.all_append,g3_67p0Pass,g3_67p1Pass,g3_67p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p0Pass : g3_71p0.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p1Pass : g3_71p1.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71p2Pass : g3_71p2.all (rowPass 3 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_71OK : groupPass (3,71,g3_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_71,List.all_append,g3_71p0Pass,g3_71p1Pass,g3_71p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p0Pass : g3_73p0.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p1Pass : g3_73p1.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73p2Pass : g3_73p2.all (rowPass 3 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_73OK : groupPass (3,73,g3_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_73,List.all_append,g3_73p0Pass,g3_73p1Pass,g3_73p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79p0Pass : g3_79p0.all (rowPass 3 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79p1Pass : g3_79p1.all (rowPass 3 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_79OK : groupPass (3,79,g3_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_79,List.all_append,g3_79p0Pass,g3_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83p0Pass : g3_83p0.all (rowPass 3 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83p1Pass : g3_83p1.all (rowPass 3 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_83OK : groupPass (3,83,g3_83) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_83,List.all_append,g3_83p0Pass,g3_83p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89p0Pass : g3_89p0.all (rowPass 3 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89p1Pass : g3_89p1.all (rowPass 3 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_89OK : groupPass (3,89,g3_89) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_89,List.all_append,g3_89p0Pass,g3_89p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97p0Pass : g3_97p0.all (rowPass 3 97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97p1Pass : g3_97p1.all (rowPass 3 97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_97OK : groupPass (3,97,g3_97) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_97,List.all_append,g3_97p0Pass,g3_97p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101p0Pass : g3_101p0.all (rowPass 3 101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101p1Pass : g3_101p1.all (rowPass 3 101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_101OK : groupPass (3,101,g3_101) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_101,List.all_append,g3_101p0Pass,g3_101p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103p0Pass : g3_103p0.all (rowPass 3 103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103p1Pass : g3_103p1.all (rowPass 3 103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_103OK : groupPass (3,103,g3_103) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_103,List.all_append,g3_103p0Pass,g3_103p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107p0Pass : g3_107p0.all (rowPass 3 107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107p1Pass : g3_107p1.all (rowPass 3 107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_107OK : groupPass (3,107,g3_107) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_107,List.all_append,g3_107p0Pass,g3_107p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109p0Pass : g3_109p0.all (rowPass 3 109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109p1Pass : g3_109p1.all (rowPass 3 109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_109OK : groupPass (3,109,g3_109) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g3_109,List.all_append,g3_109p0Pass,g3_109p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_113OK : groupPass (3,113,g3_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_127OK : groupPass (3,127,g3_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_131OK : groupPass (3,131,g3_131) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_137OK : groupPass (3,137,g3_137) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_139OK : groupPass (3,139,g3_139) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_149OK : groupPass (3,149,g3_149) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g3_151OK : groupPass (3,151,g3_151) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p0Pass : g5_7p0.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p1Pass : g5_7p1.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p2Pass : g5_7p2.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p3Pass : g5_7p3.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p4Pass : g5_7p4.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7p5Pass : g5_7p5.all (rowPass 5 7) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_7OK : groupPass (5,7,g5_7) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_7,List.all_append,g5_7p0Pass,g5_7p1Pass,g5_7p2Pass,g5_7p3Pass,g5_7p4Pass,g5_7p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p0Pass : g5_11p0.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p1Pass : g5_11p1.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p2Pass : g5_11p2.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p3Pass : g5_11p3.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p4Pass : g5_11p4.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11p5Pass : g5_11p5.all (rowPass 5 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_11OK : groupPass (5,11,g5_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_11,List.all_append,g5_11p0Pass,g5_11p1Pass,g5_11p2Pass,g5_11p3Pass,g5_11p4Pass,g5_11p5Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p0Pass : g5_13p0.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p1Pass : g5_13p1.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p2Pass : g5_13p2.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p3Pass : g5_13p3.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13p4Pass : g5_13p4.all (rowPass 5 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_13OK : groupPass (5,13,g5_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_13,List.all_append,g5_13p0Pass,g5_13p1Pass,g5_13p2Pass,g5_13p3Pass,g5_13p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p0Pass : g5_17p0.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p1Pass : g5_17p1.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p2Pass : g5_17p2.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p3Pass : g5_17p3.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17p4Pass : g5_17p4.all (rowPass 5 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_17OK : groupPass (5,17,g5_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_17,List.all_append,g5_17p0Pass,g5_17p1Pass,g5_17p2Pass,g5_17p3Pass,g5_17p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p0Pass : g5_19p0.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p1Pass : g5_19p1.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p2Pass : g5_19p2.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p3Pass : g5_19p3.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19p4Pass : g5_19p4.all (rowPass 5 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_19OK : groupPass (5,19,g5_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_19,List.all_append,g5_19p0Pass,g5_19p1Pass,g5_19p2Pass,g5_19p3Pass,g5_19p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p0Pass : g5_23p0.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p1Pass : g5_23p1.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p2Pass : g5_23p2.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23p3Pass : g5_23p3.all (rowPass 5 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_23OK : groupPass (5,23,g5_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_23,List.all_append,g5_23p0Pass,g5_23p1Pass,g5_23p2Pass,g5_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p0Pass : g5_29p0.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p1Pass : g5_29p1.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p2Pass : g5_29p2.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29p3Pass : g5_29p3.all (rowPass 5 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_29OK : groupPass (5,29,g5_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_29,List.all_append,g5_29p0Pass,g5_29p1Pass,g5_29p2Pass,g5_29p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p0Pass : g5_31p0.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p1Pass : g5_31p1.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p2Pass : g5_31p2.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31p3Pass : g5_31p3.all (rowPass 5 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_31OK : groupPass (5,31,g5_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_31,List.all_append,g5_31p0Pass,g5_31p1Pass,g5_31p2Pass,g5_31p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p0Pass : g5_37p0.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p1Pass : g5_37p1.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37p2Pass : g5_37p2.all (rowPass 5 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_37OK : groupPass (5,37,g5_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_37,List.all_append,g5_37p0Pass,g5_37p1Pass,g5_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p0Pass : g5_41p0.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p1Pass : g5_41p1.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41p2Pass : g5_41p2.all (rowPass 5 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_41OK : groupPass (5,41,g5_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_41,List.all_append,g5_41p0Pass,g5_41p1Pass,g5_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p0Pass : g5_43p0.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p1Pass : g5_43p1.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43p2Pass : g5_43p2.all (rowPass 5 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_43OK : groupPass (5,43,g5_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_43,List.all_append,g5_43p0Pass,g5_43p1Pass,g5_43p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p0Pass : g5_47p0.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p1Pass : g5_47p1.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47p2Pass : g5_47p2.all (rowPass 5 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_47OK : groupPass (5,47,g5_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_47,List.all_append,g5_47p0Pass,g5_47p1Pass,g5_47p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p0Pass : g5_53p0.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p1Pass : g5_53p1.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53p2Pass : g5_53p2.all (rowPass 5 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_53OK : groupPass (5,53,g5_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_53,List.all_append,g5_53p0Pass,g5_53p1Pass,g5_53p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p0Pass : g5_59p0.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p1Pass : g5_59p1.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59p2Pass : g5_59p2.all (rowPass 5 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_59OK : groupPass (5,59,g5_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_59,List.all_append,g5_59p0Pass,g5_59p1Pass,g5_59p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61p0Pass : g5_61p0.all (rowPass 5 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61p1Pass : g5_61p1.all (rowPass 5 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_61OK : groupPass (5,61,g5_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_61,List.all_append,g5_61p0Pass,g5_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67p0Pass : g5_67p0.all (rowPass 5 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67p1Pass : g5_67p1.all (rowPass 5 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_67OK : groupPass (5,67,g5_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_67,List.all_append,g5_67p0Pass,g5_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71p0Pass : g5_71p0.all (rowPass 5 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71p1Pass : g5_71p1.all (rowPass 5 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_71OK : groupPass (5,71,g5_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_71,List.all_append,g5_71p0Pass,g5_71p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73p0Pass : g5_73p0.all (rowPass 5 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73p1Pass : g5_73p1.all (rowPass 5 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_73OK : groupPass (5,73,g5_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_73,List.all_append,g5_73p0Pass,g5_73p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79p0Pass : g5_79p0.all (rowPass 5 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79p1Pass : g5_79p1.all (rowPass 5 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_79OK : groupPass (5,79,g5_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_79,List.all_append,g5_79p0Pass,g5_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83p0Pass : g5_83p0.all (rowPass 5 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83p1Pass : g5_83p1.all (rowPass 5 83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_83OK : groupPass (5,83,g5_83) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_83,List.all_append,g5_83p0Pass,g5_83p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89p0Pass : g5_89p0.all (rowPass 5 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89p1Pass : g5_89p1.all (rowPass 5 89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_89OK : groupPass (5,89,g5_89) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g5_89,List.all_append,g5_89p0Pass,g5_89p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_97OK : groupPass (5,97,g5_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_101OK : groupPass (5,101,g5_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_103OK : groupPass (5,103,g5_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_107OK : groupPass (5,107,g5_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_109OK : groupPass (5,109,g5_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_113OK : groupPass (5,113,g5_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_127OK : groupPass (5,127,g5_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_131OK : groupPass (5,131,g5_131) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g5_137OK : groupPass (5,137,g5_137) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p0Pass : g7_11p0.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p1Pass : g7_11p1.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p2Pass : g7_11p2.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p3Pass : g7_11p3.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11p4Pass : g7_11p4.all (rowPass 7 11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_11OK : groupPass (7,11,g7_11) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_11,List.all_append,g7_11p0Pass,g7_11p1Pass,g7_11p2Pass,g7_11p3Pass,g7_11p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p0Pass : g7_13p0.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p1Pass : g7_13p1.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p2Pass : g7_13p2.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p3Pass : g7_13p3.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13p4Pass : g7_13p4.all (rowPass 7 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_13OK : groupPass (7,13,g7_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_13,List.all_append,g7_13p0Pass,g7_13p1Pass,g7_13p2Pass,g7_13p3Pass,g7_13p4Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p0Pass : g7_17p0.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p1Pass : g7_17p1.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p2Pass : g7_17p2.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17p3Pass : g7_17p3.all (rowPass 7 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_17OK : groupPass (7,17,g7_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_17,List.all_append,g7_17p0Pass,g7_17p1Pass,g7_17p2Pass,g7_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p0Pass : g7_19p0.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p1Pass : g7_19p1.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p2Pass : g7_19p2.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19p3Pass : g7_19p3.all (rowPass 7 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_19OK : groupPass (7,19,g7_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_19,List.all_append,g7_19p0Pass,g7_19p1Pass,g7_19p2Pass,g7_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p0Pass : g7_23p0.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p1Pass : g7_23p1.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p2Pass : g7_23p2.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23p3Pass : g7_23p3.all (rowPass 7 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_23OK : groupPass (7,23,g7_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_23,List.all_append,g7_23p0Pass,g7_23p1Pass,g7_23p2Pass,g7_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p0Pass : g7_29p0.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p1Pass : g7_29p1.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p2Pass : g7_29p2.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29p3Pass : g7_29p3.all (rowPass 7 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_29OK : groupPass (7,29,g7_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_29,List.all_append,g7_29p0Pass,g7_29p1Pass,g7_29p2Pass,g7_29p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p0Pass : g7_31p0.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p1Pass : g7_31p1.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31p2Pass : g7_31p2.all (rowPass 7 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_31OK : groupPass (7,31,g7_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_31,List.all_append,g7_31p0Pass,g7_31p1Pass,g7_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p0Pass : g7_37p0.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p1Pass : g7_37p1.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37p2Pass : g7_37p2.all (rowPass 7 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_37OK : groupPass (7,37,g7_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_37,List.all_append,g7_37p0Pass,g7_37p1Pass,g7_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p0Pass : g7_41p0.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p1Pass : g7_41p1.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41p2Pass : g7_41p2.all (rowPass 7 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_41OK : groupPass (7,41,g7_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_41,List.all_append,g7_41p0Pass,g7_41p1Pass,g7_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p0Pass : g7_43p0.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p1Pass : g7_43p1.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43p2Pass : g7_43p2.all (rowPass 7 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_43OK : groupPass (7,43,g7_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_43,List.all_append,g7_43p0Pass,g7_43p1Pass,g7_43p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p0Pass : g7_47p0.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p1Pass : g7_47p1.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47p2Pass : g7_47p2.all (rowPass 7 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_47OK : groupPass (7,47,g7_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_47,List.all_append,g7_47p0Pass,g7_47p1Pass,g7_47p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53p0Pass : g7_53p0.all (rowPass 7 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53p1Pass : g7_53p1.all (rowPass 7 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_53OK : groupPass (7,53,g7_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_53,List.all_append,g7_53p0Pass,g7_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59p0Pass : g7_59p0.all (rowPass 7 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59p1Pass : g7_59p1.all (rowPass 7 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_59OK : groupPass (7,59,g7_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_59,List.all_append,g7_59p0Pass,g7_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61p0Pass : g7_61p0.all (rowPass 7 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61p1Pass : g7_61p1.all (rowPass 7 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_61OK : groupPass (7,61,g7_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_61,List.all_append,g7_61p0Pass,g7_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67p0Pass : g7_67p0.all (rowPass 7 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67p1Pass : g7_67p1.all (rowPass 7 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_67OK : groupPass (7,67,g7_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_67,List.all_append,g7_67p0Pass,g7_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71p0Pass : g7_71p0.all (rowPass 7 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71p1Pass : g7_71p1.all (rowPass 7 71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_71OK : groupPass (7,71,g7_71) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_71,List.all_append,g7_71p0Pass,g7_71p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73p0Pass : g7_73p0.all (rowPass 7 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73p1Pass : g7_73p1.all (rowPass 7 73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_73OK : groupPass (7,73,g7_73) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_73,List.all_append,g7_73p0Pass,g7_73p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79p0Pass : g7_79p0.all (rowPass 7 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79p1Pass : g7_79p1.all (rowPass 7 79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_79OK : groupPass (7,79,g7_79) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g7_79,List.all_append,g7_79p0Pass,g7_79p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_83OK : groupPass (7,83,g7_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_89OK : groupPass (7,89,g7_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_97OK : groupPass (7,97,g7_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_101OK : groupPass (7,101,g7_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_103OK : groupPass (7,103,g7_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_107OK : groupPass (7,107,g7_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_109OK : groupPass (7,109,g7_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_113OK : groupPass (7,113,g7_113) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g7_127OK : groupPass (7,127,g7_127) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p0Pass : g11_13p0.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p1Pass : g11_13p1.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p2Pass : g11_13p2.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13p3Pass : g11_13p3.all (rowPass 11 13) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_13OK : groupPass (11,13,g11_13) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_13,List.all_append,g11_13p0Pass,g11_13p1Pass,g11_13p2Pass,g11_13p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p0Pass : g11_17p0.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p1Pass : g11_17p1.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p2Pass : g11_17p2.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17p3Pass : g11_17p3.all (rowPass 11 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_17OK : groupPass (11,17,g11_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_17,List.all_append,g11_17p0Pass,g11_17p1Pass,g11_17p2Pass,g11_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p0Pass : g11_19p0.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p1Pass : g11_19p1.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p2Pass : g11_19p2.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19p3Pass : g11_19p3.all (rowPass 11 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_19OK : groupPass (11,19,g11_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_19,List.all_append,g11_19p0Pass,g11_19p1Pass,g11_19p2Pass,g11_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p0Pass : g11_23p0.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p1Pass : g11_23p1.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p2Pass : g11_23p2.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23p3Pass : g11_23p3.all (rowPass 11 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_23OK : groupPass (11,23,g11_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_23,List.all_append,g11_23p0Pass,g11_23p1Pass,g11_23p2Pass,g11_23p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p0Pass : g11_29p0.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p1Pass : g11_29p1.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29p2Pass : g11_29p2.all (rowPass 11 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_29OK : groupPass (11,29,g11_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_29,List.all_append,g11_29p0Pass,g11_29p1Pass,g11_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p0Pass : g11_31p0.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p1Pass : g11_31p1.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31p2Pass : g11_31p2.all (rowPass 11 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_31OK : groupPass (11,31,g11_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_31,List.all_append,g11_31p0Pass,g11_31p1Pass,g11_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p0Pass : g11_37p0.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p1Pass : g11_37p1.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37p2Pass : g11_37p2.all (rowPass 11 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_37OK : groupPass (11,37,g11_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_37,List.all_append,g11_37p0Pass,g11_37p1Pass,g11_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p0Pass : g11_41p0.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p1Pass : g11_41p1.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41p2Pass : g11_41p2.all (rowPass 11 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_41OK : groupPass (11,41,g11_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_41,List.all_append,g11_41p0Pass,g11_41p1Pass,g11_41p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43p0Pass : g11_43p0.all (rowPass 11 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43p1Pass : g11_43p1.all (rowPass 11 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_43OK : groupPass (11,43,g11_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_43,List.all_append,g11_43p0Pass,g11_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47p0Pass : g11_47p0.all (rowPass 11 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47p1Pass : g11_47p1.all (rowPass 11 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_47OK : groupPass (11,47,g11_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_47,List.all_append,g11_47p0Pass,g11_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53p0Pass : g11_53p0.all (rowPass 11 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53p1Pass : g11_53p1.all (rowPass 11 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_53OK : groupPass (11,53,g11_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_53,List.all_append,g11_53p0Pass,g11_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59p0Pass : g11_59p0.all (rowPass 11 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59p1Pass : g11_59p1.all (rowPass 11 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_59OK : groupPass (11,59,g11_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_59,List.all_append,g11_59p0Pass,g11_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61p0Pass : g11_61p0.all (rowPass 11 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61p1Pass : g11_61p1.all (rowPass 11 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_61OK : groupPass (11,61,g11_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_61,List.all_append,g11_61p0Pass,g11_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67p0Pass : g11_67p0.all (rowPass 11 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67p1Pass : g11_67p1.all (rowPass 11 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_67OK : groupPass (11,67,g11_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g11_67,List.all_append,g11_67p0Pass,g11_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_71OK : groupPass (11,71,g11_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_73OK : groupPass (11,73,g11_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_79OK : groupPass (11,79,g11_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_83OK : groupPass (11,83,g11_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_89OK : groupPass (11,89,g11_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_97OK : groupPass (11,97,g11_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_101OK : groupPass (11,101,g11_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_103OK : groupPass (11,103,g11_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_107OK : groupPass (11,107,g11_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g11_109OK : groupPass (11,109,g11_109) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p0Pass : g13_17p0.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p1Pass : g13_17p1.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p2Pass : g13_17p2.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17p3Pass : g13_17p3.all (rowPass 13 17) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_17OK : groupPass (13,17,g13_17) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_17,List.all_append,g13_17p0Pass,g13_17p1Pass,g13_17p2Pass,g13_17p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p0Pass : g13_19p0.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p1Pass : g13_19p1.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p2Pass : g13_19p2.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19p3Pass : g13_19p3.all (rowPass 13 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_19OK : groupPass (13,19,g13_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_19,List.all_append,g13_19p0Pass,g13_19p1Pass,g13_19p2Pass,g13_19p3Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p0Pass : g13_23p0.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p1Pass : g13_23p1.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23p2Pass : g13_23p2.all (rowPass 13 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_23OK : groupPass (13,23,g13_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_23,List.all_append,g13_23p0Pass,g13_23p1Pass,g13_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p0Pass : g13_29p0.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p1Pass : g13_29p1.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29p2Pass : g13_29p2.all (rowPass 13 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_29OK : groupPass (13,29,g13_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_29,List.all_append,g13_29p0Pass,g13_29p1Pass,g13_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p0Pass : g13_31p0.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p1Pass : g13_31p1.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31p2Pass : g13_31p2.all (rowPass 13 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_31OK : groupPass (13,31,g13_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_31,List.all_append,g13_31p0Pass,g13_31p1Pass,g13_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p0Pass : g13_37p0.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p1Pass : g13_37p1.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37p2Pass : g13_37p2.all (rowPass 13 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_37OK : groupPass (13,37,g13_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_37,List.all_append,g13_37p0Pass,g13_37p1Pass,g13_37p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41p0Pass : g13_41p0.all (rowPass 13 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41p1Pass : g13_41p1.all (rowPass 13 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_41OK : groupPass (13,41,g13_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_41,List.all_append,g13_41p0Pass,g13_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43p0Pass : g13_43p0.all (rowPass 13 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43p1Pass : g13_43p1.all (rowPass 13 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_43OK : groupPass (13,43,g13_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_43,List.all_append,g13_43p0Pass,g13_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47p0Pass : g13_47p0.all (rowPass 13 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47p1Pass : g13_47p1.all (rowPass 13 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_47OK : groupPass (13,47,g13_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_47,List.all_append,g13_47p0Pass,g13_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53p0Pass : g13_53p0.all (rowPass 13 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53p1Pass : g13_53p1.all (rowPass 13 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_53OK : groupPass (13,53,g13_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_53,List.all_append,g13_53p0Pass,g13_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59p0Pass : g13_59p0.all (rowPass 13 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59p1Pass : g13_59p1.all (rowPass 13 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_59OK : groupPass (13,59,g13_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_59,List.all_append,g13_59p0Pass,g13_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61p0Pass : g13_61p0.all (rowPass 13 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61p1Pass : g13_61p1.all (rowPass 13 61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_61OK : groupPass (13,61,g13_61) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_61,List.all_append,g13_61p0Pass,g13_61p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67p0Pass : g13_67p0.all (rowPass 13 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67p1Pass : g13_67p1.all (rowPass 13 67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_67OK : groupPass (13,67,g13_67) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g13_67,List.all_append,g13_67p0Pass,g13_67p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_71OK : groupPass (13,71,g13_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_73OK : groupPass (13,73,g13_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_79OK : groupPass (13,79,g13_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_83OK : groupPass (13,83,g13_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_89OK : groupPass (13,89,g13_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_97OK : groupPass (13,97,g13_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_101OK : groupPass (13,101,g13_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_103OK : groupPass (13,103,g13_103) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g13_107OK : groupPass (13,107,g13_107) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p0Pass : g17_19p0.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p1Pass : g17_19p1.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19p2Pass : g17_19p2.all (rowPass 17 19) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_19OK : groupPass (17,19,g17_19) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_19,List.all_append,g17_19p0Pass,g17_19p1Pass,g17_19p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p0Pass : g17_23p0.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p1Pass : g17_23p1.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23p2Pass : g17_23p2.all (rowPass 17 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_23OK : groupPass (17,23,g17_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_23,List.all_append,g17_23p0Pass,g17_23p1Pass,g17_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p0Pass : g17_29p0.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p1Pass : g17_29p1.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29p2Pass : g17_29p2.all (rowPass 17 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_29OK : groupPass (17,29,g17_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_29,List.all_append,g17_29p0Pass,g17_29p1Pass,g17_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p0Pass : g17_31p0.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p1Pass : g17_31p1.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31p2Pass : g17_31p2.all (rowPass 17 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_31OK : groupPass (17,31,g17_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_31,List.all_append,g17_31p0Pass,g17_31p1Pass,g17_31p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37p0Pass : g17_37p0.all (rowPass 17 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37p1Pass : g17_37p1.all (rowPass 17 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_37OK : groupPass (17,37,g17_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_37,List.all_append,g17_37p0Pass,g17_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41p0Pass : g17_41p0.all (rowPass 17 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41p1Pass : g17_41p1.all (rowPass 17 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_41OK : groupPass (17,41,g17_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_41,List.all_append,g17_41p0Pass,g17_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43p0Pass : g17_43p0.all (rowPass 17 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43p1Pass : g17_43p1.all (rowPass 17 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_43OK : groupPass (17,43,g17_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_43,List.all_append,g17_43p0Pass,g17_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47p0Pass : g17_47p0.all (rowPass 17 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47p1Pass : g17_47p1.all (rowPass 17 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_47OK : groupPass (17,47,g17_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_47,List.all_append,g17_47p0Pass,g17_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53p0Pass : g17_53p0.all (rowPass 17 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53p1Pass : g17_53p1.all (rowPass 17 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_53OK : groupPass (17,53,g17_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_53,List.all_append,g17_53p0Pass,g17_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59p0Pass : g17_59p0.all (rowPass 17 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59p1Pass : g17_59p1.all (rowPass 17 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_59OK : groupPass (17,59,g17_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g17_59,List.all_append,g17_59p0Pass,g17_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_61OK : groupPass (17,61,g17_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_67OK : groupPass (17,67,g17_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_71OK : groupPass (17,71,g17_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_73OK : groupPass (17,73,g17_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_79OK : groupPass (17,79,g17_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_83OK : groupPass (17,83,g17_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_89OK : groupPass (17,89,g17_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_97OK : groupPass (17,97,g17_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g17_101OK : groupPass (17,101,g17_101) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p0Pass : g19_23p0.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p1Pass : g19_23p1.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23p2Pass : g19_23p2.all (rowPass 19 23) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_23OK : groupPass (19,23,g19_23) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_23,List.all_append,g19_23p0Pass,g19_23p1Pass,g19_23p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p0Pass : g19_29p0.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p1Pass : g19_29p1.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29p2Pass : g19_29p2.all (rowPass 19 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_29OK : groupPass (19,29,g19_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_29,List.all_append,g19_29p0Pass,g19_29p1Pass,g19_29p2Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31p0Pass : g19_31p0.all (rowPass 19 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31p1Pass : g19_31p1.all (rowPass 19 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_31OK : groupPass (19,31,g19_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_31,List.all_append,g19_31p0Pass,g19_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37p0Pass : g19_37p0.all (rowPass 19 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37p1Pass : g19_37p1.all (rowPass 19 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_37OK : groupPass (19,37,g19_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_37,List.all_append,g19_37p0Pass,g19_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41p0Pass : g19_41p0.all (rowPass 19 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41p1Pass : g19_41p1.all (rowPass 19 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_41OK : groupPass (19,41,g19_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_41,List.all_append,g19_41p0Pass,g19_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43p0Pass : g19_43p0.all (rowPass 19 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43p1Pass : g19_43p1.all (rowPass 19 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_43OK : groupPass (19,43,g19_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_43,List.all_append,g19_43p0Pass,g19_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47p0Pass : g19_47p0.all (rowPass 19 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47p1Pass : g19_47p1.all (rowPass 19 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_47OK : groupPass (19,47,g19_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_47,List.all_append,g19_47p0Pass,g19_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53p0Pass : g19_53p0.all (rowPass 19 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53p1Pass : g19_53p1.all (rowPass 19 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_53OK : groupPass (19,53,g19_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_53,List.all_append,g19_53p0Pass,g19_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59p0Pass : g19_59p0.all (rowPass 19 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59p1Pass : g19_59p1.all (rowPass 19 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_59OK : groupPass (19,59,g19_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g19_59,List.all_append,g19_59p0Pass,g19_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_61OK : groupPass (19,61,g19_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_67OK : groupPass (19,67,g19_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_71OK : groupPass (19,71,g19_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_73OK : groupPass (19,73,g19_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_79OK : groupPass (19,79,g19_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_83OK : groupPass (19,83,g19_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_89OK : groupPass (19,89,g19_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g19_97OK : groupPass (19,97,g19_97) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29p0Pass : g23_29p0.all (rowPass 23 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29p1Pass : g23_29p1.all (rowPass 23 29) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_29OK : groupPass (23,29,g23_29) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_29,List.all_append,g23_29p0Pass,g23_29p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31p0Pass : g23_31p0.all (rowPass 23 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31p1Pass : g23_31p1.all (rowPass 23 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_31OK : groupPass (23,31,g23_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_31,List.all_append,g23_31p0Pass,g23_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37p0Pass : g23_37p0.all (rowPass 23 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37p1Pass : g23_37p1.all (rowPass 23 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_37OK : groupPass (23,37,g23_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_37,List.all_append,g23_37p0Pass,g23_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41p0Pass : g23_41p0.all (rowPass 23 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41p1Pass : g23_41p1.all (rowPass 23 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_41OK : groupPass (23,41,g23_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_41,List.all_append,g23_41p0Pass,g23_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43p0Pass : g23_43p0.all (rowPass 23 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43p1Pass : g23_43p1.all (rowPass 23 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_43OK : groupPass (23,43,g23_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_43,List.all_append,g23_43p0Pass,g23_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47p0Pass : g23_47p0.all (rowPass 23 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47p1Pass : g23_47p1.all (rowPass 23 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_47OK : groupPass (23,47,g23_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_47,List.all_append,g23_47p0Pass,g23_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53p0Pass : g23_53p0.all (rowPass 23 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53p1Pass : g23_53p1.all (rowPass 23 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_53OK : groupPass (23,53,g23_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_53,List.all_append,g23_53p0Pass,g23_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59p0Pass : g23_59p0.all (rowPass 23 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59p1Pass : g23_59p1.all (rowPass 23 59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_59OK : groupPass (23,59,g23_59) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g23_59,List.all_append,g23_59p0Pass,g23_59p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_61OK : groupPass (23,61,g23_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_67OK : groupPass (23,67,g23_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_71OK : groupPass (23,71,g23_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_73OK : groupPass (23,73,g23_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_79OK : groupPass (23,79,g23_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_83OK : groupPass (23,83,g23_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g23_89OK : groupPass (23,89,g23_89) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31p0Pass : g29_31p0.all (rowPass 29 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31p1Pass : g29_31p1.all (rowPass 29 31) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_31OK : groupPass (29,31,g29_31) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_31,List.all_append,g29_31p0Pass,g29_31p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37p0Pass : g29_37p0.all (rowPass 29 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37p1Pass : g29_37p1.all (rowPass 29 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_37OK : groupPass (29,37,g29_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_37,List.all_append,g29_37p0Pass,g29_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41p0Pass : g29_41p0.all (rowPass 29 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41p1Pass : g29_41p1.all (rowPass 29 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_41OK : groupPass (29,41,g29_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_41,List.all_append,g29_41p0Pass,g29_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43p0Pass : g29_43p0.all (rowPass 29 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43p1Pass : g29_43p1.all (rowPass 29 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_43OK : groupPass (29,43,g29_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_43,List.all_append,g29_43p0Pass,g29_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47p0Pass : g29_47p0.all (rowPass 29 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47p1Pass : g29_47p1.all (rowPass 29 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_47OK : groupPass (29,47,g29_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_47,List.all_append,g29_47p0Pass,g29_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53p0Pass : g29_53p0.all (rowPass 29 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53p1Pass : g29_53p1.all (rowPass 29 53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_53OK : groupPass (29,53,g29_53) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g29_53,List.all_append,g29_53p0Pass,g29_53p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_59OK : groupPass (29,59,g29_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_61OK : groupPass (29,61,g29_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_67OK : groupPass (29,67,g29_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_71OK : groupPass (29,71,g29_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_73OK : groupPass (29,73,g29_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_79OK : groupPass (29,79,g29_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g29_83OK : groupPass (29,83,g29_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37p0Pass : g31_37p0.all (rowPass 31 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37p1Pass : g31_37p1.all (rowPass 31 37) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_37OK : groupPass (31,37,g31_37) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_37,List.all_append,g31_37p0Pass,g31_37p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41p0Pass : g31_41p0.all (rowPass 31 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41p1Pass : g31_41p1.all (rowPass 31 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_41OK : groupPass (31,41,g31_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_41,List.all_append,g31_41p0Pass,g31_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43p0Pass : g31_43p0.all (rowPass 31 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43p1Pass : g31_43p1.all (rowPass 31 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_43OK : groupPass (31,43,g31_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_43,List.all_append,g31_43p0Pass,g31_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47p0Pass : g31_47p0.all (rowPass 31 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47p1Pass : g31_47p1.all (rowPass 31 47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_47OK : groupPass (31,47,g31_47) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g31_47,List.all_append,g31_47p0Pass,g31_47p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_53OK : groupPass (31,53,g31_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_59OK : groupPass (31,59,g31_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_61OK : groupPass (31,61,g31_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_67OK : groupPass (31,67,g31_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_71OK : groupPass (31,71,g31_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_73OK : groupPass (31,73,g31_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_79OK : groupPass (31,79,g31_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g31_83OK : groupPass (31,83,g31_83) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41p0Pass : g37_41p0.all (rowPass 37 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41p1Pass : g37_41p1.all (rowPass 37 41) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_41OK : groupPass (37,41,g37_41) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g37_41,List.all_append,g37_41p0Pass,g37_41p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43p0Pass : g37_43p0.all (rowPass 37 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43p1Pass : g37_43p1.all (rowPass 37 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_43OK : groupPass (37,43,g37_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g37_43,List.all_append,g37_43p0Pass,g37_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_47OK : groupPass (37,47,g37_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_53OK : groupPass (37,53,g37_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_59OK : groupPass (37,59,g37_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_61OK : groupPass (37,61,g37_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_67OK : groupPass (37,67,g37_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_71OK : groupPass (37,71,g37_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_73OK : groupPass (37,73,g37_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g37_79OK : groupPass (37,79,g37_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43p0Pass : g41_43p0.all (rowPass 41 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43p1Pass : g41_43p1.all (rowPass 41 43) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_43OK : groupPass (41,43,g41_43) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simp only [g41_43,List.all_append,g41_43p0Pass,g41_43p1Pass,Bool.true_and]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_47OK : groupPass (41,47,g41_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_53OK : groupPass (41,53,g41_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_59OK : groupPass (41,59,g41_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_61OK : groupPass (41,61,g41_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_67OK : groupPass (41,67,g41_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_71OK : groupPass (41,71,g41_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_73OK : groupPass (41,73,g41_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g41_79OK : groupPass (41,79,g41_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_47OK : groupPass (43,47,g43_47) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_53OK : groupPass (43,53,g43_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_59OK : groupPass (43,59,g43_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_61OK : groupPass (43,61,g43_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_67OK : groupPass (43,67,g43_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_71OK : groupPass (43,71,g43_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_73OK : groupPass (43,73,g43_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g43_79OK : groupPass (43,79,g43_79) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_53OK : groupPass (47,53,g47_53) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_59OK : groupPass (47,59,g47_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_61OK : groupPass (47,61,g47_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_67OK : groupPass (47,67,g47_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_71OK : groupPass (47,71,g47_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g47_73OK : groupPass (47,73,g47_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_59OK : groupPass (53,59,g53_59) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_61OK : groupPass (53,61,g53_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_67OK : groupPass (53,67,g53_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_71OK : groupPass (53,71,g53_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g53_73OK : groupPass (53,73,g53_73) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_61OK : groupPass (59,61,g59_61) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_67OK : groupPass (59,67,g59_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g59_71OK : groupPass (59,71,g59_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g61_67OK : groupPass (61,67,g61_67) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g61_71OK : groupPass (61,71,g61_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem g67_71OK : groupPass (67,71,g67_71) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem allPrefixes :
    entries.map (fun g => (g.1,g.2.1)) = leftPairs := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
private theorem checkedEntries : entries.all groupPass = true := by
  simp only [entries,List.all_cons,List.all_nil,Bool.true_and,g3_5OK,g3_7OK,g3_11OK,g3_13OK,g3_17OK,g3_19OK,g3_23OK,g3_29OK,g3_31OK,g3_37OK,g3_41OK,g3_43OK,g3_47OK,g3_53OK,g3_59OK,g3_61OK,g3_67OK,g3_71OK,g3_73OK,g3_79OK,g3_83OK,g3_89OK,g3_97OK,g3_101OK,g3_103OK,g3_107OK,g3_109OK,g3_113OK,g3_127OK,g3_131OK,g3_137OK,g3_139OK,g3_149OK,g3_151OK,g5_7OK,g5_11OK,g5_13OK,g5_17OK,g5_19OK,g5_23OK,g5_29OK,g5_31OK,g5_37OK,g5_41OK,g5_43OK,g5_47OK,g5_53OK,g5_59OK,g5_61OK,g5_67OK,g5_71OK,g5_73OK,g5_79OK,g5_83OK,g5_89OK,g5_97OK,g5_101OK,g5_103OK,g5_107OK,g5_109OK,g5_113OK,g5_127OK,g5_131OK,g5_137OK,g7_11OK,g7_13OK,g7_17OK,g7_19OK,g7_23OK,g7_29OK,g7_31OK,g7_37OK,g7_41OK,g7_43OK,g7_47OK,g7_53OK,g7_59OK,g7_61OK,g7_67OK,g7_71OK,g7_73OK,g7_79OK,g7_83OK,g7_89OK,g7_97OK,g7_101OK,g7_103OK,g7_107OK,g7_109OK,g7_113OK,g7_127OK,g11_13OK,g11_17OK,g11_19OK,g11_23OK,g11_29OK,g11_31OK,g11_37OK,g11_41OK,g11_43OK,g11_47OK,g11_53OK,g11_59OK,g11_61OK,g11_67OK,g11_71OK,g11_73OK,g11_79OK,g11_83OK,g11_89OK,g11_97OK,g11_101OK,g11_103OK,g11_107OK,g11_109OK,g13_17OK,g13_19OK,g13_23OK,g13_29OK,g13_31OK,g13_37OK,g13_41OK,g13_43OK,g13_47OK,g13_53OK,g13_59OK,g13_61OK,g13_67OK,g13_71OK,g13_73OK,g13_79OK,g13_83OK,g13_89OK,g13_97OK,g13_101OK,g13_103OK,g13_107OK,g17_19OK,g17_23OK,g17_29OK,g17_31OK,g17_37OK,g17_41OK,g17_43OK,g17_47OK,g17_53OK,g17_59OK,g17_61OK,g17_67OK,g17_71OK,g17_73OK,g17_79OK,g17_83OK,g17_89OK,g17_97OK,g17_101OK,g19_23OK,g19_29OK,g19_31OK,g19_37OK,g19_41OK,g19_43OK,g19_47OK,g19_53OK,g19_59OK,g19_61OK,g19_67OK,g19_71OK,g19_73OK,g19_79OK,g19_83OK,g19_89OK,g19_97OK,g23_29OK,g23_31OK,g23_37OK,g23_41OK,g23_43OK,g23_47OK,g23_53OK,g23_59OK,g23_61OK,g23_67OK,g23_71OK,g23_73OK,g23_79OK,g23_83OK,g23_89OK,g29_31OK,g29_37OK,g29_41OK,g29_43OK,g29_47OK,g29_53OK,g29_59OK,g29_61OK,g29_67OK,g29_71OK,g29_73OK,g29_79OK,g29_83OK,g31_37OK,g31_41OK,g31_43OK,g31_47OK,g31_53OK,g31_59OK,g31_61OK,g31_67OK,g31_71OK,g31_73OK,g31_79OK,g31_83OK,g37_41OK,g37_43OK,g37_47OK,g37_53OK,g37_59OK,g37_61OK,g37_67OK,g37_71OK,g37_73OK,g37_79OK,g41_43OK,g41_47OK,g41_53OK,g41_59OK,g41_61OK,g41_67OK,g41_71OK,g41_73OK,g41_79OK,g43_47OK,g43_53OK,g43_59OK,g43_61OK,g43_67OK,g43_71OK,g43_73OK,g43_79OK,g47_53OK,g47_59OK,g47_61OK,g47_67OK,g47_71OK,g47_73OK,g53_59OK,g53_61OK,g53_67OK,g53_71OK,g53_73OK,g59_61OK,g59_67OK,g59_71OK,g61_67OK,g61_71OK,g67_71OK]
private theorem allTriples {a b c r q : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (rp : r.Prime) (qp : q.Prime) (lo : 3≤a) (ab : a<b) (bc : b<c) (cr : c<r) (rq : r<q)
    (bound : a*b*c*r*q≤2000000000) :
    ∃ d e t : ℕ, d*e=2*(a*b*c*r*q) ∧ 2≤t ∧ t≤229 ∧ t<d+e ∧ t∣d+e := by
  have b5 : 5≤b := by
    by_contra! h; have hb : b=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (hb ▸ pb)
  have c7 : 7≤c := by
    by_contra! h; have hc : c=6 := by omega
    exact (by decide : ¬Nat.Prime 6) (hc ▸ pc)
  have abc0 : 0<a*b*c := by positivity
  have ab15 : 15≤a*b := Nat.mul_le_mul lo b5
  have bcube : a*b*c^3≤2000000000 := by
    have hrq := Nat.mul_le_mul (Nat.le_of_lt cr) (Nat.le_of_lt (lt_trans cr rq))
    have h := Nat.mul_le_mul_left (a*b*c) hrq
    nlinarith only [h,bound]
  have bquart : a*b^4≤2000000000 := by
    have hb := Nat.pow_le_pow_left (Nat.le_of_lt bc) 3
    have he := Nat.mul_le_mul_left (a*b) hb
    nlinarith only [he,bcube]
  have cmax : c<512 := by
    by_contra! hh
    have big := Nat.mul_le_mul ab15 (Nat.pow_le_pow_left hh 3)
    omega
  have amem := prime_mem lo (by omega : a<512) pa
  have bmem := prime_mem (by omega : 3≤b) (by omega : b<512) pb
  have cmem : c ∈ rightPrimes a b := List.mem_filter.mpr
    ⟨prime_mem (by omega) cmax pc,decide_eq_true ⟨bc,bcube⟩⟩
  have pairmem : (a,b) ∈ leftPairs := by
    apply List.mem_flatMap.mpr
    refine ⟨a,amem,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bmem,?_⟩,rfl⟩⟩
    simp [ab,bquart,List.isEmpty_iff,show rightPrimes a b ≠ [] by
      intro e; rw [e] at cmem; exact List.not_mem_nil cmem]
  rw [← allPrefixes] at pairmem
  obtain ⟨⟨u,v,rows⟩,hg,eq⟩ := List.mem_map.mp pairmem
  change (u,v)=(a,b) at eq
  cases eq
  have hh := List.all_eq_true.mp checkedEntries _ hg
  obtain ⟨cs,certs⟩ := Bool.and_eq_true_iff.mp hh
  have cov : rows.map Prod.fst=rightPrimes a b := eq_of_beq cs
  rw [← cov] at cmem
  obtain ⟨⟨w,sel,xs⟩,hr,heq⟩ := List.mem_map.mp cmem
  change w=c at heq
  subst w
  have checked : tripleCheck a b c sel xs = true := List.all_eq_true.mp certs _ hr
  have low := Nat.mul_le_mul (Nat.mul_le_mul ab15 c7)
    (Nat.mul_le_mul (show 8≤r by omega) (show 9≤q by omega))
  have size : 229^2 < 4*(2*(a*b*c*r*q)) := by nlinarith only [low]
  exact triple_sound rp qp cr rq abc0 bound size checked

theorem solve : type_of% @OMA.S_oeis_a128276.main := by
  apply A128276Factorization.main
  · intro r q rp qp hr hq bound
    have h := allTriples (a:=3) (b:=5) (c:=7) (by decide) (by decide) (by decide)
      rp qp (by decide) (by decide) (by decide) hr hq bound
    rw [show 2*(3*5*7*r*q)=210*r*q by ring] at h
    exact h
  · intro a b c r q pa pb pc pr pq ha hab hbc hcr hrq _ bound
    exact allTriples pa pb pc pr pq ha hab hbc hcr hrq bound

end ThreePrimeSieve

theorem OMA.solution : type_of% @OMA.S_oeis_a128276.main := ThreePrimeSieve.solve
