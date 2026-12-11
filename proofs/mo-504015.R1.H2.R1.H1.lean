import OMAReductions.R_mo_504015_R1_H2_R1

namespace PrimitiveWindow504015

private def extendExp (e d : ℕ) : ℕ := 2*e+d
private def extendMod (a m r d : ℕ) : ℕ := (r*r*a^d)%m

private theorem from_mod_bit {a m e r : ℕ} (h : a^e%m = r) (d : ℕ) :
    a^(extendExp e d)%m = extendMod a m r d := by
  have hr : a^e ≡ r [MOD m] := by
    change a^e%m = r%m
    rw [← h, Nat.mod_mod]
  have he : a^(extendExp e d) = a^e*a^e*a^d := by
    rw [extendExp, two_mul, pow_add, pow_add]
  rw [he]
  exact (hr.mul hr).mul_right _

private def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e => extendMod a m (modPower a m fuel (e/2)) (e%2)

private theorem modPower_spec (a m fuel e : ℕ) (h : e < 2^fuel) :
    modPower a m fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hmod := from_mod_bit (ih _ hhalf).symm (e%2)
    rw [show extendExp (e/2) (e%2) = e by unfold extendExp; omega] at hmod
    exact hmod.symm




private def factorProduct (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun (q,e) => q ^ e).prod

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hpr : ∀ r ∈ fs.map Prod.fst, r.Prime) (hd : q ∣ factorProduct fs) :
    q ∈ fs.map Prod.fst := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons pair rs ih =>
    obtain ⟨r,e⟩ := pair
    change q ∣ r^e * factorProduct rs at hd
    change q ∈ r :: rs.map Prod.fst
    rcases hq.dvd_mul.mp hd with h | h
    · have eq : q = r := Nat.prime_eq_prime_of_dvd_pow hq (hpr r List.mem_cons_self) h
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hpr s (List.mem_cons_of_mem _ hs)) h)

private theorem fromPratt {p a : ℕ} {fs : List (ℕ × ℕ)} (hp : 1 < p)
    (hfs : factorProduct fs = p-1) (bound : p-1 < 2^13) (ha : modPower a p 13 (p-1) = 1)
    (hpr : ∀ q ∈ fs.map Prod.fst, q.Prime ∧ modPower a p 13 ((p-1)/q) ≠ 1) : p.Prime := by
  have one : 1 % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [modPower_spec _ _ _ _ bound] at ha
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (a^(p-1)) 1 p).mpr (ha.trans one.symm)
  · intro q hq hd heq
    have hmem : q ∈ fs.map Prod.fst :=
      prime_mem_of_dvd_prod hq (fun r hr => (hpr r hr).1) (hfs.symm ▸ hd)
    have hne := (hpr q hmem).2
    have hbound : (p-1)/q < 2^13 := (Nat.div_le_self _ _).trans_lt bound
    rw [modPower_spec _ _ _ _ hbound] at hne
    have hm := (ZMod.natCast_eq_natCast_iff (a^((p-1)/q)) 1 p).mp
      (by simpa only [Nat.cast_pow, Nat.cast_one] using heq)
    change a^((p-1)/q) % p = 1 % p at hm
    exact hne (hm.trans one)

/- The modular arithmetic in the finite certificates is checked by reduction. -/

private structure Witness where
  p : ℕ
  factors : List (ℕ × ℕ)

private def checked (q : ℕ) (needOne : Bool) : Sum ℕ Witness → Bool
  | .inl d => decide (1 < d ∧ d < q ∧ d ∣ q)
  | .inr w =>
    decide (q < w.p ∧ w.p - 1 < 2 ^ 13 ∧ factorProduct w.factors = w.p - 1 ∧
      modPower q w.p 13 (w.p-1) = 1 ∧ modPower w.p q 13 (q/2) ≠ 1 ∧
      (needOne = true → w.p % 4 = 1)) &&
      (w.factors.map Prod.fst).all
        (fun r => decide (r.Prime ∧ modPower q w.p 13 ((w.p-1)/r) ≠ 1))

private theorem cast_pow_ne_one {a m e : ℕ} (hm : 1 < m) (he : e < 2^13)
    (h : modPower a m 13 e ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rw [modPower_spec _ _ _ _ he] at h
  intro hEq
  have hmEq := (ZMod.natCast_eq_natCast_iff (a^e) 1 m).mp
    (by simpa only [Nat.cast_pow, Nat.cast_one] using hEq)
  change a^e % m = 1%m at hmEq
  rw [Nat.mod_eq_of_lt hm] at hmEq
  exact h hmEq

private theorem recover {q : ℕ} (hq : q.Prime) (hqbound : q < 4096)
    {needOne : Bool} {row : Sum ℕ Witness} (h : checked q needOne row = true) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ (needOne = true → p % 4 = 1) ∧
      jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1 := by
  cases row with
  | inl divisor =>
    simp only [checked, decide_eq_true_eq] at h
    rcases (Nat.dvd_prime hq).mp h.2.2 with he | he <;> omega
  | inr w =>
    simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hqp, hpowBound, hprod, hfull, hrecip, hclass⟩, hlist⟩
    have htest (r : ℕ) (hr : r ∈ w.factors.map Prod.fst) :
        r.Prime ∧ modPower q w.p 13 ((w.p-1)/r) ≠ 1 :=
      of_decide_eq_true (List.all_eq_true.mp hlist r hr)
    have := hq.two_le
    have hp := fromPratt (p := w.p) (a := q) (fs := w.factors)
      (by omega) hprod hpowBound hfull htest
    have hw := hp.two_le
    let : Fact w.p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    have qnz : (q : ZMod w.p) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hqp)
        (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q w.p).mp hz))
    have pnz : (w.p : ZMod q) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff w.p q).mp hz
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    have hJacobi : jacobiSym w.p q = -1 := by
      rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      simpa only [Int.cast_natCast, ZMod.euler_criterion q pnz] using
        (cast_pow_ne_one (m := q) (e := q/2) (by omega) (by omega) hrecip)
    refine ⟨w.p, hp, hqp, hclass, hJacobi, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one qnz)
    intro r hr hdr
    have hmem := prime_mem_of_dvd_prod hr (fun s hs => (htest s hs).1) (hprod.symm ▸ hdr)
    exact cast_pow_ne_one (by omega) ((Nat.div_le_self _ _).trans_lt hpowBound) (htest r hmem).2

private def table0 : Array (Sum ℕ Witness) :=
  #[.inr ⟨53, [(2,2),(13,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨61, [(2,2),(3,1),(5,1)]⟩,
  .inr ⟨73, [(2,3),(3,2)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨61, [(2,2),(3,1),(5,1)]⟩,
  .inl 3,
  .inr ⟨101, [(2,2),(5,2)]⟩,
  .inr ⟨97, [(2,5),(3,1)]⟩,
  .inl 3,
  .inr ⟨109, [(2,2),(3,3)]⟩,
  .inr ⟨89, [(2,3),(11,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨109, [(2,2),(3,3)]⟩,
  .inr ⟨113, [(2,4),(7,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inr ⟨173, [(2,2),(43,1)]⟩,
  .inr ⟨137, [(2,3),(17,1)]⟩,
  .inl 3,
  .inr ⟨149, [(2,2),(37,1)]⟩,
  .inl 11,
  .inl 3,
  .inr ⟨157, [(2,2),(3,1),(13,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨181, [(2,2),(3,2),(5,1)]⟩,
  .inr ⟨193, [(2,6),(3,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨181, [(2,2),(3,2),(5,1)]⟩,
  .inl 3,
  .inl 11,
  .inr ⟨229, [(2,2),(3,1),(19,1)]⟩,
  .inl 3,
  .inr ⟨233, [(2,3),(29,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨233, [(2,3),(29,1)]⟩,
  .inl 5,
  .inl 3]

private theorem checked0 : ((List.range 48).all fun i =>
    checked (31 + 4*(0+i)) true (table0[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 48)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 0 + (i - 0) = i := by omega
  have h := List.all_eq_true.mp checked0 (i - 0) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(0 + (i - 0))) true
    (table0[i - 0]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table1 : Array (Sum ℕ Witness) :=
  #[.inr ⟨229, [(2,2),(3,1),(19,1)]⟩,
  .inr ⟨233, [(2,3),(29,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨281, [(2,3),(5,1),(7,1)]⟩,
  .inl 3,
  .inl 13,
  .inr ⟨257, [(2,8)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨277, [(2,2),(3,1),(23,1)]⟩,
  .inl 3,
  .inr ⟨277, [(2,2),(3,1),(23,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨397, [(2,2),(3,2),(11,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inl 13,
  .inl 3,
  .inr ⟨389, [(2,2),(97,1)]⟩,
  .inr ⟨373, [(2,2),(3,1),(31,1)]⟩,
  .inl 3,
  .inl 11,
  .inl 17,
  .inl 3,
  .inr ⟨349, [(2,2),(3,1),(29,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨349, [(2,2),(3,1),(29,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨373, [(2,2),(3,1),(31,1)]⟩,
  .inl 3,
  .inr ⟨373, [(2,2),(3,1),(31,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨389, [(2,2),(97,1)]⟩,
  .inr ⟨409, [(2,3),(3,1),(17,1)]⟩,
  .inl 3,
  .inl 17,
  .inl 5,
  .inl 3,
  .inl 13,
  .inl 11,
  .inl 3]

private theorem checked1 : ((List.range 48).all fun i =>
    checked (31 + 4*(48+i)) true (table1[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window1 (i : ℕ) (lo : 48 ≤ i) (hi : i < 96)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 48 + (i - 48) = i := by omega
  have h := List.all_eq_true.mp checked1 (i - 48) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(48 + (i - 48))) true
    (table1[i - 48]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table2 : Array (Sum ℕ Witness) :=
  #[.inl 5,
  .inr ⟨421, [(2,2),(3,1),(5,1),(7,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨457, [(2,3),(3,1),(19,1)]⟩,
  .inl 3,
  .inr ⟨521, [(2,3),(5,1),(13,1)]⟩,
  .inr ⟨449, [(2,6),(7,1)]⟩,
  .inl 3,
  .inl 11,
  .inl 5,
  .inl 3,
  .inr ⟨509, [(2,2),(127,1)]⟩,
  .inr ⟨509, [(2,2),(127,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨541, [(2,2),(3,3),(5,1)]⟩,
  .inl 3,
  .inr ⟨509, [(2,2),(127,1)]⟩,
  .inr ⟨509, [(2,2),(127,1)]⟩,
  .inl 3,
  .inr ⟨509, [(2,2),(127,1)]⟩,
  .inr ⟨577, [(2,6),(3,2)]⟩,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨541, [(2,2),(3,3),(5,1)]⟩,
  .inl 17,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inr ⟨569, [(2,3),(71,1)]⟩,
  .inl 19,
  .inl 3,
  .inl 13,
  .inr ⟨569, [(2,3),(71,1)]⟩,
  .inl 3,
  .inr ⟨593, [(2,4),(37,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 11,
  .inr ⟨593, [(2,4),(37,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨613, [(2,2),(3,2),(17,1)]⟩,
  .inl 3]

private theorem checked2 : ((List.range 48).all fun i =>
    checked (31 + 4*(96+i)) true (table2[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window2 (i : ℕ) (lo : 96 ≤ i) (hi : i < 144)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 96 + (i - 96) = i := by omega
  have h := List.all_eq_true.mp checked2 (i - 96) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(96 + (i - 96))) true
    (table2[i - 96]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table3 : Array (Sum ℕ Witness) :=
  #[.inr ⟨613, [(2,2),(3,2),(17,1)]⟩,
  .inl 13,
  .inl 3,
  .inr ⟨701, [(2,2),(5,2),(7,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨653, [(2,2),(163,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨661, [(2,2),(3,1),(5,1),(11,1)]⟩,
  .inr ⟨677, [(2,2),(13,2)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨661, [(2,2),(3,1),(5,1),(11,1)]⟩,
  .inl 3,
  .inl 23,
  .inl 11,
  .inl 3,
  .inl 7,
  .inr ⟨701, [(2,2),(5,2),(7,1)]⟩,
  .inl 3,
  .inr ⟨701, [(2,2),(5,2),(7,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 19,
  .inl 7,
  .inl 3,
  .inl 5,
  .inr ⟨821, [(2,2),(5,1),(41,1)]⟩,
  .inl 3,
  .inr ⟨733, [(2,2),(3,1),(61,1)]⟩,
  .inl 17,
  .inl 3,
  .inr ⟨757, [(2,2),(3,3),(7,1)]⟩,
  .inr ⟨757, [(2,2),(3,3),(7,1)]⟩,
  .inl 3,
  .inr ⟨757, [(2,2),(3,3),(7,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 7,
  .inl 13,
  .inl 3,
  .inl 5,
  .inl 19,
  .inl 3,
  .inr ⟨809, [(2,3),(101,1)]⟩,
  .inl 7,
  .inl 3]

private theorem checked3 : ((List.range 48).all fun i =>
    checked (31 + 4*(144+i)) true (table3[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window3 (i : ℕ) (lo : 144 ≤ i) (hi : i < 192)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 144 + (i - 144) = i := by omega
  have h := List.all_eq_true.mp checked3 (i - 144) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(144 + (i - 144))) true
    (table3[i - 144]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table4 : Array (Sum ℕ Witness) :=
  #[.inl 17,
  .inl 11,
  .inl 3,
  .inr ⟨821, [(2,2),(5,1),(41,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨829, [(2,2),(3,2),(23,1)]⟩,
  .inr ⟨829, [(2,2),(3,2),(23,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨941, [(2,2),(5,1),(47,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 23,
  .inl 3,
  .inr ⟨877, [(2,2),(3,1),(73,1)]⟩,
  .inr ⟨877, [(2,2),(3,1),(73,1)]⟩,
  .inl 3,
  .inl 13,
  .inl 5,
  .inl 3,
  .inr ⟨941, [(2,2),(5,1),(47,1)]⟩,
  .inr ⟨977, [(2,4),(61,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 29,
  .inl 3,
  .inr ⟨937, [(2,3),(3,2),(13,1)]⟩,
  .inr ⟨977, [(2,4),(61,1)]⟩,
  .inl 3,
  .inr ⟨997, [(2,2),(3,1),(83,1)]⟩,
  .inl 13,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inl 23,
  .inr ⟨953, [(2,3),(7,1),(17,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inr ⟨977, [(2,4),(61,1)]⟩,
  .inr ⟨977, [(2,4),(61,1)]⟩,
  .inl 3,
  .inl 11,
  .inr ⟨1009, [(2,4),(3,2),(7,1)]⟩,
  .inl 3]

private theorem checked4 : ((List.range 48).all fun i =>
    checked (31 + 4*(192+i)) true (table4[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window4 (i : ℕ) (lo : 192 ≤ i) (hi : i < 240)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 192 + (i - 192) = i := by omega
  have h := List.all_eq_true.mp checked4 (i - 192) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(192 + (i - 192))) true
    (table4[i - 192]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table5 : Array (Sum ℕ Witness) :=
  #[.inr ⟨1021, [(2,2),(3,1),(5,1),(17,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 17,
  .inl 19,
  .inl 3,
  .inl 5,
  .inr ⟨1049, [(2,3),(131,1)]⟩,
  .inl 3,
  .inl 13,
  .inr ⟨1069, [(2,2),(3,1),(89,1)]⟩,
  .inl 3,
  .inr ⟨1061, [(2,2),(5,1),(53,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨1069, [(2,2),(3,1),(89,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨1069, [(2,2),(3,1),(89,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 5,
  .inl 13,
  .inl 3,
  .inr ⟨1097, [(2,3),(137,1)]⟩,
  .inr ⟨1097, [(2,3),(137,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨1117, [(2,2),(3,2),(31,1)]⟩,
  .inl 3,
  .inl 11,
  .inl 5,
  .inl 3,
  .inr ⟨1201, [(2,4),(3,1),(5,2)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inl 17,
  .inl 3,
  .inl 31,
  .inr ⟨1213, [(2,2),(3,1),(101,1)]⟩,
  .inl 3,
  .inl 19,
  .inr ⟨1181, [(2,2),(5,1),(59,1)]⟩,
  .inl 3,
  .inr ⟨1181, [(2,2),(5,1),(59,1)]⟩,
  .inl 5,
  .inl 3]

private theorem checked5 : ((List.range 48).all fun i =>
    checked (31 + 4*(240+i)) true (table5[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window5 (i : ℕ) (lo : 240 ≤ i) (hi : i < 288)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 240 + (i - 240) = i := by omega
  have h := List.all_eq_true.mp checked5 (i - 240) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(240 + (i - 240))) true
    (table5[i - 240]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table6 : Array (Sum ℕ Witness) :=
  #[.inl 7,
  .inr ⟨1193, [(2,3),(149,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 11,
  .inl 3,
  .inl 17,
  .inl 7,
  .inl 3,
  .inl 23,
  .inr ⟨1361, [(2,4),(5,1),(17,1)]⟩,
  .inl 3,
  .inr ⟨1237, [(2,2),(3,1),(103,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 11,
  .inl 29,
  .inl 3,
  .inl 5,
  .inr ⟨1277, [(2,2),(11,1),(29,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 31,
  .inl 3,
  .inr ⟨1301, [(2,2),(5,2),(13,1)]⟩,
  .inr ⟨1289, [(2,3),(7,1),(23,1)]⟩,
  .inl 3,
  .inr ⟨1301, [(2,2),(5,2),(13,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨1361, [(2,4),(5,1),(17,1)]⟩,
  .inr ⟨1361, [(2,4),(5,1),(17,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨1493, [(2,2),(373,1)]⟩,
  .inl 3,
  .inr ⟨1373, [(2,2),(7,3)]⟩,
  .inl 11,
  .inl 3,
  .inl 13,
  .inl 17,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inl 29,
  .inr ⟨1409, [(2,7),(11,1)]⟩,
  .inl 3]

private theorem checked6 : ((List.range 48).all fun i =>
    checked (31 + 4*(288+i)) true (table6[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window6 (i : ℕ) (lo : 288 ≤ i) (hi : i < 336)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 288 + (i - 288) = i := by omega
  have h := List.all_eq_true.mp checked6 (i - 288) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(288 + (i - 288))) true
    (table6[i - 288]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table7 : Array (Sum ℕ Witness) :=
  #[.inl 5,
  .inl 7,
  .inl 3,
  .inl 19,
  .inl 13,
  .inl 3,
  .inr ⟨1429, [(2,2),(3,1),(7,1),(17,1)]⟩,
  .inl 23,
  .inl 3,
  .inl 17,
  .inl 5,
  .inl 3,
  .inr ⟨1429, [(2,2),(3,1),(7,1),(17,1)]⟩,
  .inr ⟨1433, [(2,3),(179,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨1453, [(2,2),(3,1),(11,2)]⟩,
  .inl 3,
  .inr ⟨1489, [(2,4),(3,1),(31,1)]⟩,
  .inr ⟨1453, [(2,2),(3,1),(11,2)]⟩,
  .inl 3,
  .inr ⟨1481, [(2,3),(5,1),(37,1)]⟩,
  .inl 7,
  .inl 3,
  .inr ⟨1597, [(2,2),(3,1),(7,1),(19,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨1549, [(2,2),(3,2),(43,1)]⟩,
  .inr ⟨1609, [(2,3),(3,1),(67,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨1549, [(2,2),(3,2),(43,1)]⟩,
  .inl 3,
  .inl 11,
  .inr ⟨1657, [(2,3),(3,2),(23,1)]⟩,
  .inl 3,
  .inl 7,
  .inr ⟨1621, [(2,2),(3,4),(5,1)]⟩,
  .inl 3,
  .inr ⟨1549, [(2,2),(3,2),(43,1)]⟩,
  .inl 5,
  .inl 3,
  .inr ⟨1549, [(2,2),(3,2),(43,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 5,
  .inr ⟨1597, [(2,2),(3,1),(7,1),(19,1)]⟩,
  .inl 3]

private theorem checked7 : ((List.range 48).all fun i =>
    checked (31 + 4*(336+i)) true (table7[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window7 (i : ℕ) (lo : 336 ≤ i) (hi : i < 384)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 336 + (i - 336) = i := by omega
  have h := List.all_eq_true.mp checked7 (i - 336) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(336 + (i - 336))) true
    (table7[i - 336]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table8 : Array (Sum ℕ Witness) :=
  #[.inr ⟨1613, [(2,2),(13,1),(31,1)]⟩,
  .inr ⟨1601, [(2,6),(5,2)]⟩,
  .inl 3,
  .inr ⟨1613, [(2,2),(13,1),(31,1)]⟩,
  .inr ⟨1613, [(2,2),(13,1),(31,1)]⟩,
  .inl 3,
  .inl 37,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨1637, [(2,2),(409,1)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨1621, [(2,2),(3,4),(5,1)]⟩,
  .inl 3,
  .inr ⟨1657, [(2,3),(3,2),(23,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 11,
  .inl 31,
  .inl 3,
  .inl 13,
  .inl 5,
  .inl 3,
  .inr ⟨1669, [(2,2),(3,1),(139,1)]⟩,
  .inr ⟨1669, [(2,2),(3,1),(139,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 23,
  .inl 3,
  .inl 7,
  .inl 19,
  .inl 3,
  .inr ⟨1709, [(2,2),(7,1),(61,1)]⟩,
  .inl 13,
  .inl 3,
  .inl 29,
  .inl 5,
  .inl 3,
  .inr ⟨1741, [(2,2),(3,1),(5,1),(29,1)]⟩,
  .inl 11,
  .inl 3,
  .inl 5,
  .inl 37,
  .inl 3,
  .inr ⟨1789, [(2,2),(3,1),(149,1)]⟩,
  .inl 17,
  .inl 3]

private theorem checked8 : ((List.range 48).all fun i =>
    checked (31 + 4*(384+i)) true (table8[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window8 (i : ℕ) (lo : 384 ≤ i) (hi : i < 432)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 384 + (i - 384) = i := by omega
  have h := List.all_eq_true.mp checked8 (i - 384) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(384 + (i - 384))) true
    (table8[i - 384]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table9 : Array (Sum ℕ Witness) :=
  #[.inr ⟨1861, [(2,2),(3,1),(5,1),(31,1)]⟩,
  .inl 41,
  .inl 3,
  .inl 7,
  .inl 5,
  .inl 3,
  .inr ⟨1789, [(2,2),(3,1),(149,1)]⟩,
  .inr ⟨1861, [(2,2),(3,1),(5,1),(31,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 7,
  .inl 3,
  .inl 13,
  .inr ⟨1861, [(2,2),(3,1),(5,1),(31,1)]⟩,
  .inl 3,
  .inl 17,
  .inr ⟨1913, [(2,3),(239,1)]⟩,
  .inl 3,
  .inr ⟨1861, [(2,2),(3,1),(5,1),(31,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 19,
  .inr ⟨1877, [(2,2),(7,1),(67,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 11,
  .inl 3,
  .inr ⟨1889, [(2,5),(59,1)]⟩,
  .inr ⟨1913, [(2,3),(239,1)]⟩,
  .inl 3,
  .inr ⟨1901, [(2,2),(5,2),(19,1)]⟩,
  .inl 7,
  .inl 3,
  .inl 31,
  .inl 5,
  .inl 3,
  .inl 11,
  .inr ⟨1913, [(2,3),(239,1)]⟩,
  .inl 3,
  .inl 5,
  .inl 19,
  .inl 3,
  .inl 41,
  .inr ⟨1949, [(2,2),(487,1)]⟩,
  .inl 3,
  .inl 7,
  .inl 29,
  .inl 3]

private theorem checked9 : ((List.range 48).all fun i =>
    checked (31 + 4*(432+i)) true (table9[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window9 (i : ℕ) (lo : 432 ≤ i) (hi : i < 480)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 432 + (i - 432) = i := by omega
  have h := List.all_eq_true.mp checked9 (i - 432) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(432 + (i - 432))) true
    (table9[i - 432]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

private def table10 : Array (Sum ℕ Witness) :=
  #[.inr ⟨1973, [(2,2),(17,1),(29,1)]⟩,
  .inl 5,
  .inl 3,
  .inl 13,
  .inl 7,
  .inl 3,
  .inl 5,
  .inr ⟨1993, [(2,3),(3,1),(83,1)]⟩,
  .inl 3,
  .inr ⟨2017, [(2,5),(3,2),(7,1)]⟩,
  .inl 11,
  .inl 3,
  .inr ⟨2029, [(2,2),(3,1),(13,2)]⟩,
  .inr ⟨2053, [(2,2),(3,3),(19,1)]⟩,
  .inl 3,
  .inr ⟨2029, [(2,2),(3,1),(13,2)]⟩,
  .inl 5,
  .inl 3,
  .inl 7,
  .inr ⟨2029, [(2,2),(3,1),(13,2)]⟩,
  .inl 3,
  .inl 5,
  .inr ⟨2053, [(2,2),(3,3),(19,1)]⟩,
  .inl 3,
  .inl 23]

private theorem checked10 : ((List.range 25).all fun i =>
    checked (31 + 4*(480+i)) true (table10[i]?.getD (.inl 1))) = true := by
  decide +kernel

private theorem window10 (i : ℕ) (lo : 480 ≤ i) (hi : i < 505)
    (hq : (31 + 4*i).Prime) :
    ∃ p : ℕ, p.Prime ∧ 31 + 4*i < p ∧ jacobiSym p (31 + 4*i) = (if p % 4 = 1 then -1 else 1) ∧
      orderOf ((31 + 4*i : ℕ) : ZMod p) = p - 1 := by
  have index : 480 + (i - 480) = i := by omega
  have h := List.all_eq_true.mp checked10 (i - 480) (List.mem_range.mpr (by omega))
  change checked (31 + 4*(480 + (i - 480))) true
    (table10[i - 480]?.getD (.inl 1)) = true at h
  rw [index] at h
  obtain ⟨p, hp, hqp, hClass, hJacobi, hord⟩ := recover hq (by omega) h
  exact ⟨p, hp, hqp, by simpa [hClass rfl] using hJacobi, hord⟩

theorem result : OMA.R_mo_504015_R1_H2_R1.H1 := by
  intro q hq hlo hhi hm
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, q = 31 + 4*i := ⟨(q-31)/4, by omega⟩
  by_cases bound0 : i < 48
  · exact window0 i (by omega) bound0 hq
  by_cases bound1 : i < 96
  · exact window1 i (by omega) bound1 hq
  by_cases bound2 : i < 144
  · exact window2 i (by omega) bound2 hq
  by_cases bound3 : i < 192
  · exact window3 i (by omega) bound3 hq
  by_cases bound4 : i < 240
  · exact window4 i (by omega) bound4 hq
  by_cases bound5 : i < 288
  · exact window5 i (by omega) bound5 hq
  by_cases bound6 : i < 336
  · exact window6 i (by omega) bound6 hq
  by_cases bound7 : i < 384
  · exact window7 i (by omega) bound7 hq
  by_cases bound8 : i < 432
  · exact window8 i (by omega) bound8 hq
  by_cases bound9 : i < 480
  · exact window9 i (by omega) bound9 hq
  by_cases bound10 : i < 505
  · exact window10 i (by omega) bound10 hq

  omega

end PrimitiveWindow504015

theorem OMA.solution : OMA.R_mo_504015_R1_H2_R1.H1 := PrimitiveWindow504015.result
