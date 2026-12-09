import OMAStatements.S_oeis_a000720

/-!
# Second Hardy–Littlewood conjecture: critical patterns between consecutive prime squares

Credit: @zainhash

Let w be the smallest width of a counterexample. Select exactly π(w)+1 prime offsets.
Every shorter subinterval satisfies its own prime-counting bound. This forces both
endpoints, odd offsets and a composite width. We split the remaining work as follows.

* H1 is a finite extremal problem for admissible sets of width at most 2328.
  `diameter_table_transfer` supplies the numerical transfer from the published
  diameter lower bounds for 2 through 342 offsets.
* H2 is subadditivity on the explicit range covered by Axler's Proposition 2.4 and
  Theorems 1.1, 1.3 and 1.4. `axler_transfer` checks the passage to an integer cutoff.
* H3 is a finite covering problem for each pair of consecutive primes p,q.
  Only q>199269 and 1951w+1<q² occur. For q≤10¹⁰ we also have w<2q. The right endpoint belongs to [p²,q²).
  In this interval avoiding divisors through p certifies primality. Every candidate
  displacement belongs to an explicit finite interval, with length capped by the
  primorial of p. The unbounded quantification over prime pairs remains.

The arithmetic statements from the literature are inputs to the first two transfer
lemmas. The finite set in `dense_admissible_witness` proves why fixed-prime
sieving alone cannot settle all widths. Its 447 offsets admit every finite sieve,
and one all-prime translate would exceed π(3159) by at least one.

Sources:
* D. H. J. Polymath, Variants of the Selberg sieve, §10, doi:10.1186/s40687-014-0012-7.
* C. Axler, Some results on a conjecture of Hardy and Littlewood, arXiv:1909.12625.
* T. J. Engelsma's tuple, https://math.mit.edu/~primegaps/tuples/admissible_447_3158.txt
* https://oeis.org/A000720
-/

namespace OMA.R_oeis_a000720_R3

theorem omit_large (S : Finset ℕ) (p : ℕ) (hcard : S.card < p) :
    ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r + h := by
  have hc : (S.image (· % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt hcard
  obtain ⟨a, ha, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hap := Finset.mem_range.mp ha
  refine ⟨p - a, ?_⟩
  intro h hh hd
  have hz := Nat.modEq_zero_iff_dvd.mpr hd
  have hcon := hz.add_right a
  have he : p - a + h + a = h + p := by omega
  have hhmod : h % p = a := by
    simpa [Nat.ModEq, he, Nat.mod_eq_of_lt hap] using hcon
  exact hn (Finset.mem_image.mpr ⟨h, hh, hhmod⟩)

theorem admissible_of_translate {S : Finset ℕ} {x : ℕ} (hx : S.card ≤ x)
    (hpos : ∀ h ∈ S, 0 < h) (hall : ∀ h ∈ S, Nat.Prime (x+h)) : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h) := by
  intro p hp
  by_cases hlarge : S.card < p
  · exact omit_large S p hlarge
  · refine ⟨x, ?_⟩
    intro h hh hd
    have hh' := hpos h hh
    have heq := (Nat.dvd_prime (hall h hh)).mp hd
    have := hp.two_le
    omega

theorem prime_window_card (x w : ℕ) :
    ((Nat.primesLE (x+w)) \ (Nat.primesLE x)).card + Nat.primeCounting x =
      Nat.primeCounting (x+w) := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_sdiff_add_card_eq_card
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (by omega), Nat.prime_of_mem_primesLE hp⟩

theorem translate_count {x w : ℕ} {S : Finset ℕ}
    (hr : ∀ h ∈ S, 1 ≤ h ∧ h ≤ w) (hp : ∀ h ∈ S, Nat.Prime (x+h)) :
    S.card + Nat.primeCounting x ≤ Nat.primeCounting (x+w) := by
  rw [← prime_window_card x w]
  apply Nat.add_le_add_right
  rw [← Finset.card_image_of_injective S (f := (x + ·)) (fun a b h => Nat.add_left_cancel h)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
  have := hr h hh
  apply Finset.mem_sdiff.mpr
  exact ⟨Nat.mem_primesLE.mpr ⟨by omega, hp h hh⟩, fun hn => by
    have := Nat.le_of_mem_primesLE hn
    omega⟩

theorem crt_avoid {S : Finset ℕ} (hs : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h)) (B : ℕ) :
    ∃ t : ℕ, ∀ h ∈ S, (t+h).Coprime B.factorial := by
  classical
  let r (p : ℕ) := if hp : p.Prime then (hs p hp).choose else 0
  let ps := Nat.primesLE B
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset r id ps
    (fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hne)
  refine ⟨t, ?_⟩
  intro h hh
  by_contra hn
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hm := (ht p (Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp hp2,hp⟩)).add_right h
  have hd : p ∣ r p + h := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp1))
  exact (hs p hp).choose_spec h hh (by simpa [r,hp] using hd)

theorem count_offsets (x w : ℕ) :
    ((Finset.Icc 1 w).filter (fun h => (x+h).Prime)).card +
      Nat.primeCounting x = Nat.primeCounting (x+w) := by
  rw [← prime_window_card x w]
  congr 1
  rw [← Finset.card_image_of_injective _ (f := (x + ·)) (fun a b h => Nat.add_left_cancel h)]
  congr 1
  ext n
  constructor
  · intro hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    rcases Finset.mem_filter.mp hh with ⟨hi,hp⟩
    rcases Finset.mem_Icc.mp hi with ⟨hl,hu⟩
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩, ?_⟩
    intro hm
    have := Nat.le_of_mem_primesLE hm
    omega
  · intro hn
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp ha
    have hl : x < n := by
      by_contra! h
      exact hb (Nat.mem_primesLE.mpr ⟨h,hp⟩)
    refine Finset.mem_image.mpr ⟨n-x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩, by omega⟩
    simpa [Nat.add_sub_of_le hl.le] using hp

theorem subwindow {S : Finset ℕ} {x a b : ℕ}
    (hp : ∀ h ∈ S, Nat.Prime (x+h)) :
    (S ∩ Finset.Ioc a (a+b)).card + Nat.primeCounting (x+a) ≤
      Nat.primeCounting (x+a+b) := by
  rw [← prime_window_card (x+a) b]
  apply Nat.add_le_add_right
  apply Finset.card_le_card_of_injOn (x + ·) _ (fun u _ v _ hh => Nat.add_left_cancel hh)
  intro h hh
  change x+h ∈ _
  obtain ⟨hs, hi⟩ := Finset.mem_inter.mp hh
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp h hs⟩, fun hm => by
    have := Nat.le_of_mem_primesLE hm
    omega⟩

theorem critical_pattern
    (hfail : ∃ x w : ℕ, 2 ≤ w ∧ w ≤ x ∧
      Nat.primeCounting x + Nat.primeCounting w < Nat.primeCounting (x+w)) :
    ∃ (w x : ℕ) (S : Finset ℕ), 2 ≤ w ∧ w ≤ x ∧ S ⊆ Finset.Icc 1 w ∧
      S.card = Nat.primeCounting w + 1 ∧ (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h) ∧
      (∀ a b : ℕ, 2 ≤ b → b < w → a+b ≤ w →
        (S ∩ Finset.Ioc a (a+b)).card ≤ Nat.primeCounting b) ∧
      (∀ h ∈ S, Nat.Prime (x+h)) := by
  classical
  let P (w : ℕ) := 2 ≤ w ∧ ∃ x : ℕ, w ≤ x ∧
    Nat.primeCounting x + Nat.primeCounting w < Nat.primeCounting (x+w)
  have ex : ∃ w, P w := by
    obtain ⟨x,w,hw,hx,hf⟩ := hfail
    exact ⟨w,hw,x,hx,hf⟩
  let w := Nat.find ex
  obtain ⟨hw,x,hx,hf⟩ := Nat.find_spec ex
  change 2 ≤ w at hw
  change w ≤ x at hx
  change Nat.primeCounting x + Nat.primeCounting w < Nat.primeCounting (x+w) at hf
  let T := (Finset.Icc 1 w).filter (fun h => (x+h).Prime)
  have hcount := count_offsets x w
  change T.card + _ = _ at hcount
  obtain ⟨S,hST,hcard⟩ := Finset.exists_subset_card_eq (show Nat.primeCounting w+1 ≤ T.card by omega)
  have hs : S ⊆ Finset.Icc 1 w := hST.trans (Finset.filter_subset _ _)
  have hp (h : ℕ) (hh : h ∈ S) := (Finset.mem_filter.mp (hST hh)).2
  have hnum : S.card ≤ w := by simpa using Finset.card_le_card hs
  refine ⟨w,x,S,hw,hx,hs,hcard,admissible_of_translate (hnum.trans hx)
    (fun h hh => (Finset.mem_Icc.mp (hs hh)).1) hp, ?_, hp⟩
  intro a b hb hb' _
  have h := subwindow (x := x) (a := a) (b := b) hp
  by_contra! hbad
  have hlt : Nat.primeCounting (x+a) + Nat.primeCounting b < Nat.primeCounting (x+a+b) := by omega
  exact Nat.find_min ex hb' ⟨hb, x+a, by omega, hlt⟩

theorem endpoints {w : ℕ} {S : Finset ℕ}
    (hw : 3 ≤ w) (hs : S ⊆ Finset.Icc 1 w)
    (hc : S.card = Nat.primeCounting w + 1)
    (short : ∀ a b : ℕ, 2 ≤ b → b < w → a+b ≤ w →
      (S ∩ Finset.Ioc a (a+b)).card ≤ Nat.primeCounting b) :
    1 ∈ S ∧ w ∈ S ∧ ¬ w.Prime := by
  classical
  have hl := short 0 (w-1) (by omega) (by omega) (by omega)
  have hr := short 1 (w-1) (by omega) (by omega) (by omega)
  have he : 1+(w-1) = w := by omega
  simp only [Nat.zero_add,he] at hl hr
  have hmono := Nat.monotone_primeCounting (Nat.sub_le w 1)
  have hleft : 1 ∈ S := by
    by_contra h
    have hi : S ⊆ Finset.Ioc 1 w := by
      intro z hz
      have ht := Finset.mem_Icc.mp (hs hz)
      have hz' : z ≠ 1 := fun heq => h (heq ▸ hz)
      exact Finset.mem_Ioc.mpr ⟨by omega,ht.2⟩
    rw [Finset.inter_eq_left.mpr hi] at hr
    omega
  have hright : w ∈ S := by
    by_contra h
    have hi : S ⊆ Finset.Ioc 0 (w-1) := by
      intro z hz
      have ht := Finset.mem_Icc.mp (hs hz)
      have hz' : z ≠ w := fun heq => h (heq ▸ hz)
      exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    rw [Finset.inter_eq_left.mpr hi] at hl
    omega
  refine ⟨hleft,hright,?_⟩
  intro hprime
  have heq : S.erase w ⊆ S ∩ Finset.Ioc 0 (w-1) := by
    intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hn,hS⟩
    have hrange := Finset.mem_Icc.mp (hs hS)
    exact Finset.mem_inter.mpr ⟨hS,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hdel := Finset.card_le_card heq
  rw [Finset.card_erase_of_mem hright] at hdel
  have hh : Nat.primeCounting w = Nat.primeCounting (w-1)+1 := by
    change Nat.count Nat.Prime (w+1) = Nat.count Nat.Prime (w-1+1)+1
    rw [show w-1+1=w by omega, Nat.count_succ,if_pos hprime]
  omega

theorem costly_split {w : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 w) (hc : S.card = Nat.primeCounting w + 1)
    (short : ∀ a b : ℕ, 2 ≤ b → b < w → a+b ≤ w →
      (S ∩ Finset.Ioc a (a+b)).card ≤ Nat.primeCounting b)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hw : a+b = w) :
    Nat.primeCounting w < Nat.primeCounting a + Nat.primeCounting b := by
  have hL := short 0 a ha (by omega) (by omega)
  have hR := short a b hb (by omega) hw.le
  have cover : S ⊆ (S ∩ Finset.Ioc 0 (0+a)) ∪ (S ∩ Finset.Ioc a (a+b)) := by
    intro n hn
    have hr := Finset.mem_Icc.mp (hs hn)
    by_cases h : n ≤ a
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hn,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hn,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩⟩)
  have hcard := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

theorem first_survivor_exists {S : Finset ℕ} (ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h)) (lo B : ℕ) :
    ∃ t, lo ≤ t ∧ ∀ h ∈ S, (t+h).Coprime B.factorial := by
  obtain ⟨r,hr⟩ := crt_avoid ha B
  refine ⟨r + lo * B.factorial, ?_, ?_⟩
  · have := Nat.mul_le_mul_left lo (Nat.factorial_pos B)
    omega
  · intro h hh
    have hm : r + lo * B.factorial + h = (r+h) + lo * B.factorial := by omega
    simpa [hm] using hr h hh

theorem coprime_wheel_iff (n p : ℕ) : n.Coprime (primorial p) ↔ n.Coprime p.factorial := by
  constructor <;> intro hc <;> by_contra hn
  · obtain ⟨q,hq,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd,hq.dvd_primorial_iff.mpr (hq.dvd_factorial.mp hb)⟩ hc
  · obtain ⟨q,hq,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd,hq.dvd_factorial.mpr (hq.dvd_primorial_iff.mp hb)⟩ hc

theorem adjacent_cut (s : ℕ) (hs : 2 ≤ s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ s ∧ s < q ∧
      ∀ r : ℕ, r.Prime → r < q → r ≤ p := by
  classical
  have hset : (Nat.primesLE s).Nonempty := ⟨2,Nat.mem_primesLE.mpr ⟨hs,Nat.prime_two⟩⟩
  let p := (Nat.primesLE s).max' hset
  have hm : p ∈ Nat.primesLE s := Finset.max'_mem _ _
  have E : ∃ q : ℕ, s < q ∧ q.Prime := by
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (s+1)
    exact ⟨q,by omega,hprime⟩
  let q := Nat.find E
  obtain ⟨hlt,hq⟩ := Nat.find_spec E
  refine ⟨p,q,Nat.prime_of_mem_primesLE hm,hq,Nat.le_of_mem_primesLE hm,hlt,?_⟩
  intro r hr hrq
  have hrle : r ≤ s := by
    by_contra! h
    exact Nat.find_min E hrq ⟨h,hr⟩
  exact Finset.le_max' _ _ (Nat.mem_primesLE.mpr ⟨hrle,hr⟩)

theorem prime_from_wheel {n p q : ℕ} (hn : 1 < n) (hs : n < q^2)
    (hgap : ∀ r : ℕ, r.Prime → r < q → r ≤ p) (hc : n.Coprime (primorial p)) : n.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hlt : n.minFac < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hd := hp.dvd_primorial_iff.mpr (hgap _ hp hlt)
  exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd).symm (Nat.minFac_dvd n)

theorem prime_square_shell {S : Finset ℕ} {w lo x : ℕ} (hw : 2 ≤ w)
    (hlo : lo ≤ x) (hx : w ≤ x) (hs : S ⊆ Finset.Icc 1 w)
    (ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h)) (hp : ∀ h ∈ S, (x+h).Prime) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r : ℕ, r.Prime → r < q → r ≤ p) ∧
      max (max lo p) (p^2-w) ≤ t ∧ t ≤ x ∧ t+w < q^2 ∧
      (∀ h ∈ S, (t+h).Coprime (primorial p)) ∧
      (∀ v, max (max lo p) (p^2-w) ≤ v → v < t → ∃ h ∈ S, ¬ (v+h).Coprime (primorial p)) := by
  classical
  let s := (x+w).sqrt
  have h2 : 2 ≤ s := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨p,q,hp',hq,hps,hsq,hgap⟩ := adjacent_cut s h2
  have hpx : p ≤ x := by
    have h : s < x+1 := Nat.sqrt_lt'.mpr (by nlinarith)
    omega
  have hpxw : p^2 ≤ x+w := Nat.le_sqrt'.mp hps
  let E := first_survivor_exists ha (max (max lo p) (p^2-w)) p
  let t := Nat.find E
  obtain ⟨ht,hr⟩ := Nat.find_spec E
  have htx : t ≤ x := Nat.find_min' E ⟨max_le (max_le hlo hpx) (by omega), fun h hh =>
    (hp h hh).coprime_factorial_of_lt (by have := (Finset.mem_Icc.mp (hs hh)).1; omega)⟩
  have hq2 : x+w < q^2 := Nat.sqrt_lt'.mp hsq
  refine ⟨p,q,t,hp',hq,by omega,hgap,ht,htx,(Nat.add_le_add_right htx _).trans_lt hq2,
    fun h hh => (coprime_wheel_iff _ _).mpr (hr h hh), ?_⟩
  intro v hv hvt
  by_contra! h
  exact Nat.find_min E hvt ⟨hv,fun e he => (coprime_wheel_iff _ _).mp (h e he)⟩

/-- A certificate for one prime-square interval examines fewer than one full primorial
period. The natural-number subtraction makes the range empty when lo+w ≥ q². -/
theorem first_iff_finite_cover (S : Finset ℕ) (p q w lo : ℕ) :
    (∀ t : ℕ, lo ≤ t → (∀ h ∈ S, (t+h).Coprime (primorial p)) →
      (∀ v : ℕ, lo ≤ v → v<t → ∃ h ∈ S, ¬ (v+h).Coprime (primorial p)) →
        q^2 ≤ t+w) ↔
    ∀ d < min (primorial p) (q^2-(lo+w)),
      ∃ h ∈ S, ¬(lo+d+h).Coprime (primorial p) := by
  classical
  constructor
  · intro first d hd
    by_contra! all
    have E : ∃ n : ℕ, lo ≤ n ∧ ∀ h ∈ S, (n+h).Coprime (primorial p) :=
      ⟨lo+d, by omega, all⟩
    let t := Nat.find E
    obtain ⟨ht,hr⟩ := Nat.find_spec E
    have hleast (v : ℕ) (hv : lo ≤ v) (hvt : v<t) :
        ∃ h ∈ S, ¬ (v+h).Coprime (primorial p) := by
      by_contra! h
      exact Nat.find_min E hvt ⟨hv,h⟩
    have hc := first t ht hr hleast
    have hl : t ≤ lo+d := Nat.find_min' E ⟨by omega,all⟩
    have hb := (lt_min_iff.mp hd).2
    omega
  · intro cover t ht hr _
    by_contra! hsmall
    let d := (t-lo) % (primorial p)
    have hlt : d < primorial p := Nat.mod_lt _ (primorial_pos p)
    have hle : d ≤ t-lo := Nat.mod_le _ _
    obtain ⟨h,hh,hn⟩ := cover d (lt_min hlt (by omega))
    apply hn
    have hm := ((Nat.mod_modEq (t-lo) (primorial p)).add_left lo).add_right h
    have he : lo+(t-lo)=t := by omega
    rw [he] at hm
    exact (show (lo+d+h).gcd (primorial p) = 1 from hm.gcd_eq.trans (hr h hh))

def H1 : Prop :=
  ∀ (w : ℕ) (S : Finset ℕ), 2 ≤ w → w ≤ 2328 → S ⊆ Finset.Icc 1 w →
    (∀ p : ℕ, p.Prime → p ≤ S.card → ∃ r < p, ∀ h ∈ S, ¬ p ∣ r+h) →
    S.card ≤ Nat.primeCounting w

def H2 : Prop :=
  ∀ w x : ℕ, 2328 < w → w ≤ x →
    (x ≤ max (39708229123-w) (w * max 1950 (w.log2^2 / 4)) ∨
      (x+w ≤ 10^20 ∧ 4*x ≤ w^2)) →
    Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w

def H3 : Prop :=
  ∀ (w p q : ℕ) (S : Finset ℕ), 2328 < w →
    S ⊆ Finset.Icc 1 w → S.card = Nat.primeCounting w + 1 →
    1 ∈ S → w ∈ S → ¬ w.Prime → (∀ h ∈ S, h % 2 = 1) →
    (∀ a b : ℕ, 2 ≤ b → b < w → a+b ≤ w →
      (S ∩ Finset.Ioc a (a+b)).card ≤ Nat.primeCounting b) →
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a+b=w →
      Nat.primeCounting w < Nat.primeCounting a + Nat.primeCounting b) →
    (∀ r : ℕ, r.Prime → r ≤ S.card → ∃ a < r, ∀ h ∈ S, ¬ r ∣ a+h) →
    1951*w+1 < q^2 → (q ≤ 10^10 → w < 2*q) → 199269 < q → p.Prime → q.Prime → p<q → (∀ r : ℕ, r.Prime → r<q → r≤p) →
    let lo := max (max (max (39708229123-w) (w * max 1950 (w.log2^2 / 4)) + 1) p) (p^2-w)
    ∀ d < min (primorial p) (q^2-(lo+w)),
      ∃ h ∈ S, ¬ (lo+d+h).Coprime (primorial p)

theorem bounded_residues {S : Finset ℕ} (ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h)) (p : ℕ) (hp : p.Prime) :
    ∃ r < p, ∀ h ∈ S, ¬ p ∣ r+h := by
  obtain ⟨r,hr⟩ := ha p hp
  refine ⟨r%p,Nat.mod_lt _ hp.pos,?_⟩
  intro h hh hd
  have hm := (Nat.mod_modEq r p).add_right h
  exact hr h hh (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem all_odd {S : Finset ℕ} (ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h)) (h1 : 1 ∈ S) :
    ∀ h ∈ S, h%2=1 := by
  obtain ⟨r,hr⟩ := ha 2 Nat.prime_two
  have h := hr 1 h1
  intro z hz
  have h' := hr z hz
  omega

theorem h3_of_subadditivity (hroot : ∀ x w : ℕ, 2 ≤ x → 2 ≤ w →
    Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w) : H3 := by
  intro w p q S hw hs hc _ _ _ _ _ _ _ _ _ _ hprime _ _ hgap lo
  apply (first_iff_finite_cover S p q w lo).mp
  intro t ht hr _
  by_contra! hsmall
  have hp := hprime.two_le
  have hpt := le_max_right (max (39708229123-w) (w * max 1950 (w.log2^2 / 4)) + 1) p
  have hlow : max (max (39708229123-w) (w * max 1950 (w.log2^2 / 4)) + 1) p ≤ t := (le_max_left _ (p^2-w)).trans ht
  have hl : 2 ≤ t := by omega
  have hall (h : ℕ) (hh : h ∈ S) : (t+h).Prime := by
    obtain ⟨_,hu⟩ := Finset.mem_Icc.mp (hs hh)
    exact prime_from_wheel (by omega) (by omega) hgap (hr h hh)
  have hcount := translate_count (fun h hh => Finset.mem_Icc.mp (hs hh)) hall
  have hbound := hroot t w hl (by omega)
  omega

theorem smallprime (n : ℕ) (hlo : 53 < n) (hhi : n ≤ 3159) :
    n.Prime ↔ n.Coprime (primorial 53) := by
  constructor
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => (hp.dvd_primorial_iff.mp h).not_gt hlo)
  · intro h
    by_contra hn
    have h1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime h1
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hbound : n.minFac ≤ 53 := by
      by_contra! hlarge
      have hne (k : ℕ) (hk : ¬ Nat.Prime k) : n.minFac ≠ k := fun he => hk (he ▸ hp)
      have h54 := hne 54 (by decide)
      have h55 := hne 55 (by decide)
      have h56 := hne 56 (by decide)
      have hlow : 57 ≤ n.minFac := by omega
      rw [sq] at hs
      have := Nat.mul_le_mul hlow hlow
      omega
    exact (hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right (hp.dvd_primorial_iff.mpr hbound)).symm) (Nat.minFac_dvd n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_prime_count : Nat.primeCounting 3159 = 446 := by
  change Nat.count Nat.Prime (54+3106) = 446
  rw [Nat.count_add]
  have h : Nat.count (fun i => Nat.Prime (54 + i)) 3106 =
      Nat.count (fun i => (54+i).Coprime (primorial 53)) 3106 := by
    apply Nat.le_antisymm <;> apply Nat.count_mono_left <;> intro i hi hh
    · exact (smallprime _ (by omega) (by omega)).mp hh
    · exact (smallprime _ (by omega) (by omega)).mpr hh
  rw [h, show primorial 53 = 32589158477190044730 by decide]
  decide

theorem prime_list_lower {P : List ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : P.Pairwise (· < ·)) (j : ℕ) (hj : j < P.length) :
    j+1 ≤ Nat.primeCounting P[j] := by
  induction j with
  | zero =>
    have h := (hp _ (List.getElem_mem hj)).two_le
    have hn : Nat.primeCounting P[0] ≠ 0 := by simpa [Nat.primeCounting_eq_zero_iff] using (show ¬P[0] ≤ 1 by omega)
    omega
  | succ j ih =>
    have hpre : j < P.length := by omega
    have ht := List.pairwise_iff_getElem.mp hs j (j+1) hpre hj (by omega)
    have hm : Nat.primeCounting P[j] ≤ Nat.primeCounting' P[j+1] :=
      Nat.monotone_primeCounting' ht
    have hv : Nat.primeCounting P[j+1] = Nat.primeCounting' P[j+1] + 1 := by
      simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,hp _ (List.getElem_mem hj)]
    have := ih hpre
    omega

/- The input is the lower-bound part of the published optimal diameter table. All subsequent
integer comparisons and transfers are checked here. Table index k is the number of offsets. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diameter_table_transfer :
    let diameters : List ℕ := [
  0, 0, 2, 6, 8, 12, 16, 20, 26, 30, 32, 36, 42, 48, 50, 56,
  60, 66, 70, 76, 80, 84, 90, 94, 100, 110, 114, 120, 126, 130, 136, 140,
  146, 152, 156, 158, 162, 168, 176, 182, 186, 188, 196, 200, 210, 212, 216, 226,
  236, 240, 246, 252, 254, 264, 270, 272, 278, 282, 288, 300, 304, 310, 320, 324,
  330, 336, 342, 350, 356, 366, 370, 378, 384, 390, 392, 398, 410, 420, 422, 426,
  432, 438, 446, 450, 452, 462, 470, 476, 482, 486, 494, 504, 506, 512, 516, 518,
  530, 536, 546, 552, 558, 572, 576, 578, 590, 600, 602, 606, 612, 616, 628, 634,
  640, 646, 654, 656, 662, 672, 680, 686, 692, 702, 708, 714, 722, 732, 740, 746,
  750, 760, 768, 774, 780, 784, 794, 804, 808, 812, 816, 818, 828, 840, 842, 848,
  856, 864, 872, 878, 882, 892, 902, 908, 912, 926, 930, 934, 946, 952, 960, 970,
  974, 986, 990, 998, 1002, 1012, 1022, 1026, 1032, 1036, 1044, 1050, 1058, 1066, 1070, 1074,
  1082, 1086, 1104, 1110, 1120, 1124, 1130, 1142, 1146, 1150, 1162, 1168, 1176, 1182, 1188, 1194,
  1200, 1204, 1210, 1218, 1230, 1238, 1258, 1262, 1266, 1274, 1280, 1290, 1302, 1308, 1316, 1320,
  1328, 1332, 1338, 1344, 1350, 1352, 1358, 1364, 1370, 1374, 1380, 1386, 1392, 1404, 1412, 1416,
  1432, 1440, 1448, 1456, 1462, 1470, 1476, 1482, 1486, 1494, 1508, 1512, 1522, 1530, 1536, 1552,
  1560, 1564, 1570, 1580, 1590, 1596, 1604, 1610, 1620, 1630, 1636, 1644, 1650, 1656, 1666, 1672,
  1680, 1686, 1692, 1700, 1706, 1716, 1720, 1728, 1736, 1746, 1752, 1760, 1764, 1772, 1782, 1790,
  1796, 1802, 1812, 1822, 1826, 1836, 1842, 1848, 1854, 1862, 1870, 1876, 1882, 1890, 1894, 1900,
  1914, 1920, 1926, 1932, 1940, 1944, 1962, 1966, 1980, 1986, 1992, 2000, 2010, 2016, 2022, 2026,
  2034, 2046, 2050, 2060, 2064, 2072, 2076, 2086, 2100, 2102, 2108, 2124, 2132, 2136, 2144, 2148,
  2154, 2166, 2174, 2178, 2190, 2200, 2204, 2210, 2220, 2226, 2230, 2244, 2252, 2256, 2262, 2266,
  2270, 2286, 2298, 2300, 2310, 2322, 2328]
    (∀ (k w : ℕ) (S : Finset ℕ), 2 ≤ k → k ≤ 342 → S.card = k →
      S ⊆ Finset.Icc 1 w → (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬p ∣ r+h) →
      diameters[k]! + 1 ≤ w) → H1 := by
  intro diameters lower w S hw hcap hs hres
  have ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ p ∣ r+h) := by
    intro p hp
    by_cases hc : p ≤ S.card
    · obtain ⟨r,_,hr⟩ := hres p hp hc
      exact ⟨r,hr⟩
    · exact omit_large S p (by omega)
  by_cases hlarge : 342 ≤ S.card
  · obtain ⟨T,hsub,ht⟩ := Finset.exists_subset_card_eq hlarge
    have htad : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ T, ¬ p ∣ r+h) := by
      intro p hp
      obtain ⟨r,hr⟩ := ha p hp
      exact ⟨r,fun h hh => hr h (hsub hh)⟩
    have hd := lower 342 w T (by decide) le_rfl ht (hsub.trans hs) htad
    have hval : diameters[342]! = 2328 := by decide
    omega
  by_cases hsmall : S.card < 2
  · have hmon := Nat.monotone_primeCounting hw
    have htwo : Nat.primeCounting 2 = 1 := by decide
    omega
  let ps : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
    1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
    1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
    1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
    1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
    1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
    1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
    1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
    1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
    2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
    2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
    2269, 2273, 2281, 2287, 2293, 2297]
  have hsort : ps.IsChain (· < ·) := by decide
  have htest : ps.all (fun n => decide ((n ≤ 53 ∧ n.Prime) ∨
      (53 < n ∧ n ≤ 3159 ∧ n.Coprime 32589158477190044730))) = true := by decide +kernel
  have hprime (n : ℕ) (hn : n ∈ ps) : n.Prime := by
    rcases of_decide_eq_true (List.all_eq_true.mp htest n hn) with h | ⟨hl,hup,hd⟩
    · exact h.2
    · apply (smallprime n hl hup).mpr
      rwa [show primorial 53 = 32589158477190044730 by decide]
  have comp : (List.range 343).all (fun k =>
    decide (k < 2 ∨ ps[k-1]! ≤ diameters[k]!+1)) = true := by decide
  have hnum := of_decide_eq_true (List.all_eq_true.mp comp S.card (List.mem_range.mpr (by omega)))
  have hd := lower S.card w S (by omega) (by omega) rfl hs ha
  have hj : S.card-1 < ps.length := by change S.card-1 < 342; omega
  have hle : ps[S.card-1]! ≤ w := by omega
  have hp := prime_list_lower hprime (List.isChain_iff_pairwise.mp hsort) (S.card-1) hj
  rw [getElem!_pos ps _ hj] at hle
  have hcount := Nat.monotone_primeCounting hle
  omega

theorem axler_transfer
    (box_bound : ∀ w x : ℕ, 2 ≤ w → w ≤ x → x+w ≤ 39708229123 →
      Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w)
    (linear_bound : ∀ w x : ℕ, 2 ≤ w → w ≤ x → x ≤ 1950*w →
      Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w)
    (log_bound : ∀ w x : ℕ, 2 ≤ w → w ≤ x →
      0.70881678090424862707121 * (x:ℝ) / (Real.log x)^2 ≤ w →
      Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w)
    (sqrt_bound : ∀ w x : ℕ, 2 ≤ w → w ≤ x → x+w ≤ 10^20 →
      let c := 2*(1-Real.log 2)
      2*Real.sqrt x*(1-2*c/(Real.log x+c)) ≤ w →
      Nat.primeCounting (x+w) ≤ Nat.primeCounting x + Nat.primeCounting w) : H2 := by
  intro w x hw hx hb
  rcases hb with hb | ⟨hsum,hsq⟩
  swap
  · apply sqrt_bound w x (by omega) hx hsum
    have hc : 0 ≤ 2*(1-Real.log 2) := by linarith [Real.log_two_lt_d9]
    have hpos := Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega))
    have hratio : 0 ≤ 2*(2*(1-Real.log 2))/(Real.log x+2*(1-Real.log 2)) := by positivity
    have hc' := mul_le_mul_of_nonneg_left (show 1-2*(2*(1-Real.log 2))/(Real.log x+2*(1-Real.log 2)) ≤ 1 by linarith) (show 0 ≤ 2*Real.sqrt (x:ℝ) by positivity)
    have hh : (4:ℝ)*x ≤ (w:ℝ)^2 := by exact_mod_cast hsq
    have hroot : 2*Real.sqrt (x:ℝ) ≤ w := by
      by_contra! hf
      have hmul := mul_self_lt_mul_self (Nat.cast_nonneg w) hf
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg x)]
    exact hc'.trans (by simpa using hroot)
  rcases le_max_iff.mp hb with hb | hb
  · exact box_bound w x (by omega) hx (by omega)
  by_cases hle : w.log2^2 / 4 ≤ 1950
  · rw [max_eq_left hle] at hb
    exact linear_bound w x (by omega) hx (by simpa [Nat.mul_comm] using hb)
  rw [max_eq_right (by omega)] at hb
  have hpow : (2:ℕ)^w.log2 ≤ x := (Nat.log2_self_le (by omega : w ≠ 0)).trans hx
  have hreal : (2:ℝ)^w.log2 ≤ x := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlen := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg w.log2 : (0:ℝ) ≤ _)
  have hlen' : (w.log2:ℝ) ≤ 2 * Real.log x := by linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg w.log2 : (0:ℝ) ≤ _) hlen' 2
  have hdiv : ((w.log2^2 / 4 : ℕ):ℝ)*4 ≤ (w.log2:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (w.log2^2) 4
  have hu : ((w.log2^2 / 4 : ℕ):ℝ) ≤ (Real.log x)^2 := by nlinarith
  have hcast : (x:ℝ) ≤ (w:ℝ)*((w.log2^2 / 4 : ℕ):ℝ) := by exact_mod_cast hb
  have hh := hcast.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w))
  apply log_bound w x (by omega) hx
  have hxlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  apply (div_le_iff₀ (sq_pos_of_pos hxlog)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) x]

/- Engelsma's explicit 447 offsets give an unconditionally admissible dense pattern.
Every finite sieve admits arbitrarily large starts, and every individual offset takes prime
values infinitely often on the same progression. One simultaneous prime translate suffices
for a counterexample. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem dense_admissible_witness :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 3159 ∧ S.card = Nat.primeCounting 3159 + 1 ∧
      (∀ B N : ℕ, ∃ t ≥ N, (∀ h ∈ S, (t+h).Coprime B.factorial) ∧
        ∀ h ∈ S, ∀ m : ℕ, ∃ u > m, u ≡ t [MOD B.factorial] ∧ (u+h).Prime) ∧
      (∀ x : ℕ, (∀ h ∈ S, (x+h).Prime) →
        Nat.primeCounting x + Nat.primeCounting 3159 < Nat.primeCounting (x+3159)) := by
  let offsets : List ℕ := [
    1, 3, 7, 9, 13, 21, 31, 33, 43, 49, 51, 57, 69, 73, 79, 91,
    93, 97, 99, 103, 111, 117, 129, 133, 139, 147, 153, 157, 159, 163, 177, 187,
    201, 211, 213, 217, 229, 231, 241, 243, 247, 253, 261, 267, 273, 279, 283, 289,
    301, 307, 309, 313, 321, 327, 337, 339, 343, 351, 367, 373, 379, 381, 387, 397,
    399, 421, 423, 429, 433, 439, 441, 451, 463, 471, 477, 483, 489, 493, 499, 507,
    511, 513, 517, 519, 537, 547, 549, 559, 573, 577, 591, 601, 603, 607, 619, 621,
    639, 649, 651, 657, 663, 673, 691, 693, 703, 709, 717, 723, 727, 741, 747, 757,
    763, 769, 777, 783, 793, 799, 807, 811, 813, 819, 829, 841, 847, 859, 861, 867,
    871, 873, 877, 883, 889, 891, 901, 913, 927, 931, 939, 943, 951, 957, 961, 967,
    969, 981, 987, 993, 1009, 1021, 1023, 1027, 1041, 1053, 1057, 1059, 1063, 1069, 1081, 1083,
    1087, 1099, 1111, 1113, 1119, 1123, 1143, 1147, 1149, 1167, 1171, 1177, 1179, 1189, 1191, 1197,
    1203, 1213, 1221, 1237, 1239, 1251, 1261, 1263, 1267, 1273, 1279, 1291, 1297, 1303, 1309, 1329,
    1333, 1347, 1351, 1353, 1357, 1371, 1377, 1393, 1401, 1407, 1417, 1419, 1429, 1431, 1437, 1443,
    1449, 1459, 1471, 1477, 1479, 1489, 1497, 1501, 1503, 1521, 1531, 1533, 1539, 1543, 1561, 1567,
    1569, 1581, 1591, 1603, 1609, 1611, 1627, 1633, 1639, 1641, 1647, 1653, 1657, 1671, 1681, 1683,
    1693, 1707, 1713, 1717, 1723, 1729, 1731, 1749, 1759, 1767, 1771, 1773, 1791, 1797, 1801, 1807,
    1813, 1819, 1827, 1833, 1837, 1839, 1849, 1851, 1863, 1867, 1869, 1879, 1881, 1893, 1897, 1899,
    1903, 1911, 1917, 1927, 1933, 1939, 1941, 1947, 1963, 1981, 1983, 1989, 1993, 2001, 2007, 2017,
    2023, 2029, 2037, 2047, 2049, 2053, 2061, 2067, 2071, 2073, 2077, 2079, 2089, 2103, 2109, 2113,
    2121, 2131, 2133, 2149, 2163, 2179, 2187, 2191, 2193, 2199, 2203, 2211, 2227, 2241, 2253, 2257,
    2259, 2269, 2281, 2287, 2311, 2313, 2317, 2319, 2323, 2337, 2343, 2353, 2359, 2361, 2367, 2373,
    2389, 2397, 2401, 2407, 2409, 2413, 2431, 2439, 2443, 2451, 2457, 2463, 2469, 2479, 2487, 2491,
    2493, 2497, 2509, 2511, 2523, 2529, 2539, 2541, 2553, 2563, 2571, 2577, 2581, 2583, 2593, 2599,
    2607, 2617, 2619, 2623, 2631, 2641, 2649, 2653, 2659, 2661, 2667, 2677, 2683, 2691, 2697, 2707,
    2709, 2719, 2733, 2737, 2743, 2751, 2757, 2761, 2763, 2779, 2787, 2791, 2799, 2809, 2821, 2823,
    2827, 2829, 2851, 2857, 2859, 2863, 2869, 2883, 2889, 2893, 2901, 2911, 2913, 2919, 2929, 2931,
    2941, 2953, 2959, 2967, 2971, 2973, 2983, 2991, 2997, 3003, 3019, 3037, 3043, 3051, 3057, 3061,
    3067, 3073, 3081, 3087, 3093, 3099, 3103, 3111, 3123, 3127, 3129, 3139, 3151, 3153, 3159]
  let base : ℕ := 49764847941811725253574639459461801533061483935422399864700131800560701034288037546333904952135080937613930758042580763414994610281601476672419545539518846997122526589621061315331610
  let modulus : ℕ := 106799349783510324633088196370154963001649294985563231205816767298822135097700082617263814630462281610668318462376243299771362029792038518622755267843677086440779983634954128409675690

  let pattern : Finset ℕ := offsets.toFinset
  have chain : offsets.IsChain (· < ·) := by decide
  have card : pattern.card = 447 := by
    change offsets.toFinset.card = 447
    rw [List.toFinset_card_of_nodup ((List.isChain_iff_pairwise.mp chain).imp
      (fun {a b} (h : a < b) => Nat.ne_of_lt h))]
    rfl
  have bounds : offsets.all (fun h => decide (1 ≤ h ∧ h ≤ 3159)) = true := by decide
  have hs (h : ℕ) (hh : h ∈ pattern) : 1 ≤ h ∧ h ≤ 3159 := by
    simpa using List.all_eq_true.mp bounds h (List.mem_toFinset.mp hh)
  have gcds : offsets.all (fun h => decide ((base+h).Coprime modulus)) = true := by decide
  have hmod : primorial 447 = modulus := by decide
  have ha : (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ pattern, ¬ p ∣ r+h) := by
    intro p hp
    by_cases hc : 447 < p
    · exact omit_large pattern p (card ▸ hc)
    refine ⟨base, ?_⟩
    intro h hh hd
    have hcop : (base+h).Coprime modulus := by
      simpa using List.all_eq_true.mp gcds h (List.mem_toFinset.mp hh)
    have hdiv : p ∣ modulus := hmod ▸ hp.dvd_primorial_iff.mpr (by omega)
    exact hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hdiv).symm hd
  refine ⟨pattern,fun h hh => Finset.mem_Icc.mpr (hs h hh),by rw [card,window_prime_count],?_,?_⟩
  · intro B N
    obtain ⟨r,hr⟩ := crt_avoid ha B
    let t := r+N*B.factorial
    have ht : N ≤ t := by
      have := Nat.mul_le_mul_left N (Nat.factorial_pos B)
      dsimp [t]
      omega
    have hr' (h : ℕ) (hh : h ∈ pattern) : (t+h).Coprime B.factorial := by
      rw [show t+h=(r+h)+N*B.factorial by dsimp [t]; omega]
      simpa using hr h hh
    refine ⟨t,ht,hr',?_⟩
    intro h hh m
    obtain ⟨v,hv,hprime,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (m+h)
      (Nat.factorial_ne_zero B) (hr' h hh)
    have he : v-h+h=v := by omega
    refine ⟨v-h,by omega,?_,by simpa [he] using hprime⟩
    apply Nat.ModEq.add_right_cancel' h
    simpa [he] using hm
  · intro x hx
    have ht := translate_count hs hx
    rw [card] at ht
    rw [window_prime_count]
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000720.main := by
  intro h1 h2 h3 x y hx hy
  by_contra! hf
  have hex : ∃ u w : ℕ, 2 ≤ w ∧ w ≤ u ∧
      Nat.primeCounting u + Nat.primeCounting w < Nat.primeCounting (u+w) := by
    rcases le_total x y with h | h
    · exact ⟨y,x,hx,h,by simpa [Nat.add_comm] using hf⟩
    · exact ⟨x,y,hy,h,hf⟩
  obtain ⟨w,u,S,hw,hwu,hs,hc,ha,hshort,hp⟩ := critical_pattern hex
  have hn := translate_count (fun h hh => Finset.mem_Icc.mp (hs hh)) hp
  have hw' : 2328 < w := by
    by_contra! h
    have hsmall := h1 w S hw h hs (fun p hp' _ => bounded_residues ha p hp')
    omega
  let cutoff := max (39708229123-w) (w * max 1950 (w.log2^2 / 4))
  have hux : cutoff + 1 ≤ u := by
    by_contra! h
    have hsmall := h2 w u hw' hwu (Or.inl (show u ≤ cutoff by omega))
    omega
  obtain ⟨p,q,t,hp',hq,hlt,hgap,ht,_,htq,hr,hfirst⟩ :=
    prime_square_shell hw hux hwu hs ha hp
  have hsum : 39708229123 < t+w := by
    have hcut : cutoff+1 ≤ t := (le_max_left _ p).trans ((le_max_left _ (p^2-w)).trans ht)
    have hbase : 39708229123-w ≤ cutoff := le_max_left _ _
    omega
  have hqbig : 199269 < q := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    norm_num at hsq
    omega
  obtain ⟨hleft,hright,hwcomp⟩ := endpoints (by omega) hs hc hshort
  have hcut : cutoff+1 ≤ t := (le_max_left _ p).trans ((le_max_left _ (p^2-w)).trans ht)
  have hratio := (Nat.mul_le_mul_left w (le_max_left 1950 (w.log2^2 / 4))).trans
    (show w * max 1950 (w.log2^2/4) ≤ cutoff from le_max_right _ _)
  have hsize : 1951*w+1 < q^2 := by omega
  have hsqrt (hqsmall : q ≤ 10^10) : w < 2*q := by
    by_contra! hwide
    have hqcap := Nat.pow_le_pow_left hqsmall 2
    have hww := Nat.pow_le_pow_left hwide 2
    have hwt : w ≤ t := by omega
    have hden := h2 w t hw' hwt (Or.inr ⟨by norm_num at hqcap; omega, by nlinarith⟩)
    have hpos := hp'.two_le
    have hall (e : ℕ) (he : e ∈ S) : (t+e).Prime := by
      have hb := Finset.mem_Icc.mp (hs he)
      exact prime_from_wheel (by omega) (by omega) hgap (hr e he)
    have hcount := translate_count (fun e he => Finset.mem_Icc.mp (hs he)) hall
    omega
  have cover := h3 w p q S hw' hs hc hleft hright hwcomp
    (all_odd ha hleft) hshort (costly_split hs hc hshort)
    (fun r hr' _ => bounded_residues ha r hr') hsize hsqrt hqbig hp' hq hlt hgap
  have hcheck := (first_iff_finite_cover S p q w (max (max (cutoff+1) p) (p^2-w))).mpr cover
  exact (Nat.not_le_of_lt htq) (hcheck t ht hr hfirst)

end OMA.R_oeis_a000720_R3
