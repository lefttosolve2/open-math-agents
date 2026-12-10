import OMAReductions.R_Erdos770_erdos_770_parts_ii_R3

/-!
Every prime divisor of the geometric sum C(k) has 2 of order exactly p^(k+1).
Starting with C(k), a gcd retains the largest divisor on which the next base has
p-power order. The first hypothesis asks for unbounded diagonal gcds for 2 and 3.
A descent on the layer index converts this into cofinally many surviving layers.
The second asks whether an unbounded supply of surviving layers persists when
one new prime is tested. All numbers in either test can be computed without factoring.

For odd p the one-base theorem below gives a primitive divisor on every layer
with the excess p-adic valuation bounded by the base-2 Fermat quotient valuation.
For the earlier two-base question at p = 2 see MathOverflow question 70371.
-/

-- Credit: @zainhash
namespace OMA.R_Erdos770_erdos_770_parts_ii_R3_H2_R1

open Finset

/-- The two exponential sequences have unbounded gcd along the p-power diagonal. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ m : ℕ, B < Nat.gcd (2^(p^m)-1) (3^(p^m)-1)

/-- As each prime r from 5 onwards enters the cutoff, the single-base gcd at r
preserves unboundedness of the layer indices surviving all previous tests. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ r : ℕ, r.Prime → 5 ≤ r →
    let keep (A l : ℕ) := Nat.gcd A (l^(p^(Nat.log p A))-1)
    let D (k : ℕ) := ((List.range r).filter fun l => decide (3 ≤ l ∧ l.Prime)).foldl keep
      (∑ i ∈ range p, (2^(p^k))^i)
    (∀ B : ℕ, ∃ k ≥ B, 1 < D k) → ∀ B : ℕ, ∃ k ≥ B, 1 < keep (D k) r

theorem layer_product (p k : ℕ) :
    (∑ i ∈ range p, (2^(p^k))^i) * (2^(p^k)-1) = 2^(p^(k+1))-1 := by
  rw [geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by decide)) _,← pow_mul,pow_succ]

theorem layer_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < ∑ i ∈ range p, (2^(p^k))^i := by
  apply sum_pos'
  · exact fun _ _ => Nat.zero_le _
  · exact ⟨0,mem_range.mpr hp.pos,by simp⟩

/-- The logarithmic bound suffices for every divisor, including composite divisors. -/
theorem keep_spec {p A d l : ℕ} (hp : p.Prime) (hA : 0 < A) (hl : 0 < l) :
    d ∣ Nat.gcd A (l^(p^(Nat.log p A))-1) ↔
    d ∣ A ∧ ∃ j : ℕ, 1 ≡ l^(p^j) [MOD d] := by
  constructor
  · intro h
    obtain ⟨hd,div⟩ := Nat.dvd_gcd_iff.mp h
    exact ⟨hd,_,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hl)).mpr div⟩
  · rintro ⟨hd,j,hj⟩
    let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hA).ne'⟩
    have hx : (l : ZMod d)^(p^j) = 1 := by
      simpa using ((ZMod.natCast_eq_natCast_iff ..).mpr hj).symm
    obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx)
    have bound : orderOf (l : ZMod d) ≤ d := by simpa using orderOf_le_card_univ (x := (l : ZMod d))
    have hi : i ≤ Nat.log p A := Nat.le_log_of_pow_le hp.one_lt ((eq ▸ bound).trans (Nat.le_of_dvd hA hd))
    have ht : (l : ZMod d)^(p^(Nat.log p A)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p hi)
    exact Nat.dvd_gcd hd (((ZMod.natCast_eq_natCast_iff 1 (l^(p^(Nat.log p A))) d).mp
      (by simpa using ht.symm)).dvd')

/-- Tracking all divisors identifies the exact surviving integer after any list of tests. -/
theorem fold_spec {p A d : ℕ} (hp : p.Prime) (hA : 0 < A)
    (s : List ℕ) (hs : ∀ l ∈ s, 0 < l) :
    d ∣ s.foldl (fun C l => Nat.gcd C (l^(p^(Nat.log p C))-1)) A ↔
      d ∣ A ∧ ∀ l ∈ s, ∃ j : ℕ, 1 ≡ l^(p^j) [MOD d] := by
  induction s generalizing A with
  | nil => simp
  | cons l s ih =>
    rw [List.foldl_cons,ih (Nat.gcd_pos_of_pos_left _ hA) (fun b hb => hs b (List.mem_cons_of_mem _ hb)),
      keep_spec hp hA (hs l List.mem_cons_self)]
    constructor
    · rintro ⟨⟨hd,hl⟩,ht⟩
      exact ⟨hd,fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hl) (ht b)⟩
    · rintro ⟨hd,all⟩
      exact ⟨⟨hd,all l List.mem_cons_self⟩,fun b hb => all b (List.mem_cons_of_mem _ hb)⟩

/-- Each layer collects exactly the primes at which 2 first becomes 1 at the indicated exponent. -/
theorem layer_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q ∣ (∑ i ∈ range p, (2^(p^k))^i) ↔ orderOf (2 : ZMod q) = p^(k+1) := by
  let : Fact q.Prime := ⟨hq⟩
  have conv (j : ℕ) : 1 ≡ 2^(p^j) [MOD q] ↔ (2 : ZMod q)^(p^j) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  constructor
  · intro hd
    have dv : q ∣ 2^(p^(k+1))-1 := hd.trans ⟨_,(layer_product p k).symm⟩
    have full := (conv (k+1)).mp ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr dv)
    have ne : q ≠ p := by
      rintro rfl
      rw [ZMod.pow_card_pow] at full
      exact one_ne_zero (show (1 : ZMod q) = 0 by linear_combination full)
    have low : (2 : ZMod q)^(p^k) ≠ 1 := by
      intro eq
      have zero := (ZMod.natCast_eq_zero_iff _ q).mpr hd
      simp [Nat.cast_sum,Nat.cast_pow,eq] at zero
      exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp zero))
    obtain ⟨i,hi,ei⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one full)
    rcases eq_or_lt_of_le hi with hi | hi
    · rwa [hi] at ei
    · exact (low (orderOf_dvd_iff_pow_eq_one.mp (ei ▸ pow_dvd_pow p (by omega)))).elim
  · intro order
    have full : (2 : ZMod q)^(p^(k+1)) = 1 := order ▸ pow_orderOf_eq_one _
    have dv := ((conv (k+1)).mpr full).dvd'
    rw [← layer_product] at dv
    apply (hq.dvd_mul.mp dv).resolve_right
    intro low
    have eq := (conv k).mp ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr low)
    have lower := orderOf_dvd_of_pow_eq_one eq
    rw [order] at lower
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos k) lower)
    omega

/-- On a Fermat layer the test at 3 is exactly the Fermat congruence to base 3
even when the layer number is composite. -/
theorem fermat_test (k : ℕ) :
    let C := ∑ i ∈ range 2, (2^(2^k))^i
    Nat.gcd C (3^(2^(Nat.log 2 C))-1) =
      Nat.gcd (2^(2^k)+1) (3^(2^(2^k))-1) := by
  let n := 2^k
  have hx : 1 < 2^n := one_lt_pow₀ (by decide) (pow_ne_zero _ (by decide))
  have log : Nat.log 2 (2^n+1) = n := Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    (by rw [pow_succ]; omega)
  simp only [sum_range_succ,range_zero,sum_empty,pow_zero,zero_add,pow_one,
    Nat.add_comm 1 (2^(2^k)),log,n]

theorem one_lt_layer {p : ℕ} (hp : p.Prime) (k : ℕ) : 1 < (∑ i ∈ range p, (2^(p^k))^i) := by
  have t := hp.two_le
  have hh : (∑ i ∈ range 2, (2^(p^k))^i) ≤ (∑ i ∈ range p, (2^(p^k))^i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono t) (fun _ _ _ => Nat.zero_le _)
  simp [sum_range_succ] at hh
  have hz : 0 < 2^(p^k) := pow_pos (by decide) _
  omega

theorem factor_outside_one {n s : ℕ} (hn : 0 < n) (h : ¬ n ≡ 1 [MOD s]) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ≡ 1 [MOD s] := by
  by_contra! bad
  apply h
  revert hn bad
  apply induction_on_primes (n := n)
  · simp
  · exact fun _ _ => Nat.ModEq.refl _
  · intro q x hq ih pos allq
    have hx : 0 < x := Nat.pos_of_mul_pos_left pos
    have q1 := allq q hq (dvd_mul_right ..)
    have x1 := ih hx (fun r hr hd => allq r hr (dvd_mul_of_dvd_right hd q))
    simpa using q1.mul x1

/-- The excess p-divisibility of C(k)-1 above k is the ordinary base-2 Fermat
quotient valuation of p. -/
theorem layer_valuation {p : ℕ} (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    padicValNat p ((∑ i ∈ range p, (2^(p^k))^i) - 1) = padicValNat p (2^(p-1)-1) + k := by
  let : Fact p.Prime := ⟨hp⟩
  let C := (∑ i ∈ range p, (2^(p^k))^i)
  change padicValNat p (C-1) = _
  let X := 2^(p^k)
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) hodd
  have h2 : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hn := hp.one_lt
  have hX : 1 < X := one_lt_pow₀ (by decide) (pow_ne_zero _ hp.ne_zero)
  have hC : 1 < C := one_lt_layer hp k
  have xmod : (X : ZMod p) = 2 := by simp [X, ZMod.pow_card_pow]
  have xsub : ¬p ∣ X-1 := by
    intro h
    have eq := (ZMod.natCast_eq_natCast_iff 1 X p).mpr ((Nat.modEq_iff_dvd' hX.le).mpr h)
    rw [xmod] at eq
    exact one_ne_zero (by linear_combination -eq : (1 : ZMod p) = 0)
  have xnd : ¬p ∣ X := fun d => h2 (hp.dvd_of_dvd_pow d)
  have hbase : 1 < 2^(p-1) := one_lt_pow₀ (by decide) (by omega)
  have dbase : p ∣ 2^(p-1)-1 := by
    apply (Nat.modEq_iff_dvd' hbase.le).mp
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using (ZMod.pow_card_sub_one_eq_one (a := (2 : ZMod p))
      (fun hz => h2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)))).symm
  have lte := padicValNat.pow_sub_pow hodd (y := 1) hbase dbase
    (fun d => h2 (hp.dvd_of_dvd_pow d)) (n := p^k) (pow_ne_zero _ hp.ne_zero)
  simp only [one_pow, padicValNat.prime_pow] at lte
  have swap : (2^(p-1))^(p^k) = X^(p-1) := by
    dsimp [X]; rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [swap] at lte
  have xl : 1 < X^(p-1) := one_lt_pow₀ hX (by omega)
  have ident : (C - 1)*(X-1) = X*(X^(p-1)-1) := by
    have t := layer_product p k
    change C * (X-1) = 2^(p^(k+1))-1 at t
    rw [pow_succ, pow_mul, show (2^(p^k)) = X from rfl] at t
    have exp : X^p = X^(p-1)*X := by conv_lhs => rw [← Nat.sub_add_cancel (n := p) (m := 1) (by omega),pow_succ]
    rw [exp] at t
    change C * (X-1) = X^(p-1)*X-1 at t
    have t' := Nat.sub_add_cancel (show 1 ≤ X^(p-1)*X from Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    have h₁ := Nat.sub_add_cancel hC.le
    have h₂ := Nat.sub_add_cancel hX.le
    have h₃ := Nat.sub_add_cancel xl.le
    nlinarith only [t,t',congrArg (fun a : ℕ => a*(X-1)) h₁,
      congrArg (fun a : ℕ => X*a) h₃,h₂]
  have vp := congrArg (padicValNat p) ident
  rw [padicValNat.mul (by omega) (by omega),padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd xsub, padicValNat.eq_zero_of_not_dvd xnd] at vp
  omega

/-- At each primitive layer there is a divisor whose excess p-part is at most
the base-2 Fermat quotient valuation minus one. -/
theorem bounded_sylow_layer {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range p, (2^(p^k))^i) ∧ orderOf (2 : ZMod q) = p^(k+1) ∧
      p^(k+1) ∣ q-1 ∧ ¬ p^(padicValNat p (2^(p-1)-1)+k+1) ∣ q-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hC := one_lt_layer hp k
  have value := layer_valuation hp ho k
  have bad : ¬ (∑ i ∈ range p, (2^(p^k))^i) ≡ 1 [MOD p^(padicValNat p (2^(p-1)-1)+k+1)] := by
    intro h
    have le := (padicValNat_dvd_iff_le (show (∑ i ∈ range p, (2^(p^k))^i)-1 ≠ 0 by omega)).mp h.symm.dvd'
    omega
  obtain ⟨q,hq,hd,hout⟩ := factor_outside_one (by omega) bad
  let : Fact q.Prime := ⟨hq⟩
  have ord := (layer_iff hp hq).mp hd
  have nz : (2 : ZMod q) ≠ 0 := by
    intro hz
    have t := pow_orderOf_eq_one (2 : ZMod q)
    rw [ord,hz,zero_pow (pow_pos hp.pos _).ne'] at t
    exact zero_ne_one t
  exact ⟨q,hq,hd,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz,
    fun d => hout ((Nat.modEq_iff_dvd' hq.pos).mpr d).symm⟩

/-- If all cutoffs have witnesses, arbitrarily high layers survive at each fixed cutoff. -/
theorem cofinal_of_witnesses {p : ℕ} (hp : p.Prime)
    (hw : ∀ M ≥ 3, ∃ q : ℕ, q.Prime ∧
      ∀ l : ℕ, l.Prime → l ≤ M → ∃ j : ℕ, 1 ≡ l^(p^j) [MOD q]) (N B : ℕ) :
    ∃ k ≥ B, 1 < ((List.range N).filter fun l => decide (3 ≤ l ∧ l.Prime)).foldl
      (fun A l => Nat.gcd A (l^(p^(Nat.log p A))-1)) (∑ i ∈ range p, (2^(p^k))^i) := by
  let T := max (max 3 N) (2^(p^B))
  have t3 : 3 ≤ T := (le_max_left ..).trans (le_max_left ..)
  have tn : N ≤ T := (le_max_right ..).trans (le_max_left ..)
  have tb : 2^(p^B) ≤ T := le_max_right ..
  obtain ⟨q,hq,good⟩ := hw T t3
  have large : T < q := by
    by_contra! h
    obtain ⟨j,hj⟩ := good q hq h
    have eq : (1 : ZMod q) = 0 := by
      simpa [zero_pow (pow_pos hp.pos j).ne'] using (ZMod.natCast_eq_natCast_iff ..).mpr hj
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using eq))
  obtain ⟨j,hj⟩ := good 2 Nat.prime_two (by omega)
  have hx : (2 : ZMod q)^(p^j) = 1 := by
    simpa using ((ZMod.natCast_eq_natCast_iff ..).mpr hj).symm
  obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx)
  have bi : B < i := by
    by_contra! hi
    have top : (2 : ZMod q)^(p^B) = 1 := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p hi)
    have con : 1 ≡ 2^(p^B) [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using top.symm)
    have pos := Nat.one_lt_pow (pow_pos hp.pos B).ne' (by decide : 1 < 2)
    have := Nat.le_of_dvd (by omega : 0 < 2^(p^B)-1) con.dvd'
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  let s := (List.range N).filter fun l => decide (3 ≤ l ∧ l.Prime)
  have hs (l : ℕ) : l ∈ s ↔ l < N ∧ 3 ≤ l ∧ l.Prime := by simp [s]
  have hpos := layer_pos hp k
  have div := (fold_spec (d := q) hp hpos s (fun l hl => ((hs l).mp hl).2.2.pos)).mpr
    ⟨(layer_iff hp hq).mpr eq,fun l hl => good l ((hs l).mp hl).2.2 (((hs l).mp hl).1.le.trans tn)⟩
  have positive (ls : List ℕ) {a : ℕ} (ha : 0 < a) :
      0 < ls.foldl (fun A l => Nat.gcd A (l^(p^(Nat.log p A))-1)) a := by
    induction ls generalizing a with
    | nil => exact ha
    | cons l ls ih => exact ih (Nat.gcd_pos_of_pos_left _ ha)
  exact ⟨k,by omega,hq.one_lt.trans_le (Nat.le_of_dvd (positive s hpos) div)⟩

/-- Unbounded diagonal gcds force cofinally many primitive layers to retain 3.
A hypothetical last surviving layer would bound *all* diagonal gcds, including
their prime-power multiplicities. -/
theorem seed_of_unbounded {p : ℕ} (hp : p.Prime)
    (unbounded : ∀ T : ℕ, ∃ m : ℕ, T < Nat.gcd (2^(p^m)-1) (3^(p^m)-1)) (B : ℕ) :
    ∃ k ≥ B, let C := ∑ i ∈ range p, (2^(p^k))^i
             1 < Nat.gcd C (3^(p^(Nat.log p C))-1) := by
  let X (m : ℕ) := 2^(p^m)-1
  let Y (m : ℕ) := 3^(p^m)-1
  let C (m : ℕ) := ∑ i ∈ range p, (2^(p^m))^i
  by_contra! none
  have cap (m t : ℕ) : Nat.gcd (X m) (Y t) ∣ X B := by
    induction m with
    | zero => simp [X]
    | succ m ih =>
      by_cases small : m < B
      · exact (Nat.gcd_dvd_left ..).trans
          (Nat.pow_sub_one_dvd_pow_sub_one 2 (pow_dvd_pow p (show m+1 ≤ B by omega)))
      have co : (C m).Coprime (Y t) := by
        apply Nat.coprime_of_dvd
        intro q hq hc hy
        have hit := (keep_spec (d := q) hp (layer_pos hp m) (by decide : 0 < 3)).mpr
          ⟨hc,t,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hy⟩
        have pos := Nat.gcd_pos_of_pos_left (3^(p^(Nat.log p (C m)))-1) (layer_pos hp m)
        have lower := hq.one_lt.trans_le (Nat.le_of_dvd pos hit)
        exact none m (by omega) lower
      let d := Nat.gcd (X (m+1)) (Y t)
      have dc : d.Coprime (C m) := co.symm.coprime_dvd_left (Nat.gcd_dvd_right ..)
      have whole : d ∣ C m * X m := (layer_product p m).symm ▸ Nat.gcd_dvd_left _ _
      have part : d ∣ X m := dc.dvd_of_dvd_mul_left whole
      exact (Nat.dvd_gcd part (Nat.gcd_dvd_right ..)).trans ih
  obtain ⟨m,large⟩ := unbounded (X B)
  have pos : 0 < X B := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (pow_ne_zero _ hp.ne_zero))
  exact large.not_ge (Nat.le_of_dvd pos (cap m m))

/-- At a sufficiently large cutoff the common prime exceeds the requested gcd
bound. Raising both periods to a common p-power places it on the diagonal. -/
theorem unbounded_of_witnesses {p : ℕ} (hp : p.Prime)
    (hw : ∀ M ≥ 3, ∃ q : ℕ, q.Prime ∧
      ∀ l : ℕ, l.Prime → l ≤ M → ∃ j : ℕ, 1 ≡ l^(p^j) [MOD q]) (B : ℕ) :
    ∃ m : ℕ, B < Nat.gcd (2^(p^m)-1) (3^(p^m)-1) := by
  let M := max 3 B
  have hM : 3 ≤ M := le_max_left ..
  obtain ⟨q,hq,ok⟩ := hw M hM
  have large : M < q := by
    by_contra! small
    obtain ⟨j,hj⟩ := ok q hq small
    have eq : (1 : ZMod q) = 0 := by
      simpa [zero_pow (pow_pos hp.pos j).ne'] using (ZMod.natCast_eq_natCast_iff ..).mpr hj
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using eq))
  obtain ⟨i,hi⟩ := ok 2 Nat.prime_two (by omega)
  obtain ⟨j,hj⟩ := ok 3 Nat.prime_three hM
  have lift {a u : ℕ} (h : 1 ≡ a^(p^u) [MOD q]) (v : ℕ) : q ∣ a^(p^(u+v))-1 := by
    rw [pow_add,pow_mul]
    exact (show 1 ≡ (a^(p^u))^(p^v) [MOD q] by simpa using h.pow (p^v)).dvd'
  have t := Nat.dvd_gcd (lift hi j) (show q ∣ 3^(p^(i+j))-1 by simpa [Nat.add_comm] using lift hj i)
  have pos : 0 < 2^(p^(i+j))-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (pow_ne_zero _ hp.ne_zero))
  exact ⟨i+j,((le_max_right 3 B).trans_lt large).trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) t)⟩

/-- Each part is necessary. In particular the added-base condition does not
demand a distributional assertion stronger than the original step. -/
theorem necessary (witnesses : OMA.R_Erdos770_erdos_770_parts_ii_R3.H2) : H1 ∧ H2 := by
  have cofinal (p : ℕ) (hp : p.Prime) := cofinal_of_witnesses hp (fun M hm => witnesses M hm p hp)
  constructor
  · exact fun p hp => unbounded_of_witnesses hp (fun M hm => witnesses M hm p hp)
  · intro p hp r hr h5
    dsimp only
    intro _ B
    have filter_eq : ((List.range (r+1)).filter fun l => decide (3 ≤ l ∧ l.Prime)) =
        ((List.range r).filter fun l => decide (3 ≤ l ∧ l.Prime)) ++ [r] := by
      rw [List.range_succ,List.filter_append]
      simp [hr,show 3 ≤ r by omega]
    simpa only [filter_eq,List.foldl_append,List.foldl_cons,List.foldl_nil] using cofinal p hp (r+1) B

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_ii_R3.H2 := by
  intro first extend M hM p hp
  let C (k : ℕ) := ∑ i ∈ range p, (2^(p^k))^i
  let keep (A l : ℕ) := Nat.gcd A (l^(p^(Nat.log p A))-1)
  let ls (N : ℕ) := (List.range N).filter fun l => decide (3 ≤ l ∧ l.Prime)
  let D (N k : ℕ) := (ls N).foldl keep (C k)
  have step (N k : ℕ) : D (N+1) k =
      if 3 ≤ N ∧ N.Prime then keep (D N k) N else D N k := by
    simp only [D,ls,List.range_succ,List.filter_append,List.foldl_append]
    by_cases h : 3 ≤ N ∧ N.Prime <;> simp [h]
  have all (N : ℕ) (hn : 3 ≤ N) : ∀ B : ℕ, ∃ k ≥ B, 1 < D (N+1) k := by
    induction N, hn using Nat.le_induction with
    | base =>
      have small : ls 4 = [3] := by decide
      simpa only [D,small,List.foldl_cons,List.foldl_nil,keep,C] using seed_of_unbounded hp (first p hp)
    | succ n hn ih =>
      by_cases hr : (n+1).Prime
      · have five : 5 ≤ n+1 := by
          by_contra! bad
          exact (by decide : ¬Nat.Prime 4) ((show n+1=4 by omega) ▸ hr)
        have next := extend p hp (n+1) hr five ih
        simpa only [step (n+1),if_pos (show 3 ≤ n+1 ∧ (n+1).Prime from ⟨by omega,hr⟩)] using next
      · simpa only [step (n+1),if_neg (show ¬(3 ≤ n+1 ∧ (n+1).Prime) from fun t => hr t.2)] using ih
  obtain ⟨k,_,good⟩ := all M hM 0
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd good.ne'
  have mem (l N : ℕ) : l ∈ ls N ↔ l < N ∧ 3 ≤ l ∧ l.Prime := by simp [ls]
  obtain ⟨hc,rest⟩ := (fold_spec hp (layer_pos hp k) (ls (M+1))
    (fun l hl => lt_of_lt_of_le (by decide : 0 < 3) ((mem ..).mp hl).2.1)).mp hd
  refine ⟨q,hq,fun l hl hle => ?_⟩
  rcases eq_or_ne l 2 with rfl | ne
  · refine ⟨k+1,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr ?_⟩
    exact hc.trans ⟨_,(layer_product p k).symm⟩
  · exact rest l ((mem ..).mpr ⟨by omega,by have := hl.two_le; omega,hl⟩)

end OMA.R_Erdos770_erdos_770_parts_ii_R3_H2_R1
